import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s29671 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 203051) (lf 3589) (lf 3589)) (node (lf 5299825683971458054) (lf 8948396622106654) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 16021037) (lf 16383600024618) (lf 16021037) (lf 16021037)) (node (lf 104091) (lf 13488915253268) (lf 104091) (lf 104091))) (node (node (lf 27022135943) (lf 203117) (lf 27022135943) (lf 27022135943)) (node (lf 8245948290253962) (lf 44101672) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 5840189336935760900) (lf 11288281368584) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62245573) (lf 6274522836128806) (lf 62245573) (lf 62245573))) (node (node (lf 8719) (lf 52512328) (lf 8719) (lf 8719)) (node (lf 12341777) (lf 7895480012938294) (lf 12341777) (lf 12341777)) (node (lf 31867642573) (lf 16789594458124) (lf 31867642573) (lf 31867642573)) (node (lf 12886153764588590) (lf 13079551179818) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 15482395) (lf 17474107506704) (lf 15482395) (lf 15482395)) (node (lf 24608853655) (lf 30118821966) (lf 24608853655) (lf 24608853655)) (node (lf 32940337813) (lf 6274107298039822) (lf 32940337813) (lf 32940337813)) (node (lf 128635) (lf 7331843665856572) (lf 128635) (lf 128635)))) (node (node (node (lf 75403) (lf 214327) (lf 75403) (lf 75403)) (node (lf 5513169417) (lf 8949633572697118) (lf 5513169417) (lf 5513169417)) (node (lf 8471211567) (lf 14525090789432) (lf 8471211567) (lf 8471211567)) (node (lf 48671) (lf 6274522567693348) (lf 48671) (lf 48671))) (node (node (lf 3938827) (lf 213919) (lf 3938827) (lf 3938827)) (node (lf 28604973) (lf 27425544236) (lf 28604973) (lf 28604973)) (node (lf 60657287) (lf 8175436989231112) (lf 60657287) (lf 60657287)) (node (lf 62770887) (lf 8175441015762982) (lf 62770887) (lf 62770887))) (node (node (lf 54600334) (lf 5569595485728784) (lf 54600334) (lf 54600334)) (node (lf 30176819) (lf 30113579066) (lf 30176819) (lf 30176819)) (node (lf 32132931215) (lf 13491852301324) (lf 32132931215) (lf 32132931215)) (node (lf 8953285932850350) (lf 6908805221740594) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 29577262228) (lf 37810192) (lf 29577262228) (lf 29577262228)) (node (lf 16257413687) (lf 14527762571272) (lf 16257413687) (lf 16257413687)) (node (lf 111303) (lf 7331012858114062) (lf 111303) (lf 111303)) (node (lf 34290392767) (lf 8601367556971582) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 43324037) (lf 216397) (lf 43324037) (lf 43324037)) (node (lf 14107824649) (lf 7895339352758302) (lf 14107824649) (lf 14107824649)) (node (lf 34275686063) (lf 16795923703876) (lf 34275686063) (lf 34275686063)) (node (lf 6381115388755739682) (lf 8315765919867940) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 73231) (lf 13421544225816) (lf 73231) (lf 73231)) (node (lf 89647) (lf 14042147094574) (lf 89647) (lf 89647)) (node (lf 28104297097) (lf 8317823746088968) (lf 28104297097) (lf 28104297097)) (node (lf 61182633) (lf 14315964899366) (lf 61182633) (lf 61182633))) (node (node (lf 28628560517) (lf 21244165136) (lf 28628560517) (lf 28628560517)) (node (lf 13388309) (lf 54041664) (lf 13388309) (lf 13388309)) (node (lf 10891858449) (lf 15967641956364) (lf 10891858449) (lf 10891858449)) (node (lf 65922739) (lf 8600953629495346) (lf 65922739) (lf 65922739))) (node (node (lf 25443857) (lf 11565304664088) (lf 25443857) (lf 25443857)) (node (lf 24878076056) (lf 14522665423892) (lf 24878076056) (lf 24878076056)) (node (lf 23374361) (lf 16786644854798) (lf 23374361) (lf 23374361)) (node (lf 207763) (lf 16386407586920) (lf 207763) (lf 207763)))) (node (node (node (lf 43851399) (lf 211297) (lf 43851399) (lf 43851399)) (node (lf 87595) (lf 7893828866436136) (lf 87595) (lf 87595)) (node (lf 17070649) (lf 16236078438408) (lf 17070649) (lf 17070649)) (node (lf 117349) (lf 12941306918948) (lf 117349) (lf 117349))) (node (node (lf 27829018251) (lf 51206188) (lf 27829018251) (lf 27829018251)) (node (lf 32123999911) (lf 8952247060316206) (lf 32123999911) (lf 32123999911)) (node (lf 61710027) (lf 11289867855884) (lf 61710027) (lf 61710027)) (node (lf 121453) (lf 6697697913892906) (lf 121453) (lf 121453))) (node (node (lf 78361) (lf 7893275889392656) (lf 78361) (lf 78361)) (node (lf 8470160935) (lf 15420037840968) (lf 8470160935) (lf 8470160935)) (node (lf 30253879953) (lf 16244131530764) (lf 30253879953) (lf 30253879953)) (node (lf 64874167) (lf 8176268065409080) (lf 64874167) (lf 64874167))) (node (node (lf 84517) (lf 8950594840072216) (lf 84517) (lf 84517)) (node (lf 33738290867) (lf 16795915315236) (lf 33738290867) (lf 33738290867)) (node (lf 63059) (lf 8596688995374100) (lf 63059) (lf 63059)) (lf 220447)))) (node (node (node (node (lf 34311) (lf 201009) (lf 34311) (lf 34311)) (node (lf 24606232199) (lf 11978412153886) (lf 24606232199) (lf 24606232199)) (node (lf 49640620) (lf 22850616874) (lf 49640620) (lf 49640620)) (node (lf 25475669) (lf 8601224480872468) (lf 25475669) (lf 25475669))) (node (node (lf 22722974341) (lf 197999) (lf 22722974341) (lf 22722974341)) (node (lf 11818509) (lf 23398997036) (lf 11818509) (lf 11818509)) (node (lf 28642216581) (lf 8596412506852360) (lf 28642216581) (lf 28642216581)) (node (lf 60132005) (lf 8174478943081510) (lf 60132005) (lf 60132005))) (node (node (lf 10876099081) (lf 53577292) (lf 10876099081) (lf 10876099081)) (node (lf 17062417) (lf 8952248134058038) (lf 17062417) (lf 17062417)) (node (lf 16247379040970) (lf 12666678561804) (lf 16247379040970) (lf 16247379040970)) (node (lf 66969323) (lf 13491868043306) (lf 66969323) (lf 66969323))) (node (node (lf 95899) (lf 26881331216) (lf 95899) (lf 95899)) (node (lf 8668436978558118) (lf 55636052) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 7755433910044820) (lf 6485350971100174) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66975419) (lf 8600954971672636) (lf 66975419) (lf 66975419)))) (node (node (node (lf 6836920372497540) (lf 197951) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 27546151) (lf 14589757521950) (lf 27546151) (lf 27546151)) (node (lf 17062196783) (lf 16795920558136) (lf 17062196783) (lf 17062196783)) (node (lf 114335) (lf 7330053738222628) (lf 114335) (lf 114335))) (node (node (lf 44899979) (lf 215423) (lf 44899979) (lf 44899979)) (node (lf 14641547789) (lf 15416279744556) (lf 14641547789) (lf 14641547789)) (node (lf 14114132551) (lf 7331286930716680) (lf 14114132551) (lf 14114132551)) (node (lf 8671741968485542) (lf 7331290957248550) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 39660179) (lf 7891764060893200) (lf 39660179) (lf 39660179)) (node (lf 12806297306258) (lf 14183076237376) (lf 12806297306258) (lf 12806297306258)) (node (lf 8389164252632262) (lf 22850589708) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 62247633) (lf 8597655094587442) (lf 62247633) (lf 62247633))) (node (node (lf 5155429569463331854) (lf 7047752515075096) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 31752761) (lf 28358748172) (lf 31752761) (lf 31752761)) (node (lf 126675) (lf 6909075267811342) (lf 126675) (lf 126675)) (node (lf 17556546632894) (lf 8600956045414468) (lf 17556546632894) (lf 17556546632894)))) (node (node (node (lf 51726981) (lf 221519) (lf 51726981) (lf 51726981)) (node (lf 24874667657) (lf 28495620126) (lf 24874667657) (lf 24874667657)) (node (lf 34275683999) (lf 16799283079276) (lf 34275683999) (lf 34275683999)) (node (lf 117443) (lf 6627328363884580) (lf 117443) (lf 117443))) (node (node (lf 10615537167) (lf 26212364312) (lf 10615537167) (lf 10615537167)) (node (lf 29122091) (lf 45645870) (lf 29122091) (lf 29122091)) (node (lf 31327621769) (lf 8600947992350728) (lf 31327621769) (lf 31327621769)) (node (lf 28628523) (lf 8601226896791590) (lf 28628523) (lf 28628523))) (node (node (lf 6565383) (lf 11564216242192) (lf 6565383) (lf 6565383)) (node (lf 16019989) (lf 17483234322496) (lf 16019989) (lf 16019989)) (node (lf 11828556983734288) (lf 13081949796364) (lf 11828556983734288) (lf 11828556983734288)) (node (lf 31779413) (lf 16379159829554) (lf 31779413) (lf 31779413))) (node (node (lf 25461273) (lf 7893826718952472) (lf 25461273) (lf 25461273)) (node (lf 8471737899) (lf 15346766466084) (lf 8471737899) (lf 8471737899)) (node (lf 31765065) (lf 6485214337452052) (lf 31765065) (lf 31765065)) (node (lf 201993) (lf 16799529756782) (lf 201993) (lf 201993)))) (node (node (node (lf 6977933276680327) (lf 218465) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 5372024290913567754) (lf 14591099699240) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 33337) (lf 6272594664233992) (lf 33337) (lf 33337)) (node (lf 27576869) (lf 8598477849266212) (lf 27576869) (lf 27576869))) (node (node (lf 27829026447) (lf 45696558) (lf 27829026447) (lf 27829026447)) (node (lf 25681546895) (lf 7894105623393334) (lf 25681546895) (lf 25681546895)) (node (lf 105037) (lf 14313536366604) (lf 105037) (lf 105037)) (node (lf 25028547090476) (lf 8597654020845610) (lf 25028547090476) (lf 25028547090476))) (node (node (lf 24870465173) (lf 24465402896) (lf 24870465173) (lf 24870465173)) (node (lf 25684176563) (lf 17481623728200) (lf 25684176563) (lf 25684176563)) (node (lf 108115) (lf 27950882828) (lf 108115) (lf 108115)) (node (lf 17487962426550) (lf 8388198933241912) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 23264053893) (lf 14588961663000) (lf 23264053893) (lf 23264053893)) (node (lf 25684694683) (lf 14522670142502) (lf 25684694683) (lf 25684694683)) (node (lf 114397) (lf 8315763772384276) (lf 114397) (lf 114397)) (lf 199973)))) (node (node (node (node (lf 71301) (lf 199987) (lf 71301) (lf 71301)) (node (lf 31052353159) (lf 12528167971870) (lf 31052353159) (lf 31052353159)) (node (lf 8740697631) (lf 14526162962482) (lf 8740697631) (lf 8740697631)) (node (lf 59095757) (lf 6274247689784356) (lf 59095757) (lf 59095757))) (node (node (lf 27022144137) (lf 203659) (lf 27022144137) (lf 27022144137)) (node (lf 14641550885) (lf 7191378906877996) (lf 14641550885) (lf 14641550885)) (node (lf 8036632260609156) (lf 8315212405953544) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 31248999) (lf 6486178826052646) (lf 31248999) (lf 31248999))) (node (node (lf 8713) (lf 30115950688) (lf 8713) (lf 8713)) (node (lf 20896906498064) (lf 48791610) (lf 20896906498064) (lf 20896906498064)) (node (lf 14919441935) (lf 16240104983564) (lf 14919441935) (lf 14919441935)) (node (lf 62770895) (lf 8389846321647658) (lf 62770895) (lf 62770895))) (node (node (lf 49100435) (lf 8950868644239376) (lf 49100435) (lf 49100435)) (node (lf 8668436843023510) (lf 66649208) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 45639) (lf 6485625849009166) (lf 45639) (lf 45639)) (node (lf 130687) (lf 8601367288536124) (lf 130687) (lf 130687)))) (node (node (node (lf 18092549) (lf 200005) (lf 18092549) (lf 18092549)) (node (lf 10766857) (lf 17475986554910) (lf 10766857) (lf 10766857)) (node (lf 17062194719) (lf 14526165583932) (lf 17062194719) (lf 17062194719)) (node (lf 15491736383696) (lf 8596691142857764) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 13904191757451) (lf 13420736819216) (lf 13904191757451) (lf 13904191757451)) (node (lf 31859235499) (lf 6556823522405422) (lf 31859235499) (lf 31859235499)) (node (lf 14114132489) (lf 12937548822536) (lf 14114132489) (lf 14114132489)) (node (lf 12674634408839208) (lf 12941575354406) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 7400970914441363) (lf 6062589015505936) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8527424342803602) (lf 52465728) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 8389164117101710) (lf 15966836646924) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 62509264) (lf 8386961177345074) (lf 62509264) (lf 62509264))) (node (node (lf 15281266963606) (lf 7892177451498520) (lf 15281266963606) (lf 15281266963606)) (node (lf 8739115545) (lf 29975139340) (lf 8739115545) (lf 8739115545)) (node (lf 126663) (lf 8386818906552334) (lf 126663) (lf 126663)) (node (lf 17347428929) (lf 16793892612164) (lf 17347428929) (lf 17347428929)))) (node (node (node (lf 10228231) (lf 212309) (lf 10228231) (lf 10228231)) (node (lf 31321313957) (lf 41480222) (lf 31321313957) (lf 31321313957)) (node (lf 17480431529118) (lf 9776422983688) (lf 17480431529118) (lf 17480431529118)) (node (lf 118467) (lf 8316178236731428) (lf 118467) (lf 118467))) (node (node (lf 23526186635) (lf 14594742986782) (lf 23526186635) (lf 23526186635)) (node (lf 16539151) (lf 13767280726062) (lf 16539151) (lf 16539151)) (node (lf 8177644761352328) (lf 16785839548424) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62248651) (lf 6486179362923562) (lf 62248651) (lf 62248651))) (node (node (lf 41759383) (lf 7048713514014736) (lf 41759383) (lf 41759383)) (node (lf 30700053) (lf 61504) (lf 30700053) (lf 30700053)) (node (lf 59089615) (lf 16243057784844) (lf 59089615) (lf 59089615)) (node (lf 32946899156) (lf 8175718309591096) (lf 32946899156) (lf 32946899156))) (node (node (lf 18979) (lf 14039194304536) (lf 18979) (lf 18979)) (node (lf 5660817894048293930) (lf 15348377084964) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 56994457) (lf 8596276678510612) (lf 56994457) (lf 56994457)) (lf 198925))) (node (node (node (lf 4758337232222555140) (lf 202083) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 25144153739) (lf 17477328732200) (lf 25144153739) (lf 25144153739)) (node (lf 35395) (lf 7328538151626760) (lf 35395) (lf 35395)) (node (lf 30722629) (lf 8599302482993188) (lf 30722629) (lf 30722629))) (node (node (lf 7259959083474566) (lf 48842298) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 16380782793894) (lf 24459116598) (lf 16380782793894) (lf 16380782793894)) (node (lf 14649952781) (lf 11704333781004) (lf 14649952781) (lf 14649952781)) (node (lf 62248621) (lf 8175716430542890) (lf 62248621) (lf 62248621))) (node (node (lf 29173822089) (lf 25002275856) (lf 29173822089) (lf 29173822089)) (node (lf 25684176551) (lf 28507678796) (lf 25684176551) (lf 25684176551)) (node (lf 124627) (lf 16799258171404) (lf 124627) (lf 124627)) (node (lf 16271069753) (lf 15967648272440) (lf 16271069753) (lf 16271069753))) (node (node (lf 15691170269858) (lf 39907352) (lf 15691170269858) (lf 15691170269858)) (node (lf 6697975103968410) (lf 14523744937002) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 113307) (lf 8316176089247764) (lf 113307) (lf 113307)) (lf 197927)))) (node (node (node (node (lf 71303) (lf 212277) (lf 71303) (lf 71303)) (node (lf 8104935117636742) (lf 7190414955148318) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17062723127) (lf 16795918985266) (lf 17062723127) (lf 17062723127)) (node (lf 113357) (lf 8174203796737060) (lf 113357) (lf 113357))) (node (node (lf 7048439726935172) (lf 215971) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 16013861) (lf 26888671276) (lf 16013861) (lf 16013861)) (node (lf 54366919) (lf 12250354050056) (lf 54366919) (lf 54366919)) (node (lf 62771943) (lf 12254380581926) (lf 62771943) (lf 62771943))) (node (node (lf 28089589385) (lf 83576) (lf 28089589385) (lf 28089589385)) (node (lf 91699) (lf 7895343110854714) (lf 91699) (lf 91699)) (node (lf 6020685853485730830) (lf 12254897001484) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62758575) (lf 16240647133226) (lf 62758575) (lf 62758575))) (node (node (lf 49362068) (lf 28491950096) (lf 49362068) (lf 49362068)) (node (lf 14970393) (lf 15346759126024) (lf 14970393) (lf 14970393)) (node (lf 60951) (lf 8386131711779854) (lf 60951) (lf 60951)) (node (lf 6886012574026480702) (lf 13494552397886) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 9710085) (lf 211273) (lf 9710085) (lf 9710085)) (node (lf 14103628297) (lf 13765133242398) (lf 14103628297) (lf 14103628297)) (node (lf 25684700847) (lf 29979902012) (lf 25684700847) (lf 25684700847)) (node (lf 52837) (lf 6697284791723044) (lf 52837) (lf 52837))) (node (node (lf 4830535838627795972) (lf 15419373043728) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31720821924) (lf 12805193364526) (lf 31720821924) (lf 31720821924)) (node (lf 31325523653) (lf 7331836686534664) (lf 31325523653) (lf 31325523653)) (node (lf 61198025) (lf 8598478117701670) (lf 61198025) (lf 61198025))) (node (node (lf 28628560531) (lf 7188488930737168) (lf 28628560531) (lf 28628560531)) (node (lf 30700083) (lf 53516352) (lf 30700083) (lf 30700083)) (node (lf 10892384785) (lf 23924335628) (lf 10892384785) (lf 10892384785)) (node (lf 64875251) (lf 13492941785138) (lf 64875251) (lf 64875251))) (node (node (lf 8139281) (lf 6415121007530008) (lf 8139281) (lf 8139281)) (node (lf 24878076056) (lf 32804497420) (lf 24878076056) (lf 24878076056)) (node (lf 111193) (lf 13075793083406) (lf 111193) (lf 111193)) (node (lf 199939) (lf 16383186361424) (lf 199939) (lf 199939)))) (node (node (node (lf 39654023) (lf 210263) (lf 39654023) (lf 39654023)) (node (lf 15967659052196) (lf 7189591663598632) (lf 15967659052196) (lf 15967659052196)) (node (lf 17071673) (lf 12937530972168) (lf 17071673) (lf 17071673)) (node (lf 120483) (lf 6909078220601380) (lf 120483) (lf 120483))) (node (node (lf 27824824975) (lf 51199006) (lf 27824824975) (lf 27824824975)) (node (lf 14910510631) (lf 7895891256059950) (lf 14910510631) (lf 14910510631)) (node (lf 20748875) (lf 12938336279564) (lf 20748875) (lf 20748875)) (node (lf 62772907) (lf 8315766725174314) (lf 62772907) (lf 62772907))) (node (node (lf 48049811) (lf 6415532250651664) (lf 48049811) (lf 48049811)) (node (lf 30689813) (lf 7895482428857416) (lf 30689813) (lf 30689813)) (node (lf 59089613) (lf 15968447265804) (lf 59089613) (lf 59089613)) (node (lf 31780407) (lf 12943991273528) (lf 31780407) (lf 31780407))) (node (node (lf 84643) (lf 39878680) (lf 84643) (lf 84643)) (node (lf 25685227179) (lf 15971281588260) (lf 25685227179) (lf 25685227179)) (node (lf 15422343712920) (lf 11427330935828) (lf 15422343712920) (lf 15422343712920)) (lf 206093))) (node (node (node (lf 20573393543) (lf 202089) (lf 20573393543) (lf 20573393543)) (node (lf 6556273527833738) (lf 7895340694935592) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 100933) (lf 6485212726839304) (lf 100933) (lf 100933)) (node (lf 64344805) (lf 16239841826852) (lf 64344805) (lf 64344805))) (node (node (lf 4464141) (lf 51179584) (lf 4464141) (lf 4464141)) (node (lf 12343849) (lf 13768354467894) (lf 12343849) (lf 12343849)) (node (lf 31864494795) (lf 13078728558604) (lf 31864494795) (lf 31864494795)) (node (lf 31869737645) (lf 12942112225322) (lf 31869737645) (lf 31869737645))) (node (node (lf 7612489329617032) (lf 14175560040464) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 33200369319) (lf 53538892) (lf 33200369319) (lf 33200369319)) (node (lf 6128983214411523140) (lf 5780426573490190) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 6777925770117435448) (lf 16792281999416) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 7394316839) (lf 11566095290398) (lf 7394316839) (lf 7394316839)) (node (lf 8809037429298330) (lf 14526160865322) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 108235) (lf 8597925945964564) (lf 108235) (lf 108235)) (lf 207143))))) (node (node (node (node (node (lf 5637) (lf 207147) (lf 5637) (lf 5637)) (node (lf 24607806119) (lf 23126890526) (lf 24607806119) (lf 24607806119)) (node (lf 17070637) (lf 16795916888106) (lf 17070637) (lf 17070637)) (node (lf 128667) (lf 8177087867297812) (lf 128667) (lf 128667))) (node (node (lf 20573393541) (lf 204141) (lf 20573393541) (lf 20573393541)) (node (lf 88621) (lf 34135407656) (lf 88621) (lf 88621)) (node (lf 28642218693) (lf 6485350165793800) (lf 28642218693) (lf 28642218693)) (node (lf 62245541) (lf 6485629070234662) (lf 62245541) (lf 62245541))) (node (node (lf 21242383) (lf 52528712) (lf 21242383) (lf 21242383)) (node (lf 17063441) (lf 28501911606) (lf 17063441) (lf 17063441)) (node (lf 31867640517) (lf 22045280268) (lf 31867640517) (lf 31867640517)) (node (lf 12885122300288046) (lf 8176266186360874) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 81563) (lf 7191375148781584) (lf 81563) (lf 81563)) (node (lf 25683644055) (lf 15421648453716) (lf 25683644055) (lf 25683644055)) (node (lf 32941386389) (lf 6625951021549582) (lf 32941386389) (lf 32941386389)) (node (lf 33355323) (lf 8387374836385852) (lf 33355323) (lf 33355323)))) (node (node (node (lf 83595) (lf 210235) (lf 83595) (lf 83595)) (node (lf 14103629349) (lf 13765120655390) (lf 14103629349) (lf 14103629349)) (node (lf 8471211551) (lf 15349992946744) (lf 8471211551) (lf 8471211551)) (node (lf 115423) (lf 6485628801799204) (lf 115423) (lf 115423))) (node (node (lf 11278859) (lf 210303) (lf 11278859) (lf 11278859)) (node (lf 28596749) (lf 7895478670761004) (lf 28596749) (lf 28596749)) (node (lf 8106588688450694) (lf 8597649457442824) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62770855) (lf 8597653483974694) (lf 62770855) (lf 62770855))) (node (node (lf 27955371144) (lf 10464704606224) (lf 27955371144) (lf 27955371144)) (node (lf 5516420955310408722) (lf 8952248670928954) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 27836386959) (lf 15965762901004) (lf 27836386959) (lf 27836386959)) (node (lf 62773993) (lf 8175442626375730) (lf 62773993) (lf 62773993))) (node (node (lf 57768084) (lf 34129116176) (lf 57768084) (lf 57768084)) (node (lf 16255315481) (lf 15352396292104) (lf 16255315481) (lf 16255315481)) (node (lf 126681) (lf 8175437794537486) (lf 126681) (lf 126681)) (node (lf 17557085609182) (lf 16380770442302) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 51712645) (lf 210255) (lf 51712645) (lf 51712645)) (node (lf 24874667685) (lf 27421874206) (lf 24874667685) (lf 24874667685)) (node (lf 34275686047) (lf 29985144912) (lf 34275686047) (lf 34275686047)) (node (lf 118501) (lf 8386134664569892) (lf 118501) (lf 118501))) (node (node (lf 6316368399) (lf 13422886408216) (lf 6316368399) (lf 6316368399)) (node (lf 12342823) (lf 14179586572334) (lf 12342823) (lf 12342823)) (node (lf 31329718981) (lf 8388192490790920) (lf 31329718981) (lf 31329718981)) (node (lf 16042568028328) (lf 8389845784776742) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 55913093) (lf 8947707548285968) (lf 55913093) (lf 55913093)) (node (lf 30696997) (lf 15421642156096) (lf 30696997) (lf 30696997)) (node (lf 13040392721) (lf 16242520911884) (lf 13040392721) (lf 13040392721)) (node (lf 8813030826419378) (lf 15966842966066) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 25461279) (lf 23125317656) (lf 25461279) (lf 25461279)) (node (lf 48582808) (lf 14526155098132) (lf 48582808) (lf 48582808)) (node (lf 25473609) (lf 5851895635134484) (lf 25473609) (lf 25473609)) (node (lf 209815) (lf 16798724450408) (lf 209815) (lf 209815)))) (node (node (node (lf 52240007) (lf 213345) (lf 52240007) (lf 52240007)) (node (lf 5370334616419582986) (lf 12529524829224) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 33341) (lf 18287171592) (lf 33341) (lf 33341)) (node (lf 28627557) (lf 8386959298296868) (lf 28627557) (lf 28627557))) (node (node (lf 23529856647) (lf 26218102830) (lf 23529856647) (lf 23529856647)) (node (lf 25681548943) (lf 45674542) (lf 25681548943) (lf 25681548943)) (node (lf 54367883) (lf 11702186289164) (lf 54367883) (lf 54367883)) (node (lf 14657821229) (lf 7331016616210474) (lf 14657821229) (lf 14657821229))) (node (node (lf 7656974857) (lf 23391656976) (lf 7656974857) (lf 7656974857)) (node (lf 5586648824694721558) (lf 30117249096) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 54891153) (lf 16793889441804) (lf 54891153) (lf 54891153)) (node (lf 66973415) (lf 8598480533620792) (lf 66973415) (lf 66973415))) (node (node (lf 11817509) (lf 14039205845016) (lf 11817509) (lf 11817509)) (node (lf 25416259227) (lf 16797525927972) (lf 25416259227) (lf 25416259227)) (node (lf 42523) (lf 11702208844820) (lf 42523) (lf 42523)) (lf 203041)))) (node (node (node (node (lf 34315) (lf 203057) (lf 34315) (lf 34315)) (node (lf 31052354215) (lf 7893277768440862) (lf 31052354215) (lf 31052354215)) (node (lf 97855) (lf 29975183402) (lf 97855) (lf 97855)) (node (lf 25475661) (lf 16237694343188) (lf 25475661) (lf 25475661))) (node (node (lf 22722978441) (lf 205711) (lf 22722978441) (lf 22722978441)) (node (lf 28596779) (lf 24472742956) (lf 28596779) (lf 28596779)) (node (lf 8036632798268098) (lf 11425720323080) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 8601235784829092) (lf 8315216432485414) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 8717) (lf 54101582) (lf 8717) (lf 8717)) (node (lf 17060369) (lf 47771702) (lf 17060369) (lf 17060369)) (node (lf 16247378252996) (lf 12941557517324) (lf 16247378252996) (lf 16247378252996)) (node (lf 62772943) (lf 8177090820087850) (lf 62772943) (lf 62772943))) (node (node (lf 41760403) (lf 8950593766330384) (lf 41760403) (lf 41760403)) (node (lf 8668436978558102) (lf 58781792) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 8600134121530516) (lf 6626088460504078) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 65922747) (lf 15968185143356) (lf 65922747) (lf 65922747)))) (node (node (node (lf 68101) (lf 209815) (lf 68101) (lf 68101)) (node (lf 14107824679) (lf 15414394388510) (lf 14107824679) (lf 14107824679)) (node (lf 17062196767) (lf 16797531170872) (lf 17062196767) (lf 17062196767)) (node (lf 115297) (lf 8174478674646052) (lf 115297) (lf 115297))) (node (node (lf 53288587) (lf 217471) (lf 53288587) (lf 53288587)) (node (lf 14645746189) (lf 30109909036) (lf 14645746189) (lf 14645746189)) (node (lf 14114132549) (lf 8175711867140104) (lf 14114132549) (lf 14114132549)) (node (lf 119401) (lf 8175715893671974) (lf 119401) (lf 119401))) (node (node (lf 47000211) (lf 10464719286288) (lf 47000211) (lf 47000211)) (node (lf 16655125669538) (lf 14595394670656) (lf 16655125669538) (lf 16655125669538)) (node (lf 7825252091006094) (lf 12668289180684) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 62511336) (lf 12668308058162) (lf 62511336) (lf 62511336))) (node (node (lf 25677346447) (lf 7188490004479000) (lf 25677346447) (lf 25677346447)) (node (lf 14963225) (lf 28362950668) (lf 14963225) (lf 14963225)) (node (lf 108183) (lf 7331287736023054) (lf 108183) (lf 108183)) (node (lf 8989227831901374) (lf 15969258885188) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 13491068014725) (lf 201041) (lf 13491068014725) (lf 13491068014725)) (node (lf 31321313959) (lf 15414400696350) (lf 31321313959) (lf 31321313959)) (node (lf 34275679903) (lf 32002343022) (lf 34275679903) (lf 34275679903)) (node (lf 117411) (lf 6908803342692388) (lf 117411) (lf 117411))) (node (node (lf 4865508142411944966) (lf 42807320) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 16539175) (lf 17478134038574) (lf 16539175) (lf 16539175)) (node (lf 8177645701663940) (lf 15961205821448) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29152811) (lf 16240110262310) (lf 29152811) (lf 29152811))) (node (node (lf 14430743) (lf 7189176125509648) (lf 14430743) (lf 14430743)) (node (lf 30702137) (lf 30096277568) (lf 30702137) (lf 30702137)) (node (lf 11828556983210000) (lf 13494268229644) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 32946899156) (lf 16791476693042) (lf 32946899156) (lf 32946899156))) (node (node (lf 25461265) (lf 12527377345560) (lf 25461265) (lf 25461265)) (node (lf 8202774059) (lf 14522669618212) (lf 8202774059) (lf 8202774059)) (node (lf 31765017) (lf 6625951826855956) (lf 31765017) (lf 31765017)) (lf 204041))) (node (node (node (lf 70153) (lf 220075) (lf 70153) (lf 70153)) (node (lf 25144679083) (lf 15415736565800) (lf 25144679083) (lf 25144679083)) (node (lf 33849913) (lf 6624438387743752) (lf 33849913) (lf 33849913)) (node (lf 30726757) (lf 13491062736932) (lf 30726757) (lf 30726757))) (node (node (lf 7258857692533894) (lf 51207214) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32128196263) (lf 8949636793922614) (lf 32128196263) (lf 32128196263)) (node (lf 14651005509) (lf 16237689055244) (lf 14651005509) (lf 14651005509)) (node (lf 12814616116631596) (lf 12667234316330) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 24870464137) (lf 8949356815739920) (lf 24870464137) (lf 24870464137)) (node (lf 24878343847) (lf 34143796296) (lf 24878343847) (lf 24878343847)) (node (lf 43603) (lf 16248963387404) (lf 43603) (lf 43603)) (node (lf 16271594041) (lf 14318380818488) (lf 16271594041) (lf 16271594041))) (node (node (lf 30781297317) (lf 28494047256) (lf 30781297317) (lf 30781297317)) (node (lf 33738815147) (lf 15349182918694) (lf 33738815147) (lf 33738815147)) (node (lf 113363) (lf 8597238751192084) (lf 113363) (lf 113363)) (lf 202021)))) (node (node (node (node (lf 75397) (lf 202035) (lf 75397) (lf 75397)) (node (lf 6415535501558918) (lf 7893827524258846) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17062723131) (lf 15971285258290) (lf 17062723131) (lf 17062723131)) (node (lf 115421) (lf 6485353923890212) (lf 115421) (lf 115421))) (node (node (lf 5921439234722948) (lf 211321) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8199099917) (lf 7261747651579948) (lf 8199099917) (lf 8199099917)) (node (lf 8036632797480068) (lf 8596687384761352) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27577927) (lf 8175028698899494) (lf 27577927) (lf 27577927))) (node (node (lf 21242377) (lf 58803808) (lf 21242377) (lf 21242377)) (node (lf 20899322943504) (lf 17479744651322) (lf 20899322943504) (lf 20899322943504)) (node (lf 6020685853485732934) (lf 16377544461324) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62770863) (lf 8600952555753514) (lf 62770863) (lf 62770863))) (node (node (lf 49100427) (lf 14175571057680) (lf 49100427) (lf 49100427)) (node (lf 94777) (lf 28364553770) (lf 94777) (lf 94777)) (node (lf 61017) (lf 6626363338413070) (lf 61017) (lf 61017)) (node (lf 17347436095) (lf 16380502006844) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 5511685) (lf 202053) (lf 5511685) (lf 5511685)) (node (lf 27546149) (lf 7191377027829790) (lf 27546149) (lf 27546149)) (node (lf 17062190623) (lf 15971287879740) (lf 17062190623) (lf 17062190623)) (node (lf 15491736383696) (lf 11704356328484) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 10346570253) (lf 13421542128656) (lf 10346570253) (lf 10346570253)) (node (lf 31859235493) (lf 12530315455534) (lf 31859235493) (lf 31859235493)) (node (lf 5912387943877872708) (lf 7331424369671176) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 12673603213496360) (lf 8598065800838182) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 76309) (lf 6555170228419600) (lf 76309) (lf 76309)) (node (lf 16020019) (lf 14183613110336) (lf 16020019) (lf 16020019)) (node (lf 107089) (lf 16241715602444) (lf 107089) (lf 107089)) (node (lf 61984976) (lf 8598067411450930) (lf 61984976) (lf 61984976))) (node (node (lf 15281266963598) (lf 10878109891608) (lf 15281266963598) (lf 15281266963598)) (node (lf 16257413673) (lf 28366627852) (lf 16257413673) (lf 16257413673)) (node (lf 102039) (lf 12938354128910) (lf 102039) (lf 102039)) (node (lf 17345856065) (lf 8600957656027216) (lf 17345856065) (lf 17345856065)))) (node (node (node (lf 10231303) (lf 217429) (lf 10231303) (lf 10231303)) (node (lf 31317117577) (lf 7189454224644136) (lf 31317117577) (lf 31317117577)) (node (lf 17480431525022) (lf 11425696716808) (lf 17480431525022) (lf 17480431525022)) (node (lf 118435) (lf 8386546981433380) (lf 118435) (lf 118435))) (node (node (lf 21378702983) (lf 15419376713758) (lf 21378702983) (lf 21378702983)) (node (lf 29130287) (lf 26889195566) (lf 29130287) (lf 29130287)) (node (lf 8177645701663880) (lf 11426502024204) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62248619) (lf 6697285597029418) (lf 62248619) (lf 62248619))) (node (node (lf 40185479) (lf 7189451003418640) (lf 40185479) (lf 40185479)) (node (lf 16009749) (lf 66649152) (lf 16009749) (lf 16009749)) (node (lf 30253883025) (lf 16380497262604) (lf 30253883025) (lf 30253883025)) (node (lf 32946899156) (lf 8316455798995000) (lf 32946899156) (lf 32946899156))) (node (node (lf 20003) (lf 14176633782296) (lf 20003) (lf 20003)) (node (lf 5660817894048293914) (lf 14524548673572) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 59093705) (lf 11289891981332) (lf 59093705) (lf 59093705)) (lf 199949))) (node (node (node (lf 4758337233296296964) (lf 209251) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 31590275755) (lf 7472853348814888) (lf 31590275755) (lf 31590275755)) (node (lf 101059) (lf 10188769732616) (lf 101059) (lf 101059)) (node (lf 30722597) (lf 14315696463908) (lf 30722597) (lf 30722597))) (node (node (lf 7259959083209862) (lf 51213370) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 16378768215182) (lf 47743030) (lf 16378768215182) (lf 16378768215182)) (node (lf 5984586550283113540) (lf 12254091692044) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62245581) (lf 8316453919946794) (lf 62245581) (lf 62245581))) (node (node (lf 12664958429320) (lf 8949631693648912) (lf 12664958429320) (lf 12664958429320)) (node (lf 25684176535) (lf 15420574711884) (lf 25684176535) (lf 25684176535)) (node (lf 108179) (lf 31708993548) (lf 108179) (lf 108179)) (node (lf 17345860153) (lf 8601229312710712) (lf 17345860153) (lf 17345860153))) (node (node (lf 8033879178167428) (lf 34131213336) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8809175004832938) (lf 14524550246442) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 114379) (lf 8597651068055572) (lf 114379) (lf 114379)) (lf 200999)))) (node (node (node (node (lf 75399) (lf 219445) (lf 75399) (lf 75399)) (node (lf 8104935922943110) (lf 7471889933956126) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8740691487) (lf 16797529598002) (lf 8740691487) (lf 8740691487)) (node (lf 49759) (lf 8385310030842916) (lf 49759) (lf 49759))) (node (node (lf 7048439728771718) (lf 219513) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 11815437) (lf 7262022529488940) (lf 11815437) (lf 11815437)) (node (lf 60658375) (lf 6627324605788168) (lf 60658375) (lf 60658375)) (node (lf 64869095) (lf 6627328632320038) (lf 64869095) (lf 64869095))) (node (node (lf 38083720) (lf 99960) (lf 38083720) (lf 38083720)) (node (lf 15494707) (lf 7895480549809210) (lf 15494707) (lf 15494707)) (node (lf 6020685853350202382) (lf 12667215434764) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34288293551) (lf 8601364872617002) (lf 34288293551) (lf 34288293551))) (node (node (lf 57750676) (lf 15412521648144) (lf 57750676) (lf 57750676)) (node (lf 31748663) (lf 14522662278152) (lf 31748663) (lf 31748663)) (node (lf 6165082517612825622) (lf 12251159356430) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 6886012573489609790) (lf 14319186124862) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 18098693) (lf 213321) (lf 18098693) (lf 18098693)) (node (lf 14963209) (lf 26885001246) (lf 14963209) (lf 14963209)) (node (lf 25684700831) (lf 15972899016766) (lf 25684700831) (lf 25684700831)) (node (lf 54885) (lf 6908391025828900) (lf 54885) (lf 54885))) (node (node (lf 9434640309819914) (lf 26210267152) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 31724755626) (lf 7894104549651502) (lf 31724755626) (lf 31724755626)) (node (lf 27030030985) (lf 8598474091169800) (lf 27030030985) (lf 27030030985)) (node (lf 61197993) (lf 13491331172390) (lf 61197993) (lf 61197993))) (node (node (lf 55913107) (lf 7469963909544976) (lf 55913107) (lf 55913107)) (node (lf 16016933) (lf 14596199980096) (lf 16016933) (lf 16016933)) (node (lf 13040393801) (lf 12943973445644) (lf 13040393801) (lf 13040393801)) (node (lf 65923827) (lf 8177091893829682) (lf 65923827) (lf 65923827))) (node (node (lf 17055257) (lf 11565289984024) (lf 17055257) (lf 17055257)) (node (lf 48589992) (lf 58523660) (lf 48589992) (lf 48589992)) (node (lf 25473621) (lf 13488109946894) (lf 25473621) (lf 25473621)) (node (lf 201607) (lf 16795503224912) (lf 201607) (lf 201607)))) (node (node (node (lf 43848327) (lf 214359) (lf 43848327) (lf 43848327)) (node (lf 15965644998792) (lf 7893279110618152) (lf 15965644998792) (lf 15965644998792)) (node (lf 17071673) (lf 13074970449928) (lf 17071673) (lf 17071673)) (node (lf 124611) (lf 8175715625236516) (lf 124611) (lf 124611))) (node (node (lf 27829019279) (lf 14041878648867) (lf 27829019279) (lf 27829019279)) (node (lf 14910510607) (lf 28499814446) (lf 14910510607) (lf 14910510607)) (node (lf 54368971) (lf 13075775757324) (lf 54368971) (lf 54368971)) (node (lf 65918635) (lf 8597241703982122) (lf 65918635) (lf 65918635))) (node (node (lf 41758343) (lf 6556269740055568) (lf 41758343) (lf 41758343)) (node (lf 10844766130430996) (lf 27701320776) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 30253882001) (lf 16243326221324) (lf 30253882001) (lf 30253882001)) (node (lf 33353331) (lf 8386961982651448) (lf 33353331) (lf 33353331))) (node (node (lf 85667) (lf 7895063669542936) (lf 85667) (lf 85667)) (node (lf 33738816187) (lf 15972892200996) (lf 33738816187) (lf 33738816187)) (node (lf 47691) (lf 6274520420209684) (lf 47691) (lf 47691)) (lf 208141))) (node (node (node (lf 22720877191) (lf 207209) (lf 22720877191) (lf 22720877191)) (node (lf 8245948290520738) (lf 14041353328680) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 11428729413) (lf 6625950216243208) (lf 11428729413) (lf 11428729413)) (node (lf 61196997) (lf 8601364067310628) (lf 61196997) (lf 61196997))) (node (node (lf 4464141) (lf 83520) (lf 4464141) (lf 4464141)) (node (lf 17063469) (lf 26891292726) (lf 17063469) (lf 17063469)) (node (lf 31863445189) (lf 14315683858444) (lf 31863445189) (lf 31863445189)) (node (lf 16317982808236) (lf 8175853869497386) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 14868143221896) (lf 15412515340304) (lf 14868143221896) (lf 14868143221896)) (node (lf 25683650215) (lf 34144844876) (lf 25683650215) (lf 25683650215)) (node (lf 6128138514200037396) (lf 10189575038990) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 6777925770117427256) (lf 6909218880781372) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 5298136284355380230) (lf 7470652983365662) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8809174868251802) (lf 14527771484202) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 128723) (lf 12939159435284) (lf 128723) (lf 128723)) (lf 208167))))) (node (node (node (node (node (lf 9733) (lf 208171) (lf 9733) (lf 9733)) (node (lf 23532490375) (lf 6415534129699870) (lf 23532490375) (lf 23532490375)) (node (lf 21723960603692) (lf 22850610730) (lf 21723960603692) (lf 21723960603692)) (node (lf 8811378329097370) (lf 14313548980244) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 22720877189) (lf 207213) (lf 22720877189) (lf 22720877189)) (node (lf 11818533) (lf 7189592200469548) (lf 11818533) (lf 11818533)) (node (lf 30789702341) (lf 7329775102217224) (lf 30789702341) (lf 30789702341)) (node (lf 64342725) (lf 6626366559638566) (lf 64342725) (lf 64342725))) (node (node (lf 4463113) (lf 17481633430600) (lf 4463113) (lf 4463113)) (node (lf 17062441) (lf 15417621921846) (lf 17062441) (lf 17062441)) (node (lf 15146256012484) (lf 11704602217484) (lf 15146256012484) (lf 15146256012484)) (node (lf 12886153764576302) (lf 8317003675764778) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 79507) (lf 7261743893483536) (lf 79507) (lf 79507)) (node (lf 33201942183) (lf 30120394836) (lf 33201942183) (lf 33201942183)) (node (lf 32939281045) (lf 8596275873204238) (lf 32939281045) (lf 32939281045)) (node (lf 66975475) (lf 13494283962428) (lf 66975475) (lf 66975475)))) (node (node (node (lf 99979) (lf 212283) (lf 99979) (lf 99979)) (node (lf 14963239) (lf 14039999610910) (lf 14963239) (lf 14963239)) (node (lf 17062196791) (lf 15972897443896) (lf 17062196791) (lf 17062196791)) (node (lf 114383) (lf 6626366291203108) (lf 114383) (lf 114383))) (node (node (lf 11279883) (lf 211867) (lf 11279883) (lf 11279883)) (node (lf 8199096845) (lf 27693980716) (lf 8199096845) (lf 8199096845)) (node (lf 102985) (lf 12662670913544) (lf 102985) (lf 102985)) (node (lf 64868007) (lf 12666697445414) (lf 64868007) (lf 64868007))) (node (node (lf 54600328) (lf 7047339124469776) (lf 54600328) (lf 54600328)) (node (lf 32664022707) (lf 48820282) (lf 32664022707) (lf 32664022707)) (node (lf 32132404879) (lf 16240641856524) (lf 32132404879) (lf 32132404879)) (node (lf 62773969) (lf 8316180115779634) (lf 62773969) (lf 62773969))) (node (node (lf 81439) (lf 5921852599843864) (lf 81439) (lf 81439)) (node (lf 17068585) (lf 15971274248200) (lf 17068585) (lf 17068585)) (node (lf 111255) (lf 8316175283941390) (lf 111255) (lf 111255)) (node (lf 17557085600958) (lf 16793087305790) (lf 17557085600958) (lf 17557085600958)))) (node (node (node (lf 43330181) (lf 215375) (lf 43330181) (lf 43330181)) (node (lf 22726658697) (lf 27690310686) (lf 22726658697) (lf 22726658697)) (node (lf 25683648159) (lf 16798746208360) (lf 25683648159) (lf 25683648159)) (node (lf 120549) (lf 8597240898675748) (lf 120549) (lf 120549))) (node (node (lf 10611335695) (lf 13424765463576) (lf 10611335695) (lf 10611335695)) (node (lf 16539179) (lf 14591905005614) (lf 16539179) (lf 16539179)) (node (lf 31325522569) (lf 8599298724896776) (lf 31325522569) (lf 31325522569)) (node (lf 120427) (lf 8600952018882598) (lf 120427) (lf 120427))) (node (node (lf 14588969297028) (lf 6063276210278416) (lf 14588969297028) (lf 14588969297028)) (node (lf 30696981) (lf 28485658688) (lf 30696981) (lf 30696981)) (node (lf 13040390673) (lf 16792278822924) (lf 13040390673) (lf 13040390673)) (node (lf 125557) (lf 8601228507404338) (lf 125557) (lf 125557))) (node (node (lf 17052177) (lf 7893276963134488) (lf 17052177) (lf 17052177)) (node (lf 95803) (lf 16246155302932) (lf 95803) (lf 95803)) (node (lf 31769177) (lf 5992633124538388) (lf 31769177) (lf 31769177)) (node (lf 198921) (lf 16386944457836) (lf 198921) (lf 198921)))) (node (node (node (lf 43855495) (lf 215393) (lf 43855495) (lf 43855495)) (node (lf 5372024291182269986) (lf 24471694376) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 33849917) (lf 5217063493704712) (lf 33849917) (lf 33849917)) (node (lf 30724709) (lf 8598065532402724) (lf 30724709) (lf 30724709))) (node (node (lf 27824823943) (lf 13767291998254) (lf 27824823943) (lf 27824823943)) (node (lf 32128196267) (lf 34136980526) (lf 32128196267) (lf 32128196267)) (node (lf 61707915) (lf 12251944200204) (lf 61707915) (lf 61707915)) (node (lf 25028547102764) (lf 8175441552633898) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 14955017) (lf 6556819495873552) (lf 14955017) (lf 14955017)) (node (lf 5588619561984091174) (lf 8952250549977160) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 59089553) (lf 26340263948) (lf 59089553) (lf 59089553)) (node (lf 66973367) (lf 13493747091512) (lf 66973367) (lf 66973367))) (node (node (lf 26497573) (lf 27420301336) (lf 26497573) (lf 26497573)) (node (lf 33738290859) (lf 28362997796) (lf 33738290859) (lf 33738290859)) (node (lf 63051) (lf 6486176410133524) (lf 63051) (lf 63051)) (lf 205089)))) (node (node (node (node (lf 4650039322884967428) (lf 207153) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 31048683143) (lf 8948808938970142) (lf 31048683143) (lf 31048683143)) (node (lf 8740697655) (lf 14524552343602) (lf 8740697655) (lf 8740697655)) (node (lf 24422989) (lf 16787450161172) (lf 24422989) (lf 24422989))) (node (node (lf 27017945737) (lf 209263) (lf 27017945737) (lf 27017945737)) (node (lf 8199099941) (lf 25009615916) (lf 8199099941) (lf 8199099941)) (node (lf 7473132551373956) (lf 6626362533106696) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 118375) (lf 8596691411293222) (lf 118375) (lf 118375))) (node (node (lf 21242381) (lf 55658068) (lf 21242381) (lf 21242381)) (node (lf 10700453347086352) (lf 14043757707322) (lf 10700453347086352) (lf 10700453347086352)) (node (lf 16247379040964) (lf 13491315428364) (lf 16247379040964) (lf 16247379040964)) (node (lf 62772911) (lf 14316501770282) (lf 62772911) (lf 62772911))) (node (node (lf 41760395) (lf 7895337473710096) (lf 41760395) (lf 41760395)) (node (lf 8668024526163094) (lf 17484844953696) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 8599858840176788) (lf 8596413312158734) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 65918651) (lf 8601229849581628) (lf 65918651) (lf 65918651)))) (node (node (node (lf 3412485) (lf 222127) (lf 3412485) (lf 3412485)) (node (lf 14103629321) (lf 21237891102) (lf 14103629321) (lf 14103629321)) (node (lf 8470158879) (lf 28368240696) (lf 8470158879) (lf 8470158879)) (node (lf 33866321) (lf 8315216164049956) (lf 33866321) (lf 33866321))) (node (node (lf 44906123) (lf 219519) (lf 44906123) (lf 44906123)) (node (lf 25412589221) (lf 45150252) (lf 25412589221) (lf 25412589221)) (node (lf 10890807817) (lf 8316449356544008) (lf 10890807817) (lf 10890807817)) (node (lf 16267907625) (lf 8316453383075878) (lf 16267907625) (lf 16267907625))) (node (node (lf 47001235) (lf 20438855696) (lf 47001235) (lf 47001235)) (node (lf 16654588003474) (lf 15420031537216) (lf 16654588003474) (lf 16654588003474)) (node (lf 8389164252632206) (lf 13080607613964) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32005804240) (lf 8597929972496434) (lf 32005804240) (lf 32005804240))) (node (node (lf 25677344399) (lf 7258858749180952) (lf 25677344399) (lf 25677344399)) (node (lf 31748649) (lf 29973563404) (lf 31748649) (lf 31748649)) (node (lf 126687) (lf 8175712672446478) (lf 126687) (lf 126687)) (node (lf 17347441249) (lf 16244136794180) (lf 17347441249) (lf 17347441249)))) (node (node (node (lf 69127) (lf 206161) (lf 69127) (lf 69127)) (node (lf 31317118601) (lf 30106239006) (lf 31317118601) (lf 31317118601)) (node (lf 13150432353438) (lf 32804503668) (lf 13150432353438) (lf 13150432353438)) (node (lf 120551) (lf 7331015810904100) (lf 120551) (lf 120551))) (node (node (lf 4866635143709728266) (lf 51195928) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 12340751) (lf 7472854154121262) (lf 12340751) (lf 12340751)) (node (lf 7614145052117128) (lf 16236083730440) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62773995) (lf 8601364335746086) (lf 62773995) (lf 62773995))) (node (node (lf 14433815) (lf 7892863572529168) (lf 14433815) (lf 14433815)) (node (lf 14961173) (lf 58769472) (lf 14961173) (lf 14961173)) (node (lf 54894285) (lf 14318905096204) (lf 54894285) (lf 54894285)) (node (lf 64349412) (lf 6697974670850104) (lf 64349412) (lf 64349412))) (node (node (lf 19799807111184) (lf 24467500056) (lf 19799807111184) (lf 19799807111184)) (node (lf 8471209515) (lf 15347303339044) (lf 8471209515) (lf 8471209515)) (node (lf 59093717) (lf 6696320571557908) (lf 59093717) (lf 59093717)) (lf 206089))) (node (node (node (lf 9804456457) (lf 197987) (lf 9804456457) (lf 9804456457)) (node (lf 23533541003) (lf 22580068392) (lf 23533541003) (lf 23533541003)) (node (lf 33849913) (lf 7328125834763272) (lf 33849913) (lf 33849913)) (node (lf 28625477) (lf 8177090014781476) (lf 28625477) (lf 28625477))) (node (node (lf 7259957204161670) (lf 26221248570) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32123997839) (lf 14592978747446) (lf 32123997839) (lf 32123997839)) (node (lf 10891856397) (lf 16787446966284) (lf 10891856397) (lf 10891856397)) (node (lf 25028545517612) (lf 6909079025907754) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 29165431433) (lf 12801166832656) (lf 29165431433) (lf 29165431433)) (node (lf 24878343831) (lf 27702369356) (lf 24878343831) (lf 24878343831)) (node (lf 109267) (lf 16798721298444) (lf 109267) (lf 109267)) (node (lf 17345866345) (lf 8389848200695864) (lf 17345866345) (lf 17345866345))) (node (node (lf 30780246661) (lf 15413595389976) (lf 30780246661) (lf 30780246661)) (node (lf 25145726619) (lf 16795915839526) (lf 25145726619) (lf 25145726619)) (node (lf 113355) (lf 12251964662804) (lf 113355) (lf 113355)) (lf 207141)))) (node (node (node (node (lf 83589) (lf 205107) (lf 83589) (lf 83589)) (node (lf 8104935923207842) (lf 8949358694788126) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8740695599) (lf 15972895871026) (lf 8740695599) (lf 8740695599)) (node (lf 58043085) (lf 6626091413294116) (lf 58043085) (lf 58043085))) (node (node (lf 7047339141565572) (lf 213369) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14645746219) (lf 7472853885685804) (lf 14645746219) (lf 14645746219)) (node (lf 20746823) (lf 11700598232072) (lf 20746823) (lf 20746823)) (node (lf 27577895) (lf 8386134933005350) (lf 27577895) (lf 27577895))) (node (node (lf 21242377) (lf 58820192) (lf 21242377) (lf 21242377)) (node (lf 20899322941456) (lf 7895068232945722) (lf 20899322941456) (lf 20899322941456)) (node (lf 6020121941324106766) (lf 16789862894604) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 66969295) (lf 15965769224234) (lf 66969295) (lf 66969295))) (node (node (lf 49624725) (lf 27686640656) (lf 49624725) (lf 49624725)) (node (lf 17068599) (lf 14521856968712) (lf 17068599) (lf 17068599)) (node (lf 45591) (lf 8174475721856014) (lf 45591) (lf 45591)) (node (lf 6886012574028586078) (lf 16792818870332) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 9705989) (lf 206149) (lf 9705989) (lf 9705989)) (node (lf 7661177353) (lf 7261745772531742) (lf 7661177353) (lf 7661177353)) (node (lf 5730834862954798110) (lf 16246165788732) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 30257297624) (lf 6486178557617188) (lf 30257297624) (lf 30257297624))) (node (node (lf 9432437527680004) (lf 26210238480) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 25278370980) (lf 7049404735319086) (lf 25278370980) (lf 25278370980)) (node (lf 5911824443228325896) (lf 8175849306094600) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 12674634408824872) (lf 13079014308902) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 22295061) (lf 10877021469712) (lf 22295061) (lf 22295061)) (node (lf 14968357) (lf 15420568410176) (lf 14968357) (lf 14968357)) (node (lf 10892384841) (lf 16379155080204) (lf 10892384841) (lf 10892384841)) (node (lf 124531) (lf 13080624921650) (lf 124531) (lf 124531))) (node (node (lf 15281266961550) (lf 21246262296) (lf 15281266961550) (lf 15281266961550)) (node (lf 16257413657) (lf 28368203788) (lf 16257413657) (lf 16257413657)) (node (lf 126615) (lf 8175850111400974) (lf 126615) (lf 126615)) (node (lf 26405624660032) (lf 15970869497936) (lf 26405624660032) (lf 26405624660032)))) (node (node (node (lf 10235399) (lf 218453) (lf 10235399) (lf 10235399)) (node (lf 31321313929) (lf 23129511976) (lf 31321313929) (lf 31321313929)) (node (lf 17480430476446) (lf 11700575672328) (lf 17480430476446) (lf 17480430476446)) (node (lf 124651) (lf 8597653215539236) (lf 124651) (lf 124651))) (node (node (lf 23526186631) (lf 26213937182) (lf 23526186631) (lf 23526186631)) (node (lf 29122063) (lf 7895341500241966) (lf 29122063) (lf 29122063)) (node (lf 8177645701662856) (lf 12251138890764) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65920747) (lf 7330604299346986) (lf 65920747) (lf 65920747))) (node (node (lf 48050839) (lf 7259819748120592) (lf 48050839) (lf 48050839)) (node (lf 30702117) (lf 14045648296008) (lf 30702117) (lf 30702117)) (node (lf 54894225) (lf 16792815695884) (lf 54894225) (lf 54894225)) (node (lf 64342228) (lf 8386824543696952) (lf 64342228) (lf 64342228))) (node (node (lf 22051) (lf 15413589082136) (lf 22051) (lf 22051)) (node (lf 5660817894048289818) (lf 15349182394404) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 59093657) (lf 6274245542300692) (lf 59093657) (lf 59093657)) (lf 203021))) (node (node (node (lf 4758337233298133510) (lf 199017) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 31586604683) (lf 7895065817026600) (lf 31586604683) (lf 31586604683)) (node (lf 102083) (lf 5851894024521736) (lf 102083) (lf 102083)) (node (lf 26511909) (lf 15964963917860) (lf 26511909) (lf 26511909))) (node (node (lf 74257) (lf 30107549760) (lf 74257) (lf 74257)) (node (lf 16380782793870) (lf 17479207780406) (lf 16380782793870) (lf 16380782793870)) (node (lf 5984022775292528652) (lf 12666410125324) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62245549) (lf 8386822664648746) (lf 62245549) (lf 62245549))) (node (node (lf 14863981684872) (lf 13763241607184) (lf 14863981684872) (lf 14863981684872)) (node (lf 33201943223) (lf 30118297676) (lf 33201943223) (lf 33201943223)) (node (lf 109141) (lf 31977430028) (lf 109141) (lf 109141)) (node (lf 16267915833) (lf 16242526181432) (lf 16267915833) (lf 16267915833))) (node (node (lf 15690632610948) (lf 6133646834028574) (lf 15690632610948) (lf 15690632610948)) (node (lf 8809175004832922) (lf 14525087119402) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 128735) (lf 12664281526292) (lf 128735) (lf 128735)) (lf 202023)))) (node (node (node (node (lf 83591) (lf 220469) (lf 83591) (lf 83591)) (node (lf 86569) (lf 12803060560926) (lf 86569) (lf 86569)) (node (lf 17062723119) (lf 28366667826) (lf 17062723119) (lf 17062723119)) (node (lf 48719) (lf 8596416264948772) (lf 48719) (lf 48719))) (node (node (lf 7048439728771716) (lf 199555) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 28596773) (lf 7895341231806508) (lf 28596773) (lf 28596773)) (node (lf 52792967) (lf 6697693350490120) (lf 52792967) (lf 52792967)) (node (lf 61198023) (lf 6697697377021990) (lf 61198023) (lf 61198023))) (node (node (lf 27955371144) (lf 34142485624) (lf 27955371144) (lf 27955371144)) (node (lf 30174771) (lf 7895892866672698) (lf 30174771) (lf 30174771)) (node (lf 28105873039) (lf 12942094390284) (lf 28105873039) (lf 28105873039)) (node (lf 34288291503) (lf 16790402951210) (lf 34288291503) (lf 34288291503))) (node (node (lf 29577262228) (lf 30102568976) (lf 29577262228) (lf 29577262228)) (node (lf 8739122729) (lf 15349175054344) (lf 8739122729) (lf 8739122729)) (node (lf 111315) (lf 6627325411094542) (lf 111315) (lf 111315)) (node (lf 6885977045520137278) (lf 15968453578814) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 18106885) (lf 216393) (lf 18106885) (lf 18106885)) (node (lf 27554345) (lf 8950595645378590) (lf 27554345) (lf 27554345)) (node (lf 34275686071) (lf 16797532743742) (lf 34275686071) (lf 34275686071)) (node (lf 51779) (lf 7330603494040612) (lf 51779) (lf 51779))) (node (node (lf 9434640309031940) (lf 42803216) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 16243074880676) (lf 8949635720180782) (lf 16243074880676) (lf 16243074880676)) (node (lf 28104298121) (lf 13487304640520) (lf 28104298121) (lf 28104298121)) (node (lf 61197001) (lf 8177090283216934) (lf 61197001) (lf 61197001))) (node (node (lf 40184453) (lf 7892176377756688) (lf 40184453) (lf 40184453)) (node (lf 16016917) (lf 15420836846656) (lf 16016917) (lf 16016917)) (node (lf 13040393745) (lf 13081412923404) (lf 13040393745) (lf 13040393745)) (node (lf 64349875) (lf 14317575512114) (lf 64349875) (lf 64349875))) (node (node (lf 25443865) (lf 7189177199251480) (lf 25443865) (lf 25443865)) (node (lf 48589976) (lf 14522663851022) (lf 48589976) (lf 48589976)) (node (lf 23374409) (lf 16236889036814) (lf 23374409) (lf 23374409)) (node (lf 203659) (lf 16248968632424) (lf 203659) (lf 203659)))) (node (node (node (lf 52236935) (lf 217431) (lf 52236935) (lf 52236935)) (node (lf 15967659052168) (lf 23397948456) (lf 15967659052168) (lf 15967659052168)) (node (lf 33343) (lf 14311925749768) (lf 33343) (lf 33343)) (node (lf 124579) (lf 8316453114640420) (lf 124579) (lf 124579))) (node (node (lf 23529856651) (lf 14041901471788) (lf 23529856651) (lf 23529856651)) (node (lf 25681548967) (lf 15416548180014) (lf 25681548967) (lf 25681548967)) (node (lf 61709003) (lf 16374323223564) (lf 61709003) (lf 61709003)) (node (lf 61707947) (lf 12254917452842) (lf 61707947) (lf 61707947))) (node (node (lf 48053911) (lf 11976533105680) (lf 48053911) (lf 48053911)) (node (lf 10844766130423828) (lf 7895894745720904) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 54893201) (lf 16793084132364) (lf 54893201) (lf 54893201)) (node (lf 33353271) (lf 8598068216757304) (lf 33353271) (lf 33353271))) (node (node (lf 87715) (lf 13764327936024) (lf 87715) (lf 87715)) (node (lf 25416263339) (lf 16383598451748) (lf 25416263339) (lf 25416263339)) (node (lf 63069) (lf 6485626654315540) (lf 63069) (lf 63069)) (lf 197903))) (node (node (node (lf 22722974343) (lf 209257) (lf 22722974343) (lf 22722974343)) (node (lf 8245123388097674) (lf 30108860456) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5840188786643076100) (lf 7329637663262728) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61196965) (lf 16377280781348) (lf 61196965) (lf 61196965))) (node (node (lf 10876100109) (lf 99904) (lf 10876100109) (lf 10876100109)) (node (lf 12343825) (lf 7895342573983798) (lf 12343825) (lf 12343825)) (node (lf 29717011141) (lf 15964957591564) (lf 29717011141) (lf 29717011141)) (node (lf 122479) (lf 8316591358901290) (lf 122479) (lf 122479))) (node (node (lf 14868143220872) (lf 19358842896) (lf 14868143220872) (lf 14868143220872)) (node (lf 25683650199) (lf 7895895551027278) (lf 25683650199) (lf 25683650199)) (node (lf 6128983214411523092) (lf 5851894829828110) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 6777925770114281528) (lf 8316593774820412) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 5299825684777029154) (lf 7892865451577374) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 96829) (lf 15971283161130) (lf 96829) (lf 96829)) (node (lf 108187) (lf 8598063384919060) (lf 108187) (lf 108187)) (lf 197931))))) (node (node (node (node (node (lf 5639) (lf 198961) (lf 5639) (lf 5639)) (node (lf 31050257063) (lf 6556271619103774) (lf 31050257063) (lf 31050257063)) (node (lf 49641133) (lf 28364570666) (lf 49641133) (lf 49641133)) (node (lf 113245) (lf 15962816434196) (lf 113245) (lf 113245))) (node (node (lf 27015844485) (lf 209261) (lf 27015844485) (lf 27015844485)) (node (lf 16013867) (lf 7893279647489068) (lf 16013867) (lf 16013867)) (node (lf 28641168005) (lf 8174200038640648) (lf 28641168005) (lf 28641168005)) (node (lf 64342693) (lf 7330054006658086) (lf 64342693) (lf 64342693))) (node (node (lf 4463113) (lf 53560908) (lf 4463113) (lf 4463113)) (node (lf 11817489) (lf 30112530486) (lf 11817489) (lf 11817489)) (node (lf 16245767640260) (lf 12254360128524) (lf 16245767640260) (lf 16245767640260)) (node (lf 12886153763527726) (lf 8598478654572586) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 79499) (lf 13763254194192) (lf 79499) (lf 79499)) (node (lf 6697699689188502) (lf 8952252160589908) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 8600134121530564) (lf 11289086674958) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66975467) (lf 14318917689404) (lf 66975467) (lf 66975467)))) (node (node (node (lf 99987) (lf 199997) (lf 99987) (lf 99987)) (node (lf 10767881) (lf 14177439088670) (lf 10767881) (lf 10767881)) (node (lf 8471207455) (lf 16246164740152) (lf 8471207455) (lf 8471207455)) (node (lf 130783) (lf 6696735035905060) (lf 130783) (lf 130783))) (node (node (lf 40705675) (lf 213375) (lf 40705675) (lf 40705675)) (node (lf 14645746213) (lf 28499290156) (lf 14645746213) (lf 14645746213)) (node (lf 10890808901) (lf 6909074462504968) (lf 10890808901) (lf 10890808901)) (node (lf 60657319) (lf 6909078489036838) (lf 60657319) (lf 60657319))) (node (node (lf 13380115) (lf 7188076613873680) (lf 13380115) (lf 13380115)) (node (lf 32662972051) (lf 14045636759616) (lf 32662972051) (lf 32662972051)) (node (lf 32132402831) (lf 16790399767564) (lf 32132402831) (lf 32132402831)) (node (lf 62771921) (lf 8386548860481586) (lf 62771921) (lf 62771921))) (node (node (lf 16530959) (lf 10878095211544) (lf 16530959) (lf 16530959)) (node (lf 17068569) (lf 15972884860936) (lf 17068569) (lf 17068569)) (node (lf 108231) (lf 12663476219918) (lf 108231) (lf 108231)) (node (lf 17557083503806) (lf 14319991431236) (lf 17557083503806) (lf 17557083503806)))) (node (node (node (lf 51718789) (lf 216399) (lf 51718789) (lf 51718789)) (node (lf 31317118629) (lf 7895889108576286) (lf 31317118629) (lf 31317118629)) (node (lf 34275684015) (lf 16798749354088) (lf 34275684015) (lf 34275684015)) (node (lf 124645) (lf 12254112146468) (lf 124645) (lf 124645))) (node (node (lf 10615529999) (lf 14044985595928) (lf 10615529999) (lf 10615529999)) (node (lf 12342799) (lf 15416541872174) (lf 12342799) (lf 12342799)) (node (lf 29180138121) (lf 14311938367496) (lf 29180138121) (lf 29180138121)) (node (lf 29153899) (lf 15965232353318) (lf 29153899) (lf 29153899))) (node (node (lf 77335) (lf 6133644954980368) (lf 77335) (lf 77335)) (node (lf 16020005) (lf 55617600) (lf 16020005) (lf 16020005)) (node (lf 11827525788405776) (lf 24729645068) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 16271074901) (lf 16241720875058) (lf 16271074901) (lf 16271074901))) (node (node (lf 25440785) (lf 12527362665496) (lf 25440785) (lf 25440785)) (node (lf 8471737907) (lf 29969416212) (lf 8471737907) (lf 8471737907)) (node (lf 25473561) (lf 6274108103346196) (lf 25473561) (lf 25473561)) (node (lf 200969) (lf 16799261321324) (lf 200969) (lf 200969)))) (node (node (node (lf 52252295) (lf 217441) (lf 52252295) (lf 52252295)) (node (lf 5372023466279846922) (lf 12804388058152) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 33849917) (lf 5780013451320328) (lf 33849917) (lf 33849917)) (node (lf 27576901) (lf 13078745873444) (lf 27576901) (lf 27576901))) (node (node (lf 27829018247) (lf 15416559452206) (lf 27829018247) (lf 27829018247)) (node (lf 32123999887) (lf 12806267106358) (lf 32123999887) (lf 32123999887)) (node (lf 8247326714725514) (lf 12664262633484) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 12814616116631596) (lf 8316179042037802) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 20574972553) (lf 7893825645210640) (lf 20574972553) (lf 20574972553)) (node (lf 5588619561984091158) (lf 52490312) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 7895689420968080) (lf 16795500060684) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 64868023) (lf 8177092699136056) (lf 64868023) (lf 64868023))) (node (node (lf 5263725831013024772) (lf 7895888303269912) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 25684698795) (lf 29973610532) (lf 25684698795) (lf 25684698795)) (node (lf 63003) (lf 6697282644239380) (lf 63003) (lf 63003)) (lf 198949)))) (node (node (node (node (lf 69253) (lf 208177) (lf 69253) (lf 69253)) (node (lf 31052357287) (lf 6556821374921758) (lf 31052357287) (lf 31052357287)) (node (lf 8740697647) (lf 15349186064434) (lf 8740697647) (lf 8740697647)) (node (lf 59095765) (lf 5992772710976548) (lf 59095765) (lf 59095765))) (node (node (lf 27022140041) (lf 218023) (lf 27022140041) (lf 27022140041)) (node (lf 6051088909) (lf 45121580) (lf 6051088909) (lf 6051088909)) (node (lf 8036082504795268) (lf 7330049980126216) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 29151847) (lf 11704624763942) (lf 29151847) (lf 29151847))) (node (node (lf 21242381) (lf 55674452) (lf 21242381) (lf 21242381)) (node (lf 20899322943528) (lf 15418152484922) (lf 20899322943528) (lf 20899322943528)) (node (lf 106063) (lf 15965226028044) (lf 106063) (lf 106063)) (node (lf 66969319) (lf 8319477576945706) (lf 66969319) (lf 66969319))) (node (node (lf 49102491) (lf 27418204176) (lf 49102491) (lf 49102491)) (node (lf 8668436978551958) (lf 34150087776) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 8600133718083732) (lf 11426525629454) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17488499299514) (lf 16243063052348) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 9703941) (lf 198981) (lf 9703941) (lf 9703941)) (node (lf 14963237) (lf 41451550) (lf 14963237) (lf 14963237)) (node (lf 17062194735) (lf 29978853432) (lf 17062194735) (lf 17062194735)) (node (lf 6345578553394901072) (lf 8385584908751908) (lf 6345578553394901072) (lf 6345578553394901072))) (node (node (lf 53302923) (lf 205185) (lf 53302923) (lf 53302923)) (node (lf 31855040165) (lf 34136456236) (lf 31855040165) (lf 31855040165)) (node (lf 14112033289) (lf 8386818101245960) (lf 14112033289) (lf 14112033289)) (node (lf 12674634408839240) (lf 8597928361883686) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 47003283) (lf 5921851526102032) (lf 47003283) (lf 47003283)) (node (lf 16655124874386) (lf 26875039808) (lf 16655124874386) (lf 16655124874386)) (node (lf 8389164252630158) (lf 14317562913804) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 62511312) (lf 12943185967154) (lf 62511312) (lf 62511312))) (node (node (lf 15277104901262) (lf 7469964983286808) (lf 15277104901262) (lf 15277104901262)) (node (lf 31748633) (lf 28364526604) (lf 31748633) (lf 31748633)) (node (lf 114327) (lf 8316450161850382) (lf 114327) (lf 114327)) (node (lf 17347441217) (lf 16381575748676) (lf 17347441217) (lf 17347441217)))) (node (node (node (lf 3936775) (lf 211285) (lf 3936775) (lf 3936775)) (node (lf 24874666633) (lf 8952244912832542) (lf 24874666633) (lf 24874666633)) (node (lf 17480431529134) (lf 32807649396) (lf 17480431529134) (lf 17480431529134)) (node (lf 124647) (lf 8175440747327524) (lf 124647) (lf 124647))) (node (node (lf 21378702987) (lf 17480959458328) (lf 21378702987) (lf 21378702987)) (node (lf 29122087) (lf 7895066622332974) (lf 29122087) (lf 29122087)) (node (lf 8177095005538440) (lf 16373522684936) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 65919723) (lf 16789866080294) (lf 65919723) (lf 65919723))) (node (node (lf 40185491) (lf 11564230922256) (lf 40185491) (lf 40185491)) (node (lf 30700069) (lf 17484844941376) (lf 30700069) (lf 30700069)) (node (lf 54894281) (lf 15968178829324) (lf 54894281) (lf 54894281)) (node (lf 64349396) (lf 6909080904955960) (lf 64349396) (lf 64349396))) (node (node (lf 19804102078480) (lf 25004373016) (lf 19804102078480) (lf 19804102078480)) (node (lf 5658706694147429402) (lf 14523743364132) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 56994505) (lf 7329639273875476) (lf 56994505) (lf 56994505)) (lf 208137))) (node (node (node (lf 4757210232804084740) (lf 200035) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 31587130027) (lf 44073000) (lf 31587130027) (lf 31587130027)) (node (lf 66113) (lf 9776452869128) (lf 66113) (lf 66113)) (node (lf 28625445) (lf 8388196248887332) (lf 28625445) (lf 28625445))) (node (node (lf 7259959083474570) (lf 15419384053818) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32128196239) (lf 15417615614006) (lf 32128196239) (lf 32128196239)) (node (lf 14651005453) (lf 19897788428) (lf 14651005453) (lf 14651005453)) (node (lf 62248653) (lf 7331291494119466) (lf 62248653) (lf 62248653))) (node (node (lf 29173822101) (lf 7894100523119632) (lf 29173822101) (lf 29173822101)) (node (lf 33200369331) (lf 7895895282591820) (lf 33200369331) (lf 33200369331)) (node (lf 108227) (lf 31172120588) (lf 108227) (lf 108227)) (node (lf 17345866297) (lf 8600954434801720) (lf 17345866297) (lf 17345866297))) (node (node (lf 11842341913732) (lf 30104666136) (lf 11842341913732) (lf 11842341913732)) (node (lf 33737762475) (lf 29974134822) (lf 33737762475) (lf 33737762475)) (node (lf 128733) (lf 6627326216400916) (lf 128733) (lf 128733)) (lf 208165)))) (node (node (node (node (lf 99973) (lf 211253) (lf 99973) (lf 99973)) (node (lf 8104385361822854) (lf 12803045880862) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8740695583) (lf 16246163167282) (lf 8740695583) (lf 8740695583)) (node (lf 113365) (lf 7329778860313636) (lf 113365) (lf 113365))) (node (node (lf 7048438653193348) (lf 214393) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14641550861) (lf 7895066353897516) (lf 14641550861) (lf 14641550861)) (node (lf 19172871) (lf 7330599735944200) (lf 19172871) (lf 19172871)) (node (lf 29150759) (lf 8597241167111206) (lf 29150759) (lf 29150759))) (node (node (lf 41489) (lf 17484854656096) (lf 41489) (lf 41489)) (node (lf 20899322417168) (lf 26892341306) (lf 20899322417168) (lf 20899322417168)) (node (lf 6020685853485732878) (lf 22313716748) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 66969263) (lf 8601227433662506) (lf 66969263) (lf 66969263))) (node (node (lf 58030741) (lf 7895887229528080) (lf 58030741) (lf 58030741)) (node (lf 14970409) (lf 15346490689544) (lf 14970409) (lf 14970409)) (node (lf 60999) (lf 6486175604827150) (lf 60999) (lf 60999)) (node (lf 6886012574028577854) (lf 8176268870715454) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 18094597) (lf 209221) (lf 18094597) (lf 18094597)) (node (lf 14107824677) (lf 7895064474849310) (lf 14107824677) (lf 14107824677)) (node (lf 5733016363415919646) (lf 28369289276) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 30257297616) (lf 6626916047021092) (lf 30257297616) (lf 30257297616))) (node (node (lf 9434636550935556) (lf 14044983498768) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 16243074880676) (lf 7893829671742510) (lf 16243074880676) (lf 16243074880676)) (node (lf 28104298181) (lf 13074987777032) (lf 28104298181) (lf 28104298181)) (node (lf 12674634408300584) (lf 8176265649489958) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 40184467) (lf 7047751441333264) (lf 40184467) (lf 40184467)) (node (lf 14968341) (lf 27411912768) (lf 14968341) (lf 14968341)) (node (lf 13040393805) (lf 16791473513484) (lf 13040393805) (lf 13040393805)) (node (lf 30729779) (lf 8176267260102706) (lf 30729779) (lf 30729779))) (node (node (lf 7824008685366414) (lf 6133646028722200) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 24878338713) (lf 28369254412) (lf 24878338713) (lf 24878338713)) (node (lf 8670640303869078) (lf 8598062579612686) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 199555) (lf 16245747406928) (lf 199555) (lf 199555)))) (node (node (node (lf 37556871) (lf 221525) (lf 37556871) (lf 37556871)) (node (lf 12667110115464) (lf 11979754331176) (lf 12667110115464) (lf 12667110115464)) (node (lf 17071677) (lf 12662652016648) (lf 17071677) (lf 17071677)) (node (lf 120515) (lf 12666429009956) (lf 120515) (lf 120515))) (node (node (lf 23529857679) (lf 42810398) (lf 23529857679) (lf 23529857679)) (node (lf 6319525391) (lf 7895478939196462) (lf 6319525391) (lf 6319525391)) (node (lf 104011) (lf 12663457324044) (lf 104011) (lf 104011)) (node (lf 62772939) (lf 8175029235770410) (lf 62772939) (lf 62772939))) (node (node (lf 41758355) (lf 23123220496) (lf 41758355) (lf 41758355)) (node (lf 30702101) (lf 27432884296) (lf 30702101) (lf 30702101)) (node (lf 54893257) (lf 25266518028) (lf 54893257) (lf 54893257)) (node (lf 33354359) (lf 8597930777802808) (lf 33354359) (lf 33354359))) (node (node (lf 26147) (lf 20432584728) (lf 26147) (lf 26147)) (node (lf 25685227187) (lf 15349987703844) (lf 25685227187) (lf 25685227187)) (node (lf 56988313) (lf 8596414117465108) (lf 56988313) (lf 56988313)) (lf 204045))) (node (node (node (lf 4758337233298133508) (lf 201065) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 25144678027) (lf 7473128226723880) (lf 25144678027) (lf 25144678027)) (node (lf 104131) (lf 6274106492733448) (lf 104131) (lf 104131)) (node (lf 62247653) (lf 8601226628356132) (lf 62247653) (lf 62247653))) (node (node (lf 2285640201) (lf 30115938368) (lf 2285640201) (lf 2285640201)) (node (lf 16380782791822) (lf 7895067696074806) (lf 16380782791822) (lf 16380782791822)) (node (lf 28105348805) (lf 12941289080844) (lf 28105348805) (lf 28105348805)) (node (lf 62233261) (lf 8597928898754602) (lf 62233261) (lf 62233261))) (node (node (lf 14868143221908) (lf 14038120562704) (lf 14868143221908) (lf 14868143221908)) (node (lf 24878337687) (lf 8952251086848076) (lf 24878337687) (lf 24878337687)) (node (lf 15725791765) (lf 32782739468) (lf 15725791765) (lf 15725791765)) (node (lf 6777925770117435480) (lf 16379965135928) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 15691169481860) (lf 6555859302240286) (lf 15691169481860) (lf 15691169481860)) (node (lf 8809175004828826) (lf 14525355555882) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 114331) (lf 7331288541329428) (lf 114331) (lf 114331)) (lf 204071)))) (node (node (node (node (lf 99975) (lf 210231) (lf 99975) (lf 99975)) (node (lf 10767909) (lf 25005945886) (lf 10767909) (lf 10767909)) (node (lf 17062723103) (lf 29977280562) (lf 17062723103) (lf 17062723103)) (node (lf 65119) (lf 11429478419492) (lf 65119) (lf 65119))) (node (node (lf 71179) (lf 201607) (lf 71179) (lf 71179)) (node (lf 16013837) (lf 14041890199596) (lf 16013837) (lf 16013837)) (node (lf 60661447) (lf 7331012052807688) (lf 60661447) (lf 60661447)) (node (lf 61197991) (lf 7331016079339558) (lf 61197991) (lf 61197991))) (node (node (lf 27955371144) (lf 66684542) (lf 27955371144) (lf 27955371144)) (node (lf 15492627) (lf 15418158792762) (lf 15492627) (lf 15492627)) (node (lf 28105870991) (lf 13079533868044) (lf 28105870991) (lf 28105870991)) (node (lf 34288279215) (lf 6627330242932786) (lf 34288279215) (lf 34288279215))) (node (node (lf 57768090) (lf 8952243033784336) (lf 57768090) (lf 57768090)) (node (lf 8739122713) (lf 14525078206472) (lf 8739122713) (lf 8739122713)) (node (lf 114393) (lf 6908800389902350) (lf 114393) (lf 114393)) (node (lf 34291441343) (lf 16243331487806) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 39129733) (lf 212301) (lf 39129733) (lf 39129733)) (node (lf 27546121) (lf 7262020650440734) (lf 27546121) (lf 27546121)) (node (lf 25684696735) (lf 29980426302) (lf 25684696735) (lf 25684696735)) (node (lf 54887) (lf 8175028430464036) (lf 54887) (lf 54887))) (node (node (lf 9434640309819908) (lf 51191824) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 31724755620) (lf 13767268139054) (lf 31724755620) (lf 31724755620)) (node (lf 31327621829) (lf 8177086256685064) (lf 31327621829) (lf 31327621829)) (node (lf 61196969) (lf 8388196517322790) (lf 61196969) (lf 61196969))) (node (node (lf 55915157) (lf 10877036149776) (lf 55915157) (lf 55915157)) (node (lf 30702131) (lf 27680349248) (lf 30702131) (lf 30702131)) (node (lf 13040392777) (lf 14318368223244) (lf 13040392777) (lf 13040392777)) (node (lf 64874163) (lf 8389847395389490) (lf 64874163) (lf 64874163))) (node (node (lf 17055249) (lf 7892864646271000) (lf 17055249) (lf 17055249)) (node (lf 24878076056) (lf 16795909548046) (lf 24878076056) (lf 24878076056)) (node (lf 31765077) (lf 8601361114520590) (lf 31765077) (lf 31765077)) (node (lf 205711) (lf 8601373194116200) (lf 205711) (lf 205711)))) (node (node (node (lf 39657095) (lf 207763) (lf 39657095) (lf 39657095)) (node (lf 15967659051144) (lf 12529510149160) (lf 15967659051144) (lf 15967659051144)) (node (lf 33849919) (lf 15961199482888) (lf 33849919) (lf 33849919)) (node (lf 8530729332999330) (lf 8597928093448228) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 27824823947) (lf 45172268) (lf 27824823947) (lf 27824823947)) (node (lf 23533014671) (lf 30110433326) (lf 23533014671) (lf 23533014671)) (node (lf 53843595) (lf 19092478988) (lf 53843595) (lf 53843595)) (node (lf 8812479994762410) (lf 6627329169190954) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 48049799) (lf 7189588442373136) (lf 48049799) (lf 48049799)) (node (lf 93751) (lf 28506630216) (lf 93751) (lf 93751)) (node (lf 59089609) (lf 25534954508) (lf 59089609) (lf 59089609)) (node (lf 66973427) (lf 13081430228024) (lf 66973427) (lf 66973427))) (node (node (lf 91811) (lf 26883428376) (lf 91811) (lf 91811)) (node (lf 25416263323) (lf 16385209064484) (lf 25416263323) (lf 25416263323)) (node (lf 47643) (lf 8315214016566292) (lf 47643) (lf 47643)) (lf 215327))) (node (node (node (lf 27017941639) (lf 199021) (lf 27017941639) (lf 27017941639)) (node (lf 8245948021818506) (lf 8952246255009832) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 5840189336398889988) (lf 8174062599686152) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64346853) (lf 16789597644836) (lf 64346853) (lf 64346853))) (node (node (lf 4464137) (lf 34142485568) (lf 4464137) (lf 4464137)) (node (lf 17063465) (lf 27428165686) (lf 17063465) (lf 17063465)) (node (lf 31864494789) (lf 16239836547084) (lf 31864494789) (lf 31864494789)) (node (lf 17074789935) (lf 8598066337709098) (lf 17074789935) (lf 17074789935))) (node (node (lf 79387) (lf 37781520) (lf 79387) (lf 79387)) (node (lf 33201942195) (lf 15420843147342) (lf 33201942195) (lf 33201942195)) (node (lf 29181184661) (lf 5992632319232014) (lf 29181184661) (lf 29181184661)) (node (lf 6777925769845846072) (lf 13081967098940) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 5299825134215644166) (lf 22590017566) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17070651) (lf 16246161070122) (lf 17070651) (lf 17070651)) (node (lf 128715) (lf 13076598389780) (lf 128715) (lf 128715)) (lf 199979))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x54996616898d981bc516150904f81b991d202c43a187900e4048f6e3dd8ffa413a11664787ba2029951845cd92132611381598e20ec808a47183ee3239f9a1af8d0e6628256197a11265487ba1eb991e659a0ee22c993d844c69622b993e1b49965471e056638843a0ec8506471991e844993e12184a283a990a806997e1afa0e234a9f9a3fe8ffe4008e6a39e8f6e3dd8f7a662900e3f990e233283fe0048c8236499821599952231861d844e11281598e20eca1167e68e7a6628696846611f3678da23026117471991e843a0e23fe8f6e403a112845a11b2039951845c50610e88c2187610f843991d844d1c6647850681598e209583b2821865266286be83a993e1a5995215998ba660814636484d23fe8ffe3db8f764038fe6836a10f806858a1bd9965836d93e09583b21978e8232d8652022843a84386f68369965843c6be5d0974664283f602680a601498da053c156053a1070cb8c0983ae0ea64751c781598e209583b21569952471a086194998a1a5993e1b4996622b9621471c55a65483d61418256022843a0ec87ce1f787da13584e2139996622b91c632d8e7a014998a026869664f8486128990a65f859634a83fe187a0e73f8913a40351c7654996622b8942662869664f8486642859656449430ec9f9a659825602297425d1894247188ee3028b063a951c732f80521088cbe0148ece0af871d250c3b27e6825602297425d184861b686de1db990a0a285962c091c62db8cbe2508051815e056647a0fa15683d683960ff01084e219760fb0eca0fa3228c8e343998a1ab99521ee865e01084fd83ec3b20fb8022009a0fa1978caa13f60fb09987ba1f699521ab998a80f8c2e0d060c362e80220ec853e151995266087ba8306057815a06314498b9815e0621afa0fa83f998a1a8993e128997e1308486806990a10ea1063418d12815998265c89e262e610b4038621841cd2a0ec83ee0098056024865a62e997232aa06627489e237d998183fc3b23438e7a0fb802619660fb13085060f5a0fa64f8486128a01a65fa0fe6608d9233184ca840cffa3db90fe7f060ff159a0e765486ae83d48cb232998d818c4c210ea06283ea0e664f60fb0f586a283dd98a83cce7a3a6606383b993e1a486a2654a06266260ef130a0eb10ea0e712184a2642a01a65f8d2a0fe8fe63dd8ffe838d8ba837c14614484c5818c43a0ec8d0e39e83ee009802e015809282198ba65c87ae0518512659858a1318ffa3ff8f6e3dd900e3f9a062642848664fa0db22c861d818c3fa3468d2e8188cbe66189e23669981835cfe640ad13e3ff4f7f3df9029834c3b20fb60cf82e8fa1813c3b281360cb2398092344891d831c8e60248d1224860c336984fd82fc3b233e83e182ed13a3fe4a1b00c84f9283ca1a2f68a0d82dc8e6249805230ca0b326f8a1182bc03624e828a2eb89a582adfee0d060a7375817a828d10a827d0be3ec609b2e7a09730b8b15822e08a3fe60933eaa08f4489065822cf6e818608739e865d820c3b20f7607f0ec809234483e581ed10281dd1223f551bb46e866e1a0993e63e83ee0f884a212191b665f607336e815e13f606f1ee9951542cd0e39e865e00983ed529c15235591ba0fb8c8a34184fa1738e5946dd50a6428d5611494a634a858246d91ba00980560f698ba812a06664785ce396a06b3698df5819c1468188f6e3f88ffa0fe84c61af86361e2865264b60633e88179817cf7a4388c81542d90a46e950a816e01a166859e63699860548db213e60573308d066608d92132a0533738ffa44e90fd813c7ae19486560098c8e0fb604b62e98da08f81f64a960473078b9a3196043278966d078c3aa02985ae0ff41df0778032078603f39e8ea14dcd8fa65486a663847671d987421da937180ec3be0c2831219760370288d2a0ff52630d3926180cc3be7fb8052095833580bc30e80ac15e30260270558c09808c1523698501807cd463668e4141ed11e41e601b64285866474ac33118ba62b08c65805c1a68026013114843e63f600f0a28335802c3060d760073129fd9261c98625c8b6d800c3be1f3865e32a84f57ffcf1a3c58cbd7fedfbe0db89ab0c68051267c9aa2d0899d7fdc8e62c28d0a2494daf0ec8d120fb4dab36b8daa3025ff339c8e997fbc30a0c380517facbae0bd5fe74318d6f45090a135acd6e31c8d697f8c31a05849eb26c89e97f7c9c62985fdb24c8a5d7f5cf123d35fd33c48e821975fcf36c85017f2ceca2295fc713c84fa0c48db60becdba30242e70be8b4a0b950971f1815a13f47e7418913e42547e31f98c061f85fc33648dc97efc2ae0c5836d7eec5da10d5fb70c783617ecc72a20686361b35faf18d87fe1ad545b0ba82ee045877549fd45a49f94960df933549fc3860e5927d516d45a5a583824be53674d9945a5a5837a4eb53674d994960dd93d97eac3060d85fa77e9874e1cc95e17e9d3ae1ca93954d9c3920e193657e8ccb23229f9f02283ed7e6c2561965f970e883cd) (ReplayFast.packedGroup 6 0x23083de002878a20448c30f7800a0ec85063e1991e293992e230993e12184a2806997e3dd995215998ba66081463648cc684084cd3ddc78a1e499661b486561948e7a095998a1ab98e1230ca4e64b83de002878a0ec88c2660856665486921a598e26628f6f095a085230c726293992e3e1991e14183de002878a0ec8d92230995262e81463ec998a1a898e2095865284384ce3fe8ffe3db8f764038fe68364fb3293992e0f5a0f1293cf8664785060f7800a18d8796654856662e99820518d923ec993e19c998a19b98e20f785063e1800a18d991e1e5995262e81461599982364879a65983d20f583b25d097468158fee123997e3318dce43f8f6e3fe84ce163859263699860308d467ee87061c28a4d3fbd91e364843a642a01a1338ffa3ff8f6e3dd90fe3f983fa31c8dcd3ecd91e10e8486128990a806997e34a83fa83584cd3e1c3d2141843a0f7800a157855a660995262e88c264b867a471a00219f8636638993e6628486128a056642997e34a83fa3318ff63decdda250cf8644348c30f7800a1ff843a1e283b2250825663886ae1a4998a64f8e7a12184a2195990a65f86be1b488c1250c3de00287fe10e878a0eca086194998a1af869664f848612886d2642997e230d96634a8596818861d1f6d13a3f843df0ec83a60ea83ae642991e64b83de121993e3de83d615699521a4869623098e266282568218e7a13884e613587ce1f787da2504f7b0e9990a0f7848664f83ae64b83aa64783b283e98e202282560fb8c8e343865e66287ba1a599510f7c3aa64783b20f783da341855e0f843df0eb992e0ea991e0ec850683083dd0f6c01220283da662400b0ec800a3de850681b83e13e0c54662e4f7b00283b23de8d060f883ea159808a65498e21ab867a662a0f264b4f7b0028012662880a0f6991e18e99823358dd665c98ba05189e281484d1375c3b20248d120fa48cb2788dd5202c01266299820eca07e0f883de65c8c8633e801e022997e62e8a0e63889e2812868a1a891b6396992e64f86d67ee463b004998a66083b23628d8e364998664783da81f83de65c802213e98ba28385ce278a0490f6d9820ec855a65498ba1a5867e1ab993e64b98e202282560fa8c8e33e8d127e6865e65f997228386d61b484d6278990a0f69965004d9820ec8d0e0f883ea009802e015809202298ba65c8a0e63889e20048d8a3638d92661991e15699521a4867a64f992e39ea0861968cbe1f384d61b58d32659990a65f83db114859652c40136608cda27888e23438dce440910a3de8f824198fb22408aea05e8146647855a654867a80f992d002c43a202992e816800a64f866619b86724718d4265498e2662991e14183d2159a0e262e99823fe8ffe3648f6e3dd900e43f8fe6815861e373872a31c8cc60fe997e1239909002c3da002855e1288e65002c00a128997e121990a34aa05a202992e10e991e83aa0e218e8ffe3dd8fe60ff801223299823318fed232c43a81683da647a0e23fe8f6e0028566654900e232861d0f6c00a128997e121990a34aa05a202992e10e83b28458022009805602483da02298ba65c98e22388cce19e868a654998a408991e83ba0de819863a40089d22788f7a66090e23208d8a37d5023093997233388e234a91ba36984fe37d87b227499661b083fa3f88fe63db8f76417902224086462ba8e6a3a851bb65c98ba6608a0e27891b9845c00a128997e121990a34aa05a202992e0ec83ee3308d063448d0e660997266288e239b8fee439991d818d0160fe94a73de8fe9439c3b20fb8d1265c8d0666098ba28389e2529a0493fbe116364900a3dfcc823e190e5002c00a371e062647400b14184a265f84866428d2a816880a64b843a0eca112002998637183ee3228cc23418d1234384fe6609972662854236388e239b995232087b243799663dd86c23f983f9371e11214184a265f84866428d2a816880a64b843a0ec83da02298ba638854614f868a0939982654998a36984fe1ec99661b08e9a0fe8e6a3fb8f7e191400b8448506121990a816880a64b843a0ec8db213e85ce17298da65980a61b083f63f88fe63db8f7641790ea3dc9022437800a0fb8056024808a62e99726388142238824e006400b128997e121990a34a880a64b843a3308d063448d0e660997266288e239b8d6232086463a48dc60028901844c5060ec80220fba06f62e8d061519981816c80a64b83b2160a06e1418d4264f84868169909350c3b219b86726388d42662606f202992e0eca002647a01a121848e64f997e199866e19c9952638998a0228d0e0fb856662e99820518cc636484d23fe8f6e43f8dce815c9d22789ff665c600316083b2471993e12184a2642859e16699866368db205484fa1578e653f2d1163f251c70ec866619b867265498e2662855a350c08a34383ed293ceaa2c08b0a2db899e23a80c62938d42251480b0eca056638808a09591c67e883ee3238d067e6865e660a11281b880a160a10e13ea002)) (q (ReplayFast.packedGroup 6 0x117843e64f990a1b88775131c01664b800a63e83a2371990a16e85d6174991e66198da14285b640091223f586821a198e266284c63308cea7e750230e88fd63fa83ce00083f5371d022647858200298fa0e88dc683098ba051821605a8faa3e8912244e8fd63fe83ce31d84cd371cdc6408c01664b800a63e85ca6618d2e4088fe244e90fe3f3a066661801664b800a63e83a219d99521ec9ff66608cde3638dce0f389d201e94b17fdc5622044017005a1210f7c3de3f44017005993e00298fa7fda1266475ff7846a102659858a1e287c21ef800a63e850a005993e11783a21a6869e638998a8309ff60f38fce44e8ffa838612f33f8df57fdc00a63e97425d19ff5840c01664f800a63e87ae840612b0568c097fdccea3379972660808e3e19ff5849c7ba8404a1b3518db22868435848c01664f800a63e869a1a798e26628f6f0ef8f6d16dcd9616d814a133611b005993e002a10263e611702f8b6d844c256194c3be194610f05285ae13361031a3995183ec0ce10b60f70a2a0ef30b833d83acc7e373608b82e8fcd41ad0be41a605b07a8169806c7da3f360030ef8c8e19653733238caa37d51bb33f8e99413ccf23a648af34d8cbd1dfc93a01440732388aee23f401700298fa005843e642843a1b583be119997e34f843203280ce00d97425d1865a3238e7e2db877e2eb8d85005c3be00298fa0e8904e1b593721e291ba16088ae647850a806a0ea10c8496800997e01c8e6a1318fce44e8ffa436a08a005814a66185da63644c700298fa0e8a05901cc00a63e850a16083be0e89f9a83b98e2661807217683ce6368fce052913a3fe84c583ac00a63e8c9e3518d3e661997e334a0ed806c78a030a0ea6368e7a806998922bd04e4dc91ba160800a63e85ba1ee9966654853222b51bb1e286d60ef800a63e91ba83a842610d8496351997e6618cd283b991e1ee87ce654996614c85a622b60ef0ef800a63e83a2142859236584ca40091223f583ce01c9f9a63860eb1b5a0db0ef80361966063052a08946ec78a1b583be3278e7a10d998a03098da806991e1ee91b9806c00a63e8ce60e8858e142814a13190024488fd681640173658d1e005537341386d60ef800a63e86561948e7a095998a1ac98e122bd37222b8fd20f7861d413c3be642904e160859a806859e16598da66199660548db21f38501413c00a63e83a2413913a3f3a06e800a05b81883cd4dcc00a63e83a21fe85321aa998a39ea05a6608cde0f3937201e99723428b0a3a8605b0ef8e7a816800a63e83a25d0974633fa0c20f3937233a8cd27e6997265f86de239808e2c2898624860c300298fa818c06a62e504f642a06241360a705081f605a60633fe8fe20ef800a63e83a21afa0621b483f631c8c7e34b9966000800e0299986636a06e0f384ce3f4991e44f8db2173815240485021ee995222b861d81bc00a63ea06714d98b9413d90a0ef800a63ea066194865a39e998a413800a63e878a0e8a06e64787ba1aa995181bcffa3f884ca1318c7e00383fd819cffa0ef800a63e8256638a06e819800a63ea0a6413c532142904d829c78a00298fa0e884ca829606f00298fa0958ffa3f8990a0e88c7e0ff800e81b878a822a0a764787ba4dc608b0e8850a131606f00298fa09598e20efa0671958e7a1ac9989818c00a63e83a21af86d6642843e0fe605b1b6825a196605733ca0f1812cb9e2db600300298fa3308ce683d5f9f65c950b2c28ea952cd97200298fa1a08686638998a471c08e7fd51bb0ed800a63e99524dc86761aa992e66286d639e9f99005c4ce0058c8146dd01643cd12243c43230c98322014510f25289d2832510308598b9439c3e205a50e344f8fa5419d00252981e1409c5a618750230e985820fe83fe1b080a665985c66364fef36d8c09240c8e23388aee2404fb30ec9f9d3e1ca0627d8c093e0d02644890010fac3b233e83e9293c0662934f773418d430ec83e9293c21605a49270318b6d230c8e624946430338b6d004cd920ea8146278801118ec0c210b43ef18983e33e983df44f90110f6c3b20f8401381484cd002c3b20f7800a1e283ee19085060f683ea009863a6628012821855e159992e6478796654463b0fb83b20f683ea02298e262e805600986421418dd665c83de002878a1a286ae64b9952194855a159a10e647998218e8146278a08a13343db62e864214183ee34183da647998218e8cc2375997201b8146202c9e282946430fb83b20f88d066608f8220243ef0f7800a1e283b223083ee64f8d4264b864266286a23e146430ec95090fbc8c20f7800a1e283b21908d0e0fb8026022a086638992e19e88126544643128997e23083de00283b2662864264b8a4e6548f761ab991e3ec98e1190c4a265f8cca121990a34a88c210e83de00283b219086361a298e202283ee3418d1266099722388fb2647a01a36483fa3208fe644f90dd3ecdfa202283de002878a0ec84fe84490e53e1d8e202282560fb8c8e1974a4f) (ReplayFast.packedGroup 6 0x418d13e4184fd344f8fd1420d11e42050b744c90b543ed13244b50334509031411d14a4115057415911942fd05643e506f415906d426d0be4264f9b42f8f99437d1164574c8344e8c81436d13a4444fbb44e8fb9320d0da32050bb4378c812cdd0ba2cd50b742d8b35865cd2a100c3a61006193010865d852c3060a883613cdcc3e3cd4fff3138ffd2adcc462ad61472eba149821ca9e8514f8b2b68f89240c07624045b70ea85b518ec3b618e57433149741802cc5280260230eea0217f7c3be8215fd73139fd57f4cc4a7f75fcf0ef9fd164bc3ba7f349172398915248c8e62484e872b88e85425c3ba42542632b982610f9c3b20f944330ed843110dc3b610d44f30ee84f131bcc4631b4c633118c6110bc3b610b442b0ed8429109c3b61094b1f2b68b1d2c4cada2c44b1b2b68b19273c8ee273491b2398919247c8e62474a573128a55251c8ea25145030ee850113dc3ba13d44ff0ee84fd13ec3ba13e4a5b3128a59294cc4a2944a5f3128a5d298cc4a2984f573138f553d1cc4e3d14f4f3138f4d005c01664b465f0ef865d198c3be198465b0ef8659195c3be1955f9b0ef9f990dacc520da435f314835d0d8cc520d84f4b3138f493d4cc4e3d4471321d8711636cebe63660730eea0717efcc527ef618f0149102862c29e0ba59733099971861cc266606183099833585fc30685ec2ba222836f314836d7eacc527ea61772f7833985cc26685bcc320cd616b01f8132859c0360a2616306ba15f0c7887e0d9cc520d95f9f7e78ef5856cc4e0ae88927ea4fff3b18ffd855cc2e0a18335854cb6a0bb550b1a886b272450a3314950941fc8f2266507724a89ea25a907641f49674288965069c19e0698051853cac604682ea2d989a5852c2a204682e9851ce327f6553b29a9539451d14a30f91463cb61433c18c3e2128eba3cb613f3138e2a3d18f4e2d88eca22681b6647486b314889221a613b3148e2a06c8f462d8991d84dd08641c5fdb31481d27f64af72b58af531acc4631a4987313898584cc48264061270b998fb0ba82aa1dd50d724c98f942ad0d642a5087452908552cc3ba52c4f732b68f713f8c8863138fe1848cc523f85fb73149fb5846e09a3bd471331482ba0c7836d1c3c70e2da8711840c27e0aa8ba20bb60fb2f78be21fa50533149051261c87a26160e329081dd5d1cbe22f49745830c11a7fa59733119971826cd6e44a60977fb833581bca66092606704180f201460631d4a0473a48ef5805cada826504b450904940fd14a40f526330b926138dce366625f9f4c8912542cd14a42c8b35662cebe3b18cbd661cada82559833118abe2e98c61319cbaa3118c262b28c6565fd156423d11e42359732b28c6d659cc522219fb564fcae2302591f2aa8a5d3f0d05a3f04ab73088ab6319590b1aa9c8d410d13241058fb38a8a51638cf0e3c28cbd636cae23c28e8562ecc4e3c488863d54b172b68b152c3cada2c350d343590d104ecc4e2258e2e3d4413704d801e04e4e3b38d8e3a32f47333848e1e32f46cf1cc86cd5d1c2ba0d857430ada015542c31a067835d52ccda613e532345291454a2cc3e3ae88323cb526309f8339440c27a09b8051428d0a241dd14241d505321d82ba7ed50230a882ed3ffcd323d14ffb43490d644d4feb0aa8eca1c54fe30a89fb53e9cc4681143cf01e83cd3e2cb9e30b8b113dccc2a2418b113c9c0e23f8913a3e24c7b3538d4a2db49873c4886b3b28f49131c3b61dd86f22db8d4e83e43cb32a8cb2097865d006c00a63ea06644084c665988ba00684c66598582005992e00298fa0e8886a63683ca64285da16f99866478d9613286c33ff913e40486250f2c6c210f861a40591220f2902121bcd0a542486b00684c66598582005992e00298fa663834e261900e44e8ffa414886e21a8f261b0998664285c2818991d261c582189401b1319966005992e1e6991e00685be00298fa62e853663681f601a85822618626404913e3e9a0a5261c00a63e84c60069966005992e1e6991e16f823e62e853663681f631e843a117993e119997e34f8f72170882220987766608d3e62e97425d186ee1bc898665c8a0e27892723fa9321261ccf62618d853facf56301836d3dcd8da659801664b879a64783ba1e399521e29746369856242584fe00c84321bb836e4984c7b1319966005992e1e6991e00685be63698ba07d800a63e806a14d823e1e399520e88c7a0f38cde334866a660997e64f8562125928931ec4c6659801664b879a647801a16f98da62e81f600298fa14d858218fcfd244f9012188401b1319966005992e1e6991e160800a63e83a264286c210f801a63685ce6618d2e0fe8fe244e8fce62e800a63e843e005992e0e8853601a83ce1a086863308cea6389f9e662401b00298fa642843e005992e13199661b085820e880a60fd8fe23f9913a44f8fce3dca06e18f98ba01a81420f38c7a00643cb31c83a23fa83ca0fe4fd73278e99371ccaa3a644c7131843a00298fa))) (q (q (ReplayFast.packedGroup 6 0x72d85366a759fb14f853267e5c4b38a8ace399454b01f8131149c5261529a3a14899ed152c52e71245276a89cba1479de5146c51a149854a716451b692851a67f5c4b1549c498fac54677e50af1449a5540ed0ae40e86b98f9da021519ced6f5c6867064ffb681854673c4efb3fe8ef96f2cdb213d5b8f6f29bd672286a26e35bd71a7869a6f55bcb7949bca1ac9c698f8e3e27959e963b89e858f8e3e27a08ede79163e33b98eda79463df144850a67963db68c853671063d734183d9317cd4631763d38cb9f958f3cc1e2e68c698f2cf4e3d48ec6638610f3aba10d8f1cc1630d63c33258cba3a663bf3058a7e30d63bb07281be01463b73998a4239563b302280922c463af30b8b0d8eace2a2aa8e618e9cb9e8ae63a30c4833d8e7ce7a46e62e31958e828b8639b3a68d0a2c44a5f2978a5a2d98c020db4f732e78f71368cda2273495325490b186dc4fa36c8da6397434730b82860d14f3b37f892a26ca1b63ce41a78d781a583bdfee83b41a706989ab8d7836a0d982b626a63976628f518e4c1a206a80518e3c30e0c2a38b04280f601443330cc8be20d14e373d28e363d363872a78e2a3986383047a3598dfcc8e195637b2aa81b2090424704782458ddcd668dcd0be3f7636f10d84b58dacf0645163670c783658d8cb4a2d989a18cac11e8ca63073aba3058d7c3160ab83618d6cac609242630c582618d5ccd20f7635335980e23e690f58d3c9b228b634b0f599898d1cbfe3d361ab0ada1a98d0c1ae0d9633f15fa02215a633b41c89698b1ce2e3954c23308a2c58b2c30a19446b72bea2ca1ad633714d9cfd8ccdf7679e8686739632f81d8fa98cacd822b1899d8c9e326142853614c9a398c9e326678853e7126327144850e67b632314285366936167007a1658c7c08a8c6cd0e834631700880420a253cf2e293cd3dacc5a3da631302388c18c3c1b609153cf2df8b964f3630b3068af934dcd3a34d8b6d2e3d3d22e397053a8cd0e3a863073d6a3018b4c3aa14283cd642e2d28c1990a797630719f868673062d373fa2d27ca51474518c358c0cc1287c62ff09582898bec2026e062f72dfa2f33a48c1a87c4af723d8af58bacb7e8ba62ef3bd8ffb3fe8c358bace9287c62e73ab8eb258462e339f8f498b7ce7e7e662db00884f98b5caa231b62d319d9e958b3cc320cf62cb42a90358b1cab231b56073a496058b0ce924f56177301a17540ad02a40462bf3018bde0cd62bb24c8a9e26962b7048876e0aa9fe93e2c90e0a18f898acc94237362af38b8f51451d14643062ab4338a318a9caba08f62a30088129279cb7a279629f05480518a6cdb217084f98a5ca862a295218a4c8ee302628f38b9fd58a2c8f2282628738a8a517c0c8f67c062832da836d89fd8e23d1627b3ab8ef589dc40612c62733668cbd1facf121fa626f82488f989ad06e3f762672eaa259898cd02247431b0c681be0d7625f2518b6d896cc2631a609b2bca09a3bb625726f8a15894ce763a6624f1cd8ef5892cf123d5624724c8a51890c2a60ba623f04682e588ecb4688dcb6a0ba62333008a1188bcd0a248622b24aa0b5431cc122dd8a7e23d90c5889c9223408a11888c1ba0718051317c0c2317621f30ca1ad886c1160b962170a890a25d09101884c64a3a1620f34488c1882c2a2802433b2f58339881cb6a0bd50cf42390cd880c2a20bd618f0a9a18d87fc0b612c61fb2d88a6187dc8920d861f38468af987bce2e3d561eb072a009879cc260cf61e32da8361877c2ba80261db0ae8eca2248715875cbfe28561d302b8129873c886872cf123d24f2b2f28f29385c9c23858a51871c07e04a507f41f8af136ad98a3d14a4b36a8a4a27361c326f8a0986fc92a28a50bb35890ba43b61bb02189192b0cc262b0550b0af95097f9dfe62bc61b765f8a25279c8f62bd89e642090a5866cc123a4a19986cca3265f8f31431caf635b90c630d496730688f62598af586bc3060cd61ab0ab8051869c35e0c7889d868cd0a2474eab8268af13a7ceaa3238e9d0f7df960f7862d867ccd27e5619b30d9fe62be614f0c1a13f30b8335098c2ae098613b3518435843cf0630f60ff3b28f49837ccf62474daf0248dad82dc9b228960af023891d80dc4061c3601327c8c097fecfda827817d7f1c1327eec07e0218b117ebc2be647c0ba2db550b0ac8051457c08e82d514b84ea13d450c01e82b513f3149ff944ec3ba7f151332eba14d004c52e004512f1ca9fad448c6ae54250d72a790d5447cc4a64743cf33a83cd446c3a68434a1b0ee8a19445c44e8045113011a0fd416c45a80d4f2f0eaa0dd0fdc3a60fd4c5f0ed9fb9191c3ae19143ff0e983fd0fec3a60fe44cf0ea84cd134c3aa13444cb0ea84c923ec8e223e48ff23888fd28acc3a28a4afb2b58af92bccad62bc4c3730d8c5d30fcc3e3cb435331083513cccc3e3cc4f2b30f8f293cecc3e3ce4a3730e8a3528ccc3a28c4a2730e8a2528bcc3a28b503b41690393e4d1223e450bb44f90b9) (ReplayFast.packedGroup 6 0x96cc3865c265af8fc8ba2868a57d863cb4a86365ab6bb868669c630f7b29eea2789a8d516cb462da8eca516503b40ea30988fc5461449e09854cb4685458fb2eb811a63ea23d53fcaaa8c354eb53a94fe3aba119969c3be0ed87198fac5128fa65a323488c67ac659f23488ba2319e9950ac82250a62f32eb82ea0bb81221dd532f4cba0470e183964a0532f526837e4ce527749d837e0e5948d49dd2760e1932d41fcb7e8114eff2eba3f209f89820ba47a7453904a1e940ef2df8e928bc8ef6099912a0ba8d6e2d9907d03ac0ea00080ed3bccef22c98efd966ceae1d48b7e3a4a11a3bd962e965d126964d32295a634f3cd997e8d34eab3aa8efd901e3f295fa406868658f1db82f5962d1ae46c8051961c2a603f82e9960c27e0cd611b2e48c1a23d8e92846657f09f998595ec87e7ed65773b28ebe196426b2e5826a8bc52e74da837e49652d74b592e620c92c995cc2ba2229fa9091cac6091656f2a98c622d08b4a2958c020d74af73068af54b5c81a20992d550ac81a20994294d8d3620df838649453634d88396490649b06a80f608d57d70ed97d581ec55281e6427114a4258c1cb8a8c14a4b2f68a49866cb8a86649672de8965925c8329265627589a495905c51290542af0ab835d1a4c6a21a44b8f4f38b8d95acf5e95a651f304a51d589c582589640f032a40d7f8c9c67f861c330ca1c187dc2ba87d50d731390d50f3c3a20f34a1b1708a191e8cb9a1e8656b3c1882630fceae30f65673b18ebe63887323d3604b2b6a049846e11a2bc65632b68c2e957cc0a292c156292655b0c7835d955c9b2904655347e8f6648d654f7a99a762789e9d8d0c3068d0654b2f7833d951c8e623b8c322ae8a098fccc2e8fc4c1f2e68c1e2c3653f2398cb63248b9a307a53d950c8e632d8c922e8a53f3a68b0d94ecf1e302636b3aba36963adb8e6f9866a6e8523b2b19239445d8ea4459c32118990d8d8e3627fa454f0f0852615385191f4c7d23026537142853a77363ff8ff856d948ceca94863f32e8a3f148ec8e623a811a2eb899947fcaaa94b51f347c8f663d8923947cd1f23d691fd7c0ca6a7c065336a1851668d652f23b88ea8a1652b2b18125949cc2e2c465230aa8b6d45ac38245a5eb70ae871d798c7ae1975cc77ad9cc619a9e61947cb7630d4bcf37e8d5639547a33078b111e7c7a22f3879d90bc15236ca42d946ca825964e270e09245386ce263868cbd034c5c603451d347491d632f65175a6945e0de93b1944c37a4dd64bb5578dfe552550792e9505943c3be0ee87f1942ce8632f650736f8cbd908c0a6908505b0e99059940c0b604964ff32684f94d2c3924d264fb1b888a993dc6e293ccd3e10a64ef33e84a602083e5936c49a93664433e68fd95edc512910574f27895215cbd72e5d384625ed572f119972d93acd4610c64e702d80ae17964e351488f651164939249461937c85657340133368011936cd3e935c0b610c64d336484cd589cc525069626219885250b56273138c52518884e589572f11f972d933d5925a98dfe5a0648b35184295e4c0c2109541b92294195ccc8665895587561843e113972d561d73211897914aed58606292b9930cd8e373541b3138c52506957a20f940d506cc4e31488222099419929c07e04b57d734fa4a55ced84a5ce984a10e97aa11284765e4a4c25cb573b10e843e11784625f5a4c25ce64cb02d842d931c0b610964c302da4bf34f842d92ed5023d694f992dc21618b64b307b809e03764af20f8832209941d92ae32e05a64a710b803e32f64a38278169927c85653854032099401926c862212942d925cc4e31495725048856565646b028a469924c846589648f351842d922cc4e314883a20d881e51064870288401920cf665c7647f2588d65918c5c2918647b02b81e591dcd9613364733478d652c2cb0a8c4641f003a41d91bc2ca037646b34b83fd919c14a90d64633128c4e36c8d46390645f054992d916cd66915d0be3fd6453052858e90ce4321865f43351863977fc0c2079584b77f984a11997a91a4c6921a69cbd77fc45e11e97b52ccdcaa1199edd1b2c6ca7d0859277f46cb16285a678d46c71b28b321b1644f05485be13e644b01b88fa824816d911c05e7e5607b337a43e81e8dcd8ddcd1e8dd6443051a4358ddccd28dda43f01a9f9590ec98283264373658592188a43340a84cd909c0a6909642f17384f990ac6220f88171909cd2a908c59a188a41f83983fd83acc7283a641b41b8f9d905c14616184cd2adcbaa2ad4f3337f8f31904c92a29d8a29903cb6a3d18f4a35185d61c18435902c0b20b38549867ce2224f8a517f8c1be7f8498b2628cf602189216fbc5066fb9c061599b9e674806a119a19d2c8cb8629d8c35289d156456908e4348a262c88c35901cba204182820ba640309fa13d8ffc57e13d63fb0218cf6262891d8fdc55e8f563f309f8b110d3dc720d39b0163ac466114847e63a63ef8fb9de21429cb58fbc50e14c9c5567ed9fa)) (q (ReplayFast.packedGroup 6 0x3bbe6ae3bd93b25a68ba247d91fa30b891295f82fe97696723a2966287b82aa3058a7e1c9a6fa579494f2df8ad63bba09a449913642c90d22538c359c3cdee15f496b24a8a6a25a670b3408cfe2c366af3bd837a5a682c29ab67073d28f4638b8899565c84e56567030de93a18a2d8e230250ab045a2250f1c3c672a4af343490aa30d8af2299a2899bfc1160924d5b1d68d59425cda642566fb3aca2ed9bccc020cf66ef3758a1596dcdc2151a531845c0c6845622b090824a06880ae01462272ae8249135c4d615a621b4cc931223d931d282e22628261f317d86124b161738288dcd6aecc92014556320d95615c7caba090490f2439fba8ec80954cbe2d638a8aa22f68bde2948b623d1503329aa2293bdcef6886834a1d4a6ee6ae83864cb971e489922a5ba89123ab883e96da6e22df907e449932295a8c3e40c9641356cd5a3bc5abb9bb83860dd93dd40ccbba0c4a17287c4ef70dd8386886834a1d4a6ee4cb922648a96ea4f78c322448e9e9b8970a2dfa6f25838eb220b829a3bd912644a903e40c9fb2590831292ba2ce85b95561fe82661ae85368c887b26ae66f30e1a6ee0d2932e489922a88696ea0dd93de244a6e23a78752261a6f2890c7fe59049139008ba209fa3f20c3830a2448052819a2419bdcaba28366f330c8aba9bca5b29bea69226da6f59becaba7ab83320b582499bdcaba30ca69209089be91e82499bccaba30c8bfe301a6928b366ef30883760dfa21a65ca266493658330aa58198ccf8a98ca5d19a4c81299fcdee28462ef2e2a2ed96cce2e9ae65432b18e65937c4d615c621b0e180ed87be3f296b827e02182e5218c86293760971cd95e556bc9b29b340ef03ba26699f40ef03b837e5a654eb38a8e2e56b545b203834103bc0ee4ce4fbf0c483353aacd0224542ff2eb827e3e2a5868fc88e653a428f1d694d503bc0ee5a6828e8d6a67d0a3c9d299f828e09e827e2468e9e9b8970a5b188f67d8428f99f913299f89d20a3a6e25c287520bf960e82596c630688f63aa94f90bfceb284696c50a3d45a1d4a3f230b8ba295fa40696ba4028328e8a3f5828e0aa82a67ee82fe30183120b9a6921dd823606083523ef90fa3bc8d5612d8436174a1ed63ec80e0cc513363e8d8244c60971dba21953adfee90040ef99f834a53a969a1d496c64ce811a2b1a0962eba5b630680ee3ab971d825e3f230b8ba209fa57e9508d0a825659b03a8f923f154eb99f969a1d4a59a53aa2e6846970a590831290054eb1d4894a0aaa5b23a7a6e27bc876e5c2894a30688f653a8eab3568ea996cc9d29af659b252a67e0d289d21e28822966a5b28fc8ba209fa57e9afa0ca3428e9a0aa8e7a9bac8a29b9de6a6ff8682733659b1e2894a966971d9b8ce925c266bf30b8ba2976609b2dfa09999fe6be99f66df05a83fe9b6d4a63ea66d724a89659b4c40612d66bf9af834a9ab99724b949cf36e89cd27aca7227a66cf29c8a299b2c6da2db628f220a28d1dfc8ea1df66c70c4a1e59b0d0e23e366bf0dda6ad9aececa2238f558abceca223a2ad17bc40617b66b73b28f459abc34a9ab66b31429cc19abd97297166ab2b28fa580ae02a44e4ef73ac87423bd4f2741680a23c96693208a6919a9d4b617d94a99a8c83e20d95c19a7cc2e3a7556f20d882e55b669b64ba6360c38c099a5d08e429669320b95d19a3cd0e894668b3228dea14085719a1e03a0cd4fd73218fd598cd50a98c66837ab86a672a667f4f783765a6667b10d893e3518a61862cc7a10c4ed33288cb63b4a18999dc8ee271910199ccb7e87c666f0aa871d99ac71e1c38ec2197635b046a359825cf8a9618c2e82566675f3978e1a0983d825ce9a32ea095883c0928836663246808e0cc665f3928f45996ce924cc66570228d41994c5c6808664f022a5fd992c256197664714d9aa1990e0ca307663f109842a0328c7998ec9827ee891d98dc15e140663324ea04998bcda613f662b03d841212b6627301833d837c97e837662328e8c09987c08a0a2661b39d8f1d371cc8a371418b0628a29985ce763c78c8a89442b31c3871e0ac865d1bfc6fe1be8b6d984ceca3d4660f39ea5e5982c9b229b8dfe2898f35981c0ae068a5d1980cda613d63c729ba3c597fcd0683465fb06d8241805cd0e3504b1f30ba0162c74e9733f8e95270ce2a270639b77c8532719638730b8c0909ac75e09a598730b90d78e6998536ac1ce01449c3435a3862ff89c235e8da987fe1fe12f65f32e28c1697c65f73788cbd87fe1fe04a5c4b7128e5597cce927f965ef06ca0098c4cd028c4624f3aca24d97ac0b604b5fe729f88f67f98c35979cd0e3a665e309f83312c7e0ca2c765df2e8a57d976c27e96ba5d77ee82e992bc312203833d575c82e20895d550ae4ae50a9441974c2760a18051973cd7635f98e117bce2e22385ed972ce925a365c751793b20dc92fd970c30e0cf65bf7738ee278b65bb13f8c8a834618b23a8ade2db42732e882728624eab2df8ea996dd492) (ReplayFast.packedGroup 6 0xd7514f819914d9f3c896852541f05581d9502d4a23a49491208c8229f3941e20794099f3c81a20a940d824e09205e67cb257a449948cc4e948482f0a9991d208c82220b6683278a449996e65a4d0662397296a156dc97a02e8945559ce9256d484755c94122119565956c2aa0a8889980ac356988601b26184f66f28f456f7dbde3b98ede7c45bdf7ca8ee27c551236f791229a05e3f1aa9c6919fc67e7945c6f78f86721a79c6d78fdc921a19e3d424c05e921a01a7e54fc30c487ca80a44c798f86ee1314f33337855290f4e071678e05310c2a295647a718d87a68504a2737f89b22898f310d4cc42422909242d8fc20d467c7033842d9f0c5de3984a2f28b90c121dc87685267bf0ae9fa903fc2a603f9fe99eee31685981d99edcde632f67b33c48811419d06644667af16f8d3e18e65072b78ae22fc8bf694167ab33d89219e9c97e24544d30518d9213467a337b8a0d9e7e55248a55c757195be3d99591869e1a622a642334b843e908651b94692f59e6c032008812d155c55e93b452b0b58331149c0320088125146c526146855614a99e19e5cc5a4bd6443018a4420384ff73fd900a9e4c3fe00384cd9e3c2ba28ca78b301836d297c89638f81d2297597f38a998a89f477f2eb877e01480fe2664aa72a9997d901cba20bf8912901678709fa14d4d3c6d21944e27389869a1a09e55389dbea19a9bd919ed3624d38e264ea46779e186766e9867a72346771a986766f667877309bf61a09e5d9e0d9622579f099dfc936268677b00d8042076644391083cd3becb8a3be572f98f842a34f972d9ddc15214066a712f84b2543c0b610d460b9a985fe182950d906ccce25780ea90688f99dccf7615da0816aec3b26ae8d419dbdd6a114844e10f9f3a65b9cce975c0820fa44f305484f10a0cba20a0a5d599fce7a195664730c89b62a6a67d8c1c09e01681ee03862838a0857e99485698a0c08a3dd8d4215d8c8a05485c61405cbb9919cb97abe55e8a05e5b36d84fd794deae7229e5a1a39e517abe30672f866a7ab6307199867672a42e70b982f609e8b562d782a68c1676b31483068a467671cb83f218d9d21982e60a60e676309e833128bd0864c88a2d96ec55a1eea73a197804296e675f119a43d9d6c0a616683fd9d5c0b612281319c4dc9e1149c256e4db921a29ca90d9c3060d9664714e85329915cbb72e85429c45cbb67f853e72e625f31ea25d9d4c8721de674f00f803a00d801e073a3922b3674b1d49fa513dcdb613d67477069ef21a69cfd3cacada2b88ea528cceca3d54a2f28c8a2e2cb8f2995bc9863b2850236d8f4565fc1b295b8bda2f88a562d9835d2f1ccee36143532f183513cdcf3665f8a359d0cf123d1673f33c8fd636165871b8a5859cec02600887ba15684fe32a865d9cdc31283d67330168cc6278a72f25788f99cac7ce64b6727157a5fd961c5d212184258c0c0be0318b6e0b787796f9c652195803632784356f7dbde6f986aa6e4621336e84f950ac7368c04d5b3569429292cc0229256273b0a2112bdcb7a2bd541b2eba5850c5d41a58942af0c582ad98dcdba98d4f3b29a8f3983bc34683b63032dfa30141dca6a41d61fb87e8f519c8ce6227f8e559c7c9ba36f671b37ba7172ab8a11892d6623d896d55c8d6a23d89721220c882892671315199ed987c25698766fb33e8fb19abc7ae1c7660b2b98ae219665db8e4823d4e3c75e1cd938d95fdeca2579ee135ecd7a95f55cf2d28721213c84e573657f35c8cbd959caba9a4650f26f81618a4cade8a463077fb8c098aedc6673c852e68148032009621296c9b6296628b3a4a24d516c312516628726d8a9a2844dab10785e1265cd8226541c30708da937ccc3237c857e7ffcd12285593f32f9ffe64f4af326d8a9a8a1493324c8af1453e39208d47ab1ea914d89ecc169824d6f26c8d6d881c27e0b961ef6368731826cb468814867219958d825ce8a89e504b9598f4912bc40612b47ab41287a955fca7e55f5f9f34088c1575c31294355631d7875a4dd54f380a815a13e51431d0876a4e4482f20b956144dc4ba12b8d7e834441310481e544cc6220fde0e60fd512b4158ff5447cb128688b153bdc0ee53c4ef3022a081243cbae0a0890d3bbc3be0ed872135bc23609281822998a29356c83e5754ab73ab9f9e95a4953113a469253c08a805490b1b88f4908ecef69ab93b208e8ab65a6423b3bd823a5798eb20a68eee5a38b7e2b58c42304890a598a5ca825a24e253a2ee25491252bcc1b638c911d242cef608e95e63ac8eee5a38b7e9ab93b2972a09644c82668c0423b3bda6ae4ec8c669ab8ef64ec8eee5a6968e3048b7e08e9662972a5f259c8aba30ca6fe5378d5a44d90d22bc8b2226d968108ed68e30482aa2df91f647e811a2eb8ac683082ea1c9a5ca099827a09b8afa866a30635b96a644a8c4e3bc8d56269899e8ae91422d389361df96827fb8a6e08e96720558c32242a2893bbe6ae3bd93b23bb8c562adcab603b9671)))) (q (q (q (ReplayFast.packedGroup 6 0x41e91a51d0c18a47e87422658bae861923a45c9fb2012803e31482a2852a00a3078ed1265d22a2b089951d0d19206291fa48592061d083924624efb2e7a3ad1d0c7423ac8f662398ca200f83920e591628ca8ac646384321e091863058a6e3be845274f520706291fa012803e2eb923a45983060a8a14a0d7a6ce307c8960764997239802e23a803e2e989962af8c1d468cbae948519347e9192488818a841922248e91770e59175464d1a28999191468d1fa0628ac2468519b73c9ae61479e31062d1fa0629972899919a0e2917d468c38a45d518f951918d45bc1ae9f4418b481922a45b92169e78b868f190c2421a55606091fa06291a246aa20a841c39246451a32e1a3c643090869558182468a20a557c39246651a32e1a3c6430908695581820e48386460a5f2239a3f2882823a468418b48a916e485a79e27491fa2b38b868f190c2421a5564c889b229d892a00b803e45f9236062818e95a91b2475923e9f3812a557801945bd22a47ea1068a2839645b628b48aa1068a2804a00f81da47e878a0e4839645983664588306956835d8a2d1fa48aa1068a283920e591669f391618a2c78a32b8c3232d8f1e9da91670e18396459627b77c85167c7613706ba209841e5464845fe72aea7a17ecc37e46951ab0e191a9307c12626647a31e8a31e3075e3f224a78d265c8e623a8ba62af89956e4c2ba0da5b8f224886a0aea78963acb767f9555f46680da481553354c9b8e19c86866e4454f7eaa852802451b1538519556de525559e3e71b5557794869671b554f0caa10541ec2ba012803e95c81da802496b41e8969552cc4630983128a455430c488a12c4cba22c4553b314831e8a455336e398ea19b868272a551b129a5d5545cbf62fa8b6d501c10e0925387369a44d383d5c22079645382ce0a31f8e0d4abd2ae5c897194abe4825a951c38ec83e946fda8a3b99ad9455cdea97d4073332895e01c508f087862d41cc49e8055043364a41540ccb7e8a24f3b309a2d530fc2026354c3b67a850a68d4b37246833528ac92a23d89b225aa13628a4ad730e892a2b588f642c8b3641c908e30f43a70e98d2e3df4f3737b8e5d319e37e3504bc30c1a2cd2e4c43e7b883ea72b4aa72c8892a8aa46cf2128eba1b34a0b217a27926bceae3c18f390a5cc664e1829641095550a5d55a54c894a0a595162a99406414951a0ae8c664e1952e0c1a5728568c267eaa00a54795125578816060838a3aba56a4ab915697b908e552a4ba24a90323cd8aca55089ae3e9a16e282807e0924aa731995390a5cc664e18296501837a0dca84a5554297a0a95565568eb254c8b9231993860a591c246f952e547838a4ab83062a9954a30e892a9aa912640f932242c9fb22b58bc2546954e4a2a156557888606966ab5568b9254ba28a9aa954da0acc664e190430e4951d1b3e14245490420a586361b34c67899955631992ae0e5951d319cc66547542b3a48eb250a4c67899955647091be319a82a557a85650182a2858a7f621da5ee5449542545954a3aea7f9a15e2660e19555a0acc6689995563f8a829837c08e8374c67319955620491be4708386501a2160cc685306b889da13c2a295e5b6b225a34154ce18654c4c3f25a80d630f552f54b9b6aa12d9724ab5b6b54b951e8999b6977dc8929845b6b0e293856cadb2a16385a277d5b2b6da858a6ca5b4777285861639d423179b45903e3b28c645af7509b4616b9dc98a5e40e897c64289752a38a592a629f92a10bec2fa1fd5d237519c261a19d21a11e84674f843e7266847117844a70b684340f9fb1a0fc1429e4683b3278ece1978715a0dc59e748672f018a72d36fce1236f68331199d41a0bcc060d8507723d9075a0ac386501648b1b8a489a09c07e0a2491b0238919a08c2de0b48b6da07ca9e891681b3278d8554ed51e0dd938531bcc2631b552f54795563d99559548d52229d9539548d52e29b9521a05c7ae19568132958e4199be09a99b680f2e88b0d916c45a34a895e3368077916905901cc07601c44030288d2a11684018d1c9828d18129039d06e3e780e5a02c2d61e16687992a685a01c086898680332a8cfe2048ea630b831284767ff2769305904c7c23a0865d8d1e5ae246626b33a88fe89a83cd871e1c60cd61b38d18af535be1aa2db4c3f24a8d6d2f2cdfe86c4bb73d68b8a29d8bb6904908642390c24558c362ee8c3d2edcb8a3ab8bca2ed91459b3e00a314803e0128ed295c81d99a5c9b29a5a6cd8d1d09e421903187ee34687e67fb3d8883a89e4a273058a6e289618f86382f59fdcc320c1a2160cd491324482fe96b67f330ca4ad9fbcc329bc8a154fad28e52d83820e393ea852936d9cbccce9cb47ef0c78f1222187ed9e4c20a05a511b34b8d9616ca791078c7da82e81e231f9119915c3fe9158d618bac7523ab8f5e8ba67eb88885c68d767e703085be10961eb0a9a1e981ce072369a12a13f67e319a9e899f7cd92051a7db05ea0ce13367d72b8865d9f4c2a2) (ReplayFast.packedGroup 6 0x67684a2348980682f8dd699580565d7850615997f25e0820e5ff89e2240905b41b8fb605f4adf0a4979667397365fe847e5d78ade14185665ff8cc641697f2257a732278906a44290f683a8d65416c2925e58bf22b68bd6883a7168314adf5fe82925e597362d38b3a36b97f2268895e416962699398062b79781416d7f25d78bf22f597fe28585465d34adf5cd82925e582f25f98dae5fc895e11f8ada2bb8072539952a41784861f696565f485f641642f35d782f20a497962ce8ada2d38ade883a0c62ab89a52b7d73608382f25fe82925e587262b797820b184765fc921227897fe1a8962660142f35cd82925e587262b797820b18b3a2d582f211d908a123975e67382925e58bf22f5a0be37585665fc8a165ff89e24de508b1c999ce409866e5f850272b88ae62d48b56197a6ae1964d2312883e92b7cada2b98b562ce808a0bd82892b4c4929404a9734aa7592a4c0867e74a8f334844634a8d650cecbfa0ce42935fa97e60a4972267842935cd805e67f85065fa97e61188a8e3f38fde3f487da42f90122a497f608a8292600895218897d216085a65fb91b25fe8cd268942935cd8a925fd822a01784622a38fd24048fde42f8fda4268f9a67f85065c98ad22a597fa258829218b839203a4a975cd8a925fd822a01784622a38fda3e68ada34c8a962b783b600a97d202880e2252895a9ea97f12a4d73642290265fe8e4e5cd908a40997fa6008a9207f8d225de508b5cd846267f83c215c908a39497f9348d7fa5cd9802348980d422d9fe14183c25d78572392a376600502767f83c26a88571349c0e20038169348c05e1188a8e3f490123f387da67f85065fa97e625490265f497ee17491b12a5d9fe0f085712a4c05e1188a8e3f490123f387da67f85065fa97e625497d21258d3e188858216a863a5de4953167895128dc582188429308a84620178cd2258809e3598d6a2a480e203a8a963478d263488b9626c829242d908a28d5aa32b6894a25797f227f8ea9689cd1e91f4a8f67f85062a39f955c8cada2b992af0b5a825448d2ae44897225a559ff0a585365d74adf2b88ade33ba271678cbfa2f58335027c09e07f80e15facae21a3869a1a7866a5fa978260197e2672a64a5fb96265ff975e154880e22d951d676ccf23ca59cf2fe8bd60cf59cb2b88ae67984a8f3308ce63ca98051f9c8fa1f98a8d66ed0e205b59a71439aa1643e5b694c8512773590764185361518512716590764199fe1429a49641c51614e99e163ac69e9f858bb43a90ee1f690e2865800205e562733f8f29558cada8e1555f7679f8611699a14abd2ae4488f5a5a6555b2d88f42294554b3b18ebe45549d72759aca7d389de7d64a473128b4e2918c09448d2ae3d88f5e5c549d72759f6e2769ae5275c9d62789ad11a5c89a9ad88a51a4d1221a586926e5869e6fc553b59888f65a3467f19f9c6e794467f19f95591a5d1221a4868e1a59ba148fcd2e424523b7f2889948dc7d22ea47d736585b291aa0d613347d31f587d1488c05a08480e122bcec222b521f1bd85d26f94c3b30e85361449c451fac31e1fa521725788fd211c8222115213018a419481c05a92c4dbf3c38dbd01ec07a89a51ff3b2a01947cc5369d751e730598e9052c51605251df175a489476c6d2a0551d7020a75546cc49693d504f39c904d469c5ca9ca4a4b2fc8a4941cc08241c50971589095273c15e273519f057a211464e52e062518f47f8189462c60617e951d461cdb29a649e730689e5460c7525585173300a581218c83e218516b3c59625409c8be409516730c8c2e23051631769f41451ccde7e5414b163814a934425f1ef825e7f750cf1a0868a73f50c3430843e1149cd9430dd7a1199c2d3c0cf02430847a11d990d430cf02641847e7504f03112844e11499413b4ced210f844a9c44ed33b4845ea0c4ed3709847a70c4caf0ee8022012815226a4ca367399da19c99c9324ccde911461b186859e16699b9186da2616a99a50fdc3f61864bab173a45d265c2ba99a487f187a0e60fe47432258e3e074a1f9062d1fa1d0922a265818a48d954a3c48baa08e837e45f474348da552062823a0e19169062c18a479874248a887e46ca53e0c7802e0138c268034bab3d7923d21fd1b231482a23248ca232b8baa21f4caf1d09229328d1b23f88c931d0818a89991dd265c18a479474306291b2479874247e487f4148ed11d0c742239a3f2557474341e90c248d8b8a315921632b8cb63288c9221f953a3c090ce3ab91fa4878c121d091d220e91462658a7a951917d433d07a48f487f41e923e48d92163ab887e47ea7fa1d091d521fcc32484474321fa3428528741307cc1e62e50c348d818a3d991da47c907b8738c1f2da9965289ca6e3058b262cb8c36433a0b5265d22a4848a2648f47430e490c1062d19206291fa48587422658c1e41e9165430c3964584c1f48e8b8a3d983920e1918e460a3c685690c2964919d265c18a265874206291fa861923a45c837e)) (q (ReplayFast.packedGroup 6 0x932497725d812d86fc18a2aa95451d8ca6a86f473b1d887397efc5c239055af9de9fbd530d08656b4a2737f8a269fe47631cf87625304a2b2de8a6a28a43a70e98fdd911c18a8e4641b23d9f097a6c8d67a663e720e883e50563df20c883e50963db20c882657463b30fc9d398e6c61618194b555dc83a2099575310c1b231050470a980f20bd503f2db8c7a9f146c740f90461b16387360a5417eccc8635fa6a5259c92a29a896558fd60a206963d7addefe22c9eb14e4c4fa00883e54ddc0ae4dd537f7ef86594b2ceca2249eb52cacb462d28b294accf523d38b6a9e2512f64b8baa7ec502f1ca93911cec73a4e44b2ba0b8f491cec73a4df479f4b2881e4ac46c71b185861e74b2718d912e1ad902e2ca8b26a1041cb0c681ca014504b66f82066b44a0b3ae8a091ccc73241261477f79f29396caba8e1824a0b58dee2ae9fe68518e598e1cdee0a88aba7f9a0c2396e38609282422628baa396638783185718dfcaba37b9fe68d4c98a3996343224873221a632b377a7b58aaca6206257135c48f665a3431f3c4831d676ce2e2258f4d0c7c31e314888687399da7f5629317486398a2c9ce1f4625f1c1870a8974997414899589cc6f21bba25d89aced23c09d070208f7516bc5ae6c49b229099d056c4c5861639b114e0d1821d3874a4e062134609fa5864dcfe11899a114ce19214c85366aa619372f853e6805def1429ded795de56855853a63a5e5719a86728f948232089e56723869e7a5615767985467206153323a819208c82272b86867bc61078f7a3d9839cc3a19a867273c5f436b8868a69959d76759f41835c0a234aa3515e0ccca3b69781779ddea16a9b25295c8ee29551b746d8629143c50e77c853e694450f144850e6ab5a876a19d6a1629d1d6a1c5861659e015bece1a17856df5b79cae11d99015b7c46211799495aee39a143a6b1551c8ea23b8a52062553754d853e1509a8554dda761519ea5549c3ba386992d548d522551953629f9525295c8ea295818958ed63a14c853e681563b6ab85367304e1b38c818a38649af56c97065c3963a5b796fa26b96b962fd8be6aa851277b58bf14f850e69358a7629845211398bd629d8a611f9a1d669e0d677985126695de78359de614f9a49835c542151851668e60b71669d09806ccba3b080521938e85295caaa295600f020a5fd7f2e66a1c782568545fb3056835d6eddbb66ee9dd21a29da16eddbb66f0866e76d5bb71a886726ed5f9f19c9ead7d0dbbe15199c57abda4e1519e2d798c5166b859d714485166755e5f3ec8c8e9925c5b716a73a8345e539038b0d74fc50a14d9a515fae5365fa5cf3680851271857eb71185167284e2738997ea6e94d3731e8d363b4579f19c979d727da061449c6571be7466fadbea1a786a26e95beb6fa86b272b5c5b3228c8e86484fd70bc48e82f5c27020a0816fcde4a1a19ee56e8c5126774ffb3fe853a14d9ae56e5e3ce89982896a8cc022f8a6ed689c08a9928c8e35049978d782ba0da8996a0e863967fcbde98959e32ff8f3e29859cf11d84627274bcb0638bc94e5c1a6213c30685548470a882e9208c66a19c9cfd19ec67a67388220e38372515482319e838a673476720888461d98842216942d1d9c84e50847471d187661d8873a4e559db2d49ead673c67a67383920dd9279673d2f60de92691fac8861fa59bb17380ae29082324dd580f336806e23e537705481d91d1c7464dd87664e0474760394be1d194d9603c73e1d994c53e3d9ba3e3580733484727e547d7051844214787d53c9c05a3c951a70ee91a6942580344083315ffc48e45857fb34185663ec53db14593cf07f858e052902b40a86212e3cb8e4f38b762e093d938ecf0a3c38e3a8e557f71a4a64a19f57ef7bf97ee79757f30ed83ba17847333c28f0e1cca3955fbc79a77c57eb72b866e72357e7979a6415f8e70a3958cf633c8b0d5f4cb623d457b310187215e5c56a8c9952d5e0c0a634a859a915577b2e890d55d7cc5e758574f02283e95d2c2ba06b836d5cdcae69f544f317184f15c9c20e05f50571679055595ccf69e9553f260a1b954ac5aa18843e30f8862153dccda23254ef827821605f48cb36388c9539d4e611984625d254e75ca847e5ec4a971148a95477c486477537b172855a1ec9bc9484ccc637351b33478cca11e8ee235850b735185d610d509b122a4c9422cc7e905505734b83f9409cd962b78d1e40290563804aef92890052b7c59291d42f31648d969f642930a497960bc951a0a497960bc80822fc8ae22b68ae62f597fa2b797f25d78ea260190265c8849e5e08f762bb97fe28589e253b84521a297d25f886d6196502740982925e58ea260197fa5f98ee211e975e2b797f22fc8bd634197fe285854627894f60f5953d409c2925e599ce0bc8ea260197e60208d42122902619c97e13a8cae22b68ea12b7cada0a4979683182f2260a20e6738bf22f58a121598dad240c9e248442f30a4979667382f25f997362b78cfa) (ReplayFast.packedGroup 6 0x63c18e9b1839d0fcd5de56383f2535439f0e7818e414856d1d3c94a2b3456f5a6818e0c4856e4988e9e7ca87479b8971515bc56e960439f0e7818d15bc74e40b439f0e7856e1d1887222e9efd1d1c56e96887460e7856e206a28e0c4881e49c92560a68eba961935e49881165b9970653fa35a5bf96c22de8ad5207c7261d1a28e0c4949e525a3de8b99efe9d49482498a35a523a11a51b481b1dda5a115be56a515439f0e7949a1d1a56a15ba5a21dba58515bc56e95a85fe3bd439f526a56a9688746526823a1d1949a0e788aa95a8f12575918e61b987256e85f65d7955277c8e3a13896fe0649b6607980be03180c2758859e7c98f422db877a0b798f91d1d49a95a837e4cd473b15794b115bd5aa03b95b90e7defe0e7856e261a3e6219969d15bd56e95a439f50594568f9882a2619425063cac20c1a1e606342471f6a109063cac215b818e06b8246968839e6d981ea08d849e12a849258e9f16182e426758439f06b824696883065d2916e1dc42475d091ee2b18241063cac215b97420c1969a06382ba856a5ee4ad82468e0922e38383320cf82663038c2e26ba6627c2a2ea95542470aea00a1829fa9063d69a063877a968418f2b0856e5a6818e09181ea0c1834a0b092620e78fc681da5a21ce843a938811699899627c293aa567895e17d9f160f384a2730473b852860b182a2820cc4247463974288283661ce82461d191ce83ba6623bb4617322a65515bcac2207a572207858215b8ac2450938a2069efe4ac81d217785c61749f2677c9d6218592514acd29a494d2de4b3933e1b392514a6c2026d951432b0881e160a14a88285d207485de1719d627c99df2450933a185cd9634b8616184822e0888ff67c3996242f8ace25289822649f0a7c58cce91c51432b0881e88281d206281c606e91ea600473b1ce9351207c56e2b0818e2079142383929a7bfa5a21db86e24ae9d6216785868d3514397592f53bbd59e7c2481f877818d1d1db6656ca00915bcac21d182ba8ab88926e39df621a8eca7bf8e2a2ea8f0a3bb92c277ca48a450881e7c38e4a89e929a18195120f5856d207d2b2207963229c96354acd5aa29c94e9450c58a56347472b0a3da04e8e2e9f3889667687422d18b627bf92b206281ba5a6874658f91425fc9eb28aaa5ce3958e6237a8d022b39e5a268849217863db2b083060d2a3da4a688ba7bfa41a966a62697d92b9989d2629989f0a567a5f71819339966cd8293892ba5d79df28088baa39564e3252843a0b0812265882224ea641b6d9a20a80292ba56cc2b616a859a7c990b6758559f56a959e23d95b1678ce2a6788f458f6d58e4bd975e088820277c99626d9a7762ea80ae3269f2610d970f1679d61584cbe22f7889658456479e09f15584e1e23d255d336da775570c1ae09053ab966839d47bd66a47a91ee596a0ee998a419206e3da591881a584538b58795de4ea86ce5a7418f2279efe383818e574958d4b0d2f64b7881e4b052bb56392c20e2938948bd22e5bba0ee998970e7c2418f591961221095c1061c18e4ae818606492f1063d26a513818e50447471d193531e09eb149cd6ee03b9719495d5fa03b96092b0e5b68999972861a3ce9989f0a2b092569384ac38f3a6627c2a2662b092720e293515c3d70e23d96c9975c2166ab4ef73bd950196dd49a4d79715964d35e52665575b9970623d96c14cdd33603b93192b0c3762b052574958372964a5564be659303b823a4bb527349c933223d926d495d3a203b93ad2b0c37e493823a2b0524f49580ee493641b9069685961c23a4d965831de9eb15d7c58616385925d7612b369a63684a85014d7c0ee08e931a0df96694d4d3564d788f64d4656b59a93d303b969549cd2720e293554f1d3a20dc92ed2b0cac28f3a6627c293ba4f188f64f465572b0a3ce9989f0a597966e23d9689954c8264994fef98d8fed951c5c67bf653f8338add3c7cdb63c7653b32ba62d94dd6a208e945d938e4e251255275498db2056a53994cdfba12d64771139c3d5ced73a40f640f2e88dae903a80d8b0e2c24f8496f25ba0492c5cba291d8b158d3ddf22ea9f25574c85221795d137fcdfe29c818e8d35c9369d853672463e79a8a3e6527652f932823d942c3d67ec575f7c9975e6d952b706281b2295479f4ad879d93dcd960288d2e16c912b0ff912a38046c71b191254a6e39a4b0860617f92996cbc18e6cb508f151908d381cd2e381509311090911e9cf061e964bb331a4c1485ccce48555571c99555601c05e601580f278980d5d2c88a5d264b3030a58547cccd247c4a4b2f98a49922ce1e3848e2a0628cbd3f0c80e3f0602b312a0291e9c84a1e9557710ea76d383d57638364830eea7e991dce7a5de43270c989be64f43530d48761637c1f663752b7206882a4ad646b3afa7058aac89638d60b32b293416dcc1f66dc554b2aea0b138ece2a2aaa7425528e5d1d8c9b21d848ef662a65d23ac8ea23ba2a938dce3a38d645f2418a0d915e83a))) (q (q (ReplayFast.packedGroup 6 0x24a20e3499aae083839e2e78d0245983b201688e62528a661558a3640690f67c589a61ce893a3ea8d6a82a8f9247192226f78f760289eb21219d61349c43a3dd4a376589aae083818e7c2821a024805a0ea839e2528556406873a3ea8f9248880a23dd848e758473b05a813e051862277c85821ce421b6ab9962016818e7c283aa340839e2529cc258e820e118821a7309f963399f2a471867639ea03a0d08c2e3a94557016a09e3e68a3605a409f016a83e9b0809d0eac18e7c2839e0ea89828fe8e650eadf1e0639f0a239839e2529aae658805a0ea83b20248d12883916608385461559b663499f0e25f9f1611f8cc68359d62030a0aa974815215d8dad349d9626ab839e0639f0a7c783aa15185566d9820e3448092459a20e0ec805a239894a277817e3ea8f923508dae10e85764888152026a5d282a48731418dad155c18e7c28d120249aae016839e252a83e3ea8f928c1843a35043ab658805a2529cc2154820e1188c92086cfda8278f9a349418f0e79aae21c821a020882a7c788660e78872252821a6ab882a7c785562649f163338a6601b88e206388f277c83aa0518f9e3058e4a7c985923658d1e2b7902640090f2823a05e91c8d5e23f8eb611e8e8e8bb48f33418da61578df5155daae7c3821e1558506143a4ee7c58e622b0a42e0509b65155c9da087806e40b817e31d8cce3e89f1682e85563bb9df120ac94a20a8cda6038546232906a40b8f9e07d910a7c381466d988f277c41fb05081f9086c8726ab839e2529cc233a821a7c7963a40b9f0e2649f1647c84663f790be47b502f01b821e276a26e05f41fb07e8ac13e7c06e82488f9086dcc201b894a20a980e154906a41b910a3ed817e05e81460509df26d988f20869f0d23cc99266e9f1692e9f2521cc8f20e7894a6ab996208388722329f1e3e7850e45b902e2674f9f6ab839e252996208388ca7c7887201b905a44e9f1611f8cce48b8faa829816a6d9800e05180e277c8f9e157a42e42fa4727c9522f11f90f247be472473ce4a7c9513b6ab839e252996221c905a08388ca3949f1d416c94a658820e2329f1e01b88f27c3899e276817e3ea8fa2823a0ba23e8c763bb9df240bcd828fd4eef051a4161339d62160858e34f848e18e9b65232c06e15189e2416980d21cdaae083806e730963a11883ce9108fda003a4a116dc08a0cc421308489da912439f6ab839e16d9f0a832a1ba021a3fa730963a96b9f1601a91f23f6a09e82988ca6d99f0e08ca1d116dc39e6ab88723bb808216d8867141a5fd16dc0822199f0e3948e4a7c59f2640b8fa2827a0ba406821616d9b6602b913a463c23204b513b10e848a5c3862116dcd0616d85aa77c8622157843a0f9502f347808201ba0a66d980ae08c812e10e848a758859e085816a9078621219c06e21988ca3ea8fa2823a0ba40b9f16333895623e502f39185567c98f7b77c81462b74eef21c9aae01b839e0638c5661b9872730963a33a8e223f68fde3f4a09e42f901282988ca6d99f0e08c8e523928ace7c59f2628e846691c821605f86225ed88f616085a677c93328089efe30b87d1388dcc20f391f210e843e7c59d6233b8d3e36148cb087886605f48736ab806e0e79f1e1518cda27888727c38eee3de9f1e336854601b818e3158ace40b9b6607da0a63ed89422329f263938e2238c9f16426860940bc08202ba3b6129812d3bbdaae7c789e2336854601b857e3bb8f7b07a817e3de8fb53bbdf1e278854608592a521cdaae7c789e2336854601b839e0638c560878ad605f9f263eaa076823980e2559f1634c951a6ab9f1e1519cc215f83ce548843a10f8e329329d610e7ceee7c288726588eee7c2a0ca730846258e88e60e79aae016820e61b98727c7857e3248fda827a0a605a9b6604f814677c833299883ba0238c2e09da39244e4eef3bb9f0e6589aae40b9f1e45bce523929f163f19f25450daae016820e730963a1188cea8f4817d40bdf0e016820e1518cda278817e3ea8fb682389429cb88ca7c58e4e7c94eef81b839d28dc00e488439f6ab9962083818e61b98720e78eee7c38e523929f167c9847e5ed9df23f19f0a8328eaa3409cc258e8c2e82b91f285d83423f483124048a3684a4fc711f820e5ed9df2369805a2578cce91ca0d643b90f67588fd23e691f28c19cc26d9855e9134eef6ab820e3bb9f0a8328eaa340a262730963a30ba0ae00992a25169bf61aca14619d4eef256a7fd0e7daae658805a083818e315986e61c9f1e151839e7c38ace3bb9f0a8329cc215f84623248fda3f4a09e404a0a605a86226d9813e05185828ed9df25958c2e44e4eef6588546016820e23c89e2336930605fa7823ed9f162508e4e2329f250e7daae7c7854608389de4a8930615f895a0e74e0f2f6a6f12b0c9562b04ad705fa0a29304ac32768cce91249af33189e29f248733aa8346898486727789da7c7a8067c2482b27789e27c3881f2609f09206df2666e9b6515bccfa361439f8329f09) (ReplayFast.packedGroup 6 0x86c19a3918179066c17a027819a141a00e58e419b1699f0e7c9818e274819a77c9aae08781460868add066c19a05e809e020a725086c82a401419b1699f0e06389d2730876a73085a67c39f260869b66081819a9089d61066c5a67c39cc20869b660819f260278d3e936849a932819a28d85ea11786e27ac419b7c99b6616a85a67c38a22081818e27485ba7bf9aae05081763e8a09e3ee90da406819a382883e189421b1699f0e7c9818e274821a758843e1679aae01a821e0f8817d086df26027818e274821a77c9aae01a82f1169c09e169817a020886605e91ce05e85a6341809e020818e6ab89fe7c2806e28089f2274986e61c82f277c8da615783e610e848a1279d623a3859e1f484fe13c813e6d981f690a42f305182f1169c17a063963a7309aae27f9f0a01b89d22079f1616991f1207c17a063963a6ab89fe7c2806e02789d22648e22169d4ee3f6421b126a7ad05ec09e06389d27c7817a0ec80821699f16331881e7c39aae283854608788e620c9f260869d621148d2a90986766d99df202b8baa0c8a2cd20cccc692e8ad6442800620ae09e05d421b7c7848a4588d466d9a4ca1709df289e8219207df1e1699f16331817a027818e2749aae151881e20a9f2620c9d621148d2a19d9df266e9b66262c1f6909483302080b61228aba04b482b7c7818e027817a1699aae20785467c589d23638d1e92e90fe44289421f6a0ba436a09e407882a75884521678a964468e064158e0218786220ff9b6677c8a1e20c81ea026815295181d920ac08206389d202d848a14e812e6d981ea0508175207c09e20a881d206c50682045a705e951a027453b02b918d05edf1e06389d2730853a05e9f0e169876b7c5873f6ab821e01a9ffa47c467736485868ac8ff5169df1e05e9f0e730853a337809e06389d26ab857e283821e01a898a05f8ad630a8faa3ed9f26284a07625089be3cc8dce10f8d92758a29a77c421b364a052052417b7c79cc214e818e2749aae15f806a0869d621699f1611991f281e8fda3638d928279f2677c817a04fa299086c06a14e8cde027818e274843e4518fce3f68fde82ea09e250904208645a70278992730853a02da4da12694aa1179eb21b5816e19d421b829a4c22069df105bc2d6152409f06389d2658873e02785061da9f0e08a9aae1438da605b9f1611f89620869b6690ba44e7c99d621678f25086c05a0508f8e8c1416f658821a1cf809e141876a7c3850e70b9d62169844e028818e6ab805a08a89d2254859e3f98ff21f690e23e6900e05b922218a813e050895a52c9b667c285c681f84a27ad476b473818e6ab89fe7c28fc627b409f1cf821a658818e27489fa7c3822a6ab805a05f8faa3e8a09e43c94a63e4a0ba4068a5a3bb9f1611f896235a862e488809e03a876a0289b667ac9d62416c4864584f7b16183fd3bbc73e063821a65889fa6ab805a2749f0e08a817e3ea94a63e8a0ba3918a5b6ab99627c989527588f7a7c999627c3822a15793866d9823e2968a224aa4ea70ff858677c49fb06389d227f9f0a6ab8062083817e3eaa08e9cb89ef3949f151cfc21a658818e2749f1e6ab805a151820e05f8faa3e88fb682790f2529a08e3e4a0ba250901a27e9df227b9f0e283a0ea1cf9f16331847e91f473f6ab8546016818e274820e05f8fb62508fa23ea90f2529a08e3e4a09e406a0ba27e9df227b9f0e83a80923a99d62028844e921908e037873e3489eb13a9c48e37549fb1518d923bb92127c549ef27485463a99f26083986e61c8e4e7c58cc611fa72e83a862218b9f0a35889ee27e905a758a75a1659b6648d9efd416c5823ad9b6648185a21da9efe4779eb13adcd4636c8a422ea8c5e2618e413a9e4c2254a4ba3368cd67589f167c29f2a12380928054e8f7ad951d086d96206389d2730805e1188e8e6ab963a450820e7c2817e28189f63eaa09e81d901a47c9f1608685a73919f25086c20e5ed9df261b987208686226d98582169a0221f49efd3a3d9627308462017818e2749f1e14e91463f6a09e5c99aad357c05e92a9805349e0ba2b74c7f336a6812a4c97e8324a3777c96ba919455711985863348d2a2a390ea43b87da3f483fe0009f950eac6f22db439f1618d2a35990be3fd421b07f9529063daae0e7894a0639f0a0ea821a26080868fe9f0e7c585569c99df2051821e349850e90d9f261ce8622405900e43ca0ba1338c7631f8d651cec58e1619b66758848a45845570639f0a0ea8d026ab9cc21558506147a06a77c45570639f0a086a3fa7c58cd26ab806a0e789827c383aa2a48c2e0218d02239894a61c821e11991f28dd8fda3f78fd27c9a09e42f9012366a0a605a8a8e35986226d9813e0519d62346858202b8a4a77c83b664b9fee64f421b0639f0a0ea821a024a7261439aae0e783aa0639f0a340821a024a72677c81466588d2608391660ec805a239894a1559f0e25f9f1605a8faa3e4922e0388cca0269f2a471a0a9155c3aa658821a0639f0a)) (q (ReplayFast.packedGroup 6 0x6388ae29fc91850c7c76a17e95c504dc12a0278c22448412b03488be38a818a3878e1238b85a60ec809e04a813665c95c60c7952e15d856e950817e17f862a020a4ca0cc894e1cf89129889d5e1149f111cfc13200c80369cd850118ac23665c8baa2618776181c73e05f45f338a818a3878e1266291a61cc456f04d809e03485a622f812a65c8e2e571831e54b857607a8e1e0ec8cfa15b8c3e2528c2e88385f2046a4ca28d89f205f844a6859d5a2329d4d17cc606034431f17c817d04dc09e03485a622f812a38b84fa309a266660a0ca15b813639984e60c7873a1e187a10c7e0e20c78ba913ec62a571412b38a818a3878e1238b83b204a99728e184e6247808204580f68e389460cca0ee0cf8bb22f58aa20f5a31613e4aa338a818a3848c4e0ec998a2db825283d491f3848e2a38b8606399891e08d4a3738a818a0ec873230f8c2e38a818a1de8e9e1b4a1ed247c18a31383b22eaa42e0548eb60cc89868e8907a0f584ba2f581e6662a301181ce4e092412b3848e2a38b83b22a88e661398ad62478082127a43a1228606309a2666608c3e04a83d600c84f9181c76a571860628d9b5a6d799b26ce9b523b9a041247ce2e38a8e121398ad60ec873a247876a309a26630f83d647f877930fce2a0628e1e38b8c4e30f476b1da92fd247ce2e38a8e121398ad61ce891d30fe48a63887322b88c3d311d1fe2864a6338a818a3878e12313a48a66298e22b8a295247cc4e4bf8a62235891e344809245998423cf8c3f8a291852b5c18a0eca42e8d28a592a8ce2a0628e1238b83b23938cfa12984a2360998a83284e629683e2298d2fe235a54e4c74a5b077a1ce2ea4a232889b261619b1528dc1f61669a15288c58e82d422b08a820e6a648bf16980d2027912265c8c2689999828328a2204d856e3998a3629684e61ce85ca22f4a5b17787861cf891e5374a37027912203485a63099982288856e3998aa2899997204da0ca31184e636c89ce3908c86327939228d8baa14095261ce813e5db986a619986226b973d28dd122309a656516456f34c856d288c5a602780d213991223099982832a26665c8a222ea8a363998aa229685ca22f873a020812a00d9b960cc48bf44892fe22fa0b26a49efa7bd8f5e27896f5296c18a36c8c260ec9bca1408e420f48032327a0aa5f9a31528dcbaa660a0ca34c8e4e12984a23e98c621ce8b424cc8a361728e3224792f24bb9f024ba4a372ea8db298da811288e6c64484a075588e9d0f8c3e2654820663549bb12c8d469a9495370a9b0672d978272f46631f78e82198492736c8d467ef462b24985fe18a49274bf860205f48fb020a501105c95259c417f18a94dd05dcd2e44a400705d800605f41d705481d623e8925066cb522fd8f4505ecf123c398e28e584161038899034c09e1398e5e05e8a9a0628ab239585a606684a6034419b375a7ed034ccfa30c83b2027848e0669122313a5ce3d1a6b62da8b522d8998a26e8a1630287d202483067fb80d222640e301680e105ec17a39549fb223a61127dcb422d18993354a27d05ec5a65468179254d6ea3d896f505ec5a605e974e0cc417b360817a07a85a612384a283289922549935264ce5e299817a2b28aaa86f85a6832848e33e809e13983b20cc82662358d56448a5ce3d18b466628ebe3a6a3ae2648ede5a2966e59fa6d659749932649f22757952e16784de571495369d95367aaa54e74d805a254a6da05f419b066809d05ec5a633e817a27be6560cc47a31e898b2656993665388d627892ed1e8c9ee235891e95387a216e929617f92bd27cda767a988ca7a749ef4a492ee11da54d1e8dd36953844e4a5400b62c821e002417b169817a02744e715d99a654b417b128848e33e8d8235da0ca39783b213983d254b99a654d88d605e87a23a7a62226444e70ec84e5264daaa1519f1905ec17a9e791222b392fe36d8dba1cc8f464628b6257185c629844e7397913615d84e6309a2660cc833e8f3830a0a2491f22f9e99139c17a9e7912236d8dc613984de36e8c4e1cc86960c1956223792fe98882166aa48fb02f81d5239cebe3d1462b18a950120cd01640394a620ae0ba446481f8948f451dad3423d993391cfc73e65584767a8473f11f847a64d473b0888c3d18acf6653e460b77985921639b61169c21a027418f252891d017c05e06343e308a81fe6d5421b72e857e54b419b1cc9121063c22223783dd05ecace448a79e65f409f06389d261b9872027817a1699f0e06683e20208d060869f1618285060f9843a122849e758873a7c28a0627d9aae143821e90b9b662a5859a1f6900e18a9eb617287d2980473b34a8cce2558d6643a90ee1f690622a588fa6d9800290b8ea5182c5a67c3821a7c583e2066817a027818e2749aae087860a77c873a05181763e8a09e82e901a3cb862210e845211e9d627ac80b693a91de1b597ed182cd06020855e90b83e66d9848a18243e358e9cc20869f161699f0e06389d21cf42f331da415) (ReplayFast.packedGroup 6 0x44888da313a2ae06684323218d4a1cc8f4616e8bfe301979605888fa020805297a829e2eba1890eac6ee0ea493f07d9b0524dda9e07d9b59169cdea37885a50f8c00a0f8840616088da44888ee124848a398a79e04283b6027979636985ba8e5a1fa33f8dea3798ace54b81223829c9123bc10a37645a70ed817a23b451f147a3ee25785a50f8c10a002809e3918e521da83e293689fa448410b24d810a002809e24f8a5a3988aba4488a2234b979647f8a3534bcd0634b8df6367a6b524fc93623a810a00283b602791228ab8a2224f873216e97960f9801e02084328a98a6b3268df524fcc8634184325e5803224f4a5b34f8e5294b417705d979524dc10a002809e3518e4a08fa4ca1709d065e5451f14798b1079ddee72f410b079810a002466329a8a7e29b9651169cd5272c41e7288952e079800a02785a6122849a8c98e623698aba37d8cfe448866247f9fb1198c40616e866219f45a702781e6288952e10e81ea08fa2a63948ac612fa0ca341a06a1828fc616989363b988d646d8cce35a8d622578d1e65745a71699a95288c1e6295800a0ed809e37a8de23fc912124ddeaa69d97b676f45a77c197b6776422b0189215079d11a027410b1248235002c10a448800a38a8e2e08a81e65e59376169453339285321da45a7002809e39285320428769079d1220ec809e0028e4a4648d061cc81e638b810a38a81de0d58d9a362809e002912238a810a38b83b2392919234181e62378d9a6628a5a37b876a2369672169855f29c8a8659e41e7027800a3928532079912108ac09e0028e4a042822a1da41e70428e2e07992c624d8a21079c55e28892c5042d13a448800a38a8e2e44a80ae04281e65e5410b44e810a741809d042d1220028e2a38b809e391912a04284b65e580f6079cbaa054907a079410b027913a047810a97f809e00288de4488e2a3928dee15788da59c910a1695143560957e563513b027800a44dce4a092512b027800a446ce4a09050db2b88f0a1398f4927cce3e06283ba27c44e73138f3e13945fb0ee89aa86985fa227508f0968651147d91a14798f516cd9ee0f39a9514cc5b214c506f0208d413f1dde21449a9d3e7c3065504d531429dd914ccd5266c400b002809e14c855e448893724f85f3008a72514cd122002809e14c81521838dea24f453317c843a027800a4488da60ee88ea2548e6224d8aba14c8dea3fc453354b853237d4937027800a0ee8da644888ea25484b63988f9e37a8dee6628f4624d98e13e7c3ba36988ea254843a54b893e0568532362e2ce37d495333b8f9d17cc09e17c8dea448800a18388ea0ee8da63fc460f9e78da60ee998a8f2a74299445f3027800a448893e054860e05f85f2394824124fd4b28a3a62d183d52e05f860e1da453367e8cfe14c893e14d8951354c2066a64a3f085906d28ec0328a849ef009865124fda165e099b124dcd5225e893d184ca3a27345b308781f66d5422b16c821e08a995116cc22a62c417734189ed002c09e5e58d060ec91223c890da10e8fc6002a1be24d8e6208c8aba423861254b8df616c8512362817524dc43a3c88d060ec84a63e78d8a378952e16c861214481777429dea05d9919184daa66859a3a93d98b1002cfc6436912202797969e7876a0028e621848d060ec8dee378998a2648f4628f98e224d8acd184c09e5e59122436a79e34183b21da800a27d8612377998a3d1a64e85d461354b876a0278d0637d8caa3ec8dc666198be184a621002c4a63948009436d122027979634183b29e7908e436510b3168a69436d7968f5809d423cde23fcd98a67f8f4516cc5b21448ff141bc22262c4ff3742859e77a4a6b5968a6a59e4fc728885e6571499366289913e7d98a3e74fa739ca5e5376c73a1da456f15b8c5d374cdd231d8dd93e7e5ce3d1417702881753e3cf469c79989236d12238b95c5089c8da08940b302c991d3cbc08280540e302880e13c9c3da8208c8a8b64eef2f7a1d53adcbe288c4227089a7953a3e3a23a34ea783ea3a13a3e5c264b4e2338d9121382dbde7e94e073148679380d6ce3d996c535bc1463e747830b5878134cc6d2227475746093821d593ad34bc42a1098c8600783e516cdaa668585b268e4c6334a8cd2358a37290f4a37109842a00ca4fd13dcf469d084f5198ca363d380421984c3f99e84362ff8d4a3d14ad788e87792acd59256f8f625724aa30668c4e9848f522d1a63d24fc93e2b34a378a39e5a3d349f31728e35247d2fe4d08f5e4d148bf2788f9d1f4cd2a35847a389296c51cfce2e448462b25788c917ec4e286a400b08a800917cc5f210f845272d45f370a846675545a77778586754456f2618ba913ecdae9fb44e71f491850c7da9607d9b51086cc5235b413786aa00904ace8219540d353583824fc409f034809e04a813608684e615b8ab22ae8e2e13e831e54b456f0ec8c323998a0e2848cfa2ff8c0226f834221b85f113ec3b238a818a3878e2e3138c322ac84fa0f5a48a))))) (q (q (ReplayFast.packedGroup 5 0x4bf41f365ca25a0c18ba63088c262e68b360368e9e247a65a8869f6103bd97224740db899a3ce0d58c2203b968a861965e4eb8b820368c26147a2d659f40ef0d593b203b83568f38c2259c8c266608b9628a80da09a81f28b5893d09ad68e30984f68b5968103be3ce0d596a60d5968e3ab81ea0dc835609a8c2231596f65868eae03ba25a0c18b4a2e683625b88816843915243e875e41f43730d593b230983568f3a6223a78312308a1862cd837207a96725a3966251780da23d890a65d43570e293e228d8c228f3a1861d493e63ab835528dd3e63d793e1223c88e38d45a735685a5288ca226af4a2b59896d63d796cd288c21e7cd493f5a396625a08a2a59c40ef0b080ed24dcbaa15c413302d8131242c306242803e871490b0c1a1c628e801e00e80ae04d48fb01fa2fd1d7c75e59b48ef4e39fa523ad4da08e93f1236c22208082166284853215885250440ef59b80ee512486305485be77f47ab085822262d473b4fca49e533460f085822262b460b3c187a9169c5a692495e9126c49a49a45a721885a5181d9d21a09a5d174c68279d45b390ba365169e496508456f20fa55114cc2ba96981ca0d745270ae889d147d66e597968a13d81f228a44f7306907503bc0ee4f1449b21592d90d5d3be4f5a11a4f241e70aaa58d05dc1760e292e505dd2820dd9259042c3764a0409f4939241002c00a042809e0798176741835505dc00a04281e645880c205da4be5e491222a886e21814177002810a079809e16f8175079c00a042809e079848a0d541e7002810a02781e60d5d7964e18dea448856e183429f3b28909079c1e628f8769079c00a123809e34181e604280c2448a79e0a78e622ae835637d8c9a367a6b610d43570ed8d061cc8de2169998a0d5a54a997429f44d809d079c10a00285be0a7800a04285d217685be0ed809e126849612191229e78f5238d8b462d88d0233f8dea268952e8fb851e0798e023b6965d126c10a00285da17483b6027849a12f8cee3949546388449b00283b60278d060c7d1229e787310a7c48a5e5410b23b829e042800a0c7a4ca9318d4635395c6448860a066a56e14991a29e6431f23b829e042800a027849a14c88ea398876a5719122182831e47f9e3e169431f027849a3988492122843a02da6a630f8d1a35284f61418dee2b3894a26089360c78cce35990ee3f485b20f3893d14cc10a14c809d16ecc8629a43e37ea86790a7c00a0ed810a1da83e2160873a02da79e) (ReplayFast.packedGroup 2 0x5f48af10d5c77a23b97e909ac77a9d297e907cce3e27e417763398ca1a098d1027e3ce65c809e899a5c68998175027c09e4cb8c26899a25a07c8b4a802a7ba86b41f322596122ca8c69042c7124df40ef63798c5036d97a63189e2666409f03680ee07ca2660368c223159972027810a)) (ReplayFast.packedGroup 0 0xd8ce2a)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,18427031855117),(2,30114120252),(4,7499696068109),(5,14311925769224),(6,14317174956040),(23,4545661863217673),(28,11407790846519817),(29,970295055908914351625),(30,2960444330364965),(39,225),(44,8670640303837831),(52,7892865443188753),(54,8316999117609480),(56,4758337235311401481),(57,5857215542374697988),(58,9293627408785417),(59,9776452870664),(63,27026076295),(66,8527699891797646),(74,33737501875),(76,7048441744134788),(77,6836922118378628),(78,34290097823),(82,40025478671),(83,4511425014470614667),(91,7049610108670598),(93,3212343361287494664),(94,1206522814975246476330142),(95,30108877352),(97,7259959083433999),(98,105667),(99,15695472822345),(102,66968787),(105,6838846670840452),(112,3735818307338051204),(114,1912738515754624294532),(117,1163753641891089874493583),(119,14179607584911),(120,13689750181400079),(121,14868013200008),(124,34279878319),(126,7226434788877),(132,1804294742154155017),(134,1163698193149439382459524),(137,7891212287898121),(138,22279225379337),(142,19495186975),(145,20278431207440),(151,32932980379),(152,23932512403),(154,4257813308320547373),(156,28628559496),(160,15146913442949),(163,7892860485533753),(164,55399466),(165,88108),(167,17557069590183),(171,41756302),(172,4440069733091471014),(185,1182624660796196881248904),(188,20491971350029),(190,1182763120097559780877466),(191,28641150105),(197,29979401279),(198,27824827531),(199,15698155357313),(200,6838640511356036),(201,566865534806482019595142283),(204,96404),(206,55408788),(209,55933061),(211,3429009824099616799),(212,285722791715617888622357518),(213,4257813308320546861),(215,21381065870),(216,34279889598),(217,49888910),(218,25543126158),(219,13078081645710),(231,979572471141029924903),(233,5282237423811593255),(234,4006810751190003367),(241,4401998446356093481),(242,31590016667),(243,20075359784997),(246,30646816933),(247,1803694679797276676),(248,15418704080016),(249,15691170269828),(250,31316855428),(251,18494141257744),(252,4041640801606860839),(253,591270209388369682438),(254,10351222040580135),(255,10351220965264902),(256,20217633197577),(260,1903317408236109897354),(261,17484865405516),(265,12530342776454),(266,15829952975015),(267,15828877659782),(268,15829951401606),(269,15829952974470),(294,3356247166220795408),(299,6486523661076616),(305,4006810749442281639),(306,10492234943715371),(307,10492233332577802),(308,10492441101620749),(309,12944406305444),(313,2356273065661845822635),(316,13150429730447),(318,16245360515237),(319,16105367230090),(320,16105367754378),(323,25277562925),(326,16243074091053),(329,8949980940811927),(330,25281507977),(332,1163614894077394010317956),(334,7367300248048260),(338,7048439730082438),(339,8949636802620561),(341,3699312788524581),(343,7895466451959825),(347,3356247166221057552),(361,17479759379519),(363,1097289192778657041242128),(364,8422146773702303),(365,49367685),(366,31870261420),(372,4186671049640790549),(379,17548074373774),(380,31854512779),(382,1201273705578560642423940),(385,7330601346550284),(386,6903987313062990874),(387,24731742225),(388,14389804357263),(389,31585290901),(390,16377552854540),(394,3842321367964169),(398,15828877659791),(399,20140992253968),(400,4439367835572841607),(401,10774259678340626),(404,25012299410),(405,32529542323),(406,32528492178),(407,32529540754),(408,7895482424924736),(413,1007188544330943713319),(414,30106267792),(415,16792833582244),(420,16792833575060),(421,8812473942105246),(429,1071571583011993445396),(432,20555725559824),(433,3478330265726143456303),(434,8601367571130415),(435,8813154168345),(447,4006810751191576243),(451,13081444705446),(460,17554119163042),(462,4582213080712248872),(463,32136846977),(464,34279874207),(465,30120405600),(467,7895689420939337),(469,22588453417),(472,22962928652814),(473,12806295993407),(474,30102585872),(479,984109663875323186975876),(480,12737574939273),(487,3357093655017192976),(488,17484864356936),(489,4512335069474330),(490,25537051665),(500,12674634408284199),(501,3908425483557385),(502,199463),(504,13081982624938),(505,923799119578130554884),(506,17548748612767),(507,17548748608671),(512,24981305901),(514,1007260601443937424388),(518,22591899693),(519,17556548476132),(520,16792295131264),(522,7017952859361398823),(523,4439367835569164935),(524,10738867265884199),(529,14864787777672),(531,55918213),(532,6132955483242043),(536,14179207298191),(537,31852922925),(538,34291150495),(539,64326293),(540,51726893),(541,25146769049),(543,1839724164818161703),(544,17556546614959),(547,8987709009649314),(555,4457805617201508002),(559,1967092831817308682),(560,15696548432516),(562,7500104736781),(566,37294097),(569,34291181294),(570,5921851683405864),(571,24467505209),(572,31863166629),(574,14592593963657),(575,11406619797654020),(576,1007241494334344796681),(578,7754327135428745),(579,15146926027397),(580,7507624616862340),(581,15696548434117),(582,14595962014357),(583,34129117712),(584,15696547383940),(585,17486879217319),(588,27835850385),(589,8425307735672975),(592,208749),(593,15833181032070),(595,32927468181),(596,2356255651051090825890),(601,3665026476184084),(602,7659221030466258952),(603,4439367629289130646),(605,3591808188923841668),(609,66942647),(610,7221460868621),(612,1206402839224251176275106),(613,6697699688140959),(615,15970888681608),(618,6838846670838916),(619,1967268540397655049),(622,4313616686947848868),(624,17551302427810),(627,27702433451),(629,16245765242957),(633,1948551218563944980),(634,5984022706571452940),(635,25012299397),(636,17555604463275),(637,2356255474714766036130),(638,34288004783),(641,17212810826906),(642,2310318100881632815),(643,31730014916),(646,16448427742887),(648,14319186115601),(649,2310318100881637935),(651,6363595015633018382),(652,17557083487415),(657,8811239142405263),(658,32131618447),(659,18422730856970),(660,16383207118022),(661,51192462),(663,17551438208671),(664,4602096381931376290),(675,24753123380773),(676,16039743163045),(677,39487557135),(681,1182576623770496963086),(684,17484857541166),(685,1182883714620425795128),(688,3699934612167178),(692,6520605427962500),(693,16998588819592),(695,20493313791498),(699,10523153062433796),(701,23376050819604),(702,11970670340647444),(706,16866927020693),(707,16797136956100),(708,15146924716692),(709,15146920260244),(710,16796599290004),(711,16796194261652),(712,12393708111568457),(713,548644595755258078064148),(716,4403688677064077353),(739,30120423513),(740,1700131526878053814823),(746,32126883471),(749,2292092596138572814),(752,53835935),(753,16317849112744),(754,605636478632801317969425),(755,61922921),(775,34288006815),(776,115405),(781,12393708111573072),(782,12667243753517),(784,14250072158865),(785,8988462236653223),(791,32125832847),(792,2165425209243093517),(793,6556824222386820),(794,59095256),(795,115408),(798,8142874722520726),(799,3840053625231882),(800,7011619336587609122),(804,10281332988987913),(808,8597655102957580),(811,25546276491),(840,31321311876),(841,26746786174474),(844,8949980943705774),(845,2134605751262758644777),(848,30645766788),(855,1893062500639052809),(859,1804118820301854221),(862,8530729728574626),(872,16314218419850),(874,8389780305698474),(875,51730597),(879,17555203658922),(881,125675),(884,48883865644),(885,51728549),(892,15764327856301),(895,1182883606523211701777),(897,30123307152),(899,104124),(901,31595798214),(902,16662251265698),(905,12668317542528),(910,4600968141662930065),(918,3826278085372490385),(929,17212950832818),(931,16453532212395),(933,32946903764),(935,125652),(936,64333477),(937,25550747314),(938,16315023724741),(941,31730014875),(948,15967658264617),(955,33750620868),(956,23129574037),(957,4042414440107233311),(958,32805065412),(959,14665352819350),(960,15967658250281),(967,17488499274923),(969,11980319314085),(970,64342227),(971,32927468169),(972,20080727443981),(973,31998450349),(974,115407),(977,34291182830),(978,34291182782),(979,34291178686),(980,34290130110),(981,17557085609150),(986,26405624652352),(987,32932193941),(988,28642218644),(989,31853726340),(990,10351220562611718),(991,7335878509758284834),(992,157483),(993,4511953607518947994),(994,55939717),(995,1206513591887025899394210),(996,203529),(998,207625),(999,34141465755),(1001,64875173),(1004,30646815381),(1006,199439),(1007,57767572),(1008,4006951487470918827),(1010,204577),(1012,201509),(1013,125671),(1016,34274623129),(1018,8985096327357593),(1019,2171499380147937171098),(1021,3746602165178009931815),(1022,31718441005),(1023,34291176167),(1032,14868144796308),(1033,2273726899227219466),(1034,20553309114384),(1035,3524013168285709),(1036,25855734884919),(1038,1071499419315083429908),(1039,2272956331814239162006),(1040,20493045091853),(1041,14868143219335),(1042,14312743641612),(1043,64875241),(1044,49114783),(1045,20218438504487),(1046,16448829082255),(1048,201541),(1049,1913118077396995599),(1050,207685),(1051,30645766793),(1052,32931924617),(1054,66942623),(1056,217933),(1057,211791),(1058,20492239785485),(1059,25012299415),(1060,1840990801943611913),(1061,31859234459),(1062,15828877396617),(1064,21380014731),(1066,27559015057),(1067,6486164060527147),(1068,7444104811786046486),(1069,16449638321798),(1070,567737355584182770225186),(1071,208745),(1072,8177090298945577),(1073,4510276845343252),(1075,16789597611541),(1076,220001),(1077,16659698002580),(1078,2356399977687253867691),(1079,204673),(1080,201485),(1081,10734259294966788),(1084,203625),(1086,215929),(1088,6836921314907270),(1091,26484185673),(1092,16654183782027),(1093,15965241806889),(1095,3970782161138690180),(1096,66699393),(1099,8421870150696598),(1100,974399029664030726),(1103,1792762621681473227908),(1104,4042416645300584494),(1106,17557075358865),(1107,1792492405290978055300),(1109,8530935482505890),(1111,1116585245166032083297414),(1112,32122162831),(1113,30659676804),(1114,32812922551),(1116,28642219673),(1117,13419656823361),(1120,22588486201),(1121,2310156276534583319723),(1126,8315216169326637),(1127,27291900075),(1128,8986473002528409),(1130,13421535871553),(1132,24754744250937),(1134,64349421),(1135,4403688672367798284),(1136,8213106028531877),(1137,32936921749),(1140,8530729332988974),(1141,13766353039497),(1142,16655798596275),(1143,16449639108261),(1145,4511584128113225),(1148,39219120653),(1151,17548074113195),(1153,9291426235685385),(1159,13150431563407),(1166,16999395187870),(1167,1025597638926957038089),(1181,7895889121159233),(1183,30106263672),(1186,13449243308622391),(1190,12938354128913),(1195,14593398482057),(1197,51199633),(1202,17548210687135),(1205,4582214040906137104),(1224,211839),(1234,3031988538779652126),(1235,13150433142418),(1240,7892177464099352),(1241,30106267768),(1244,32677140652),(1246,16449640158885),(1248,22588457529),(1253,7507628377325201),(1267,3838125996514825),(1268,7890108346040351),(1270,7496204819977),(1274,4041922276596145192),(1280,2345768479916733255710),(1281,27970052741),(1282,28495637022),(1286,27017947271),(1287,7261954095783558),(1290,4511927725485588),(1302,29577009812),(1321,203559),(1324,16309915047562),(1328,14536584864473614),(1337,15971281604649),(1340,2310066204542032763051),(1341,12814753950095373),(1345,17484855968296),(1346,6838365632402564),(1347,15829952974473),(1349,17281662946454),(1350,61164169),(1356,16792295131284),(1358,14595392834112),(1359,14596634151561),(1362,16247378223755),(1363,8811376984816277),(1365,16792832002105),(1366,8989016565060799),(1367,4403687436358576169),(1368,17209721459866),(1369,14591914732078),(1373,13079014308905),(1377,15346766516265),(1381,4581787969412429343),(1387,7261060746520208),(1389,15833585258121),(1392,27963244177),(1393,30110450222),(1395,8670293209736358),(1396,17273598858895),(1409,14592988473910),(1417,64346835),(1422,25275990061),(1425,4186249528678060604),(1463,12666431143977),(1470,4367519556364225698),(1476,28488024660),(1479,53813902),(1480,28368513673),(1483,1021971353181759667769385),(1484,4582205921134403103),(1485,55407795),(1486,595813474639608110642179113),(1488,41755271),(1489,29712019103),(1491,31316855445),(1502,16659697185428),(1511,7436156620010020),(1516,4438239663630406294),(1517,7633643773965),(1525,4367733624648847527),(1528,16386029105365),(1531,3429362633671735355),(1532,31993716387),(1533,8601642184831140),(1534,31859231381),(1535,16455271533199),(1554,15972897474601),(1577,15965234418188),(1582,1705744125377083522947594),(1590,34289608370),(1592,8989294401258658),(1594,8601228505281061),(1601,31720032301),(1602,16792832002176),(1603,16242537164845),(1611,16448965138058),(1625,34274623126),(1628,115345),(1631,4601920599122347170),(1633,32537422484),(1634,8989020060222626),(1641,31724753965),(1650,28370107059),(1651,8175440747319817),(1653,16240652343828),(1654,34291146399),(1656,8988947709001358),(1673,12805891771029),(1697,13079561175087),(1704,16245355268763),(1710,5922332856618116),(1732,6485350971104811),(1738,8175853879480367),(1739,1700312019333171142161),(1745,2208571743716744654895),(1754,34271477393),(1756,6694806058705421),(1763,34273574542),(1764,25549422222),(1768,10187674244628),(1773,8597655108790314),(1781,8595174465489428),(1785,12806297312423),(1786,12666434289781),(1787,1381121138841382933264404),(1788,4403829416429383717),(1801,23129574025),(1810,4601991104767824016),(1814,6662652217611941),(1819,16792291453056),(1831,11704356330020),(1838,31724750893),(1841,4294124544271113278),(1852,8596691142859300),(1864,4401999415167971366),(1871,22850591269),(1917,34288004767),(1940,7755433906362533),(1941,8601228519961133),(1942,17273598334602),(1943,12805892819605),(1944,8601220167259660),(1963,8601227433630250),(2000,8601228505262604),(2021,10280714513697284),(2022,32528492181),(2023,4403828438101416490),(2024,31586339477),(2026,49888918),(2027,4439367835577029255),(2029,25550470806),(2030,15147331818117),(2032,25028545501227),(2033,2033040466223837549190),(2034,1755797851649368208022),(2035,34291410578),(2036,16383070510219),(2037,34288008379),(2038,8388202044153503),(2039,32932193938),(2040,27827715723),(2041,27566103185),(2042,13837351070856),(2043,13353362459780),(2044,64875236),(2045,31859242155),(2047,8319278154880165),(2048,30783661714),(2049,16383207117454),(2050,41757838),(2052,2310120247737570400922),(2053,32927468164),(2054,2310247085608601717892),(2055,8953286329195687),(2056,16311526184591),(2057,4511425704485265035),(2058,2309813579994122501775),(2059,8811378329081483),(2060,7753917499247748),(2061,6697699689193129),(2063,32943220915),(2065,21244199489),(2066,8670639898856598),(2067,6733227524708517),(2069,64344755),(2070,9439381952926724),(2072,6777925770110085697),(2073,3500503712831706249),(2076,2310120247737564354731),(2077,203557),(2081,27835850399),(2082,153381),(2083,203589),(2085,6782042823897428024),(2086,33200091784),(2087,207629),(2088,187149),(2089,18422729284100),(2091,15695473642133),(2094,199467),(2095,31317905573),(2096,13837351070865),(2097,28506688165),(2098,27432946341),(2099,153357),(2100,30646815364),(2101,970258039749507813892),(2102,32528492167),(2103,16039743163029),(2104,8423450695245967),(2105,8597654033425965),(2106,25028546304044),(2107,14663336150150),(2108,64342195),(2109,6625265192346756),(2111,34291154103),(2112,28636704409),(2113,12254926890029),(2115,13449243308358715),(2116,25012299413),(2117,8670640303840903),(2119,8354875116201114),(2120,25550470809),(2121,14865995737224),(2123,16868142848172),(2124,2959155240359973412),(2125,23529861777),(2126,16448428265094),(2127,55915668),(2128,26268053304887),(2130,49888921),(2131,55918228),(2132,32676090024),(2133,8315765904661028),(2134,66940575),(2135,25144671886),(2136,25144671889),(2137,28494080647),(2138,7472853366680201),(2139,53818516),(2140,9472100768192556),(2142,12599194104974),(2143,24607800974),(2144,57750549),(2146,2051487103507484191878),(2147,1995749638349062213764),(2148,8596275071084585),(2149,10351428197436934),(2150,4511927725498388),(2151,31058927306),(2152,16863704746628),(2153,8949980403936398),(2154,6836922120737924),(2156,3876132708717076),(2157,14317050222218),(2160,27971127435),(2162,34290105531),(2163,34290103967),(2164,7047339143139972),(2166,17548210693279),(2168,33201667738),(2170,27824829063),(2171,4602273061315110050),(2172,23391666733),(2173,34273574554),(2175,2143431677812311924868),(2176,14868144796296),(2177,28636689032),(2178,41759374),(2179,28507736741),(2180,24471744569),(2181,6836922121267857),(2183,53821076),(2184,3500961729889246852),(2185,53813896),(2186,3753832705847534212),(2187,16864778488452),(2189,17002741966984),(2190,33191962760),(2191,8317003665267213),(2192,15418152485437),(2193,16383207118025),(2195,13238136269221943),(2196,65923812),(2197,16247378249867),(2199,2051487105161052909223),(2201,115353),(2202,8354663843843113),(2204,2051487105161051336359),(2205,8175443316134564),(2208,3447377582350215823),(2209,31733161677),(2211,66942639),(2212,15831159361167),(2215,3500820990655270020),(2218,8987709007545503),(2219,66940591),(2221,27025822361),(2222,8315216169294372),(2223,128660),(2224,28494064152),(2225,34287505583),(2226,25012299419),(2227,53835930),(2228,20075359522853),(2231,33199580821),(2232,17549016788147),(2235,1182775522677467684920),(2236,13837082635412),(2237,2310108438563418132),(2238,16786644854801),(2242,11970669802986004),(2243,8317005560060472),(2244,16315023723157),(2245,28494080651),(2246,32928516740),(2247,32928516757),(2248,16790399769125),(2249,25277581357),(2250,8530935485400226),(2251,150285),(2252,8599304374648912),(2253,8596273994160653),(2254,7425033918024812552),(2255,6627467174693007),(2256,8987709009642655),(2257,3772200457488108676),(2260,16246305294985),(2261,1893766672344686596),(2262,52769425),(2263,49888915),(2264,8176613294420616),(2266,605636461217432907840571),(2267,2143972039743123820678),(2270,54345361),(2271,14596089127561),(2272,52777617),(2274,3500750621911618697),(2275,6837403560780425),(2278,7893279110627857),(2279,64346803),(2280,57768123),(2281,15971561345672),(2282,34286444177),(2283,32805857988),(2284,1755761181202057027113),(2285,31736307343),(2286,3735817413582200452),(2287,12393708110518857),(2288,125603),(2289,12393708110519885),(2293,31854776485),(2296,8600954451063346),(2298,8316591346833933),(2300,55937177),(2302,31326309001),(2303,4259644135578360484),(2304,55915673),(2305,7507624616864913),(2306,13766483585673),(2307,15146918431385),(2308,33738286738),(2309,20492642438669),(2313,7221460869135),(2315,32123213455),(2316,978831978921768001546),(2317,3908494740693002),(2318,14389802781321),(2319,10280714513697293),(2321,3717134510257938052),(2324,1911781071257608207),(2325,460271872022596196981351561),(2326,3842321375841801),(2327,16246439516873),(2328,32136582823),(2330,8989227415596190),(2331,4757809466641222660),(2332,12674015933009960),(2333,5851892951566345),(2334,7259959083209865),(2336,6837817086647940),(2337,10351222039006729),(2338,17556010027170),(2339,16447352950406),(2342,23532479111),(2345,7048439326118534),(2346,10312046829900804),(2347,57767597),(2348,13150294198927),(2349,20899322417165),(2351,16035036089990),(2353,12530342776457),(2354,15828877659785),(2355,17482441612864),(2356,10492439491008010),(2357,15829951401609),(2359,16242941188772),(2361,16378768200327),(2364,16036111405223),(2366,8949980806598302),(2369,4295746193206367394),(2370,8069890065390249),(2371,14110350187659),(2372,5921432907304991),(2373,30106267712),(2374,4042272049052555840),(2375,24206461151824),(2376,8986886527348377),(2377,29046966420),(2378,3772092912580758660),(2380,2143793094706740152453),(2381,21244477504),(2382,8351777895306911),(2383,18500448966154),(2384,31736304273),(2390,13150430245527),(2391,2310156276534588028047),(2392,4512023976665494671),(2393,7754676513895569),(2395,8988394725660298),(2396,48062111),(2397,34290362002),(2398,25144671894),(2399,4186249252711985161),(2402,5569182390880286),(2404,7895339361170016),(2405,25924320133691),(2407,25550745665),(2408,25281232961),(2410,16791476652556),(2412,34291150511),(2413,15420584689760),(2414,16655527532197),(2415,2254760660663847146026),(2418,28485937728),(2419,8989294794986146),(2420,7507624615810182),(2422,1921962345393937518724),(2423,64072345),(2424,55933081),(2425,64349349),(2426,7048441742037636),(2427,27824827537),(2428,4511927725496905),(2430,27971640977),(2431,31854774916),(2433,1968079205578614054537),(2434,28367716402),(2435,64317093),(2436,34288008375),(2437,34157226682),(2438,17488500085946),(2439,14592597373077),(2440,55634496),(2442,6486522854449799),(2443,16311525660298),(2444,1163753587530411975191178),(2445,27295046827),(2446,2106899606564699736713),(2449,54368941),(2450,32529540757),(2451,31854774933),(2452,16312200418959),(2454,28491966992),(2455,17557085608657),(2457,15348377135232),(2458,3429292678999256210),(2459,6697699686036104),(2460,1182775522676794748948),(2461,7297136859622022),(2463,32932195507),(2465,32538457267),(2466,8070026430335114),(2467,65923749),(2468,7754883078388410),(2469,12003310074077710),(2471,125661),(2477,34291178679),(2478,17557083483823),(2479,14664681468566),(2482,2272956331817464852147),(2484,8175373521340552),(2486,151309),(2487,246838502609915209079852036),(2488,15421648726624),(2489,6697284814307390),(2490,1201199918742383069560894),(2493,31729223825),(2494,31317904021),(2495,27961668241),(2496,7188070305660959),(2497,8989227818249374),(2498,16317309628629),(2499,27564006052),(2502,15145852572333),(2504,32004741829),(2505,31854512772),(2507,22279223282185),(2509,6627532935079044),(2510,13012050987653),(2511,32944525480),(2512,34290130107),(2514,24467505721),(2515,4042592845553278599),(2520,49361541),(2521,3320923559342923305),(2524,12942122764932),(2525,16105367754383),(2526,14179604701327),(2527,8178677567555720),(2529,55918233),(2532,9432437124239876),(2535,58820225),(2539,16034633436815),(2540,34291415724),(2543,49901215),(2544,15970886049423),(2547,34271477401),(2548,21381067406),(2551,1966246616825076228),(2553,12529940123279),(2555,31729223868),(2557,7226149641728657),(2558,2291987043023356463),(2560,4421882509936655020),(2562,24874396297),(2563,16797136160921),(2567,31998186697),(2568,4439367421650088597),(2573,3320923566322508847),(2577,7331016101371945),(2579,25144671897)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29671,get4 s29671 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29671 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x87b525300ba329493c02e8d0473300b873122bc02e22b515700b915548fc02e8e2523700ba18d48cc02e9fd522f00ba1a948ac02e920491300b89110b9c02e0b9477f00b877d489c02e65f4d7b00b8d79488c02e901521b00ba5d9485c02e8e3521300ba631483c02e98149c300b89c1480c02e97351fb00ba5d147bc02e542432300b8321478c02e83b41a700b81a526ac02e26a51d300ba215473c02e819510300b9101466c02e6624cbf00b98e1154c02e80c452300b9fed13ec02e32f405300b805111cd19a8ae8522154446f0cca64e13e446b11a91ce11b847265251cf84c9cad16ec5ba2f151b758196151cbc72e1d695e10a9ce361a4867e095a7361a4867e7e6825638d91b600b802a0a9805232a8c9e3238b5e0118caa32391ce37d404700b8c3201151cf138856946dc02e00a8e361a4867e09582a6014851a1389cba0a54b5700b8b5e2d580be0c8a0260144853214959651851af94493f1362c43a36251834609382536518b462985d46ac21e5ed51a73a798d9465d1925e998521a19819464d1925e797c1464c66a1a79831463d85e5f3866a60f518b5f3869e627517f739869e7dd42131a79f626bb99a27dd9e3a33a8146084513f144975942bdbb642b913d44ec09e1d150c730e8ba632986a21a79f9a431913945dd1726799a0219c99e945cd1726a28686695517319a869e69b516f5f385365dd51478418c3a19a866e43350af1a8868a42b513f1448ca144edf9a1969bba6f080261a7a5fe6e2513744d9dd219a9db544dc69e1a19da144ac296204a325446c1169bf8e5212f510b5d885365e650cf6e290c714499c1428c54668c507f41f990d3f1cfc64289e4a1a29ee5428cfc61a8866e7a2507f41f86726b8851278b507f699851276c50272d4954d3fbdc1619b9e8d3f1dc126f486726f84f3b2f48bee0cd4e5b71e9ce219c9c9932cda5a69e866a67c4ca7839a105326cc9a84b4c971519a09230e23e690480f7759eea14b9a8d1e2c02e5d090a297445f715c829500ad1f64339196442802a478880e0a58f3a32e8cb23298c960e191aea1385f6474402b3ce8fc6442878a2048fee3ce902646b802a099827e48688c248390c6480a35a41f48c30ee83b237b857100ad10a2048fee3ce8cba0ec802a32583be446921a0e5917a396a35a48388c248091e643188f61a286b271d511b30b9779442cfee0ec83be8f09909433c3923ce507f0e5917941dc2aa1c850270e18f393fcc2a209f91728bca6bd3fbcf3a3d992313f1c39246543b73b283b60ef88920ae87213cec09e4894a574339bd66e941ff00b843600c80c204d41b33ae81fd062c02e0eea29d013e3d620e404b0029efd00fc80e0a5402f0628f3a47ea79e48a8fc600f802e295403f0e5917d00bc18a00b804e012803e06c823a9624fc748a91760628a5606c91a92e1c81683f876520fcb868ef483b669857715d829515ec8ce002451b15e851a0a5483720d940e55e883e55c483720e88365cc483b510883a50b46c71ca86361ff86c640c4eaf21782352a6c34624448572e2a3691f4ceae818460b215860a84343575d0a0ed09ac26a0d543632a68361115c4561f443ab03383a93e2d0521974ecf3b38c9e1c7871a1eba649081cf8a07d820669f4f8b6d0821e66b4f1b0aaa4563c64daf36ba6f53cdcdae7944f1b0aa9fca1c3410f4ad810d3bddd4610f844e1149caa651951a7b74ee70208f01356cc2aa03410f885974283ba316356854a8a0810e04d4d8b3628ed1217c1b691141ff2178dfd03bc0ee07f820e66f4c67319940938fcfee1404e3719fa1121a44e232aba45d11adcea7b8846a66542f72d08b660bd498f2638bb1305cc168bb4c133058c125b847ef32283d61fb4e0b09f8f8a5069fed319c38299649ef27b8c651e5de6a1e59e01376cdda118a475380d96e0839abd376d90210f9915367c42a1098c9e8364d9b3bd93f9362e4c65cb4a37196867d24dcdee2ae9fe628d971e9bf8dd624d4bcf3b4817d259e1b22f3896535ac0826ae4d5b8a08235354cb463af90d534bc726825456f221856d1fbcdea8ff45b36a38ee26bb456f30785b21fb449b15b8499318c44631844e717284e51d5c43a1d542132568211021c0868d145571428555346e63a54f48ef9d288ed311c5c231149fb15194f50c9c9fa95b404701183252c9c7fe2c94cb7116a0d50becf1a0be4c9b589a80130fccb68064c2710ea2692e9e32273c4b9b1649025110c44248f4b97074818a8884b838c9a62e72e4b372daa55a3d24b2b29f92e928ecac628ea2292bccaaa97e4aa30e5931529aca7a5994a5b74f9c9d214c826214455369485527194a3b2b19405149e00a149836524fc93e0e48a3924fc93e4ec49b74b181d24ca488f0eea29e44f436326d836107cc88e07c818928fc8928524a3b0e392fd28dcaba3cd4a2b0e4936924fc396496475f4f7838a4ce47135a6945e0e092fd147ca8a2a1964d13dc09e19e4373225a1e204e436338a8362556a741) (ReplayFast.packedGroup 6 0x2d2a57a95c8a5e1de82e24408ba22eb82623aa80962e54a5f3898822986954d288c02a0278dea4989121080e17e882877a0d98896159809e08082b74488821080e69e0c18366225809e0cd9122471a15e158a17e882a00a0d98896378a61a0ad8b6a2d98b4a105802a0278e9e23b8fd6086802e7b59b4e04f9fe20808e4a3948ace17989a236b843124cdce6239dc0a1a09e791e8d12271b451f1ac9bd9044c1121dd441702784161478dee5ba46632e58135147c51e0e58416147884e2998dee2884417147884e1988416299802a1e888e62a18932801a2467f681ce2f68c020e4924299d833524cc8e629b8a861989329239c662279809e29c97021e8851e213809e82194991e8c51e21386621058a66158809e23989322a08a7251b96b200f8a5e074962a1e896ca17aa20a22293b61b395ed24cc662147809e4ce88e72138a8629b8a7e4c2926e074a20a0e49249147c662027851e239a51a2a18b29239c51e02784161988de2299888223992f629c967a82193d251548e72a192fd147c09e1988dee59a92ee1478a7a599a0860e09449198c8e62138662299809e4f848e7198809e5a6488300a809e3988d7a4488f0a23946632208a7e29b8a66570809e38c893297e86620dea35a4e9493351389325114e33570884e0e4824209281b651a811a4d6488329995c237b888251283924d5a35a090946606d8a7651f488337b884e59c48274668881105ce3237b8416209904a29b9681412d672209ca66213882629b8a7a288d31e5709485209d6da2138a662a1932a5709489105c03e38b8dee0278e4610593e65c04417299809e4b684165bb963259a95c2209931a288a7c208790494f9c09e2998a725a6809e21389e64f8d5c2526538702793fa21394d54a3c24a4a352db0279482213966949dd2764cc94520e09685319cc6644e52b370e9b861a29c2148ccfd610d51d79c096693eeddba1a19e39370c09e3ee86863709c553eeddae370ceda4d94dab8c592d935ac4061794a1700a8ae62fc8bfa058910235a914654c962617d49e70279339273c6e217949cb3a7913a7bc49bf09f977926ce11e3408df5213c3862134967894a705213c8de027837e4ce823a5c5480f7679c3e1a19d311e2c02a1588daa45545fb21c8a1516bc9b22798dc2259421b0a18ada47e8136031821915cce8a97794090bec2fa4dd4297333895e32d426b69c99de1a29aed065c09e23b9122203402f00a802e0c1a40230b85065d0a37a314834a0cd878a2d28b6a0ae835a26f819655887b6204802a00b8c2e0c183361e2835a5d091fa0d2a37a141884e9008b4a2da82ba26f81960588c525588ac613685fa15882363cf854a4808e55065cac600a91fa04f8c2e07a8bfe27389ca09a857208d854a10e8dae0a585f690e84a647588ee16b9232188900e4048fba438819548cdb3e6d299ae0049b21065c19600080a68299a113cdd1228b195c536bc43a0278e4a997889e179849223b91227bba43677545733cd8572641426b30b803e15c8f3609a49bf00a802e30b83060cd878a0d6824115ce70a37d45070c1974200a8c522ae8c3285b850647e819e26f816255887ca9a445072ae824a141a35228345070c1a16e00a92322ae824a37b971e06ba3160278506204907a44845072ae93864ac8a5a4b38dad0a5c5720a5404f141804d431c50643153d71419c5915bc50615b5373141937111bc50611b512b141912916ec50616e4c9b1418c99043c10e0a54b831418b8136bc50636b4f371418f354f2e71a0a547ef1fb82954f1e50a0a553af8cf829524dc9360a553ab937829517ec5fa0a54c471418c454e5c5069035393141a53938ece3a0a5538f14194b14e2c50670953878df82954e0c5069be537f1419e5d4ddc50653c535f141a07113cc50613c5353141a62d455d1560a54ef31418ef14cfc50682f5337141a12d47fc50647f532f141a7b14c5c506796530799182954bce2820a5519f141919d4bae70e0a552e7141a3194b7d45a0a544d7135829537ccdf20a552db9a282954b3c50699352c392b82954afdbee0a552bb141a42d4adc5068f552b3141a1b54aac5068c74fb31418fb1286c506286511344482954a9c50681352a31419fa1159c5660a543d30f482954a5c50683445631588295156c55a0a544df1378295136c4da0a544eb13a82950f6c5060f643e714183e5378cde20a54def37b829537dc50637d44ff14184fd15fc57e0a543d70f5829537acdea0a5456b15a8295204c50620444e3138829515cc77208d849e15c4dff00a91012f2ca7237f8b2e2f25137165a4593c9d1367109c6219c9c4520ac7da20a404f3c9804d182c302182402f00b93952a6c02e2a6435700b8355070c02e0704e0b00b8e0949cc02e8ee4a3b00b8a39223c02e223453300b8531254c02e254499300b899117ec02e17e4f8f00b8f8d05ec02e05e49f700b89f5086c02e086413700b8135498c02e8aa514f00b914d38ec02e38e41cb00b81c9495c02e)) (q (ReplayFast.packedGroup 6 0x30ba3f21748d1a1dba125104c02a02787861de867a84f921612d8aaa0c3841208d4a1700f8016159809e285912222988369b9481f207925d285c41e3a78dea894803e37b801600aa13e2858e0a2cda6bd285c41e3a7a13e0c38c0230b801600a809e19e824a090921691e80ae38aa81e2948b427f14a030278c4e448a665254ce46254441f00a85662148dea378919a495841d273c89a1d9854d214c09e448851d1e8c60217f92fd153c7a2153483722e885220d497b0c5987d239e4aa7e5482f476a35e3e286591cfc73e98247d7209882e1a19dba69c99321f59d3120bde3a6bb9d9e1f599a1209de921a19f91207c84e4a447bf988913a0e5a6590bcc2f290f478b5cd87890f8c6e21bb83e11e2d83a1cfd7ca1a19899181c316229987d17ad73646545e709e910220b9235178ce7246e441739fa649005cdee005440f60f97ce1a1989d04ac66a7b54113280a011025e32e001401b1efa2c9005c01a37a802a0058e1a39e8e4a38b8e461058582159809e4489f6a7399ad21198111005c016006856204a809600fa11104ac6d61b485e1025c01a04a8e7e3a080961798f4610345e7006812a39f8e7a3a08096159809e3d59122080803e169440f1eb88a104ac0160068dea158802a45591da5be878a1038775005c01a37aa0f2005801a37a8de21058562159802a02780864489c6e46281a2095807e392a4e6014803e9928e822b8a112553815617a86f6179408700a8129005c01a18c8de210585660218e52005816e0688b9a11d846272642f73d19121068d17e7b5416f37aa0f1021c01a37a8de200a808604ace2e46688268ab812a3d1408715984be02791225b780962c2401b37a8de2159809e0068e4a05b808654c8e2610c9121021c2f6021801a3948566068877a0bdc08605b801a025856688e803e8afa65e0bd851e17482aa3a78efe9af45d3169a6e90bdc01a05b808688ea2be9978549021c01a05b85661748e260bd851e39285629398606021a3f23a7460708c81160fb87750bdce4a37a8de2025856200a809e19e803e08c82f60fb8771174c16e0068e4a37a8de200a854a466841d152c09e448443300a919a207441f8af8f450fbc9ce17a42f708c85ea1798d6a05e88a10b3c07e94a8549068e6d21e1416f0068e523928dea3788096158856600a803e05b81a212f84b6101817a1de81c3027827e3a7912229741a315985620258de237a801a00f816e00a81a20708a7e09f826e09e8eae0278e9e31991228648b09070e2ae1dd41a305b8e5200a809e068867a09f826e09ea09a0bda3128d882ce2b3873207099e1068c02a0278ac608da74e068910229f42cf0278e9e0ad416f0ca8e52392802a93983ee05b82ce2b18aaa08c854a90285ea1798a160b691020588be6897a1890b3c16e01f8e520278126929827e0b382da25e8e9e208919605f9122468984a3b48d3610c416f01f816e0b5a5290fbc09e0fb82d612485e608c86790fbc43a00a84b289d817a16988a27318cb208597b67709c4e19a9da505ed19a05e8f45006c3ee105873e181806a107801a15885d23f6a09e2399c0a70188de08584668d548e71a09daa0518a4d174c7fa47c85d24af43ef15984161cf858215899f67149b9e0519ce62378a4e08583ed1cfc416159873e739841e0068dea10585622398e9e1078de200fa61a1cf832a0cb801a5898096105809e09f8e62621a55e2a048e738b8e9e894827e9ae88ee1de8b2a69f9dc636b9ed11cfc41e006809e1cf8e61006cde21058566391801a73988822e6843a9cf401b4138e4637a8416027801a8948f4644888e5006ce463788416158801a2e69ad27869f7236bc2165ed4b9b391802a0278b9a25491212e6c09e05f412f220a73d006c43a3918de2105856200a8462117801a939812e2208e9e7b58b6709f878504bc07e152812e44081a2090441f1598416107809e448a3312a0c24219e441f15984163788582158802a3c88e2e63691562a08b662e68dae10e90c210787752e6d9f67149cda73781462e64daf0448b6b6b38686697411301a8216188901681d9f9647c81112d9cf2639691722ca814601a821643986212cac45e1199ecd2a0ce2e00a809e2548d3e8cca2ae1dda84605f4a7f29f945e4da83922a04b0b4ff884e5374a83027949929fc09e21393b20de969929ede062c29e2529cceca1c84a5700f8a5d147ca56723851e7a54a5f16988a2288df4a733868679a47a31e89cca1a29c711e8c6b21a09e65153dbce6e686866fe426311f99cd080df4a73386b26ff4097025856600a809e37a8202394926200fa57299f8652844908e8d782ae153921e0748ace8bc809e09887721e842631de84b1080cdea025841600a926200f830695c95c299fa11284f809e4489ad27dd821699641133399f65025c20207481ba368856600a8a223788dea4988096044803e314a5721de88ee6168a5d044c1ba071802a0a8a57244082620bb82ea0448b95025c1d206e8da20718c5200a8b3a) (ReplayFast.packedGroup 6 0x1de461b027817e1e187765dd878a0b7a27110ac09e1f584b605f421b10a84120bd8096119823e01e8d5637a8dee158802a02782d608c87863988b6a8e08492495a0ae086912268b9aca2558a8d10ac4120bd809611981ea08f807a158823609082d63928786124861a294862268b8fba20c88250eac49213142f7025846607a807a334856201aa43e0f78fda827816a05188de3ee423f01e8096334856215991723c9846601aa43e0518fda827a05a159807a45c809e20882161da412f05f882104acc4e3a78b023f596261c5877a10d82d2190407b3f5802a4558e7601e823e04b85e21048dee47196260258cd23558dea378801615885660278e9e2c0842a0ea83a60bd8e4a04a9122298899e04781225438492876867904ac12a7849aca7d38492051821e35799790bdc2f67d7442b37e8f464489e126b2814690f83a38228add01ec23e04b85e20258cd20e88dea005856202788e20f38fde42f807a37e8d1e91c895e3f591ba8948e6a3d18f7e4488d9664a9dba932866a1249dd501ec12e0f38fda41a823e178841237b91c658980963558dea3788016159802a0278fd68948e9e0ea8aea2c083a601e822a10a894a2558e4a298912204a8492663442b0278f464489e92667866a1249eed0eacc4e312912239098950e9c42e10a877e0ea82bd08fd1ba39a85660258d5620a84b2027812e05f8e9e37aa252178841237b91c6334856204a8e4a997827e08fa2127529eca7759eee23883ce36583a508fc0161c6870e0ae823d20ac5e210485660258d562ca84b60b58dea894882a3a78fd61df812e58982d61de9fae3558dea00a809e00f954e47e8156271890e493a65e2a0490f1de8de2005856202791223908e6256d8b6e0ae86e620d867a7d19e026af81ea5ed482b1de80163148b5e313872208fc03e229421b33490ea43b87da3f483ce90f9f966869a420008d2a3de420775a8c626af412f11980971048016158856604b8206025843a086962608f87a2673845e65047a33f5a4c908fc23e1df84c5086c43a08687a21a19e4660a98260bc47a310e988a2cc988e11884c666482da1e1409704b82060058562025821a1e886867899ada7b7882a7d98e4a7df97b6164820e52e8492664482b04b820602587a21a19ada1589e2637a802a027821e5ed9f7e49591227e147a3025812e0818dea158802a0279e826989dae339806a0519f963f3a0ba2b79e7e49591227a1421b19a869e7a0409704b82061048dee15891c6086809619a9a6279b9dae1e881460f38e4a3f38d2679f40977b09a8277283ce05180963f39ece82e8e4a2b79ed91e8de76698809679b42bf00a80ca02d84be1df8c7a40f8e72455421b589812e0818412005856200a821a08f82be03380ca106915639c8b6e1dfcb023a742bf04b8dea00582be48c871700a86e21cc42bf005812e1c582be1b8803e2274717378803e98642bf158801604b820608f9626104802a0af9faa0d9954e0ae815610d91fa3278e950afc562005812e0818412086849237b91c60af803e20d42bf6ac9f2e65a80962978cea017423f3148c4e2fa8bee93e87f60c59875086d626005823e0868fd610b423f2d18b5a131421b37a8e9a02d80c200585620278c9e39d842a1b8821a392a65e5419f826b79e2a03b97b5086c0161589b2a236928d081c02a34f9156394841237a8dee3788016086843a117842a932842e18e88ae007803200d80ce0af823e09c91c61c582061e892c51c5c02a9cf877e1e14273636916a3a1951680288a609c8715086c02a34f91562b8841237880161598b9a086882210384960bcc4c609cc2de1e1421b3788b9a34f8e521048dee005802a471812a1258e9e9cf8786932842e2c1890e09c80321df412b2d0812a79e412f1048dee3788016158856620a8a660bc8e4604b8b9a29e91c60868b432cd866a69c809679c4b377b280966a3421b41396261048dea00a809e8948e9e2c08b2a12a827e1de824a381867a55382ba08681568024b2b3a78b661044a7b027882220387d620982d612a859e52d94ae0e4936d04bce462998412378856610e843e117812e7488a16203412f10e812e376a80a752412f299812d285c88202791222f187761e1819a34e82de94842f320a841237b85660bc9d26687868619a9d8a75091c675b809610ea80a44542f320a841237a8dee158843e285821e0258a7a1618622405900e81da0ba0bc4a7b76b868629e409708789da02583cd285c56269185862cd482b158882a2ca9a1e2858b372949add20ac016158809e3948e4620a9d0e75f8b36760482b3918e521048dee3788562159843e2e6a3327dc9e1a471882a7d38fce8b44b3716495c52cac5622ca9d7a7448e4a7619d8e1648a512cac56210f8a162948a5f7da9e2a3928146085a4367e04a530058a4f02795c5285c5861679e163929e21107c956333902d104c412107a14e3a744131078e9e15980162858e5202791ba39c8dea894a65e4488e261048ba237b803e))) (q (q (ReplayFast.packedGroup 6 0x22986fa1bd835e07281563688a4614ca37a1bf807e0a1808e4cc8b7208489ca304a65a1ad41c301e856600a812e4558e7a71b801600fa11203281c208fc99620d9cce7af869e7d241c3159807a00a812e4558e7a71b85620058dee3948e460688dea378809e10e8d82091a0ae2cd869e23486ca450412f032807a37a80161598c9e35d8e9a00f812b0279122992865671b87861b48202047e14a20d40cb391807a37a8de200a919a0868f462f78e829a1407b37a8de200a812e032919a01e8e4634f8cbe3d1407b0328566158801601e812a37a8de204781c1087d9e619c9a01070c09e10c8f2620895c61649c86729867273d411f032809e1598562005807a04b812a070841237a802a35192561cc96260af83a642d8e9e12f924e2c08a6209f80cf0478679032c12e032823e3518e46027856601e8e4a0058de23908a1e1048dee04a80ce471912273a9a067399cd6087895601b8cce0bd40cf02782b5032c09e159801601e812e04a841237a8de210e80ca09880ce1e882b5033d8fe11e98f1032c43a00a8d3e5f5a4be93c863a2b880ce03288ae09c877e5ce423f159856208f807a0279122719423f01e8566027823e4489cf908fc07a005856602785922ac8dae68141c33138c4a5e6a01e5ef85922ac97cd04ac12e01e80161588566070812a3148c4e2fa8bee93e87f60c597ad070c12e01e8412158856600a8ae20a497225ca9756455820e3518d3e5ee94e65ed412b04b801610482f2124843a1598de237b8dea01e812a0ea856200a809e08f91221cc98da1b8915607087790eac02a0278e463928d4649591223909a068cc9cfe73a821e33283aa124a4c90eaca1e73a990201689620bd9cd68c4a3a682b42f727687e504ac12e01e841237b8016159809e471877e0ea84c612582f6392812a26791226819cea6409cd6739896227696ad0bdc43a37aa252178807a15885660278f46448823f7199a066409cfa051820e90d41c30b482de31e412b04b841237a8de2005802a466812a495412f005812e3918566158807a1048de2091823e0728a4e3948882a11843a00f809e17f860231692f6587824a9d9a40a07095dd091ce462e69a067198dae73e423f10e812e391841201e8dee3788562159824608f9a05091ce463948a1508fdc6673e8dda08581462b7a3fa4019cd6827806e05a412f01e812e1599c321589c561618a5273a421b466a741072dcae70f9a067199cfa085844a5ed412f04b86be355807a1048562159809e072821a0b5876e445817e091421b00f81ca1e1843a04b86be01e8562159809e086a15a4488245086c23e159812e01e801608682f622943cf19e83a3553832e0ca802a027811e03d824205591fa91e8bb22918b6d0bdcc4e104832e0ca81ca1598d561e184b65c8843a04b86be01e8dea37b85620918a520e89c1e370859e1669c6271782f66bf43a3313832e0ca8d561e184b65c8809e4d98eda16185921639c3a70d9afa0bde252957424770f9a067198d2a161821609183f9086c09e29c821908fc566072812e01e8dea005802a02782ba1b9803e1cc821b20d912273341cb04b8d5601e85660278ed212c817e72b81c20aa9181070c41200a871a3b38ec2455412f355807a1048566027809605e84b205f812e3a79cae09fa21104bc09e1598412355809605e84b204b417b1dd877a0b584b5025c43a3b48782445407b1598096355823e08681c212d87761598096355821a07084b608f87861af81c21598096355821a12d911605e807a3348412027817e203a5aa09f8d2a424821699699a1070c17a08f807a0258412005856202782f60b482de07081ca109a48e10b86f21b88d4e5458a324488fba209846616493e9072c1c208f84120bd82de0b4807a00a80ce1dd86f210895163a19155070c23e10482f60b4821a05e807a005856600a809e1db81c200780c210688da455876a636a1a626a8a55070c23e10482f61db801610d8d4a0b78d4e351821a05e80963558dee159802a00f827e440a3129df827a09b82d20b795161db802a0278e623d18ace07081ca7f442f705e823e02783e21de421b05e823e104807e0b58ad208f84120b5807e05e8096158846608686860e882f634a83ce69a9a323658556419894a87499a90f3cd2a1198cd247c898a3f38fde1f690be1de8d661af894a415a1d26cc42f774a9d020bd9a0d0e8c07a37a802a02792560e8912274c43a337a807a00a925615883ce68c842a96a421b025823e10482d605e807a37a8dee158802a08692560e883ce6939aee10ac58629443cf0258d2a119823e01e856202791f23f387da1de91221af8fba16183f90e8c07a159809e448880d086c21a7469a2a76682f705183a247c421b11982d601f8cd208683ce90f9ac6693a0ae2528555086cd2a3f38fde1f690be2a58d66252877a87486be4159b7d05ec2f6025846608f807a355841237a8de2158856600a809e00f821a0928e4a2aa8ac610a861a96a91221cc817a22491d2) (ReplayFast.packedGroup 6 0x2ed93110ced2e24bf89e60ce93322dd84bf4d0a59612f433b0cea7864bf849b27983430e492590cec49a4a089e60b9884e4be8b8a843837a454924643ea5de34ba1010b9cf22247423f36c8e5504fc13e2b6a20e21c8bf22f593c904fc13e0b980820ce92e621981c208f86da15197521a897710cec13e2528ae22b98bd60ce8ea2005855a0a492de19783421b286b633689e235b433b04f83390b9cb3a2d389a20b98d824cf46db08f978a1a898911b2d7525dc868a5d946b75e298921a2982d0d0d8825e1868a60842e70ec8b3a2d389a22668cfa2f58bfa04f8342005855a3938d72941413f0ec8bf62fc8ada2b98b4e2f58b3a022828a04f89a234882e504fcae62b6808a0a2894a0ec81220b5811a3bc8f2e3dd8d420398cc204f86b6620977222f98911adcada1ef46930828295196dbb614490ae1969a8919dd10a142913d196d0ae328866e69b464f5f297ce30246431a4825619f407b71a97a201e46338cd9aed17ec00a7ca40ff502913a0dea2c1039c0fe4404063257a72e01880e515fd19e15f85f9186dfb632b922d184cc3210845ff341808a0f945b316c9ada6a08ede6b745b316c8eda46f45f33698d0637d45e34dc86590f6c81a0f68026800457f17c938d15ace520ea45675cd8b6d158ce1a39545573d88a2514cc1524e344ef3d68855131caea1d144bf3d787d1124e77210a42970188295119cc9a00543b70ed924d0d3ce820d3445f4f58559112d90617d44334cd801510ae32615a44271b7a2dd041c10603c8423148833d106c02a457441314586750e7c4520e743e33af90d9017c46201743cf1ca8b2507bd0a625a90a6420909e42188f630689ea07b87610eadcba15f413700a83069f4a31604d43a720e92ce8c943a337b8a0d0d3c7de3c7422f085822e6b3431702b81890bdd7f638d864e19f42f30c887f10afdbc619b9db90add2aa3a788120c4a13d09cda7219b99dd01dc95e3338d2a01d426369485166b942472d195cd08fd76a151984d089e5263a7421f9008e9d084c51632588c268f9a4644d98a9070c49e4e2411f0ca82ba95c835e98d95d2553407b047820623b807a02395561c995324648ca68558da620487b21f2a0360cb9375047c72602381c254c88d201e9192555802a204811e329832e09b82161ec8fc285284ee473910249a80ae0d342071d59181070c1c2092872602381c239698ee027822672341c302398ee01e87260709b0204781ee08d98ee1c9a15611d8e5212fa3e24a741cb1f29315070c72601e81a20549532464955679590964d487ca044861255341a31c98ca501ec726047955601e85f6023955601e9c8272287260689c860709c7e2348206250901e08581c9081cd8e7228cd654c8dce27e89d22779c768378e59072c62e189843a11285aa708a7ae6c041c346c90be40788d211ea4b5068c08e0689c8a71f8ee21c9882223596a1068c726555808e01e9c8272288222358ede3938e5a2778dd244190de3da408f1c9811e555808e01e98ea0858cde117806a23483dd023c726023416f05b869e19a983505bd7c619c97a1047d17208740cf61586865ea408f14d9171006de6a6ff866e7af401701ea39e006807a37a8016159802a047816e00f808e97781c2844876e446873202788364488c667d2408f00f816e047801a023807a37a8dee0058562159802a068843a02784169928e8203381ca392a65e20d91227809f4636b9abd033e64a3a0a1120cb84165cd843a02784b212f870201f88fa0338efa2c3a1fe2cf81ea0e88e4a99788364489e027d197b66af41cb9928e8284484165cd809e1b686d612d88fa072a3ae033c0ce82b41cb0278b3e0f341c300a81a31cc809e20d9122080416f006807a00f816d047c03e047416f7ea812f0ae908d047c01a01e8dea0058562159802a1cc811e04b412b73382067ce411f027912204a823e1b58786070811e97795027d29a86559412f027a112448877671b401b01e812e1b4801a1dd40cb746859e78d401b005807a1eb80ca00a8dea378919a04b91da3a0a65e1b4889a423801a327934e489835e9dea6fe1de412f005807a1eb8156023856612c812d055c6f66f9412f01e80ca8e7802a37a8de24668c4e1eb97360238dee0058566027812e3b4817e71b82560cb832a8449fce87da65e9ad81a2957822e090881d04bc6f636740cb023856601e80161eb889e1b486f612c809e3b49506229830631486fa5cd8dee05b812a71b8e820cb954e0d781569578da280a8e61023c07a00580ca023812e1eb8d3104bc08e00a812e45580ca3918e5201e8016158854a0728246084877a1588e46005807a032802a04b9156023854a39481ca091803e04742131b6864a08442477cd9f466af91aa78041cb10e81ca1dc86da1b5864a55d82137ea8835072c43a1dd81c31b5864a0479575023c07a00a812e4558e8239e8e7e2b880ca3918e5218c8dee0058562159809e1fe912271b81a24628266095803e0ca832e553a11208b81c2)) (q (ReplayFast.packedGroup 6 0x7d0415f67585167ab868a42840e71ee845d032c73a21394024fb408f364883101ec0ca005809e00f832a057912231385f601e8cf27fca2521f4a636281407b027815e03980ca0cb832a00f801600a919645d8216237876a0eb808e01e9cee07c884a24da35a24696722789cd107cc09e448802a08188ee48081f10ebc09e05780e645d82161da88de0eb9caa988a5de00ba5150ebc09e05780e645d82161da88de00585f64489bf201a8cde0f7843a10f9d2234fa7ae207971e33d967227883ad057c0e60328016463882233c886e3caa2523a7a3f255385f609d828600f802a98d815e1988a7d039c0ca0cb832a00f801600a809e8448f6e105a64a5cd8e8207c918a039a5de17d87f204791fa484867a98aa15107cc0160279122313a5b2302a63617d40e700f80ca9928e82323973610582563dba1120cb832a00a809e1fe918a302875a130a636047815e07c85e65b784ae4e1a152182839228e80e64d845e700a88fa0b685e51d6c01617d471f09587ae95d8f49096d7125a140cb1d6885671b88823139532005803e02185ea8ab80ca096a6b617d87e65c49139096c8822159532021a2ae00f80163c388be7f340cb2159c6e027888254c80868ab95c63b2803e00a88c23c392027f38036010825a92f85021c78f3e032475b2159c6e027888254c802a21a8e92021a2ae23092027f3817e00d875a92f8ef5230c09e8ab803e005a6b63938e1217da77609088b708b8769021c03e00586561948c8e32a804202188b521ad6a200f885671b809e220953221380b621a802a3c292027f3865600da2ae77da48e4b2486b2159c6e027884e02d803e220953200599da21a86561948caa22fc04222dc50217d4883215854a71b48578158e2633c8016027803e3caa2523a7904e280912230b8f4638b918617d481f63680ce54c802a32f881e13e484b30b89122e89fba881483333689e220acdce209e0a2001481f005919617d8dba55345937ab807279840cb03285921619d99206c572213a621203c5220cd480b8fa9ab61459a3d200c42688e47f72d482f91fce02e17d46fb22988365eb98461a798791a4c6fa42340df01680dd150c06e3368809142c05a9e4416f3f185461428ca1033c16e033981d0ebdec61a19e41098cffa14f82626b983ae1509aea6ab92ba4de82b666f9abe21c9aee1fd87f21689aca4a58c8e33ea5ba6b79a7219c9a8e0708486631a45a68b453f151853e1449f1e78c82b67e38692022a73a1b94693151853e7c788727d682b67e3851278c92962068c8e33ea5ba7de9e8e19c9eea0708486666869276543af3fe82626b98d8e1509aae0ad88726bb9aca33588e21fd843a1fc92963238cfa96e9ade69c8d1e0eb867239b9a8e42e8c821278e92417822a63147f302287f11fdc81a3bc87f39ce826902dd4a23d9949900ec01e00e80363ab80b606aa49a5d0997207a878608187f64489d4a6d387f29098b911fdcc2e4b08ada007803a00d8eae02d81aa5c7a49a65c8c4e38ba2ae939865213787f602c8f46301a2be0cf8afe2c0801615691767488822237817e59c843e72889e272547f72d197e246647f34d9823a4fe934a23a47e730b91851f7c02a1eca1ca1cc8b461ad8e9d01ec69e19c80791f5d90e41f85167e790a1142c50a69b866e6a2450b1a8868a695445b128933d0f6c6d612183d901cc5121518071059c53614286b2671407378b80726ef8fb232388727828ce20278ef24e09e1e059990e96f867276ca64a7e687ae77e905222d9366840a621059c87278281c2059992101cc8727828ce21a8868a7739db20709922059933e0f69e1e1af86d601c9d164178d2a11687da921416710e84a21219e1e745895e34a816635947d327c8f45072d09607292ba0448e611b2c23623681bb06e884e1b247bf121894d17bc74a1de809e95c85ee19e47a747b872117bce9e09d82861d287861de8dc6027802a9268eae21791fa127971e17b8432448844a3fe84d90a4c29214285125d5451b47594490bec7b21ee87c60be43bb0ec83ba14647a308882950d3c34e3024783122a4d51dce48a39547631ec8731184e76218442531d8825265947633c488866598b560d944ff32284fd1d2c27e3a7406355799a27d880627e146431908a351d1cbda2f78ffe1c5472f2ffa19e32f471732f8dbe4668f451bfc806200437f0df83964fe46f31bc874a1d4872a53146f31cb94da1cd94bd182d50653694e24fc860a53346e77a3868a70546db76e9bc61a29e3906ec1ba4c046cf1dd90761e146cb06e92850dbd32e3d3410b0db810a04b416725790ee43d90623e6a72e05980e11adcc8e661465f1ff939d0cecbfa0c0c0b214841bb4bf89e60d081ba00f82e64bf92820a8a57a87c42e721392fd06ec7fa0b9833a4b881ba0c087a64b441bb0ce92d24a082e64b886ce49692e20b9a14245690d21fe87a62ef884a0ce89e600a8f220a8a14a882889e16081d207181ba440a2f219793262c8930d197c18227989b6) (ReplayFast.packedGroup 6 0x4d38f49039c04600e97360279122313812a03f8bde156801601e8e5664b8042194a5763d286f612c8bcd018ce9e00e80461568142018832e0399c6d018c12a011855a1e2806246280fd04ac15a08440e72f7832e0398caa39f850201086524d38f4a5d180b1039c0461568656476882e1b78f4a0394063011855a1e2a63604a80fe2fa806103fe63603f8e3e3028f0a444412b844a64a1b48e8204a4143011855a3a7878a00e851e208840e0ca832e38f802201081528c581364ab881a198a1921db8b0904ac97a30240e720d820102cc04615688a620d82027f7a6e5029c1aa02b9586075403b039812a97780b21608046156801602787861de843a10186be8ab912202981421728baa6e4a5de1dea2ae1e184f601184da00a86ca00e921647ea13d050c43a39584aa05099167659c3e68b8c92083863d050c1ba41587da403862205099020839a05050cce605041bb6ba999e028820e44c414311090566318fe63f4a43d029df8e6bb9cfe76780a63cc8baa3f39f921f6905504ac0e602c80461568016027812a07086be8ab91221e281c67e39cfe33781422ea85be3959f92767844210f99a212a8b09050c0466bb855a73f806a0059f8e337989e8ab9b828be814206e816a3eaa07690f843a864843e1e182e20469d9e2bca271071e6222139409029db828be9d9e0299131070c0b204a80e601184de005802a1dd877a20681c28b1920238b8f4635f9199070c09e44888a21699f4904ac30604aa17a882877904acc5201184de005802a02785c62ea81c616f81d28528e561e1877a35f8d8235d88ae0ae8bb22518565044ce4e2a040e73a7804600580e68b18e5617085ca02c85ee136855a30b854a044825e00a82464358e721b3a5321e94113011855a99f881e1de40e702c85ee011855a0278cf2413a2523a787d283c912228080e61de83ae17440e701180b217b855a33ca0f228080ce12a8496894904e1f4876e03987220ae8a7d039c5c622286c9033ce9e41387869cf87768fc82aa25ca04902cc046156807a02c80461568016130809e1fe8e568b18baa1708ed212c95060d980ca1829ebe1d4812902cc0461568016172807a39540973128b5a31380461568016027912201e918a4638e5624982b1018d89e19386b25e34047204809601880ce0ad802a02787b21f187ca0cb81c23698cfe10c96264488e9e3f59ff245b827e2c0828609d82fa0448046039805202c921a19e41c30db809703380620ad802a02781c23fe88121ec89868729fd62868ec63af8db213e8cf2025817a12c817d033c81201887de03341c300a8cfe1d89ff5033c0620ad8f3a03381c20db8da64258cfe7fd843258987b21f28f8630c81123a682fa3278e721528e2624c85360728e9e0898f722c48b4a2f197b21de41cb01882b67fd87ca589909636984323e19cd6044a1c20729cea07e9b0d0dbc0620ad854a3fe41c301882b6033854a1a040cf1ee8811018c8121ec802a02780ce156887207089d20db93823bc97fa022861a30c857e895858214f82c2356881a440809a03e840a3cd806114fc0ce0db802a1ec808a1868a7d0dbc1c21f1a16d070c0ce15685f207080760cb80ce156938217c87ca1ec809e0db41c3033855a17c87ca1ec809e11681c20cb836f0989122313a1ca8b187f5070c0ce15681c217c87ba1ec809e0db912209a80ce15681c21ec836e152853d0dbc9862b5a1c9033c36e0338986152436f15387ba414836e153905229f454f1ec87ba208877a848836f0ba873a73f40cf0db803e02791228a380cd0c7c02a027831d0dbc03e18c87ba1ec809e448836e8a38c46571817a1534633220803e1f287ba1cf851e1038632467954d18cc03e1dea84e977881a18c48831ec802a02787764488d7e1cc454f1538596202479f1e792fd1a0da72681868267746b700f8c2e220877a09f8ba2211a5de35486b6259477300a8771220c03e00a854a1de827e2e8884624485a62288e0206e4607314860521ac08a3484857201968d08fc23e20e4827229870e0acce7a0aca67d1d5c09e1d59505207c01617b93aa17d8e568b18baa88285d1202d2b220286b21a09d2d202dbae1a19ba91cec03e14da5a9198c89a1d98a2105bc21666d40e7186939101dc2b605b80e60ad990e01d99d5179ca2a5264593097a03d0d3c0168afa5b21fc8501097c25e84f40ff5cd834d023c016027867a07a878608180fe023455f426863a08d442f805a5e60078c9e10b408f0239ee5033c7ba033855d159c5661c8455f1f287ba4679532465954d151daf26c0868a6c24517157966912bcf8626c445f5c7a22630a954a91e43df20480150f6cc3285b8c020c4a5650f2e5361c442eb3a2a5de20642830aa8ada09f8c2e8fca1022e8922294882821db82ea02e89750ebc3063fc9561084c3ca14041f32098dd1023da8a774808e7b140771a8859101cc87207086d20f68072151821101cc87201c98a62029a4a6b59ac26309a221628075057d9d60578072)))) (q (q (q (ReplayFast.packedGroup 6 0x3a2826a00e86da02a89e201e868a79c41d3017881106ec2ea29f405f00f80d601797fa098405f017803e00e9ba26f1405f06e8e9e01741cb000994a19b9931070deca19b9e71066dee219b9e85017c19a070826600f803a296805e04780260c483364148c32178419b099819a29f41c3099819a29f803e099819a065c03a41e90521de819506ecc2e0998fbd066c03e0c4803a0668e9e2b68c2e8fc89be4e58b1639da66612b8471066c03a06682ea78e803e1449aed066c03e314a14a21d87ae1ed83ae3a7805d05ee6da1004173051805a2bb84d1017c03a0174063000803a64a852e6664003018800200e9a526a38172020951a0479ade11e80166b9817668b848a80585b254041773318d9211e858634a8ff62508dc905cc0020189a8e00e9a061a7869a19a9aee6779a720959fde8e7847200f406305d800205c806202c90723758c8e6bb826a1e182e220b8b1a071406300081766779a061ac9aee05c8061035c03a03541770b5878605cc03a12780d72968759018c02a1e18e9e0b88ada6618c2e7eea13e3ce8e720c0401302b941d003c03a17d4003000803a1d6800200e8a59000c03a020951a04780160008d423758c86330800e03581ea05c8d9220c80aa7d589d608c9b76909806275d88d222e878242680127cc85d60fb417307a81467de9f5a2b0806e7db816a08c8fa28279b7a82e901a909858e2b79d961899f8a42688ba1759f3d050c9e202a40d7003814602080023508cc2375a016047801654680d67de9f8e7d6821601b841e05a9f6e3ea8fa2823814225288fe2baa659050e5ea14e9d966de845207840d70038d92020811e0008dd63508cc20518c8608580aa2789fc243fa0ba1339042160a4ca75d40ab3648829018c14a16386c1003c082047801600e9e32003821607c4003020811e005951a035803a10e849e12280120189e2a602981278c8002747400f00e8082047801678c89d227789e2786a43a78440033318d2a08588d218b901640490f252990e23588d661cd8eea3b5a196000800e02a892e05c90b227789e28ce411f2198261018c11e16185120058146127801210e951a02780627de898a34a9b7a06684ce2b78c767e28176274814227582322908ace2528d6643a90be1f6901e05e419b400a0ba529900e05ec3fa1ca861d05dcd2a05d861e21f90161cd90f211541771d4872a62e8455050c01654689d290e8e65018c11e16185121278012122843a54680624109002402a0ba5298942403861e1ca83fa31c814283a411f14480161278012122843a5469d8e7658cc636480620508dce250901e0474143364852e27489de832a43a2529f6a0e79d81047c216234862d018d51a14b843a12280627d59d763319042161900282e90f240384561d4861d018c52e018401300e9dd6144801617d9eea020951a7b8811e3508dd63219eca0048586160a4ca752411f7ba8cc6364843a1229d4a34a839e104894a274a0ca8c340ff67786a26a340e70859a8e08898c602cc49e41b4097005803a7e39e3a6bb80627d8407b005803a70599de7009bc6018cd920858831017c6da1448269011cbaa0da85ca44b403b011803e011855a005802a00e805e2b68c2e018807a31380e61fc80963cf8e564808786033a5dd025c062017803a01e80e60568c2e0cd827e01e806200e805e2b68c2e313809629f406b01a88e501ec0620178c2e2b6803a0279122181807a02580fe0c2832a02c40ff011855a01e809e448803a0178ada30b8062181809620d9cce98d956203fa61679a86867d240970c1a14a38f877a00c802201082ba223407b011803a027912218180620178ada98d855a22788a61b4830604795629858851018c05e2b6803a011855a005807a39580621f98c523138b5a1be8096918882622a406300e8046005855a01e8e5664b815a0178c2e2b6809e2fa80fe01891229858821018c046005855a01e8e562ea805e30b803a98d8ada13983660f887720188d0a021e3f229f40630118016156807a3958baa017a5de0d98a7d017c03a98d804615680160278e9e01891225718c4e02198da017953217a807a0ca832e5538e561dc8e3e5748f3e3878daa23780323fa84369888141017c062021809e01191223a7803a156801600a80e600c815201781761dd877a480a20a39589ce84e817905dc05e2fd8bde00e809e011806244880e605484ea00c8e9e31395c61568eca6e381c605086e23d4a48e1dba3160d341430509b1a16785966df8f3e6db414316a85a21669d663cf9d99017c03a027806244880e605480865718e9e98d81426e3829e071805e5df859a5f6405f3a7802a0278046448a6b64958cc20549b8e0718c4e156801655387f2230880a30c8e66345859a54f81760178545050c0e60548c4e98d8046156877a882a70640989cd039cc4e98d8046005992e1408e560c9819a36d87761de954e3d184aa88e408702780464488c4e00e855a5cd812a03f8bde0398142010992e0c98085050e576) (ReplayFast.packedGroup 6 0x19d08a0ff401b0268056009801a07480d602a803a01e8dd6019820e03297de7479d76033814626b9d8d032c1d203580560268026006807a375806602a803a03980ca60580cd01ec4a201e806600e820e0329d1e7639d7605189ad032c03a0399e121e89e29019c016000803a64a98e664580da16180669f7407b12883d202a8d0e000803a01e992a63999166658d921618066331a7de0e789d2063407b128803a01e9d8e0399e2901ec20e02a803a33180ca747807a01b40cb01683d20008cb6252a0ca038a22d026c05607480d6005801a000803a6319a526b99a2e364844e02684a26b78cc634a87a20e784124439ac9026c1d20358002631805668b9776009801a02a8dd60339aca1e89add015c02600681d203580aa005803a121877610ba5e61af86d61b8858239a80566949ae66779abe69c8d921e6824e1918f82132405700680d6121877600981d202a842e16086e21bba68e0a7a0160158dd6000809a03285da0da86c9026c016000803a64a809a66640cb009801a07480d602a848610b8582375801600e80ca6059e3278480ce08381f9032c1460329f8a94f806d032c1469349006827806d02ac016000803a78e99a26bb9f8e051806e3e8a0ba05290422b79b82767905a7e4409b036a7dd01ac03a78a81466b7401b0178812035801601a802600e809a03282723fb80aa08380fe006866e76e814601b8fa282e90422b79d325ff9e91006c0aa005803a6f19bda03781721238d3e1e6a29200640ff11d80163fb803a03f866e6f193ce6bd40ff00e9dba4f39b35032c02601a809a0328cfa16440cb005800200e9c1a78e99a26bb9f8e0b1814601b84763ea8fa23e4a0ba48190422b79b8276797fe7e4409b005805e000803a0269c1a78e99a26bb9f867e3866e051806e1209e963e881764f6a0ba7679b82934921e1629f49026e60e00e8272032847a02a820e026801a22c862e40490e201b82bd026c0aa03280163fb847a00e80fe19b9bc65e393da0269af503fc0aa03280163fb847a00e9dba60f93da0269b3502ac00207298e5026c0ca11e80163fb8cc6083803a02a866e0269bc502ac03a76e809b364809a02a40cb0669c0d026c146016816a3e8a0ba93485823ea8f9200589d227889de032809a39540cb005800203784ba37581c1026c42e31783d21c1870a02682c607080ea252a1a1026dc02702a1a225ba20d01ac026000803a7bc994a77581d20059eea3649a8e051806a01b8fa23eda0ba25090420528ade7529b4e7bb97fe7b88cc6372406b0059eea72b8cde389803a7759a8e051800265285920828cf211a8069009c05e2048026017800200e80ca64a9dd669486a21a786726f19c6676e8256689a4120b2820a23480fe0268f963f2839a0d281b903fc05e105a11200e86f61c084067809faa05040cb00980160178002032994a631999a1a8869e19c814636498e66409932689843a08588d290c8582162858665b815664540df70580e66ec40cb00980ca03740e7364806e833a415037c01603980fe051805a082816a3ea8fa23e4a0ba05e809b082805e5cd80d61a884760b280de481809a0289b1e5f79bb2022832e0958552904814d03fc0e60179a8e03f9a2e11da11208888d202885861af83f5039c0e66a3867269c40e70058146016820a05a8faa3e88f9282e80e605edd4a4109ee9039c20a11d86720b29d3202880dd032c016009805e039817a36480ca6a380fe234847619c832e088a45269ca68666fa11268984163a0921e1018f4a9ef88366af417b009805e7ba86a219c9c167a3a1120959a2610586f690484069ef9f3e050cf4a20d40e70098e8a0179bea208a1121bda7be06e40cb083805a03240ab85c806f0518509009c0d600997fa09880d6009886a5fe808a00e806e3448dd610e848602a9a526b99ade68b8d92335839e34a894a10489d282b40ab085843a000803a02a992a645999a161902a41040ab10e803a01680aa78c9f7a76581460288d2a161a6dd02ac05a00e80e678a80aa76340e7335805a000803a0329d1e32d894a248a0ae038c6b627486be05e8005032ccd6051816a01ecfb62509fc101bc0d6009886a5fe800201e80ca01b997a7d59f5a082847e07597b64f684867d791626dd40cb00980d65fe886a01e805e00098c66b99ade11f82224f680e266f848692c87764589abe9efa612032406f085802603597fa21a807a051806e05a8fa282e8faa3e4a08e338808a00081422b7999a7de9f8a257822a11f80ea2ba80e20b0828a29f91de8d7407b000803a78c992a6949e12278820a07c40270358726017800200e81d200581ba0c1a14e887a20e01e882e04b8c8e7ea835e039934e1b4a4b200989ee348843a0389e3264a9a5278481fb18a9e29038c01600081d633880e263181e368b82966b740e30058002051806e05a8faa3e481426669f7a765895e03841d765e9d766b29f5a01680ab41081462bb407b03581d206ea14e887a20e3a2826a08580161b98cd6)) (q (ReplayFast.packedGroup 6 0x196925611684869d089f688d8779000c00e000803a00a809e44880560c1837285695c6004806201a801a3958e5e33e80723ff8a921d180663d183361de88ee2d1808a8eb81fe023805d006c01a0158012018806a027800244883060dc95c68568c4e00f800e00a8e1e3848e2a01e81ea00b824a2b1974208d8e4e251a13a01b831e4669256672835a27b8b6e10e8bb20b0800e883808e02185867649a2a75c9d8a2409911023c002237a621021c03a7839d1a64987a2789406f0278002006912201583060dca15a01e974284e8062003824a3938c8e0f5806e3c0817d01ec09e000801a4488e2a0158012018806a85683060dc803e003802a1da88da9de8652636925601b83d601dc6f2183406b0c1809e0009122313800e343a2523e98e9e5588f4600b8a4a2368769018c012006809e000912201583060dc95c68568c4e00f800e00e802a020951a3998e563878e2a07f806a0188d0e8948e9e41ca5620eb802e23b876a6c49b2207d9a3501ac12e194a00a08ca779018c00e0068056004951a399a43a01a802a0278002448a15a02083060dc8e5638781fe571803e00e98da495806e0f5817e1bc805e6d18eda018406b30ba14e00b827e3be8909018d1b69d99649004c09e000801a448805685683060dc803e0038c324c1a21e141808a84480623a78136636806a54680127ff877101ac09e000801a448800e00f8056856a21e84480623a798da01b808a0c18372141930604da77a0a282a21da9fea01aa0c63bb406f02780020069122015a15a003877612883d61dc406b003802a826860e3d186f20f59255018c0020278056141876a8878c32448a15a388827e1de88ee242860d015c09e000801a448805601a867a0158c2e018a28600aa2260f6971e483845d01acc2e00f802a09f82828af8d529c140630158c2e0278002006912200f800e018951a33e80723ff806a36184a212380762d18b4a3d1a7061c68e4e83c81ba01b4077015800e30b806a832a3f2006809e000912201c8ffe33e8d860f48c4e8eb911e3e9832a3d1a562044406b0038b9e36091c1018c05602780024488e66395a2c6018876a8389c4a23689828fc8679018c056003a5428328085015c01a018809e000912200f800e3a781c60158c860f58d1233e817e3cda2c601a86021daa54224d80761579f521149d7101dd53a59c406b3a7803a023405701880560718e9e0278002448800e0f0803a00a87fa01a951a01b8e4e1d180723e380663ffa6b659c8b8e1c588ee300a18240e4073003802a480974e8af406f000809e09288b501ac002006831e0718e9e0279122313803e003802a3998e563cda2c61dc8e1e38a92563d08f3e2268ae21a486d2055805e01a806e05f8ee6350406f027800200691228b18e56399800e00e802a0f4a2b612e811603ea0e271285229438c3d01ac09e08184ba56d898e2db4067003951a3d1a6b682684a21dd4063000809e21380b5017c03a016dd461619dd1015c0020278259006c0560068196204405700e800e0ad81ba015401b00382b600e805600681b9015deae1449e61006c00e006845a395802a0c1a14a9f4a3b617780560228fb24a8832e3218e420948811015c00e11682b600e815e01c92a5006c09e000912200380764cb800e0ad803a1f5800e1c7937d003c006003801a2048312261877a087881200689861de803a0168886015405b0068812261877a00ea14a015c2ea2e940277b78446751401b006800f005800d006c03a44a801a000809e4488c4e261803a112937211990c5006c01a000803a00a809e11291223778de64948e1e086401b006803a2b88f160c4844a19d8f863238002027831e448a3f21eb91a5006c03a1128c3a006802600e8c3a11280020278cfe06891221f0871d009c03a11282920c486760cba11e30e8026000809e448802a261a28e25489ba08640270008756261a211006d1468e78ba605986a24334007152800300680020018222631401b001801a0099aee21b9aca1d2800263180d60159a8e0b288d24ec4057009801a0019aee00098c621a87be07840070358056017801a009800200e800664a99a20188146364886e1509979001c20a074800600680262538dd60254007074801a009805610e806621b805a00e806a02880e678489e2232895e0019e2a3ea886a3e4a46e775406b074801a009805610e806621b803a01b81467479e1212388ca257806901bc1d20068026015843a019886e017800200e806e74781d6364854101bc05a074816a0068026015843a019886e1ef848e01ba57e31f9ec901bcfae3f2801a1d2809e0b288d2496839a08e834a4d9406700e9e3a02a806e7bca09e234901a18b405701780020159999017c05e0f74057006802600e820e035808a5fe811e78c9f8e21b806e2539f5a3ea8fa210e94a63e4a0ba0159d961ef848e7ba9f7a0b2895e03a40570288586019401b000803a0748016015809a006999a78c9d9601b858611380a23ea8fa2529a0ba) (ReplayFast.packedGroup 6 0x680321dd406737a806500cc23e01a8186001a7be414803101ac01a01a8186027802a001823e05480d206d81ce4408679034c12a1e140a700ba652023406b0068186087809e00a8006039826e09e827e0b782d208f8152218818a031812a17185ce453801649d87aa034806a029812e2d487769488e9e49f91223a4955e08a8dd904bcf561c885a5029c862109973668980a501ac00605783120788bd2109806904ac186001826e09e823e06280c6013812a05783122f4806a2008246078412b05c86169dd40e71e18019007c18600a8b9608d401b0078186001823e0068031013c04e14c802d00cc4f204b401b08f801e05787ce30b8e9e00c822a00640330578c3230b801e08f87ce061809e001826600a803201d814a21ea7e63c0817e36694ca540838650a93f501dd12203a40333a7815298894de3c080c29f9910221e82064489ef1007c01e061803203086f299b820500cc18608f8152007802a0019102081401f00780e6061802a00180e201d80324408152055407718380160928a660278006099800e9888e9e6519caa11894d6534817e86694d900cc60e005802a039809e069a515007c60e0058186001801e00d974201d81aa00c8142055812a0364033183801606181aa030803200780e600a800688192361dfa6227518ef67ae859652b407706180c21c3825a01d8015096c186030870e07880e600d801e027802a001885e1d9825a06e90461dfa6221bc9eb9096c70e884993a74e844e46b83f108dceae19e418708d88da005416f07a923a039870e061876605b42530c4830e001819600385fe0f984fe017424f01c85fe09842471ba877506fc1be94541cb315839214640d30df80d1028c0a207241bf06f837617941bf4f7838617941034d583864e8409b2b180d5012c1020354017094801645e809a09192c601293464bfa2664ce80564c785564caa1ea88281be4408005091e84e005409b026925a899933a4bf82469e193322dd92e201284be4d1409b0b080170278015012d2fe4d0809e093809e026826a002933a0d08062012879e4cc92e24b486c64b1424f8568245026c49a8998fe2091404b0968f6631583920e1825e012925a1d4a57215c824d012cc560968f660e4925a09792d609a804a3e7a4029968e9e026426b1ff92e1097c3924968c56a138245096cc56091a7ce0d0424f0939265094c2e64a0424f49e92862e28ab508ecc3208e8c02021423b0588dee28441630218be22fe8bee301816221c808e0c4935d058c87200b413f2b6813e831405301483221388161046c11a035422726780d5048c122035422329d8aa5035d66202796c608e822651d822258ba14a20580d628fa7ce9e1966289980125b396be56986c657d4227598809e0894223598809e08840d7035809e5b140d709396622a8824e4829662094947a00191d2035424f598809e09342530e19661093d6c60e593125b18386093947684d80560a8a5ee5ad95a615596ad08ec3924ef422308e82225b183964c4423b08e8886852824f4ef83925b1423b51d82270e196c5088c012088823a8de822508ed6c608880125ad823a5b58056414a1625ab8b8a155a3c655a91ca43281a243e9032566423b004822708e9475088d6c6088838651c42235b496c60e58392414930e4ee95f2015a1363108eba5aa95a29fe96b5035c3924f040a339480a1033c22603340ab088865d028c0d6028895a02a4247811933908fc156003808d08ac00e0fa42271aa86a670640cf73f80ce1ab9ba5088c392890416726186fe47f800a05941c31458a8629a40033788001009d5e6009939a0e4809e583411f0808249009c00609f827a5328e9e1dd91b61bc82226a280263758f767b181467b989e257f40271bc877672a801a05e81c20479f9a8308d9e8548025088cef20f1421f2f78c060324003000823d086c0020d1421300085f9083c002190420b0008421080c00215a41ff000852907ec0020bd41f300083a5041c00204141e30008ea5075c0020bc41d3000846d072c002591404f000804d071c0024ba41c300082a506ec0022a6404b0008049043c00204341a30008355066c00238341970008b8105ec00238d417700087ed05cc0024eb400b000800905ac0023a34167000850d057c0028e841570008491053c0025fb414b00087e9051c0029fb4143000a73504bc0024bc411f00084d5044c00237c40ff000857503ac00296840e7000a59d038c00247840df0009909036c00283d40d70009f09033c00273040cb000833d02dc0021f840ab0009f0d028c002658409b0009f29025c0024a6408f0008429021c0028b3407b000861101cc00258e406f3c2a46901ac0020cc833e2f5a821019c0020ee8e5e3958d7a2b34063000a5e1017c00220e40570008bc100fc00215b403b000857a945402f00083a9006c00219f401724f875e5a640130008579003c00216d40070cc8003001800e000801621980820ad92b634192ce00e802a1cc881226187ae))) (q (q (ReplayFast.packedGroup 6 0xe2807a004837650f407b4e7807a899964101ed39e01e8396588407b8999642000801200a804e046943601e943a00182668668a66005407b0468012899802a0139436590800203a810201e943297c9439046e266590838658840f303c8185045e1ea37f41133c18bc9043c1ea1d3410b07a81d9041c1ea07740170928015026c09a0054103046801503fcaba00540fb2b2801503dc0f600540f306a801503ac0f200540130048015039c8421b140df2de81ed035cbee0ce40970008095034c0020f240ab000a591029c94a245408b2528921020c9a6035407f2a780d501dc97e035407326080d501bc906035406736080d5016cb9e035405324e80d5013c1ba00540472af80d5010c116005403f883a0ca0ec82fd00cc6de9b2402703e8079008c00200940130c1809e00080ca30b8012856800600a91d223b877a03a8039004c022004402701c85f209840130c180ca30b8e9e0018026022801a8e080d68de80120c180ca30b8c0e027800204d818293396820889699009c02a0278002001819a5d0807200982ae149818601f8051009c09e000808e00b802a00680065d0819e808905203782567e6923e327811e8db402306b82420088185004c02a0018012092807e069824200980a6414809e00080d203a4027006824a027849e01d40130268006027802a47480220048026414877a01d40270159742087830602780ca30b8006252891a00a91d2022a61e009805e8c5922e000804603a8d223954027000a72602881d602a401300883060328c2e0018056252891a0278002004802d008c3060328c2e001807e08c8135004c8c6028400b5b896925a195da59d8a0a562400300a80020098012448a28e00286fe13780fd000c00244880128a3a2ae008806e00c803e13e821e3ff403f00491228a3800a1bf8de100cc00200491228a3800a00986fe04340274488012000a28e8ab8022466821e9c1400344880128a3a2ae008806e1608002009820e33f8cf23cd4027004858233e8d063cd4023004912238ba28e0029b6a225813a67687425fc8ebe2ff8f0e49886fe00c4013009801200f945e0418002448802a0018266008808201396828e0812629b80d616b837a5c4884a4ec4023004802200fc0125719122015907a010803e3238c9e32e8caa3c28ebe63692263d18002448a1da0c18c4e3a796225a895e65a081a295886361cd9b2e005403f0009122010a1da00f907a00693c600495c6000912200a8e9a92296225a895e605e86361cd9e4e8f8848ea0d4043448800200f830641e8066224805600495c66f98652844a67e19596a2579804207e8b1e32a8736140a62201640670ef87323218c8e05da2e2042863a4b2403f448806600f86fe0024067002801203986fe0419122261812d013c12a2618101008d45e008810500cc1120194003041801200040230e08015000c022005838244880028a380225178c1e05288868738e2a56ba575000c01200c912200286fe04c80021dea2ae05d83b5000c00a1bf912200c813247d802228fa7ce882804e05d8156087800605c8f4621a8002466415738a92569de865104cc77628f878501acbae035403303980230049122008a15a5a6945e0de80321db93b1008c012448802a04c812a00887761de824a42a81ba8d6800629981265a380d6099806904cc01204c40832ae808104cd69a04bd6a2448907a00a81025a0a28e57183122e295e651780863ac829a2168192049812e035a35a06f412f24a8351040e28e38e8e2a8ea8aaa27083620408e5e16e8b62385895104ace2a8ea914a2aa8e5e33b872d049d6725ba8f665bc40d31dd81161de402344880228ab81fe1de402344881fe1e1877a12a849e261816602380021408022010815a0368005020c082034808e00b81c6870938d043ccaa3788561041c0125a641039d0889a3d440d305881c5003c3b230c800e08240832ae824a0ec808202192163dd83b202192166a840bb072810102bcaae035404f0188e9d006c04e001827e3a7801a01f823e09b83160098032027802a03a824e988803a8be82121bc868e199801673f9e964739a261929111013c02600c80ea027802a0819a8e085801600e81a206f403b3a7a6227bc4027087819a009830631495620278006006807e00a823e04d831602b922a09b82568d7804e049810e0529121009c09e001801a01f802608f831609b8039009c006006812a02782422b1a40a2aa80d200c807e087802a066823e02e83ea3dd8d423958f36321912205f8e2e05a855e56d8c4e2f58c2e85a80f209b82da0148b6e9488b8648e86f28ec802502ec23e04a809e0908ac60348032001801a01f821e00a819a00b82023698e4a37a80ba03c810609b82da44080522f584da1a5817e3c68d8902ece4a01f82ce04c80ba3098992541412b02780e700288ce1c440d302780d200288061c440d309480ca30b8086027800a00182660908aaa2998ac60358856201967201ac5ae5a0403300681fe1e1401b) (ReplayFast.packedGroup 5 0xb404b007a786027968647a966a882800e23d8006099827a09b8af649c80de59e40431c9800600bc01e9e1809e5a18b7e59a8c1a47aa20a0608002003826609e826e49c8e928bd967a2be8b2e9a54023008800e0e5801e027800296d402302780d1005c39600340130e2800d000c09e000400f00380ea000400f03a8012012800e52883865c5400f003801200881bd003c012006800e01081bd003c01e0018266004804a0058a66003802e1ff811a96d8c2e0e1a19a524402f007804a005809a2998006099802a00480a200b83c202a801e1d480120e1a19a01486ba40d90d220f804e02e405315c81bd012c0ea0124023007a266001802207c404f01396e1012c012034402798891e5007c026007823a0e84047a13807900fc87601e4037659807900cc7fe5a8401f009801e37b8145009c0860c38c3205781d2065401f0078046003c01e01f801e01c803200d8076003803e023815204280c2009403f00080ed00dc01e01d8072003803600f85be009403f0078032000807203b4037003808d00cc01e026402712d8019007c01e34089fe063821a029401f00b800f3448092003818e3758066015800e0ec809234491668838036063802637580320388006012805203c807e007403300f805600388f28838d12024818e0169166375813e0ec80e205780ca0128bee0c180320614053014804a1028101015c00e8838d12024818e016916631a403f3758056017803e0ec80923449166003a20e00d818e018818a01480c2019809a040406300f818500dc03609d880d015c03e003a20e3448092063805a0098dd601580360148066020804601f8006007c0da06183060074057003a20e0ec80e100fc00e8838d12024818e37583b201280e100cc002030807a845923a00c80b5003c00e0098006859806e3448092022800e00d802600f8dee01783164c18c2203680563ad80fe007c01e041403f2bf8dee375805e4c18c220038036009809234483b205080da061805601e80d612980f612280b2105816e9c885ca02540270248d120ec916600f8dee0098522203a40209b808a02b8419009c3b2375803e0098d1202480c603e806202240fb02b806603e411b0578079025c002025811a1e3811d02dc0b6053411f6dc9abd046db3607d9a7102dc0b61e587921e39db9031c06a2e8808902fcfe201e40335cd803603180be194803299a4103020822612d805a88340fb014808102dc0b601ec07a58840eb03e8c6d01ec07a)) (q (ReplayFast.packedGroup 4 0x205804200c803e3a7800200b803a1dd800a033849e211400b00780220038006006a786304a14a205804200c804600fa20a060800900bc01e008800e001801a9e18c1285288160108032011803e88281820a887260bb800b00b8009010c0229e18e9e027800600382120e5a62100cc01e00c87fe13b8a8659c400b007801a3c88006027800200381c2002a51e9338a2e5a040370e593b100bc2a20c68115006c01a00ac0164ec401b00596a600780229e18006000800e28f9672579a6225a88a863ac87363054017005800702793de008802e00680060b782da00d8752183800d006c022001801e9e1a20a027800e09e826e00a927200d8042006810e3a7a6e208b4037007a20a09e802a09b8b9649c826600ba14a205a7860a8809e000800e5b997065bf95ba00d960a856803e044971900dc01e02796e6306800200381b25c6803613183cd010e2021c9802e9e1809e01081e65c2801e882827a00a826e2e59272099818202780023a4804a57e95aa3ac9032039a67244980be2ee93224a296ed012ce922df809e000800e8bda30a2cb8eb242794c25804043882827a00a826e2e5802e027a39a003401b048801900bc09e5a58042012806a8809022048828e) (ReplayFast.packedGroup 2 0x1809e5a6800e0e38001001c012000c00e00183960078022001802a9e18c12000800a2dc800e01a8a8a30d801a852881600584ee00f90ca43ea5ca89395e5005c01e001802200aa786000800a01a80165a2802659b400b001800e00d8006003839600780220038006006a786304a14a))))) (ReplayFast.packedGroup 0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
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
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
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
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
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
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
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
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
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
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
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
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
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
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3072:=zu 59 0 [51,43,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  intro h16 h24 h26 h62 h70 h78 h88 h90 h96 h120 h124 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29671 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 20 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z960,(zp true [14,19,62] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u26 Z1524 26),(zp false [20,54] [40] 1 0 (by decide)),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk109.1.2.1.1.2,(R (zp false [9,33,63] [] 0 0 (by decide)) u128 128),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z177,(zb 53 2 (by decide)),Z177,Z177⟩,⟨Z1094,(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1094,Z1094⟩,⟨Z1756,(R (zp false [3,17,63] [] 0 0 (by decide)) u128 128),Z1756,Z1756⟩,⟨bk113.1.2.2.2.1,(zp false [18,20,24] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u24 Z1207 24),(zp true [26,38,47] [] 0 0 (by decide)),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1983,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),Z1983,Z1983⟩,⟨(R Z2809 u56 56),(R (zp false [20,30,63] [] 0 0 (by decide)) u128 128),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1400,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1400,Z1400⟩,⟨Z2197,(zp false [6,17,24] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨Z3105,(zp false [29,33,39] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 26 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z992,(zp true [14,28,62] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1583,(zp false [27,29] [40] 1 0 (by decide)),Z1583,Z1583⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,20,24] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(m.conC 7 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u24 Z1110 24),(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨bk107.1.2.1.1.1,(zp false [3,27,51] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.2.1,(zp false [18,27,51] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(zp true [7,11,14] [] 0 0 (by decide)),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1261 26),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2032,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z2032,Z2032⟩,⟨Z2839,(zp false [24,27,33] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1420,(zp false [3,39] [40] 1 0 (by decide)),Z1420,Z1420⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,27,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3255,(zp false [30,54,57] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 37 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1009,(zp true [14,37,47] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1613,(zp false [33,57] [40] 1 0 (by decide)),Z1613,Z1613⟩,⟨(R u49 Z2505 49),(zp false [17,24,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z300,(zp true [11,14] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1148,(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),Z1148,Z1148⟩,⟨Z1876,(zp false [3,39,53] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u120 Z2673 120),(R (zp false [18,39,63] [] 0 0 (by decide)) u128 128),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z500,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z500,Z500⟩,⟨(R u26 Z1315 26),(R (R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2062,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z2062,Z2062⟩,⟨bk113.2.2.2.2.2.2,(zp false [24,51,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z786 16),(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1464 u96 96) u124 124),(zp false [9,20] [40] 1 0 (by decide)),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨bk43.2.1.2.1.1,(R (zp false [6,57,63] [] 0 0 (by decide)) u128 128),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3326,(R (zp false [51,54,63] [] 0 0 (by decide)) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 47 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1042,(zp true [19,26,47] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨(R u24 Z1636 24),(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨Z2522,(R (zp false [17,29,63] [] 0 0 (by decide)) u128 128),Z2522,Z2522⟩⟩,⟨⟨Z342,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),Z342,Z342⟩,⟨Z1187,(zp true [22,47,62] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2734,(zp false [20,27,30] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z565,(zp true [7,22,47] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1371,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z1371,Z1371⟩,⟨Z2093,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z2093,Z2093⟩,⟨bk107.2.2.1.2.2.2,(zp false [27,33,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z883,(zp true [11,35,62] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1499,(zp false [17,57] [40] 1 0 (by decide)),Z1499,Z1499⟩,⟨bk45.1.2.2.1.2.1,(zp false [9,20,57] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 23 1 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z970,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),Z970,Z970⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R (zp false [20,63] [46] 0 0 (by decide)) u128 128),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z181,(zb 54 0 (by decide)),Z181,Z181⟩,⟨(R u24 Z1098 24),(R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1775,(zp false [3,18,57] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.1.2.1,(zp false [18,20,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z366,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),Z366,Z366⟩,⟨(R u24 Z1215 24),(zp true [26,47,62] [] 0 0 (by decide)),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z1993 u70 70),(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u120 Z2815 120),(R (zp false [20,33,63] [] 0 0 (by decide)) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1408,(R (R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1408,Z1408⟩,⟨Z2203,(zp false [6,18,27] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨bk109.2.2.2.2.1,(zp false [29,51,57] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 30 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z996 24),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1587,(zp false [27,57] [40] 1 0 (by decide)),Z1587,Z1587⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,20,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 62 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1114,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z1114,Z1114⟩,⟨Z1843,(zp false [3,29,39] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨Z2626,(zp false [18,29,39] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,11,47] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1301 u90 90),(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2043,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u70 70) u128 128),Z2043,Z2043⟩,⟨(R u120 Z2878 120),(zp false [24,27,57] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z750,(zp true [11,14,35] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R u26 Z1426 26),(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,29,33] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3262 u128 128),(zp false [33,51,57] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 38 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1023,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1023,Z1023⟩,⟨Z1617,(zp false [53,57] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,27,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z320,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z320,Z320⟩,⟨(R u24 Z1152 24),(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1882,(zp false [3,51,57] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk49.2.1.2.2.2.2,(zp false [18,53,57] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u26 Z1319 26),(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2074 u56 56),(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u26 Z2962 26),(R (zp false [24,54,63] [] 0 0 (by decide)) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u16 Z796 16),(zp true [11,26,47] [] 0 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1468,(zp false [17,18] [46] 0 1 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.1.2.2.2,(zp false [9,17,27] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3353,(R (zp false [54,57,63] [] 0 0 (by decide)) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z139,(zb 47 4 (by decide)),Z139,Z139⟩,⟨Z1067,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1067,Z1067⟩,⟨(R u24 (R u16 Z1642 16) 24),(zp false [3,6,24] [] 0 0 (by decide)),(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨bk49.1.2.1.2.1,(zp false [17,33,57] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z346,(R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u126 126),Z346,Z346⟩,⟨Z1191,(zp true [26,28,47] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1943,(R (zp false [5,9,39] [] 0 0 (by decide)) u70 70),Z1943,Z1943⟩,⟨(R (R Z2758 u56 56) u62 62),(zp false [20,27,57] [] 0 0 (by decide)),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z594,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z594,Z594⟩,⟨Z1387,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z1387,Z1387⟩,⟨Z2102,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u70 70) u128 128),Z2102,Z2102⟩,⟨(R Z3047 u124 124),(zp false [27,39,54] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z921,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z921,Z921⟩,⟨Z1506,(zp false [18,20] [40] 1 0 (by decide)),Z1506,Z1506⟩,⟨bk109.1.2.2.2.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 24 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z982,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z982,Z982⟩,⟨Z1575,(zp false [24,33] [40] 1 0 (by decide)),Z1575,Z1575⟩,⟨bk109.2.1.2.2.2.2,(zp false [17,18,24] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z187,(m.conC 2 (by decide)),Z187,Z187⟩,⟨Z1102,(zp true [21,35,37] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1781,(zp false [3,20,53] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.2.1.2.1.2.2,(zp false [18,24,27] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R (R u24 Z1224 24) u56 56),(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2006,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),Z2006,Z2006⟩,⟨(R u120 Z2819 120),(zp false [20,51,54] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,37,62] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1412,(R (R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1412,Z1412⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,20,27] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3211,(zp false [29,54,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u24 Z1001 24),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1591,(zp false [29,33] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨(R Z2482 u128 128),(zp false [17,20,57] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z244 u70 70),(zp true [7,11] [32] 0 1 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1130,(zp true [22,26,28] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1856,(R (zp false [3,29,63] [] 0 0 (by decide)) u128 128),Z1856,Z1856⟩,⟨(R Z2650 u56 56),(R (zp false [18,29,63] [] 0 0 (by decide)) u128 128),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z455,(zp true [7,14,21] [] 0 0 (by decide)),Z455,Z455⟩,⟨Z1306,(R (R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1306,Z1306⟩,⟨Z2048,(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),Z2048,Z2048⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(zp false [24,30,54] [] 0 0 (by decide)),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z773 u80 80),(zp true [11,14,47] [] 0 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1430,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z1430,Z1430⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3274,(R (zp false [33,57,63] [] 0 0 (by decide)) u128 128),Z3274,Z3274⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 41 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1030,(R (R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1030,Z1030⟩,⟨(R Z1621 u96 96),(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,27,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z329,(zp true [14,41] [32] 0 1 (by decide)),Z329,Z329⟩,⟨(R u24 Z1156 24),(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1887,(R (zp false [3,57,63] [] 0 0 (by decide)) u128 128),Z1887,Z1887⟩,⟨bk113.2.2.1.1.2.1,(zp false [20,24,27] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,21,35] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u26 Z1323 26),(R (R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u96 96) u124 124) u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u120 Z2083 120),(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [27,29,51] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1488,(zp false [17,24] [46] 0 1 (by decide)),Z1488,Z1488⟩,⟨bk107.2.1.2.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 48 2 (by decide)),Z164,Z164⟩,⟨Z1076,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1076,Z1076⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,9,39] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,39,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z351,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),Z351,Z351⟩,⟨(R Z1196 u88 88),(R (R (zp true [26,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1962,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z1962,Z1962⟩,⟨(R u120 Z2764 120),(zp false [20,29,51] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z611,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z611,Z611⟩,⟨Z1391,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1391,Z1391⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3067,(R (zp false [27,51,63] [] 0 0 (by decide)) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R Z931 u90 90),(R (R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1513,(zp false [20,24] [40] 1 0 (by decide)),Z1513,Z1513⟩,⟨bk109.1.2.2.1.2,(zp false [9,27,53] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 25 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z986,(zp true [14,28,37] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1579,(zp false [24,57] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [17,18,51] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z191,(m.conC 8 (by decide)),Z191,Z191⟩,⟨(R u24 Z1106 24),(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [3,24,63] [] 0 0 (by decide)) u128 128),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [18,24,63] [] 0 0 (by decide)) u128 128),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z386,(R (R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u124 124) u126 126),Z386,Z386⟩,⟨Z1254,(zp true [28,37,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2021,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z2021,Z2021⟩,⟨(R u120 Z2823 120),(R (zp false [20,53,63] [] 0 0 (by decide)) u128 128),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u26 Z1416 26),(zp false [3,18] [46] 0 1 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk43.2.1.1.2.1.2,(zp false [6,24,54] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3235,(R (zp false [30,33,63] [] 0 0 (by decide)) u128 128),Z3235,Z3235⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 35 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1005,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1005,Z1005⟩,⟨Z1609,(R (zp false [29,63] [46] 0 1 (by decide)) u128 128),Z1609,Z1609⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,24,30] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z270,(zp true [7,47] [32] 0 1 (by decide)),Z270,Z270⟩,⟨(R (R Z1144 u70 70) u88 88),(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1866,(zp false [3,33,39] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R u120 Z2660 120),(zp false [18,33,57] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z489,(zp true [7,14,37] [] 0 0 (by decide)),Z489,Z489⟩,⟨(R u26 Z1311 26),(R (R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2053,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u70 70) u128 128),Z2053,Z2053⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [24,33,63] [] 0 0 (by decide)) u128 128),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z782 16),(zp true [11,19,26] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1460 u90 90) u96 96),(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨Z2242,(R (zp false [6,30,63] [] 0 0 (by decide)) u128 128),Z2242,Z2242⟩,⟨Z3319,(R (zp false [39,54,63] [] 0 0 (by decide)) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 42 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R Z1037 u88 88),(zp true [19,22,37] [] 0 0 (by decide)),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u24 Z1630 24),(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z335,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),Z335,Z335⟩,⟨Z1161,(zp true [22,41,47] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨bk45.1.1.2.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,22,26] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u26 Z1327 26),(zp true [35,38,47] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u120 Z2089 120),(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [27,29,63] [] 0 0 (by decide)) u128 128),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1494,(zp false [17,51] [40] 1 0 (by decide)),Z1494,Z1494⟩,⟨(R Z2294 u124 124),(R (zp false [9,18,63] [] 0 0 (by decide)) u128 128),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 51 2 (by decide)),Z172,Z172⟩,⟨Z1089,(zp true [19,37,47] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1731,(zp false [3,17,27] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [17,53,63] [] 0 0 (by decide)) u128 128),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [31,59] [32] 0 1 (by decide)) u96 96) u124 124),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u24 Z1202 24),(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1972,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z1972,Z1972⟩,⟨Z2779,(R (zp false [20,29,63] [] 0 0 (by decide)) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z615,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z615,Z615⟩,⟨Z1395,(R (R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1395,Z1395⟩,⟨Z2176,(zp false [6,9,17] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z3074,(R (zp false [27,57,63] [] 0 0 (by decide)) u128 128),Z3074,Z3074⟩⟩,⟨⟨Z941,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z941,Z941⟩,⟨Z1517,(zp false [20,33] [40] 1 0 (by decide)),Z1517,Z1517⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 20 4 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z967,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z967,Z967⟩,⟨(R u26 Z1530 26),(zp false [20,57] [40] 1 0 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk109.2.1.2.1.1,(zp false [9,39,51] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z178,(zb 53 3 (by decide)),Z178,Z178⟩,⟨Z1095,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1095,Z1095⟩,⟨Z1768,(zp false [3,18,27] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.2.1.2.2,(zp false [18,20,27] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u24 Z363 24),(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1209 24),(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1986,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u70 70) u128 128),Z1986,Z1986⟩,⟨(R Z2810 u56 56),(zp false [20,33,51] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [7,35,37] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1403,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1403,Z1403⟩,⟨Z2200,(zp false [6,17,29] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨bk45.2.2.2.2.1.2,(zp false [29,33,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 28 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z993,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z993,Z993⟩,⟨Z1584,(zp false [27,30] [46] 0 1 (by decide)),Z1584,Z1584⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,20,27] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 62 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u24 Z1111 24),(zp true [21,38,47] [] 0 0 (by decide)),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1833,(zp false [3,27,57] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,27,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1280,(zp true [28,47,62] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨Z2035,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z2035,Z2035⟩,⟨(R u120 Z2867 120),(zp false [24,27,51] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1423,(zp false [3,39] [46] 0 1 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.1.1.1,(zp false [6,27,51] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R Z3258 u128 128),(R (zp false [30,54,63] [] 0 0 (by decide)) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 38 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1017,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1017,Z1017⟩,⟨Z1614,(R (zp false [39,63] [46] 0 1 (by decide)) u128 128),Z1614,Z1614⟩,⟨bk113.1.1.1.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z308,(zp true [11,19] [32] 0 1 (by decide)),Z308,Z308⟩,⟨(R u24 Z1149 24),(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1877,(zp false [3,39,54] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R Z2678 u124 124),(zp false [18,51,54] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [7,14,62] [] 0 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1316 26),(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2064,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2064,Z2064⟩,⟨Z2942,(R (zp false [24,51,63] [] 0 0 (by decide)) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),(zp false [9,33] [40] 1 0 (by decide)),(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,⟨bk43.2.1.2.2.2.1,(zp false [9,17,18] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3328,(R (zp false [51,57,63] [] 0 0 (by decide)) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 47 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1063,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1063,Z1063⟩,⟨(R u24 (R u16 Z1639 16) 24),(R (R (zp false [3,5,63] [] 0 0 (by decide)) u70 70) u128 128),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,30,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z343,(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),Z343,Z343⟩,⟨Z1188,(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1188,Z1188⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2744,(zp false [20,27,39] [] 0 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨Z579,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z579,Z579⟩,⟨Z1381,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1381,Z1381⟩,⟨(R u120 Z2094 120),(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨bk107.2.2.2.2.2.2,(zp false [27,33,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u26 Z894 26),(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1500,(zp false [17,57] [46] 0 1 (by decide)),Z1500,Z1500⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [9,20,63] [] 0 0 (by decide)) u128 128),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 15 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 23 2 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z971,(zp true [14,22,47] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1572,(R (zp false [20,63] [46] 0 1 (by decide)) u128 128),Z1572,Z1572⟩,⟨bk45.2.2.1.1.1,(R (zp false [9,53,63] [] 0 0 (by decide)) u128 128),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z184,(m.conC 3 (by decide)),Z184,Z184⟩,⟨(R u24 Z1099 24),(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1778,(R (zp false [3,18,63] [] 0 0 (by decide)) u128 128),Z1778,Z1778⟩,⟨Z2574,(zp false [18,20,53] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R u24 Z1218 24),(R (R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z1994 u70 70),(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2816 120),(zp false [20,39,51] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,35,62] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1409,(R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1409,Z1409⟩,⟨Z2204,(zp false [6,18,29] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [29,51,63] [] 0 0 (by decide)) u128 128),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨Z35,(m.conC 5 (by decide)),Z35,Z35⟩,⟨Z998,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z998,Z998⟩,⟨Z1588,(zp false [27,57] [46] 0 1 (by decide)),Z1588,Z1588⟩,⟨Z2435,(zp false [17,20,51] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 62 3 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1115,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1115,Z1115⟩,⟨Z1849,(zp false [3,29,51] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2628,(zp false [18,29,51] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1302 u90 90),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2044,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),Z2044,Z2044⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (zp false [24,27,63] [] 0 0 (by decide)) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z764,(zp true [11,14,37] [] 0 0 (by decide)),Z764,Z764⟩,⟨(R u26 Z1427 26),(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk107.1.2.2.1.1,(zp false [6,29,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3263,(R (zp false [33,51,63] [] 0 0 (by decide)) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 39 1 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1024,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1024,Z1024⟩,⟨Z1618,(R (zp false [54,63] [46] 0 1 (by decide)) u128 128),Z1618,Z1618⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,27,33] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z321,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),Z321,Z321⟩,⟨(R u24 Z1153 24),(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1884,(R (zp false [3,51,63] [] 0 0 (by decide)) u128 128),Z1884,Z1884⟩,⟨bk49.2.2.1.2.1,(R (zp false [18,53,63] [] 0 0 (by decide)) u128 128),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,19,37] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u26 Z1320 26),(R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u124 124),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2075 u56 56),(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (zp false [24,57,63] [] 0 0 (by decide)) u128 128),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z797 16),(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1471,(zp false [17,20] [40] 1 0 (by decide)),Z1471,Z1471⟩,⟨bk43.2.2.1.1.1,(zp false [9,17,29] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 3 3 (by decide))⟩⟩,⟨⟨⟨Z141,(m.conC 10 (by decide)),Z141,Z141⟩,⟨Z1070,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z1070,Z1070⟩,⟨(R u24 Z1643 24),(zp false [3,6,29] [] 0 0 (by decide)),(R u24 Z1643 24),(R u24 Z1643 24)⟩,⟨bk49.1.2.2.2.1,(R (zp false [17,33,63] [] 0 0 (by decide)) u128 128),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z348,(R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u126 126),Z348,Z348⟩,⟨Z1192,(zp true [26,28,62] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1955,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),Z1955,Z1955⟩,⟨(R Z2759 u62 62),(R (zp false [20,27,63] [] 0 0 (by decide)) u128 128),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z605,(zp true [7,26,62] [] 0 0 (by decide)),Z605,Z605⟩,⟨Z1388,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1388,Z1388⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3061,(R (zp false [27,39,63] [] 0 0 (by decide)) u128 128),Z3061,Z3061⟩⟩,⟨⟨Z922,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z922,Z922⟩,⟨Z1507,(zp false [18,27] [46] 0 1 (by decide)),Z1507,Z1507⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 24 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z983,(zp true [14,26,47] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1576,(zp false [24,51] [40] 1 0 (by decide)),Z1576,Z1576⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [17,18,27] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z188,(zb 59 0 (by decide)),Z188,Z188⟩,⟨Z1103,(zp true [21,35,38] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1782,(zp false [3,20,57] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.2.1.2.1.1,(zp false [18,24,51] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨(R u16 Z371 16),(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R u24 Z1225 24) u56 56),(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨Z2017,(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),Z2017,Z2017⟩,⟨(R u120 Z2820 120),(zp false [20,51,57] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1413,(zp false [20] [40,46] 1 0 (by decide)),Z1413,Z1413⟩,⟨bk43.2.1.1.1.1,(zp false [6,20,29] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3220,(R (zp false [29,54,63] [] 0 0 (by decide)) u128 128),Z3220,Z3220⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 33 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u24 Z1002 24),(zp true [14,35,37] [] 0 0 (by decide)),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1592,(zp false [29,51] [40] 1 0 (by decide)),Z1592,Z1592⟩,⟨(R Z2483 u80 80),(R (zp false [17,20,63] [] 0 0 (by decide)) u128 128),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z263,(zp true [7,14] [32] 0 1 (by decide)),Z263,Z263⟩,⟨Z1139,(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),Z1139,Z1139⟩,⟨Z1858,(zp false [3,30,39] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R Z2651 u56 56),(zp false [18,30,57] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z459,(zp true [7,14,28] [] 0 0 (by decide)),Z459,Z459⟩,⟨(R u26 Z1308 26),(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2049,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z2049,Z2049⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(zp false [24,30,57] [] 0 0 (by decide)),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1431,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z1431,Z1431⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [6,29,63] [] 0 0 (by decide)) u128 128),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3283,(zp false [39,51,57] [] 0 0 (by decide)),Z3283,Z3283⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 41 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1031,(zp true [19,21,37] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R Z1622 u96 96),(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨bk113.1.1.2.1.1,(zp false [17,27,54] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z331,(zp true [14,47] [32] 0 1 (by decide)),Z331,Z331⟩,⟨(R u24 Z1157 24),(R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1888,(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),Z1888,Z1888⟩,⟨bk113.2.2.1.1.1,(zp false [20,24,30] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,21,37] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u26 Z1324 26),(R (R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2084,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),Z2084,Z2084⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [27,29,53] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1489,(zp false [17,27] [40] 1 0 (by decide)),Z1489,Z1489⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [9,17,63] [] 0 0 (by decide)) u128 128),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 48 5 (by decide)),Z165,Z165⟩,⟨Z1077,(zp true [19,35,41] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [3,9,63] [] 0 0 (by decide)) u128 128),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [17,39,63] [] 0 0 (by decide)) u128 128),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z352,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),Z352,Z352⟩,⟨(R Z1197 u88 88),(R (R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1964,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),Z1964,Z1964⟩,⟨(R u120 Z2772 120),(zp false [20,29,53] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z612 u80 80),(zp true [7,28,62] [] 0 0 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1392,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z1392,Z1392⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [5,53,63] [] 0 0 (by decide)) u70 70) u128 128),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3070,(zp false [27,53,57] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨Z932,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z932,Z932⟩,⟨Z1514,(zp false [20,27] [40] 1 0 (by decide)),Z1514,Z1514⟩,⟨bk109.2.1.1.2.1,(zp false [9,27,57] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 25 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z988,(zp true [14,28,41] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1580,(zp false [24,57] [46] 0 1 (by decide)),Z1580,Z1580⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,18,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z192,(zb 59 4 (by decide)),Z192,Z192⟩,⟨(R u24 Z1107 24),(zp true [21,37,38] [] 0 0 (by decide)),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,27,29] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.2.1,(zp false [18,27,29] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u124 124) u126 126),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1255 26),(zp true [28,38,47] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2022,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z2022,Z2022⟩,⟨Z2828,(zp false [20,54,57] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u26 Z1417 26),(zp false [3,20] [40] 1 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2225 43),(R (zp false [6,24,63] [] 0 0 (by decide)) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3236,(R (zp false [30,39,63] [] 0 0 (by decide)) u128 128),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 35 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u24 Z1006 24),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1610,(zp false [30,51] [46] 0 1 (by decide)),Z1610,Z1610⟩,⟨bk49.1.1.1.2.1,(zp false [17,24,33] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R Z271 u14 14),(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1145 u70 70) u88 88),(zp true [22,28,47] [] 0 0 (by decide)),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1867,(zp false [3,33,57] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨(R u120 Z2661 120),(R (zp false [18,33,63] [] 0 0 (by decide)) u128 128),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [7,14,41] [] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1312 26),(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2054,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),Z2054,Z2054⟩,⟨bk113.2.2.2.2.1.1,(zp false [24,39,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (zp false [5,63] [46] 0 1 (by decide)) u70 70) u128 128),(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [6,33,63] [] 0 0 (by decide)) u128 128),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3320,(R (zp false [39,57,63] [] 0 0 (by decide)) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 42 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1038 u88 88),(zp true [19,22,47] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u16 Z1631 16),(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,29,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z336,(zp true [21,37] [16] 0 0 (by decide)),Z336,Z336⟩,⟨Z1164,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1164,Z1164⟩,⟨bk109.1.1.2.1.1,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.2.2.2.2,(zp false [20,24,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,22,28] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u26 Z1330 26),(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2090,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),Z2090,Z2090⟩,⟨bk43.2.2.2.1.1,(zp false [27,30,54] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,35,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1496,(zp false [17,51] [46] 0 1 (by decide)),Z1496,Z1496⟩,⟨bk45.1.2.2.2.1,(zp false [9,20,24] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨Z173,(zb 51 4 (by decide)),Z173,Z173⟩,⟨Z1090,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1090,Z1090⟩,⟨Z1742,(zp false [3,17,29] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,54,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u24 Z356 24),(R (R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u96 96) u126 126),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1203 24),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1975,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Z1975,Z1975⟩,⟨(R Z2785 u126 126),(zp false [20,30,51] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z616 u80 80),(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1397,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1397,Z1397⟩,⟨Z2177,(R (zp false [6,9,63] [] 0 0 (by decide)) u128 128),Z2177,Z2177⟩,⟨Z3075,(zp false [29,30,33] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨Z957,(zp true [14,19,41] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1518,(zp false [20,39] [40] 1 0 (by decide)),Z1518,Z1518⟩,⟨bk109.1.2.2.1.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u128 128),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 20 5 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z968,(zp true [14,22,26] [] 0 0 (by decide)),Z968,Z968⟩,⟨(R (R Z1543 u14 14) u62 62),(R (zp false [20,63] [40] 0 0 (by decide)) u128 128),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u109 Z2328 109),(R (zp false [9,39,63] [] 0 0 (by decide)) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z179,(zb 53 4 (by decide)),Z179,Z179⟩,⟨(R u24 Z1096 24),(zp true [21,22,37] [] 0 0 (by decide)),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1769,(zp false [3,18,39] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.2.1.1.1.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u16 Z364 16),(zp true [35,62] [16] 1 0 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u24 Z1212 24),(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z1991 u70 70),(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2811 u56 56),(zp false [20,33,53] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [7,35,38] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1404,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1404,Z1404⟩,⟨Z2201,(zp false [6,17,57] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [29,33,63] [] 0 0 (by decide)) u128 128),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 28 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u24 Z994 24),(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1585,(zp false [27,51] [46] 0 1 (by decide)),Z1585,Z1585⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,20,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 6 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1112,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1112,Z1112⟩,⟨Z1837,(R (zp false [3,27,63] [] 0 0 (by decide)) u128 128),Z1837,Z1837⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [18,27,63] [] 0 0 (by decide)) u128 128),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zp true [7,11,35] [] 0 0 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1293,(R (R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1293,Z1293⟩,⟨Z2038,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z2038,Z2038⟩,⟨(R u120 Z2869 120),(zp false [24,27,53] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z724,(zp true [11,14,19] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R u26 Z1424 26),(zp false [3,51] [40] 1 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.1.2.2.2.1.1,(zp false [6,27,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z3260 u128 128),(R (zp false [30,57,63] [] 0 0 (by decide)) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 38 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1018,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1018,Z1018⟩,⟨Z1615,(zp false [51,57] [40] 1 0 (by decide)),Z1615,Z1615⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z309,(zp true [11,26] [32] 0 1 (by decide)),Z309,Z309⟩,⟨(R u24 Z1150 24),(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1879,(zp false [3,39,57] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2681,(zp false [18,51,57] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R Z509 u90 90),(zp true [7,19,21] [] 0 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1317 26),(R (R (zp true [31,41,59] [] 0 0 (by decide)) u96 96) u124 124),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2067,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),Z2067,Z2067⟩,⟨Z2946,(zp false [24,53,57] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z794 16),(zp true [11,22,47] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1466,(zp false [9,53] [40] 1 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.2.2.2,(zp false [9,17,20] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3351,(R (zp false [53,54,63] [] 0 0 (by decide)) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 47 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1064,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1064,Z1064⟩,⟨(R u24 Z1640 24),(zp false [3,6,9] [] 0 0 (by decide)),(R u24 Z1640 24),(R u24 Z1640 24)⟩,⟨bk49.1.2.2.1.1,(zp false [17,30,57] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z344,(zp true [22,35] [16] 1 0 (by decide)),Z344,Z344⟩,⟨Z1189,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1189,Z1189⟩,⟨bk109.1.2.1.1.1,(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [20,27,51] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u16 Z582 16),(zp true [7,26,28] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1382,(zp true [35,47,62] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨(R u120 Z2095 120),(R (R (zp false [5,33,63] [] 0 0 (by decide)) u70 70) u128 128),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [27,33,63] [] 0 0 (by decide)) u128 128),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u26 Z898 26),(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1501,(R (zp false [17,63] [40] 1 0 (by decide)) u128 128),Z1501,Z1501⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,24,27] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 23 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z972,(zp true [14,22,62] [] 0 0 (by decide)),Z972,Z972⟩,⟨Z1573,(zp false [24,27] [40] 1 0 (by decide)),Z1573,Z1573⟩,⟨bk45.2.1.2.2.1,(R (zp false [9,57,63] [] 0 0 (by decide)) u128 128),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z185,(zb 54 5 (by decide)),Z185,Z185⟩,⟨Z1100,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1100,Z1100⟩,⟨Z1779,(zp false [3,20,29] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2575,(zp false [18,20,57] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u24 Z1222 24),(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R Z1995 u70 70),(R (zp false [5,18,33] [] 0 0 (by decide)) u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2817 120),(R (zp false [20,39,63] [] 0 0 (by decide)) u128 128),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,37,47] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1410,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z1410,Z1410⟩,⟨Z2205,(zp false [6,18,57] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨bk109.2.2.1.2.1,(zp false [29,53,57] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 11 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z999,(R (R (zp true [14,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z999,Z999⟩,⟨Z1589,(R (zp false [27,63] [40] 1 0 (by decide)) u128 128),Z1589,Z1589⟩,⟨(R u16 Z2455 16),(zp false [17,20,53] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 62 4 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1126,(R (R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1126,Z1126⟩,⟨Z1850,(zp false [3,29,53] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2648,(zp false [18,29,53] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1304 u90 90),(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2046,(R (zp false [5,24,30] [] 0 0 (by decide)) u70 70),Z2046,Z2046⟩,⟨(R u120 (R Z2889 u88 88) 120),(zp false [24,29,57] [] 0 0 (by decide)),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z767,(zp true [11,14,38] [] 0 0 (by decide)),Z767,Z767⟩,⟨(R u26 Z1428 26),(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk107.2.1.1.2.1.1,(zp false [6,29,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3270,(R (zp false [33,53,63] [] 0 0 (by decide)) u128 128),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z88,(zb 39 4 (by decide)),Z88,Z88⟩,⟨Z1025,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1025,Z1025⟩,⟨(R Z1619 u96 96),(R (zp false [57,63] [40] 1 0 (by decide)) u128 128),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,27,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z324,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),Z324,Z324⟩,⟨(R u24 Z1154 24),(zp true [22,35,41] [] 0 0 (by decide)),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1885,(R (zp false [3,53,63] [] 0 0 (by decide)) u128 128),Z1885,Z1885⟩,⟨bk113.2.2.1.2.1,(zp false [18,54,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,19,47] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u26 Z1321 26),(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u120 Z2078 120),(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [27,29,30] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1477,(zp false [17,20] [46] 0 1 (by decide)),Z1477,Z1477⟩,⟨bk107.2.1.2.1.2.2,(zp false [9,17,30] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 48 0 (by decide)),Z159,Z159⟩,⟨Z1071,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1071,Z1071⟩,⟨(R u16 Z1644 16),(zp false [3,6,39] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z349,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),Z349,Z349⟩,⟨Z1193,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1193,Z1193⟩,⟨Z1956,(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),Z1956,Z1956⟩,⟨(R (R Z2760 u56 56) u62 62),(zp false [20,29,33] [] 0 0 (by decide)),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z606,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),Z606,Z606⟩,⟨Z1389,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1389,Z1389⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3063,(zp false [27,51,54] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨Z925,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z925,Z925⟩,⟨Z1509,(zp false [18,57] [40] 1 0 (by decide)),Z1509,Z1509⟩,⟨bk109.1.2.2.2.1,(R (zp false [9,24,63] [] 0 0 (by decide)) u128 128),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 24 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z984,(zp true [14,26,62] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1577,(zp false [24,51] [46] 0 1 (by decide)),Z1577,Z1577⟩,⟨bk109.2.1.2.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z189,(zb 59 1 (by decide)),Z189,Z189⟩,⟨Z1104,(zp true [21,35,41] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,20,63] [] 0 0 (by decide)) u128 128),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.2,(zp false [18,24,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u24 Z372 24),(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R u24 Z1226 24) u56 56),(zp true [28,35,47] [] 0 0 (by decide)),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z2018,(R (zp false [5,18,57] [] 0 0 (by decide)) u70 70),Z2018,Z2018⟩,⟨(R u120 Z2821 120),(R (zp false [20,51,63] [] 0 0 (by decide)) u128 128),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u78 Z703 78),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u26 Z1414 26),(zp false [3,17] [40] 1 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,20,51] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3232,(R (zp false [29,57,63] [] 0 0 (by decide)) u128 128),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 33 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1003,(zp true [14,35,38] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1593,(zp false [29,53] [40] 1 0 (by decide)),Z1593,Z1593⟩,⟨(R (R Z2484 u80 80) u128 128),(zp false [17,24,27] [] 0 0 (by decide)),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R Z268 u14 14),(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1142 u70 70) u88 88),(zp true [22,26,35] [] 0 0 (by decide)),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1859,(zp false [3,30,51] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R Z2653 u56 56),(R (zp false [18,30,63] [] 0 0 (by decide)) u128 128),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u26 Z475 26),(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1309 26),(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2050,(R (zp false [5,24,54] [] 0 0 (by decide)) u70 70),Z2050,Z2050⟩,⟨Z2893,(R (zp false [24,30,63] [] 0 0 (by decide)) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1432,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),Z1432,Z1432⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,30,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R (R Z3290 u56 56) u62 62),(R (zp false [39,51,63] [] 0 0 (by decide)) u128 128),(R (R Z3290 u56 56) u62 62),(R (R Z3290 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 41 4 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1035,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1035,Z1035⟩,⟨(R Z1623 u96 96),(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk113.1.2.1.1.1,(zp false [17,27,57] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z332,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z332,Z332⟩,⟨(R u24 Z1158 24),(zp true [22,37,47] [] 0 0 (by decide)),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1889,(R (zp false [5,6,24] [] 0 0 (by decide)) u70 70),Z1889,Z1889⟩,⟨bk113.2.2.2.1.1,(zp false [20,24,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,21,38] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u26 Z1325 26),(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u120 Z2085 120),(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [27,29,54] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1490,(zp false [17,27] [46] 0 1 (by decide)),Z1490,Z1490⟩,⟨bk107.2.1.2.2.1.2,(zp false [9,18,24] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 51 0 (by decide)),Z166,Z166⟩,⟨Z1078,(zp true [19,35,47] [] 0 0 (by decide)),Z1078,Z1078⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,17,18] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [17,51,63] [] 0 0 (by decide)) u128 128),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z353,(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),Z353,Z353⟩,⟨(R Z1198 u88 88),(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1965,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z1965,Z1965⟩,⟨(R u120 Z2773 120),(zp false [20,29,54] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1393,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1393,Z1393⟩,⟨Z2155,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u70 70) u128 128),Z2155,Z2155⟩,⟨Z3072,(R (zp false [27,53,63] [] 0 0 (by decide)) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R Z933 u90 90),(zp true [14,19,22] [] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1515,(zp false [20,29] [40] 1 0 (by decide)),Z1515,Z1515⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [9,27,63] [] 0 0 (by decide)) u128 128),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 25 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z989,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z989,Z989⟩,⟨Z1581,(R (zp false [24,63] [40] 1 0 (by decide)) u128 128),Z1581,Z1581⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,18,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z193,(m.conC 0 (by decide)),Z193,Z193⟩,⟨(R u24 Z1108 24),(zp true [21,37,47] [] 0 0 (by decide)),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,27,30] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.2.1,(zp false [18,27,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u26 Z1258 26),(zp true [28,41,47] [] 0 0 (by decide)),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2026,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z2026,Z2026⟩,⟨Z2831,(R (zp false [20,57,63] [] 0 0 (by decide)) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1418,(zp false [3,27] [46] 0 1 (by decide)),Z1418,Z1418⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,27,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3237,(R (zp false [30,51,63] [] 0 0 (by decide)) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 35 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u24 Z1007 24),(zp true [14,35,62] [] 0 0 (by decide)),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1611,(zp false [30,57] [46] 0 1 (by decide)),Z1611,Z1611⟩,⟨bk49.1.1.1.1.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨(R Z272 u14 14),(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1146 u70 70),(zp true [22,28,62] [] 0 0 (by decide)),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1870,(R (zp false [3,33,63] [] 0 0 (by decide)) u128 128),Z1870,Z1870⟩,⟨(R u120 Z2666 120),(zp false [18,39,51] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [7,14,47] [] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1313 26),(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2058,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),Z2058,Z2058⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [24,39,63] [] 0 0 (by decide)) u128 128),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z784 16),(zp true [11,19,37] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),(zp false [6,20] [40] 1 0 (by decide)),(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [6,53,63] [] 0 0 (by decide)) u128 128),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3322,(R (zp false [51,53,63] [] 0 0 (by decide)) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 42 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1040 u88 88),(R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u24 (R u16 Z1633 16) 24),(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z340,(zp true [21,37] [16] 1 0 (by decide)),Z340,Z340⟩,⟨Z1185,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1185,Z1185⟩,⟨bk109.1.1.2.2.1,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [20,24,63] [] 0 0 (by decide)) u128 128),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u26 Z1333 26),(zp true [35,41,47] [] 0 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u120 Z2091 120),(R (zp false [5,30,57] [] 0 0 (by decide)) u70 70),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨bk43.2.2.2.2.2.1,(zp false [27,30,57] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1497,(zp false [17,54] [40] 1 0 (by decide)),Z1497,Z1497⟩,⟨bk45.2.1.1.1.1,(zp false [9,20,27] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨Z175,(zb 51 5 (by decide)),Z175,Z175⟩,⟨Z1091,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1091,Z1091⟩,⟨Z1754,(zp false [3,17,39] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [17,54,63] [] 0 0 (by decide)) u128 128),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z357,(R (R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u96 96) u126 126),Z357,Z357⟩,⟨(R u24 Z1204 24),(zp true [26,37,47] [] 0 0 (by decide)),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1980,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z1980,Z1980⟩,⟨Z2787,(zp false [20,30,53] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z617 u80 80),(R (R (zp true [7,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1398,(zp true [38,41,47] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨Z2178,(zp false [6,17,18] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z3077,(zp false [29,30,53] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨Z958,(zp true [14,19,47] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1519,(zp false [20,51] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 23 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z969,(zp true [14,22,28] [] 0 0 (by decide)),Z969,Z969⟩,⟨(R u78 Z1553 78),(R (zp false [20,63] [40] 1 0 (by decide)) u128 128),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2329,(R (zp false [9,51,63] [] 0 0 (by decide)) u128 128),Z2329,Z2329⟩⟩,⟨⟨Z180,(zb 53 5 (by decide)),Z180,Z180⟩,⟨(R u24 Z1097 24),(zp true [21,22,47] [] 0 0 (by decide)),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1772,(zp false [3,18,51] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.2.2.2.2,(zp false [18,20,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u24 Z365 24),(R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1213 24),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z1992 u70 70),(R (zp false [5,18,24] [] 0 0 (by decide)) u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2812 u56 56),(zp false [20,33,57] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1407,(zp true [41,47,62] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨Z2202,(R (zp false [6,17,63] [] 0 0 (by decide)) u128 128),Z2202,Z2202⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [29,39,63] [] 0 0 (by decide)) u128 128),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 29 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u24 Z995 24),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1586,(zp false [27,53] [40] 1 0 (by decide)),Z1586,Z1586⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,20,30] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 62 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1113,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1113,Z1113⟩,⟨Z1838,(zp false [3,29,33] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,11,37] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1296,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1296,Z1296⟩,⟨Z2041,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z2041,Z2041⟩,⟨(R u120 Z2872 120),(zp false [24,27,54] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u26 Z1425 26),(zp false [3,51] [46] 0 1 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [6,27,63] [] 0 0 (by decide)) u128 128),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z3261 u128 128),(R (zp false [33,39,63] [] 0 0 (by decide)) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 38 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1019,(zp true [14,41,47] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1616,(zp false [51,57] [46] 0 1 (by decide)),Z1616,Z1616⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,24,63] [] 0 0 (by decide)) u128 128),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z310,(zp true [11,37] [32] 0 1 (by decide)),Z310,Z310⟩,⟨(R u24 Z1151 24),(R (zp true [22,31,47] [] 0 0 (by decide)) u96 96),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1881,(R (zp false [3,39,63] [] 0 0 (by decide)) u128 128),Z1881,Z1881⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [18,51,63] [] 0 0 (by decide)) u128 128),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z512,(zp true [7,19,22] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u26 Z1318 26),(R (R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2072 u56 56),(R (R (zp false [5,27,63] [] 0 0 (by decide)) u70 70) u128 128),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2949,(R (zp false [24,53,63] [] 0 0 (by decide)) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u16 Z795 16),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1467,(R (zp false [9,63] [46] 0 1 (by decide)) u128 128),Z1467,Z1467⟩,⟨bk43.2.1.2.2.1.2,(zp false [9,17,24] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3352,(R (zp false [53,57,63] [] 0 0 (by decide)) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 47 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1065,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),Z1065,Z1065⟩,⟨(R u16 Z1641 16),(zp false [3,6,17] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [17,30,63] [] 0 0 (by decide)) u128 128),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z345,(zp true [22,47] [16] 1 0 (by decide)),Z345,Z345⟩,⟨Z1190,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1190,Z1190⟩,⟨Z1939,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),Z1939,Z1939⟩,⟨(R Z2757 u56 56),(zp false [20,27,53] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z593,(zp true [7,26,47] [] 0 0 (by decide)),Z593,Z593⟩,⟨Z1383,(R (R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1383,Z1383⟩,⟨Z2097,(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),Z2097,Z2097⟩,⟨bk107.2.2.1.2.2.1,(zp false [27,39,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z906,(zp true [11,41,47] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1503,(R (zp false [17,63] [46] 0 1 (by decide)) u128 128),Z1503,Z1503⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,24,30] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 23 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z980,(zp true [14,26,28] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1574,(zp false [24,27] [46] 0 1 (by decide)),Z1574,Z1574⟩,⟨bk109.2.2.1.1.1,(zp false [17,18,20] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z186,(m.conC 9 (by decide)),Z186,Z186⟩,⟨Z1101,(R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1101,Z1101⟩,⟨Z1780,(zp false [3,20,39] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [18,20,63] [] 0 0 (by decide)) u128 128),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u24 Z369 24),(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R u24 Z1223 24) u56 56),(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z1996,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),Z1996,Z1996⟩,⟨(R u120 Z2818 120),(zp false [20,51,53] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1411,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1411,Z1411⟩,⟨Z2206,(R (zp false [6,18,63] [] 0 0 (by decide)) u128 128),Z2206,Z2206⟩,⟨(R Z3153 u126 126),(R (zp false [29,53,63] [] 0 0 (by decide)) u128 128),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u24 Z1000 24),(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1590,(R (zp false [27,63] [46] 0 1 (by decide)) u128 128),Z1590,Z1590⟩,⟨Z2456,(zp false [17,20,54] [] 0 0 (by decide)),Z2456,Z2456⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 63 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1128,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1128,Z1128⟩,⟨Z1853,(zp false [3,29,54] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R Z2649 u56 56),(zp false [18,29,57] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7,14,19] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R Z1305 u90 90),(R (R (zp true [31,35,59] [] 0 0 (by decide)) u96 96) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2047,(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),Z2047,Z2047⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (zp false [24,29,63] [] 0 0 (by decide)) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [11,14,41] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u26 Z1429 26),(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk107.2.1.1.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3271,(R (zp false [33,54,63] [] 0 0 (by decide)) u128 128),Z3271,Z3271⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 41 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1029,(zp true [14,47,62] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨(R Z1620 u96 96),(R (zp false [57,63] [46] 0 1 (by decide)) u128 128),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨bk113.1.1.2.2.1,(zp false [17,27,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z328,(zp true [11,62] [32] 0 1 (by decide)),Z328,Z328⟩,⟨(R u24 Z1155 24),(zp true [22,35,47] [] 0 0 (by decide)),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1886,(R (zp false [3,54,63] [] 0 0 (by decide)) u128 128),Z1886,Z1886⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [18,57,63] [] 0 0 (by decide)) u128 128),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u26 Z1322 26),(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u120 Z2081 120),(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [27,29,33] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1487,(zp false [17,24] [40] 1 0 (by decide)),Z1487,Z1487⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,17,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 48 1 (by decide)),Z162,Z162⟩,⟨Z1072,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1072,Z1072⟩,⟨(R u24 (R u16 Z1645 16) 24),(R (zp false [3,6,63] [] 0 0 (by decide)) u128 128),(R u24 (R u16 Z1645 16) 24),(R u24 (R u16 Z1645 16) 24)⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,39,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z350,(zp true [28,47] [32] 0 1 (by decide)),Z350,Z350⟩,⟨Z1194,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1194,Z1194⟩,⟨Z1959,(R (R (zp false [5,9,63] [] 0 0 (by decide)) u70 70) u128 128),Z1959,Z1959⟩,⟨(R u120 Z2763 120),(zp false [20,29,39] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z607,(zp true [7,28,47] [] 0 0 (by decide)),Z607,Z607⟩,⟨Z1390,(zp true [37,41,47] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [5,51,63] [] 0 0 (by decide)) u70 70) u128 128),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3065,(zp false [27,51,57] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨(R Z930 u90 90),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1510,(R (zp false [18,63] [46] 0 1 (by decide)) u128 128),Z1510,Z1510⟩,⟨bk109.2.1.1.1.1,(zp false [9,27,29] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 25 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z985,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z985,Z985⟩,⟨Z1578,(zp false [24,53] [40] 1 0 (by decide)),Z1578,Z1578⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [17,18,39] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z190,(zb 59 2 (by decide)),Z190,Z190⟩,⟨Z1105,(zp true [21,35,47] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨bk43.1.1.2.2.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.2.1.1.1.2.1,(zp false [18,24,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(zp true [47,62] [16] 1 0 (by decide)),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R (R u24 Z1227 24) u56 56),(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨Z2020,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u70 70) u128 128),Z2020,Z2020⟩,⟨(R u120 Z2822 120),(zp false [20,53,57] [] 0 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u78 Z716 78),(zp true [7,41,47] [] 0 0 (by decide)),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u26 Z1415 26),(zp false [3,17] [46] 0 1 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,24,27] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3234,(zp false [30,33,51] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 33 5 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1004,(zp true [14,35,47] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1596,(R (zp false [29,63] [40] 1 0 (by decide)) u128 128),Z1596,Z1596⟩,⟨(R (R Z2485 u80 80) u128 128),(zp false [17,24,29] [] 0 0 (by decide)),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z269 u14 14),(zp true [7,37] [32] 0 1 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1143 u88 88),(zp true [22,26,47] [] 0 0 (by decide)),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1864,(R (zp false [3,30,63] [] 0 0 (by decide)) u128 128),Z1864,Z1864⟩,⟨(R Z2654 u56 56),(zp false [18,33,51] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [7,14,35] [] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1310 26),(R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2051,(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),Z2051,Z2051⟩,⟨bk49.2.2.2.1.1,(zp false [24,33,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z776,(zp true [11,19,22] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1447,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),Z1447,Z1447⟩,⟨(R u107 Z2241 107),(zp false [6,30,57] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3318,(R (zp false [39,53,63] [] 0 0 (by decide)) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1036 u88 88),(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u24 Z1627 24),(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [17,27,63] [] 0 0 (by decide)) u128 128),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z334,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z334,Z334⟩,⟨Z1160,(zp true [22,38,47] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1890,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),Z1890,Z1890⟩,⟨bk113.2.2.1.2.2.2,(zp false [20,24,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u26 Z1326 26),(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u120 Z2087 120),(R (R (zp false [5,29,63] [] 0 0 (by decide)) u70 70) u128 128),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨bk43.2.2.2.2.1.2,(zp false [27,29,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1493,(zp false [17,30] [46] 0 1 (by decide)),Z1493,Z1493⟩,⟨bk107.2.1.1.2.2.1,(zp false [9,18,57] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 5 3 (by decide))⟩⟩,⟨⟨⟨Z167,(zb 51 1 (by decide)),Z167,Z167⟩,⟨Z1082,(zp true [19,37,41] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,17,24] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.1.1,(zp false [17,53,57] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z354,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z354,Z354⟩,⟨(R Z1199 u88 88),(zp true [26,35,47] [] 0 0 (by decide)),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1970,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z1970,Z1970⟩,⟨(R u120 Z2776 120),(zp false [20,29,57] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z614 u80 80),(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1394,(zp true [37,47,62] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2175,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u70 70) u128 128),Z2175,Z2175⟩,⟨Z3073,(R (zp false [27,54,63] [] 0 0 (by decide)) u128 128),Z3073,Z3073⟩⟩,⟨⟨(R Z934 u90 90),(zp true [14,19,28] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1516,(zp false [20,30] [40] 1 0 (by decide)),Z1516,Z1516⟩,⟨bk109.2.1.1.1.2,(zp false [9,29,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 26 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u24 Z990 24),(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1582,(R (zp false [24,63] [46] 0 1 (by decide)) u128 128),Z1582,Z1582⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [17,18,63] [] 0 0 (by decide)) u128 128),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z194,(m.conC 1 (by decide)),Z194,Z194⟩,⟨(R u24 Z1109 24),(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,27,39] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.1,(zp false [18,27,39] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1260 26),(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2029,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z2029,Z2029⟩,⟨Z2833,(zp false [24,27,29] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(zp true [7,47,62] [] 0 0 (by decide)),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1419,(zp false [3,29] [40] 1 0 (by decide)),Z1419,Z1419⟩,⟨bk107.1.2.2.2.2.2,(zp false [6,27,33] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3252,(R (zp false [30,53,63] [] 0 0 (by decide)) u128 128),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 37 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u24 Z1008 24),(zp true [14,37,38] [] 0 0 (by decide)),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1612,(R (zp false [30,63] [46] 0 1 (by decide)) u128 128),Z1612,Z1612⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,24,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R Z273 u14 14),(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R (R Z1147 u70 70) u88 88),(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1875,(zp false [3,39,51] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u120 Z2667 120),(zp false [18,39,54] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1314 26),(R (R (zp true [31,38,59] [] 0 0 (by decide)) u96 96) u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2060,(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),Z2060,Z2060⟩,⟨bk113.2.2.2.2.1.2,(zp false [24,51,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z785 16),(zp true [11,19,47] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R (R Z1463 u90 90) u124 124),(zp false [6,57] [40] 1 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,54,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3324,(zp false [51,54,57] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1041 u88 88),(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u24 Z1634 24),(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),(R u24 Z1634 24),(R u24 Z1634 24)⟩,⟨(R u113 Z2521 113),(zp false [17,29,57] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z341,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),Z341,Z341⟩,⟨Z1186,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1186,Z1186⟩,⟨bk109.1.1.2.1.2,(R (R (zp false [5,6,63] [] 0 0 (by decide)) u70 70) u128 128),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2731,(zp false [20,27,29] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,22,37] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1360,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1360,Z1360⟩,⟨(R u120 Z2092 120),(R (R (zp false [5,30,63] [] 0 0 (by decide)) u70 70) u128 128),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨bk107.2.2.2.1.1,(R (zp false [27,30,63] [] 0 0 (by decide)) u128 128),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1498,(zp false [17,54] [46] 0 1 (by decide)),Z1498,Z1498⟩,⟨bk45.1.2.2.1.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 53 0 (by decide)),Z176,Z176⟩,⟨Z1093,(zp true [19,47,62] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1755,(zp false [3,17,51] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [17,57,63] [] 0 0 (by decide)) u128 128),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u24 Z359 24),(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1206 24),(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1981,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z1981,Z1981⟩,⟨Z2807,(zp false [20,30,57] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z618,(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z618,Z618⟩,⟨Z1399,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z1399,Z1399⟩,⟨Z2196,(zp false [6,17,20] [] 0 0 (by decide)),Z2196,Z2196⟩,⟨Z3078,(R (zp false [29,30,63] [] 0 0 (by decide)) u128 128),Z3078,Z3078⟩⟩,⟨⟨Z959,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z959,Z959⟩,⟨(R u26 Z1520 26),(zp false [20,53] [40] 1 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,30,63] [] 0 0 (by decide)) u128 128),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 20 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
