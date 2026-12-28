import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s28095 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 215971) (lf 3589) (lf 3589)) (node (lf 5444222897855681550) (lf 7894513913724952) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 20748875) (lf 28363487270) (lf 20748875) (lf 20748875)) (node (lf 62772943) (lf 16377276037156) (lf 62772943) (lf 62772943))) (node (node (lf 26883461764) (lf 14044987168798) (lf 26883461764) (lf 26883461764)) (node (lf 7664854567) (lf 8880639217540126) (lf 7664854567) (lf 7664854567)) (node (lf 6128138514200037396) (lf 16247776925758) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17345866345) (lf 12667216490538) (lf 17345866345) (lf 17345866345))) (node (node (lf 78361) (lf 39907352) (lf 78361) (lf 78361)) (node (lf 32799291) (lf 13767280726062) (lf 32799291) (lf 32799291)) (node (lf 128667) (lf 8316174478635016) (lf 128667) (lf 128667)) (node (lf 201607) (lf 13493731358776) (lf 201607) (lf 201607))) (node (node (lf 12530342511750) (lf 27432884296) (lf 12530342511750) (lf 12530342511750)) (node (lf 17618139967664) (lf 15343537888264) (lf 17618139967664) (lf 17618139967664)) (node (lf 64342693) (lf 8316587600804878) (lf 64342693) (lf 64342693)) (lf 206151))) (node (node (node (lf 99979) (lf 219519) (lf 99979) (lf 99979)) (node (lf 32128196267) (lf 8881875362824216) (lf 32128196267) (lf 32128196267)) (node (lf 11687544482993220) (lf 14527771484202) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 62247633) (lf 9023576535522340) (lf 62247633) (lf 62247633))) (node (node (lf 23529856651) (lf 17343526271022) (lf 23529856651) (lf 23529856651)) (node (lf 25683644055) (lf 23386938408) (lf 25683644055) (lf 25683644055)) (node (lf 114393) (lf 17624993693812) (lf 114393) (lf 114393)) (node (lf 66451131) (lf 17615036643370) (lf 66451131) (lf 66451131))) (node (node (lf 14868143220872) (lf 45636648) (lf 14868143220872) (lf 14868143220872)) (node (lf 17062196783) (lf 7472306008916026) (lf 17062196783) (lf 17062196783)) (node (lf 33866321) (lf 8316999112361992) (lf 33866321) (lf 33866321)) (node (lf 214297) (lf 8601229312710712) (lf 214297) (lf 214297))) (node (node (lf 6587435529) (lf 33876932686) (lf 6587435529) (lf 6587435529)) (node (lf 30791801541) (lf 14521858541582) (lf 30791801541) (lf 30791801541)) (node (lf 60657319) (lf 9019863536267284) (lf 60657319) (lf 60657319)) (lf 214357))) (node (node (node (lf 100997) (lf 51216448) (lf 100997) (lf 100997)) (node (lf 17064489) (lf 7893277768440862) (lf 17064489) (lf 17064489)) (node (lf 8389164252632262) (lf 15352406777904) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 6669628066400871474) (lf 12666679619622) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 47001235) (lf 26222850112) (lf 47001235) (lf 47001235)) (node (lf 16257413657) (lf 25802866728) (lf 16257413657) (lf 16257413657)) (node (lf 31765077) (lf 9018487536109576) (lf 31765077) (lf 31765077)) (node (lf 34023009005) (lf 12668021796912) (lf 34023009005) (lf 34023009005))) (node (node (lf 5155429569463331854) (lf 27426068526) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25684696735) (lf 13769698218048) (lf 25684696735) (lf 25684696735)) (node (lf 117443) (lf 5991532807596046) (lf 117443) (lf 117443)) (node (lf 208167) (lf 16248963387452) (lf 208167) (lf 208167))) (node (node (lf 16105367754402) (lf 7047752515075096) (lf 16105367754402) (lf 16105367754402)) (node (lf 60657287) (lf 28358768660) (lf 60657287) (lf 60657287)) (node (lf 6525512327493358634) (lf 6204153822991396) (lf 6525512327493358634) (lf 6525512327493358634)) (lf 215393))) (node (node (node (lf 43855495) (lf 66143868) (lf 43855495) (lf 43855495)) (node (lf 48588437) (lf 7050089782607902) (lf 48588437) (lf 48588437)) (node (lf 59089615) (lf 28371355708) (lf 59089615) (lf 59089615)) (node (lf 34021435093) (lf 8177090283216934) (lf 34021435093) (lf 34021435093))) (node (node (lf 55915157) (lf 17347424090208) (lf 55915157) (lf 55915157)) (node (lf 8471209515) (lf 33091624) (lf 8471209515) (lf 8471209515)) (node (lf 47691) (lf 8315212405953544) (lf 47691) (lf 47691)) (node (lf 17347443297) (lf 8598067143015472) (lf 17347443297) (lf 17347443297))) (node (node (lf 87715) (lf 25818595386) (lf 87715) (lf 87715)) (node (lf 17331158577) (lf 8880507415730248) (lf 17331158577) (lf 17331158577)) (node (lf 27576901) (lf 12113702576142) (lf 27576901) (lf 27576901)) (node (lf 201017) (lf 9023168513626180) (lf 201017) (lf 201017))) (node (node (lf 8468586027) (lf 6556270813797400) (lf 8468586027) (lf 8468586027)) (node (lf 27030030985) (lf 15349987703844) (lf 27030030985) (lf 27030030985)) (node (lf 62248653) (lf 8385997225615396) (lf 62248653) (lf 62248653)) (lf 200045)))) (node (node (node (node (lf 4650039322884967428) (lf 201607) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 23802500751) (lf 7472851201331224) (lf 23802500751) (lf 23802500751)) (node (lf 54368971) (lf 16247770634278) (lf 54368971) (lf 54368971)) (node (lf 62758575) (lf 8175853064191012) (lf 62758575) (lf 62758575))) (node (node (lf 87691) (lf 26213940254) (lf 87691) (lf 87691)) (node (lf 15988452903) (lf 15414400696350) (lf 15988452903) (lf 15988452903)) (node (lf 32939281045) (lf 16246167885892) (lf 32939281045) (lf 32939281045)) (node (lf 17345860153) (lf 8175441552633898) (lf 17345860153) (lf 17345860153))) (node (node (lf 14955029) (lf 23395327006) (lf 14955029) (lf 14955029)) (node (lf 8740697647) (lf 17340694589486) (lf 8740697647) (lf 8740697647)) (node (lf 32817757) (lf 13487288907784) (lf 32817757) (lf 32817757)) (node (lf 208131) (lf 16379960391736) (lf 208131) (lf 208131))) (node (node (lf 8104935922943110) (lf 52490312) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 35395) (lf 14522662278152) (lf 35395) (lf 35395)) (node (lf 29151847) (lf 5992633124538388) (lf 29151847) (lf 29151847)) (lf 216393))) (node (node (node (lf 5509637) (lf 42810398) (lf 5509637) (lf 5509637)) (node (lf 32123997839) (lf 11978407432222) (lf 32123997839) (lf 32123997839)) (node (lf 53843653) (lf 16246161070122) (lf 53843653) (lf 53843653)) (node (lf 62235313) (lf 8174478943081510) (lf 62235313) (lf 62235313))) (node (node (lf 27829018247) (lf 15419383005238) (lf 27829018247) (lf 27829018247)) (node (lf 8668024526163094) (lf 24459111464) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 108231) (lf 7328538151626760) (lf 108231) (lf 108231)) (node (lf 129661) (lf 9020278805920810) (lf 129661) (lf 129661))) (node (node (lf 79507) (lf 52465704) (lf 79507) (lf 79507)) (node (lf 17062194719) (lf 7895068232945722) (lf 17062194719) (lf 17062194719)) (node (lf 34418834648) (lf 8317823746088968) (lf 34418834648) (lf 34418834648)) (node (lf 218399) (lf 16243326221372) (lf 218399) (lf 218399))) (node (node (lf 14103628297) (lf 33878505556) (lf 14103628297) (lf 14103628297)) (node (lf 8036632260609156) (lf 15347297571854) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 16267921993) (lf 17612083853332) (lf 16267921993) (lf 16267921993)) (lf 210263))) (node (node (node (lf 69127) (lf 54085198) (lf 69127) (lf 69127)) (node (lf 91699) (lf 6556821374921758) (lf 91699) (lf 91699)) (node (lf 8389164117101710) (lf 17620552187952) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 65922739) (lf 8597653483974694) (lf 65922739) (lf 65922739))) (node (node (lf 11415071251) (lf 26222853184) (lf 11415071251) (lf 11415071251)) (node (lf 10985779033828376) (lf 26875039784) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 25473561) (lf 7329775102217224) (lf 25473561) (lf 25473561)) (node (lf 34426189036) (lf 8316179847344176) (lf 34426189036) (lf 34426189036))) (node (node (lf 15281266961550) (lf 45674542) (lf 15281266961550) (lf 15281266961550)) (node (lf 13219823971486) (lf 7895481355115584) (lf 13219823971486) (lf 13219823971486)) (node (lf 118467) (lf 5992632319232014) (lf 118467) (lf 118467)) (node (lf 208171) (lf 16386939738172) (lf 208171) (lf 208171))) (node (node (lf 12867109) (lf 10878109891608) (lf 12867109) (lf 12867109)) (node (lf 14112034373) (lf 14522669618212) (lf 14112034373) (lf 14112034373)) (node (lf 62248619) (lf 7330053738222628) (lf 62248619) (lf 62248619)) (lf 197987))) (node (node (node (lf 9804452359) (lf 13421544225816) (lf 9804452359) (lf 9804452359)) (node (lf 64317077) (lf 8879677144858654) (lf 64317077) (lf 64317077)) (node (lf 59089609) (lf 31197024316) (lf 59089609) (lf 59089609)) (node (lf 66448085) (lf 8390120662685734) (lf 66448085) (lf 66448085))) (node (node (lf 8139287) (lf 33874050172) (lf 8139287) (lf 8139287)) (node (lf 33738815155) (lf 12530330135598) (lf 33738815155) (lf 33738815155)) (node (lf 42523) (lf 12112897269768) (lf 42523) (lf 42523)) (node (lf 17347428929) (lf 9021516561817648) (lf 17347428929) (lf 17347428929))) (node (node (lf 10280713976038404) (lf 30113579066) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 17070641) (lf 17344721121356) (lf 17070641) (lf 17070641)) (node (lf 28625445) (lf 12251141530638) (lf 28625445) (lf 28625445)) (node (lf 205119) (lf 9023582441102416) (lf 205119) (lf 205119))) (node (node (lf 14911036967) (lf 6767926803721240) (lf 14911036967) (lf 14911036967)) (node (lf 31325522569) (lf 15971281588260) (lf 31325522569) (lf 31325522569)) (node (lf 66443981) (lf 12666411184164) (lf 66443981) (lf 66443981)) (lf 203119)))) (node (node (node (node (lf 83589) (lf 215421) (lf 83589) (lf 83589)) (node (lf 32124526247) (lf 7895338547451928) (lf 32124526247) (lf 32124526247)) (node (lf 54367883) (lf 14523744937002) (lf 54367883) (lf 54367883)) (node (lf 62773937) (lf 8177090014781476) (lf 62773937) (lf 62773937))) (node (node (lf 44906123) (lf 27431573544) (lf 44906123) (lf 44906123)) (node (lf 24878343847) (lf 12530312829992) (lf 24878343847) (lf 24878343847)) (node (lf 8599858840176788) (lf 16386432490600) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 6777925770114281528) (lf 9019866489057322) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 24870465161) (lf 26885001246) (lf 24870465161) (lf 24870465161)) (node (lf 17062723127) (lf 7894105623393334) (lf 17062723127) (lf 17062723127)) (node (lf 49759) (lf 16373517940744) (lf 49759) (lf 49759)) (node (lf 201993) (lf 8316593237949496) (lf 201993) (lf 201993))) (node (node (lf 14103629349) (lf 28507678796) (lf 14103629349) (lf 14103629349)) (node (lf 100933) (lf 15349175054344) (lf 100933) (lf 100933)) (node (lf 27037223) (lf 11427313110036) (lf 27037223) (lf 27037223)) (lf 216397))) (node (node (node (lf 18098693) (lf 45696558) (lf 18098693) (lf 18098693)) (node (lf 8385998717799566) (lf 13765120643102) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 62233285) (lf 16795916888106) (lf 62233285) (lf 62233285)) (node (lf 67478193) (lf 6486041387098150) (lf 67478193) (lf 67478193))) (node (node (lf 14179603649670) (lf 15419384053818) (lf 14179603649670) (lf 14179603649670)) (node (lf 8739122729) (lf 24997557288) (lf 8739122729) (lf 8739122729)) (node (lf 126687) (lf 6485212726839304) (lf 126687) (lf 126687)) (node (lf 17346910781) (lf 8319477576945706) (lf 17346910781) (lf 17346910781))) (node (node (lf 41760395) (lf 58769448) (lf 41760395) (lf 41760395)) (node (lf 25954186935) (lf 8881879926227002) (lf 25954186935) (lf 25954186935)) (node (lf 54885) (lf 8319473013542920) (lf 54885) (lf 54885)) (node (lf 204069) (lf 14319978842172) (lf 204069) (lf 204069))) (node (node (lf 14107824649) (lf 58784864) (lf 14107824649) (lf 14107824649)) (node (lf 27038279) (lf 15349981936654) (lf 27038279) (lf 27038279)) (node (lf 12673603213496360) (lf 6485353923890212) (lf 12673603213496360) (lf 12673603213496360)) (lf 218455))) (node (node (node (lf 18632199) (lf 55617603) (lf 18632199) (lf 18632199)) (node (lf 10774259677545490) (lf 12528184224798) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 13040393801) (lf 28368205880) (lf 13040393801) (lf 13040393801)) (node (lf 16271074901) (lf 14315952306214) (lf 16271074901) (lf 16271074901))) (node (node (lf 18977855382532) (lf 27431599180) (lf 18977855382532) (lf 18977855382532)) (node (lf 25952611993) (lf 27413485608) (lf 25952611993) (lf 25952611993)) (node (lf 59093717) (lf 9018624975064072) (lf 59093717) (lf 59093717)) (node (lf 17347436095) (lf 14317294483504) (lf 17347436095) (lf 17347436095))) (node (node (lf 25461279) (lf 25817546806) (lf 25461279) (lf 25461279)) (node (lf 98881) (lf 15418964099136) (lf 98881) (lf 98881)) (node (lf 120483) (lf 11426507803662) (lf 120483) (lf 120483)) (node (lf 197939) (lf 17624968783932) (lf 197939) (lf 197939))) (node (node (lf 28595749) (lf 12527360036888) (lf 28595749) (lf 28595749)) (node (lf 14114132549) (lf 14523743364132) (lf 14114132549) (lf 14114132549)) (node (lf 65918635) (lf 9018903611069476) (lf 65918635) (lf 65918635)) (lf 209251))) (node (node (node (lf 9293627404848132) (lf 13426107645976) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 64309909) (lf 7895064474849310) (lf 64309909) (lf 64309909)) (node (lf 42515) (lf 31733897276) (lf 42515) (lf 42515)) (node (lf 31780407) (lf 12117460672554) (lf 31780407) (lf 31780407))) (node (node (lf 41759383) (lf 24467500056) (lf 41759383) (lf 41759383)) (node (lf 33737762475) (lf 7894104549651502) (lf 33737762475) (lf 33737762475)) (node (lf 114379) (lf 8315624722817032) (lf 114379) (lf 114379)) (node (lf 17345856065) (lf 9023440707180592) (lf 17345856065) (lf 17345856065))) (node (node (lf 5299825684777029154) (lf 26893914176) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 33849913) (lf 17344990083150) (lf 33849913) (lf 33849913)) (node (lf 62247653) (lf 13075775780878) (lf 62247653) (lf 62247653)) (node (lf 220481) (lf 9023998516062316) (lf 220481) (lf 220481))) (node (node (lf 14910510631) (lf 7893826718952472) (lf 14910510631) (lf 14910510631)) (node (lf 31329718921) (lf 16383598451748) (lf 31329718921) (lf 31329718921)) (node (lf 17074804303) (lf 8316178236731428) (lf 17074804303) (lf 17074804303)) (lf 212339)))) (node (node (node (node (lf 83591) (lf 211867) (lf 83591) (lf 83591)) (node (lf 25681548967) (lf 7895888303269912) (lf 25681548967) (lf 25681548967)) (node (lf 14651005515) (lf 29975148586) (lf 14651005515) (lf 14651005515)) (node (lf 67493585) (lf 8389845516341284) (lf 67493585) (lf 67493585))) (node (node (lf 53548164) (lf 33865660456) (lf 53548164) (lf 53548164)) (node (lf 24878337687) (lf 14042147085352) (lf 24878337687) (lf 24878337687)) (node (lf 61017) (lf 16799286225004) (lf 61017) (lf 61017)) (node (lf 32831035) (lf 15965762910250) (lf 32831035) (lf 32831035))) (node (node (lf 14863981684872) (lf 30106239006) (lf 14863981684872) (lf 14863981684872)) (node (lf 8471211567) (lf 7895892329801782) (lf 8471211567) (lf 8471211567)) (node (lf 115423) (lf 8316586795498504) (lf 115423) (lf 115423)) (node (lf 198933) (lf 9021517635559480) (lf 198933) (lf 198933))) (node (node (lf 7661178377) (lf 53541964) (lf 7661178377) (lf 7661178377)) (node (lf 5840189336935760900) (lf 15972884860936) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61197991) (lf 9018901463585812) (lf 61197991) (lf 61197991)) (lf 216399))) (node (node (node (lf 43324037) (lf 51213370) (lf 43324037) (lf 43324037)) (node (lf 90673) (lf 6556271619103774) (lf 90673) (lf 90673)) (node (lf 14919441935) (lf 28366108720) (lf 14919441935) (lf 14919441935)) (node (lf 17624191836336) (lf 8174891259944998) (lf 17624191836336) (lf 17624191836336))) (node (node (lf 13380115) (lf 14044996081728) (lf 13380115) (lf 13380115)) (node (lf 16255315497) (lf 14594320924712) (lf 16255315497) (lf 16255315497)) (node (lf 8670640303869078) (lf 7329637663262728) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 6849983639570135100) (lf 8601227433662506) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 79509) (lf 24473267246) (lf 79509) (lf 79509)) (node (lf 25954184863) (lf 7261750335934528) (lf 25954184863) (lf 25954184863)) (node (lf 6381115388755739682) (lf 8390116636153864) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 200999) (lf 15970863194172) (lf 200999) (lf 200999))) (node (node (lf 5372024291182003210) (lf 10878088920088) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 60658375) (lf 16247764342798) (lf 60658375) (lf 60658375)) (node (lf 120427) (lf 8174203796737060) (lf 120427) (lf 120427)) (lf 218459))) (node (node (node (lf 52236935) (lf 58769475) (lf 52236935) (lf 52236935)) (node (lf 63796915) (lf 7471889933956126) (lf 63796915) (lf 63796915)) (node (lf 30253883085) (lf 16247775352888) (lf 30253883085) (lf 30253883085)) (node (lf 13097123769017444) (lf 16789862905894) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 40184453) (lf 28505341012) (lf 40184453) (lf 40184453)) (node (lf 8471737907) (lf 30096277544) (lf 8471737907) (lf 8471737907)) (node (lf 59093657) (lf 6696731277808648) (lf 59093657) (lf 59093657)) (node (lf 6886012573489609790) (lf 16791205083184) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 22051) (lf 30112530486) (lf 22051) (lf 22051)) (node (lf 17331158589) (lf 25802895424) (lf 17331158589) (lf 17331158589)) (node (lf 8530729332999330) (lf 11701385712654) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 207155) (lf 8390123883911230) (lf 207155) (lf 207155))) (node (node (lf 28604977) (lf 14176633770008) (lf 28604977) (lf 28604977)) (node (lf 14114132489) (lf 28362962980) (lf 14114132489) (lf 14114132489)) (node (lf 32823915) (lf 6697147352768548) (lf 32823915) (lf 32823915)) (lf 204137))) (node (node (node (lf 20437077124) (lf 26212364312) (lf 20437077124) (lf 20437077124)) (node (lf 32795871380) (lf 14040011151390) (lf 32795871380) (lf 32795871380)) (node (lf 108179) (lf 34393335356) (lf 108179) (lf 108179)) (node (lf 33215335606) (lf 8315629286219818) (lf 33215335606) (lf 33215335606))) (node (node (lf 48049811) (lf 27420301336) (lf 48049811) (lf 48049811)) (node (lf 17205419660442) (lf 7894516866514990) (lf 17205419660442) (lf 17205419660442)) (node (lf 128723) (lf 12662653087752) (lf 128723) (lf 128723)) (node (lf 67486401) (lf 15966836652082) (lf 67486401) (lf 67486401))) (node (node (lf 24607805063) (lf 30115151936) (lf 24607805063) (lf 24607805063)) (node (lf 34544647865) (lf 30097862752) (lf 34544647865) (lf 34544647865)) (node (lf 64346853) (lf 16236883769358) (lf 64346853) (lf 64346853)) (lf 202053)) (node (node (lf 8468057615) (lf 7190414149841944) (lf 8468057615) (lf 8468057615)) (node (lf 8177644761352328) (lf 17622159654948) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12886153764588590) (lf 13491047004196) (lf 12886153764588590) (lf 12886153764588590)) (lf 203659))))) (node (node (node (node (node (lf 5639) (lf 219513) (lf 5639) (lf 5639)) (node (lf 5444222897855679502) (lf 13214572118040) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 28088907) (lf 29974100006) (lf 28088907) (lf 28088907)) (node (lf 62772911) (lf 16789594470436) (lf 62772911) (lf 62772911))) (node (node (lf 11279883) (lf 14594742986782) (lf 11279883) (lf 11279883)) (node (lf 8470687271) (lf 7895889108576286) (lf 8470687271) (lf 8470687271)) (node (lf 6128983214411523092) (lf 16385215880254) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 17345866297) (lf 6697697913892906) (lf 17345866297) (lf 17345866297))) (node (node (lf 3361483273) (lf 33862776856) (lf 3361483273) (lf 3361483273)) (node (lf 32801341) (lf 15416548180014) (lf 32801341) (lf 32801341)) (node (lf 17209720673434) (lf 8597649457442824) (lf 17209720673434) (lf 17209720673434)) (node (lf 203659) (lf 14318368225336) (lf 203659) (lf 203659))) (node (node (lf 15829952974498) (lf 27701320776) (lf 15829952974498) (lf 15829952974498)) (node (lf 34410429624) (lf 14521856968712) (lf 34410429624) (lf 34410429624)) (node (lf 60132005) (lf 9021511998414862) (lf 60132005) (lf 60132005)) (lf 211273))) (node (node (node (lf 99987) (lf 221567) (lf 99987) (lf 99987)) (node (lf 32123999887) (lf 15413596962840) (lf 32123999887) (lf 32123999887)) (node (lf 11688645606021706) (lf 15352405205034) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 62247601) (lf 6204154091426854) (lf 62247601) (lf 62247601))) (node (node (lf 27824823947) (lf 13426115510326) (lf 27824823947) (lf 27824823947)) (node (lf 6697699689188502) (lf 12806265531432) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 111303) (lf 9776435043336) (lf 111303) (lf 111303)) (node (lf 65922747) (lf 8175853869497386) (lf 65922747) (lf 65922747))) (node (node (lf 79387) (lf 47737896) (lf 79387) (lf 79387)) (node (lf 17062196767) (lf 13219135520826) (lf 17062196767) (lf 17062196767)) (node (lf 6345578553394901072) (lf 8598474091169800) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 220441) (lf 9023441780922424) (lf 220441) (lf 220441))) (node (node (lf 14105727525) (lf 54066254) (lf 14105727525) (lf 14105727525)) (node (lf 8036632798268098) (lf 15346492262414) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 8671741968485542) (lf 13076581087252) (lf 8671741968485542) (lf 8671741968485542)) (lf 217429))) (node (node (node (lf 43330181) (lf 52528712) (lf 43330181) (lf 43330181)) (node (lf 20899323730984) (lf 11978426833950) (lf 20899323730984) (lf 20899323730984)) (node (lf 7825252091006094) (lf 15972895346736) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 64875251) (lf 7331016079339558) (lf 64875251) (lf 64875251))) (node (node (lf 47003283) (lf 17343120734272) (lf 47003283) (lf 47003283)) (node (lf 16255308313) (lf 14045636759592) (lf 16255308313) (lf 16255308313)) (node (lf 23374361) (lf 6203875186985992) (lf 23374361) (lf 23374361)) (node (lf 34560404205) (lf 6697698719199280) (lf 34560404205) (lf 34560404205))) (node (node (lf 15277104901262) (lf 27694505006) (lf 15277104901262) (lf 15277104901262)) (node (lf 25683648159) (lf 7895343916161088) (lf 25683648159) (lf 25683648159)) (node (lf 117411) (lf 6202639041701902) (lf 117411) (lf 117411)) (node (lf 199979) (lf 16386402865212) (lf 199979) (lf 199979))) (node (node (lf 16103756350602) (lf 7188490004479000) (lf 16103756350602) (lf 16103756350602)) (node (lf 8106588688450694) (lf 16246155302932) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62773995) (lf 6485628801799204) (lf 62773995) (lf 62773995)) (lf 217441))) (node (node (node (lf 52252295) (lf 66160252) (lf 52252295) (lf 52252295)) (node (lf 64320179) (lf 7190827272011806) (lf 64320179) (lf 64320179)) (node (lf 30253882057) (lf 29981968444) (lf 30253882057) (lf 30253882057)) (node (lf 66448115) (lf 9021515219640358) (lf 66448115) (lf 66448115))) (node (node (lf 76421) (lf 30115953760) (lf 76421) (lf 76421)) (node (lf 5660817894048293914) (lf 33855961128) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 63069) (lf 8596687384761352) (lf 63069) (lf 63069)) (node (lf 17347443265) (lf 9020691928090672) (lf 17347443265) (lf 17347443265))) (node (node (lf 91811) (lf 26892341306) (lf 91811) (lf 91811)) (node (lf 33849919) (lf 17344184250440) (lf 33849919) (lf 33849919)) (node (lf 27576869) (lf 6908250634084366) (lf 27576869) (lf 27576869)) (node (lf 205113) (lf 9023443391535172) (lf 205113) (lf 205113))) (node (node (lf 6589011471) (lf 7048852026711064) (lf 6589011471) (lf 6589011471)) (node (lf 28104298121) (lf 14526159292452) (lf 28104298121) (lf 28104298121)) (node (lf 34019333837) (lf 8597103459721252) (lf 34019333837) (lf 34019333837)) (lf 207213)))) (node (node (node (node (lf 69253) (lf 211325) (lf 69253) (lf 69253)) (node (lf 32124526251) (lf 7895063669542936) (lf 32124526251) (lf 32124526251)) (node (lf 61709003) (lf 16385209588774) (lf 61709003) (lf 61709003)) (node (lf 16455422287022) (lf 8316590553594916) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 104075) (lf 25812566056) (lf 104075) (lf 104075)) (node (lf 5588619561984091158) (lf 8881876168130590) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 16796599297220) (lf 17620557430852) (lf 16796599297220) (lf 16796599297220)) (node (lf 6777925770117435480) (lf 8316179042037802) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 14955017) (lf 24469072926) (lf 14955017) (lf 14955017)) (node (lf 8740697631) (lf 23386976302) (lf 8740697631) (lf 8740697631)) (node (lf 24422989) (lf 14311925774344) (lf 24422989) (lf 24422989)) (node (lf 209815) (lf 16792278825016) (lf 209815) (lf 209815))) (node (node (lf 6587436581) (lf 33875359816) (lf 6587436581) (lf 6587436581)) (node (lf 101059) (lf 15347295998984) (lf 101059) (lf 101059)) (node (lf 27577927) (lf 6203739358644244) (lf 27577927) (lf 27577927)) (lf 211277))) (node (node (node (lf 9703941) (lf 51199006) (lf 9703941) (lf 9703941)) (node (lf 32128196239) (lf 12528165343262) (lf 32128196239) (lf 32128196239)) (node (lf 62233291) (lf 16247771682858) (lf 62233291) (lf 62233291)) (node (lf 67490513) (lf 8315216432485414) (lf 67490513) (lf 67490513))) (node (node (lf 27829026447) (lf 17343528368182) (lf 27829026447) (lf 27829026447)) (node (lf 8668436978551958) (lf 24460684328) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 126675) (lf 5851894024521736) (lf 126675) (lf 126675)) (node (lf 17346917997) (lf 9020691122784298) (lf 17346917997) (lf 17346917997))) (node (node (lf 79499) (lf 53516328) (lf 79499) (lf 79499)) (node (lf 17062190623) (lf 13768892911674) (lf 17062190623) (lf 17062190623)) (node (lf 34418834640) (lf 8388192490790920) (lf 34418834640) (lf 34418834640)) (node (lf 198949) (lf 16380765699132) (lf 198949) (lf 198949))) (node (node (lf 7663276553) (lf 55639124) (lf 7663276553) (lf 7663276553)) (node (lf 8036632797480068) (lf 15349176627214) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 16267907625) (lf 9020688169994260) (lf 16267907625) (lf 16267907625)) (lf 213335))) (node (node (node (lf 3936775) (lf 54101582) (lf 3936775) (lf 3936775)) (node (lf 10770410849977362) (lf 6767927609027614) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 107089) (lf 17622162800688) (lf 107089) (lf 107089)) (node (lf 8813030826419378) (lf 9019865952186406) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 11415071237) (lf 17344202864712) (lf 11415071237) (lf 11415071237)) (node (lf 10985779033821208) (lf 17344184225832) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 31765065) (lf 8174200038640648) (lf 31765065) (lf 31765065)) (node (lf 34022746348) (lf 9019867294363696) (lf 34022746348) (lf 34022746348))) (node (node (lf 7824008685366414) (lf 33868544046) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 13219823967390) (lf 14182013508672) (lf 13219823967390) (lf 13219823967390)) (node (lf 118435) (lf 6203738553337870) (lf 118435) (lf 118435)) (node (lf 216367) (lf 16799258171452) (lf 216367) (lf 216367))) (node (node (lf 16015915) (lf 8877339877325848) (lf 16015915) (lf 16015915)) (node (lf 9816541705) (lf 15347303339044) (lf 9816541705) (lf 9816541705)) (node (lf 65920747) (lf 8174478674646052) (lf 65920747) (lf 65920747)) (lf 200035))) (node (node (node (lf 9804452357) (lf 13423691717656) (lf 9804452357) (lf 9804452357)) (node (lf 48581269) (lf 13215378997278) (lf 48581269) (lf 48581269)) (node (lf 15421268400328) (lf 31703737916) (lf 15421268400328) (lf 15421268400328)) (node (lf 64342741) (lf 8601226896791590) (lf 64342741) (lf 64342741))) (node (node (lf 14430743) (lf 21246262296) (lf 14430743) (lf 14430743)) (node (lf 25684694683) (lf 8878992097569838) (lf 25684694683) (lf 25684694683)) (node (lf 63051) (lf 6697143594672136) (lf 63051) (lf 63051)) (node (lf 17346916961) (lf 8319478382252080) (lf 17346916961) (lf 17346916961))) (node (node (lf 30644978820) (lf 48820282) (lf 30644978820) (lf 30644978820)) (node (lf 33849917) (lf 15420843147342) (lf 33849917) (lf 33849917)) (node (lf 30722629) (lf 12663458394126) (lf 30722629) (lf 30722629)) (node (lf 209815) (lf 9023994757965904) (lf 209815) (lf 209815))) (node (node (lf 14911036943) (lf 7049401782529048) (lf 14911036943) (lf 14911036943)) (node (lf 31329723081) (lf 15972892200996) (lf 31329723081) (lf 31329723081)) (node (lf 34019330765) (lf 6697697108586532) (lf 34019330765) (lf 34019330765)) (lf 205711)))) (node (node (node (node (lf 99973) (lf 219517) (lf 99973) (lf 99973)) (node (lf 25682075279) (lf 14039205845016) (lf 25682075279) (lf 25682075279)) (node (lf 8247326714725514) (lf 14524550246442) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 67493609) (lf 8317827504185380) (lf 67493609) (lf 67493609))) (node (node (lf 53302923) (lf 28505319464) (lf 53302923) (lf 53302923)) (node (lf 25684176551) (lf 12805191785512) (lf 25684176551) (lf 25684176551)) (node (lf 16796195850388) (lf 17623383081064) (lf 16796195850388) (lf 16796195850388)) (node (lf 128635) (lf 13079533877290) (lf 128635) (lf 128635))) (node (node (lf 24870464137) (lf 27421874206) (lf 24870464137) (lf 24870464137)) (node (lf 8740691487) (lf 12806283359286) (lf 8740691487) (lf 8740691487)) (node (lf 48719) (lf 16785836374024) (lf 48719) (lf 48719)) (node (lf 206089) (lf 9020280684969016) (lf 206089) (lf 206089))) (node (node (lf 7663276583) (lf 30118297676) (lf 7663276583) (lf 7663276583)) (node (lf 11428729413) (lf 18275399688) (lf 11428729413) (lf 11428729413)) (node (lf 62771943) (lf 6204151675507732) (lf 62771943) (lf 62771943)) (lf 210255))) (node (node (node (lf 18106885) (lf 51207214) (lf 18106885) (lf 18106885)) (node (lf 8386960926004366) (lf 15414394376222) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 16245767640260) (lf 17620550615082) (lf 16245767640260) (lf 16245767640260)) (node (lf 17624191848656) (lf 12116923801638) (lf 17624191848656) (lf 17624191848656))) (node (node (lf 14179607584394) (lf 25007291450) (lf 14179607584394) (lf 14179607584394)) (node (lf 8739122713) (lf 13769684058152) (lf 8739122713) (lf 8739122713)) (node (lf 114327) (lf 11288263542792) (lf 114327) (lf 114327)) (node (lf 16807942717) (lf 8389846321647658) (lf 16807942717) (lf 16807942717))) (node (node (lf 49102491) (lf 61480) (lf 49102491) (lf 49102491)) (node (lf 25954186927) (lf 15418160365626) (lf 25954186927) (lf 25954186927)) (node (lf 54887) (lf 8389841758244872) (lf 54887) (lf 54887)) (node (lf 207141) (lf 15969252575292) (lf 207141) (lf 207141))) (node (node (lf 87595) (lf 66123896) (lf 87595) (lf 87595)) (node (lf 19172871) (lf 15352397864974) (lf 19172871) (lf 19172871)) (node (lf 61198025) (lf 11429460593700) (lf 61198025) (lf 61198025)) (lf 210267))) (node (node (node (lf 37556871) (lf 55674452) (lf 37556871) (lf 37556871)) (node (lf 49114803) (lf 6768202486936606) (lf 49114803) (lf 49114803)) (node (lf 13040392777) (lf 29978818616) (lf 13040392777) (lf 13040392777)) (node (lf 16807945813) (lf 15965226039334) (lf 16807945813) (lf 16807945813))) (node (node (lf 18977856170500) (lf 15421668114516) (lf 18977856170500) (lf 18977856170500)) (node (lf 50688665) (lf 27681922088) (lf 50688665) (lf 50688665)) (node (lf 56994505) (lf 6204150064894984) (lf 56994505) (lf 56994505)) (node (lf 6886012574028586078) (lf 15966568216624) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 25461273) (lf 26891292726) (lf 25461273) (lf 25461273)) (node (lf 8740698681) (lf 8881880731533376) (lf 8740698681) (lf 8740698681)) (node (lf 124611) (lf 8314938333350926) (lf 124611) (lf 124611)) (node (lf 199987) (lf 8317830993846334) (lf 199987) (lf 199987))) (node (node (lf 28604971) (lf 12802238992408) (lf 28604971) (lf 28604971)) (node (lf 10890807817) (lf 14524548673572) (lf 10890807817) (lf 10890807817)) (node (lf 61707947) (lf 6274934884556836) (lf 61707947) (lf 61707947)) (lf 199017))) (node (node (node (lf 4758337233296296964) (lf 14594741413912) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 24742807700) (lf 13765133242398) (lf 24742807700) (lf 24742807700)) (node (lf 109267) (lf 32002333756) (lf 109267) (lf 109267)) (node (lf 33353271) (lf 6697148158074922) (lf 33353271) (lf 33353271))) (node (node (lf 40185479) (lf 25004373016) (lf 40185479) (lf 40185479)) (node (lf 13081846043802) (lf 12805208044590) (lf 13081846043802) (lf 13081846043802)) (node (lf 128735) (lf 9019312169836552) (lf 128735) (lf 128735)) (node (lf 67500769) (lf 9023578146135088) (lf 67500769) (lf 67500769))) (node (node (lf 5299825134215644166) (lf 27430787136) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 33849905) (lf 15421648453716) (lf 33849905) (lf 33849905)) (node (lf 64344805) (lf 13488094214158) (lf 64344805) (lf 64344805)) (node (lf 222127) (lf 9023998784497774) (lf 222127) (lf 222127))) (node (node (lf 8468059663) (lf 12527377345560) (lf 8468059663) (lf 8468059663)) (node (lf 8177645701663940) (lf 16385209064484) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 17074804271) (lf 8386546981433380) (lf 17074804271) (lf 17074804271)) (lf 199029)))) (node (node (node (node (lf 99975) (lf 213375) (lf 99975) (lf 99975)) (node (lf 23533014671) (lf 14588961663000) (lf 23533014671) (lf 23533014671)) (node (lf 14649955909) (lf 14525355555882) (lf 14649955909) (lf 14649955909)) (node (lf 67493553) (lf 9023164218658852) (lf 67493553) (lf 67493553))) (node (node (lf 73231) (lf 33874049064) (lf 73231) (lf 73231)) (node (lf 33200369319) (lf 15416541862952) (lf 33200369319) (lf 33200369319)) (node (lf 60999) (lf 17623916806252) (lf 60999) (lf 60999)) (node (lf 33355323) (lf 16240641865770) (lf 33355323) (lf 33355323))) (node (node (lf 14868143221908) (lf 41480222) (lf 14868143221908) (lf 14868143221908)) (node (lf 8471211551) (lf 14592989767734) (lf 8471211551) (lf 8471211551)) (node (lf 114383) (lf 9020274242518024) (lf 114383) (lf 114383)) (node (lf 205077) (lf 8319479455993912) (lf 205077) (lf 205077))) (node (node (lf 14107824679) (lf 28508203086) (lf 14107824679) (lf 14107824679)) (node (lf 28642218693) (lf 16247762769928) (lf 28642218693) (lf 28642218693)) (node (lf 64872167) (lf 12114507882516) (lf 64872167) (lf 64872167)) (lf 206161))) (node (node (node (lf 51712645) (lf 50364451) (lf 51712645) (lf 51712645)) (node (lf 12869161) (lf 6767377853209630) (lf 12869161) (lf 12869161)) (node (lf 6020685853485732934) (lf 29976721456) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17624190787760) (lf 8315628749348902) (lf 17624190787760) (lf 17624190787760))) (node (node (lf 39660179) (lf 14594751899712) (lf 39660179) (lf 39660179)) (node (lf 16255315481) (lf 15418957791272) (lf 16255315481) (lf 16255315481)) (node (lf 111193) (lf 8174062599686152) (lf 111193) (lf 111193)) (node (lf 6849983639568037948) (lf 9023439901874218) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 78996) (lf 25010140206) (lf 78996) (lf 78996)) (node (lf 25954180767) (lf 7895069038252096) (lf 25954180767) (lf 25954180767)) (node (lf 118501) (lf 8601222870259720) (lf 118501) (lf 118501)) (node (lf 202023) (lf 16245742149692) (lf 202023) (lf 202023))) (node (node (lf 25144678027) (lf 6414433812757528) (lf 25144678027) (lf 25144678027)) (node (lf 52792967) (lf 16385203297294) (lf 52792967) (lf 52792967)) (node (lf 29153899) (lf 8314941286140964) (lf 29153899) (lf 29153899)) (lf 207763))) (node (node (node (lf 39657095) (lf 58820192) (lf 39657095) (lf 39657095)) (node (lf 32664022707) (lf 7894102402167838) (lf 32664022707) (lf 32664022707)) (node (lf 54894285) (lf 16385214307384) (lf 54894285) (lf 54894285)) (node (lf 13096848487663700) (lf 17614499772454) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 78485) (lf 30115950688) (lf 78485) (lf 78485)) (node (lf 8471737899) (lf 17347405463592) (lf 8471737899) (lf 8471737899)) (node (lf 56988313) (lf 6907837511914504) (lf 56988313) (lf 56988313)) (node (lf 6885977045520137278) (lf 17615841949744) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 26147) (lf 47771702) (lf 26147) (lf 26147)) (node (lf 17071673) (lf 17343111034944) (lf 17071673) (lf 17071673)) (node (lf 117349) (lf 6907838317220878) (lf 117349) (lf 117349)) (node (lf 208179) (lf 8601230118017086) (lf 208179) (lf 208179))) (node (node (lf 28604965) (lf 14588952203288) (lf 28604965) (lf 28604965)) (node (lf 5912387943877872708) (lf 22036641828) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 32823885) (lf 7330466055086116) (lf 32823885) (lf 32823885)) (lf 207209))) (node (node (node (lf 13764332424324) (lf 17343520503832) (lf 13764332424324) (lf 13764332424324)) (node (lf 32797444244) (lf 8880501778585630) (lf 32797444244) (lf 32797444244)) (node (lf 109141) (lf 34415116348) (lf 109141) (lf 109141)) (node (lf 17345867381) (lf 8385998030921770) (lf 17345867381) (lf 17345867381))) (node (node (lf 41758343) (lf 27688737816) (lf 41758343) (lf 41758343)) (node (lf 17205014647962) (lf 13217524908078) (lf 17205014647962) (lf 17205014647962)) (node (lf 108187) (lf 6697693350490120) (lf 108187) (lf 108187)) (node (lf 34560131264) (lf 17616110385202) (lf 34560131264) (lf 34560131264))) (node (node (lf 31052357287) (lf 50393152) (lf 31052357287) (lf 31052357287)) (node (lf 34544647857) (lf 17347406002272) (lf 34544647857) (lf 34544647857)) (node (lf 62245573) (lf 16374323247118) (lf 62245573) (lf 62245573)) (lf 204101)) (node (node (lf 14914706983) (lf 7471889128649752) (lf 14914706983) (lf 14914706983)) (node (lf 8177645701663880) (lf 14522670142502) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12885122300288046) (lf 14315683870756) (lf 12885122300288046) (lf 12885122300288046)) (lf 211321))))) (node (node (node (node (node (lf 9735) (lf 221561) (lf 9735) (lf 9735)) (node (lf 23802500775) (lf 8879676339552280) (lf 23802500775) (lf 23802500775)) (node (lf 20223499) (lf 15349988228134) (lf 20223499) (lf 20223499)) (node (lf 62770895) (lf 17614231336996) (lf 62770895) (lf 62770895))) (node (node (lf 73355) (lf 17339227109406) (lf 73355) (lf 73355)) (node (lf 8470160935) (lf 14589766969374) (lf 8470160935) (lf 8470160935)) (node (lf 6128982939130169364) (lf 17620555857982) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 16271069753) (lf 6908804147998762) (lf 16271069753) (lf 16271069753))) (node (node (lf 14955031) (lf 39910424) (lf 14955031) (lf 14955031)) (node (lf 97855) (lf 8881878315614254) (lf 97855) (lf 97855)) (node (lf 25475669) (lf 9019861925654536) (lf 25475669) (lf 25475669)) (node (lf 206083) (lf 15967641958456) (lf 206083) (lf 206083))) (node (node (lf 15828877395078) (lf 28506630216) (lf 15828877395078) (lf 15828877395078)) (node (lf 34410429616) (lf 15346490689544) (lf 34410429616) (lf 34410429616)) (node (lf 8601235784829092) (lf 8390117441460238) (lf 8601235784829092) (lf 8601235784829092)) (lf 213321))) (node (node (node (lf 6836920372497540) (lf 42807320) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 25681546895) (lf 17337741799448) (lf 25681546895) (lf 25681546895)) (node (lf 11688645606021700) (lf 15971283161130) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 67492561) (lf 6485629070234662) (lf 67492561) (lf 67492561))) (node (node (lf 23529856647) (lf 14044993460278) (lf 23529856647) (lf 23529856647)) (node (lf 8668436978558118) (lf 13218583964712) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 126681) (lf 7328125834763272) (lf 126681) (lf 126681)) (node (lf 65918651) (lf 8316591358901290) (lf 65918651) (lf 65918651))) (node (node (lf 15482395) (lf 48788520) (lf 15482395) (lf 15482395)) (node (lf 8470158879) (lf 8879680902955066) (lf 8470158879) (lf 8470158879)) (node (lf 17622443339984) (lf 9020686559381512) (lf 17622443339984) (lf 17622443339984)) (node (lf 210207) (lf 13494536666172) (lf 210207) (lf 210207))) (node (node (lf 7661177353) (lf 30120394836) (lf 7661177353) (lf 7661177353)) (node (lf 7473132551373956) (lf 15346760698894) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 119401) (lf 15962810120212) (lf 119401) (lf 119401)) (lf 218453))) (node (node (node (lf 51718789) (lf 53560908) (lf 51718789) (lf 51718789)) (node (lf 50684591) (lf 8878440194268190) (lf 50684591) (lf 50684591)) (node (lf 8389164252632206) (lf 16246162642992) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 65923827) (lf 8175441015762982) (lf 65923827) (lf 65923827))) (node (node (lf 7400970914441363) (lf 17343530989632) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 10981929802813464) (lf 14183076237352) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 25473609) (lf 6485350165793800) (lf 25473609) (lf 25473609)) (node (lf 17626208790764) (lf 7331017421516848) (lf 17626208790764) (lf 17626208790764))) (node (node (lf 15281266963606) (lf 28499814446) (lf 15281266963606) (lf 15281266963606)) (node (lf 6768549873409182) (lf 14044574554176) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 120551) (lf 10189557213198) (lf 120551) (lf 120551)) (node (lf 203051) (lf 16798721298492) (lf 203051) (lf 203051))) (node (node (lf 16105366963338) (lf 7469964983286808) (lf 16105366963338) (lf 16105366963338)) (node (lf 102985) (lf 17620544847892) (lf 102985) (lf 102985)) (node (lf 65919723) (lf 11704338502692) (lf 65919723) (lf 65919723)) (lf 218465))) (node (node (node (lf 6977933276680327) (lf 83582) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 47008405) (lf 7472302250819614) (lf 47008405) (lf 47008405)) (node (lf 54893257) (lf 29985120316) (lf 54893257) (lf 54893257)) (node (lf 64349909) (lf 8319477040074790) (lf 64349909) (lf 64349909))) (node (node (lf 55913093) (lf 33874049144) (lf 55913093) (lf 55913093)) (node (lf 5660817894048289818) (lf 6556823522405422) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 42571) (lf 9018899852973064) (lf 42571) (lf 42571)) (node (lf 17347441249) (lf 8177091625394224) (lf 17347441249) (lf 17347441249))) (node (node (lf 84517) (lf 27429214266) (lf 84517) (lf 84517)) (node (lf 17070649) (lf 17344184776776) (lf 17070649) (lf 17070649)) (node (lf 30726757) (lf 8315625528123406) (lf 30726757) (lf 30726757)) (node (lf 212283) (lf 9023993147353156) (lf 212283) (lf 212283))) (node (node (lf 14911036971) (lf 8878439388961816) (lf 14911036971) (lf 14911036971)) (node (lf 31327621829) (lf 14527769911332) (lf 31327621829) (lf 31327621829)) (node (lf 66444005) (lf 9019315927932964) (lf 66444005) (lf 66444005)) (lf 197999)))) (node (node (node (node (lf 71301) (lf 212349) (lf 71301) (lf 71301)) (node (lf 25682075303) (lf 13764327936024) (lf 25682075303) (lf 25682075303)) (node (lf 53843595) (lf 14523476500522) (lf 53843595) (lf 53843595)) (node (lf 62773993) (lf 9020278000614436) (lf 62773993) (lf 62773993))) (node (node (lf 40705675) (lf 26886311976) (lf 40705675) (lf 40705675)) (node (lf 5588619561984085014) (lf 15414402269214) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 14872050501780) (lf 16247781644368) (lf 14872050501780) (lf 14872050501780)) (node (lf 6777925770117427256) (lf 8386547786739754) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 23360025) (lf 25005945886) (lf 23360025) (lf 23360025)) (node (lf 17062723131) (lf 17340695115822) (lf 17062723131) (lf 17062723131)) (node (lf 32815701) (lf 15961199507464) (lf 32815701) (lf 32815701)) (node (lf 222127) (lf 17616915691576) (lf 222127) (lf 222127))) (node (node (lf 7661178405) (lf 52493384) (lf 7661178405) (lf 7661178405)) (node (lf 102083) (lf 12112903299080) (lf 102083) (lf 102083)) (node (lf 27577895) (lf 11289874155540) (lf 27577895) (lf 27577895)) (lf 212301))) (node (node (node (lf 18092549) (lf 83496) (lf 18092549) (lf 18092549)) (node (lf 6697148857535630) (lf 12803044298782) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 54893253) (lf 16383600024618) (lf 54893253) (lf 54893253)) (node (lf 67490481) (lf 8596691411293222) (lf 67490481) (lf 67490481))) (node (node (lf 11978432910470) (lf 13426116558906) (lf 11978432910470) (lf 11978432910470)) (node (lf 8668436843023510) (lf 13768878748712) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 108183) (lf 5992631513925640) (lf 108183) (lf 108183)) (node (lf 17346914925) (lf 8317828309491754) (lf 17346914925) (lf 17346914925))) (node (node (lf 95899) (lf 54041640) (lf 95899) (lf 95899)) (node (lf 5733016363415923758) (lf 7895892866672698) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 17622443339984) (lf 8599298724896776) (lf 17622443339984) (lf 17622443339984)) (node (lf 199973) (lf 16793084132412) (lf 199973) (lf 199973))) (node (node (lf 14107828777) (lf 58781792) (lf 14107828777) (lf 14107828777)) (node (lf 101959) (lf 28357195790) (lf 101959) (lf 101959)) (node (lf 12674634408839240) (lf 5992772710976548) (lf 12674634408839240) (lf 12674634408839240)) (lf 214359))) (node (node (node (lf 10228231) (lf 55617571) (lf 10228231) (lf 10228231)) (node (lf 10774259678340642) (lf 7471615056047134) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 10892384841) (lf 16246163167282) (lf 10892384841) (lf 10892384841)) (node (lf 125557) (lf 13078997006374) (lf 125557) (lf 125557))) (node (node (lf 18969802318852) (lf 26894728264) (lf 18969802318852) (lf 18969802318852)) (node (lf 50688695) (lf 15420568410152) (lf 50688695) (lf 50688695)) (node (lf 23368217) (lf 8314937528044552) (lf 23368217) (lf 23368217)) (node (lf 34426185964) (lf 13080339183664) (lf 34426185964) (lf 34426185964))) (node (node (lf 17055257) (lf 45677614) (lf 17055257) (lf 17055257)) (node (lf 13219822918814) (lf 8880643780942912) (lf 13219822918814) (lf 13219822918814)) (node (lf 124651) (lf 11289068849166) (lf 124651) (lf 124651)) (node (lf 198961) (lf 17623895038012) (lf 198961) (lf 198961))) (node (node (lf 28598827) (lf 10878111464472) (lf 28598827) (lf 28598827)) (node (lf 14114132551) (lf 14523474927652) (lf 14114132551) (lf 14114132551)) (node (lf 62772939) (lf 8315216164049956) (lf 62772939) (lf 62772939)) (lf 202083))) (node (node (node (lf 9808654857) (lf 13424765463576) (lf 9808654857) (lf 9808654857)) (node (lf 64320165) (lf 7261745772531742) (lf 64320165) (lf 64320165)) (node (lf 108115) (lf 31730751548) (lf 108115) (lf 108115)) (node (lf 17350255036628) (lf 9023439365003302) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 14433815) (lf 39866392) (lf 14433815) (lf 14433815)) (node (lf 33738815147) (lf 12530331708462) (lf 33738815147) (lf 33738815147)) (node (lf 63003) (lf 7330462296989704) (lf 63003) (lf 63003)) (node (lf 17346916929) (lf 8390122004863024) (lf 17346916929) (lf 17346916929))) (node (node (lf 85543) (lf 33871689786) (lf 85543) (lf 85543)) (node (lf 17068593) (lf 15420844720206) (lf 17068593) (lf 17068593)) (node (lf 30722597) (lf 8316175283941390) (lf 30722597) (lf 30722597)) (node (lf 211265) (lf 8601235755161704) (lf 211265) (lf 211265))) (node (node (lf 8468059687) (lf 7190139271932952) (lf 8468059687) (lf 8468059687)) (node (lf 29180138121) (lf 16246159497252) (lf 29180138121) (lf 29180138121)) (node (lf 17349179197644) (lf 7331015810904100) (lf 17349179197644) (lf 17349179197644)) (lf 209263)))) (node (node (node (node (lf 71303) (lf 221565) (lf 71303) (lf 71303)) (node (lf 32128197295) (lf 8880500973279256) (lf 32128197295) (lf 32128197295)) (node (lf 105037) (lf 15349183967274) (lf 105037) (lf 105037)) (node (lf 62771921) (lf 9021514951204900) (lf 62771921) (lf 62771921))) (node (node (lf 105099) (lf 30107549736) (lf 105099) (lf 105099)) (node (lf 25684176535) (lf 13217510218792) (lf 25684176535) (lf 25684176535)) (node (lf 48729) (lf 16386969361516) (lf 48729) (lf 48729)) (node (lf 33356411) (lf 13491852310570) (lf 33356411) (lf 33356411))) (node (node (lf 29173822089) (lf 27690310686) (lf 29173822089) (lf 29173822089)) (node (lf 17062723119) (lf 13218600222774) (lf 17062723119) (lf 17062723119)) (node (lf 65119) (lf 17610473240584) (lf 65119) (lf 65119)) (node (lf 208137) (lf 9020693001832504) (lf 208137) (lf 208137))) (node (node (lf 6587436553) (lf 53538892) (lf 6587436553) (lf 6587436553)) (node (lf 5840188786643076100) (lf 28355622920) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64869095) (lf 11702191019028) (lf 64869095) (lf 64869095)) (lf 213327))) (node (node (node (lf 70277) (lf 51211318) (lf 70277) (lf 70277)) (node (lf 8386960926002318) (lf 21239451678) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 106063) (lf 17622161227818) (lf 106063) (lf 106063)) (node (lf 17624191848624) (lf 6908253855309862) (lf 17624191848624) (lf 17624191848624))) (node (node (lf 14179607584390) (lf 26221280314) (lf 14179607584390) (lf 14179607584390)) (node (lf 16257413687) (lf 14044563013672) (lf 16257413687) (lf 16257413687)) (node (lf 102039) (lf 6696318960945160) (lf 102039) (lf 102039)) (node (lf 6849983639570143324) (lf 8600952555753514) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 49100435) (lf 66123816) (lf 49100435) (lf 49100435)) (node (lf 25954186911) (lf 17342305202234) (lf 25954186911) (lf 25954186911)) (node (lf 58983) (lf 8600947992350728) (lf 58983) (lf 58983)) (node (lf 208165) (lf 16244131530812) (lf 208165) (lf 208165))) (node (node (lf 15490603) (lf 64632) (lf 15490603) (lf 15490603)) (node (lf 5876288089845695494) (lf 15972886433806) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 61197001) (lf 6696460157996068) (lf 61197001) (lf 61197001)) (lf 212315))) (node (node (node (lf 39654023) (lf 58769443) (lf 39654023) (lf 39654023)) (node (lf 48064147) (lf 7049677465744414) (lf 48064147) (lf 48064147)) (node (lf 23102650358860) (lf 15972897443896) (lf 23102650358860) (lf 23102650358860)) (node (lf 16808995413) (lf 16240104994854) (lf 16808995413) (lf 16808995413))) (node (node (lf 40184467) (lf 17345813477460) (lf 40184467) (lf 40184467)) (node (lf 25818393752) (lf 15421642156072) (lf 25818393752) (lf 25818393752)) (node (lf 56994457) (lf 6485625043702792) (lf 56994457) (lf 56994457)) (node (lf 6886012574028577854) (lf 16241447172144) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 18979) (lf 27428165686) (lf 18979) (lf 18979)) (node (lf 8740698673) (lf 15418965672000) (lf 8740698673) (lf 8740698673)) (node (lf 124579) (lf 6204150870201358) (lf 124579) (lf 124579)) (node (lf 202035) (lf 8319480261300286) (lf 202035) (lf 202035))) (node (node (lf 16015909) (lf 13214557425688) (lf 16015909) (lf 16015909)) (node (lf 11964549641) (lf 15349182394404) (lf 11964549641) (lf 11964549641)) (node (lf 8812479994762410) (lf 6486041118662692) (lf 8812479994762410) (lf 8812479994762410)) (lf 201065))) (node (node (node (lf 27017941639) (lf 15415080173592) (lf 27017941639) (lf 27017941639)) (node (lf 32797451428) (lf 8880226900676638) (lf 32797451428) (lf 32797451428)) (node (lf 108227) (lf 32804497468) (lf 108227) (lf 108227)) (node (lf 64874167) (lf 7330466860392490) (lf 64874167) (lf 64874167))) (node (node (lf 48050839) (lf 25809682456) (lf 48050839) (lf 48050839)) (node (lf 17205419664554) (lf 8879266975478830) (lf 17205419664554) (lf 17205419664554)) (node (lf 114331) (lf 12250336224264) (lf 114331) (lf 114331)) (node (lf 67500737) (lf 9023990462998576) (lf 67500737) (lf 67500737))) (node (node (lf 5299825683971458054) (lf 27699223616) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 5769115597764849712) (lf 17345794863188) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 61196997) (lf 14312731080718) (lf 61196997) (lf 61196997)) (lf 198981)) (node (node (lf 14914706987) (lf 6768201681630232) (lf 14914706987) (lf 14914706987)) (node (lf 7614145052117128) (lf 16797525927972) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 14925209135) (lf 9019865683750948) (lf 14925209135) (lf 14925209135)) (lf 200053)))) (node (node (node (node (lf 75403) (lf 215423) (lf 75403) (lf 75403)) (node (lf 32123999911) (lf 14588963235864) (lf 32123999911) (lf 32123999911)) (node (lf 14651005509) (lf 15349989276714) (lf 14651005509) (lf 14651005509)) (node (lf 62759601) (lf 8601226628356132) (lf 62759601) (lf 62759601))) (node (node (lf 10615537167) (lf 13426113413166) (lf 10615537167) (lf 10615537167)) (node (lf 25683650215) (lf 23385365544) (lf 25683650215) (lf 25683650215)) (node (lf 6165082517612825622) (lf 17623919951980) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 66451187) (lf 16378081343530) (lf 66451187) (lf 66451187))) (node (node (lf 7612489329617032) (lf 33864349726) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 17062196791) (lf 15417623494710) (lf 17062196791) (lf 17062196791)) (node (lf 114335) (lf 7331836686534664) (lf 114335) (lf 114335)) (node (lf 206101) (lf 9023166903013432) (lf 206101) (lf 206101))) (node (node (lf 14103629321) (lf 30118821966) (lf 14103629321) (lf 14103629321)) (node (lf 30789702341) (lf 16385201724424) (lf 30789702341) (lf 30789702341)) (node (lf 62770855) (lf 6697145205284884) (lf 62770855) (lf 62770855)) (lf 211285))) (node (node (node (lf 76421) (lf 50415168) (lf 76421) (lf 76421)) (node (lf 17064495) (lf 7048852832017438) (lf 17064495) (lf 17064495)) (node (lf 6020121941324106766) (lf 15349990849584) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17623922352304) (lf 9019316196368422) (lf 17623922352304) (lf 17623922352304))) (node (node (lf 40708755) (lf 15418975371328) (lf 40708755) (lf 40708755)) (node (lf 8739115545) (lf 25801293864) (lf 8739115545) (lf 8739115545)) (node (lf 25473621) (lf 8314800089090056) (lf 25473621) (lf 25473621)) (node (lf 6849983638762731580) (lf 8601364872617002) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 81439) (lf 25815449646) (lf 81439) (lf 81439)) (node (lf 25684700847) (lf 13769696645184) (lf 25684700847) (lf 25684700847)) (node (lf 120549) (lf 9023435338471432) (lf 120549) (lf 120549)) (node (lf 204071) (lf 16383181627452) (lf 204071) (lf 204071))) (node (node (lf 31590276779) (lf 6555171302161432) (lf 31590276779) (lf 31590276779)) (node (lf 60661447) (lf 17622153887758) (lf 60661447) (lf 60661447)) (node (lf 28628523) (lf 8385310030842916) (lf 28628523) (lf 28628523)) (lf 211297))) (node (node (node (lf 43851399) (lf 83576) (lf 43851399) (lf 43851399)) (node (lf 8527424342803602) (lf 8879264827995166) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 30253883081) (lf 17622164897848) (lf 30253883081) (lf 30253883081)) (node (lf 13097123365570644) (lf 8316590822030374) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 55915157) (lf 17347405463587) (lf 55915157) (lf 55915157)) (node (lf 8471737883) (lf 30097850408) (lf 8471737883) (lf 8471737883)) (node (lf 48733) (lf 7330049980126216) (lf 48733) (lf 48733)) (node (lf 131713) (lf 6909217270168624) (lf 131713) (lf 131713))) (node (node (lf 84643) (lf 33870641206) (lf 84643) (lf 84643)) (node (lf 17331158585) (lf 7895344989902920) (lf 17331158585) (lf 17331158585)) (node (lf 28627557) (lf 8315213211259918) (lf 28627557) (lf 28627557)) (node (lf 210231) (lf 9023442586228798) (lf 210231) (lf 210231))) (node (node (lf 89647) (lf 20432572440) (lf 89647) (lf 89647)) (node (lf 5911824443228325896) (lf 29973575716) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 12815647313021004) (lf 8174890991509540) (lf 12815647313021004) (lf 12815647313021004)) (lf 209257))) (node (node (node (lf 26879528068) (lf 26212367384) (lf 26879528068) (lf 26879528068)) (node (lf 93751) (lf 14040012724254) (lf 93751) (lf 93751)) (node (lf 15725791765) (lf 34393341500) (lf 15725791765) (lf 15725791765)) (node (lf 17345867369) (lf 8597104265027626) (lf 17345867369) (lf 17345867369))) (node (node (lf 48053911) (lf 28494047256) (lf 48053911) (lf 48053911)) (node (lf 17070651) (lf 8879679292342318) (lf 17070651) (lf 17070651)) (node (lf 128715) (lf 7331012052807688) (lf 128715) (lf 128715)) (node (lf 197891) (lf 8175854943239218) (lf 197891) (lf 197891))) (node (node (lf 31050256007) (lf 33873262656) (lf 31050256007) (lf 31050256007)) (node (lf 34544644785) (lf 33855961208) (lf 34544644785) (lf 34544644785)) (node (lf 62245541) (lf 16786641680398) (lf 62245541) (lf 62245541)) (lf 206149)) (node (node (lf 14910508559) (lf 7894101596861464) (lf 14910508559) (lf 14910508559)) (node (lf 8177645701662856) (lf 15348109172774) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 12886153764576302) (lf 15964957603876) (lf 12886153764576302) (lf 12886153764576302)) (lf 213369))))) (node (node (node (node (node (lf 34323) (lf 199555) (lf 34323) (lf 34323)) (node (lf 25682075307) (lf 13214573690904) (lf 25682075307) (lf 25682075307)) (node (lf 28089931) (lf 15972892725286) (lf 28089931) (lf 28089931)) (node (lf 62770863) (lf 6909215659555876) (lf 62770863) (lf 62770863))) (node (node (lf 79499) (lf 17343522076702) (lf 79499) (lf 79499)) (node (lf 8470154775) (lf 14589768542238) (lf 8470154775) (lf 8470154775)) (node (lf 32940337861) (lf 17622166470718) (lf 32940337861) (lf 32940337861)) (node (lf 17345860185) (lf 7331016616210474) (lf 17345860185) (lf 17345860185))) (node (node (lf 6564361) (lf 41439262) (lf 6564361) (lf 6564361)) (node (lf 8740697655) (lf 15416549752878) (lf 8740697655) (lf 8740697655)) (node (lf 25475661) (lf 13074970474504) (lf 25475661) (lf 25475661)) (node (lf 207763) (lf 16242520913976) (lf 207763) (lf 207763))) (node (node (lf 15829951136902) (lf 30117249096) (lf 15829951136902) (lf 15829951136902)) (node (lf 34410426544) (lf 15346759126024) (lf 34410426544) (lf 34410426544)) (node (lf 118375) (lf 9023436143777806) (lf 118375) (lf 118375)) (lf 214345))) (node (node (node (lf 68101) (lf 51195928) (lf 68101) (lf 68101)) (node (lf 32128196263) (lf 17337742325784) (lf 32128196263) (lf 32128196263)) (node (lf 54893259) (lf 15972893773866) (lf 54893259) (lf 54893259)) (node (lf 67492529) (lf 11704606938150) (lf 67492529) (lf 67492529))) (node (node (lf 27824823943) (lf 15417633194038) (lf 27824823943) (lf 27824823943)) (node (lf 8668436978558102) (lf 14592978742312) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 111255) (lf 10188751906824) (lf 111255) (lf 111255)) (node (lf 17351060346042) (lf 8598066337709098) (lf 17351060346042) (lf 17351060346042))) (node (node (lf 81563) (lf 50364456) (lf 81563) (lf 81563)) (node (lf 17062194735) (lf 13219137093690) (lf 17062194735) (lf 17062194735)) (node (lf 30257295568) (lf 8177086256685064) (lf 30257295568) (lf 30257295568)) (node (lf 215327) (lf 15968447265852) (lf 215327) (lf 215327))) (node (node (lf 14107824677) (lf 55636052) (lf 14107824677) (lf 14107824677)) (node (lf 8036082504795268) (lf 14522663851022) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 16267923017) (lf 16237689075732) (lf 16267923017) (lf 16267923017)) (lf 221525))) (node (node (node (lf 51726981) (lf 53577292) (lf 51726981) (lf 51726981)) (node (lf 50422446) (lf 11978428406814) (lf 50422446) (lf 50422446)) (node (lf 8389164252630158) (lf 16247773255728) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 64349875) (lf 8316178505166886) (lf 64349875) (lf 64349875))) (node (node (lf 76309) (lf 25812597824) (lf 76309) (lf 76309)) (node (lf 10985779033828392) (lf 15420031537192) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 31769177) (lf 11425702497288) (lf 31769177) (lf 31769177)) (node (lf 34426189044) (lf 8175442357940272) (lf 34426189044) (lf 34426189044))) (node (node (lf 15281266963598) (lf 30110433326) (lf 15281266963598) (lf 15281266963598)) (node (lf 13219823971502) (lf 14044576127040) (lf 13219823971502) (lf 13219823971502)) (node (lf 124647) (lf 5851894829828110) (lf 124647) (lf 124647)) (node (lf 204075) (lf 17623358165052) (lf 204075) (lf 204075))) (node (node (lf 8245948290253962) (lf 7892177451498520) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 10890808901) (lf 15346766466084) (lf 10890808901) (lf 10890808901)) (node (lf 62248651) (lf 6696735035905060) (lf 62248651) (lf 62248651)) (lf 220075))) (node (node (node (lf 70153) (lf 99966) (lf 70153) (lf 70153)) (node (lf 64317093) (lf 13215377424414) (lf 64317093) (lf 64317093)) (node (lf 59089613) (lf 31193878588) (lf 59089613) (lf 59089613)) (node (lf 66448101) (lf 8389845784776742) (lf 66448101) (lf 66448101))) (node (node (lf 109205) (lf 51182712) (lf 109205) (lf 109205)) (node (lf 25684698795) (lf 6767929756511278) (lf 25684698795) (lf 25684698795)) (node (lf 63059) (lf 6486037360566280) (lf 63059) (lf 63059)) (node (lf 17347441217) (lf 8317829114798128) (lf 17347441217) (lf 17347441217))) (node (node (lf 10766853) (lf 28502960186) (lf 10766853) (lf 10766853)) (node (lf 17331157561) (lf 15420574711884) (lf 17331157561) (lf 17331157561)) (node (lf 28625477) (lf 8597100506931214) (lf 28625477) (lf 28625477)) (node (lf 220475) (lf 9023170124238928) (lf 220475) (lf 220475))) (node (node (lf 6589009423) (lf 11977623100440) (lf 6589009423) (lf 6589009423)) (node (lf 29178038921) (lf 15352403632164) (lf 29178038921) (lf 29178038921)) (node (lf 62245581) (lf 12254094320676) (lf 62245581) (lf 62245581)) (lf 201071)))) (node (node (node (node (lf 75397) (lf 213919) (lf 75397) (lf 75397)) (node (lf 23802498703) (lf 13764329508888) (lf 23802498703) (lf 23802498703)) (node (lf 61710027) (lf 15348110221354) (lf 61710027) (lf 61710027)) (node (lf 67493613) (lf 9020690317477924) (lf 67493613) (lf 67493613))) (node (node (lf 44899979) (lf 26894700584) (lf 44899979) (lf 44899979)) (node (lf 25684176563) (lf 17338547105822) (lf 25684176563) (lf 25684176563)) (node (lf 16796599297172) (lf 16248990390376) (lf 16796599297172) (lf 16796599297172)) (node (lf 6777679273082794040) (lf 8597654020845610) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 5047131659050690568) (lf 25811255326) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8740695583) (lf 6768205708162102) (lf 8740695583) (lf 8740695583)) (node (lf 32815693) (lf 16236078462984) (lf 32815693) (lf 32815693)) (node (lf 198921) (lf 7331430812122168) (lf 198921) (lf 198921))) (node (node (lf 5513169417) (lf 27702369356) (lf 5513169417) (lf 5513169417)) (node (lf 104131) (lf 15348101308424) (lf 104131) (lf 104131)) (node (lf 29150759) (lf 9018489146722324) (lf 29150759) (lf 29150759)) (lf 215373))) (node (node (node (lf 9710085) (lf 99880) (lf 9710085) (lf 9710085)) (node (lf 8386960926004390) (lf 13215362732062) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 62235341) (lf 16385210637354) (lf 62235341) (lf 62235341)) (node (lf 61186737) (lf 9018903879504934) (lf 61186737) (lf 61186737))) (node (node (lf 14177456166022) (lf 13770116599866) (lf 14177456166022) (lf 14177456166022)) (node (lf 94777) (lf 15418152481832) (lf 94777) (lf 94777)) (node (lf 114375) (lf 6203737748031496) (lf 114375) (lf 114375)) (node (lf 17346914877) (lf 9021515756511274) (lf 17346914877) (lf 17346914877))) (node (node (lf 41760403) (lf 55617576) (lf 41760403) (lf 41760403)) (node (lf 5733016363415919646) (lf 15418158792762) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 52837) (lf 9021511193108488) (lf 52837) (lf 52837)) (node (lf 202021) (lf 17617720998972) (lf 202021) (lf 202021))) (node (node (lf 14105727497) (lf 33881651296) (lf 14105727497) (lf 14105727497)) (node (lf 20746823) (lf 29967808526) (lf 20746823) (lf 20746823)) (node (lf 12674634408839208) (lf 6203878945082404) (lf 12674634408839208) (lf 12674634408839208)) (lf 217431))) (node (node (node (lf 10231303) (lf 55658068) (lf 10231303) (lf 10231303)) (node (lf 10774259140674578) (lf 7893827524258846) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 13040393805) (lf 17622163324978) (lf 13040393805) (lf 13040393805)) (node (lf 16808995443) (lf 13491315439654) (lf 16808995443) (lf 16808995443))) (node (node (lf 9716662359303172) (lf 17344739735628) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 48590489) (lf 27411912744) (lf 48590489) (lf 48590489)) (node (lf 31765017) (lf 8385306272746504) (lf 31765017) (lf 31765017)) (node (lf 17347440239) (lf 13492657616944) (lf 17347440239) (lf 17347440239))) (node (node (lf 25443865) (lf 25012237366) (lf 25443865) (lf 25443865)) (node (lf 13150432353438) (lf 14182015081536) (lf 13150432353438) (lf 13150432353438)) (node (lf 120515) (lf 8314800894396430) (lf 120515) (lf 120515)) (node (lf 203057) (lf 17624163474492) (lf 203057) (lf 203057))) (node (node (lf 16012837) (lf 11977602125848) (lf 16012837) (lf 16012837)) (node (lf 14112034313) (lf 15348108648484) (lf 14112034313) (lf 14112034313)) (node (lf 62772907) (lf 8596691142857764) (lf 62772907) (lf 62772907)) (lf 207203))) (node (node (node (lf 9291426234108932) (lf 13425302336536) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 64320149) (lf 7472852006637598) (lf 64320149) (lf 64320149)) (node (lf 43603) (lf 31703744060) (lf 43603) (lf 43603)) (node (lf 33354359) (lf 6486041923969066) (lf 33354359) (lf 33354359))) (node (node (lf 40185491) (lf 23393754136) (lf 40185491) (lf 40185491)) (node (lf 25145726619) (lf 6768204634420270) (lf 25145726619) (lf 25145726619)) (node (lf 6237280849675981850) (lf 8174887233413128) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17346904641) (lf 8601228238968880) (lf 17346904641) (lf 17346904641))) (node (node (lf 7394316839) (lf 48823354) (lf 7394316839) (lf 7394316839)) (node (lf 17331155505) (lf 17344989556814) (lf 17331155505) (lf 17331155505)) (node (lf 26511909) (lf 9019862730960910) (lf 26511909) (lf 26511909)) (node (lf 215361) (lf 9023448223373416) (lf 215361) (lf 215361))) (node (node (lf 6319525391) (lf 7471614250740760) (lf 6319525391) (lf 6319525391)) (node (lf 31327621769) (lf 16247770109988) (lf 31327621769) (lf 31327621769)) (node (lf 122479) (lf 8175440747327524) (lf 122479) (lf 122479)) (lf 218023)))) (node (node (node (node (lf 75399) (lf 210303) (lf 75399) (lf 75399)) (node (lf 32124526223) (lf 7895475986406424) (lf 32124526223) (lf 32124526223)) (node (lf 10891859525) (lf 28364535850) (lf 10891859525) (lf 10891859525)) (node (lf 62771889) (lf 8319476771639332) (lf 62771889) (lf 62771889))) (node (node (lf 105093) (lf 42790952) (lf 105093) (lf 105093)) (node (lf 33201943223) (lf 13767268129832) (lf 33201943223) (lf 33201943223)) (node (lf 45639) (lf 16799283079276) (lf 45639) (lf 45639)) (node (lf 32831091) (lf 14316489177130) (lf 32831091) (lf 32831091))) (node (node (lf 12664958429320) (lf 28495620126) (lf 12664958429320) (lf 12664958429320)) (node (lf 17062723103) (lf 13768356040758) (lf 17062723103) (lf 17062723103)) (node (lf 48671) (lf 7331424369671176) (lf 48671) (lf 48671)) (node (lf 206095) (lf 8317830188539960) (lf 206095) (lf 206095))) (node (node (lf 14105727527) (lf 33876408396) (lf 14105727527) (lf 14105727527)) (node (lf 5840189336398889988) (lf 29966235656) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61198023) (lf 6696732888421396) (lf 61198023) (lf 61198023)) (lf 215375))) (node (node (node (lf 39129733) (lf 48842298) (lf 39129733) (lf 39129733)) (node (lf 8386960790473870) (lf 6415534129699870) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 10892381711) (lf 15349185540144) (lf 10892381711) (lf 10892381711)) (node (lf 16386971771056) (lf 7330466323521574) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 75283) (lf 13770118172736) (lf 75283) (lf 75283)) (node (lf 7664849433) (lf 14182002491432) (lf 7664849433) (lf 7664849433)) (node (lf 126615) (lf 6907425195051016) (lf 126615) (lf 126615)) (node (lf 6849983639570143292) (lf 9023165023965226) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 49100427) (lf 64552) (lf 49100427) (lf 49100427)) (node (lf 25954184879) (lf 17342305728570) (lf 25954184879) (lf 25954184879)) (node (lf 58987) (lf 9023160460562440) (lf 58987) (lf 58987)) (node (lf 197927) (lf 17618526308412) (lf 197927) (lf 197927))) (node (node (lf 28071435) (lf 66124924) (lf 28071435) (lf 28071435)) (node (lf 54366919) (lf 16246153730062) (lf 54366919) (lf 54366919)) (node (lf 31333140680) (lf 7329778860313636) (lf 31333140680) (lf 31333140680)) (lf 215387))) (node (node (node (lf 43848327) (lf 58803808) (lf 43848327) (lf 43848327)) (node (lf 63794867) (lf 7190414955148318) (lf 63794867) (lf 63794867)) (node (lf 28105874121) (lf 16246164740152) (lf 28105874121) (lf 28105874121)) (node (lf 16271067733) (lf 16377544472614) (lf 16271067733) (lf 16271067733))) (node (node (lf 76435) (lf 28496952404) (lf 76435) (lf 76435)) (node (lf 95803) (lf 28485658664) (lf 95803) (lf 95803)) (node (lf 59093705) (lf 11700580406280) (lf 59093705) (lf 59093705)) (node (lf 6886012574026480702) (lf 16378886649904) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 20003) (lf 28501911606) (lf 20003) (lf 20003)) (node (lf 17071677) (lf 17343110508608) (lf 17071677) (lf 17071677)) (node (lf 100003) (lf 6485625849009166) (lf 100003) (lf 100003)) (node (lf 205107) (lf 9023167708319806) (lf 205107) (lf 205107))) (node (node (lf 28598821) (lf 14039194292248) (lf 28598821) (lf 28598821)) (node (lf 14112033289) (lf 22033496100) (lf 14112033289) (lf 14112033289)) (node (lf 121453) (lf 12116655366180) (lf 121453) (lf 121453)) (lf 202089))) (node (node (node (lf 27017941637) (lf 15419375140888) (lf 27017941637) (lf 27017941637)) (node (lf 32797451412) (lf 13765134815262) (lf 32797451412) (lf 32797451412)) (node (lf 124627) (lf 32807643196) (lf 124627) (lf 124627)) (node (lf 64868023) (lf 8174891796815914) (lf 64868023) (lf 64868023))) (node (node (lf 41758355) (lf 26883428376) (lf 41758355) (lf 41758355)) (node (lf 17205419664538) (lf 12805209617454) (lf 17205419664538) (lf 17205419664538)) (node (lf 108235) (lf 7330599735944200) (lf 108235) (lf 108235)) (node (lf 34560393921) (lf 12668290232370) (lf 34560393921) (lf 34560393921))) (node (node (lf 5299825684776764422) (lf 28504533056) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 25954185905) (lf 17347405475936) (lf 25954185905) (lf 25954185905)) (node (lf 61196965) (lf 15962004813838) (lf 61196965) (lf 61196965)) (lf 200005)) (node (node (lf 14910510607) (lf 7049676660438040) (lf 14910510607) (lf 14910510607)) (node (lf 8177095005538440) (lf 17620549042212) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 17074789935) (lf 13078728570916) (lf 17074789935) (lf 17074789935)) (lf 207221)))) (node (node (node (node (lf 83595) (lf 217471) (lf 83595) (lf 83595)) (node (lf 25681548943) (lf 15413595389976) (lf 25681548943) (lf 25681548943)) (node (lf 5984586550283113540) (lf 14526160865322) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 67492585) (lf 9023439096567844) (lf 67492585) (lf 67492585))) (node (node (lf 9502945590383622) (lf 15416559452206) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 33201942195) (lf 17340694551592) (lf 33201942195) (lf 33201942195)) (node (lf 111315) (lf 17624990548084) (lf 111315) (lf 111315)) (node (lf 66451179) (lf 16790399776810) (lf 66451179) (lf 66451179))) (node (node (lf 14868143221896) (lf 41483294) (lf 14868143221896) (lf 14868143221896)) (node (lf 8471207455) (lf 17341768857654) (lf 8471207455) (lf 8471207455)) (node (lf 115297) (lf 8176261622958088) (lf 115297) (lf 115297)) (node (lf 211225) (lf 8390123078604856) (lf 211225) (lf 211225))) (node (node (lf 7663276581) (lf 54063182) (lf 7663276581) (lf 7663276581)) (node (lf 28641168005) (lf 17622152314888) (lf 28641168005) (lf 28641168005)) (node (lf 64868007) (lf 12664263700500) (lf 64868007) (lf 64868007)) (lf 212309))) (node (node (node (lf 84613) (lf 50366016) (lf 84613) (lf 84613)) (node (lf 8737021481) (lf 7471065300229150) (lf 8737021481) (lf 8737021481)) (node (lf 32132931215) (lf 15350796159024) (lf 32132931215) (lf 32132931215)) (node (lf 30729779) (lf 12254362756134) (lf 30729779) (lf 30729779))) (node (node (lf 47000211) (lf 15419385626688) (lf 47000211) (lf 47000211)) (node (lf 16257413673) (lf 17343110479912) (lf 16257413673) (lf 16257413673)) (node (lf 23374409) (lf 8385168833792008) (lf 23374409) (lf 23374409)) (node (lf 34560407285) (lf 9023989657692202) (lf 34560407285) (lf 34560407285))) (node (node (lf 16530959) (lf 26889195566) (lf 16530959) (lf 16530959)) (node (lf 25684700831) (lf 8880231464079424) (lf 25684700831) (lf 25684700831)) (node (lf 124645) (lf 9023985094289416) (lf 124645) (lf 124645)) (node (lf 207143) (lf 17620136927292) (lf 207143) (lf 207143))) (node (node (lf 12805221467274) (lf 6766277536267288) (lf 12805221467274) (lf 12805221467274)) (node (lf 54365831) (lf 14522665423892) (lf 54365831) (lf 54365831)) (node (lf 29152811) (lf 9018628733160484) (lf 29152811) (lf 29152811)) (lf 213345))) (node (node (node (lf 52240007) (lf 99960) (lf 52240007) (lf 52240007)) (node (lf 48588453) (lf 12803062133790) (lf 48588453) (lf 48588453)) (node (lf 54894281) (lf 29980392508) (lf 54894281) (lf 54894281)) (node (lf 13097123769010260) (lf 9020278269049894) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 40184453) (lf 17347405463619) (lf 40184453) (lf 40184453)) (node (lf 8202774059) (lf 33855434792) (lf 8202774059) (lf 8202774059)) (node (lf 47699) (lf 8174474916549640) (lf 47699) (lf 47699)) (node (lf 17347443321) (lf 8316592164207664) (lf 17347443321) (lf 17347443321))) (node (node (lf 85667) (lf 47774774) (lf 85667) (lf 85667)) (node (lf 17071665) (lf 14045648296008) (lf 17071665) (lf 17071665)) (node (lf 30724709) (lf 8596688190067726) (lf 30724709) (lf 30724709)) (node (lf 214327) (lf 8600956045414468) (lf 214327) (lf 214327))) (node (node (lf 6589011495) (lf 20434145304) (lf 6589011495) (lf 6589011495)) (node (lf 5912387943877872648) (lf 14525353983012) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 66444011) (lf 8315628480913444) (lf 66444011) (lf 66444011)) (lf 212331))) (node (node (node (lf 26883461766) (lf 21918928926) (lf 26883461766) (lf 26883461766)) (node (lf 8470687283) (lf 7895476791712798) (lf 8470687283) (lf 8470687283)) (node (lf 6128983214411523140) (lf 34418262076) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 16271594041) (lf 9019316733239338) (lf 16271594041) (lf 16271594041))) (node (node (lf 48049799) (lf 30104666136) (lf 48049799) (lf 48049799)) (node (lf 16794286651) (lf 13217526480942) (lf 16794286651) (lf 16794286651)) (node (lf 104091) (lf 8175436989231112) (lf 104091) (lf 104091)) (node (lf 199555) (lf 13081412925496) (lf 199555) (lf 199555))) (node (node (lf 31052353159) (lf 50396224) (lf 31052353159) (lf 31052353159)) (node (lf 25953923248) (lf 28364553770) (lf 25953923248) (lf 25953923248)) (node (lf 64342725) (lf 17611278546958) (lf 64342725) (lf 64342725)) (lf 209221)) (node (node (lf 14914706959) (lf 12802256827416) (lf 14914706959) (lf 14914706959)) (node (lf 104011) (lf 15349182918694) (lf 104011) (lf 104011)) (node (lf 12886153763527726) (lf 16239836559396) (lf 12886153763527726) (lf 12886153763527726)) (lf 214393))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e899ee6978fa267b87566968c7e12799722b683ba0aa84fe66e800666484221078e3a695994a04183723a28ff23aa8f9a128800e1fe8a71001c4fe66e8fa267b87566968c7e12799726769a2e0ee82aa142849a3ab8fd639e8e8e694994a10b9a562df8b1e0015a53041809e7e8837113fcfa267b87566968c7e12799726769a2e0ee82aa104840a105994a6649a56142809e2c7849a13f82ed1d5c49e65c87562b48ac66948c466934e3b102842238e99b91fecb126938c460e89a511d5c7561fe9a51697c5b268547fb1279a5e65c47571d58c4669387fa68542d30aa82d139dce763688ff23f48bf11fed9da68b8fa267b849e65c82aa0e799ba104840a6529992027850a0c887fa7e982d1001c2ee0018371676da166769faa66e59db12799721038ec33b099d97efc07a0125fb32cc9fb17eec1222815f730449f713ebc2c63eb5fb700581317ecc0ba0c45faf1078b3238159fb04799f97eac49e0e799717e8ca660bb4fa312799723e89a52697c3b66854efb3dd8ef967ec4120e14fa30b19fa22e48fa204483853e8d9fa68585ce3e8840a1059a5e6645fa73808e55697da5668b849e65c8c46313848a6939a5e0c886b236895817e8c49e65c99ba0e79a157e7c4c209d5f9b2158a057e5c3226645f7b36896b57c7c8522815a3b3688bf167ec2c61279972685839e0ed99ba69499530448b920e24fef1c488fa1cb4fe70b18a8a2a6831200b84b93ebc02a00e83122a384b91d5caf2127997201380660179a3a654871624487553e8d9da12799723b0c3aa6854ea326989713a1c0c60c34e470229f1d09bcff23eb426b09b826a0124e3b2df9a5538ccba22814a6f29b8485386c7161d5c8621d54acb1c48ad623e8731127c2ba2b2849e6768afa69483b26854e0f4038ea132ece1a39141a332e81a23838fed02fc0be25c4e171c58755381c0ba0c24e034038e6d37ece0639d4cbf29c8e163e84cb72e28b8e2814a6f39b900e3a645934048e85127ca6e1649a2e10682ba2b2849e6548b026968a6e7da8aee1fb8e3a38c99fa6938d0a2ad8a767bb99ba3b09a3a01887120ae83060c2809202e994a0418e023f99a2e14e99ee05c8c7e0048cb632f8df9380c4fa12799522c09a5a29b9f6a2bb87ee38e8e3267e9a4e3428ab63b0859268b853a3805eef0ae840a3fa82d629d8a7a7de4ec30ae82b20ad99ba67b840a3fa82d629d8a7a0c184a63b04feb005801a0c28a8a0e14fe716d9a153b0c40a0e045931279f6a68e9f8a6968e3267e82ba01f82d62bb8afa6939a523429f9a1649a15380d9ee31f9f9632d8ea232fd00e3f9459365488fa2b599fa1a98d6632f8fea3808ec27bb85917e6cafa6948a7629b82ba13e830610299ba0e99a157e5c1721255f9309685ed7e3c2ba0b54a6f29b9a5a7e2cb023a9c2ba2b24a6f66482ba29b8ea66934a6f6858a6e3598d5e6948c4e6974a6f38c99fa3428abe0cd8b1a29b8b5d7e1c7160238b061d34e3b23d88fa68e8cb31c5808e2c1875129bce3267e8d0a2af849e6548faa3808fc23fa8cbe32c88f623e8a6e68e87160238b061d5882a2188bba6944dff39b8dfe3e98b5d383ce0e38e5f830ae8ea72bb8acb01f82d5127c2ba021849e6948afa0b544ff39c90123a9449f0218e3267e82ba13284e268599ee6968d660ad8c7e2b282d629d8a7a2bb9a4e3428cb23f98dfe39b8ea2127999213f849a16b85be66e81120e244ff13e84fe0c1841a68b449f0ad8336140849d7dfc9aa08f449f1fe800a1275f7b0c2802a0e15f7725385557dbc9a62474ef33fc8ef138cc2ba7da9a3a7db801a013808665484be13699ee6969a160ad817231f88fa0688e3237f8ea212885ae16f85b266e9a2e7dcc40e0df5f6f7da9a3a0ae82d613584be1368a7a2ad8afa65499ee6969a16694817223e82b631f8d6632e8fe637f8ea212885ae16f85b266e9a2e10383817dac2ba0238b060b54e5f3fc8e5d7d9cba604983897d8ce063e68a717d7cb9e0e15f5b2688a4d393c2b202783de0b94e4b40c8e4905ac93a39390023d64167059802a05a53a315f856a16093a14f4c57216193d17d5c09a2c682e57d4d1ee4b8829a4885f4f250893e0959f4b0498a057d1df466828d026815f473448d0a69f5f433028ab17cfc11e2e4838d3c4cfde3c45f3b0cb831665d5f3728c88b220488857ccc24e0a15f2f2e883857cac5f67c9cd4a3518ab17c8c26201247fb2c682e91fbc7fa25187ed7c7c7162448afe1d55f1b2e68b962815f1709482560125f1326d823d7c3cf7e7c2d01e3cf5f0720088417c0cd423655eff20488657bed98667383366775ef72e7838d17ace523e39041090c37e0e1825a2e88ba6281422f090894e08b45e717a8a0217955132c48b7e2fd4bd711483112f1cbc62f58ab1533c2660a2543f267857634654074bd935a4e4c2a248d49bb26e94ce5a8829e50149bb4e495120a6943d24ac8de24a89ba2415ef309382894e4c2a60a893917bbd95208499f97bac10e0458a05) (ReplayFast.packedGroup 6 0x21e50132828dd632a8a467c38905403c9267e184f5400df0a2404fff3828f693fccd3636a476b1da8f693facaea1d34fe320088753f7c4a61514fdb02c89713f5cbae35a4fcb07c80493f0c83e21d8f263c54fbf2e19f41090c2c20904fbb339a0793e7cb1268e4f9715f93d13e3c32a7ce4ee70ce9f552f5c2c23fa449b0af8bd50adc2b612644a30ad84a1125c2b612542e70ab82e50bbc2ae0bb42e30ab82e10dcc2b20dc472b1c487291cbc7121cb47331c48731242c8de242487b2898879241c8de24148ff23788fd291ca222914dab28a8da90a0ca2e0a04daf28a8dad369ca2a3694db728a8db521dca2621d4ecf3b98ecd3d8cf8e3d84f033e38f01388cff23884f674048f653bbd0123bb4e5b4048e593e4d0123f04f233f78f213d5d0023d54f774008ffd320d01e3204b834078b813d6d01e3d64f1b4078f193d7d0323d74ed73b58fd93dcced63ee4eff3b58efd1dacf761da4f373dd8f3538bcf7638b4e273dd8e253b4cfd63b44ec73f58ec538dcfd638d4a734038a713dbd00e3f24c833f88c812e0cfbe2e04a733e48a713dacf9e29c4f673e58a71277cf6e2774f633dc89dd3d7cf662774f5b3da89dd24ecf5e24e4f573d689393c0cf6224e4e133d589391dacf021da4013384801183fcb1a0bac2ae0ba4737269873583ec24e078828936cca2a36c543f338943d098ca3a0984e6f2398e6d801ca328014acb0188ac97ecc2be7ec59fb0b099f9381c2be3814aa30b08aa17ccca3a7cc5f3f0b09f3d7cbc2c27cb5ef70b09ef51d1c7161d147531c58751325c8ee325418b23c81890c3c2be0c343130af83110dfc2c20df4a5728c8a55293ca32293430b0af83090c1c2be0c143030af8301249c8e6249491b2398919248c8e624848271c788251d2c7161d2474f1c5874d221ca362214a5b28c8a591e1c71a1e1438f0b0838d0e0c2c20e0438b0b083890e1c2c20e1488b28d8889220ca36220488f28d888d224ca362245973127997112ec2c612e429328e82910a1ca3a0a1428b28e8289231c9ae23159530b099517ebc2be7eb5f670b09f6583dca3226b88d229360f309381fa1a1829728e82957bcca3a7bc428f28e828d83be02234660eb01a80f1833ca1234a8cde833491f23981ce24760e72f28cce36660e325b8235409c33a6d948c728c88c53d2cf4a40960df1d79f061ee8f0b3c28f19231c8c629360cf2638dd683360db15c8ce234660d71528d71834c8b221960cf4068d71832c59e81960c706382353abceae1ba60c32d58d2182fcd3e34e8ab182eca023654f0f4008f0d82ccbca82c60b71a185a982ccbbe2ac4a5328c8de629460af3488ff640bd03228a902e36a500734d8a2a18e8ce636a4ecb4018ec982ac572829cce234860a32328c65824c9aa8244f073c98f05240c8de240599f28e999d827ca32294609b1d787bd825c2ba13a42d713a82d613b4e0b0048f7638260933348101823c36266042d702182d5822c96a08c4f4b3e38f49821ca32667c9b2294597f699997e0c8999d3c9d0323c960833509fd17f2c2c27f2607f3798a4981ec64e81c4737239873538ec8e638e60773338d953a2ca3a3a254cf28e94cd040c8e60405efb71c83627be60730b7851981bd03e3a5cfde3a5501b346854b1529019812e04a3465fbf06b9fbd81acdea1228701806c8e6073a019152d01e3fe4547151896e152606706e81ea818c9aa08d605f2378caa241491f334891d664ca3a664605b26ca05707a859e7fd605321f8165813c4a616784ed812df0a3fe60473378ea97dbc8e67db60434078ec980fc8de1c988fd80ecd2a695603701a81313aed0323ae60330969fe680bc4de09d602b06da0270968275808dfc23fd601f1d78f5340c8f5224e601b26a891d292ca3223489ae2924ee33b98ee1805c18e09d601340f8f333f78f31803c4920758515802c5a608b600737b8a5112ddf2612d60030939fcd694c8ee28144b719e85ee17c84b66945fff7ba80497fec1420125ff706d82357fccd3a3634d8b2ef8d3e3625fef28e866a5335feb2808d8d3afd0023af4e434008e417f9cd423634eaf3ab902d7f8c3ee76b4917239891d1cdc7362455fdf23989153e2cf8e3e2410306e891d03fc0fe00581017f6c4a61795fd734c85fe35c5fd312985ed7f3ca3a19c81fa0a24f3f4018f3d7f2cb920e15fc73de9fc340c902d7eac4a61535fa33509f5f2f48d917d6ca2a339862236a5a5f06d8275696c1ba09d5a5728a8ce61948da9694c37a2ac41ab06c81aa0125a2f1db87f567bd01e4064f433d08d724009021676cf3e3c2d01e3c259bb4008f41664c67e07e94cd3aaca2a34a8dc63aa8daa652d01a401d01e40d4fa307882353e6c1ea08d4e533e38e513b0cf8a3e390053abd0323b64eab3718e8f34a8d713a2c1e25334e8728c9f59098c2620a24e6f269891938ec7362464aa3044843a7d747fb39b900e38747572d08b3e25c44ff0af8b423a1400f2a88a8a02b8309001c49e65c8ec26769a2e)) (q (ReplayFast.packedGroup 6 0x18e863651a4c833208e118d2ca3a516a34a558637328ea36f549954219194518dac62e558636708580dd8d8c59e08f635f2c782e58d1e3461a5558f28e8cb9562d58e562889e561635b042815d8d5ca362e78b3a305635316685558d3c11e7bd634b19495458d1c9ea27984a617d63430b9a33f2d8a33b3dc8e818cdc0a60575ff71699ff58ccd20e8cbd2620a791d98cac9ea09d632713282758c8ca3228e955e516829e4e9631f16fa2c18c6c4e209d63172ce8e058c4e31262a986e0d197a98c4e312621834e5e763130cf835a5f5630f04784360e140c703180ba221630b2e499f98c1c4460e163030388efe38a62ff2fb8dad8bec75e2288879302cc0a1de88817d5cdbe7d562f71f48aea01d8751212c97e21262f326288a2291417b05e811a012492f40f90423cc8f8a21d892e29162ef10583858bac1ba2465bdf8b99bde6dc833265d62e78b9831a0d299958b9d9fe0c79c898aecaf62bf8d99661d9860d1832e0d79955661e2ba0d4832266162bb8ae995d8b8e2e274c9bfa0e49da58b8e2e20e583aa6e562e36ee839e73b62df2e7a1cd05fc4f605f84b98b6dd6e0e79c358b5c3220cb9bad8b4dce66ec839e76662cf8b3a2d270583b26fb62d30ea83ae79462cf6ec9dbe0ed9d998b2cafa7e362c78b185c216c9d318b1de4e16f9d458b0d2d28afd1e60a792198aec33a6d7449b2ce84998adc9a28274d4b09985ee1798d4a0a34ff33378ff18acca0e291629f28388a6291610f0538146012487f31e887e31a5ffb8438f7d072e2728a79ef2093828e07281f67fe4da736f8d2a346a02236962af20880498aac88e222896a27f829538ec9a638e62a726987f58a8c64e842619f01ea19d842cbee1d788028428db56c9d9a60839b257c8e2720a4828e07d9f218a7def289c824e25381f60a3891a0428082012629b34c8d718a5c10a058629319a87098a3cd3640b628b8818d8d8a1c9fa219628319a826617b627f099828d89ec94e25a87f1890ccde890627737a9f5d89cc25e07b828989bc24e09d626b2d880e2899ce263ed626335085ed81ec1f681e625f2608996504601f289a01d1efca261d787bd896c1560a3625734a9a55212ca161c9884959bc36a754563f2ed8d75402cce2337963d3d3cf4e59b8dca5984f4f36f8dd65994e3f0e483ae0ea9d35347c39e0e89da932eccba34786561909491347d46e19195c932ec92a18e865251c492b192863219394bd242c98e895479323787923ce8f4e7c28f5232e8ffa087879e3474793237892a242a25a0878e3e32e8f524028791896c7961eb8f523fd8d1d7f1dfc62916257260899e50c625328589052cacb2e2ca8971893ca0a24156e750d89925b961ef2b9a1ed890cdca890624b0e783aa73f61bb86e821d891cbd204c502f40b8a4588cccde88c6243282a15588fca16855623b64e8d6665062371c989013d2cf4a3a3623333892bd88bcd2a83b8da958dccde33896353b0cd1a3b08a4588accde3389639889ccaa8556223480a21f48d829e4d6621b4db8dca4d7621717b9f2e17961ab1c9a1a9884c8c2295620f2608caa286a155882c8ce2956207280827539bc73e0728e6d3c4e07e2338bd23c49f5d880cbd27bf4fbf3638d9a27e8d3a3ef502f40b8f7987fcbd22194fbf3ef888187eccaa34661f700680f5004cefe00461f3047804987bcae236661eb0558891879ca723ba61e32e7843a0e161df3148a59876c8c23048c75875cd361908da9874c4b22ac61cf0448385872cc12871c8b622261c302ba0e986fc71e28161bb03387ed86dcb0233647931e48d1d86cc3760bc80497eac94e25286627ea61af198a083096a0813dacf6a3be8729841caf61d3484b23fa10621261ab2859f0684188fd869cf1621161a33398f5640e502b2bf87453b3cece40a619f0208919866c76e22061972008f5d864cc9a363618f0208749862c082861cafe1d461831d78fe185fc29685ec1420528049126c0ba12661772d5a0a985cdf1609d5eff22d9efd7d0cce67d0616f3269fe585acb0638561670789f313e1cf323e161630208e15857cbd2232886627e8d95856c9a224761578128905854c212346614f0738919852c0821d361473d28d69804c8768048da5850c14e7cc613f042813184ec136844c8be844613707e9f3184cc8462758d6984bc07603d612b02980f53c4c9fa21980821d44ceb33a84ae3254c032758da524edeea04c47bf24e8f121ef481f2078c022206127220a1233008ab1352cd4a67e611f34a8cde3695a57695a02250f59db2a38cd907cd9da23f418b07c8189846c06a04c802a03d611734d8cde3728da9829c57682961131db88853f2c75e21e41ff07f8fc97c3df0e23f610f3c68845842e01221d61073c88f453d8cf6241061030738cd93c2c7b63c2883d81ec1ee0125f573379f4334a8da97cec286099868d12ac94e7cc418b12a818968ecafe1d353d3204888140ccce226188de32a8a1a50f8ff63fe8f527c2879623f501f1d78802) (ReplayFast.packedGroup 6 0xec83aa5f7558b28d895e28c894230f8c4a2f28bd21b498d2632891e386958a631580f36e8a362578a3225098765ce8c3e3128bca6208bd2621891e386987e562c7e61e895895eac9ba1a889e628c978e37d94ca8f28c3e36584de80954cb12f84d613689e636584f22f29f8d26eca3a1a8a3be1a489ba167852627a89e628c94ca37d97aa09da02e1358d966548c3e8f2a32217e987660c97ff0e497b95eac6a226e8a325328df627a89e690f54cb28e86a28ef869226e859e147869628c978e10397aa532989e63fa31e61a57ab27a89e68d4578f5e386d21b598955e3d8761b998fd1b8c6e21b586ca62e46e362986e263f49bb26ea239278d8e261d83ae5ee49bb26e8a3a1a8a3be1a589e610389e25e38c5a364a3c25f5578f31189e328e86a28efa39a1a5840e26e97aa278978e313a3c263f986a0e797f15e3c9e6313a32a36349e3258a3be28e86a21a5841a257842a2d186928e684ae0b1840e26e89e62788baa5e3980e3648cce2ac8c625ff580f8ef8a3a1a886961038a328f08df65f557ff01080261c5886604c57d763f986a0e999395e3c6a2279978d5eac6a2279807e7e384ce2be978f365986e8f0992663b98ba6508d0a56f49bb28e86a28ef86962798966250a23a8e6841a5ea978e01f9f8e13384ca2be8d9608d89b95eae23a27a89e6311827606d8c5a36489b95e3d7aa5e397d60c6980d5e3c3360d3978d5ead7fe62a83225ea63bf8efa436913e44e640995260e839e5f0a45301fa2c9913c3a60ed983a5f0a44b044838a911c07e910ca7a7e364371aba3bd5cec9e66238d960ed97398efc6a262fa3be90d98be1ad98a590fcc4e80b8d9590ec1120df49bb1a88a3228e94ca37d89ba62e64371678a3290da43a0a8862e511643b28e937a186939990dca3228e82a60a694b6186951926ec57e26e6433149a42f2cc830590acc7e12855b390a8dce37495b190aca3256e8de257063c38f08dd237795c5909caee8f8642310c8699907cd9637d63e301c9f8d8e6c9622598a3a8e657238f897225ea63cf3db8fa55c8d7220d498a961bc9e63658a3237d573361b97320d097d561bc3468f3571f2ce830d5c2d86e5c2979e0d2971d5c2c3560cf970961bd86e5ea83425c8641b18286fd905c58615c91e1904cd628864f4f3d39669903c66e1bf632b134a3290beca920be8049902d79e5c78352621640702b80f18e5cb320c3637f25789422cc8c421fa8b6d88ee23a1b4a37d88ed8761b698a5532ca328e5a23a3778dc65bc54c35328726530640348f86164b763bf28ea3be900a3b28eae3aa53564038ef8a3a525962a587c64658757fb900986e5e7831a5fe6403900978e0cf97fd900c3260c597a98ffcb3202b830d4f2ca3228e960a522829e4f2621b28ca21a4d963cf0d797098e9d8a65ee831a0d3834a8f398058d4e02e363623b28ca23a8e596fa37496ed88eca3251dd6b65a98dca5ab547328d95fa5ad8bee5a6462728e862651ca3a651d59232ce830562dca32586960a3729611575ca3a586948a19495d55cec4da5e7570f62d834e0d2992288e97395c0d7565d1834e0d2976a88e970157bc962259a351577c0ba0c054a7166973d51cd4a6189c62651c54a728e9476529865659355cf57397fa5c7831e5e755cf57383160ca9709573d70e0d0978d51dca3a57f95de7f494754a1ca364a154775239476188946d523c62e19495cd51cca3a52395ee18b9471523ca3a185861a52355db28e958e523a37a57663fb21c95118fdcdde371960d8fcca328fc960e37596158fccdc28fbcdbe5815fd327a89e67f463eb57c8dc257f63e75ee98760c598058f8e3e20d8834a5f563e35cc834e5c263df2cca3b58f6e3128f8a3de61b831a0d2a3d98f8e3125e797aa0c983565e3a23a5c263df0c5833e0d097fe88e97218f6e3125fea23a5c763d38f497f15cdd7365cb63d702b830962cd8b262963d35ee8d625f763cf0c183022cc80ae5cc573f02b83015cdd736358973d88ec0ae64ccb320c258ef64c98ee63f8d5a63858b362c8d6262e593388e8d6235799318f2e3ca8f3978e0d1980d8f3c32e0c597d58f2d79e62183225fe63c78f18dc236f95b18f1d5be37295b5620d8823129895515c096038545328ea3c6515945219495218f1ca3a51a95421929555515c65619394558ddd45254d829e4e763738dca376195863e558637728e946a19094598d2ca3a166a34a8dd945619195557e9dfa68e063c328c95ba37195b58efca3a8ef949318b862218694918efca3a8ef962618594a18efca3a183861e52f63bb27a89e6258896628e85ee15486998edc30a00d8ab18ecc65218e94a5577ca3a577947619195fd8ebc09a8d763ab18d964d8e9c63e19094d58e8c0ae8e7cb3a0c2639b1a586921068551189ca3a18a862618494bd8e5ca3237396f73788dda5bd639328d8a3a042a3358e3ca3628e81658e2cb122d8638717386918e0c09e0fea35d8d1ca3a8d186998dfc6ca61b637b18d95ed8ddca3a))) (q (q (ReplayFast.packedGroup 6 0x5f9d7e642d580700980422a097e65fa81ce04c8f1242d57ff1c397fb3148a555fac0260108276280a24636457e70a7904d5f7ca0236457576999cce0c79c313e3d9865d58f8e6dc834266557d71758a055f0ccf225c57ab19b87095e7d5ce1c257973508d915dec71e23a977709697733508a055dac8b65d9c7161c7a1fd5d8c9aa8ba575f0938a05473d75e3788dd2473575f4608dca464575766199de6ee831e71c575357385f55d2c6661c2574745c872645d5733468919a1c991b15c8c3a274097170448389208c822221570f25e8a455c2ca1a8518905133c4ce1795703244875135ecdc67d64d6f35b89c635e501326390115b5c11e2e7a305589c75221955db57386fd258c54e51489e257595ce25886fd575d5d657698320ea9795576c3965ff55d761d979e0e7981d573c112325dfca1999951258c96215389ea2798c965e3a35228ca3c662195c237595b9325c962514854e27a89e61bc95d661fa349258c54e57697fa8f295ce2788ae201a945216989ea279896203f80f200a803200d81322f0827680b8b661308c9557acae62db55db514854e27895da166a3da5c2a31219ba3923069fd26548465576c54e27895ea5cc8b320c395da57bc01600a813157ad452153806a02ba3fe03c85a68c449e327895ea0ea83b662355eb5e783b25f755db2b888628df4e1b0208af638655d75f098be0ea987951ccc0e3018ab1153c54e12294532578a3a487895e27a8a324bc829e09d81b647a540b180a2c14f2ca425a452df61a839e63f52870a7920924ac646194929d189d2de18d92bd153d28627a89e64f2860a17c862624a859a57ba38e0af8962259854e12ba3725029702514982a5e5834a620834e5c5984e0038ae28f7545327a89e618285f28dc83e651480ae0c28b3251c958f16d927551cd8a6634834e5ee54535c894520e7972e0d298a5514d7ba0e98c465f7540b4a189ea27993ca18285f2189892a1668962259a326153492b28e958e576970e24a863e58952874f29286502a38e5d4540b4a1940a51495d68e3977a57a976629094723089776311977a5d58a3628c976a34496065bc8bee5b5547351c975d57ae38e5d78c5251cc3a65dc540b4a1940a514e38e5d852874f289ea279928650285f291398bd502d3ca1bba3454a1d3ca4a1940a51494720fb982a61a95ea615a4525e5895e28c8a3a311984e2c48d120d38ac62d78fb23b1973b887859557ad3ca51c83ee60c986a2798bae3588d9288654534a1940a4f289e6308988236497d651498329049855514c3de57a83a660194525ee55eb308981251497dd502d3ca575983a30d9409575d3ca1bda3454a1d3ca57a95d65ce928621c8c4e318991a61183a6632573b4f2973a63f986a5f5839e91497f157fd5f257f8dca57d573b28c97374a69292372928d57ac9e63088c3636497d68fc98b5575d3ca51cd85e639839e0e997e69149929514ca362ce830a3058016910540b0fb99054f2c9ba51c89e64f28d92502a38e575975e63f94520ff83f2639a35660155d78e3940a4f29472575977257a83fe0fc992a8d5981157ad93a2798d92514e3f251455d78e3947250289e64f28d9227a83b6575945263b86028f484ce17b9275575d5d65d19eee8b7974a0fd9775575c3fe0fca2de5f99eee605545328e95d6522961a7f4864657a540b27993ca364947262f99026438d620eda2de8e397c264197627bb980a0fe98b54f2d47227a89e609d81120df85ee13293ca62f99020ed97c14f2d47250289ea09d89e6044837e17b84ca1348d967f4a38e8b781b61be97364f2a3a6514573728e977264a83fe09f92114f2c3b65d197e65fa83fe35993c95c3ca3a576892a56394a1534c4ca17b540b51c89ea27981127f2837e17b940a09d84d261b540b25789ea2798a3228e8d9209d81b613498ee5a994d20a794095a5cbee5a5547326e94721bd848d51cd7aa7bb89e636494728f482c2257896625081127dc83865ce800e198852608f973662c834a08593a951cd7aa8d59eee0b0895e0449f725ce8662149947255f970e5f9588728ca3c657157ab0b089ea7dc85ce62186f68eea02e5ea588762186ee12358870449fca2798d920e18a9a29e82c27dc85ce25082d6336a19e7e382c227981127dc9fca0e185ce3648a7a2a684e684084e9603c5f226ec1127f2495f25786e288e89ba1a8848e313980e8ca986d325cc962ac588362098320e898e1620c39e0ed98553b9c2ae3b9587f7e785ed5eac9e628c8c4e907495f25789ba61f97a9603c9ea279980d61fc9ea2798276130980f17b840e17d57ab25786a212354cb1819595257c95e26e86a227a9f9e53257335cca4095cec30656cca8a0e154cb27a89e628e85ee17d8526908495f26e86a2257896228c94ca008802601a807e01e95ce56c978e37d973a2ef8c1e30f8d862f28b4687484f15cec9e261f973956cca3256c578f62597f20ea98fd562c4d609d54cb5ea978e1a88a3237d94ca603958a278987f) (ReplayFast.packedGroup 6 0x28388a62918f823dd94be3de9fc220a900e4e58dea8c7938a4e69f0e86490063509379403cce24e08f823dd94be20a900e8369371403cc9a32a900e4e254bf15794bd8efc98e8efa2b222992218efcf823dd98ca4888b56483628b0a7898e283a1522918f7a809a0c1854c8a647b5f771dd9f7685491d586ec72223ea1b9854e28a809a3b250f8c9a85492398a2e28a50fa0268eccff67f0a2be401923d8a2cc9a32a9f6e48b61274f393f57dddf76809a125854cdea8a261270a7898e48187628308f7a8aca3d247e60c37f0a2be40192857ddc29e830898e7dd8ff6836a32d848c9fe09d60c33268caa7db91f97dddfc280e928552fe0c24dc544f1578d191ddc77647587768f0a1527db8cca3358c9a269986e48f898e414944e8ac8896227922a09d876e27f8882302a121513ccde3e08f76346858648353cf34ca3b13b3d3fe4f3944e2ed860234c836a3b38d6d1ddc98e20a87768e3a3a60a7920a3378a0e47b94be4794ea32529f751dde1522638a0e20a8e6e2699f6e61b8cd6332a38e8e99286337829e8af8276412864634d89ea27f82567c5902e07f8776225889e3a891f633ba125062c2520626153854a3be8f0d23e20a9216166a3a68af898e28392228f088a67f163bf8efa40a20aa3a68e3580f6038d91902e3d28ee6153854a3918fccd1a084a2518f7e2427584ecf3b385c952ed8967d58d3652e6153854922e8efc29e47e6153166882a8e9898e283a3be225889e8f4923e475921a48a8cde8f0903640e9f0a3dda15248e8dea09d870e27f8a028668c22364615332aa1528174d6b1c18dea35a92398f0cd36337a3c18f6c48a1bf63d32638a0e288829e8af9286191824a34d989640d9f0a20d87b6481882e37a827623fa3cb280a1918efc82a8e9859a2638a0e2918f7a7f0a3ba8ef8cde8af8d368f0e1d6625860a1bf848a48463bf20aa3a648fa3bb2638a0e2918f7a7f092868afa3b71918ff18ecc60258f63a7166866212985e6139a39b044807e04c4d6b32a8d698e4d2168e3c29e478637f122870983bcdea7f9580722fa0ed3e8c1b60789f32169a00a3e880a601a98058dcc1ce89b636384f9f3135acd2a2ed8d6905dc24e05d9ef18d5c89e2fb9ed105dc28e04281758d4c2f62d1634b1d88e1a1fb634726da055802c1b6802632b26da32701a85568c8c0ae03e613306da13120dd9ee7c28a1e2608caa23f88361ed5f0f22987267c38a4584cc9aa0409a5a1d39f153ffcffe245483720d8d693ffc9a64034f1b67b8f1a2878bb684c491f0ae84e5202c82a04c4767326a0191d8c9a624741970da85c9064c90206581921ed8f5623f880620287661d88cae3288ffd8c7c1ce334900d8a3cb0236554bf22994a3191a28d524d49252894bd8c4cc9a32a997e4f75a2f26b88ba68b630719e8fdd8bbc54a35a62eb6ef8d1e73c62af75c9e960e79c39897cce233796296a7daf26a7839e6ae62437458d0a75c623b1c688ea25c60e329e8a8a2db5ec324f895a08d5eaf252a0e1770c1e60325dbb1c98b567b05a3768d9eae0d49c19617c1ea617823d6cedb3a1af86ae6d1dd9e76c88fa6cd5b3b6d186d27709b3a23e9db96d1db4679288fa796608b251a089765dd961b286da76d5d9776586d27865d8776186ca1ad86da7665d8788e9d861b49dfd88ec6be1ab9d81528c616528621f029a21b01a80f9040d76226a810187fc2520b184ba2a99f15874d35e0a89239853d22e0a893491edc8de2858f5907cc1f21ed614707aa36183bcc12866570b2609709834c4f61398c8e12e529f185861e4a7510b442910e012474f07980ea08c41030408afe867874d7e7c61a17f9f9d829c6825335fbf7ef8275820ccde18b8ea9812ccaa2608cde18b9f9e7d586ca83b5fd30969fab0738275733e02601e9ccd7e7ccde2858caa3aa5f7328787266215ccf35085f270cc37604c5bbb19ea0816decc9a65f5a672518a4d661cc9a32a935665fc9a20738915650c1fa1a19ef164ec5fa1ba592b2739895649ca1688d417707d817601254a3183861a528591b475990f0a891fd641c2be8ed4da73378da5640c98e8904f133798f110bec2be0be58ef188a3b1523c65652358e707b8285347c39234756e724296e5632c99e829589f373989d5c3ca0a5c357032bf970135ecd2a35e58c72e7a2ed62fc99e89758bb1669fa962dc2c27dc58b30789fed62ac9a224658a726ca005627cd3618698973378da9623c88e222877e8ab4ea32398ea1621ccaa81288fd21dc8a21d78875406ccde4068e8d3f0c8023f0588313d84e63238cd961fc26628e977161ec2660a1586f1c5a14d472d1ca3778dd646051cb4628de2472586b37ba2b5617c94a1544f4325e8a1a32a8dd63d08905615c5a61bf584f009804204c584740d99ee35a583b1c5871e834583326b88ba293582b19b8469607c9a27f758171c589a285357575d5997e0ce83526de58133538a055c2ccaa5c257eb37a97e9602ca365de580726d80f95fad80606d97e9)) (q (ReplayFast.packedGroup 6 0x4ab50eb88ca20e18092cd24ac92a09e85ba37c8a561c38c5231790ea46e8d0a7a38d667b751bb2ed9ee1403d3b615c93dd24acd5207384de071905220a8e46326827a16e818e2878df283d8a56827870e1c1893e3148c5e182892a62e90ea46e900e46fd43a4ef9dba50751bb15d8586553938e55550eb2ed9e4524ac82a354892a42ccc8a353492b28c8939189c92a18950ab02980f132bcd2a32b505329e8a9a3364fbf78d9be20d49a013d0c2126d34f1b01a90113b3cafe8584d6b268882a09da19e09581311dac27a1da4caf6119f55328c94228149df8b19df920ccaf22bd89251ddca2e09e85ba37ca0f68098a568ad98be09d8246095877603f89de20c4b172c58caa47e4b1733898be3468ff67f0a03a48249df20a8276095813201f801637ca2b6166855e0948a56225a02683d89de32684f212e8a7e2a38b6e0c38b163e3848a1bb9a3619286528de4b1732a925d277cce23468f1a3fe483309e85ba37ca02609d825628ba0f6295a2b60918776166855e201d8be88c92a67dc92ad1ddca1e354882a1c387061228c52182a11a04c807e13d8c9a1dd8ece34a9f5640d99ee20da1251ddc7762ed821669e47776d0820e68245bb1dd876a48c91d616e818e20c8576277923a83b8c9a48f9902201492f200889e2fb892e36c49df2638ce2283921a48e90524158dea8ec943e3268d9a363923e2f28d2627ea0be18e902e225889e302922920cc83248ea1ae485483348e9216071859a37a870619b8831242cc9a894483320a921a484920e0da85864049d2116ec5ba4758ce20638576883880520bcb920e045bb16e923e485898e283818e19881ce166922e81799ba4088d6916ed23e4868d2a354898e2838a2206385ba201c1ce48b45bb8178f4220c8f3a16e9fc252e476b1dd882a277876a0a7890a20b825a201920520bc776277876a063829e2638a0e28b81ce47e88de83092863ce8f7a240a2b28af882e0928d363d890052c3c89e8ac490b063829e2638a0e073920a43aa0391dad1fe1dd89de242882a1da825a4d7880737aa0ee35093e2364866626e84d217d476b2778576267877624281da3388a2e06381ce4d886523ef88de285a1562c58ca232ba2c25f98c9a37aa0e642a90b242b824a34d9006363903640ea0be7c287b63af8f562c3a236200880614680a21da4b173388576285899e8558cae32888de19481da28b91be46e96620928d36401903640e9f0a1ed8f763af8f5688d880220198ca14680a22c587693efc65215d899e0768ce2596900640e8f763908ebe56a98ca087833a146490b0638a1e3ef944680e90367c281ce242a05e50c4fbf338818e15da20e0739349277cfbe277a38d20cc98e2838831277c7763ef937227753e30968dea3509cce6035373198882a07184a617990130448131277c29e277859a0639286073920652f866e337898e2838a2e8af91de47e824a34da1d68ee90367c287b620b8901277c29e06381ce2778d2a40450eb40d9f0a81791f9404e2be47e86023d049df2638a0e28b93fe50e824a34c88332379012817970a20c99ba2774fff0b0953e44da1b13efc7763ff93e2511818e3ef93fa096866207384a686b943217b944234993713efd0ea43b8a2e063824a1918d3662590367c281ce242943228588361eda25288d94422008c9a5058dea839942e22f876e3ef544f513870d3ffc7763ff94e24aca1ae4d754e31dd81ce06393624d2938f34a93732ed97093ffcffe06381ce8b0935e4dc860a3e0864681a859a58e537309281d22678a2e4d88d36625934a40d90422859f0a1ed8e5288d87fe20082824c3a13a4ce4fff0738a1e267818e4dc8ffe182a3da3e04fff287899e28b8ffe0928d324d89f5640d88364d25373157859a88aa22658c4fff599965a7d58f3e8174f833e0864619595e13e0d66618f960d1ddc7763e08ffe4e3a026538951637a94b6546900640e8f764dc943d538d4b6546900640e8f76632943e3268caa51995062d59f6e5384fff3e087768098ffd4decaf23364fff3ff91fe8b0937a4d861931458c9a12484ed7dddd4273f83aa6e8537b15d93793ffd1fe7dd966680e8d2a695903a3268caa3dd965a6329f6e3ff5f7734c936280e9a5640e8c9a32a8f76632934a8cb9f6e594cb564c34f831dd92321dd8f8247f54bf37a87054deccde267864634d989640e935e3dd8dea34693738f282753ffd6522d5955d3e0c7763e08ffe4ac859a267882a8e9a2c24d88cde1918d36625903640e935e7c28f7637aa31e09d934a280a1928fc484b2eb88493ffcffe4ac500f34a9f562ed98453ffc59a40393724d88d32092899e28b882a33786467d5903640e88363dd934a3468c9a3ff4f831dd8f824ac859a20aa3a6403a2c24de848a4d886464d7928e37a836a78998b6748537b1c38dea4d7537320aa3a68b04f831dd900e4dc899e3e0a2c24d88cde191a22d4dccc9a32a9f6e4d2500f161a32d3e0c82a8e992b11ddc7767dda28a2638ce28ef9382) (ReplayFast.packedGroup 6 0x76864a81c473738e84de1cd53f77d58f3f3cf88054aac21666b4b4730f8b451cfc0a6012461f4aa82a216e861e60ca05a80a873d187c2a216e92aa18793f640e8f76337829a47c98ba23188ba62f91fa3468a1a1b2a0814b2c98287e52ab18793f64118ee20a682a209e991a80a92d2498857e1209631422c9967dc461f611861e26c990e0a8a02a16e8daa1cfd08e4aa92ca422873e4c889822868caa511854a7f5473f5d881021cfa1313b7c99685d461f611990e0a8827a06d85ba4ac932615a861e80a92d217f926212086ea3b78f76661a14e260997d661e01a38e8c9a4c38996836597f32a9445643d84681682a24d858bb3268caa65f91f9611c29a482583326c8da9604c3ee0dc580f01582d15c2d3524c587264cb569b06f822d598c07e044a4420e14f9b1678f99587c18e88355ab02e81593c8c7263c89443226a1813d1c25a6964ec30638807286880536ac8ce29348bb2338e8522cca1a7f5483722c9a664f447b72638ec116ec8ba51085ba20a8da916ec5ba1ed92ee22e944220a883636ae0f6040483722e94421eda05a80a970a20d856a4ab48374d5930a26595aa49747b716e8f4651088ba816a02a82189b2293a25e2308de64bf91be4b08a2e0928d3636a903620d87b6200969946fc6525874f2350c8f213d1cf4651088ba80a89b2293a08618b8a1623788c2379a04a46f4f4751088ba816966251088ba816970a821898237992be3388f464db570b83d9441598c57e15a95553d1df724c64f232608a1623f48433ce8f467f08f222108da9596c1b6813564f2bd874558fc4821ba56331859939510c8ba510936218ba02a4b49262627857e3abc5fa1208ead50ec4824985403287860658f53733338cc62ac440381b84013d6c7fe3d648bb16e94024dc819258c88ba482943a81f91ed50ed1f622689962008de685691fa2378a161c9943a4798d427f98c9a23f8d923d18bae3c8883d50eca2e092943958cc8ba553cde6884537316e937250048bb06488ba48155072e9882522ee0f622e53f718b9f5522eca1e4dc819222e98be47e920a47b872632a862e7d58f3e23f537306491e922ec82a41f479326b876e22e87e9064c29a83d879215d819220a825a41f82760639372350825a4a88de66ee84a636489ba17d479306487924e3c18e80947934e3819220a907e4bb92e2074899e28b92fe3378de685b87914e3c19220a907e096827606393734be92ee4e392fd41fc1ce41dc9a28679371064c29a06492c135acaf62b887e5064cd6a85681920928a2e4bf98324bb8d3619193f64ba41934bf92e241f907606492ed35ac29a35a92f9064c72628588de09281d22678a2e337819135acd6a54192c24bf92ee20d864640d9895545c392702550734a8d3259354e37d2824152ece360665447338856a346540351185ba64394014f3ca1e4f354470a69441245c1ce2454d7313d8af26204cd732a8d71245ccd6245544316e92f11e0c7822d1543b34d8f6262754333cc8f45505c7560c34cf32a48aa633ca2394edcaa62a7871e60445bb20a85ba06da00a01a813209582754e9c89230c88851dac10a1da48432758841345c1de012483728b824a34c88351dac0a605645bb16e9416345876946fca2e4b6965a4d0408f023a169345d3b650c920620a8dee80189ae5118a5625da2123148c5e3668d923268d262808d4209d91be0638cde137870618293a6625903640e9f0a3dda2523458b5650454334ed94328018dee26b80fe20a9446295899e8848c523668d923268a023508276545818e337954e161a23e56a54334ed8df283d8a5603f8c5e49a94ba4c553b751092068018dee50e870a25d89ae15791ba182a2124e993b648253f72378a1658c53bf1c993f54edd1e650c91ed4e9ca2e4ed93a64ec93be2378a16596544320a9442541a00637b91ba26b870a03f9446182855e545a212337899e28b954e56a88de28594e24b19306596c24a34d96332008f6262555ab4b394324c2554f074925e2378a2e494925a49288021d7824a34d87b6384551749b93565389319541cdf283d80fe49a882a4d4a18e4c594e31c980da69254bb2d580da69b54332d59431511e2ba1d1544337c870d064cd36191989640d903a7c2819150ecdee1c354333378d36191a0ad46ec25a80984c246e417f05f84e950bc10a056541f29e8a7e35348332499f6e20ca149505cd6a1da53fb29d8cf14f8c3020c180c21d553df7a59dde0ea9c394dcc9a22459a3a62a4d6b0738d694a9c27228152872bfa14946ecd4217d85ee57386f236450eb0ea9c3d403cb920e24feb3fa864618d96393fad66619496212c5d00e15d92ad24ac58649747771f28fe916ec5ba1dd4807260a05d16ec27a16e8df2827893e83d81ce24aa2121578a32063882a46e81c6130859a2c581324049eea1798d261998a562258caa58d8806661930a4cda2a24a24b1732a80fe43a8b168c450eb43a930a49780da68a51bb157818e166a23288391fa4d5a256)))) (q (q (q (ReplayFast.packedGroup 6 0x36c89da34992ce12892ae0db922e62c866a09991fa80385ed128c0d24bb866246e9e250dbceba39281da87e83fa0a0416b0348dea4bb40d380e816a36e80d2916922d05ac0d248b8a3e05a93524d3892a16e932105ad34e034a40a48b40d728b875e04e816a84240d34d3861e4ab8ce215a90a642690a2427a0f64c289966329352376992a4d5860e4078a2a1888d2a7d092ce47e9a3a40d903a41081d62d48b4e3dd8e423af85168098d1a31f818e071821e05d80d2035879e1a08f024a289ca23884a23ac8eb63828cbe2ec8be60db8b8164ad8ca4d4861e4ab8f3240f8d7a4d558cb4d3a0f64c2899618792ae338892a294954e4c8894e26c93362269ef27cc91fa289875e200860a04d81d621e93563cb8f323738f5640f9929187d34e07e99427bc99924a2860a4d592ce6278dce4118ee281691fa160a47664e406f26c806e86d460f4ab934e853860e4d59f4240f861e3cc922e63291fa407c1e291c9f3222588ce230813683d93224cd901e4c258cb17f92ae183934e15a9f424118ee21ba903a3af8f7607598ca87e832e497406f01b828991dc47e497614f853935591cc9b2293614f4d2a14e0a991fa0789f3283e92ae1888dd22848d2a35486a24d38df6263856a86f9a3a2258b4a91ca02a1a36473109845631d646f8d1930919fc67e83e603b4d2a03a0a8a38e48b646307e9ef1917c68217b6013364a25e91a5f1307980ea7c4492b2f48f124d2892a3658d9a2808dea804492b3c4934a2f4935604aa45e09da4623508d7e897934e37281b613791fa24aa07191ade9a702a4670e89d41918e45e3c4934a89da01380492ed917cf12280824e89da14e4bb645b821829a47e603b0a991f9804c2a669791f93c4c8ce2f48de63648d9a3c489fa80e544f3798bd24c8a07e4c28a3e8848a564d393363149356337944e1c28c9a8049fe64b360131828cde34da10a4a28676695c5ba48b544f2f49322379a2124cd880281f930a1d78a5631488964d398a647e944e8048bee4a2870a19b86764ab9a5648b544f3798a56314a2124cda07e4c298a647e899a34d92ce1c2944e182866636c8bee4a2544f40e8f76295934e314944d207c8b67bf881e302a4572f38ab18acc1fa0a261c7227a2b28718f793dac7123da644f0e186660e2644310d8b32381643f47e925e036930990dcaea1d4642320e87a61ca641f26c8a5913fc94e14c80c313f830e0308971472d1ca904d17e4708dda46d5fa71f4a3b97cedfa60b4469b7ce8699902cdda18763f300a801a03e63db8f68dca375936d8f6d36236f935d8f4c02a00680f16d5c0660179b558f2d0aa029a0fa05747e308a87e203f4adb2b6805e0b463c32b182d18efc31a0b462ab055a2a98eecaea2db63b337ca211896c6768965ff725a89467fd63a7029a2958e3c24e697637b4b992260a893258dac31e0d09c79646d91a47a632f68a87ae79b631300f802204c417b00b803a058406f08f8236029806e05e437f047837d8c1caba2c687b22d862bf2b08ee68a8c72a3bb8e718a2cade65f625f2e8838906ce26e07881b28d857530969751895ca3a093a155894c99e1608d19893c67288fc59a1c1623b168a06588dca020949ee9101c2de101622b220888a1df8159889c09e0f382e587fc24e0a361fb3398519872cba20e061c72898a0e86561bf3398dd240b5633338857258c49cf2b88b6d05ac9da273816a0a061b7078829186cc7ae1ca61331739ef5808cba60e1592784c84ed5bee02235e5683096812a885567f59f8dc237796815acd6b237796f9524c25a87f529f4a79491639c97a8934fe725f99251d3c9b61d3425f09798e53ebc53a10c85ce3eb8fe60e350330759031842c89a84261af339a2a1837c89a8374bab2058ba95b2c7721f9567f59f8dd25b256fb5ab8dd25be4d7734a8d75860cd4289d56b35ac8dc25ab4fbb15b8fb985dd52a04e956d80ecafe21944b719ea03a12d53af160857e4eb616b78a87ae78e4cc72da8cc5858c94e156615b1959f55331cb662ac4bc72f18cc62ac8cce2f1615723aa1bd84eca1235d613386d84e5849de9674f839a76c60ef22892e93a3ca123a360c32f488ca21960af0bca305247c2c6247609b20488893bdce363bd6083204a1c581cde1a79183a6748606f28d881222d8c0a7bf8bce2f09f25817c812872604f04e9341812c85e215888180ec2f611a5fff3bb8fa97f5c1fe155418b06b81897dcc81222ba1997dbca363029f272ac9f26694483333481ce20c8d99693da4e708831e7305f4b2d5a0997bac95a0799ffd17ac5ea0a0492f283892d77ecf2e3c387b9242c2c60ae84e613a818e2425dbb2bd8e15733d4e204883855c0c0562b482d1022c08a5c05bbb3b58e816d0c6168da559b16e959968eccde82b53f33e48fcd33acbd27c04bc733a8bc636553bf4ef93f1661cb3a641597f39682d1211c3b2211590f185862e59553b30caa3ad4e7d39e04e93b162ec2c60b085e51eec75e22687b9611c37611b5633) (ReplayFast.packedGroup 6 0x1d781f16ecc4120df5a5719ba3d5675d9d67629c860c59bd9675d9d66ed83266db59d70c6833e71b4fdb0168fd964ec36e663592b06d891d642dc666b083de73858cb149992105ac4c605a41cb19d81c9629e02689b869d5d2c48a5d2572722fa1992a3cae63368a8e2db571b82185a95b9c24e58de36258cc07a09d546b1c9a0dd38bc896295413f0f7809e393813e38b8e7d1ddc85a1dd545b2baa149513cb1a0cd809e0f78dfd4f3c4228e7535725c8536505534b2c693494d4cb122d88fa638083e23b9534f2c6833a4d2cb628ce8e4d4cdc0827c789394c8cf6e2fd530b0ce93094abc06a042a21e10b92ae7dc81314c2cb1a1eb8ace8cf8ee53fbc0623fb52ef2b2806223e81a54b3c0aa08880f14abc4268f2528b0c88b1a027a341497e2f61f4a01a03f522f05ca429427e28a3ea4f272c68dfd3bdca9a2f641a73bd81a5068c8fa018817231f81a1275c41e56a49c701a80f5270d09e3f948a3372898e22889c28be8f263cc8f7a40f8a462719895270c98e33789d6270902d47ec1ba89b50a77cc8a3a00d804233c994205850a306aa26d300ccaa337a22d20cccd2073892620c886236648778bc8bee3de8f267f08c0221d509f3ce8f26510509b37b8a552e6c99632aa1a924bcdd218a892d209cb9a209501f1908bee34d8db518fd01e18f864251a501f51686565584ff70b182be1514fdb2b0a1b129aca6a0ba4fbb3ee9b6e0ce9a4d3eec2ca0d49a4d37fcdfe0b94f3f3738cde36c4f137a79d420f89cb53c3ca1a32aa0453b2d36a37093593afd2f237092fd3aee17a10fa2713addf662e49fba0e24eb300c803e0584e4b0788285382d21e34cc5ba4b94d1f0798fd932fc5ba495411b046824e057474b04087491e1c7c602c87852f9c2be0b084612e0c5c20f6850a572468b07a81e21a24b530779ee92d3cb4e38f8d1e7384b4f6eb9bfe0e69b8928bc1ea169a056802894a8ca49db7869c0a0c69cb5274c4d280949bf063a26d24ac96688d48e300784b9211c66a19c84b9145c5163448d067a245177a88d0a7a3436f0d283326d9416b8c286fa36640d73cf9f41034c3d22fd406f211934e01b80d24bb88e247e899e0db860a199866219a928a4ab935658d922e07585164d4816a372934a81f8f124c29322035a2124cd416b14593524d388e247e80d24bb806e0db86624ab85764d586664a2860a211816a3fda16e50f451701b80d24bb836e4d5934e23891fa19892ae075866a48b86664a2a15a40e8ebe145436f4d5934e03492ee211806e1c1925e26f928a16692ae1c2854e0db922e58c8ebe40ea15a24a436f49792ae4a282de211934e01b80d24bb82660a2894e4d5864e0db8dbe3729352801934926fc0d24bb88468df492b80c9351238e02a01b484701ba02a03492ee2118df24d2484701b80d24bb91fa429909e0a7922e19a84a289b479f7bb86fd183c66212985e61668fde10286fd06cc66a1c1417737c8a4901bc1b24d280d24bb81764d4a00603492ee06c934a05d935201b8dba4b389ae4c2860e48ba24e29593564ab889634d954e3c493364c8a1ae4a2861f19da37d183c1b24d2806e36e8a5606c934a03492ee05d935262991fa26b930a4d3899e225861e4c8860e3c78f0e5539336497a43e7d2461f05d892a4d4460f06c934a26b80d24bb81764d4934e62992ce18388c24cd460f22591fa074930a26780d24bb88024d58cde19180d64a2848a497a43e03f8b561ef89be5c988465c6417701b934e36f935501bd34e06c934a4b380d24bb90a6427817625d899e265a00647e930a4d485a62318d324c893ce183901648b9fc2078806e4d5860a625417706c81764d4892a4c89a5606c934a03492ee37b98a647e92ce89393564ab900640e8f7650f8c9a5138d9905dc1b24d280d24bb817648b860e0879321183c1b216e421f37ca209065c6420658eca875417703492ee06c934a4d58cde28a92ce34c90a6427a0020938fa24ab91fa09d863a4018576075818e071903640e904268e817681099ee39086764f3821e4a2932206588c6274930a1e78f0106cc1b24d5451b09d84a3071817506cc1b2372934d06cd2ce12892ae401903a3af8f76339863a28f80d24bb81b215785a649791fa4d396e682a81d60a78fba146922e4a2833a0c8832e19d848a6ec99d687f807242a41b303492ee06c928a12292ce12892ae401903a3af8f76339863a183922e076829e47e81b64d3898e4978572864a0d9183c6761bf41b34b384a24ab900640e8ebe18e81b247e81d6145cfba49744a303492ee12881ea03492ee16692ce80081b6802a05648b9eae26d86468c981b219b9289128d1fa0a7a00248b41b306d81b289b922d06cd2ce092934e06c9352065a04240da3b64d541b306c84a203485a64bb44a303492ee37a80d24bb87064d580d24bb98a64d2892a4c88a0e4b3934e26383ba34d8cde1a7902e229a46d06cc92a06c436f64293e272f419734c8602065416b7f0816a3ae80d24bb8cde625a1d6)) (q (ReplayFast.packedGroup 6 0x338917e160a412470818e88381ce46949bf6649055035d05666480d521eccaa36940d7035909642f905621d8a9225382663e18a2636a87162a98a8200da09e272986e36e8df245b8cda45d90e246291465d189c632a903269140d721d80d61a885a9035d0be21d90564258a9225380d68278c6229340d76058daa0998f86293889623498be009803603d8aa62a08cda2a78c0228ea0260639d86182868226f911e0358fe221e9a05035d0da43e80d64394c033768dce4744a9f160856a4364a93415804200da0a6058987926fca2643d91aa4559142402919647488de0758bee1d78f5640e8f3d21dd05628e81e221d89be26c8fd526fd05621d98b2078816a28e90be1c788ea45f91c637399923a2915233c860a15a897626a91a6300987e4704877415816a1a29766458416b415816a21d49a7157a0c505ad6f21a2816a41c49377f784e2246416b19aa27e664816a0108036058848a009803603d8a922a0830e2db905e7e38f8d05ac16a3268716434912205a90be28e887b01b8caa449416b62a904e01b90be800816a282898e26f89067c28ffa50f906921dd0561a2887645689361a2905621d90be42581e283e9f32182813621e915e228916921ed05626d90a521dc16a42f90962a7887a4648cde80c918a284986e25389a645b8876829913921eca9e1c5976221e4a9f28fa03237d90ce42090c62a98a8280c8cda01b816a42f8caa2a782a6452a02a435514b721904d2a7d0962a78a920ee8bee3059ee544dcbee18a8db105ad1ce42f8dca1a2916a42f8dca3758dba05a91d1421dffa2c34fe303690853e1ca321c788ea5dc49370a990dd24cc89e283893224d8a463e18fe1449d77a43151231a290713f5d99233c4f3323e9b4d1a2d0be1a290963f5914a3cc8df2295889660589ca087806e42190c62e6908d447d11e44991222e69135467cdbe4714f333cc8fd65f9514b3cc97ea1a2510f46c8caa4744fd7433868a76287165d88f324258cde34d824a1c5871e42d806e2638a0a37288de528a1c68ed97ea225908e40d90c621999ee32a8fd5441c2de11d9c453ccd0563cc910e441511374b9cea0ea9b91443c68a37a861e1c5871e443a1fe1e69112830984d444c68a37a8026010a246366861e00d8a9280083122a78c1689b909603d84e2444905e5d58bee43351132a48a822db510f0108036058510b4eda00625396f5441c5ae0938a3a440c8ea4ed50f3282806d3ccd6f21a2c68a3cca0f642d4f334208f3221e50d32699fdd3ccc68a42089b64299df9272c716009871a00d89ae234a15921ec2a6413468b420868a421887a36e8de660589ca42f8aa616b8a9e353a25628f8026011804200d8f3246785ba4424f332a985ae2a78d4e895a40a44091127e79105272caa616b8a9e353a25660588ce91c89ca43d90f290290d1272c5fa42f829a4439112855910521ee20a21ea086413487b21ea0d9257cdce16e487b425a0628278a5625388967cc813642f899a1d78a26257887a2728802468914a373a0a9257cf3240f895d855c61a3c3576726c90a707890a51a2d08642d868a42591b65d99081804e16e01b57672628b0e3de9fc242f895f62790cd1a2d08e42d895e0108036058908216b82a677ea1fe413824e1a28285257d08242d895e16b8a9e2a98d4e8959df9257d08246d8bd2804895e5d9a191804c5fa16b80260108a827e3a011842dd4276d839a7a657675d985ae2a780420e280262a0803630c8c6235fa256855815e09c8466118869214e8526842619342d908236582a688181b6413616f073892546dd08285b91ce46d616f3788dce471615b03c87e962ac9a661b581f62a84e26075f0f25e9f0d5bcc1e25bc614f7e284ed842df8e13960df0c3846d5bcc04200d96f177ec2a241549c31c9898627094420839df9836c29a41560ab075a1a240160971c5871e2196063010803607e99420589f3180ccd4280c60471c99a4980ec25a1a4603328e8266855600f28c97795bddef27cc86768a5492326a89215bce0fa7cc867605856b716887012ffc9f227989712fecb928c3461358386125994a672fe8a662ff56ab5aa96b25bc56ab5bd96b637596a9362cd8a7f787162ac5fb71078e053a4ced63a45f4b2af87ae3fb474b21687494fec0867e34f5f28988023d7a1a5321cc864fe8cd91e6c79a49dcdf23c1e20a827894e5b94e430429fb68a547bb1d7872620087ba3c188791e6c66a19d92763e88799070c1c281849938dc806d1e6c6764a39f4a89b818e19c8676182a37249c91de3398d362888992075806e4a488de2828dca15d9896640902e68e903640e88962d29f0a3908f56240879a86e927d7d2c6764a656135848dca3759619584d61637096110b5e0960b5592b16999297d0cdbe300428f659832a6d9416b0998d4219a828e1c185ee17c816a8a45f1f40f8f32510546b28594697baca0621389397abc9b229449230708921762c9b237ca09d72fc8d23a15c87078a0a507cc97e1c9889a) (ReplayFast.packedGroup 6 0x165423f60b86ca00097f6086985a2a797122ce82be23b88ea254893e08f8b862ac8ae22bc8af6612986260f87f234287ae59e423f00097f6086985a2a797120d28c36614982e27c98663648d6255f421b08689ee2548bde125827a08f85023188882059450314084962f7821a60b80025fd89ee254974e224869a6128b328f597120d285891a6c95227b8bde224974e1408496086982e0d3858b1b2a175140c23e125827a00097f61bd983609f85025d3423f1258bde08680025fd855e27b8952256893e61988da36898361cb858a7eb8cf25d388925c4823e0d282164e7458b24f9866827982e1b3849609e984a2b1834e2c48d122d78fb23b18589125cbde00097f627b89521a6890a2249fae612834e1258956619449725489ee2f78496242c69a08688da29797120d295a65508bea2428c5a6124a5f1a688da08680025fd80ae8f58b32612834e5698c6261088728a5974d236c21a00097f661988da8f58b32612834e255cd1257048db5c4834a49b469b1a68bde27b89521cb9866125869a1cb9866086982e316984a0d388da1b29529242cac62398909236cc5a6128bee236490b5c480568f08e6a3dc8b5e2d88d0a1e287ae618a18a60f48db0d392591cbc21a60b80025fd86ce1cb88da2cca3d65c4834a54a8bee55b48db6128d125a595f51cbd82e1b38bde00097f627b89522249fae6128d124bd469b2f780025fd89ee254869a60d86f6619872e2249fae612834e34492651cbc21a00097f627d895a1cb82867f395dd1cbc69a60d893e1bda09e619821a60b872e2fb94fe290984231490e11cbc93e1bda09e619928e37294851a6d82e368986631390e1140c10a275449731888810adc7de886421b122982e00097f610698361a989f6256841e0a5974e108985a09f945e535834e368984a3169865082cd0a499416b1eb9591000c8e612582b63998e26255983e019816a14098220b180021cf97120268209000c31a0ad895660f80665d39f3a616800205a84fa60b8e623b186ca086858f0ea9819086c9f6256828624f821a8278c2e162d8666128d125ce421b10a86f61a6420b0c6a36505ad82e0ad895660f80663988ec60c686ca05a858e162977e0808216086820a01e971227d895a24f872e61290aa03f82861f78a4e8cc472f3998efa3958e0215796fe236a0fe33f8092028809e03d8e125d3878a7c2873e1ca890a1cb416b1b28169255ce6a3dc8e66389831a2398082255984a8bda4365c4878a015809a08580e5255c8e60208b1a2d88b5e1e28d0a86198610adc8e60ad88e612540032398002125cade2b4983e3869851000c00239c8e5a23982b78ef806660f8e1a002d0e260b400360d85060c688e60028e0e395800283f82ea6128a5e8ef8066015983e8bd9711000c31a2398002026a3be8f097122b7984a8bd983d002d82e60d8506255855e25682da155831a27d89f223b88f217c84ba60885b212582b60028a691cfc06a23a88f2042873d439d0e25f683a65e450e30ed839e6144ca324f8ca1437cb1e8e090db6ee8bf5435c8e628150d300d804205650a75aa90723728dbe5a9509725fa03d14ac52a14b8bfd420c7265ba50735aa8dd23738dc65bb506b4d98dc64da47c317697d51e1c7721f08786219505f81392953f8ca122639fc63f844ff25b84fd3a2c05a8af4ad72868e89068cad606841f328581f1413cace90847631d8a31d40cca0e7c347332b78731402c44e6324fef2b58fed3f8cdbe8474fd7110a131049c1265414f87049a0213cfd83a0354e075da80d52f9c4363818a8a8c344b72f984b53a3c3b65c84e8b260988532bcdbe32b4da73708e8d346c62e46f4733019873133ccb32695a3fd300c2f61554a9f02b93cd1a7c68e1e6869d2a4c08238688628a9a105114c4528c549cb0f883f674149bf26f89ca6ed832e70849cb0c8831677249bf7309c6e0d19b6d0c9c32626f9efa0d6835666549bf0c9998a718835e72243270c989be0ca832e67f49bf0c999ce0ce9d8d0c9c3260cd8332677428b28e8a062568289006c2c200680420479f21267e15247f487721d9cd20f59aa521dc3d20f39b09202db5e6f083fa6a5468b8f1926d084c4468d3416b0848589035c16a035868a5f9a02a448468b0098042202821e423416b420816a03590be90290c505ac16a035868a0a890b51a2c0d65fa908105ae00e44840d71a280d6415816a458824e28e88ea4ed88762538a5121dc68a03588ea4158a3a093816a45893b63799056093868a03588ea28e93b642f887643789be456858245a8dce8958d267bc860a625903a3dd899e3378d1a3268026010a24636649bf415868a05a80d6458824e28e88ea00d9109035c87605a905628e90be03590ee5de91c226fa0027fb91522538ce215d986e46989ca063919e88349cb89b905526fc0d605a905628e977a47090be21d90ee267917e904858226f915233889ca2a791a62a492c92a7ca3a5de91c21c5892632694462a4d6fa47149cb43b9152))) (q (q (ReplayFast.packedGroup 6 0x19193e9591c5ba56454c72e88d4d530d4c25315643590964632a96495bcdf02365a25e38f48172059f6691394d55acc41283c4ef70ca9b7d33bca7e3bd4c0333b8c015abd24e03692e15aadd420849e9d588c64219396215a9cdf28ad4d231bc86f6760449b7a7849a6bf4ce3338856a34856a311e9241557c36a58882de55756973429da559ed28e11f92614f5d3d61c993d9593cde6882484b3268849585cade0b447871db87851d2c0821d240d32c780d1581c8826234fb31a88fb13f8cdd63f855f72609f4113fc95a13f55e30cea305549c71a549504f016904d1ddc0821dd481f204881d4d4d8ba128509f017909d2d4c33a4d449672598b51523cd425d44613523861104fc10604f528b2b192894ffc3ee8fe4fbb0338fb92e6c89a2e64ebb0b08eb94e6d20690291d5185d3fe1859399570c8720fe90dd242c1ea24251372fb9f1e44d55a720095a5549ca822a9952556fde1274083ee6b555bb8ad806d569c89a3f2556310e8c1524cc0fe68a492f2fb893224b55570e08b4d554c88603547bb25f889a1ee554b289a195551c6de77f546f18a946d549d1461c7a1ea035552358e95ba0b7960d52bde726fd8322728548f18a861a578546f1a88622523946d52ad4aa1c994ad3d2c6868ac49073d28905539c726539551b4a4847e49955176b09fe273855072138a0553fe2f621954d727e89fe17b54b7838838936dc24a34d864636d51b322da2028ae8c0946bd1b246b8049527c66e81a54932f0a455521c9ba471548304987c151ddf8624d505b0ae82be3e39059409d02665954730c89c814f3da2a70283527a353bf49993be4f35413681833a72453ef4fb8de237496154fbd60e37396054f3d57a55d8dca56053bf3788dce56e51d345483160c793b5473c39274f511344491d20e791cd474d1d26fd469b0cb83ce29b86994eec09a2c6a2694edd9d20e799a54ecdb360e49b294eadd3a0f59ab14e8cd4217d539f34e84b9474d1120e59bb5473dd2e0e49da1471df76471951676d51c789283966f248831c6871e22080d5470d7de366a02e1c34e3f2d38e3e47083960ec9b99470dbbe0e99b8138fcb4e38f83b68ba51bf04491a7654a25e3644feb3fa949e52d863a54651a33038b6631d519f22091975b58c123e18885165c5961f95193044a44d425ca16425517f0b091467bd516b4ef93ed458c82e8728d91457c0662b79f39456d15a6f49d020e49d81456d15a73783aa6e1515b0e783966ea4cc334e8cc236351576d69b5e0e59b65454d152713839271951530ea839e711514730480d651c4f834518f825208642546438f11a838d302c9fa302a0bd452c3ce71351473e094b5450e17a7c8513b328a005449cb2a2db512329d99d9447c7568f5510b5f79a5d43ec4e6834827600b949118fc63e8db50f743d9522549863a55050f743d864218c955543dd546193956143bc5a603f4db722088862f7813617a8db5438c62286f50a72868d2a37185823378caa83592c93ecc5664e88fb141cdd1e7488d027444fb315e85624f94f4f07e868685f4ec7093a07a8509fbd3a2d37282f8d8d399d91a39982a60a69231399d2f20a7921d1fec11e058456715993aa4e893b9159c566552857655e456715993a255440df03787fa8eb4e576899a2a3569a1d384de5e77d85c27504a6b29a998d2d7caba2dd8b5e8f38bf137fc09e2c683ce37f4a6b29a9ca533fe2c677c449b1269cb533cc3de0fb9cad2fad9d20ce9da529ac3526d94a5f60280d5255c43e0df490b167823923bc4360df42e30f482e123ac4fa16a47f71fd991d236d78664b88fa64447f764b8d0a62b472f5ec834663346d70cb86991b3c8e6254893e76e964e01d87f5112c52611295dd0c4cb3a11383110b8cb1e0b845b37ff8b61000c0025e49f8a16c98621b380025e480866189712254893e7da84d67e3983e6098aee61287f2342836205a46cf00097921b39f8261246cf5df80025e49f6a60f88fa16c895a24f8232254893e16c8b4a1fc971260f87ae239820e50445b31b39826000979227d89f21b584e2618a3e29098a762be84ca612982e365985260885f63428d6656f966a0cd85fa16c97f65ab983602ba3d619b830d1b5d77e1b398260009792239a3e29099f6a2c0984a60f986223e8d0a56b83365fd9ec287046cf00097921369862135977e8f89f6a2be84be60f985260b982235981a11a6cb1a889459701d9db9163cac60c88b1a2d8421b27d8275002c3d24ec400308680023138009162d0a641c96b25a84003000982d140c31e7ce449724fa09d09ec7ae3a24003619800209e8c9a0868d5e438823e27c8d8e61986d651d400309e8c9a086800260989f627c893e1bb86fa60d85f26198d8e827982e35788ee23c859a12e982216c8f4d09ed862000982627da02d08fc93e313a1dd086d81a0ea982d000d82e16380025fd82be23b88ea086985a2ce8a9e5c480560d2823e1a8800a2e18ab22ad8ae22bc82d261298623988d0a3b18216) (ReplayFast.packedGroup 6 0x1b58dfe0968e727ba8eee3518d4a13684d67a88aca6d44d4b0ae9e1a1458d332c091452fec1a6909814109ec0ae0ad41a709ea4520694973217801109ede9a0699a2a76da10a09e9e7e25ca2de2a883ba72d9f827a38ee68ce95e125cde9e7da897109eda2a004882a2169e6e25c9e9e8b78aa20ee9cb609e8d3125cde6e2b39a2a004882a7e09e8e0d7826f8cb8fda088dffe8e241a768a80120509db67028342015882a217886279f9e6e2b787a61ca91c63bf8e2a51580e26bf809a2fe9cb5004c012069822224c9c09088cd4a069806a04c8c467a3810a4049d423e98c222b19e7e6bf802a63d98fe7a788720fb95123f4826e413834e0c880fa8f49e1a72d89b60888971413cb122d8878a8fc4fa73148d4b91481a601a901247141a791481a67a393ce3529e7e68a98f663f984e8c481b21fb80822bd8a9224e87722e2a0be2f641a731181a5352cc52069e4520694b230168ac2515a2668e241b31ec9251069d1c64048112403807a8094013004806a06c9f8a04c9f6a7a8a3f28f49e6e1e2820206d9b5223e8fee01881a506cc1b27024973167941514dc53625c41b37a6806a404a46505cd2ce03e87c61f69355050de9a76d83ae70240130509a2a352807e4139f827a381b20ce83627e29f6a7e39cb67869ea279b8a767bb84be13587120169fb67509df66d49afe0ac810605c9f4a025801106cda2a28f9e9a06c878a7e09e8e2ae807e4048132750810a6bf8b224d39cb52c8c07e04c802a40498f663f9f8a7e38d9a29d8a7a29f830e0c2841a7f68d4e24e41b37e19e6e7e09e8e2ae807e4048132750810a2de9afe0258b2206c9e7d2c8c8d630e8b2221a9e9e3e98b120fb9321413cd4a01f90128424e1f5e591bd06cdf8606c9e6e016a30241340d30029bba0344d4b7a69c0a35283ae76d4d4b7029a2a7a698f663f83a27508112352831e4284d4b7a69c0a0e89d4204498c67a78ad268a8d4a1e28e1e79f901201e80826d49e6e3179e8e427a389387c78a0e89d4204498c67a7805663d98fe22590966bf80960388e1e380a382428dcb61028241425c11263199fa1048ba68668e41352de9a2b48d4a79f901201e80826d49e6e4278b21352cd4a79b8daf0209011352c1b27a6883a5614b233178c3a7a39e9e1eba38924ccafa8f844cf1e887290b9caf685241b31ec87a67a3945a79b414306c814224c84ce0b9a452471825a58c9c310b9de9a76d82e684244cf5fea08629280fe68a9e9a5e58b223529cb6106840a1799d4236b9f6a1339e6e6079ea290f88fa3b6c4ca6d44daf0e89c09352c31e0ce9c0a34cdf827a34b2368a8b2275083a27029f827da9e8e8cb95962ed95852c8c3ba10284121059cb66bf9e9e2dda3824378e7221c8e5a79f8c5e7a3930a79b9f6a5c09c0924cc1b224c8b2226ea4524714b2363d98fe84289c3044824124ce08629280fe123a09e8eca2b6295a18e2538c5e79b96e67a389c28cb922118ccb9a49642e70eb9c0a01f9c3106cd31e05099924c7814206c861e4bc8682797936218892b106cd31e05082e619a81b28a48d4a15ec4c280942e74bc967a1239db5028cb2202882e50dfdf0a425414324c824e050a09e25396350c4c07a04c414324c8312650831224c81420df861e48a437f18792f1050c9320c4a166050815605280d634c431324c831215e9db60df86321849e5e76585264a39cb60f483be5aa457b24c83124a386321849e5e4b493628e391fe4288d367978472498857a78686ea1498eda72d9fc20f88dad18cc31280092f1126c06a42a437f84d831318c837e76d870a1e6849a75083127cf821231a9e9e7ec94a90c4dafe0c49f310dfc6324f8837e5779d4272d955e4a353e363d98fe6bf9f3287f894e1e693e272d83de428431307d83d60f39e9e0c49cb552ac3d272d547f062804918cc68e797861218c962257c50a362d9d4118cd66658e86325834d3342b90a124cc93234c524b4b180da492547b49f80da4905383487927a04e92e948acfb216a9e1934cd64a83da2b68639e6e48a8d32530522b8ada18e79ba08653996f932fc1b639949334c7a086292a09e88489a28639e6e24c89c21229db61c380fe68a96f60839b521359c0a0d08cbe49949c30599afe01b922a1c9950d24cca4a82789a28639e6e25d8a56884a08652c94fa52a8d3624c848a76d870e1c2855e18280fe68e9a2a8cb835e518493379b93820599afe2709db624c8c5e03f9e5e7a3a32e19094794c7d50a48c5283566926548ad28204e931d270c06e488922a489947e0f589c124cc6ee24c547f51e872651f550b4c99359539c29a5bd4d3334c92f552cd4f2539950952ad4aa52c56fb489806e1c992215bdd20216e91f1543c5ba4c454fb53e950e1c994ed24cde1a0858931126c3be0f183ca126564b48c9326501540f697a00a28093eb01a89394c9c5ba4c953834e1938a1c993814dfc61a4864617185937e486861a48f537f5ab937d185d3ea6d0990e18b80da18553eb5ab940e)) (q (ReplayFast.packedGroup 6 0x31c80d2004811a2139dae6eb9daa0b69ac22b480560f59f3a71943d700480d20f545b31f0a4390f5ddae61c98762d3811209084328b38da249b42db76a8b7661c98762d381121b982da71940d3004811a213885a20a870203485b26ff9bf26a68b762b383d61969b662c7800a121ce723a08e023e48ed63a68bba2fc8dc6121465b00497b22788b4e044824210ca2ce36886c21c292fd16cc0120eb84ce0f5865a72a85b2002465b21683ae79a80122b783d60eb98da01589e22d3811209084328b386c21218e9e39782d1144c70a09f921d034c70227888962d3811203497b26ff86e62dd82da6d940d31c089e22d3811201583ae63698de6359e6a2b786e672a800a0348e723bb872a1e587aa090800a39e8ed20f48136044843e1b5a2ce2dc880e2f886c20e28fca16b8f2e197865a07685123d546e723ba30e1b9826638c411b0468c691ccc7ae2c846e710d95a9050d45a79a411b00481420469bae76a9dae0158ad21b99daa76b8b7661c98762d381120b6c6d6090419b05b8199046c142004811a0b647037a483ae700411b2d3901201e801604480d221a81191b9df3a6b046d72c783ba10fa3ae39da2cd1aecb1e436a3ad0b6c2da1ae9af221d9e9216ca3811aec3ae700800a0f485b33808e9a1b98485034cb4e16c9e9200283d20348e822dc8ed60e18a6610f8da28b345b30eb9c022dd80d1046c11a09d43730dc9b65164e1ee09be0be36441430048b4e0509bae6ff9c026d98be66a683d609b84328b38da216c426f2cca42e0c2a43a2f5953200b8bb63878ffd050c0122788b4e0dc8b322f984ce050859210ca2ce09b84fe1c2829209f86c651745b338795c62ed95a1164d87227041430048b4e2f984ce2cc89e205084fe16484328b386c21c2829209f945d164c1127cba42e90ca43a1489f91050c09601583ae7839e921b783d60508485133dac20eb9af10dcdc660eb9ca909bc7027609dae7668da21ae9581069d26e4938dc649a41433a78e228d9401309b80123088141004c26e05080127a685b27a38aba20a84b675082b22de84ce70283727e29f6a7a89e6e1c4859268a8a9e72d8b1a06945937da9e6e0ce83623f69cb67868eea40284d612f8e0e6d49df6384922d0dcc4ce702807e12d9d422de8aba20a86d668a8a9e72d9f6a2c69e6e0dc848e30e9e7e1e8934a6bf876a3e890a90dcdf6a79b9f8a7a88a9e72d84b675083ba4ab842a6bf81063938e721648eee0dc8aca3b68e111b5c4ce702882a1cc9cb630e9e7e5788faa3bb8fda1b5473303384222ce830a7da809279ba32e3f6805a8c045b309b81427a69f8270284cf91984b7105a2dd0aac5b23f6426f09ba45209b801270287327a382aa72d885e21884b679f9e6e3be87a23ed858d12dcac620a885e2189e7e79b806613342ab7a787327a38b127028ac609b8142004882a0aa9d42217886279f9e6e01987a21ca8eea3be8f6e3ed93fe2d89afe12d93cd0aac2aa09b473309b8c4605042cf2b780660c7809a1e9a2a28d742ab050840a26e426f7a78142004882a7a68b7609b82aa75082b20e89c0a01f9f827e2a3e27a39ea27da8ab62c49e6e1c482ce1cc81a672d42cf79b87127a69e9e7a39ea220a873272d8f120b3809202780fa6bf9f724aba2951ccc0ae82880f90aade9a2dd882a0aaa4268f89eee7da9e8e29e8ab62c09cb679b8b1267e9ea20ab87126bf809e0fe82ce069c33678684d612f81a66d442cf0ab8b122dda35e3c98e723e48f663278bb90aade9a2dd98f663f9c0a2b4811209084121029afe72d82aa7a3832225c42ab702806a04498f663f82421029cb62c784126bf809e1039e5e0ee8ad22dd882a63c98fa2a882ce2768c5e1f892ce79f8b2a21c8bf63f48fce37e8ef23e482ee2ee850e144850a0aa9fa679b42ab0aa87121cc872a3d9897e329878e34b8c812a8cad22dd897325c8aa279b49730199f3909bde9e7a68b76004882a68a89722cb9d420ac9f827a38aba2c49f6a79ba32e09b805a3da83627e29e1a7a884be31f9df52cbda2a7a68b76050801220a9eee72d9f827a38aba0ce826e2a8d8f663f8aa125cda2a70289722cb9cb52a8c85a2a89e7e5709afd2cbde9e0c79e9a0e89d420158ad22cb9f3a6bf4b2f05098f663f8aa310489c125cde9a25c9c0909bda2a09b9e6d25cc3a27508112050840a63d98fe09044b710780a68a59f7288741a777d8aca31fa1e5050c1a69148141069c1a625c9e7e050801270284b67a391c62a896d621889ba72d9afe79b83ba207c7a24a244b70508c1a069c97279f8142069801222089327a79db620a98f663f9c0a471886279b80662b784b67a38346088c7a2088872912dc85665487c22e482c226e811201a88622b884b611a80a609a9f9a7c98d462cb881e8f244b72b882c226e80ae8ffa44201a995209a84b525cc97205046d77da9e6d050cbfa31e8bfa05081a60049e9a7a38aba76d807220a98f663f885a79b8c6a84281122a896d68b78b9e72d9afe0e2832e) (ReplayFast.packedGroup 3 0x216882a0348b4e04489e21ca97b26ff99666fc8ace09080a21e39a9a0ee8b766d98b1e121a381028cb4e04489e25ec82420ee9bfe2169bf22b387122dd97b65eb884e20a843e1b9a2ce6d98da204682ae2c78bf26fe8fd23f38b5e37e9f623e48d0e33e8d020b880a22ee850a1438d56320472b21683ae6879e6a0198ade1ca84ce1e3c27a31a44cf1339f3a0dc472b2d3811227883ae636885a79a884e20a86e60dc811a7a0858e1e2a21d163cade019872a7ff858d1b5c0a622d88ca057a0fa84a465f5e58589196c0d20f5cb4e404806a0b6d9660eb9a1d046c7de88740d3))))) (q (ReplayFast.packedGroup 2 0x8b389e22cc84fe2f984826a68292144417302b806a05c427b09e99660d79bf909ec3460d09a19034c43290c40a30a383420c5998d019c0d202899d231c811a76a9dae6eb8ad261c98762d381122168242767806601a811231a827a133843e1b5411b01a90122d340a331c8702004865a) (ReplayFast.packedGroup 0 0x2af03383d50a3cb4e01980a209e82da0d083566f480d2)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,14317174956040),(2,20218437193225),(3,31586864777),(4,67174460),(6,25546276491),(25,4620076140446382120),(27,108628),(34,32935873173),(35,28507736741),(40,5851894030295593),(47,4439367835568381575),(48,4439649723683007655),(49,14321487269511),(52,16037322249895),(53,105667),(55,1024624368480483019780),(63,52506761),(64,28641955993),(70,8317554251600444),(73,27702433451),(79,3591766269508623),(80,4259610052579592252),(89,27694546063),(90,7045134865944585),(92,7825389793922697),(93,59085505),(94,27694540431),(95,8601641915870372),(98,93843),(100,4060003876428070425),(101,2310320030256750106),(102,18986311887364),(104,8536936703509),(105,33873265192),(106,6836921314907270),(108,13758009462793),(112,28636689046),(114,7507628783387807),(124,4088545417140809),(127,6838365632402564),(130,15731028520),(132,32126883471),(134,108180),(135,59087553),(136,1025689331948080877572),(139,24736245896),(143,31868692145),(144,15283955259018),(151,41756302),(152,25543126155),(154,6838640511356036),(155,4620603913292317858),(158,8174062588158505),(160,10066995192540174),(161,21381065870),(162,17207031053978),(163,2365478983908567578673),(164,25543126158),(165,13078081645710),(170,970295056187289522185),(171,4258587776819427377),(173,31327588998),(179,1025256141130255059465),(180,20079519484420),(181,32808988850),(185,31863181509),(186,10351222039006726),(187,10351222040579590),(190,8139638313653380),(192,24473325190),(193,30917876903),(194,30915776134),(195,30917873286),(196,53553802),(201,8175442374234153),(219,5851883828957705),(220,8315628764035110),(223,28671613377097),(224,31455796395),(225,31452649098),(226,31455794826),(227,1126084921271727211224202),(256,6903389177123722254),(257,2787442124183280833038),(274,25684168335),(276,62738063),(293,67224275),(294,39919241),(295,14315832778760),(296,13357122403989),(298,56966798),(301,62743211),(302,16655125669522),(319,15835324567191),(320,2003119356790968836),(325,9023997977327673),(326,13357122403994),(330,8846147426546359),(333,2051487104609281724054),(337,13081444705446),(338,195449),(339,114353),(345,13218607034920),(350,49115827),(354,33881686145),(355,3699591431343653),(356,4620603913695495330),(357,1121344577336142238944393),(364,7825388855975083),(366,8812358572575),(377,25550480554),(378,13479879285156878),(387,25953136303),(388,7894104549655103),(389,3609647904406404617),(391,34410421919),(393,25012239903),(396,3715372465949807144),(399,12805218008616),(407,9023447166449281),(415,25146769049),(418,33881653800),(422,7224147856911),(423,13150432353326),(430,2003333144297623049),(435,8354667478227141),(440,34418290753),(459,8177296161661481),(460,3912690118434313),(461,28642218681),(463,28362481289),(465,15696548434117),(466,28104034969),(467,27017947271),(468,15696547383940),(469,8142874722520726),(472,34013026488),(473,55915125),(474,23395376777),(477,61186757),(480,8671741968469127),(481,8317626470469257),(484,15489718126728),(486,25954172462),(487,6803665254698661),(493,1182775522677467684920),(494,2996110820121608),(495,558200063828146558086152),(496,7825388855981739),(504,31329710729),(507,15970888681608),(509,4403832719413408364),(510,14179610992262),(513,23381431069204),(514,2198338930803937926692),(517,7226772282758794),(519,1894366525462956559),(520,14321486208139),(521,16451657373322),(523,31858449579),(524,67238613),(525,32002907853),(528,1611509854265965989365822),(529,8527906587098770),(530,8636469107268169),(542,2292234987059063352),(543,9023448244117647),(544,62496963),(545,14321487285390),(546,16383207117966),(547,16383207115918),(548,16383071587470),(552,2292092596138572814),(556,6849983638756688443),(558,59091661),(561,59087561),(566,4403831274281687125),(568,16655125669509),(570,25818378295),(575,11970670340647492),(576,11969020535539732),(577,605636533943530016765972),(578,14868009003144),(581,60141781),(582,29046966420),(583,48318100),(584,32805062809),(585,32805062804),(586,6836921584397956),(587,2310318100881637935),(588,62212745),(589,29046966437),(590,17209720674436),(597,25684432527),(599,4476743217087007),(600,114340),(601,8809446384152196),(612,81492),(615,7895063665613336),(617,14863981638165),(622,62217387),(623,4186670920545378345),(624,29851475115),(625,26883461766),(626,3429221338489839143),(627,31870799048),(628,64321203),(629,12185803234954),(631,4186037739807865915),(632,31733932196),(651,25953922713),(657,12393708111573072),(658,67224265),(659,59093200),(660,66437848),(661,67224272),(662,34418831568),(663,66422459),(665,25168269057070),(666,4185192348230111782),(667,20280848440360),(668,7011619336587609122),(675,17350252669128),(676,8354667072948872),(679,32124522121),(693,2310249386641492024),(694,20081801185813),(707,12393708110519885),(709,7471614260455481),(721,4638372159576444070),(723,16241463478332),(724,2003299475244469769),(736,3357093644141876775),(742,4406372997044809),(746,8812479994763946),(753,2338024973927742795426),(757,23398796933),(761,44912271),(762,4185542257601958439),(767,17281662946454),(768,8140671397224086),(770,4566489796305585314),(801,17350524250294),(805,16312470165130),(808,33611420826),(811,2292234987869616190),(812,28506688165),(813,16318115456154),(814,6556823548657215),(815,30115183765),(816,34426185429),(817,8530729728574626),(821,3507191623460580272700),(824,6777925768231027255),(826,34021153467),(827,33886689996),(828,8385296055686671),(831,4186037739807864891),(837,3500503713500957828),(838,6768205724679711),(839,4439367835569164935),(840,9055672137183280),(844,8636833399130786),(858,8354461990884038),(859,13378874294458428),(860,8882776784849044),(861,6849983777409644604),(862,26267918565943),(866,1211263736783643930110626),(873,13378805574976060),(874,59093197),(875,53578411),(876,13449243307596862),(877,984165112332262958710294),(894,203559),(897,66427587),(898,3681703570264342592),(900,4618383304041723963),(901,15696548432516),(902,62236869),(903,34426181803),(905,207625),(907,67224145),(909,204565),(910,28642218644),(911,31721608356),(912,27702418575),(913,32936921749),(914,21381067406),(916,219935),(917,4620287241299982344),(918,201509),(921,30115183768),(923,55939717),(929,59091664),(930,4620603775853364386),(931,8245949616123941),(932,188203),(933,217903),(936,14937676148390),(937,116901),(938,1173624208233972661308),(939,6904022703861952553),(940,27694548623),(941,8812409389675691),(942,6837817086647940),(943,15418966473280),(944,23384653361749),(945,7296518385898628),(946,30098651768),(947,32939022533),(949,208751),(951,13238136257932841),(952,222017),(957,2364179410627099641865),(958,207685),(959,208709),(960,7732335187937758230),(961,67224223),(962,261619953289292855430646852),(963,2292234983697579068),(966,53565065),(968,2183831177381321289),(969,2165429058339360262),(972,4256613390003505724),(973,207697),(975,31734471363),(976,8313696806793753),(977,55932569),(978,24607800986),(979,1792636978496113550468),(980,7444104811786046486),(981,7588219999861902358),(982,7519155002404807706),(983,1127200186143294134810),(984,6903813594526815258),(987,199535),(988,208745),(989,215929),(992,7894104565923903),(993,53304491),(994,220001),(995,8174891275718697),(996,201581),(997,6767926818665001),(998,29039080084),(999,6597816280586419758),(1000,50675353),(1003,25682597543),(1004,24467505721),(1006,4186670233060135433),(1007,2180901626364667392041),(1008,1016519721563463126084),(1013,16449637537418),(1014,22279223282185),(1015,13081847623334),(1016,4477021459104336),(1017,23376050819604),(1018,7894105639665727),(1019,22280832846357),(1020,13449243308358715),(1021,25549696675),(1024,14678217186379796),(1025,26268053304887),(1026,32128201383),(1027,31858448010),(1028,53565060),(1030,605636534121101682309176),(1031,13449173369910831),(1033,2996169749554024996),(1034,16864779538629),(1035,605636479971047367548990),(1036,4511584128113225),(1044,33887213268),(1046,31184733832),(1047,8880641364999695),(1050,33856745537),(1052,2365586930112693301290),(1053,15490524221588),(1055,30254930120),(1056,4547096048613757509),(1057,605460784626970627185226),(1058,1182847685960446284344),(1062,34016174273),(1065,2292234983697578009),(1066,20438651524),(1068,17351061132474),(1076,26218151055),(1077,17209721459866),(1080,1173569424516829970999),(1081,16246161098813),(1082,4620000817442748977),(1083,26894234249),(1084,55624285),(1085,12806295944744),(1086,6556962062936196),(1088,17347155686554),(1089,3176526895751386153),(1090,34426181785),(1091,8881056501002869),(1092,14317318129744),(1095,4006810747964042377),(1096,33887211220),(1097,4205392174315573398),(1101,1182883606523214594607),(1102,8918856259699354),(1104,3501490389229839492),(1105,16662251265698),(1106,3068292482136298511),(1108,12117488454693),(1109,6204154121833508),(1110,12668050688056),(1111,3910212324706831),(1112,17626191977643),(1114,1959036858785806447640),(1119,8531072650925706),(1124,31457640107),(1125,16451926592683),(1127,14321487285419),(1128,9023101423935663),(1129,17626191976074),(1131,3824198903642782804),(1132,4620604940991431842),(1133,30115987585),(1134,34007774905),(1135,34426156203),(1136,17626205094576),(1137,17615853013120),(1138,17347424125057),(1139,8596684685730341),(1140,6204154114495013),(1150,55918233),(1170,13768875061769),(1175,32810306185),(1181,59081375),(1184,7895335326208031),(1185,32936923333),(1186,3699313055910415),(1191,12806291751487),(1193,17209720673429),(1194,5990697171964953),(1195,23802486409),(1202,6777926045398510136),(1203,24869933700),(1207,17622161227813),(1211,8050397425685),(1218,3842321375841801),(1225,7895335332790303),(1229,17209720670874),(1235,1895035234288410121),(1236,13357128957589),(1244,8918513877615778),(1246,17350255041236),(1247,6555167948570142),(1248,7261198185168911),(1251,95765),(1252,21237908033),(1254,8877339876557336),(1255,8918919739434642),(1256,17411173078170),(1257,17688741645454),(1258,4293417954743442986),(1259,7188073526886969),(1260,6204151678650900),(1261,6204150064892424),(1262,1895035233885753860),(1263,30115168808),(1266,4042486458249157696),(1267,4619860081033377833),(1268,16383207119558),(1269,1885177189232777915416),(1271,8601228251555948),(1274,17209720674441),(1275,15416550523438),(1276,188269),(1277,4477021452532756),(1278,59853461),(1279,12885122160547343),(1280,13378874296015425),(1281,30115183736),(1282,7894102416882237),(1283,15283963134617),(1284,2253823276285522374697),(1285,4006810749037784198),(1287,33888783034),(1291,23395376774),(1292,174927),(1294,30089970225),(1295,13238136269205017),(1296,22967089928777),(1297,6777925769841639991),(1299,2165429059816541711),(1300,114368),(1306,3102076522762760),(1307,6415534148846143),(1308,3320497155124253221),(1309,14872048930981),(1310,13767261303305),(1311,6838365628992644),(1312,4006599370886444715),(1313,9023509438744704),(1315,8917958608647858),(1316,8530935485400226),(1319,17411979964079),(1320,605636407174237379393055),(1321,13287734988425),(1323,4186670233060145193),(1325,16038530471562),(1326,27422297957380),(1327,34007776440),(1329,17351060321451),(1330,8880215342479912),(1331,25550470806),(1332,8809174864835733),(1333,27296102066),(1336,8811376977467034),(1343,4259610603434644617),(1345,8811376986659482),(1349,4293630996130062383),(1350,23385375281),(1352,7893829679628327),(1353,26218415263),(1361,3429218514818857009),(1362,7444245411029359130),(1363,66437839),(1364,14320815146638),(1365,4259643996797225020),(1368,8425176210953895),(1378,48581274),(1379,6556258869206059),(1385,22962928652814),(1388,31049995914),(1390,67224148),(1391,4293912471106777135),(1392,3912760448536079),(1395,31860293291),(1397,29976777892),(1398,16312468332715),(1399,24473325199),(1402,32944540872),(1403,104583),(1405,4477021452532792),(1407,7894516875165742),(1409,4294759441364491396),(1412,17340695888430),(1413,20075358734852),(1415,2688657583746099768),(1417,2180830556965990666372),(1420,78981),(1423,5769115597764849705),(1424,4547100730407026746),(1425,3607389908947193887),(1427,66437837),(1428,7895059511164969),(1430,32798240409),(1432,45700773),(1435,4618382748631463471),(1439,8880231465402952),(1440,14113043211438),(1445,4185541234463371824),(1446,24736239749),(1448,23370949160),(1449,59091649),(1451,13769681941001),(1452,12599466743455),(1453,9020487663181977),(1458,8178677569393348),(1461,62740111),(1465,53558934),(1468,8918445412403338),(1469,7188074471636504),(1474,8881057728362565),(1475,24206461151824),(1477,61437099),(1478,17622435459766),(1479,32125832838),(1481,31998186697),(1484,7473132550814789),(1485,30110450222),(1487,24473325193),(1490,34410428079),(1493,4295601049061874729),(1495,17209720673439),(1496,55937177),(1501,17415879103675),(1507,17622162819200),(1509,34426181819),(1511,17624046330027),(1514,17618138128559),(1520,2236207170378285018262),(1527,34426181787),(1529,30115967007),(1535,17624054727352),(1537,27836125871),(1539,20079519484425),(1540,5372203513187933706),(1541,59091651),(1543,30254925989),(1546,4294230028402379918),(1548,59087513),(1553,4294124750027431051),(1555,104643),(1557,25953919129),(1559,6486524062937736),(1562,34016176833),(1568,8882158309558420),(1575,26267917517371),(1577,25683385492),(1582,49903267),(1583,14595412521561),(1593,23380216818196),(1595,6768202503454263),(1600,2292093904227692564),(1601,8530729332989095),(1602,3176526907431739439),(1608,32125836455),(1609,8883120382239892),(1610,50677401),(1612,31318429318),(1614,2996169743513440806),(1616,48062111),(1618,196477),(1620,62223531),(1628,14311925762056),(1631,27020186634756),(1633,8531073467243687),(1636,49114783),(1639,34418802329),(1646,215893),(1653,3753480931387678761),(1659,213885),(1675,15973171958408),(1677,2365369278208000687145),(1683,2143575159334322085929),(1684,17212542391450),(1686,55915673),(1687,79001),(1689,59089095),(1703,8315216172996622),(1737,3176525669672703001),(1742,4402422453604756033),(1745,4402421487757457456),(1749,9020688169978373),(1758,59091573),(1772,25010984591),(1783,4185825808144715817),(1804,14043917932164),(1839,59091657),(1843,8812203231239339),(1889,25549692993),(1890,59081369),(1904,6977933679333511),(1918,26213925441),(1963,66437785),(1978,8811376986633348),(1979,23801450149),(1980,49888918),(1983,31729752772),(1984,34021169339),(1985,11687544483519044),(1986,213845),(1988,27026076295),(1989,13353362459780),(1990,16455554409626),(1993,1107159247667671765697690),(1994,2125489689979423114394),(1995,33734350474),(1996,41757838),(1997,15489719176334),(1998,2003119425784651268),(2001,4620283667886166536),(2003,33611404939),(2004,13769706647624),(2005,26267918594622),(2006,13449243308622391),(2007,34426189005),(2009,53310635),(2010,101029),(2011,1107140440107862285173914),(2012,31998188233),(2014,4546392705315143743),(2015,14661984791688),(2016,119461),(2017,27432946341),(2018,125605),(2019,59853444),(2020,33604335282),(2021,1921456566119264700936),(2022,8812409389685402),(2024,34426165947),(2026,109210),(2027,31319215759),(2029,30916562575),(2030,8811376984807051),(2031,13353362199686),(2032,211839),(2034,31855302282),(2036,109243),(2037,1163494918183321801921668),(2038,25550483114),(2041,34426185915),(2042,34426185883),(2044,34426185971),(2045,52265625),(2048,50687647),(2049,34016178369),(2050,50672264),(2052,64063572),(2053,78869),(2054,64072345),(2055,7444104398663094806),(2057,95892),(2058,95897),(2059,64320154),(2061,53548169),(2062,13219822910619),(2064,213819),(2065,2364718857424806908424),(2066,16387099433670),(2068,16452052139151),(2069,56716953),(2070,59076249),(2071,27836898958),(2073,28636704409),(2075,3736206782845764762),(2076,9023441791942712),(2077,34022742245),(2078,6836922120737924),(2079,66437833),(2080,31998188174),(2081,67224217),(2082,26749511816),(2083,2364142396675182580260),(2084,66431641),(2085,31730014915),(2086,16383207119502),(2087,67224280),(2089,25144671894),(2091,12875286273671),(2092,8918308121838754),(2093,6768549737348760),(2094,34021169307),(2095,8918925657080994),(2096,17413595304644),(2098,55930521),(2099,2292234987866716216),(2100,6556962062936210),(2103,2199312553989791882374),(2104,61723336),(2105,67238629),(2106,39916166),(2107,7261187830223424),(2109,115401),(2110,49888921),(2112,17350255036565),(2114,9023440718200892),(2115,3735817413582200452),(2116,27836125838),(2117,13449173777284155),(2118,27432923273),(2120,104084),(2121,8601228253128764),(2122,13764333998724),(2123,13770376155782),(2125,48053902),(2126,6849983639568040508),(2127,53550724),(2129,29039080072),(2131,24742808212),(2135,17418830582468),(2136,8670293209736358),(2137,41759374),(2138,2365369490687534592009),(2139,64072388),(2140,13353360624772),(2142,3500961729889246852),(2144,34010923707),(2145,16864778488452),(2147,28507738309),(2151,56732293),(2160,43856009),(2162,33737497771),(2163,61430955),(2164,17347414390849),(2166,9023172426686639),(2168,32122949258),(2171,34426180325),(2172,3500820990655270020),(2173,13764332950150),(2175,49888910),(2178,67224269),(2179,2310249386641485844),(2180,67224271),(2181,6697905175475338),(2183,52502153),(2184,30106267768),(2186,4294759446740548746),(2188,47772279),(2190,28639063705),(2191,34410429623),(2192,2254760660663847146026),(2193,34019284100),(2195,34410426015),(2196,6777925770117415449),(2198,14250881662618),(2199,33737496202),(2200,17411578094746),(2203,81556),(2204,49888915),(2205,34022726337),(2206,15969947823752),(2207,25550470798),(2208,17205822317727),(2209,17280318675652),(2211,17419644029605),(2212,17618139177119),(2213,27694538374),(2214,6849983638758520891),(2215,12393708110518857),(2218,8388202041269919),(2219,8601227446249580),(2221,67224277),(2224,15418168782906),(2225,8175853869495859),(2226,62212740),(2227,16243344099390),(2228,6697148184820784),(2229,6203733590430247),(2230,4619860497108357181),(2231,62741675),(2232,15966585571432),(2233,4185825804378198565),(2235,6795940444041697372),(2237,31328406153),(2239,6886012574018337839),(2244,104611),(2246,64309914),(2248,26887393924),(2252,30106267688),(2253,14177456166025),(2257,52784793),(2258,8917963847602824),(2260,4439931887864606383),(2261,1211124733666630624385583),(2262,27690344070),(2266,4617889892538796553),(2268,109215),(2269,7893277783120936),(2270,15420593617996),(2273,6768549335750302),(2275,81561),(2276,12528191062582),(2277,31320526470),(2278,53565093),(2279,32123735686),(2280,32123735689),(2281,27694538377),(2282,3465319681634631223),(2283,10351839440555529),(2284,59088577),(2285,13449243308357151),(2286,31333126341),(2288,20080190573060),(2292,39917193),(2293,30915776137),(2294,33881653881),(2295,2254762350482360162346),(2296,59853449),(2297,7858231926880297),(2298,4041992640100859950),(2299,4041356228758388782),(2300,52500105),(2301,7893273883738670),(2304,12803062137407),(2305,22454276740),(2306,16808968735),(2307,13287603134639),(2309,12527377609257),(2310,25952346175),(2311,34418827417),(2313,61164169),(2317,16040144767620),(2318,48848043),(2319,14595412502537),(2320,31317642895),(2321,120485),(2322,48846501),(2323,16106311734922),(2324,121509),(2327,8808967501069978),(2328,49901215),(2330,9023439911321660),(2332,59089049)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28095,get4 s28095 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28095 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ab806a03e80f211b8b261e287c61f6a1662f886922fc852a31ec3360c89bd10c1c3060c08a760059f8d133d53a54d8dd654f41a32b281a231e833a7a09e8a6d284ce77c4c7b72a9cb26c884ce71f4c2b2b4835268899460ff9a0d2b4dc026a683fe6fb42f30bc868929acad229a4bfb0c0830600a95b105ac16a72a4bf36fe83a274c4be37a09bfe4a29ca92b4cad20c8833a6594b5f7a49e826ff9d366879caa2b18b512d3e0020c0a1fe13f87992cbc9722b483360ce99f12cad63204c4b276bc8b236a683a26ac42f30bc80da59f930d0f2c3ca8fd960a37496192b4dbfa686831e7294acb7999a120ce9c9d23bcaca23b9cae0f69d392b2dd2679583e272649737299b660d39c8123bc3f60fa9c4d1a5ca424a345130c795c113fc4fe72b9c4e0fb9aa113fc4fe33c83e26bd44ff74e83fa6ac44af6fc83a274a444774b83a26fd416b6d983a271340d3873848a1624067111865e034801205a806510ec7ae4a2416b25c8c7a2338696364897231e88c20359da681f8d42366843a2c0a0be2ce9f867679da6821851203f9d826748326344816910ec43a13f4447197a0862b28c7a23388d20349da676a806600484ae10e9f86767a2b61119db21369d8234488ee56b959e1c99591111cd023568b2642096d110ec3ba8218b4e6eb843a111a2b68639c666b09d9e4a287ae84699d112be08623388c22349daa12b9f8676780fe67487ae2c88ad22c9cd0235696c52c8c9a251d4ad376c90524488c1512bcb4e04484ae1554acf1ee96dd2b2c06625c865d155c5562a8d06a3768dce4db49db12c85ed21fc31e674465f0048696019865e3038c0630480d61c088274dc8d99197c01201980d21978aa276a9da62ae89da61c98768b79ce22099ac21c097de3668d9234e85122c09f1a7608d1251399867194827769887e209870e49984da3409db12a8c0660049f82276c4fe5e58701197c0121a580661978c0e02fa0e6162465f019865e0044827114a3a6719833a674465f197880f1b18589197c65e13f46e709b87011b0d6ba5af8dd65b046970ae82c22d344ff2d38b9e55540d301980d23648d3a36684fe1b086951b7c6de0c5832e6fe46df6d9834672946c30ae8d311a5c4fe30480d63038d922e58d9a2d382c24dc44ff3668d922e5979655597de8c644874fb95fd0f1ca7629e9efe30542f3482920637091fd0abe07a7cc429781e829507fcebe4be40d3034801207f821e1c041ff8828589034c0d207f806600482f230482ae0f186d61c043c703582ba019807e0d5a09e251894e1c383c61c243571c080110abc01201981fe03482ae0bcc2f231e83568e684861b5850e8e881a5121c07e0ae870282788c2251894e1c3870a03583c740286e50d5e052093958a1c342f32038a4a1c041a70699ab20ef9aa10abc4561c241a70f19149034c1fe01980121628a4a2038c7a23082ae004858a82180fe7e182ba01fa2b68e680d216a84da13582f2069865a12142f303582f285c42af004858a01981fe292880e31e88c2019880e004858a82180fe7e1a39a0ab835603485aa13684d612f84fe84d86964e086c25469e4e3409e590d5c07e03582ba114810a814824e827a07a09d894a7bc84d613285521a342af096958a034c3560ab80d21b78d1255e480f2c98aee2db46e713580ca85c45574bf880e4be41ff01980122d3811207f84af2e7a44e1c24213169a33107fc58a821855616a8a4a8ad80fe2d381fe2a3827a06941ff0628a4a8ada18e82180fe28c81120b08a5630a88c22c280d627684ae13c81c607f804a827893e251894a032855a520821112bc4a612b917d155c58a292a2b682180fe2d381122e78bde25c8c7a09e88c220989da1558c9a4488c1611086e655a9572559957a3c8956d155c11213d84ea09c81ae3f5a09e252894e32885561788c9212e49db2e78b3a558497330a8a5523bc3620cd99d2719887701ca405203cdbe4bd42e30b895760b8957e375957902fc58a46d826d02dc15e02d80bd060c18212e40670199f8231a47ab16280111e5d2ce1c3478f499926e3729261121da1212197091cad25a47d80da4c147038f68eca4d946e71b095451b5e08629280fd1b1d7de8c68d99196c35e0ca9ca502dc0b605741a31219a2665381a267a45131368d99143d612583a3ee582450b63a98c223e978113fdaf26b99a8a6be9ad2133cd5a06844876878d5a68943d70bc947d0f2e3ea57e437301fa13d0d5c372686835678243730d7835a67c42e34998dda37895b50abde0e0a3c39a740411b4ea83ca0f19af5034dd320e69e81019cb4e019828e034811a0ab9c668b59da631c987261d84850abc0d20b8811b04680d30a399d2004828e2d39bae019831e7198352769834a76080d291098762cc84fe6b08292766870a09f86c6487428f01989e20a382ae0f583728b583166fe97b22d38c72121c112090884e0ad87de029846a1f094b50f5c28e0ab82e32d380ae01a81120b080f203e9f7203582db06aa171) (ReplayFast.packedGroup 6 0x7897c102aca962cd8bfe02a8d1603c40c705a80b22d38b1a2ae808a1e28a6a2d88faa3968f92019812a004865e025848a1b0868a20a8d5260381a102cc066022865e30b9f722d988ca004a096025848a02c8eb213f9061022c0120229f8a02fcd9a1c0408b019865e025808a12280be031a43a2fe86625a085221c140c704a801204ba32212286c22d382aa30e8b3a6488452111830a8008b261ec80c649f930604e9221031c81203142ab2d38aba122882a31988b621684ae0fc8fda1eb8eea3be8f6e3f1925230283521bb9bfe7008ad26fb81a22ec8f9d068dbfe6e28b7a2ee40bf0198012197808a0af8c5e2cca09602cc5921c0408b197808a30e801201981a21c0408b1978066025808a0d5409f1eb858d022c48a04a8e1e36697de7e2808a319885a02c80fe8878276089849e02740b320a8a6a02c86c1022cd9a7d789fa5f78c5e0224097197809602f842212340bf004858a3669f8a01980be197809630e9f5e27e88661ce8d3a7e884b605a848e30b8b4e1e283ba10b842a4518b2632982c64a29bce6e285c241b426f7d78d3e46c8c15068df5e36697de27e808b219808a09d40bf019865e0258c3a82580121238c0e30180be0ae882616240bf025865e12384223038012162865e30e8012019a09630b812e7d78d9a27e8866861874209b8b2a00c80f9025c06600480962328c662da8b660aa81a20af80bd0aac2c202f41a301980962328c667e0801205a858a197806602588ca3199f8200484461238b662daa0967dc9f5e7e8826e27e93be0b188661f485420c79c026e29bce0689a9a1098ca636885c245941a321c9091027ce1e0688b260278169068c0127d79fa23878d3e34b8b4e05a84fe3448aba3c940e728e8e6502ccb4e05a83f22ae8b1a1eb82a9025c0660bc8c66216801204b882a197848e0ee87da08080b2106840a107a3222038ca62c98b4e0fc88d601680961eb8fda3ba8efe3db8e2a03983527009bfe2dd8f9d02cc7da01982f204b81a203ea21e02c82e21ea449f25c8756782831a6fe42e38598066197848e0049f5e7e88e1e366846e7e286922d393be1d5822a14a41a31f68066197848e0ee82f2319885a004849e2249f8a06d82e2068822d224c01229a82e11f6c066197848e0bc8c6622d80d604a812e1f682be106841e399824e0a547db01980fe197848e0ee82f2319885a004858a127ce1e3669f8a12783f11b0d72e5ca824223542f3019865e31782f21eaa09604a812e87b9f5e27e886690d89aa1f6a3ba07981de2a580490bcc65e12386c215080120bc806604b865e317801212386c21508892219a43636697de2448275224c9fa36482f11b0c06604b801203e80fe07986c290d8aea497890e16287db2399f5e27991251b0c0661978c5e004886627e8d9216245431979f8231780120199a2200188d610384123879a0e651a05e36888725a796e237796d90ffcc2a7a19aee0ff9e4d146d47a47744af02ea295127cb4e05a849e2d787ae687449f4c2889265943f312b9e69019c066004851a30e8c2e0fc8bf2150848a12744cf33c87d9127df6a12d807e57b81327e3810a29d8ab60c286c21339e721279e767289d2e6ba9e620f793091b0c0f203e89b67fd87e5133c7ee1b09d2a7278aca6b983de13346c333c86c231e883a74d9af272a934e68747db79987b268443e70f987d933cc7a21e99a1931ede8220e9e65068df6a13584be0684bf3004806614683f2150848a57ba39e1228c2e1a284b605a8b4e1d583221bb9b8a6fb83da1434543004806615085192e5ca424984abb2ae8ac66ff4b4f2fc9e81150c58a0fcd7de366a31a15043e70f99aa20f69ab10f9c3f20f99c4d150cd9227989f2150848a57ba39e30b95ee2ca806a50380f12caca6a1e348d76599a1e224c3a266b47db6b89c9a0f79d251d5cc7a25c45433648b96366848e613a3123039371146c3563669f8a0d58d9227e97960198012146848a87295ee33c8c662f88b4e2ca83020c28b4222488d688f89e627c86ee15087561f689b6302a3312cac48a36497968728be234f8d9a5f78b292f8d5ee042942e04c8b2f01ea26d2cacb2a57b848a2c98b4e2cb8ca618f8a6a01a80f209d82261c14b2f05a95ee12286ee1a78d2e09d807a1348b2e03e878a2f892420cd8bf12cbcb2e617a37533ccd925e5848a87295ee5f78c5e64c8b2a1a584471119e752cac4fe0428b29302cc0a6fe99660d89bd1302cc0a0d2834e6864c7f54a95423749535302de0a0d499f11a1de8674c83ee6bb451b01980120d5979646f8d9234f97de613848e8c48c7e87b8c5e82f8c0a4ef8b32146846e33c8d0e859868634b8d333e58fb24bd4d2f6f48e8e7834cf333ca16682d4cf3399859e1a4451b8c4848e57b984e0428426146815d31fcc6631f848e106841e36489fa3668d2e8598292870896a22488d633ca27934bd7de343ccbe09d4cf320c8ecd329dd266fb83a27944c835f7a02d31fd5ee5e591be36493be05a848e0ee8a6a)) (q (ReplayFast.packedGroup 6 0x46f91c5101c476101481b1459e1908ec94208e448712d8485205c81a20547db1f69f5d06fc89a06f406736f806511fcdbe11f47330d78731204c4825a8408b10d80890b9c8620b9480f2ab95251fee02643e47db38191b11f3c33a4ee47c745491551eac156035a179003c00e76d479736e800d03bc9b603b478722992e1196c482196475733791351cecb3a31d472f109845631b44032fb84028bf46eb48182a64be468b4a581564d0423b24f82428729f4d06fc726285868903bc59e07a81be03b82391b9c8021d7889a3d48f1620f46df25f94691b0c89a5528f167c1469782191e91a2c75e3f0454b32a8a1a4b2854a8a6452b4a785291a1c1ce01b45971659449197c29a50940d304c893a042895a7cc40170058036271401727180d2005803202982ad196c5621ba45974e585ba50a459381e9ef1163ce0a4bd452b14aa3aa58a45434bf8487121921d14acd1a14a453789c914114ad8ee525452332a806d143db7a01b44ff22e907d12dc62e4df44af4e6920112ad20a0a6923d127c8ce3cf8c1e220448719192c111fc98232a8a1a241447b65283c9117def22538a4d0f2ca1a33542e312a8a4d098d2020a6923507fda6622341634c480da48040a35bd91d5019ca1a32a89824064013004800f02881fe003841e123800e01981fe028841e02e82e23088c527ed95de29d8a8a2d08bda4f4816605881fa19c82610b8c00e01981fe028841e0f241ff11780a200380660b8806a04281fd117c0a2003854202e993214a42e31c3844a1c241ff8918589003c48616282e202881fe11e973e003806624c848602b850e1a2847e0e08bd611780f111fc0ae64c8a9e11f8686529834e56f448702882e202b81fe019847a8f5973e64c8b422f48c52123a1c2031a23a26d859511ec0a20b881fe019a3d62ce847a529870d11ec47a12142e30b887010d5ca7612742e307f80a20198bd20b88c46308a45257b83021e383565cd42e30198bd207f80a226ea45257b99320c2827a2ce811a0b841ff05a848a07f445f168870507fc1fe16284ae019a45202882be07f93be09e80ae83a806a14884b68918bca0aa80420448d4234ea0be85991460bd845d07fc4ae028806615080ae914806a83aa3221e584fe26d8c7621787c63c6846619b830e2cf8bfe07f868a12d852250541ff891811604395d607f8a0514cc53214d454312b852b019a45209e878d148c72e61c44ff11396b65c744b763498760d197b912bc16a1c080660288c462f495ee5eaa3950dbc36e5a1449f2a28bd911fdc026a683ee6e2436f0db88a6227967111ec9ba046445f1a484650aacbd224e426f74a9b2a23e9d3d028c0660aa893201980a23088c1a09b868a0aa806a02880663068c2209b8bca2f4a2463c6a312042811604395d607f81a62818d3a45182e10aac0660288c1a30882aa1e34453463917a370918510bc2863994423093a0390ffc71a1c79551068cb92108882d02ac1a24cc8dce37496cd028c06691480a201983fe02a885e31d40d300aa1f502ac0aa01983fe2f48b9203443ff01983fe02a80a23c68a6a4ef40a3019a452028416b05a83f30fc8dce37893610e0c66219b8381028c06602883ff0ff80a9028c0a2019858a2f48f1a02a44233509ccd0ffd9525d289b9028c06631180a25e780a9028c06631180a24ef43f34da8dd24d642ab0aa9c660aa865a66340ab02aa452019436f59d889a5a441ff5ec98720e4800102ac36e02a81fe0199242069868a0f2cbd22f841ff07f836e02a845e0ee879a084870d02ac1fe0db806631480aa122924102acb9602a42db04a82d90dbc1fe01987022f48bbe2f2836e8f980a209ba31261395ee01a9f1603ea2462d98cc6045a0be694436f3118c52122849e52b86ee23b869507fc36e0ff81fe31f842211e924d07fc36e0ff83f20f2842211f81fd108dc6673883e276b43f3019836e0ff83f206984850ffc3fe4ef426f1b79c668b59da5028c26e0289c650ffc0660db846216283f32f4810a80d826e4749b650dbc48e0db93be0198c464ab8a690dbc48e0198c460db9aa26a69aee0c893bd0dbd3be0198c463148a6a01a94ae0fc887229090ae0db93390fcdcae7a18322700436f581a05e00e8131046c11a545427b09e9bae6748352769435730285260ff42f30f48a6e00241a706999090b8d53a54d8dca55042ab2fa832e0ca9a1909bc0a221f9bad068d68e5a18dca5a2416b4bd92fe37292f1056d5de80089d5031c06a8c840b37409e0e0e89bd102adca274b83e279e4097025993a7204097025831e0db9bd1025d9660c699f1022c0ba1fe406702a82be019808a232a0961978096122801202c8c662ce826e1c040b3019808a232801202a82be8258b6a2d986e502ac06602288ca1978096122812e02a9f827da9f8e0f18c6502ac01202a8e1e1c040ab1978012019812e04a8096122808a23280b20318c661c088ca8259f5e34f8d3a27c89e627ea0c21e187ce02a826e3058032844815a03ca002) (ReplayFast.packedGroup 6 0x1b46b72848cde3aa86b68334ef32e7838938ccef238c9dbe0e59d4938cc3b238c4ef37949d260e69d993bbcb9e0e14ee709986828984edb7da9f8e8a1a28d3b4e2ca7e38aee31b4ac31e598f5088cac208847cf2b087ae1f34ecf2178a553b2c1ae1ea486f19a880d1d6cf561d6886d1b7ccde081c89a1c98a1623786de7c18f163c7a01e66e82063f94ec7587806d33ce26e5b991be2178cf1212d7de2129fe93afc7967864ebb128a26d3a7c4d24e842db04b82d93a6c0023a683960e497b13a6d8720e797993a3d6f20448e3d3a2e26e14a4e7b7269a0e7929e4e4c29e5109bdb4609b839a3cc9e6939dd6ee180965d345c25a0948d15397c07a09c9f9a24e4e530589265393de0e3429e8138cc3a67394e0738c8e067754e330e583b27584dff1358dfd1c6c71a38c83a684996967604e3373e9cde3429ced38ac3a66694e231388b028f8822d384c5463a884ca3e64e0f7aa9d460e99e4d382cdfe13881c67e38afa37a8d99381c3a673b4e038f4813137fc2769148ea62c0a0b91e7c6621669fda1e78fdd378c7967a64c0b79d9bf60eb9da1009c0263024aeb0098ae92e5c0262e54ddf009a10d14dc02614d42db00982d90f5c0260f542af00982ad0a5c0260a54dd70099491370c0263b14dbf0098e8936dc0263d34d57009a0b1354c02681e4d4b0098eb9259c0262594d3f009a06d2f1c0262f14d3b0099f2534bc0267db44a300984a1346c0267ef426b0098269333c02685c4caf009a0bd06ac02606a4c7f0099f1531ec0267ca4ab30098ab1012c0260124c771339a1530ac4ca1794b670e5a3dd1c6ddd61c69d912cfd95a6d683326e1434b0ed834a680831a666434b0d2831e7234b3b65899f20e783b666a89ba3ef4aa77299cca0e9a1ce7144a832a09c2e0e79d612a0c3b60e99b95291ca460d39471291db660cd9bd128dc5ce13a499f2ce899e0d38352682499f8239be9238c39665648bf7019c3a0ec9bc522dca56162488317386fd0ffc3fe38f480f04a812e164471f75f9b3223e9d55164c02616447172d987160cc8b3d1c5da0a0c79be91b6c99e508462b5f297ce281449f1e58e110ffc6f62fc43c300982c287c42d78b69e8d035c796797404705f82d62389f8d010e0d27e38a7e3338c2900dc5a6697a00a06d8a0201a87fa7e3a45281d402700d802660590b500dc03600987165d88a3e31f40378dc80276138026127a209009c6da035871e0ff91ca42d88b6009918a460917645c8caa40c916e60197264198df62f783c1009c02641990b62039df9009c6da43188b642390b642f898e31e86da0ff91ca035871e22f88825c988962918f7a7f0862a42d86da0ff91ca0098046010803646b910e40c919918ac62a7d548bf42f83fe1b68bde37d85220f0c8b642d86da0ff91ca2a98a8233680d61c59eca0f09ed63f888be5cc43c31c586da0ff91ca2a98a823369eca0ee90b631e883a7b889ba28d9d7e0f08cae43348b703588b6220a0963088c761c5871e24483fe1b68df64728a820098cc77e391c531ec6da2828a1246a4a371b683fe4728aa62a08cda37d8cc677a471b3429ddd0ffc6da009804204c80d628d88b631d83fe220a096434871a3078c79345c59a12e4cf32fc84e236646db381984d1b4ccf21b486da7834cf376a86ca764498b262a29d335c3b66f24cc73148c22220471b03587161c69efe308a04931fd7e64154c7b093a2924404c7703588b630488812fecbfa8429cfe0e99de130ac4ba13b48ff1c8890223f818e3268276386a0b9302c74e302492b07389aa5d885a664aa19e1c5823624a9fa9072c24e89680d60724c073c386ca57d4a5f2978c0521bcd363398c290a0ce52076824a0a0886e3c04c2b076824a3d68db5305ccde3ce9f0a7f08ffa305855e4b24c179069f55302c12e0b64c0719a935289b4bff0ec839a74c9d3e3429d012fee10a0e583b275d4bf391a8bf270f83a66e84bf30e783b675d43ef732831e69843e30f89b5a0fb9a8d0f8c3fa0f89a9122ecfba6939f9665c436f22e836d2fac3a66a44be376c9c0690e91cd250e43a38f49377da8935192c9421924bd77fc817d2e5cff62e54bb309685f12e5c3d67f54b6b16e93d92bacaea6964b6772599a20d29b7d2d7df7284a4b3764f991623e9789250cb36484864e250464b4af923e19292992d0e21e11a4b3f0c699812cedc3678e834a69b4b3719489412cad32648c4b272d594dd2bac1ba39b8ae925cd20625c935d2bac74e7c54ad319495f52b2c7967a34abb47b91f607c91f129bcd6269d49c729b89c68da8ef521ec98221e4aaf13085e52a7dfd201b4a973378dbe8834a6f27199820c599a1271d9e68da9bc925fd282519457b15e85e525cc29e48e494349c865648549333378d2a36f8caa8bb92c9244c9ba2194907166949d23bcb5653b48bb83b92e1224d2b637292bd21fc1c208b887e00ba0d28f88a7e12e992514dc67614d487f08d89b603e801e01ca0d120fc2c62a182ba2aa8cda13a4827))) (q (q (ReplayFast.packedGroup 6 0x233845e0248daa26889ae0bd8cb2914886627fa28604b821e03f812a0dd964e0f19eee17c89a614a856677f43c73b4a1e217c852a38c437b233a4527e0812e04a82ba25389461cb837a032844e1068ed10dec77a33343770ae894e251872216a84be04ba4527e0804a0f580ca1cb8f010bdc09236a894e252821e23384820bd83c60b083760de85aa1ae867a156812e0f5437b02488ce08784820bd83c60dd82c236a894626b80fe253837a13e89be809877a032840a10c9d8513ec94e251a0260dd82c209681c606b877a032840a10c82fa0558dd635189d90dec8ce0878daa024894612082f609683c60de82c226b80fe2528a325b58be610484fa26f81562f388562958b4634e44fb02483c610f841276143c704a821e02488ce12082f6257825a36a89a25938a5609d83c631380b2159883e82b87790f1c21e02488ce12082f6257825a36a894e28c8e3e0f18bce2f0885619e8ff63008d39120d94289b82e2117807a35284260f142f736a89ae03f89a208788ce59389a604b82f60bf88d626f9f5203880da12b42ff5c59f6629e96250bdc12a593821e36a89ae26980fe233900e0bd996666b83920b999d10bdc12a024900e36a89ae593821e26980fe26f86160bf80e2120827a6eba2d227391d20bd86910bfc8ce0b9cc4e295411b2cc8739024cdaa26b80fe251821e2338a56123812a04b887a0468e3e2158c1e81283c630f8092096999232882760388d463e382e60af82fe1de43c716a856645642eb05e8f110b9cbc22f3821e12388ce5938dd66418eb23e382e2445913243fa40a44b411b7da8ea691483c63b44093593821e12388ce36a89ae21e812e29580fe251893e28c8e3e8b891122f082e6307a04a046a26e0b8845e397817a8a58eb23c4868e42c80921f18f8e13e8b1a0ba8e823dc8a6629b87a21ec99b60e7996d29bd55a56585fe5594a671338be22af8b61046c48e03f8166269811a09e84ce54b4a6368083a666a49bf5ab91e902cc0b226f9b860ed9d1526fc39e0e99be1178c5e253149a726992fa17e92d9269c60618092c1257c5aa23ac67a7f648ab22a979a5f683b25ec48ab22a83aa0ed988922ad8da0eb98710e8d0e600098da0e897b1159cd32159487b28c8112090893e36a486b395886a29b9a7d21acd5e3599a7920dcf863bba2291e9cd12341857216193d67af411f1e9811e00288c228c8f86090895246747a71e989462308a4d1e9c8c229388c2223a21236e89b22688bde7cd88361e98869064c1924da486b28f8262028829a160806e48f887a48e48372308de62968b7e25191951e9c8c20b8a26e0538f151e4d5f626993f507fd2f624c92fd002c8c2304800a07f41430509dcd1dec1c606b80491c8c18a16a42ef6f78a460bb834a0ce83626d846bb12985a90bbc34a6f799620cd9955055c1560bb8a6265742ef0eb83b26594157678997a0ea9a1d050c3b66ed400b30488c20b0811e054843e10d841220da47200281422d782ee8ec8156675a0e216a838a3c584a609694d613c8ae634b415730481422d782ee055811e23082c2838838a09686ba4f4877a34f46bb28f9256493920e499895e49b42ef28c97261e489ee27e89fe4cd414300288c291c841220d815610da1da26f8df2038400b230a472304841220d815610d8152047800a31ba1da4038df23c98f8e038d24e476829a483400b1c88c1221a8a3e2d782ee1ae83aa0eb83162d29a1e7a4809a002805639f8e263cd80e222a878a1e9882a05046bb0bb87222308f1e30484122d7886a23a86ba6788a630ed99d123addae0ed9dd91aec31e01583ba8eb86ba39c8a6265f42ef304841220d8b5e1c888c291c83ba21a8a666579bc20268b1e8848df230f9bbe2dd8bf61ae8fd20cc8dfa6ea88ea0bb4a67304841220d8b5e1c8843e0ee886a3c899666fb9c020ca800a1ae8e822dd8ed66ff8a6630f8da27024b5f230a47201a8b5e3c64f230ec88c22d28c728b3997a37c86aa0ca924d2d2c8c23c7472320d841210d88c21c88b4a3c89b666d783b23c79b753c8c8c23c89c660ed8f1e71d4f2323083aa0eb9caa3c7cc3e2954b4b71c9b720ea9ca51c8c8c2304841220d815610d81520478a3e0b08b4a31ba1da4038dba0968f263e39a2e1c88f223c787a259194613c9cde62e488c291c8f2684b8af67dc8bd93c9c25a0b08d3e3c647232d28f8e68b8f223c787221e88d3e5614f232d28f8e06c99553c7cf1e0b99c693c7c3aa0b99c9d3c5c1ae07183c11dec77a8ee483730488368e64b7f223894629641072df81066044f1304280ba012426b09a85f53c0c94a8584eff1628df66c74ef7787840e7434eab3248d4d284c8a622794d9261d2c24bf864249e446728e975d0dfc37e11947cf1ea82ad1e1c7864bc47bb703996a70487ce6da47af104840e87f45271eb916a0da93c5027d9ca7179d6e0279d550dfc52611841bf51081be3ca8d5a0df475b2618a161ee8726569820e50c8901076cce607690361d690391d9c766) (ReplayFast.packedGroup 6 0x1228a563178c5257b92768ec81661b59d8a05d9f8a3a9a39a1458a760c2815e41c8a620e9851a6b683de723415f37ca09e25381221c380921228a5631795ee3a98a760c2894a8c4807e31f827613285527e296a605da18e762927628f8b1605785861e985720989375057d6a67628df2048870e827894e024848a29595ee3a98a760c2894a8c4807e31f827613285522c59f8a225817662fa3b249d815d068cdf24268c52366412337c8a5622596a605d9d8a62f86d68ec9276048809201b815e07c8bae3148c420b89222095931646e92c609281a1095c0925a98176048a3b27628df21b58a56225927662f806e05781f22eb8c5231082e215782550b8c06e62f8b560b89a6a32a83e50b8c06e036872a47c82e2200875e2858f090f9e18e68f9a1a677970a0ea8dfe65d41f30248df205d96a604892768ec9d8a62f8a56225806e05786d68638d9a07c83e616e92065c280da69045bb2d58caa21a80da2ae43e70248df205d812249da3b276296a61b598be295889601b815e07c8d9a1579316095c45e4c641f336681f24c58bb64c041f33668a3e07c91f24cb80da21a41f32d588de2ed92064d0923a03681f207485ba33d87bd057c8de28f91da494925a495920e1c98a1607485ba0578bae2ed8d9a49a415f1d788023c28cfa0e341235a9817637c809228c84da8eca09e295893e225815e46e81223208bae3148d82310a2e23978276091806e0688b562129255068c8de4b1931a4c1930234d8a163d7415f37c96a61b5a3b249d8176024902a13691224148a8e068a02e16684de80982560e295ee38f815e0c3848a1bb864a18c83e639e41a333b9379048ca525538df202481a20498e1e1c28c963608122328423f2688935068c48a37c8a32458979608f81a1145c81a1459e0a3409e15007c03a007813118dc34e6dd83a66d6463318c83a60e79c1518cdb8e0ed9d4917cc06a5a645e320b8941165e0263058ec1156d1be38f428318d8a2233990065288282410429b2a2829914bd14631a44ff374892d0a6ca9a0a644fb09d807a40444af3429e4d120d5ee83a4207266820511fc4da388445f286893110ccc9217843d70af8f110f1c2c63238ab10e3ca261b9415b10781590ddc2be0f5411f2be8aee31940b70288dce02da08604742e301b91f21c991ed0a6cd5632b8d91098cb6a4f940a302d8f06821809228f80a202d829a040a08629280fe3c1809248e9226488920e036a0e620c8746811806d047cf06098410302d8f06821826237180b62928f06821809228f8cde02885820a69226488908a56e40b70248dba02d8102022811e34a940218190223dd84323378a3e80a80a2429850e894411f0b8811e379810202280b636e809283d825a28f827601e9c320dd951e52295021d594e90ddc5ba4d942e3040a02a28f8dba02d83c616e8de6022923a02283760f182e202d8a3e36e85ba0e3810202286227f488ea52642e30f18102096a0160b8443380a82610e3c102022a02a0e3808a0dd43c7040a02a0f144234cf923604e92910f1c08a098438f1829fda51b410302281021a884860ddcde628f8dba02d826216e923a83d837613f85821b28f0e4e2437702d8de636e8a3e098a0f616e84fe48e95f601b4103024a47283d8c4a318808a040a18e1a8a05a14a869276181b60dd9b3a01b4377136a2cd0bac60a1e4414f17e963d02dc092053806e37986a228c82ea26ca47283d8c322308c4a318a18e02281b6816a02a09d869227d82567619b3a414912232184da03080b60e38e3d0c9c9f610881ea08c823601a80fa14b8d1d0bac08a024814e01b8de60ba94f253d938618190a50bac092053806e3798dba0ba862e28f83260a685950c9d3ae57d42eb024865d053dcbe13f408b022a0f64c4814e022a3723c18dba49d821e83d806e89b818e32a88062609f0a66e8ffa408944622c82e2595999258b42e34fd847e1a98a95053c08a3c18de683d9315022e3723c18de636ea26e01e818e83d8092022806e430970a4cb93664db84a22858fe6337860a210889622681ae0dd82e1022c9923c19276087a26e0638092022803e042811212882e218288c23128c620ba8e3e135932a2ed86d1022c992024a26e063808a91c82e211781361828326053877a42e93f643243270ba932a480875a4cf42eb4fd93322e69345022c9923c1a26e01e809231588c23128c620ba8e3e0b082ae352808a8e98f8e0f142eb89b807a0ae82ae3b2807a0ae82ae0baa3a613583260f1d25618c9265087e0f602492e64bd92e2265821e4be8de6667954e8ad91ea4ba92fe1b7806d087e26e41e84a218292f6063824e087837b7ea806d087d3f64bf4093087820202443773779341087d832593821e0dd88ce4829206480860612ba26e3a1818e11f806d0ddd83247a42f74ed995d032c0ca0124093233821e36a89ae03f80920bd89a232c812a0dd83ba252964e04ba4527e088668a189fe0de845e2e583c610c94d28094433269852a39e43c7)) (q (ReplayFast.packedGroup 6 0xbd83aa0f842130848333809995108ed7ee0ea9891084c1ce169848200781ce9148e9a16989620848af208e8cee4de8bda8dc8cb6056825a5a983c508ec212073a4523a685a60cc8d86360a26e334823a471a22247f8dca482423b0488a4a295823a44e941a50994362258849084c1ce166a45213c835689b821246e939e363435713c859a33ba02612e433391483920d5833208383e3238995d0e4c3e20e4820e4ec43934ed839266b43e36c6820e65943570ea839e6c943336c583966c4430b1bf81461c141cf00e8146576803a37a814607386fe91495d63a684a500ed7fe914851a33b835657b81ce13d870e311848a0c2870657b807a09c813200e84ea697884683a833209c9a5e83a83e1146d5ee0739fe691484f62f584ea01e81b6893870e1c180f2311853a0cc83e38cca2226f78d0234494110ccc7168cc41cf0f88d861c38c220f88d823618706573854e146a26e09d89f6311848a31495ee24e8e0a50b909a62985f201a85268cc84e6267853a29097560cc81cd149e332139853a22e451b39184e201e854e0f88d861c195ce3608c461228c5257b893a034909a24f89522398ac200087e60e780fa06d84d25f197a65f4970652385268cc858688843e32bc8cee8408af22f68b8a2e49052239a3720f8815a01f827627a89390f8caf22f690522e28b8e914892a8dc8962435825a8ad83c70fd80110cce2e60d383522ce41cf0f8928d056c15a0848d860f181ce0d588625d883c605681460848d8630f8df27f483310f1c15a30f8df20848af236181463a695d63368c8a3238e5e35c86f216985e60cc41cf051815a30f82123618e9a575851a2bc81ce32d8bd9073c1ce0f1451b051815a30f8df20848d8614643c72bc8bc20f18e3a33284e637590ee416451b096892a0ccc3328cc421337a81463a695d605682121bf84a713d84ea09c8e5e32d85d23aa4213051815a30f8dea37c86f2084857a16983338b883f609ea2d60cca0e9084cdf2084433302b87c5056ce3e051c146318854614684a637c820a12286f61be8c4e30d80b20f9863e056888a82085b604585f204c415b042876a2758331051c54614684a6082848a1bd86fa87fa0fa8008146126815a31383e60cc90f516ecaaa353454714684a612286f662e8bb280989fa12885463188c3622245470428c36318a229146c6f60b08eba044848a1298c6220d44a71be86f652f8df2082848a1bd86fa36e8c4e318851a87f85460b08f86044a43a873825a8858a7a12985f216e8f46175875224444a790e8972888864a8738a7a90e84a67f4988288c8ec5192e33288884a6905454702c854616d451b1468e4116dc3e687f834a1b2a331151c3e683e8a2e192451b0598eb220345075db97420ed975912bd92a0b643f750289710fad05e48e420b12286f61be8df23138c363168c6237a820a59880ce0fa9f6a1fb82ba01f9f8a19780ce802a16e146816290f82b28b089720da8caa1809d3d0fac2ba01f83db802a3320ace1fe203a13d082d6621caa3e229d8ab62c0a3d6082865e0ac9d167409c4a7469d1e27287390acdf6a0ac83da7829e0e77f9c827819e027858b7a2c6871220e87a20fa8fee6cf84ca1518b8277b43eb3ba8efa29c8fc63ed8bba3278b590f6c3a678f9e220fa958d082e3e229da3d62c08a7a0fd865e14183da7139d3e0cd82090f6c3da7269cae72c83ea34292910f6c33649992420f684ad141df6a3839e727998aa67a29e8274c85060f6883a49092927da9e6616187568b19df213292ee6d243f78f88a768f58b0229e83f61cb8e0e2a985b614183da4908746161865e1d5d5ca38493c11d1d5e61e795d11cbc3a61cb83a672e9cd673485b634283ea19795e51cbc336499924234283da7ad43f78f88a768f58b020fd9d62715a2420cd92650fde3e229da3d62c08a7a1cb8e0e2a99d6675a83f61cecd664a5472f1cb9c5a7539d7a0cd83f6490472f3428d664d9472b7da82ca1fb86e665c87221ca872e67099b61e89f8a6718d0a35996c51cbdf6a0e99a3269c9a420fa87a27e296023429a751cac6e67da87ee68399ae6888c760fa96023429f8a689472329899f11b9da6268683a666f4063018822112bde5a12b9dfd1b7d5ee333401b533801a35446cb888827e16191d51aec0b21ae84160ed9e111aec0b21059be5054c77e05488851a9c1b635c467b628820a63a465f30aa025011c38a29e8a9a011418313b818221f46378978a05032c95a25488f203246337819e2e0ed9bd9175df120b645bb17c901116cc0b20cc80fe1f781f2291833618d43e718c8ca50d2da9e2c883b60f9433302c80960d285522cf83320e99b75111c44616c83a60ed9b9116cdd5a0e79c25154d95a0e999790f9cbea6a742e35078939098cafa4fe425709684f908eca3227e89fe397827505dcf8616c415f8ab83a60ed9b9d048c09237c81221c1870e122a09e2958c5e314815e05d80b20ff8d1207cca822d3417713e85d608e415f37c81221c38092) (ReplayFast.packedGroup 6 0x198a9d040c03a48181d647a81022ed91f203483ba4128196475879a203419700e920607591ea0408bb647c809247f91e608b903667b8da6326a042034848a2eb8d2a04e864609285ca17183661248e322fe86f2480819609c84ed08bc1d647a813a40191e280092028ed91d5040c1d647a813a034803a481904a04090167f0822e4799006478866e0c2855e480a3b601991d6072806d08bc0d207591ea04e803a48192021229fd2165806d040c03a4818d2a04ea13a35d8d6e04091fd075c13a00e920607481d5040ca1a14340d303491ea00e920648281d204091fd034c0d247f812248040d3034920248291de00e92060969faa01b822e47586564e393f508bc0d2096803a4819faa01b920248291de800866a478830a193855e57d419700e920634a813a0f28379034d20a4808cde00e920634a813a47791e61908602845819640d82467ea99ee0f2806d00ed20a08b91ea03491d604e8dea09891e6191803a382882612286ee477916259b403b37a82620c2870e1228e0a45883fe2f4803908bc0d247582a208b40d30a691e629791ea034822d0a6c13a16b829a47f822e47aa00637b909a2538cf10a6c0d247a829a2f481610a6c13a03491ea4128eba16b867690e8e0a0ff422f04e81d702891fd034c24e0de81d2481824e09d818e48081d6326822e47880d240d9f0a0a640d3480824e09d807a28e813a6279f5a4798d2633a80d10a6ca0a07492060938276063898e24088f623f822e47881d632681ae412807a04e903a4108f763e28ce25c387a222591ee85791f22c391f6370876e377882108bc1d2481824e09d818e0758c9a28281ae23d898e41284a2182807a07e99926509f3247991de04d8dde62791f640d84fe2289f0a47c91ee23fa15d075d8e66408f3a15a9fc2478989e66491e5074c2a207491d609392027ea806e3018caa1ab86b5074c1d6074a0fa85991fa182806e30190ba06d818a082c59e04285f208b82070298049074c1d60a89236074a0ca301806d075c2a21a88a3e04ea38e4858ce635e903a3dd9406263856a51192ca1d941d312d862e5968c9a18186b648d413b00d813a05a41bf7e89fe6096a02613e8e9d04ec03636e80b61a580361558dba02d809281f92f64b992e2337883201b813a23082064ba413b36e8a5500dc03636e813a1c08a4a8278092022a2120488976268932a48d933e48093124d9806e2878bb61c981d206f88de367838d04ecdba098813a292809261a808a88481224c4932a01b92364cf92d61c98a16237824a34d86c104ecdba098803608291fe4d690ae4b483024ac857604e92321878eba89b879a0bd812e458812a06b836a1e38e0a2f482ae0f591061bb80b104ec20a00d91fe0c092b236e82624b4863a0cd933a075a0e642b829a36f935a337813a4a3848a30383562f48c6a7e085590d5c20a00d91fe0c082f64ac433736e90ae1f682f50c0cdba098820a4b490ae4d68cde00d91fe80089061669232458928e3e081d204e933a1f681621e38e0a16180b104ec24a407813a17a420b00d8dca0828892800a221082cdba372826200d92020bd9f5e2f48a0236691be08242f736e81625f78d9a13e820b80b878e382856e02c403736ea0861c0820a00d42635e5a182058420b36ea0861c085a2382820a697896217c8a0289d8939086c24a34d8f628ed420b27d9a5d021c21a0988085031ca4e399408702184ca086408702189f627c85f617b840e59840870c080020d584e208283a602182f66289f8263380c61388679031c3620cd972a0319801082c2f67e089f2365830200088e662687f6636992e16f966a1818d5e590820a64d43570bda14d0c0c07e0ae9eee04497166ec8a7a8f880c90bdc9f656240877da80850a2c1b6159408708680860a2895224f9f821fc81b6380428b232895224f87ea90987e509fc9f627c89ee2b0839e5f881ce18a974221c83f24f241cf5fb97f228141a31e59ea1058c1ce05886ee1bea4520bd81a224f89ee27c89f6827828a13e82760048bb2000807a130839e84f97a25ef9742170827e48642f71538161068e31207381621bb86fa0bd807a12890120688c522958aae004821316983f5068c1620bd8e5e36081a207382f63978d4213081621bb807a31190128c484a257b82121bea4521228c5216685a68d283028b0a2220f688ba0d58a423e0965227742f757ba312073816209d8c7e020804e1bea02665486ee89b8212914848a3118c5229580121fb859a16983028cca22222e82f6290835768d82d61898cba23b42f71b68fea1ee839e6cb820e66c421307385a6120416308481ce05882261204163084827205884fa07386f2084a452056a31212841630848272073a02e130859a914870a57395d63a68cb64718162004807a57ba13e1e382f60d58ae2306a3962f687c611891d2523832a202869d0d5c2f68b88f8e0d783520c09b826e99bc619985be34092d5058e4520488df21c28a4a8218a565738c42499827a05882f7)))) (q (q (q (ReplayFast.packedGroup 6 0x1228c625c68c623178c52024800a12280962c0824a1028f1a82180ab0bb80e1025c8c23178c3a314809200f800a29d80420bea39a2c2404357ba35a837403f008848a182840e106842610a8692025803e02a8042318811e155a071092cb0202c811f8218565010c00a122824a0108b02047424b2bb811f04780b1010c00a2ad848a010811f91c8565010c09216b83ba02c80427daa02a04784827829c82780930a1c840437459e3e78d9ada0109e2d047c3ba0e99d127478ef66ab9d1a7428d662c48b7621c883a0ce40ab1228022002840e10a809600f8df602a858a2fc8b02162a0721598bf27da892231781b6501806e14581960e9871d02ac11e0d58bf100fc022002848a3138c522be803e29580a9025c48a02585a9035c2d609283020e78289025c48a80a8691013c3a6359871e5ba40230028022122a0e616a8a7629f8a8635580963168c6230d804d025cdfe008400b00280d6318a4720358c5a3188c363a98096002848a37d804f82483ba0bd81b680a9a5e14a869204382520f982c2104840a5c58b72013806a3c680260bf404f0f982c28229dc2012804e0208e7a1ee83b67ac9cba6c09a321449ea5035c096002848a035a0860d9d10a162435716297961a440d70258ea62fc840e002848a82182f6035a02a14a433b2fd93f22ee42cb08882ca0ed9a7a6c39cda7b7843a7b142fb2168dad0b2de9a2b29e6e72d930a68a422370d9c1e6df99824c29c3d035dc1a03583b67ae41bf80a9715025c1be00280963a9848a31382f680a82c9027c2be0be8d39018c2d60189b560279e7e7a79e6e4f38221018cefe7109c1e70a8302018409f0e7809d0b2d9521a4852a70680d60e79d510a4dc2a7b39ed279f8ac60e79b5675784121028f1a6c19cc622e9f3906fc00a025848a05a40ab3af858a06f40973148c4e907400b122856616a80220258c4e314800a2958ebd002c48a15985aa0088ea6002809602a8c5231388b606fdd220e79be902acea63148c4e12283ba104840a2e48bda02488621629e2a78c9ade7259e3a2079be9025c2ca104840e105800a1228ea60a4809631880aa1628ebe06f9e4502acc62024901201ea2b662040970b282c23a9809631980aa1fb8df6024901201e907662040ab0f2809202a409703f848202488ca02a400b1228c5a3118c2e31782ca10384121028ea618c829202581be7919e3e6b6858a1ac8da221c800a5a741bf1ae83b606f9be9025cebe7839c827849ad60248b76120809657042cb3a980b10aac2a6074428b75b8352672427f0ed827e10283ee0d48322666427f0ed839e0b281f20d499c1041c40e1028105036c0da01941bf35886b27de41070419c11064d2620a8920d041db6a0ce9969010d3fe3a4810500fc022122a45215385661a988e626a89165d888622f68b8a0078cb6397825a8344023122804200f80220ae82c2247828a89180b1011d79646940430108c4e06f80423148c223138366011848a007a4528348bbe5c5801e01e86e2295a13e5818bd636082aa09f8001010c36601183560e39f6a0e495ee007807e7e0a39a3a9804229d8ab683981b60c38c3631884821fb872206485fa7409e127829c8278184ce2d443937e29f010e3c0b210382921eb838e4a74367011835612280922f48392318836602c840e10480aa0bd829280a929d0a4ddfe78883b66f540ab02c811239982923548082219a27e7d940470d5848a01180aa0248bd20e48c620d980b210384120448e660a4812e35443932f49fa20f88d9902ac0460d5839202283da2f28c523118c4e28e848a120824e00187ee1b38a92386933625187723308d82362400700189be1e180aa68243db12083ca0f68d9a5e583e37e291be02c43db1228c363188c5a1fb800626f836e1c8840e8aa43cb7da808240480b10e4c0460d5848a0e3852a1a4839281f8e650e4c0fe26f99f50e3c3920969f027e284fa02c40470d5848a7ab82f6011838e0e497967c08c5a7e280b21028f1a0bb924d0e4cc4e06f438f14a869277f838e7888c4e05a9e250e3c3b60e99bd68e69d05011c2f60d5848a2f4838e14a869277f9e220ed83a66f59d060449f8a011438f2f483560968d427e89f02318836602c840e17b84d209d436701f8ed90d5c3660d5848a493435712285660e385727ab848a0d5438f0d9848a4a843670d9856215f92b50d9d24615a92650d5c2f6501400703f89be00143373378a0a37287b50c0dc366df833a66042f783e8426859429b4ab846d092d0260d4832266342478218a4a394422f4648709075c51606583a641c9d6a3419d6d072cece0584197065a0727908d0278d41970659ee23429edd065cd123419ed9064d24a47941032e78b8638f40d30649331019d20a0198102475406703481d647a803a481806618091e6199904a21b81ca47c830a01b8bb6157845e480410303481d647a803a481806618091e6199830a1839fd215791e201b8ad2480406707591ea034803a4818102199830a1579202) (ReplayFast.packedGroup 6 0xac02e47e806e4bd802a04d402f00b824e0de80a20638029028c02e4bd803e0288137008a26d010c04228f92e64bf92f6337803e41e81a201b8a1604d92fa0088caa40c92e226d81be48781c64a881ea08d855e0cd81fe20e8ad5071c65257d857249341bf07882ea83e413741e81a201b813600a40434bc821e01041a380697622ba928504dd2f60639eae4bc898e4b98a0e04d921e4bf8cde00fa02a4b094a28d18785063c02e03bd99203b413719f80ed041ca3e0248041034cf46399402f00f80a2399402b063907a068921e093827601e80d207d802a00b828637087ce04140d3068921e093827601e92f641e81be346812a04280d204d41bf00f80a1068c06600f829e02892f1063d2f626092a200f88f6237907a80a81a24b0a38e48782da16390f206341a34bd92a200f92fe80a92c2401903a3dd81b61d392e23b7924d063d2fe34d803e18e8ce640b88964018a220a081da4ba41374b992f2263803e13e813257b811604d8b0e26292ea84492e104dd2f241e8f7a7f081364b08d4209a84d27c0413700f92fe41ea3b6845921e1828eb9034c02201e92f2263803e41e8bae2f492e6007a13e28381363078c4a58180d104dcbd213e807a84f801e2f2803e4bc8cc64b9803e4bf907a0018c22314927a581a3564ba410704d92ea4a892fe00f927a1938bee3398db240f8e96101924d03bc0ee4b0824e41e994207e92fe00f898649e828634d81362cb8dde4ba836a100847649340ef09381ae09d40d34ba889e2009085008c686063858a4be8caa2019f0a3fe81b60198e6650f92a266499424bf89864fd4007001a452008400700180223a98a7a06f80d1001c0d20088006024a399038cde63664007034848a00196b239940d300880e21b180ee021848a153810600180d20688092070cea601f82e1068c6c67da87963789e6e7e29f8285b81a2399820206d859e6d4851623e92ee2ed96e903bc0e2008848a1b1810626940e33188dba12280e291c80a1038c48a03b81b603840ef008807e31882ba122800606280ee0709f6a02a41c301f81320438d0d06cdafa6b988fa6a2410723a800503bc24e36d40ab8488865025c4869008541008c022001809604b812a0dd4097041800603b859e00880963168c4e30d800a02a848a11b812e37d812a06d818a24784f6139804a35f853e2ea87822f140ef167841e10992ae3a8a145008c48a02580aa37d810606d854e00280963138c5a07c83a23188446008859e02c84f635f893a01a80ee036836206c409704181c63118c22070800607a8222167824a8c481b67df890a07b80962ef8dbd092c10600181c62f488625d881ed088c00607181062f28af280681ef16786a5070c00604181b607b84f61398c8e0718af2247810607a82220708cd9088c06a3148c223118bd22efa24636f8762385a3f202596c907bc1061678005071c0aa0028bf2041848a0d9400b0028106103840a1678ea2815400b041800a29e81bd047cd42897410712280aa038ce66034d94200140ab122806202a80c336e80a3022809228f806601080a2034923d02ac09201895ee83a848a2928a5631480aa03689be02d80c24c640db23585520ed839e67040c3036926d02aca563178c520248a4a8ada18e01895ee83a848a0ee840a02a822203089be02d926e09f8a69030da2a0ed9a7902ac48a00f8a563178c52024806257ba0ea02d926e1028a6a09f86b2041409725289468d4406391c8c628214043163803f04e92fd001c006022803d001c0221228df6001809600f4007018804200f80221228006162895a28e800a29d894e25b80c207d8a8612283ba2fca0ea0448412354808201e82ca2b985aa13d400725a894e02a80620108022002848a3118c522bd8bce35a80fe16285aa159899e682800685a94c902ac062010803e28e80220028ab62a18a7612287960388ac2047a0a6253896e07b81f60309cb60928c222bc8af602aa16e16a81c635c424b7028bf283a84161049a2a7a79afe0158501047c7960028a7a04797162fc411f0028a7e1228af216a817d038c48a0088df502ac2661a087aa6118295010c48a0028022010803d025def21099f31018c2f600f40432be82f61628df616a85661eba07100fc0220028a7a122803e01080622be8df61628096399404f0e99d7e75b8d0a013409780a852a5c59e5e7ae83a675440630258c520028af6311803e3088bce29d95ee0c380aa1fb8c4e01080222a1848a16280e2104810a035877a25f829201888a649440e31228042008858a00280962bd8bce2bc8c52311803e3088a7657b830e02a87ee3138a8611b81121de84f60a485aa822888e0db94062caa37a0a88a1102acf1a0a64097010803e0028a7a12280aa025971502ac3e614a809780a8e65010c00a29d848a0248096038804291c95ee120830e15982e602c901201e84f62b980a9010c09600f811e30d800a0248a8629d801e8e6807e84f9606010411f0258a55038c096122a47216a4097)) (q (ReplayFast.packedGroup 6 0x3bc417f03980d9056c6ea4d7414314785ce12e8a9a0e2411f01a810a08140ef0e290b27d99fb9031c12209186d603640a32348b6d010c016072401b3c68042005a26e0064043005803e010408f7d98635010c06a0448f1a0b08016010808e02880c6027843e0ab809239940c79098016010808e09c8f1a03188c603f40c73c682c200580c6256873e10b40c7044824211080aa2138c6d02ac7c218d408f09c8f1a215885e65489ba17385da917808d027c9e222a8241023cca2031404301a81123c682c21648016006c0fe2318e65005c146006802e00580aa044806a3c6808e03b89e222a8816090853602786fe04780f203f8042231825a5dd873680b81be041411f1bf822612ba026010409f051801a02a801602388aa3c689e203b88161bc91922e8809d02ac14602a801602380ee0068112047802e19d8eb9047c5e27cba28102ac01602380ee02a86f20568142280a02e05f80160068146023811203b80aa1bc815a050811e28081067ea8df206f417f05180aa1bc9855056d4d67d9414302a86f2051985637ca332050801a023814602a8df21bc88aa27880ee00b8dea7e492a608484f209e905283890d638e8e6e57b8c7d050c01602380aa1bc811203b9f920e240ab051801a02380161bf91922e88ba605188aa27880ee027d2a6139408f02384d60638015023c1461bf80169119191005c1460068e3e02a86fe027867619c879a005814285983060234143051801a050837238f4143005814602a86fe027801a38f807e00b812a89b82ae3e8817e1e680ba023c1460238142019815a0e583be72a414306e8065023c08e0508065023c3b20e681da4aa8065005c09e093801a0518e3e00b8016392837202982d9005c09e051801a38f8876005801a0518e3e90980aa1bf809e1e6824e01f802e06882ae0a181a604a894e25a81ae0ec83a66aa9c460fe9cf630c87e67ea808d06bc14602a86fe027879a069801a06b83966ae83ce71541af0278146006802e02a86fe1e68e3e73c9c760f79aca068c372029817e89b415b7458216670414305181420858e2a674414305181da0e99cdd027c146006809e02a8df280a81ad04dc15a050409f37a814602a8df2006809e068813606bc1b288841371bf866e38f802e81982da7c4847e32c81ae7bf816610881b604d41a337c81c688881b6051801a38f80aa0278df2071a22200b81a211f808e07a807e04c81160dc86fe19b823625193a6108813704d806d071c14600680aa06c41af38f81ae909a00a0fd81be849409f37a814637c801a38f807e36e809e04c810e078a2228b083f625c9faa07141e3051801a38f80aa37a81833a981b611f8a7e060409f05180aa37a801a00b809e0b681e606d887d027c14600680aa1bf8dea37ca2220fd809e076de0e0a38d21071c06e88c809e15241bf25c852288841b338f8ea67e08b0206b40ab37c81460068e3e01f802e1bc8ea67e08e322c08b0613581be82e824e0968c7e06c892616685a6888a2c257ba3320fd897202aa12633f88ca1898caa2c941bf051801a5628e3d06ed9e20859d9106ccea629f8d1506bc71a0568bfe2d98e4d050e1260509ddd056e1260ec839675c41430e99cf9027c06615da3924ac401b027824e28e816204b812a00681420518dea2f0a4523a69f9a05486f217985ba16441538dc883e13a886e42c409f006a452056401b0cc995257381427e489e6058814609c82c201e801a9148b9226e81122178856615877a06b815237c88568cc8c3e3078bce027846a8cd8f8d063cea629ea0265c5417f04a8779050e45203b413704d81420e581b1050dace6b188fa6a141376ad9abe23e9a8103bc14603b813605f814213186fd050c14604480ee32385ce3eb89563f585e260a8141061c1861778d16090a40e12e417f05180ee04d817e22a89e20448c8e04b82421348276345a40e1fe417f3238d862bc818e840827504dc0ee05684d289b40ef0b1814603b816204d95d60568e9a0939f9a2038c921bc817d04dc0ee2e4814665484b204d81b905fc66a19c817d06ec6fe173838205f418f28089ea27d85de3ad410704193dd03bc0ee051813638f414300784b904dc4c280982765c58a9a345410722f83b60eb9db103bc14638f88820518e3e17897162a6a40e05f40e70858065034c51e8e140a328c80e5018c00614b404302980ae1168ef211a403f001848d00ae08691c8062312802a00bc2ba0b08e3d00ac02a83d89b228c81b60c99a5d00ac02a06da02a8168e8900ac09226c8a3206d9a5e27d8a0200a93ea08c402b6978a02821a4723128062259807e8b3402330281420ec83aa709400b0028106022800b00280ee00a400b41e8e66008806e0349a5a0688aea06e976226a854227a874221883263a9a2ce0f9800a123402339992f24bd80220108bd280a92fe337897a28288f6237921e28a803e4b085423fc94a2086903622587fe7c288fe21940234bd803e4bf92fa0088d2a80992c21508ff21808479) (ReplayFast.packedGroup 6 0x4c4936a01b8e5203f8036811404b336a102246402f05984226bf401b006802e02d86a2012402f006800a37c802d014c00a02d804b00a808a12a402f7a6812204e9369006cde20058de20069e92002802e794804a10a8456113844276a9af272a9d363099e820cb8b1a04f82a250e404b002804a2049da9012c01a7a48c36378402f1af803e76a401b012802e0068bde7e08c6d012c04a00f402f017805668781a676a889600b806a1e5807249392621af82a20a99e52483806685991fa112806e72a897a282970e0268f7e014805a40040731b4924d01ac056687805e01a9e0e085802a019406b0159a1e017801a00a80660838155017c02e0059e9a04e926d015c1a676a801a01586a29099e820179af201a88761a69ca901ac0168218de1017cbde006805601c82ba047810a0dca21e7dca33605e8676164405700680727e38b027da81a679a802e006924e1b48126804404b00b81467a6803649b402f00b8186063802f76a802e0509a1d00bc01a76a802e21d9caa0cb804900bc01a0159e0e1369e9608082266d3802e8e69f6a20a92ee79a402f0159e0e08a801a01f92ce76a802e2f798da638805e7a0832e72a80ae447837e505405f7e08019015c01a76a835a012402f006802e68780ce01f835e0ca9e8272a80ba8e5818a0f5402f006818676a810a0ae811e00b804b7e09e8100bc07242a81de02980fa26d98da638835a0cb9e0e72a844a505a27214c876e8cd401b6ff801a012802e0159a1e02998da63882b67a083220d3817272a40570d483420c7807500bc01a0158e3e76a802e012805e10d843e72a9e521af806a0bc9a1d01ac0a60478f1a01aa2720b6a35a22ba129017ce3e63698e22704057015804a0068c6237880922308e41015dbfe0619a1e015804a00683ba1079caa8eb8e7239680a2216808284f404b0129a1e0618bde006804a687805e0379daa38f8c6e1f8a44272a83d20579e9a490801610f810649340df6ff818676a8e3e0d183167a0a44272a405f0069bfe783805e0cf834e0c6807776a9e827eb9ca9017c01a0129a1e78380a66ff80de6d3891e01780ea03d81322b682d27a58ade79a87d28bd807684b890e0f081de08d41330129a1e0069bfe6d3805e3988e363d0811e0669b4d03dc0ea6ff80de6d3805e006804a68780a679d9e822b18b128f08e6239a84f638d8f722d8878a1e89e6a01d8afe1d4a12e0f088f6080816e06740eb0129a1e0618e3d037c01a0129a1e06d8499012c04a033c0ce76a404b006847238f804a2f99ca9012c01a11c810a38f9bfe0d098da63882f2090843e041401b6ff81a676a8e3e0069a1e0d0804a79d9af221c8bde496888a82689fe13e40a35859e69012daf20699daa0069a1e6ff83420158e3e0be9e6a2b780de0699daa6bc801a6878e3e0be9e6a1cc9e822cc801e3158ae60288de1006c1a6012806a38f811204c80920068de1012dbfe0699daa01280ae72a831606f9af203a874a06e404b06f806a0698e3e0ad9e8206a804a03d41ab2328f19012c02e01a9daa6ff834638f8112012816e08081aa6d3805e8f0805e52e8e6105cc17278341bf0698e3e00b8f1a06f82da83a41bf6bc81a676a9e762f79bfe38f8f1a826887202b9caa0c5925906ed15e79a41a70339a1e061c18600f40cf033818f00f9a1e0518022378418705186d6378415f36e8a5a1e540df7ce9ca9026c32a02683d203741571359b4d050c35e0d09e827e09bfd049c4da1358f327a541071af9e51038c0161c340d35758e9a39740c35fb839e63d40bf70a9e7e0e79d5d027c1d60658d120e99071008c122091401f023803e008801e0238e8e37d4023030809e02f8e3e04488aa278808e10f844231c802209685da17395060c484f1008c1128979f6600892a613d80d20978141030c0be38f811222a89e20418d9a007808e049843203897167d98ef22a692a631a8c721dda16e030a46289c84b9049c0be00b801e02384f21288cbd038c25a02f802e007808e80984a234340c3501806e32a9b3a4be409f02f8e3e044809d02fc08e00f402313c89624a9401f02f8e2e02480be292a2b686395ee02280e228c808e0078006049942e01b802211188c203040230449012090807a1428b3635888d9007c08e00a809202f8a4a846802205588c2007412728c80060498446296811224f8241049c08a02495ee001942e28c88c20fa834a044850609040c30d28bf24e08dda108401f02f8a4a024801e022808e00a80e228c8e3e22a8112404812601e84f213d81428b38432281825a18540bf023802a030408f02f8112005815e27888aa090818609c974a023418702f815e22a89e204484f280997160238a9a061415f02f811206940bf38f81462fc81ae1e5815e3578d9a02f8c5e1118a424d740bf06381ae02f41b33408d5e4d941af38f814603140bf0638e3e05180be2fc418f044801606381a7001a43a7cb81a21bb81a613c85de09d41a71309f91068ca360c2418f0448c6a8b7974a))) (q (q (ReplayFast.packedGroup 6 0x4b492621868eae3fc401b014800a006804a004802a04e80520028ff24118ee2064857e053401b0229219004c052002936200d80128e3923d004c0524d882a20024003000820200780520044003019801a0008029006c00a007801a0748031000c01e0009232002a40a006401f002824e00782a66978065007caa2007801a009805235e90463b88622181865a49840270149361007c01a007800a00982a60aa8066432802d009c00a00f8029007c02601180660a9801d011c02600680024ac82aa4af401f01492b1006c04680a936e430801e4b68d360138066000935e87491fa83ea16601b8a0a25e80564ae801a43883ba052868a0b6889e4cb40570138066000801e87490c200b404f0808047014804500fc0524d7a40a48c824e6648f4a4b4936218485fe3c3837900cc2a248f402b014803e4d680324e440030008029012c0020254043000816900fc0024bd402700092a1007c0024be401b000868d005c86200080427da8e3e006810e216803e28089fe27d8092119801e09682720058ef22a28e6631b802657a403f21880020ae82c202080920128df62fc401b7da803e21880420248e3e044801a897404b00083f2114403f00088620129f6a00f88a9012c8522818002514400700189b9011c0020564043000803d00ec00234340370a9806500cc2a68e3806500bc18a85981b6082401b0008d421628df600340175c58e3d002c00200240130008e65003c05e0034003005800200491be098801300b8012000801a5d289ba007811209683867ea905100bc0028ada09e24f8a32006809205884fa007825a41480ed000c01a000802e00c86ee058805a0248012217911229086625d280360af912a453913e0b787c500dc00200b80320588092004a02600686ee03485d2016825a217911229086625d28bce31e811a1f180365484033058809215e801100bc01a0008e3e1bb857a0318011000c02e00c80125e5802e006800200c87022fc40030c2803200485da096803a00084f900ec02e00c9796004403300b801a06b80320c28a32125817500cc09a038402f0108012058801a00b80720c2825a7ea8032174800100cc5f613a8d464de402f5738309003c00e00c802e702403302890e9003c00e0289de1000c01200680160c2866680980022588031000c01200688e6000919241481a1000c702000403309694e27e685f6134801d008c00201a8a05006cea629e801a5c591920c284d6809401b005801a821801a80a8011006c01a3a98b027e080169148e0a00e830a008801219aa2228f68516065806200c809d008c016006803a0c2854e0218ea62c09f829149f6a382802260780921208a4a1b9886a0709f465b4866619aa3b25ba84222b396c500ec07e0ae86ee13584be179801202486dd006cea62c080169149f6a382870e2fe8136135803a1e5801a09b823e35681225ba403b9148ea62c081362fe9f8238281b2381403334281d500bc3ae0064013004a452004816200b803201c807600591124718796290a3da39d4033654801100bc0126548012058814600e812e04a885e2188002023896200b800631180460939f9a00c87ee015804a0af80d6446404b0588bc204b82b23aa86ee054403383a849a00c82ad011c1460f1403b0048162023870100bc5a624a86a5004c04a011814600e80ae0ae807e00485a61bb84be0ac83f6127a2c1004c04602b9f8201f804a051803a0019f6a7e2a16e004a00a3e881b6060876a81589b603e95ee7bf802e02a84221c0a0720139b0d004c1467e29f8201f82ba004a3d212682ae0294013051870281c80e600499ca0e99a7902bc04a01181462fc803a1c0404b011800690e4047005870e005803a01184da9128bfa04d8796357804a4d94047005804638f403b00591c205197de02b808e09d814636684de13881b602c95ee83a80da085803902bc14646f409f0e99d7d018c09e81c404b1368ea67e08a7a08b8bfa04d87963408e05011c2c290e80065c5811229e8a8a2a6810201180622db8c721f587ca012801d02ac09e065804e81c402f1e5851600b40a788883f614540a30ec8cd5026c40e0c2408f38280732f48082005808e20c809201c8bf25f780b227e9a5e05f80b204b812a03c90aa87080320aba2228cc8d1216c94fe07c408f02680822f4a02e023409b0208a0289d408b0a892d1020cbd200f8e3d000c0c200040772178e3d01cce3e0518d9101ac9ea4b781cd017d1c66548256016c05e471995221788565218bce2f091c60b0978e02480721f0805a30391a20468b41017d1c6654885621788625218bce2f0805e04b896209683ba47182c2044882a34e8c0e046806a020807679f9c0a68a9e6e7a782ce72d408377199e66f29dd271e82ce77940770ea99827069c426df86aa0bc407308e8ac101ac2c202a843e032405f47199520b0885e2158bce2f08962271811a016c25a34e40577f2948602f8c460b587b21e89a49014c0920148df20488a4a76296a6863932a) (ReplayFast.packedGroup 2 0x361800a0968276138807a3508c6227888aa7ba400f0008012002825a3a78275001c01a014800a096800209d8012138807a3509796003a2460018116008401b0148041004c00a096800209d807a3509fe67c08bd2313901203484ca4e8400b006802a004813a014800a8e380660a98582)) (q (ReplayFast.packedGroup 1 0x2825a00080120148006361800e13e801600688663e1801e3b98039007c0122748009006c0020048006) (ReplayFast.packedGroup 0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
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
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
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
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1052:=zu 20 0 [21,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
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
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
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
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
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
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3069:=zu 59 0 [63,51,43] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3304:=zu 63 1 [61,55,47] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3463:=zb 14 2 (by decide)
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
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3560:=zb 24 4 (by decide)
  have Z3561:=zb 24 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3610:=zb 30 3 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  intro h8 h16 h22 h70 h72 h78 h84 h90 h94 h110 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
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
  have good : Claims4 f s28095 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 8 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1172,(zp true [11,31,47] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨bk45.1.1.2.2.1,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2816 120),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(zp true [14,37] [32] 0 1 (by decide)),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1362,(zp true [14,38,61] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2177,(zp false [30,53] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨Z3063,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z3063,Z3063⟩⟩,⟨⟨Z565,(R (R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z565,Z565⟩,⟨(R u22 Z1528 22),(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk109.2.1.2.1.1,(zp false [3,27,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3320,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z983 u84 84),(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1673 u94 94),(zp false [3,6] [46] 0 1 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,30,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 34 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 62 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1189,(zp true [11,47,61] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨(R Z1965 u6 6),(zp false [20,39] [40] 1 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u120 Z2878 120),(zp false [17,54,63] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z340,(zp true [22,61] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1403,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u127 127),Z1403,Z1403⟩,⟨bk107.1.2.2.2.2.2,(zp false [57,63] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1587,(zp true [28,31,41] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨(R u16 Z2455 16),(zp false [3,33,53] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3434,(zp false [27,53,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z1001,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u72 72),Z1001,Z1001⟩,⟨Z1774,(zp false [6,17] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,27,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R u22 Z1212 22),(zp true [14,22,47] [] 0 0 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2043,(zp false [23,39] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨Z2916,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z2916,Z2916⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1432,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u84 84) u127 127),Z1432,Z1432⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,17,63] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3189,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z3189,Z3189⟩⟩,⟨⟨Z750,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72),Z750,Z750⟩,⟨Z1612,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),Z1612,Z1612⟩,⟨bk113.1.1.1.1.2.2,(zp false [6,9,20] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3506,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3506,Z3506⟩⟩,⟨⟨(R Z1090 u86 86),(zp true [11,14,35] [] 0 0 (by decide)),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨bk107.1.2.1.1.1,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2705,(zp false [17,20,23] [] 0 0 (by decide)),Z2705,Z2705⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u72 72),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u90 Z1336 90),(zp true [14,31,35] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u120 Z2083 120),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2978,(zp false [18,39,51] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R u90 Z501 90),(zp true [47,61] [32] 0 1 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1477,(R (R (R (zp true [19,59,62] [] 0 0 (by decide)) u84 84) u124 124) u127 127),Z1477,Z1477⟩,⟨bk45.1.2.2.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3267,(zp false [23,30,57] [] 0 0 (by decide)),Z3267,Z3267⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1634,(zp true [35,37,61] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3582,(zp false [33,51,63] [] 0 0 (by decide)),Z3582,Z3582⟩⟩,⟨⟨Z1150,(zp true [11,22,28] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1867,(zp false [17,30] [46] 0 1 (by decide)),Z1867,Z1867⟩,⟨(R u120 Z2763 120),(zp false [17,23,54] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩,(zb 53 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1177,(zp true [11,35,41] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨bk109.1.1.2.1.1,(zp false [18,53] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 Z2823 120),(zp false [17,30,51] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1378,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1378,Z1378⟩,⟨Z2201,(zp false [33,53] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z3070,(zp false [20,27,51] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1574,(R (zp true [22,59,61] [] 0 0 (by decide)) u124 124),Z1574,Z1574⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3327,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3327,Z3327⟩⟩,⟨⟨Z988,(R (R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z988,Z988⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,20] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u72 72),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1193,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z1193,Z1193⟩,⟨(R u70 Z1976 70),(zp false [20,53] [40] 1 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u120 Z2882 120),(zp false [18,20,51] [] 0 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z345,(zp true [26,47] [32] 0 1 (by decide)),Z345,Z345⟩,⟨Z1410,(R (R (zp true [19,26,59] [] 0 0 (by decide)) u84 84) u124 124),Z1410,Z1410⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3158,(zp false [20,30,63] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1591,(zp true [28,35,47] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R (R Z2484 u80 80) u110 110),(zp false [3,39,53] [] 0 0 (by decide)),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3465,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3465,Z3465⟩⟩,⟨⟨Z1005,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u72 72),Z1005,Z1005⟩,⟨Z1781,(zp false [6,20] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨Z2642,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z2642,Z2642⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨Z88,(R (R (zp true [7,38] [16] 1 0 (by decide)) u8 8) u72 72),Z88,Z88⟩,⟨Z1254,(zp true [14,26,28] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2048,(zp false [23,63] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨bk113.2.2.2.2.2.2,(zp false [18,27,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z463,(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),Z463,Z463⟩,⟨(R Z1436 u26 26),(R (R (zp true [19,35,59] [] 0 0 (by decide)) u84 84) u124 124),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,18,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R (R Z3208 u94 94) u110 110),(zp false [23,27,53] [] 0 0 (by decide)),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1621 u127 127),(zp true [31,38,47] [] 0 0 (by decide)),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3525,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3525,Z3525⟩⟩,⟨⟨(R u22 Z1096 22),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1840,(zp false [17,20] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.2.1.1.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨Z150,(zp true [11,14] [32] 0 1 (by decide)),Z150,Z150⟩,⟨(R u90 Z1343 90),(zp true [14,31,61] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u120 Z2092 120),(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u90 Z2991 90),(zp false [18,53,54] [] 0 0 (by decide)),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [61,62] [32] 0 1 (by decide)) u127 127),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1505,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1505,Z1505⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3274,(zp false [23,39,63] [] 0 0 (by decide)),Z3274,Z3274⟩⟩,⟨⟨(R Z907 u26 26),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u16 Z1639 16),(R (zp true [37,59,61] [] 0 0 (by decide)) u124 124),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3610,(zp false [39,54,63] [] 0 0 (by decide)),Z3610,Z3610⟩⟩,⟨⟨Z1155,(zp true [11,26,31] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1879,(zp false [17,51] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R u120 Z2774 120),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R u120 Z2774 120),(R u120 Z2774 120)⟩,(zb 54 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 61 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1181,(zp true [11,37,47] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨bk109.1.1.2.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2870 120),(zp false [17,39,51] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1388,(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),Z1388,Z1388⟩,⟨Z2205,(zp false [51,54] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨Z3077,(zp false [20,27,63] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨Z599,(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),Z599,Z599⟩,⟨Z1579,(zp true [26,28,47] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3353,(zp false [27,30,53] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨Z993,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72),Z993,Z993⟩,⟨Z1731,(zp false [3,27] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk49.2.1.1.1.1,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (zp true [7,22] [16] 1 0 (by decide)) u8 8) u72 72),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1197,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1197,Z1197⟩,⟨(R u70 Z1988 70),(zp false [20,57] [40] 1 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u120 Z2886 120),(zp false [18,23,27] [] 0 0 (by decide)),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R Z349 u72 72),(zp true [28,47] [32] 0 1 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1418,(R (R (zp true [19,28,62] [] 0 0 (by decide)) u84 84) u127 127),Z1418,Z1418⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,17,27] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3173,(zp false [20,51,53] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72) u84 84),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1599,(zp true [28,47,61] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk49.1.1.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3493,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3493,Z3493⟩⟩,⟨⟨Z1009,(R (R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1009,Z1009⟩,⟨bk43.1.1.2.2.1.2,(zp false [6,30] [46] 0 1 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R Z2651 u56 56),(zp false [17,18,27] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (R (zp true [7,41] [32] 0 0 (by decide)) u8 8) u72 72),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R Z1279 u26 26),(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2054,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z2054,Z2054⟩,⟨Z2949,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (zp true [37,62] [32] 0 1 (by decide)) u127 127),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1445,(R (R (zp true [19,37,62] [] 0 0 (by decide)) u84 84) u127 127),Z1445,Z1445⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,18,63] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3220,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1625,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z1625,Z1625⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3553,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u22 Z1102 22),(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1849,(zp false [17,24] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,20,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(zp true [11,31] [32] 0 1 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u90 Z1353 90),(zp true [14,35,47] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1510,(zp true [22,28,47] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk109.2.1.1.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3283,(zp false [23,53,63] [] 0 0 (by decide)),Z3283,Z3283⟩⟩,⟨⟨Z958,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),Z958,Z958⟩,⟨(R u16 Z1644 16),(R (zp true [38,61,62] [] 0 0 (by decide)) u127 127),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.2.2.1.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3619,(zp false [53,57,63] [] 0 0 (by decide)),Z3619,Z3619⟩⟩,⟨⟨Z1161,(zp true [11,26,47] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1883,(zp false [17,54] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨Z2801,(zp false [17,27,53] [] 0 0 (by decide)),Z2801,Z2801⟩,(zb 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(m.conC 6 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1185,(zp true [11,41,47] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1946,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1946,Z1946⟩,⟨(R u120 Z2874 120),(zp false [17,51,54] [] 0 0 (by decide)),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R (zp true [19,61] [16] 1 0 (by decide)) u84 84),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1394,(R (zp true [19,22,37] [] 0 0 (by decide)) u84 84),Z1394,Z1394⟩,⟨bk43.2.1.1.1.1,(zp false [53,57] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1583,(zp true [26,41,47] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,30,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3412,(zp false [27,39,63] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨Z997,(R (R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z997,Z997⟩,⟨Z1756,(zp false [3,51] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.2.1.1,(zp false [9,20,63] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1201,(zp true [14,22,28] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2006,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2006,Z2006⟩,⟨(R u120 Z2890 120),(zp false [18,23,51] [] 0 0 (by decide)),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [31,37] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1422,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z1422,Z1422⟩,⟨(R u107 Z2241 107),(zp false [3,17,39] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3181,(zp false [20,53,57] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1604,(zp true [31,35,38] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R u49 Z2505 49),(zp false [3,53,54] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩,⟨⟨Z1068,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z1068,Z1068⟩,⟨bk107.1.1.2.2.1.2,(zp false [6,53] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2681,(zp false [17,18,51] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 44 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u72 72),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u90 Z1287 90),(zp true [14,28,41] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2077,(zp false [27,53] [46] 0 1 (by decide)),Z2077,Z2077⟩,⟨(R Z2968 u26 26),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1467,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u124 124),Z1467,Z1467⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,20,30] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3236,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3236,Z3236⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1629,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1629,Z1629⟩,⟨(R u113 Z2521 113),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3560,(zp false [30,53,54] [] 0 0 (by decide)),Z3560,Z3560⟩⟩,⟨⟨(R u22 Z1110 22),(R (zp true [11,19,38] [] 0 0 (by decide)) u84 84),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1856,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1856,Z1856⟩,⟨(R u22 Z2743 22),(zp false [17,23,30] [] 0 0 (by decide)),(R u22 Z2743 22),(R u22 Z2743 22)⟩,(zb 51 3 (by decide))⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(zp false [20,23,53] [] 0 0 (by decide)),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1516 u94 94),(zp true [22,31,47] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u120 Z3310 120),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z979,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),Z979,Z979⟩,⟨Z1658,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1658,Z1658⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 33 2 (by decide))⟩,⟨⟨Z1165,(zp true [11,28,37] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1887,(zp false [17,63] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨(R Z2809 u56 56),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩,(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 59 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1173,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1173,Z1173⟩,⟨bk45.1.1.2.2.2.2,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R u120 Z2817 120),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [14,41] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1365,(zp true [14,41,47] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2178,(zp false [30,54] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨Z3065,(zp false [20,27,30] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨Z567,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u72 72),Z567,Z567⟩,⟨(R u22 Z1534 22),(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R (R u109 Z2328 109) u110 110),(zp false [3,27,57] [] 0 0 (by decide)),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3322,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R Z984 u84 84),(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1674 u80 80) u94 94),(zp false [3,17] [40] 1 0 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk113.1.2.1.2.1,(zp false [6,39,63] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 62 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1190,(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),Z1190,Z1190⟩,⟨(R Z1967 u6 6),(zp false [20,39] [46] 0 1 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u120 Z2879 120),(zp false [18,20,23] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z341,(zp true [26,31] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1407,(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),Z1407,Z1407⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [20,30,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z618,(R (R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z618,Z618⟩,⟨Z1588,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z1588,Z1588⟩,⟨Z2456,(zp false [3,33,57] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3439,(zp false [27,53,63] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z1002,(R (R (R (zp true [7,38,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1002,Z1002⟩,⟨Z1778,(zp false [6,17] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨Z2626,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R (R Z1226 u8 8) u56 56),(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2044,(zp false [23,51] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨bk113.2.2.2.1.2.2,(zp false [18,27,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [31,61] [16] 1 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1433,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1433,Z1433⟩,⟨bk43.2.1.2.1.1,(zp false [3,18,23] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3195,(zp false [23,27,30] [] 0 0 (by decide)),Z3195,Z3195⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1615,(zp true [31,37,47] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.1.1.1.1.2.1,(zp false [6,9,23] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3519,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3519,Z3519⟩⟩,⟨⟨(R Z1091 u86 86),(zp true [11,14,37] [] 0 0 (by decide)),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1833,(zp false [9,53] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.2.1.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u72 72),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u90 Z1337 90),(zp true [14,31,37] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2086,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Z2086,Z2086⟩,⟨(R u90 Z2979 90),(zp false [18,39,63] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1489,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u84 84) u127 127),Z1489,Z1489⟩,⟨bk45.2.1.1.1.1,(zp false [3,20,57] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3268,(zp false [23,33,63] [] 0 0 (by decide)),Z3268,Z3268⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u16 Z1635 16),(R (zp true [35,59,61] [] 0 0 (by decide)) u124 124),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk49.1.2.1.2.1,(zp false [6,23,33] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3585,(zp false [33,53,63] [] 0 0 (by decide)),Z3585,Z3585⟩⟩,⟨⟨Z1151,(zp true [11,22,35] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1870,(zp false [17,33] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨Z2768,(zp false [17,23,57] [] 0 0 (by decide)),Z2768,Z2768⟩,(zb 53 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 61 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1178,(zp true [11,35,47] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨bk109.1.1.2.2.1,(zp false [18,54] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2839 u127 127),(zp false [17,30,53] [] 0 0 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1383,(zp true [14,47,61] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R Z2202 u110 110),(zp false [33,63] [40] 1 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3073,(zp false [20,27,53] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1575,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1575,Z1575⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3328,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z990,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u72 72),Z990,Z990⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,20] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.2.1.1,(zp false [9,17,23] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1194,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1194,Z1194⟩,⟨(R u70 Z1979 70),(zp false [20,53] [46] 0 1 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u120 Z2883 120),(zp false [18,20,53] [] 0 0 (by decide)),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z346,(zp true [26,61] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1411,(R (R (zp true [19,26,62] [] 0 0 (by decide)) u84 84) u127 127),Z1411,Z1411⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3160,(zp false [20,33,63] [] 0 0 (by decide)),Z3160,Z3160⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1592,(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),Z1592,Z1592⟩,⟨(R (R Z2485 u80 80) u110 110),(zp false [3,39,54] [] 0 0 (by decide)),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3488,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3488,Z3488⟩⟩,⟨⟨Z1006,(R (R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z1006,Z1006⟩,⟨Z1782,(zp false [6,27] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨Z2648,(zp false [9,33,63] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 42 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1275 u26 26),(zp true [14,26,31] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2049,(zp false [23,63] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨Z2942,(zp false [18,27,63] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z474,(zp true [35,61] [32] 0 1 (by decide)),Z474,Z474⟩,⟨(R Z1439 u26 26),(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R (R Z3209 u94 94) u110 110),(zp false [23,27,63] [] 0 0 (by decide)),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z776,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u72 72),Z776,Z776⟩,⟨(R Z1622 u127 127),(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨bk113.1.1.2.1.1,(zp false [6,17,23] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3540,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u22 Z1097 22),(zp true [11,14,61] [] 0 0 (by decide)),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1841,(zp false [17,20] [46] 0 1 (by decide)),Z1841,Z1841⟩,⟨bk113.2.2.2.1.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨Z156,(zp true [11,22] [32] 0 1 (by decide)),Z156,Z156⟩,⟨(R u90 Z1347 90),(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2097 u72 72),(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u90 Z2992 90),(zp false [18,53,57] [] 0 0 (by decide)),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1506,(zp true [22,26,61] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,23,30] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3276,(zp false [23,51,53] [] 0 0 (by decide)),Z3276,Z3276⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u16 Z1641 16),(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3613,(zp false [39,57,63] [] 0 0 (by decide)),Z3613,Z3613⟩⟩,⟨⟨Z1158,(zp true [11,26,35] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1880,(zp false [17,51] [46] 0 1 (by decide)),Z1880,Z1880⟩,⟨Z2777,(zp false [17,27,30] [] 0 0 (by decide)),Z2777,Z2777⟩,(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 61 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1182,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z1182,Z1182⟩,⟨Z1939,(zp false [20,27] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨(R u120 Z2871 120),(zp false [17,39,53] [] 0 0 (by decide)),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [19,41] [32] 0 1 (by decide)) u84 84),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1391,(R (zp true [19,22,28] [] 0 0 (by decide)) u84 84),Z1391,Z1391⟩,⟨(R Z2206 u110 110),(zp false [51,63] [46] 0 1 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3105,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z605,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),Z605,Z605⟩,⟨Z1580,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z1580,Z1580⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3357,(zp false [27,30,63] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z994,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),Z994,Z994⟩,⟨Z1742,(R (zp false [3,29] [40] 0 0 (by decide)) u94 94),Z1742,Z1742⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,20,23] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u72 72),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1198,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1198,Z1198⟩,⟨(R Z1990 u110 110),(zp false [20,63] [40] 1 0 (by decide)),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u120 Z2887 120),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z350 u72 72),(R (zp true [28,62] [16] 1 0 (by decide)) u127 127),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1419,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),Z1419,Z1419⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3176,(zp false [20,51,54] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u72 72) u84 84) u124 124),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1600,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),Z1600,Z1600⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3495,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3495,Z3495⟩⟩,⟨⟨Z1042,(R (R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1042,Z1042⟩,⟨bk43.1.1.2.2.1.1,(zp false [6,39] [46] 0 1 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R u120 Z2660 120),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u90 Z1281 90),(zp true [14,28,31] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2060,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),Z2060,Z2060⟩,⟨Z2952,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z2952,Z2952⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [41,47] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1451 90),(R (R (zp true [19,38,62] [] 0 0 (by decide)) u84 84) u127 127),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3232,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1626,(zp true [31,47,61] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,18,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3555,(zp false [30,39,53] [] 0 0 (by decide)),Z3555,Z3555⟩⟩,⟨⟨(R u22 Z1104 22),(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1850,(zp false [17,27] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [11,41] [32] 0 1 (by decide)),Z165,Z165⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk43.2.2.2.2.2.1,(zp false [20,23,30] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1513 u94 94),(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,23,63] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u120 Z3304 120),(zp false [23,54,63] [] 0 0 (by decide)),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z959,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),Z959,Z959⟩,⟨(R u16 Z1645 16),(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3620,(zp false [54,57,63] [] 0 0 (by decide)),Z3620,Z3620⟩⟩,⟨⟨Z1162,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1162,Z1162⟩,⟨Z1884,(zp false [17,54] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨Z2802,(zp false [17,27,54] [] 0 0 (by decide)),Z2802,Z2802⟩,(zb 57 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 62 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1186,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1186,Z1186⟩,⟨Z1949,(zp false [20,30] [40] 1 0 (by decide)),Z1949,Z1949⟩,⟨(R u120 Z2875 120),(zp false [17,51,63] [] 0 0 (by decide)),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z300,(R (zp true [19,61] [32] 0 1 (by decide)) u84 84),Z300,Z300⟩,⟨Z1395,(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),Z1395,Z1395⟩,⟨bk43.1.2.1.2.2.2,(zp false [53,63] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1584,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),Z1584,Z1584⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,30,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3417,(zp false [27,51,53] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨Z998,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),Z998,Z998⟩,⟨Z1768,(zp false [3,53] [46] 0 1 (by decide)),Z1768,Z1768⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 39 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [7,31] [16] 0 0 (by decide)) u8 8) u72 72),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u22 Z1202 22),(zp true [14,22,31] [] 0 0 (by decide)),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2017,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2017,Z2017⟩,⟨(R u120 Z2891 120),(zp false [18,23,53] [] 0 0 (by decide)),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [31,41] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1423,(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),Z1423,Z1423⟩,⟨Z2242,(zp false [3,17,51] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3182,(zp false [20,53,63] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1606,(zp true [31,35,47] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.1.1.1.2.1,(zp false [3,53,57] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3501,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3501,Z3501⟩⟩,⟨⟨Z1082,(zp true [11,14,26] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨bk107.1.1.2.2.1.1,(zp false [6,54] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,18,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1293,(zp true [14,28,47] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R u120 Z2078 120),(zp false [27,54] [46] 0 1 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R Z2970 u26 26),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1468,(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),Z1468,Z1468⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3237,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u16 Z1631 16),(R (zp true [31,61,62] [] 0 0 (by decide)) u127 127),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2522,(zp false [6,20,33] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3561,(zp false [30,53,57] [] 0 0 (by decide)),Z3561,Z3561⟩⟩,⟨⟨(R u22 Z1113 22),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1858,(R (zp false [17,29] [46] 0 0 (by decide)) u94 94),Z1858,Z1858⟩,⟨(R u22 Z2754 22),(zp false [17,23,39] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(zp true [11,61] [32] 0 1 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [14,37,61] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2155,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),Z2155,Z2155⟩,⟨Z3053,(zp false [20,23,54] [] 0 0 (by decide)),Z3053,Z3053⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1517 u94 94),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,27,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R (R Z3313 u124 124) u127 127),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z980,(R (R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z980,Z980⟩,⟨Z1660,(R (zp true [47,61,62] [] 0 0 (by decide)) u127 127),Z1660,Z1660⟩,⟨bk113.1.2.2.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 33 3 (by decide))⟩,⟨⟨Z1166,(zp true [11,28,41] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1888,(zp false [18,20] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R Z2810 u56 56),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(zb 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 59 5 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1175,(zp true [11,31,61] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨bk45.1.1.2.2.2.1,(zp false [18,30] [46] 0 1 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R u120 Z2819 120),(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zp true [14,61] [16] 1 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1371,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1371,Z1371⟩,⟨Z2179,(zp false [30,63] [40] 1 0 (by decide)),Z2179,Z2179⟩,⟨Z3067,(zp false [20,27,33] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R u16 Z571 16),(R (R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1572,(zp true [22,47,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,27,63] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3325,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R Z985 u84 84),(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1675 u80 80) u94 94),(zp false [3,17] [46] 0 1 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2574,(zp false [6,53,54] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (zp true [7,11] [16] 1 0 (by decide)) u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1191,(R (zp true [11,59,61] [] 0 0 (by decide)) u124 124),Z1191,Z1191⟩,⟨(R Z1969 u6 6),(zp false [20,51] [40] 1 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u120 Z2880 120),(zp false [18,20,27] [] 0 0 (by decide)),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z343,(zp true [26,37] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1408,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),Z1408,Z1408⟩,⟨bk107.2.1.1.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72) u84 84),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1589,(zp true [28,31,61] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R Z2482 u110 110),(zp false [3,33,63] [] 0 0 (by decide)),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3460,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3460,Z3460⟩⟩,⟨⟨Z1003,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),Z1003,Z1003⟩,⟨Z1779,(zp false [6,18] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨Z2628,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [7,37] [16] 1 0 (by decide)) u8 8) u72 72),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u120 Z1236 120),(zp true [14,22,61] [] 0 0 (by decide)),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2046,(zp false [23,53] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨bk113.2.2.2.2.1.1,(zp false [18,27,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z455,(zp true [31,61] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R Z1434 u26 26),(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,18,27] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R Z3205 u110 110),(zp false [23,27,39] [] 0 0 (by decide)),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1619,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z1619,Z1619⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3521,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3521,Z3521⟩⟩,⟨⟨(R Z1093 u86 86),(zp true [11,14,41] [] 0 0 (by decide)),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1837,(zp false [9,63] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨Z139,(R (R (R (zp true [7,62] [16] 1 0 (by decide)) u8 8) u72 72) u127 127),Z139,Z139⟩,⟨(R u90 Z1341 90),(zp true [14,31,41] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u120 Z2087 120),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u90 Z2982 90),(zp false [18,51,53] [] 0 0 (by decide)),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1490,(zp true [22,26,28] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk45.1.2.2.1.1,(zp false [3,20,63] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3270,(zp false [23,39,51] [] 0 0 (by decide)),Z3270,Z3270⟩⟩,⟨⟨Z883,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72),Z883,Z883⟩,⟨(R u16 Z1637 16),(R (zp true [35,61,62] [] 0 0 (by decide)) u127 127),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.2.2.1,(zp false [6,23,53] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3591,(zp false [33,57,63] [] 0 0 (by decide)),Z3591,Z3591⟩⟩,⟨⟨Z1152,(zp true [11,22,61] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1875,(zp false [17,39] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨(R u120 Z2771 120),(zp false [17,23,63] [] 0 0 (by decide)),(R u120 Z2771 120),(R u120 Z2771 120)⟩,(zb 54 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 61 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1179,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1179,Z1179⟩,⟨bk109.1.1.2.1.2,(zp false [20,23] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u120 Z2867 120),(zp false [17,30,63] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [19,35] [16] 1 0 (by decide)) u84 84),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1385,(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),Z1385,Z1385⟩,⟨(R Z2203 u110 110),(zp false [39,53] [46] 0 1 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3075,(zp false [20,27,54] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨(R u16 Z584 16),(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1576,(R (zp true [22,61,62] [] 0 0 (by decide)) u127 127),Z1576,Z1576⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3339,(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z991,(R (R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z991,Z991⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,23] [40] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (R (zp true [7,19] [16] 1 0 (by decide)) u8 8) u72 72) u84 84),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1195,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z1195,Z1195⟩,⟨(R u70 Z1982 70),(zp false [20,54] [40] 1 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2884 120),(zp false [18,20,57] [] 0 0 (by decide)),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R Z347 u72 72),(zp true [28,31] [32] 0 1 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1412,(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),Z1412,Z1412⟩,⟨bk107.1.2.2.1.1,(zp false [3,17,20] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3169,(zp false [20,39,53] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1594,(zp true [28,41,47] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨(R Z2486 u80 80),(zp false [3,39,57] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3489,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩,⟨⟨Z1007,(R (R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1007,Z1007⟩,⟨Z1784,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1784,Z1784⟩,⟨(R Z2649 u56 56),(zp false [17,18,20] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (zp true [7,41] [16] 0 0 (by decide)) u8 8) u72 72),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z1276 u26 26),(zp true [14,26,41] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2050,(zp false [24,53] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z2946,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1440 90),(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R (R Z3210 u94 94) u110 110),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨(R u16 Z783 16),(R (R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1623 u127 127),(zp true [31,38,61] [] 0 0 (by decide)),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨bk113.1.2.1.1.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3545,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z3545,Z3545⟩⟩,⟨⟨(R u22 Z1099 22),(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1843,(zp false [17,23] [40] 1 0 (by decide)),Z1843,Z1843⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 48 2 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [11,26] [32] 0 1 (by decide)),Z161,Z161⟩,⟨(R u90 Z1348 90),(zp true [14,35,38] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2102,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2102,Z2102⟩,⟨(R Z2993 u124 124),(zp false [18,53,63] [] 0 0 (by decide)),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72) u84 84),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1507,(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),Z1507,Z1507⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3277,(zp false [23,53,54] [] 0 0 (by decide)),Z3277,Z3277⟩⟩,⟨⟨Z936,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u72 72),Z936,Z936⟩,⟨(R u16 Z1642 16),(R (zp true [38,47,62] [] 0 0 (by decide)) u127 127),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.2.2.2.2.1,(zp false [6,27,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3614,(zp false [51,53,57] [] 0 0 (by decide)),Z3614,Z3614⟩⟩,⟨⟨Z1159,(zp true [11,26,37] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1881,(zp false [17,53] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨(R Z2785 u86 86),(zp false [17,27,39] [] 0 0 (by decide)),(R Z2785 u86 86),(R Z2785 u86 86)⟩,(zb 54 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 61 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1183,(zp true [11,37,61] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1943,(zp false [20,27] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨(R u120 Z2872 120),(zp false [17,39,63] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1392,(R (zp true [19,22,31] [] 0 0 (by decide)) u84 84),Z1392,Z1392⟩,⟨bk43.1.2.2.2.2.2,(zp false [53,54] [46] 0 1 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z611,(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),Z611,Z611⟩,⟨Z1581,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),Z1581,Z1581⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3359,(zp false [27,33,63] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z995,(R (R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z995,Z995⟩,⟨Z1754,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1754,Z1754⟩,⟨bk113.2.1.2.2.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1199,(R (R (zp true [14,19,62] [] 0 0 (by decide)) u84 84) u127 127),Z1199,Z1199⟩,⟨Z1996,(zp false [20,63] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨(R u120 Z2888 120),(zp false [18,23,33] [] 0 0 (by decide)),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R Z351 u72 72),(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1420,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Z1420,Z1420⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,17,30] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3179,(zp false [20,51,57] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u72 72) u84 84),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1601,(R (zp true [28,59,61] [] 0 0 (by decide)) u124 124),Z1601,Z1601⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,51,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3496,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u22 Z1044 22),(R (R (R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u72 72) u124 124) u127 127),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1807,(zp false [6,51] [46] 0 1 (by decide)),Z1807,Z1807⟩,⟨(R u120 Z2666 120),(zp false [17,18,30] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [7,47] [16] 0 0 (by decide)) u8 8) u72 72),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u90 Z1283 90),(zp true [14,28,35] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R (R Z2073 u8 8) u56 56),(zp false [27,51] [46] 0 1 (by decide)),(R (R Z2073 u8 8) u56 56),(R (R Z2073 u8 8) u56 56)⟩,⟨Z2958,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u78 Z486 78),(zp true [41,61] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨bk107.2.1.2.1.1,(zp false [3,20,27] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3234,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3234,Z3234⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1627,(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),Z1627,Z1627⟩,⟨bk113.1.2.1.1.2.1,(zp false [6,20,23] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3557,(zp false [30,51,53] [] 0 0 (by decide)),Z3557,Z3557⟩⟩,⟨⟨(R u22 Z1106 22),(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1852,(zp false [17,27] [46] 0 1 (by decide)),Z1852,Z1852⟩,⟨Z2731,(zp false [17,23,27] [] 0 0 (by decide)),Z2731,Z2731⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [11,47] [16] 1 0 (by decide)),Z176,Z176⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [14,35,61] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.1.2.2.2,(zp false [20,23,39] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1514 u94 94),(zp true [22,28,61] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk109.2.1.1.1.2,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u120 Z3305 120),(zp false [23,57,63] [] 0 0 (by decide)),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z960,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),Z960,Z960⟩,⟨Z1647,(R (zp true [41,59,61] [] 0 0 (by decide)) u124 124),Z1647,Z1647⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 33 0 (by decide))⟩,⟨⟨Z1163,(zp true [11,28,31] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1885,(zp false [17,57] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨Z2806,(zp false [17,27,63] [] 0 0 (by decide)),Z2806,Z2806⟩,(zb 57 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 62 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1187,(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),Z1187,Z1187⟩,⟨Z1955,(zp false [20,30] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨(R u120 Z2876 120),(zp false [17,53,57] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z320,(zp true [22,31] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1397,(R (R (zp true [19,22,59] [] 0 0 (by decide)) u84 84) u124 124),Z1397,Z1397⟩,⟨(R u43 Z2225 43),(zp false [53,63] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z615,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u72 72),Z615,Z615⟩,⟨Z1585,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1585,Z1585⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,33,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3418,(zp false [27,51,63] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨Z999,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),Z999,Z999⟩,⟨Z1769,(zp false [3,54] [46] 0 1 (by decide)),Z1769,Z1769⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,23,30] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R u22 Z1203 22),(zp true [14,22,35] [] 0 0 (by decide)),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2018,(zp false [23,30] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨(R u120 Z2892 120),(zp false [18,23,63] [] 0 0 (by decide)),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [31,47] [16] 1 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1430,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u84 84) u124 124),Z1430,Z1430⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,17,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3184,(zp false [20,54,57] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨Z724,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),Z724,Z724⟩,⟨Z1609,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1609,Z1609⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,53,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3503,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3503,Z3503⟩⟩,⟨⟨Z1083,(zp true [11,14,28] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨bk107.1.1.2.2.2.2,(zp false [6,63] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,18,54] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u72 72) u124 124),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1306,(zp true [14,28,61] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2080,(zp false [27,63] [46] 0 1 (by decide)),Z2080,Z2080⟩,⟨(R Z2971 u26 26),(zp false [18,30,53] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [47,61] [16] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1469,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u127 127),Z1469,Z1469⟩,⟨bk45.1.2.2.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3264,(zp false [23,30,33] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1632,(zp true [35,37,47] [] 0 0 (by decide)),Z1632,Z1632⟩,⟨bk49.1.2.1.2.2.2,(zp false [6,20,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3572,(zp false [30,53,63] [] 0 0 (by decide)),Z3572,Z3572⟩⟩,⟨⟨Z1148,(R (R (zp true [11,19,59] [] 0 0 (by decide)) u84 84) u124 124),Z1148,Z1148⟩,⟨Z1859,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1859,Z1859⟩,⟨(R Z2755 u56 56),(zp false [17,23,51] [] 0 0 (by decide)),(R Z2755 u56 56),(R Z2755 u56 56)⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1360,(R (zp true [14,37,62] [] 0 0 (by decide)) u127 127),Z1360,Z1360⟩,⟨Z2175,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,⟨Z3057,(zp false [20,23,57] [] 0 0 (by decide)),Z3057,Z3057⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u22 Z1521 22),(zp true [22,31,61] [] 0 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk109.1.2.1.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3317,(zp false [24,30,51] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨Z981,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u72 72),Z981,Z981⟩,⟨Z1669,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u127 127),Z1669,Z1669⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 33 4 (by decide))⟩,⟨⟨Z1167,(zp true [11,28,47] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1889,(zp false [18,23] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨(R Z2811 u56 56),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩,(zb 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.2.1.1.1,(m.conC 0 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1176,(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),Z1176,Z1176⟩,⟨bk45.1.2.1.1.2.1,(zp false [18,51] [46] 0 1 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u120 Z2820 120),(zp false [17,30,33] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zp true [14,61] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1377,(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),Z1377,Z1377⟩,⟨Z2195,(zp false [30,63] [46] 0 1 (by decide)),Z2195,Z2195⟩,⟨Z3069,(zp false [20,27,39] [] 0 0 (by decide)),Z3069,Z3069⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1573,(R (zp true [22,47,62] [] 0 0 (by decide)) u127 127),Z1573,Z1573⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3326,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R Z986 u84 84),(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1677 u80 80) u94 94),(zp false [3,18] [46] 0 1 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2575,(zp false [6,53,63] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨Z35,(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72),Z35,Z35⟩,⟨Z1192,(R (zp true [11,61,62] [] 0 0 (by decide)) u127 127),Z1192,Z1192⟩,⟨(R u70 Z1973 70),(zp false [20,51] [46] 0 1 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u120 Z2881 120),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z344,(zp true [26,47] [16] 1 0 (by decide)),Z344,Z344⟩,⟨Z1409,(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),Z1409,Z1409⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z3153 u127 127),(zp false [20,30,57] [] 0 0 (by decide)),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72) u84 84),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1590,(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),Z1590,Z1590⟩,⟨(R (R Z2483 u80 80) u110 110),(zp false [3,39,51] [] 0 0 (by decide)),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3463,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3463,Z3463⟩⟩,⟨⟨Z1004,(R (R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1004,Z1004⟩,⟨Z1780,(zp false [6,20] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨Z2636,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2636,Z2636⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R (R (R Z1248 u72 72) u84 84) u86 86),(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),(R (R (R Z1248 u72 72) u84 84) u86 86),(R (R (R Z1248 u72 72) u84 84) u86 86)⟩,⟨Z2047,(zp false [23,53] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨bk113.2.2.2.1.2.1,(zp false [18,27,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z459,(R (zp true [31,62] [16] 1 0 (by decide)) u127 127),Z459,Z459⟩,⟨(R Z1435 u26 26),(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R (R Z3207 u94 94) u110 110),(zp false [23,27,51] [] 0 0 (by decide)),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1620 u127 127),(R (zp true [31,37,62] [] 0 0 (by decide)) u127 127),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨bk113.1.1.2.2.1,(zp false [6,17,18] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3522,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z3522,Z3522⟩⟩,⟨⟨Z1094,(zp true [11,14,47] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1838,(zp false [17,18] [46] 0 1 (by decide)),Z1838,Z1838⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (R (zp true [7,62] [32] 0 1 (by decide)) u8 8) u72 72) u127 127),Z141,Z141⟩,⟨(R u90 Z1342 90),(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u120 Z2089 120),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u90 Z2990 90),(zp false [18,51,54] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (zp true [59,62] [32] 0 1 (by decide)) u124 124) u127 127),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1503,(zp true [22,26,31] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,23,27] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3271,(zp false [23,39,53] [] 0 0 (by decide)),Z3271,Z3271⟩⟩,⟨⟨(R u22 Z895 22),(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1638,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z1638,Z1638⟩,⟨bk49.1.2.2.1.2.2,(zp false [6,23,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3596,(zp false [39,51,63] [] 0 0 (by decide)),Z3596,Z3596⟩⟩,⟨⟨Z1154,(R (zp true [11,22,62] [] 0 0 (by decide)) u127 127),Z1154,Z1154⟩,⟨Z1878,(zp false [17,39] [46] 0 1 (by decide)),Z1878,Z1878⟩,⟨(R u120 Z2772 120),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩,(zb 54 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 7 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1180,(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),Z1180,Z1180⟩,⟨bk109.1.1.2.2.2.2,(zp false [20,23] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2868 120),(zp false [17,33,63] [] 0 0 (by decide)),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1387,(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),Z1387,Z1387⟩,⟨(R Z2204 u110 110),(zp false [51,53] [40] 1 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3076,(zp false [20,27,57] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z589,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),Z589,Z589⟩,⟨Z1578,(zp true [26,28,31] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3351,(zp false [27,30,39] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨Z992,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Z992,Z992⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,23] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,17,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 37 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (R (zp true [7,19] [32] 0 1 (by decide)) u8 8) u72 72) u84 84),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1196,(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),Z1196,Z1196⟩,⟨(R u70 Z1985 70),(zp false [20,54] [46] 0 1 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u120 Z2885 120),(zp false [18,20,63] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z348 u72 72),(zp true [28,35] [32] 0 1 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1413,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Z1413,Z1413⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3171,(zp false [20,39,63] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72) u84 84),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1596,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1596,Z1596⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,39,63] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3491,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z3491,Z3491⟩⟩,⟨⟨Z1008,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u72 72),Z1008,Z1008⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2650 u56 56),(zp false [17,18,23] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 42 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1278 u26 26),(zp true [14,26,47] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2051,(zp false [24,63] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨Z2947,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z2947,Z2947⟩⟩,⟨⟨(R Z483 u26 26),(zp true [37,61] [32] 0 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1442 90),(R (R (zp true [19,37,59] [] 0 0 (by decide)) u84 84) u124 124),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk43.2.2.1.1.1,(zp false [3,18,54] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3216,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3216,Z3216⟩⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1624 u127 127),(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨bk113.1.1.2.2.2.2,(zp false [6,17,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3547,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z3547,Z3547⟩⟩,⟨⟨(R u22 Z1100 22),(R (zp true [11,19,22] [] 0 0 (by decide)) u84 84),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1847,(zp false [17,23] [46] 0 1 (by decide)),Z1847,Z1847⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(zp true [11,28] [32] 0 1 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u90 Z1349 90),(zp true [14,35,41] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk43.2.2.2.2.1.2,(zp false [20,23,27] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1509,(zp true [22,28,31] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨(R u45 Z2312 45),(zp false [3,23,51] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3280,(zp false [23,53,57] [] 0 0 (by decide)),Z3280,Z3280⟩⟩,⟨⟨Z941,(R (R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z941,Z941⟩,⟨Z1643,(R (zp true [38,59,61] [] 0 0 (by decide)) u124 124),Z1643,Z1643⟩,⟨bk49.1.2.1.1.2.2,(zp false [6,27,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3616,(zp false [51,53,63] [] 0 0 (by decide)),Z3616,Z3616⟩⟩,⟨⟨Z1160,(zp true [11,26,41] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1882,(zp false [17,53] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨Z2787,(zp false [17,27,51] [] 0 0 (by decide)),Z2787,Z2787⟩,(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 62 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1184,(zp true [11,38,47] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1944,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1944,Z1944⟩,⟨(R u120 Z2873 120),(zp false [17,51,53] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R (zp true [19,59] [16] 1 0 (by decide)) u84 84) u124 124),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1393,(R (zp true [19,22,35] [] 0 0 (by decide)) u84 84),Z1393,Z1393⟩,⟨bk43.1.2.2.2.1.2,(zp false [53,57] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk45.2.2.2.1.2.2,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨(R Z612 u80 80),(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1582,(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),Z1582,Z1582⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,30,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3388,(zp false [27,39,53] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨Z996,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u72 72),Z996,Z996⟩,⟨Z1755,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1755,Z1755⟩,⟨bk113.2.1.2.1.2.1,(zp false [9,20,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1200,(zp true [14,22,26] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z2003,(zp false [23,27] [46] 0 1 (by decide)),Z2003,Z2003⟩,⟨(R u120 Z2889 120),(zp false [18,23,39] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z406,(zp true [31,35] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1421,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z1421,Z1421⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,17,33] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3180,(zp false [20,51,63] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72) u84 84) u127 127),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1603,(R (zp true [28,61,62] [] 0 0 (by decide)) u127 127),Z1603,Z1603⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,51,63] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3498,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u22 Z1052 22),(R (R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R u22 Z1052 22),(R u22 Z1052 22)⟩,⟨bk107.1.1.2.1.2.2,(zp false [6,53] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R (R Z2678 u84 84) u124 124),(zp false [17,18,39] [] 0 0 (by decide)),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,(zb 44 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u72 72),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u90 Z1284 90),(zp true [14,28,37] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2076,(zp false [27,53] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2960,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [41,62] [16] 1 0 (by decide)) u127 127),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1466,(R (R (zp true [19,41,59] [] 0 0 (by decide)) u84 84) u124 124),Z1466,Z1466⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3235,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3235,Z3235⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u16 Z1628 16),(R (zp true [31,59,61] [] 0 0 (by decide)) u124 124),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.1.1.1,(zp false [6,20,27] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3559,(zp false [30,51,63] [] 0 0 (by decide)),Z3559,Z3559⟩⟩,⟨⟨(R u22 Z1108 22),(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1853,(R (zp false [17,29] [40] 0 0 (by decide)) u94 94),Z1853,Z1853⟩,⟨Z2734,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨Z182,(zp true [11,47] [32] 0 1 (by decide)),Z182,Z182⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.1.2.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1515 u94 94),(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3306,(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),Z3306,Z3306⟩⟩,⟨⟨Z962,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),Z962,Z962⟩,⟨Z1656,(R (zp true [47,59,61] [] 0 0 (by decide)) u124 124),Z1656,Z1656⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 33 1 (by decide))⟩,⟨⟨Z1164,(zp true [11,28,35] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1886,(zp false [17,63] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨Z2807,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2807,Z2807⟩,(zb 57 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 62 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1188,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1188,Z1188⟩,⟨Z1964,(zp false [20,33] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨(R u120 Z2877 120),(zp false [17,53,63] [] 0 0 (by decide)),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z321 u8 8),(zp true [22,47] [16] 1 0 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1399,(R (zp true [19,22,61] [] 0 0 (by decide)) u84 84),Z1399,Z1399⟩,⟨bk107.1.2.2.2.2.1,(zp false [57,63] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk109.2.2.2.1.1,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1586,(R (zp true [26,61,62] [] 0 0 (by decide)) u127 127),Z1586,Z1586⟩,⟨Z2435,(zp false [3,33,51] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3432,(zp false [27,53,54] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨Z1000,(R (R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1000,Z1000⟩,⟨Z1772,(zp false [3,63] [46] 0 1 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1206,(zp true [14,22,41] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2032,(zp false [23,33] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨bk49.2.2.2.1.1,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [31,47] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1431,(R (zp true [19,31,61] [] 0 0 (by decide)) u84 84),Z1431,Z1431⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3185,(zp false [20,57,63] [] 0 0 (by decide)),Z3185,Z3185⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1610,(zp true [31,35,61] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,57,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3505,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z3505,Z3505⟩⟩,⟨⟨(R Z1089 u86 86),(zp true [11,14,31] [] 0 0 (by decide)),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨bk107.1.1.2.2.2.1,(zp false [9,20] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.2.1.2.1,(zp false [17,18,63] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u72 72) u124 124),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u90 Z1335 90),(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u120 Z2081 120),(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R Z2972 u26 26),(zp false [18,30,63] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u90 Z499 90),(zp true [47,61] [32] 0 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1471,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u84 84) u124 124),Z1471,Z1471⟩,⟨bk45.1.2.2.2.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3265,(zp false [23,30,53] [] 0 0 (by decide)),Z3265,Z3265⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u16 Z1633 16),(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.1.2.2.1.1,(zp false [6,20,57] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3575,(zp false [33,51,57] [] 0 0 (by decide)),Z3575,Z3575⟩⟩,⟨⟨Z1149,(R (R (zp true [11,19,62] [] 0 0 (by decide)) u84 84) u127 127),Z1149,Z1149⟩,⟨Z1862,(zp false [17,30] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨(R u120 Z2762 120),(zp false [17,23,53] [] 0 0 (by decide)),(R u120 Z2762 120),(R u120 Z2762 120)⟩,(zb 52 1 (by decide))⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (zp true [14,19] [16] 1 0 (by decide)) u84 84),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1361,(zp true [14,38,47] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2176,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),Z2176,Z2176⟩,⟨Z3061,(zp false [20,23,63] [] 0 0 (by decide)),Z3061,Z3061⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1523,(R (zp true [22,31,62] [] 0 0 (by decide)) u127 127),Z1523,Z1523⟩,⟨bk109.1.2.1.1.2,(zp false [3,27,51] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3318,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z982,(R (R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72) u127 127),Z982,Z982⟩,⟨(R (R Z1672 u80 80) u94 94),(zp false [20] [40,46] 1 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk113.2.1.1.1.1,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 33 5 (by decide))⟩,⟨⟨Z1168,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),Z1168,Z1168⟩,⟨Z1890,(zp false [18,27] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨(R Z2812 u56 56),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩,(zb 59 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
