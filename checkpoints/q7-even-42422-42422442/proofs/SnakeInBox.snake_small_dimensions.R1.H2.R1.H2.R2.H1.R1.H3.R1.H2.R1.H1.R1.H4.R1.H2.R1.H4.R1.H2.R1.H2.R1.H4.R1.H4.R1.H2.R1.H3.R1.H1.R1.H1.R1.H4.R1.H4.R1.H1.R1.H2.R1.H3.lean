import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s30062 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138548129325072) (lf 747687705076613156) (lf 155653)) (node (lf 88521357598865) (lf 6863008534118911098904) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362592305) (lf 7084369478396991160372) (lf 4362592305) (lf 4362592305)) (node (lf 1876069) (lf 116009886089258) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370119) (lf 105564055535656) (lf 936845487301591088) (lf 110511187370119)) (node (lf 3020251173) (lf 819754091852234780) (lf 3020251173) (lf 3020251173)) (node (lf 15772262603) (lf 7822284280641524072506) (lf 15772262603) (lf 15772262603)) (node (lf 131407344877774) (lf 738678308946083848) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 9346855575561) (lf 138552156905548) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605713) (lf 86869874638878) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510223439) (lf 936823494854443016) (lf 6510223439) (lf 6510223439)) (node (lf 3260685) (lf 6493992581253686394892) (lf 3260685) (lf 3260685))) (node (node (lf 117110136283269) (lf 1135009370342899728) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482905) (lf 864793387331960872) (lf 1482905) (lf 1482905)) (node (lf 1007709) (lf 1071972719723921428) (lf 1007709) (lf 1007709)) (node (lf 3539273) (lf 801722105317441556) (lf 3539273) (lf 3539273)))) (node (node (node (lf 7158066364012550996100) (lf 107212585287704) (lf 855774096939008036) (lf 7158066364012550996100)) (node (lf 417827) (lf 8265006119719660945432) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 7822284277342989189172) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 1071972721602969648) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 878304194132918326) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125925) (lf 138550679355420) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 1008908579568877626) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8255348851) (lf 6494001586253917896712) (lf 8255348851) (lf 8255348851))) (node (node (lf 97316511015053) (lf 16912769150) (lf 97316511015053) (lf 97316511015053)) (node (lf 92484965266054652776169490) (lf 8264952079822667284510) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085573321) (lf 950352989259120652) (lf 123709085573321) (lf 123709085573321)) (node (lf 3522841) (lf 8781442889593360089100) (lf 3522841) (lf 3522841))) (node (node (lf 12282159251) (lf 711652306021744664) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078618) (lf 138551887462440) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728667) (lf 122609506451536) (lf 1728667) (lf 1728667)) (node (lf 3318163) (lf 801732003874881574) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 112161125400604) (lf 8781587019075087368230) (lf 10000375941)) (node (lf 1026919682161262724) (lf 837756396002066460) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670170696942895236) (lf 1008905281033994292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943819) (lf 122608298131518) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835723) (lf 864793393975787578) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228259879) (lf 105561572507676) (lf 4228259879) (lf 4228259879)) (node (lf 8707854109071898132676) (lf 927847084810944576) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523833403) (lf 7674647250169005228040) (lf 8523833403) (lf 8523833403))) (node (node (lf 114910844559497) (lf 918813493921284112) (lf 114910844559497) (lf 114910844559497)) (node (lf 3557187605) (lf 7822284265248361283614) (lf 3557187605) (lf 3557187605)) (node (lf 1744981) (lf 116009215311886) (lf 1744981) (lf 1744981)) (node (lf 3359023) (lf 8781415869095107444750) (lf 3359023) (lf 3359023))) (node (node (lf 10805780617) (lf 6862900447727854010392) (lf 10805780617) (lf 10805780617)) (node (lf 1423172670111186972) (lf 7084369473998944649260) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 16980353237) (lf 950363985986175012) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 801737501433020464) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 864777994168983582) (lf 8707800044979138199594) (lf 13355835527)) (node (lf 57727649128485) (lf 113254932480028) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877828) (lf 1135017069474545718) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1067481769849749676) (lf 1071986468652433516) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5301854223) (lf 900825489529700416) (lf 5301854223) (lf 5301854223)) (node (lf 11142112670088564097038) (lf 1008922871206674460) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 131405666967695) (lf 138552290558030) (lf 131405666967695) (lf 131405666967695)) (node (lf 2072769) (lf 6272559594774731063308) (lf 2072769) (lf 2072769))) (node (node (lf 12013756563) (lf 1135001673761390608) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 864785690750451752) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 581655) (lf 1062972117136277518) (lf 581655) (lf 581655)) (node (lf 3309885) (lf 936836693356052500) (lf 3309885) (lf 3309885))) (node (node (lf 1302559) (lf 6641602569237720039448) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 8265006130714777223212) (lf 8523341883) (lf 8523341883)) (node (lf 15101206689) (lf 1004407181648838694) (lf 15101206689) (lf 15101206689)) (node (lf 3408255) (lf 1062953976402378814) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138821) (lf 878288798956634136) (lf 8707628904894762926116) (lf 1138821)) (node (lf 123705863954577) (lf 1135007171856482328) (lf 123705863954577) (lf 123705863954577)) (node (lf 1581247) (lf 8264961099116549947444) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 1071979318270083114) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187435657) (lf 864785697394393132) (lf 8781713125362212110384) (lf 110511187435657)) (node (lf 3288703013) (lf 918833285130780700) (lf 3288703013) (lf 3288703013)) (node (lf 8634004080183119200394) (lf 7822320309438543102010) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449944145) (lf 801728703729385480) (lf 7449944145) (lf 7449944145))) (node (node (lf 44531361898505) (lf 138552291123278) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477609) (lf 7084324430306089467934) (lf 4362477609) (lf 4362477609)) (node (lf 5436448841) (lf 122604674154504) (lf 5436448841) (lf 5436448841)) (node (lf 3375377) (lf 6494019602851450667020) (lf 3375377) (lf 3375377))) (node (node (lf 7822230218758660702340) (lf 7822284257551779889168) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228341811) (lf 1008908577555300392) (lf 4228341811) (lf 4228341811)) (node (lf 1007643) (lf 116009618112550) (lf 1007643) (lf 1007643)) (node (lf 3457359) (lf 8781713109969049321492) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483101701) (lf 13086556188) (lf 1062939679261524004) (lf 2483101701)) (node (lf 1466531) (lf 7822338305145354944536) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 1135017069340327988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 116010422960178) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 878307492667850806) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577741) (lf 918836583665713180) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 7822320312737077985344) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846315699) (lf 8781397851398063046664) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697059465) (lf 6862873421732043227152) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816619602099) (lf 7084369466302363254814) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912724066449) (lf 1004400582834143244) (lf 114912724066449) (lf 114912724066449)) (node (lf 3359007) (lf 936825695286984716) (lf 3359007) (lf 3359007))) (node (node (lf 6715326495144419672198) (lf 819738698689249304) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362559533) (lf 113258154016808) (lf 4362559533) (lf 4362559533)) (node (lf 9224371956932425629850) (lf 129757338665068) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473761) (lf 1062940782262845478) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221666949) (lf 123156241842204) (lf 7231916403891613597738) (lf 13221666949)) (node (lf 100066766635142) (lf 927828389891653660) (lf 100066766635142) (lf 100066766635142)) (node (lf 6912860231) (lf 7527109351664846848054) (lf 6912860231) (lf 6912860231)) (node (lf 1941613) (lf 116011631018052) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 927848738104918074) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600049) (lf 1008916274136809500) (lf 7449600049) (lf 7449600049)) (node (lf 8707854107422429315212) (lf 1135030264285364288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846315707) (lf 8707745983091911983112) (lf 16846315707) (lf 16846315707))) (node (node (lf 7674638247921714299016) (lf 79173293146128) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7852171301) (lf 1135017067863932958) (lf 7852171301) (lf 7852171301)) (node (lf 102762974726248130400632852) (lf 950350790370050062) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3522863) (lf 8781451897892126474254) (lf 3522863) (lf 3522863))) (node (node (lf 1946378251) (lf 1134993977716752408) (lf 1946378251) (lf 1946378251)) (node (lf 35738356244511) (lf 8264961094718503436332) (lf 35738356244511) (lf 35738356244511)) (node (lf 1040479) (lf 116009483436068) (lf 1040479) (lf 1040479)) (node (lf 3482023) (lf 96767761514544) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 900827138461597726) (lf 8707664940288851722288) (lf 1122313)) (node (lf 3959791659) (lf 8456044572) (lf 3959791659) (lf 3959791659)) (node (lf 114912455614661) (lf 7822347328837284118582) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 720652915320127496) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365063) (lf 927847087293972544) (lf 87420906365063) (lf 87420906365063)) (node (lf 11142328850567259275278) (lf 123153758814236) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 8191291231262545068174) (lf 138553498517600) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 3187075) (lf 8781316788803793485836) (lf 3187075) (lf 3187075))) (node (node (lf 46731190542357) (lf 7084360451406527102992) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282290327) (lf 94566456066088) (lf 12282290327) (lf 12282290327)) (node (lf 1728663) (lf 116009215361044) (lf 1728663) (lf 1728663)) (node (lf 3408193) (lf 87970863284244) (lf 3408193) (lf 3408193))) (node (node (lf 10551960982613777367054) (lf 7379472332187444281368) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216672799) (lf 1135017068803457068) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892581) (lf 1062965521677123622) (lf 1892581) (lf 1892581)) (node (lf 3539327) (lf 1062957274937262148) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138823) (lf 878301993096364056) (lf 7231916400593078714404) (lf 1138823)) (node (lf 1008894837821472912) (lf 7822257240352062128152) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12953460897) (lf 7527109350565335220276) (lf 12953460897) (lf 12953460897)) (node (lf 7852564549) (lf 1004407182319927344) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803498022609030) (lf 837768490630152227) (lf 8781587032269226901566) (lf 900803498022609030)) (node (lf 59926672416781) (lf 138550545121308) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 8265060181606887161914) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315726385) (lf 6125057697579801018376) (lf 7315726385) (lf 7315726385))) (node (node (lf 44533509398541) (lf 1008922877850550356) (lf 44533509398541) (lf 44533509398541)) (node (lf 105564995944592) (lf 8264916051025648255006) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436448785) (lf 1004380791624548364) (lf 5436448785) (lf 5436448785)) (node (lf 3522833) (lf 765688909446594572) (lf 3522833) (lf 3522833))) (node (node (lf 2080579607) (lf 7822320286348798918672) (lf 2080579607) (lf 2080579607)) (node (lf 8254873643) (lf 927847081589604392) (lf 8254873643) (lf 8254873643)) (node (lf 1810635) (lf 116010289201200) (lf 1810635) (lf 1810635)) (node (lf 3391829) (lf 801730904363253796) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 100066497314844) (lf 7010555472807673069606) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 954846692342661144) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 918833288486420532) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282128667113555558440) (lf 1004410481794383934) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42333143965709) (lf 1008906378532012067) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707655931444491223180) (lf 138550947823644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301381) (lf 7600977398250670227520) (lf 121510062301381) (lf 121510062301381)) (node (lf 13724904574675183108148) (lf 765686710423339016) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 88520417976457) (lf 711647907975233552) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213631667) (lf 819742002056183838) (lf 133603213631667) (lf 133603213631667)) (node (lf 1008921229322190992) (lf 1004410478438940684) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3522847) (lf 1062926485121990668) (lf 3522847) (lf 3522847))) (node (node (lf 1261056275853262868) (lf 918817891967795224) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 3959791645) (lf 123153758814248) (lf 3959791645) (lf 3959791645)) (node (lf 6510321693) (lf 14966587508) (lf 6510321693) (lf 6510321693)) (node (lf 3162467) (lf 801734202898137130) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1006706695) (lf 10939777052) (lf 8781442906086034505770) (lf 1006706695)) (node (lf 1035927981061849222) (lf 86869874556956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503843527) (lf 837769594705231926) (lf 15503843527) (lf 15503843527)) (node (lf 139104127639725) (lf 1071972723750453328) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828891648401546) (lf 1008908577555300387) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449436199) (lf 954875276826345500) (lf 7449436199) (lf 7449436199)) (node (lf 100949364644900102929465414) (lf 138551887904840) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484317) (lf 936823497069035528) (lf 16980484317) (lf 16980484317))) (node (node (lf 1543675923) (lf 1134993977179881488) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 1135023664933797918) (lf 99517816152213) (lf 99517816152213)) (node (lf 120960574963860) (lf 950356287928270862) (lf 120960574963860) (lf 120960574963860)) (node (lf 3359031) (lf 1062927584633618446) (lf 3359031) (lf 3359031))) (node (node (lf 10671579283) (lf 819738698689347608) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956087) (lf 7822257251347178405932) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826975) (lf 1071972720797663268) (lf 1826975) (lf 1826975)) (node (lf 3277173) (lf 855781796473192498) (lf 3277173) (lf 3277173)))) (node (node (node (lf 40133852274697) (lf 1008913529518686238) (lf 8781505959779352690736) (lf 40133852274697)) (node (lf 837764100167843978) (lf 864785690750451740) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 936859236700815496) (lf 1135023666544410678) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1040495) (lf 8707493781512778776584) (lf 1040495) (lf 1040495))) (node (node (lf 113810124955783) (lf 1008911880586788928) (lf 113810124955783) (lf 113810124955783)) (node (lf 401453) (lf 819741997224230942) (lf 401453) (lf 401453)) (node (lf 1712209) (lf 116009215262728) (lf 1712209) (lf 1712209)) (node (lf 3326211) (lf 792721504743063564) (lf 3326211) (lf 3326211))) (node (node (lf 83418980840614172431630340) (lf 6863008529720864587792) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953510069) (lf 954862082686615592) (lf 12953510069) (lf 12953510069)) (node (lf 122059885166742) (lf 950352989795991572) (lf 122059885166742) (lf 122059885166742)) (node (lf 3547567) (lf 738671710534139924) (lf 3547567) (lf 3547567))) (node (node (lf 88521357582479) (lf 8264916047727113371672) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911309471) (lf 927836089694666796) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925351) (lf 950356289807319082) (lf 1925351) (lf 1925351)) (node (lf 878288798419763216) (lf 114359947657296) (lf 878288798419763216) (lf 878288798419763216))))) (node (node (node (node (lf 1335435) (lf 927848735823216664) (lf 8781442902787499622436) (lf 1335435)) (node (lf 1008911880453030032) (lf 7379562404179991855128) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 565315) (lf 837768495193604148) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 116010288742448) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885787659) (lf 927848737702264884) (lf 1071986461069115496) (lf 2885787659)) (node (lf 97318390292645) (lf 900819985864507420) (lf 97318390292645) (lf 97318390292645)) (node (lf 59929625468941) (lf 8265096210403906191418) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657385143260282928) (lf 738665112659066888) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10035389090457605750792) (lf 116561319805012) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12886352016) (lf 6862999530218191224862) (lf 12886352016) (lf 12886352016)) (node (lf 6510223377) (lf 122606285062156) (lf 6510223377) (lf 6510223377)) (node (lf 3293461) (lf 7231916387398939181068) (lf 3293461) (lf 3293461))) (node (node (lf 10671562903) (lf 8265096187314162008080) (lf 10671562903) (lf 10671562903)) (node (lf 102816351084699) (lf 105561572507688) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056415) (lf 116011228725310) (lf 2056415) (lf 2056415)) (node (lf 3359063) (lf 1062939682751217700) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9463472261) (lf 105564055535644) (lf 8781451911086266007590) (lf 9463472261)) (node (lf 125905692565637) (lf 86864103194652) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 8265096207105371308084) (lf 125908377182341) (lf 125908377182341)) (node (lf 16846266603) (lf 122608298033214) (lf 16846266603) (lf 16846266603))) (node (node (lf 81000834017453136196747268) (lf 138550679461942) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288686631) (lf 927847081589604380) (lf 3288686631) (lf 3288686631)) (node (lf 130306960629957) (lf 918839885556187200) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523800631) (lf 7674638242969750470664) (lf 8523800631) (lf 8523800631))) (node (node (lf 114909770817677) (lf 819734300642738192) (lf 114909770817677) (lf 114909770817677)) (node (lf 8929061900174174208146) (lf 837756400565698590) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1745107) (lf 1071979316256817164) (lf 1745107) (lf 1745107)) (node (lf 3309861) (lf 801728704132038670) (lf 3309861) (lf 3309861))) (node (node (lf 10268893321) (lf 138548665876504) (lf 10268893321) (lf 10268893321)) (node (lf 3557138461) (lf 7084360466799689891884) (lf 3557138461) (lf 3557138461)) (node (lf 15101305045) (lf 1004396186398179364) (lf 15101305045) (lf 15101305045)) (node (lf 3342697) (lf 93469226631210) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11208302727) (lf 878300893987373086) (lf 8781505956480817807402) (lf 11208302727)) (node (lf 26940786663433) (lf 102258474024988) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 7822284278442500816950) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307497500845) (lf 130856044576872) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1140973575) (lf 138550948683834) (lf 1140973575) (lf 1140973575)) (node (lf 4228177935) (lf 954876376337989660) (lf 4228177935) (lf 4228177935)) (node (lf 100949364644899552838074382) (lf 954875279644983372) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 14093884496544365527102) (lf 6493893502061884063756) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10134659219) (lf 954842291477217296) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 138549069332510) (lf 34638307680295) (lf 34638307680295)) (node (lf 729111) (lf 1004407180038225934) (lf 729111) (lf 729111)) (node (lf 3522871) (lf 747685509006147604) (lf 3522871) (lf 3522871))) (node (node (lf 12550627467) (lf 954846689523728408) (lf 12550627467) (lf 12550627467)) (node (lf 4228341815) (lf 7379562415175108132908) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457348696) (lf 1004399485067329574) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3187075) (lf 1071954578587369522) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760605864921497911300) (lf 138551552622622) (lf 8781532981377116962864) (lf 79791760605864921497911300)) (node (lf 1053944578863022218) (lf 954857684640038940) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1663051) (lf 138550679945270) (lf 1663051) (lf 1663051)) (node (lf 16040935654) (lf 6493920521460625080328) (lf 16040935654) (lf 16040935654))) (node (node (lf 927828394321764490) (lf 105564056043584) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4362477585) (lf 927828389891735582) (lf 4362477585) (lf 4362477585)) (node (lf 44535523155985) (lf 950356287525617672) (lf 44535523155985) (lf 44535523155985)) (node (lf 3383707) (lf 87970326315020) (lf 3383707) (lf 3383707))) (node (node (lf 117108257235091) (lf 819734305474789392) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581239) (lf 864791188308672552) (lf 1581239) (lf 1581239)) (node (lf 6510288969) (lf 1004407180440879124) (lf 6510288969) (lf 6510288969)) (node (lf 3342661) (lf 7010555462912068419604) (lf 3342661) (lf 3342661))) (node (node (lf 8191210140627843104918) (lf 7084360455804573614104) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105565935583390) (lf 1135030262943186988) (lf 105565935583390) (lf 105565935583390)) (node (lf 1925315) (lf 1004407181917274154) (lf 1925315) (lf 1925315)) (node (lf 878307490117713936) (lf 1071986464424575084) (lf 878307490117713936) (lf 878307490117713936)))))) (node (node (node (node (node (lf 155655) (lf 138551552507920) (lf 8781397866791225835556) (lf 155655)) (node (lf 106113677910169) (lf 7084369463003828371480) (lf 106113677910169) (lf 106113677910169)) (node (lf 175926223028272) (lf 7527091336166825705524) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315726437) (lf 1062965521945559082) (lf 7315726437) (lf 7315726437))) (node (node (lf 84122371432581) (lf 107215269134376) (lf 1062946276331290672) (lf 84122371432581)) (node (lf 3020251149) (lf 837768490630152220) (lf 3020251149) (lf 3020251149)) (node (lf 13758980235) (lf 8265006138411358617658) (lf 13758980235) (lf 13758980235)) (node (lf 7449976937) (lf 747685508200841224) (lf 7449976937) (lf 7449976937))) (node (node (lf 26939175854093) (lf 112163273293900) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477613) (lf 6641602572536254922782) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412305) (lf 950373879711924232) (lf 53331750412305) (lf 53331750412305)) (node (lf 3293453) (lf 7674584201973245181964) (lf 3293453) (lf 3293453))) (node (node (lf 810731505810817156) (lf 7379562399781945344016) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1581209) (lf 918836583665713192) (lf 1581209) (lf 1581209)) (node (lf 761883) (lf 116008409792532) (lf 761883) (lf 761883)) (node (lf 3391821) (lf 8781505944386189901844) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1089541) (lf 89620801110044) (lf 8707745998485074772004) (lf 1089541)) (node (lf 1351843) (lf 1135012669414703128) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 8265006135112823734324) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 1071979318672736304) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 864791188308672547) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 100064014286876) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114897932) (lf 138550948380730) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7852679219) (lf 7674593206973476683784) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697059469) (lf 16913031294) (lf 114908697059469) (lf 114908697059469)) (node (lf 92487031319406406334308386) (lf 1135006072747491358) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858284177) (lf 1004396184787566604) (lf 114912858284177) (lf 114912858284177)) (node (lf 3391773) (lf 792710508016173068) (lf 3391773) (lf 3391773))) (node (node (lf 10671546503) (lf 83565568294936) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998013082) (lf 112158642372648) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056395) (lf 14161281128) (lf 2056395) (lf 2056395)) (node (lf 3375457) (lf 855775199403425830) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074117765) (lf 113262784528412) (lf 1062940778773151782) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 864777994168942620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 138550545727540) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943787) (lf 950373883738456132) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743109) (lf 878307492936286266) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288653839) (lf 918844280247222300) (lf 3288653839) (lf 3288653839)) (node (lf 8117504253868195217548) (lf 8265096213702441074752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980599027) (lf 801715508247674888) (lf 16980599027) (lf 16980599027))) (node (node (lf 114910844690577) (lf 954842291477118992) (lf 114910844690577) (lf 114910844690577)) (node (lf 7852171315) (lf 8265006123018195828766) (lf 7852171315) (lf 7852171315)) (node (lf 64327135043605) (lf 122606285078542) (lf 64327135043605) (lf 64327135043605)) (node (lf 3440943) (lf 7674638246268285353998) (lf 3440943) (lf 3440943))) (node (node (lf 720660063086346376) (lf 7084261376612771282968) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564735) (lf 7379517379178834346028) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 1004407181514620964) (lf 16980353229) (lf 16980353229)) (node (lf 3375473) (lf 855780696961564720) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11208417415) (lf 864780749256523806) (lf 1062942977796407338) (lf 11208417415)) (node (lf 57727112224777) (lf 116553870016540) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 7822338321638029361206) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1135037413930401964) (lf 129756532998252) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 81605370651179753903570950) (lf 900827140743299136) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11142328850567661961254) (lf 138552692867100) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 113813078204559) (lf 1135030265627541588) (lf 113813078204559) (lf 113813078204559)) (node (lf 1843393) (lf 6493920523659648335884) (lf 1843393) (lf 1843393))) (node (node (lf 7748434236364146507923) (lf 774698309201002512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292339) (lf 954857684640038952) (lf 12819292339) (lf 12819292339)) (node (lf 974871) (lf 1071972719321268238) (lf 974871) (lf 974871)) (node (lf 3326269) (lf 87970863185940) (lf 3326269) (lf 3326269))) (node (node (lf 10551960965571011592206) (lf 6715389545532692463640) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216705567) (lf 1135012670756880428) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976714698912) (lf 950367284655325222) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3441023) (lf 1071961175657136190) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204357) (lf 107212584583192) (lf 8781415881189735350308) (lf 1204357)) (node (lf 123708011454623) (lf 819738703521300504) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 1135007173735530548) (lf 106115691323553) (lf 106115691323553)) (node (lf 7852630117) (lf 116009886187562) (lf 7852630117) (lf 7852630117))) (node (node (lf 684626317392527492) (lf 94568939765804) (lf 1062946276868194352) (lf 684626317392527492)) (node (lf 26941055082509) (lf 927840484519739420) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 8265042167208377647162) (lf 1679437) (lf 1679437)) (node (lf 7449944113) (lf 936836692550746120) (lf 7449944113) (lf 7449944113))) (node (node (lf 44533509398543) (lf 113258154016803) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288670225) (lf 7379472335485979164702) (lf 3288670225) (lf 3288670225)) (node (lf 44535388905489) (lf 1062965519663857672) (lf 44535388905489) (lf 44535388905489)) (node (lf 3408145) (lf 7010528436916257636364) (lf 3408145) (lf 3408145))) (node (node (lf 954862087049461892) (lf 8265006115321614434320) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228341803) (lf 138550947823656) (lf 4228341803) (lf 4228341803)) (node (lf 104576584825608356753915930) (lf 122606687879206) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3490127) (lf 747687708834709540) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630585349) (lf 94568939094044) (lf 1071946878650482724) (lf 4630585349)) (node (lf 1351717) (lf 7822347312344609701912) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 900818889976905780) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130857387475110) (lf 1062965522482430002) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 7453250302387237781643) (lf 918841538581725238) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 927843783054671900) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 8265042170506912530496) (lf 130305886871749) (lf 130305886871749)) (node (lf 137455262646450) (lf 6494019600652427411464) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 97317584773263) (lf 7084234350616960499728) (lf 97317584773263) (lf 97317584773263)) (node (lf 102816485367955) (lf 7822239229252087496734) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085556881) (lf 950363984375562252) (lf 123709085556881) (lf 123709085556881)) (node (lf 3408159) (lf 8707800028486463782924) (lf 3408159) (lf 3408159))) (node (node (lf 1253401) (lf 837753097467166744) (lf 1253401) (lf 1253401)) (node (lf 4362559517) (lf 138552692867112) (lf 4362559517) (lf 4362559517)) (node (lf 1810525) (lf 130856044986478) (lf 1810525) (lf 1810525)) (node (lf 3490145) (lf 1071947981517602854) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221798021) (lf 123158389325852) (lf 7674638261661448142890) (lf 13221798021)) (node (lf 126456052375714) (lf 954849988058529820) (lf 126456052375714) (lf 126456052375714)) (node (lf 13893181639) (lf 7822257256844736544822) (lf 13893181639) (lf 13893181639)) (node (lf 7315693645) (lf 116012436226128) (lf 7315693645) (lf 7315693645))) (node (node (lf 774698310208405636) (lf 954865381221548067) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485327) (lf 138551887462428) (lf 7449485327) (lf 7449485327)) (node (lf 8707854109071898083468) (lf 1008911878103760960) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846250171) (lf 936823496263729160) (lf 16846250171) (lf 16846250171))) (node (node (lf 7674638256168252850316) (lf 711647908646338576) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7852171285) (lf 1135019266887221278) (lf 7852171285) (lf 7852171285)) (node (lf 121510330671253) (lf 1004393985898496014) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162419) (lf 8781505941087655018510) (lf 3162419) (lf 3162419))) (node (node (lf 3959660571) (lf 711652312464211992) (lf 3959660571) (lf 3959660571)) (node (lf 69823350956091) (lf 1135007173198659628) (lf 69823350956091) (lf 69823350956091)) (node (lf 778271) (lf 122606553202724) (lf 778271) (lf 778271)) (node (lf 3506545) (lf 1062946279820984368) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13745036271623) (lf 918841536971112478) (lf 8781451916583824146480) (lf 13745036271623)) (node (lf 90068884532266470469812234) (lf 810742494416699420) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 110514274869385) (lf 1135020368009478198) (lf 110514274869385) (lf 110514274869385)) (node (lf 909419) (lf 6272523563778688778248) (lf 909419) (lf 909419))) (node (node (lf 113809185431687) (lf 927848738507571264) (lf 113809185431687) (lf 113809185431687)) (node (lf 1450033) (lf 16912465948) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 1004379691844468744) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 3252619) (lf 738678309214519308) (lf 3252619) (lf 3252619))) (node (node (lf 46732801155093) (lf 7822230214356251344912) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642841255) (lf 837768490630152232) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827015) (lf 122606285127700) (lf 1827015) (lf 1827015)) (node (lf 3440961) (lf 6493992585651732906004) (lf 3440961) (lf 3440961))) (node (node (lf 88521357615255) (lf 7527046284777389129752) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341855) (lf 900814491930394668) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 1071972720931880998) (lf 1925349) (lf 1925349)) (node (lf 878285499884830736) (lf 114359947558992) (lf 878285499884830736) (lf 878285499884830736))))) (node (node (node (node (lf 1204359) (lf 878304192119652376) (lf 7674638258362913259556) (lf 1204359)) (node (lf 1008911880453079192) (lf 8264979098121896673304) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581233) (lf 7822257255745224917044) (lf 1581233) (lf 1581233)) (node (lf 7852564517) (lf 950367285326413872) (lf 7852564517) (lf 7852564517))) (node (node (lf 900803498022609028) (lf 837768497676632116) (lf 1062963868517335120) (lf 900803498022609028)) (node (lf 3020201997) (lf 98964502642716) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162573) (lf 1135019268766269498) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315529777) (lf 6493992579054663139336) (lf 7315529777) (lf 7315529777))) (node (node (lf 44533509398537) (lf 138552692867107) (lf 44533509398537) (lf 44533509398537)) (node (lf 12886352044) (lf 1135001674700914718) (lf 12886352044) (lf 12886352044)) (node (lf 6510223433) (lf 950340894631034892) (lf 6510223433) (lf 6510223433)) (node (lf 3178773) (lf 8707628891700623392780) (lf 3178773) (lf 3178773))) (node (node (lf 3691192343) (lf 7600977371862391160848) (lf 3691192343) (lf 3691192343)) (node (lf 105015911276715) (lf 954868679756480552) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056413) (lf 122607358967856) (lf 2056413) (lf 2056413)) (node (lf 3424597) (lf 855774099891798052) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 107214597963804) (lf 7674638259462424887334) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 1135030261601009688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111478853765) (lf 7822347327737772490804) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315742763) (lf 950373883335802942) (lf 7315742763) (lf 7315742763))) (node (node (lf 42334217805837) (lf 1008906378532118582) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 102263037575196) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323589) (lf 7822338327135587500096) (lf 130306155323589) (lf 130306155323589)) (node (lf 1675403389523623988) (lf 8707628889501600137224) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 97316510998665) (lf 79167521783824) (lf 97316510998665) (lf 97316510998665)) (node (lf 6863008549520194945170) (lf 7084387480700872769566) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229322158224) (lf 1004417075508805644) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178789) (lf 1062926485658894348) (lf 3178789) (lf 3178789))) (node (node (lf 1261056275853262856) (lf 927825091356753944) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4362510381) (lf 16912465960) (lf 4362510381) (lf 4362510381)) (node (lf 6241820749) (lf 950350791846445092) (lf 6241820749) (lf 6241820749)) (node (lf 3228003) (lf 855777398426681386) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2617319431) (lf 13087260700) (lf 792727000690589738) (lf 2617319431)) (node (lf 26940786663461) (lf 94560953106460) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893165191) (lf 7379562420672666271798) (lf 13893165191) (lf 13893165191)) (node (lf 130307900154029) (lf 1071979320820219984) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891447050372) (lf 1008908577555374138) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228210703) (lf 1008918473160097820) (lf 4228210703) (lf 4228210703)) (node (lf 100948774286038799349235726) (lf 8265069198701746569292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139105000063196) (lf 1071931485487693832) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1812111379) (lf 837748699420753936) (lf 1812111379) (lf 1812111379)) (node (lf 12148056213) (lf 954849990877544478) (lf 12148056213) (lf 12148056213)) (node (lf 117112082825364) (lf 1004399483456716814) (lf 117112082825364) (lf 117112082825364)) (node (lf 3424567) (lf 1071934784022577166) (lf 3424567) (lf 3424567))) (node (node (lf 10671579275) (lf 837753097467265048) (lf 10671579275) (lf 10671579275)) (node (lf 4362592287) (lf 8264979109117012951084) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1071979317867429924) (lf 1843297) (lf 1843297)) (node (lf 3309941) (lf 936846589766008882) (lf 3309941) (lf 3309941)))) (node (node (node (lf 40134926016521) (lf 138549068587038) (lf 7674728336952530599984) (lf 40134926016521)) (node (lf 1053944578930204834) (lf 900814488306286620) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 110514207752328) (lf 954863185017077814) (lf 110514207752328) (lf 110514207752328)) (node (lf 909391) (lf 720654014831771656) (lf 909391) (lf 909391))) (node (node (lf 711647915559436422) (lf 1008913531800387648) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362477609) (lf 837756396002148382) (lf 4362477609) (lf 4362477609)) (node (lf 44535523156041) (lf 950349690455752712) (lf 44535523156041) (lf 44535523156041)) (node (lf 3350935) (lf 855771899526365196) (lf 3350935) (lf 3350935))) (node (node (lf 83418980840616371454885892) (lf 7084369458605781860368) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12282405017) (lf 1008905279020367912) (lf 12282405017) (lf 12282405017)) (node (lf 6510288981) (lf 950356288330924052) (lf 6510288981) (lf 6510288981)) (node (lf 3227973) (lf 7010510426915794632724) (lf 3227973) (lf 3227973))) (node (node (lf 105014166282383) (lf 1135001674298261528) (lf 105014166282383) (lf 105014166282383)) (node (lf 864796144299327646) (lf 8265096202707324796972) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990887) (lf 1004399485335765034) (lf 1990887) (lf 1990887)) (node (lf 878301992559493136) (lf 129753110380648) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 1597579) (lf 954870333587488792) (lf 792723702155706404) (lf 1597579)) (node (lf 303139) (lf 7527136356769936703512) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 7379562419573154644020) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 122607358509104) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 1008905279020367907) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 918834384642424860) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 1135023666812846138) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1657385142991847472) (lf 8707601867903835865096) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10035389090457605734408) (lf 138553499082848) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105564995944592) (lf 7084360459103108497438) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912858317001) (lf 950349690724188172) (lf 114912858317001) (lf 114912858317001)) (node (lf 3375385) (lf 7674638245168773726220) (lf 3375385) (lf 3375385))) (node (node (lf 10268893319) (lf 1135023663994273808) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109995) (lf 927851479636181032) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826971) (lf 122608298491966) (lf 1826971) (lf 1826971)) (node (lf 3359067) (lf 90170691846180) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000343173) (lf 107215269134364) (lf 8781505954281794551846) (lf 10000343173)) (node (lf 810742502000967812) (lf 774706000279355420) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172896167502018) (lf 1135023666410192948) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726091) (lf 1062972120357503038) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017453136398098436) (lf 138551552819254) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4228259883) (lf 954868679756480540) (lf 4228259883) (lf 4228259883)) (node (lf 121509793800333) (lf 7822347334334842257472) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056315) (lf 792708308187611144) (lf 2056315) (lf 2056315))) (node (node (lf 114910844559501) (lf 837748699420655632) (lf 114910844559501) (lf 114910844559501)) (node (lf 8929061901273685835922) (lf 7379562407478526738462) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 116007872921612) (lf 1728707) (lf 1728707)) (node (lf 3326245) (lf 936836692953399310) (lf 3326245) (lf 3326245))) (node (node (lf 88520954912905) (lf 83571339657240) (lf 88520954912905) (lf 88520954912905)) (node (lf 11658630516849915559964) (lf 8264952087519248678956) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15101305037) (lf 950356289404665892) (lf 15101305037) (lf 15101305037)) (node (lf 3178861) (lf 1062942981286101034) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355786375) (lf 819744752982736926) (lf 7674728333653995716650) (lf 13355786375)) (node (lf 57727649128487) (lf 105557411561500) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 8265006136212335362102) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127393965) (lf 130856849883240) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080514063) (lf 138550947897402) (lf 2080514063) (lf 2080514063)) (node (lf 7449600039) (lf 1008919572671741980) (lf 7449600039) (lf 7449600039)) (node (lf 114912858300559) (lf 138552156340300) (lf 114912858300559) (lf 114912858300559)) (node (lf 14093884494345342271550) (lf 7674485122781442850828) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10403094675) (lf 1008885487810969616) (lf 10403094675) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 810742494416699432) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 680007) (lf 950367283044712462) (lf 680007) (lf 680007)) (node (lf 3178813) (lf 765699907515662356) (lf 3178813) (lf 3178813))) (node (node (lf 837756402512576650) (lf 1008889885857480728) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576148511) (lf 7527136367765052981292) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457348688) (lf 950357389050527782) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3416479) (lf 97867273240626) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869319544422404) (lf 107212987940894) (lf 936845486496284720) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 1008900880973791260) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 7379562422871689527354) (lf 5302231115) (lf 5302231115)) (node (lf 131407344877774) (lf 7231790284410349322248) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 927828394321764486) (lf 107215269642304) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 532529) (lf 954849988058611742) (lf 532529) (lf 532529)) (node (lf 53331750412361) (lf 1004399483054063624) (lf 53331750412361) (lf 53331750412361)) (node (lf 3293449) (lf 1062937482385784844) (lf 3293449) (lf 3293449))) (node (node (lf 117110136283283) (lf 7084387473004291375120) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499289) (lf 954863182198259752) (lf 1499289) (lf 1499289)) (node (lf 6510288921) (lf 950373880517230612) (lf 6510288921) (lf 6510288921)) (node (lf 3408201) (lf 7674638249566820237332) (lf 3408201) (lf 3408201))) (node (node (lf 8191210140627843104910) (lf 8264952076524132401176) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105565935550622) (lf 1008900882987483180) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925283) (lf 950367284923760682) (lf 1925283) (lf 1925283)) (node (lf 918841536031588368) (lf 129753110446188) (lf 918841536031588368) (lf 918841536031588368)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212048416784) (lf 6494019616045590200356) (lf 77978150488493595035746308)) (node (lf 123705863954585) (lf 7822239225953552613400) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575601) (lf 7600878312461798129716) (lf 12953575601) (lf 12953575601)) (node (lf 7852597349) (lf 1062972119015325738) (lf 7852597349) (lf 7852597349))) (node (node (lf 110510650499205) (lf 123158389325864) (lf 1071953475720249392) (lf 110510650499205)) (node (lf 7315234859) (lf 864790088797028380) (lf 7315234859) (lf 7315234859)) (node (lf 15772278987) (lf 1135012671696404538) (lf 15772278987) (lf 15772278987)) (node (lf 7449976913) (lf 765699906710355976) (lf 7449976913) (lf 7449976913))) (node (node (lf 44531361898509) (lf 954876383787122766) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288702993) (lf 6715389548831227346974) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 936823495659749384) (lf 5436465169) (lf 5436465169)) (node (lf 3326221) (lf 8707601870102859120652) (lf 3326221) (lf 3326221))) (node (node (lf 954846693886673028) (lf 7527136352371890192400) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565331554456) (lf 927843783054671912) (lf 105565331554456) (lf 105565331554456)) (node (lf 1007691) (lf 116009483894820) (lf 1007691) (lf 1007691)) (node (lf 3457357) (lf 8781587009179482718228) (lf 3457357) (lf 3457357)))) (node (node (node (lf 872488965) (lf 107212987154460) (lf 936838889426518052) (lf 872488965)) (node (lf 1368227) (lf 864774699795087384) (lf 1368227) (lf 1368227)) (node (lf 46734412128261) (lf 1135012671293751348) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911047) (lf 116010288840752) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 864791194952532022) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 864793387331960860) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 7527172407557188288576) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986896947) (lf 747672311913824264) (lf 7986896947) (lf 7986896947))) (node (node (lf 88520417992841) (lf 684626310076760080) (lf 88520417992841) (lf 88520417992841)) (node (lf 92487031301390908245950482) (lf 810734802801426462) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085573265) (lf 950356287794053132) (lf 123709085573265) (lf 123709085573265)) (node (lf 3440925) (lf 7674728317161321299980) (lf 3440925) (lf 3440925))) (node (node (lf 12282224791) (lf 774702701744455704) (lf 12282224791) (lf 12282224791)) (node (lf 1126002723126591642) (lf 1008919572671741992) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1663131) (lf 14966587496) (lf 1663131) (lf 1663131)) (node (lf 3408225) (lf 936839992696242214) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 116559171977244) (lf 1071947978162110502) (lf 13221601413)) (node (lf 3691323431) (lf 900806791724777500) (lf 3691323431) (lf 3691323431)) (node (lf 1630279) (lf 7084387493895012302902) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 116011630919748) (lf 16846250155) (lf 16846250155))) (node (node (lf 112709673787525) (lf 900827140340645946) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485351) (lf 927851479636181020) (lf 7449485351) (lf 7449485351)) (node (lf 8707800064226900869260) (lf 1135023667215499328) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980599019) (lf 7674701293364533772296) (lf 16980599019) (lf 16980599019))) (node (node (lf 6493974569610265067656) (lf 1008885487810871312) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 64324987412501) (lf 1135012669817356318) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 950349690858405902) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3457327) (lf 792711606722494478) (lf 3457327) (lf 3457327))) (node (node (lf 2080612379) (lf 7526983234382605828120) (lf 2080612379) (lf 2080612379)) (node (lf 35738356244535) (lf 7600878308063751618604) (lf 35738356244535) (lf 35738356244535)) (node (lf 794719) (lf 950373881590972452) (lf 794719) (lf 794719)) (node (lf 3441009) (lf 882802294725836848) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13356032135) (lf 864777994370547742) (lf 1062942978333311018) (lf 13356032135)) (node (lf 57727649128457) (lf 123151745089564) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 1135019268497834038) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9298226494919463764140) (lf 130856044626030) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87420906365067) (lf 918839888039215168) (lf 87420906365067) (lf 87420906365067)) (node (lf 11142328850567661961230) (lf 116556688949276) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 131405532684431) (lf 1008922873220038740) (lf 131405532684431) (lf 131405532684431)) (node (lf 16913268928) (lf 7674512144379207122956) (lf 16913268928) (lf 16913268928))) (node (node (lf 1220629) (lf 6715425569931664982032) (lf 1220629) (lf 1220629)) (node (lf 12282388647) (lf 1008900880973791272) (lf 12282388647) (lf 12282388647)) (node (lf 103367511432038938879508502) (lf 1071979316391034894) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3350935) (lf 1062937482922655764) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399830) (lf 6862963498122637312024) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 864785694911365164) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 116009617653798) (lf 942183) (lf 942183)) (node (lf 3473791) (lf 936856485370658884) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335429) (lf 878296495538143256) (lf 6567833613938326896676) (lf 1335429)) (node (lf 123705863905425) (lf 7084387477402337886232) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953575601) (lf 819754096684089396) (lf 12953575601) (lf 12953575601)) (node (lf 7315693637) (lf 1004400585250062384) (lf 7315693637) (lf 7315693637))) (node (node (lf 900799099506311300) (lf 107213927465004) (lf 855781793520402482) (lf 900799099506311300)) (node (lf 3288702989) (lf 954862082686615580) (lf 3288702989) (lf 3288702989)) (node (lf 42336231399437) (lf 1135017069742981178) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449747505) (lf 87970057879560) (lf 7449747505) (lf 7449747505))) (node (node (lf 26939175837705) (lf 113260637438030) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477585) (lf 7527046288075924013086) (lf 4362477585) (lf 4362477585)) (node (lf 6510223437) (lf 1071972718918615048) (lf 6510223437) (lf 6510223437)) (node (lf 3440913) (lf 7231889365801174908940) (lf 3440913) (lf 3440913))) (node (node (lf 954862087250813060) (lf 1135012668877832208) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3959840811) (lf 102263037575208) (lf 3959840811) (lf 3959840811)) (node (lf 1827037) (lf 116009886548010) (lf 1827037) (lf 1827037)) (node (lf 3539279) (lf 765702107344224292) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1409392645) (lf 107213926793244) (lf 90167738957860) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 8265096191712208519192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747322053) (lf 7822338320538517733428) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258185) (lf 1071972721737187378) (lf 7047258185) (lf 7047258185))) (node (node (lf 1155085) (lf 927848737836482614) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 954865381221548060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 1135017070145634368) (lf 112713566560397) (lf 112713566560397)) (node (lf 64329148440629) (lf 7231889363602151653384) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 114909770817679) (lf 7822104113566684741648) (lf 114909770817679) (lf 114909770817679)) (node (lf 133603213615283) (lf 8264961087021922041886) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085524113) (lf 1004407179904008204) (lf 123709085524113) (lf 123709085524113)) (node (lf 3473695) (lf 8781587004781436207116) (lf 3473695) (lf 3473695))) (node (node (lf 1261021641035644936) (lf 864774695634042904) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3959857197) (lf 116556688949288) (lf 3959857197) (lf 3959857197)) (node (lf 6510321749) (lf 130856850292846) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 91270203473958) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 16912769052) (lf 792726999885283370) (lf 7231862348606289805445)) (node (lf 126455045701766) (lf 1008893184392282140) (lf 126455045701766) (lf 126455045701766)) (node (lf 15503794375) (lf 8264979114614571089974) (lf 15503794375) (lf 15503794375)) (node (lf 7315497005) (lf 1062965524495695952) (lf 7315497005) (lf 7315497005))) (node (node (lf 918813498284261508) (lf 954865381221621818) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228210727) (lf 109959619084316) (lf 4228210727) (lf 4228210727)) (node (lf 1695823) (lf 138551351033920) (lf 1695823) (lf 1695823)) (node (lf 1135045111048913082) (lf 8707800026287440527368) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 7674638256168252850312) (lf 7084261372214724771856) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12148170917) (lf 1135020366398865438) (lf 12148170917) (lf 12148170917)) (node (lf 120960574963908) (lf 950352989393338382) (lf 120960574963908) (lf 120960574963908)) (node (lf 3227955) (lf 936826794798612494) (lf 3227955) (lf 3227955))) (node (node (lf 2080595987) (lf 774702701744554008) (lf 2080595987) (lf 2080595987)) (node (lf 4362592311) (lf 819749698637578284) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 1062965521542905892) (lf 1843423) (lf 1843423)) (node (lf 3178869) (lf 1071953479075741744) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13745036271621) (lf 927848736225869854) (lf 7674701315354766327856) (lf 13745036271621)) (node (lf 102815948431499) (lf 819749693805658140) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455598217) (lf 927841587252805686) (lf 114912455598217) (lf 114912455598217)) (node (lf 909415) (lf 6493884492663606050824) (lf 909415) (lf 909415))) (node (node (lf 113810124972175) (lf 954868685058244672) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288703017) (lf 774706000279437342) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125265038) (lf 950337595827666952) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 3260675) (lf 747685508469276684) (lf 3260675) (lf 3260675))) (node (node (lf 46732801187861) (lf 1135006071807967248) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 864790088797028392) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826967) (lf 950349691261059092) (lf 1826967) (lf 1826967)) (node (lf 3506497) (lf 6567779561946705330196) (lf 3506497) (lf 3506497))) (node (node (lf 88521357615247) (lf 7600833261072361553944) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691405471) (lf 1135019267826745388) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990885) (lf 1071979318001647654) (lf 1990885) (lf 1990885)) (node (lf 79169333723152) (lf 1062963872007028816) (lf 79169333723152) (lf 79169333723152))))) (node (node (node (node (lf 1597575) (lf 864780748853870616) (lf 792723701350400036) (lf 1597575)) (node (lf 1008911880453079184) (lf 1135009370879770648) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1581217) (lf 8264979113515059462196) (lf 1581217) (lf 1581217)) (node (lf 6778560549) (lf 950373882396278832) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 878304193998700596) (lf 1071971067906293840) (lf 1138699)) (node (lf 7315234853) (lf 837769590141796380) (lf 7315234853) (lf 7315234853)) (node (lf 51132458639373) (lf 7822347331036307374138) (lf 51132458639373) (lf 51132458639373)) (node (lf 7047094321) (lf 6567779555349635563528) (lf 7047094321) (lf 7047094321))) (node (node (lf 10035389073414974177288) (lf 138552692867139) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11879678096) (lf 774706005782396958) (lf 11879678096) (lf 11879678096)) (node (lf 53331750363153) (lf 1004384090159480844) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227925) (lf 765688910251900940) (lf 3227925) (lf 3227925))) (node (node (lf 3691241495) (lf 8265060158517142978576) (lf 3691241495) (lf 3691241495)) (node (lf 105015911211163) (lf 1008911876090232872) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810587) (lf 116010423418930) (lf 1810587) (lf 1810587)) (node (lf 3473749) (lf 936838893184614436) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630683653) (lf 102265520603164) (lf 792724800862027814) (lf 4630683653)) (node (lf 99517413499013) (lf 1008889887871205400) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 1135020367875260468) (lf 125908377247941) (lf 125908377247941)) (node (lf 8255299691) (lf 1004417078864248894) (lf 8255299691) (lf 8255299691))) (node (node (lf 80999653353768227677749252) (lf 1008913531129298998) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 900825483422728220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 8265060184905422045248) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800691) (lf 7010555456314998652936) (lf 8523800691) (lf 8523800691))) (node (node (lf 114908697043081) (lf 774698303697944592) (lf 114908697043081) (lf 114908697043081)) (node (lf 8929061901273753084066) (lf 7822257243650597011486) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1008921229187940496) (lf 116007872823308) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3227941) (lf 720657313769357326) (lf 3227941) (lf 3227941))) (node (node (lf 1261056275853246472) (lf 954846689523630104) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 4362510365) (lf 6715425585324827770924) (lf 4362510365) (lf 4362510365)) (node (lf 6241820701) (lf 1004393987374891044) (lf 6241820701) (lf 6241820701)) (node (lf 3309923) (lf 882798996190953514) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9597689991) (lf 878296495940796446) (lf 8781451913285289263146) (lf 9597689991)) (node (lf 22542605918217) (lf 98959536488476) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503777927) (lf 7527136373262611120182) (lf 15503777927) (lf 15503777927)) (node (lf 139104127590605) (lf 129756532932712) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891648401540) (lf 1008913531397734458) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449600043) (lf 138552155930652) (lf 7449600043) (lf 7449600043)) (node (lf 100949364644900102929465358) (lf 8265096220299510841420) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 14093884496544902529118) (lf 74774576168968) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3422724115) (lf 918813493921382416) (lf 3422724115) (lf 3422724115)) (node (lf 99517749035156) (lf 1135030262003662878) (lf 99517749035156) (lf 99517749035156)) (node (lf 729159) (lf 950357387439915022) (lf 729159) (lf 729159)) (node (lf 3473719) (lf 8781713106670514438158) (lf 3473719) (lf 3473719))) (node (node (lf 12550660251) (lf 864774695634141208) (lf 12550660251) (lf 12550660251)) (node (lf 8523358271) (lf 1135009372221947948) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 950352991003951142) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3252619) (lf 97867273142322) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134926082057) (lf 138549405138974) (lf 882802290967740464) (lf 40134926082057)) (node (lf 1053936882281627786) (lf 918828887084204060) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114362699792520) (lf 1135030263614275638) (lf 114362699792520) (lf 114362699792520)) (node (lf 8523735119) (lf 6493893499862860808200) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600770206283894702214) (lf 138551351337024) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288670225) (lf 864777994169024542) (lf 3288670225) (lf 3288670225)) (node (lf 53331750412365) (lf 1004392885984198664) (lf 53331750412365) (lf 53331750412365)) (node (lf 3514795) (lf 882793497290637324) (lf 3514795) (lf 3514795))) (node (node (lf 83418980840616371656237060) (lf 7822239221555506102288) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1499317) (lf 138550545121320) (lf 1499317) (lf 1499317)) (node (lf 5973385289) (lf 1004399483859370004) (lf 5973385289) (lf 5973385289)) (node (lf 3260741) (lf 6494019607249497178132) (lf 3260741) (lf 3260741))) (node (node (lf 105014032031887) (lf 774702707247513624) (lf 105014032031887) (lf 105014032031887)) (node (lf 105565935583414) (lf 1135023665873322028) (lf 105565935583414) (lf 105565935583414)) (node (lf 1892547) (lf 950357389318963242) (lf 1892547) (lf 1892547)) (node (lf 878304191582781456) (lf 130852622024808) (lf 878304191582781456) (lf 878304191582781456))))) (node (node (node (node (lf 1335443) (lf 1008913529116033048) (lf 7010564478907416199204) (lf 1335443)) (node (lf 319523) (lf 7600923333064909127704) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 7527136372163099492404) (lf 1630403) (lf 1630403)) (node (lf 129757741613220) (lf 1062965522348212272) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 10403029131) (lf 1008905279020490804) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577771) (lf 954863182198259740) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344237589254090412032012) (lf 954865384040333370) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1657384043480219696) (lf 8781388844198808289288) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 79724190736521) (lf 123156242088032) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 7527082316872943042590) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 1004392886252634124) (lf 123709085573325) (lf 123709085573325)) (node (lf 3408153) (lf 792710507210866700) (lf 3408153) (lf 3408153))) (node (node (lf 12282175639) (lf 954842294296150032) (lf 12282175639) (lf 12282175639)) (node (lf 855786745484361882) (lf 954873077803057192) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728715) (lf 116011631378500) (lf 1728715) (lf 1728715)) (node (lf 3391835) (lf 765703206855852070) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074084997) (lf 109962102112284) (lf 882796793409601574) (lf 11074084997)) (node (lf 1026919682631049378) (lf 810734797835190300) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7822338331541218279556) (lf 954862085505450036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906726059) (lf 1071972722542493758) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743115) (lf 100066497904694) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288686607) (lf 1008911876090232860) (lf 3288686607) (lf 3288686607)) (node (lf 130305886822541) (lf 8265069192104676802624) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523833459) (lf 8707655911099364409352) (lf 8523833459) (lf 8523833459))) (node (node (lf 97317584773257) (lf 864770297587531792) (lf 97317584773257) (lf 97317584773257)) (node (lf 1482805) (lf 7527136360068471586846) (lf 1482805) (lf 1482805)) (node (lf 1990867) (lf 122604942688268) (lf 1990867) (lf 1990867)) (node (lf 3162407) (lf 1071944681774759950) (lf 3162407) (lf 3162407))) (node (node (lf 10805780629) (lf 711652306692849688) (lf 10805780629) (lf 10805780629)) (node (lf 1423172670513905708) (lf 1135006073687015468) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 16980386013) (lf 1004399484933111844) (lf 16980386013) (lf 16980386013)) (node (lf 3244397) (lf 1071950180540858410) (lf 3244397) (lf 3244397)))) (node (node (node (lf 10134610055) (lf 878301993499017246) (lf 882798992432857130) (lf 10134610055)) (node (lf 57727112241161) (lf 109955994943516) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 1135012671427969078) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135037413930598604) (lf 14160920680) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 43432789811215) (lf 138551552852026) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449403407) (lf 138552290164764) (lf 7449403407) (lf 7449403407)) (node (lf 131405666967751) (lf 954876379156611150) (lf 131405666967751) (lf 131405666967751)) (node (lf 115457101795695841518534718) (lf 8781289767206029213708) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12013707411) (lf 138548129103888) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 819749693805658152) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 778263) (lf 1004417075643023374) (lf 778263) (lf 778263)) (node (lf 3244349) (lf 792721505279934484) (lf 3244349) (lf 3244349))) (node (node (lf 1946329101) (lf 138548665974808) (lf 1946329101) (lf 1946329101)) (node (lf 69823216705591) (lf 7600923344060025405484) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315920) (lf 1004400584578973734) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359103) (lf 936853186835775550) (lf 3359103) (lf 3359103)))) (node (node (node (lf 84122371432583) (lf 107214463729704) (lf 8707800048277673082928) (lf 84122371432583)) (node (lf 3288703019) (lf 138550008184860) (lf 3288703019) (lf 3288703019)) (node (lf 7181295691) (lf 7527136375461634375738) (lf 7181295691) (lf 7181295691)) (node (lf 16040935630) (lf 7674512142180183867400) (lf 16040935630) (lf 16040935630))) (node (node (lf 927828394254614662) (lf 138551888470088) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 401425) (lf 1008893184392364062) (lf 401425) (lf 401425)) (node (lf 5436465225) (lf 1004407179635572744) (lf 5436465225) (lf 5436465225)) (node (lf 3178765) (lf 87970326413324) (lf 3178765) (lf 3178765))) (node (node (lf 117108257235077) (lf 7822257235954015617040) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953493657) (lf 138550679355432) (lf 12953493657) (lf 12953493657)) (node (lf 5973286937) (lf 116008409694228) (lf 5973286937) (lf 5973286937)) (node (lf 3424585) (lf 8707655917696434176020) (lf 3424585) (lf 3424585))) (node (node (lf 8191210140627843072142) (lf 1135006072344838168) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015844192414) (lf 138550008856620) (lf 105015844192414) (lf 105015844192414)) (node (lf 1990851) (lf 950373881993625642) (lf 1990851) (lf 1990851)) (node (lf 1008913528579162128) (lf 6494001601647080685604) (lf 1008913528579162128) (lf 1008913528579162128)))))) (node (node (node (node (node (lf 1106053) (lf 107212584484888) (lf 7674611236765148987428) (lf 1106053)) (node (lf 106113677910161) (lf 8264961083723387158552) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575585) (lf 7822239241346715402292) (lf 12953575585) (lf 12953575585)) (node (lf 7047258181) (lf 1071972721200316458) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370117) (lf 10939777064) (lf 96764808724528) (lf 110511187370117)) (node (lf 59926403964941) (lf 900818886352863260) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893197963) (lf 864793391492759610) (lf 13893197963) (lf 13893197963)) (node (lf 7449976881) (lf 792721504474628104) (lf 7449976881) (lf 7449976881))) (node (node (lf 26939175854089) (lf 1008919579315667022) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416572945) (lf 6862963501421172195358) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395977) (lf 116007604387848) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162383) (lf 6494001588452941152268) (lf 3162383) (lf 3162383))) (node (node (lf 954862087250813074) (lf 7600923328666862616592) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1531963) (lf 954865381221548072) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 122606553661476) (lf 614427) (lf 614427)) (node (lf 3359055) (lf 81371645935636) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1409359877) (lf 10939072540) (lf 8707800041680603316260) (lf 1409359877)) (node (lf 1400995) (lf 7822320290746845429784) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 864790092957876276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 950373882530496562) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476885643) (lf 864791188510081078) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577765) (lf 900822184887795740) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 7600959383852160712768) (lf 130306155323595) (lf 130306155323595)) (node (lf 8255332403) (lf 8707610875103090622472) (lf 8255332403) (lf 8255332403))) (node (node (lf 97316511015049) (lf 6346364587667236257808) (lf 97316511015049) (lf 97316511015049)) (node (lf 92487031319405306755432466) (lf 6863008537417445982238) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085556937) (lf 1004399483322499084) (lf 123709085556937) (lf 123709085556937)) (node (lf 3522845) (lf 8707745985290935238668) (lf 3522845) (lf 3522845))) (node (node (lf 12282159239) (lf 810731499300290584) (lf 12282159239) (lf 12282159239)) (node (lf 4362559541) (lf 138552290164776) (lf 4362559541) (lf 4362559541)) (node (lf 2056347) (lf 129756533358700) (lf 2056347) (lf 2056347)) (node (lf 3440993) (lf 91270203375654) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 116561319460892) (lf 7010555475006696325162) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 918821190502694940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302198343) (lf 7379535399074901999670) (lf 5302198343) (lf 5302198343)) (node (lf 15772246187) (lf 1062965523690389572) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552868493) (lf 918841538850160698) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259855) (lf 954873077803057180) (lf 4228259855) (lf 4228259855)) (node (lf 8707854109071898132620) (lf 954868682575216704) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980598971) (lf 7674728314962298044424) (lf 16980598971) (lf 16980598971))) (node (node (lf 7674566190327676371080) (lf 138548129005584) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3557072917) (lf 864777998329970718) (lf 3557072917) (lf 3557072917)) (node (lf 102762089264516544363790356) (lf 1004392886386851854) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3506479) (lf 8781442890692871716878) (lf 3506479) (lf 3506479))) (node (node (lf 1946378259) (lf 7822131139562495524888) (lf 1946378259) (lf 1946378259)) (node (lf 4362592315) (lf 7822239236948668891180) (lf 4362592315) (lf 4362592315)) (node (lf 778319) (lf 1004417077119418404) (lf 778319) (lf 778319)) (node (lf 3457393) (lf 936845490254381104) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7305658333200028598407) (lf 878307491057238046) (lf 801737497674924080) (lf 7305658333200028598407)) (node (lf 1400875) (lf 16911761436) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 918834387998048310) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1135037413527748780) (lf 5239505895649074839560) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 113809185431691) (lf 918841539252813888) (lf 113809185431691) (lf 113809185431691)) (node (lf 11142328850567661928462) (lf 138553498271772) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 8781650092566125297862) (lf 138552693211220) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3162371) (lf 8707529812508821061644) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 6862999522521609830416) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819292327) (lf 138550008184872) (lf 12819292327) (lf 12819292327)) (node (lf 1728711) (lf 116008007139342) (lf 1728711) (lf 1728711)) (node (lf 3375425) (lf 1071944682177413140) (lf 3375425) (lf 3375425))) (node (node (lf 10551960982613777399822) (lf 7084324427007554584600) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341879) (lf 7822320301741961707564) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 122606687420454) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506559) (lf 107762877792324) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597573) (lf 878300893584719896) (lf 7010555471708161441828) (lf 1597573)) (node (lf 864779649745617040) (lf 7527109335172172431384) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953575585) (lf 7084387492795500675124) (lf 12953575585) (lf 12953575585)) (node (lf 7315693605) (lf 950363986791481392) (lf 7315693605) (lf 7315693605))) (node (node (lf 900803497552822404) (lf 878301994975412276) (lf 936853183077679166) (lf 900803497552822404)) (node (lf 7315267629) (lf 1008905279020367900) (lf 7315267629) (lf 7315267629)) (node (lf 59928551710733) (lf 900822188511789114) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315726417) (lf 1062937482117349384) (lf 7315726417) (lf 7315726417))) (node (node (lf 44531361882121) (lf 113262784921678) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751766673) (lf 7822194193255813709854) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395921) (lf 116007604486152) (lf 53331750395921) (lf 53331750395921)) (node (lf 3457297) (lf 7674611223571009454092) (lf 3457297) (lf 3457297))) (node (node (lf 1237015) (lf 864770301748576272) (lf 1237015) (lf 1237015)) (node (lf 3959775259) (lf 900825483422728232) (lf 3959775259) (lf 3959775259)) (node (lf 1810643) (lf 122606956314666) (lf 1810643) (lf 1810643)) (node (lf 3375445) (lf 792723705108496420) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483134469) (lf 98966985670684) (lf 1062939679798427684) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 1135023664531144728) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 112713432342661) (lf 1135019268363616308) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047028777) (lf 116010423058482) (lf 7047028777) (lf 7047028777))) (node (node (lf 24740957921293) (lf 954870335600754742) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062946280693907620) (lf 1008908577555300380) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871693) (lf 900825487046672448) (lf 130305886871693) (lf 130305886871693)) (node (lf 1675403390463279156) (lf 7674611221371986198536) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 114910844559503) (lf 1134990678644949008) (lf 114910844559503) (lf 114910844559503)) (node (lf 102816619585683) (lf 1135007172259135518) (lf 102816619585683) (lf 102816619585683)) (node (lf 1008921229322191048) (lf 950367282910494732) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3490079) (lf 936825696092291084) (lf 3490079) (lf 3490079))) (node (node (lf 10330573011789929414664) (lf 900803493189877784) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3959857181) (lf 138553498271784) (lf 3959857181) (lf 3959857181)) (node (lf 6510321741) (lf 14161281140) (lf 6510321741) (lf 6510321741)) (node (lf 3539297) (lf 792727003643379754) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1105927) (lf 16913031196) (lf 8707655929791062081578) (lf 1105927)) (node (lf 1035927981061849222) (lf 138549068546076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512007) (lf 1135009372893036598) (lf 13490512007) (lf 13490512007)) (node (lf 13429720636300764741676) (lf 1062972121565462608) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7527046280383705464964) (lf 954870335869190202) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2886000655) (lf 927853678659469340) (lf 2886000655) (lf 2886000655)) (node (lf 61028331806735) (lf 7822338331533634011208) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980599021) (lf 8781587002582412951560) (lf 16980599021) (lf 16980599021))) (node (node (lf 7674638256168252833928) (lf 7822131135164449013776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170901) (lf 8265096195010743402526) (lf 12148170901) (lf 12148170901)) (node (lf 990909030104334484) (lf 1004396184921784334) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3309875) (lf 8781587005880947834894) (lf 3309875) (lf 3309875))) (node (node (lf 3959676955) (lf 810731499300388888) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211743) (lf 7084387488397454164012) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827023) (lf 1062972118612672548) (lf 1827023) (lf 1827023)) (node (lf 3228021) (lf 96767761612848) (lf 3228021) (lf 3228021)))) (node (node (node (lf 22541666230281) (lf 954870333990141982) (lf 8707718983484380266544) (lf 22541666230281)) (node (lf 129205167038635) (lf 837764092583575580) (lf 129205167038635) (lf 129205167038635)) (node (lf 114362699792580) (lf 8265096208204882935862) (lf 114362699792580) (lf 114362699792580)) (node (lf 8523735119) (lf 7674476113383164837896) (lf 8523735119) (lf 8523735119))) (node (node (lf 113810124955787) (lf 954870336271843392) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288702993) (lf 810734797835272222) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092016033906830) (lf 950340894362599432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 3318163) (lf 765699906978791436) (lf 3318163) (lf 3318163))) (node (node (lf 83417800140907063963435012) (lf 810727106220032016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 855784546461073558) (lf 900818886352863272) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1630359) (lf 950350790772703252) (lf 1630359) (lf 1630359)) (node (lf 3522881) (lf 738671709728833556) (lf 3522881) (lf 3522881))) (node (node (lf 105014166282395) (lf 7822194189957278826520) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691372703) (lf 1135020367338389548) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876131) (lf 116009617752102) (lf 1876131) (lf 1876131)) (node (lf 107212047613968) (lf 1071971071261786192) (lf 107212047613968) (lf 107212047613968))))) (node (node (node (node (lf 1204363) (lf 878307490654584856) (lf 8707655926492527198244) (lf 1204363)) (node (lf 8265006124671624741008) (lf 837753102030815256) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953460897) (lf 1135009372758818868) (lf 12953460897) (lf 12953460897)) (node (lf 15906676933) (lf 1004417077924724784) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 864790095440904244) (lf 8781713142954398154832) (lf 1006739467)) (node (lf 7315234829) (lf 864791188308672540) (lf 7315234829) (lf 7315234829)) (node (lf 59928551661581) (lf 1135020368277913658) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657385143260479568) (lf 7674584199774221926408) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10035389090457605750796) (lf 138552693776468) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105564995944592) (lf 6715425577628246376478) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436416017) (lf 116009215295500) (lf 5436416017) (lf 5436416017)) (node (lf 3277077) (lf 7010555458514021908492) (lf 3277077) (lf 3277077))) (node (node (lf 10268893331) (lf 8265069165716397735952) (lf 10268893331) (lf 10268893331)) (node (lf 138001528610987) (lf 138551350525992) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827019) (lf 122607493185586) (lf 1827019) (lf 1827019)) (node (lf 3539285) (lf 90170691747876) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630814725) (lf 107214866432028) (lf 8781442903887011250214) (lf 4630814725)) (node (lf 125906229502117) (lf 138548666679320) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 927840487741177908) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040960235) (lf 116011228266558) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017446539126980612) (lf 138550679355427) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 918839882200645660) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323533) (lf 1135019269168922688) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523800679) (lf 7231916385199915925512) (lf 8523800679) (lf 8523800679))) (node (node (lf 97317584773261) (lf 810727101253779472) (lf 97317584773261) (lf 97317584773261)) (node (lf 8929043885775664726162) (lf 1135009371282423838) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 696403) (lf 122604942589964) (lf 696403) (lf 696403)) (node (lf 3260709) (lf 792721504877281294) (lf 3260709) (lf 3260709))) (node (node (lf 10268893333) (lf 1008889885857382424) (lf 10268893333) (lf 10268893333)) (node (lf 4362444829) (lf 6862999537914772619308) (lf 4362444829) (lf 4362444829)) (node (lf 6241755165) (lf 950352990869733412) (lf 6241755165) (lf 6241755165)) (node (lf 3342691) (lf 936842191719497770) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10134560903) (lf 810734797835231262) (lf 8707718980185845383210) (lf 10134560903)) (node (lf 57727112241189) (lf 100059182333980) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 7600923349557583544374) (lf 1646665) (lf 1646665)) (node (lf 139104127590573) (lf 129757338239080) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 138550947823651) (lf 1171471) (lf 1171471)) (node (lf 7449436175) (lf 112158642372636) (lf 7449436175) (lf 7449436175)) (node (lf 100949364644900102929432590) (lf 1135023668020805708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 14093884496544902398014) (lf 720654015100207116) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3422740499) (lf 927820693310341136) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 1008893186406088734) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 950363984509779982) (lf 974937) (lf 974937)) (node (lf 3506487) (lf 738678309751390228) (lf 3506487) (lf 3506487))) (node (node (lf 12550627475) (lf 918817891967893528) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956063) (lf 837764097147093036) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 1004396186532397094) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3449251) (lf 1062947379332612146) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79790579942186610048679940) (lf 138549068849182) (lf 8707746005082144538672) (lf 79790579942186610048679940)) (node (lf 8633913990596238000266) (lf 927836086473162780) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114362699776136) (lf 1008906380545622070) (lf 114362699776136) (lf 114362699776136)) (node (lf 131407344877774) (lf 7674485120582419595272) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 927820697673220230) (lf 138551552901184) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 401449) (lf 900806791724859422) (lf 401449) (lf 401449)) (node (lf 5436465229) (lf 950352988990685192) (lf 5436465229) (lf 5436465229)) (node (lf 3547567) (lf 936836692819181580) (lf 3547567) (lf 3547567))) (node (node (lf 99516071190675) (lf 1135007171319611408) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953510041) (lf 98964502642728) (lf 12953510041) (lf 12953510041)) (node (lf 5973385241) (lf 950363984912433172) (lf 5973385241) (lf 5973385241)) (node (lf 3293509) (lf 8707628896098669903892) (lf 3293509) (lf 3293509))) (node (node (lf 8191075032088930599054) (lf 6862999526919656341528) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 864796144299327646) (lf 954857687458938924) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990891) (lf 950363986388828202) (lf 1990891) (lf 1990891)) (node (lf 864780748316999696) (lf 10738368616) (lf 864780748316999696) (lf 864780748316999696))))) (node (node (node (node (lf 1597587) (lf 138551552573464) (lf 801730901410463780) (lf 1597587)) (node (lf 352291) (lf 7822284261949826400280) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 7600923348458071916596) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1062972119417978928) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 98966986276916) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 1008906378532012060) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827885064449117683724) (lf 1135030263882711098) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1990771) (lf 738665113464373256) (lf 1990771) (lf 1990771))) (node (node (lf 88520417992845) (lf 123158389571680) (lf 88520417992845) (lf 88520417992845)) (node (lf 32439284441139) (lf 7822230222052832739358) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858316945) (lf 1004393985764278284) (lf 114912858316945) (lf 114912858316945)) (node (lf 3424537) (lf 8707655913298387664908) (lf 3424537) (lf 3424537))) (node (node (lf 10671546515) (lf 138548129808400) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078634) (lf 1008916274136809512) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056403) (lf 116012436684880) (lf 2056403) (lf 2056403)) (node (lf 3539291) (lf 792724804620124198) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221568645) (lf 109964249595932) (lf 936839988938145830) (lf 13221568645)) (node (lf 1026915284114751620) (lf 819741997224149020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 1135030263480057908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16846282987) (lf 1071979319612260414) (lf 16846282987) (lf 16846282987))) (node (node (lf 112709673787531) (lf 107214598553654) (lf 112709673787531) (lf 112709673787531)) (node (lf 7449485355) (lf 138551350525980) (lf 7449485355) (lf 7449485355)) (node (lf 130306960629901) (lf 1135020368680566848) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523833451) (lf 8781442887394336833544) (lf 8523833451) (lf 8523833451))) (node (node (lf 114909770817673) (lf 900799095143366672) (lf 114909770817673) (lf 114909770817673)) (node (lf 3557187621) (lf 7600923336363444011038) (lf 3557187621) (lf 3557187621)) (node (lf 1728659) (lf 950340894765252622) (lf 1728659) (lf 1728659)) (node (lf 3162411) (lf 8781397854696597929998) (lf 3162411) (lf 3162411))) (node (node (lf 10268876937) (lf 6715326495137909162008) (lf 10268876937) (lf 10268876937)) (node (lf 1423169371576303644) (lf 810742499382820908) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 14832804045) (lf 950357388916310052) (lf 14832804045) (lf 14832804045)) (node (lf 3309933) (lf 93469226729514) (lf 3309933) (lf 3309933)))) (node (node (node (lf 11208351879) (lf 878304192522305566) (lf 936842187961401386) (lf 11208351879)) (node (lf 26940786647049) (lf 112155286634524) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 864791192469504054) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598572) (lf 1071986467847127148) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5301739535) (lf 107214866989114) (lf 5301739535) (lf 5301739535)) (node (lf 7449600015) (lf 113258154016796) (lf 7449600015) (lf 7449600015)) (node (lf 114912858267791) (lf 1008919574685155406) (lf 114912858267791) (lf 114912858267791)) (node (lf 2072801) (lf 720657313635139596) (lf 2072801) (lf 2072801))) (node (node (lf 12013723795) (lf 7084324422609508073488) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 837764092583575592) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 974919) (lf 116008007041038) (lf 974919) (lf 974919)) (node (lf 3277117) (lf 801728704534691860) (lf 3277117) (lf 3277117))) (node (node (lf 10478164980977407000588) (lf 83571339755544) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228341791) (lf 7822284272944942678060) (lf 4228341791) (lf 4228341791)) (node (lf 15101305041) (lf 950363986120392742) (lf 15101305041) (lf 15101305041)) (node (lf 3383707) (lf 104464342908990) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110510650499207) (lf 107214866432040) (lf 8781587024572645507120) (lf 110510650499207)) (node (lf 26941055131661) (lf 94566456066076) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 7600923351756606799930) (lf 13893214411) (lf 13893214411)) (node (lf 16040902862) (lf 666607518621007880) (lf 16040902862) (lf 16040902862))) (node (node (lf 1187857) (lf 1008918479804039244) (lf 1187857) (lf 1187857)) (node (lf 3288703017) (lf 138549068627998) (lf 3288703017) (lf 3288703017)) (node (lf 44535523123217) (lf 950367282642059272) (lf 44535523123217) (lf 44535523123217)) (node (lf 3244301) (lf 6272631652368769122316) (lf 3244301) (lf 3244301))) (node (node (lf 117110136316053) (lf 8264979093723850162192) (lf 117110136316053) (lf 117110136316053)) (node (lf 1581237) (lf 100064014286888) (lf 1581237) (lf 1581237)) (node (lf 761931) (lf 1062965520469164052) (lf 761931) (lf 761931)) (node (lf 3490121) (lf 8781442893991406600212) (lf 3490121) (lf 3490121))) (node (node (lf 8191210140077751713934) (lf 810731504266543128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 6863008549512073887796) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 1004417077522071594) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 138548129062928) (lf 7674593222366639472676) (lf 138548129062928) (lf 138548129062928)))))))
set_option maxRecDepth 524288 in
private def p30062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44d62e486b907d21b5a899c3f1034a42a2898c57b0bb144be33886d8a25b2d9c36f8b648f23112c23a477b8f221f6c3bd512b8a6e15cc2a490cd214944a62a481b10f221f6c38e512783ca158c36b51258e521f7c3d185d8a2471eb439747238fb61c8a890c729223f1f7c3b3511d833242a2333c5cd0ccd446e2e08b66a23317042a84231806e08c288bc5bf085a153a88ac4872179444e04f90e6a223190c33c424f844a18a412750f3844a15c431490f2a21f1c54125510d8242032a885c05f04911cd631e809f054609da06ac0a70b510346068800901a912362468734a21318f413951078c6e0ad2882c0f3220701742b8475f8f821d7a880c1f307e543fe2dc8550a1e701941264ed1814609d23bbc7a10eed3b1e0698ec5895e12fc2d44ec1889a11d2751c2571d452dae5b68b6b07562952737c15d0082060a682c6330c9d340622780208f6f10642a184288f3f08a42f885f704a2004c19d47738452004400b82510be60cea3a5c097020602d2127c065049d1c5631485708e0707640eb80208dcf1b9c00246eb80be09d42f882508d43075c1d044958c32197a246c7d50eb9110e32285a88857106c25e844284d7106430885430855054625c84ab0b51008e1358eb90446008c13d90f3047e010c1468e6e80473b443db800b0046010c02580471cde3b1c0a88e7c82a71f643a541518a8618440ee870304d63ae41118d051a0205441e083bf08020e1c76281531cee0554760834d06c60cca0a9c2230d3e1a8c760834d06c60cda0a8c5430c2210643ae86eb0e2a1dcc3e7817302ea10a421586b102a2054c2be8495091a1a842c5879f21fb06cc37bc6f70e4143de20483f4a1eb168c2634e778d6205cc3e9c48f0fa51ede3db8e768f77179c3dd87d90f61436e86d874aa1e7186473b47b78f6e43ca766c41b08851ede15087b69cef3b341358e771d7143a63ba87d18f821f4286dc7d90eb539de3488eca9a07092412580110be209e23dbceaf04d63ae486d82bd0f6e017c73b47b79d5e09ac75c822321b60afc12686271d9d1cf63ec873c8f37088c025861b04811c0e768833d04d63ae4111834306963b0473e8047048217b484e836506c61c0c76246f38bce1bcc3db473f8cba1c6631c863b0b511c0e1608ea28c03005c136833884d709ac300439184461be411f85e90bd60e4237cc007001209342f882748ddf18f413a46e982aa0c82265c41b0096186c21f44c58836012c30d8440891f1bbc38c423b844608ea1c8c24d002209d21c7c4cb0b221312135c223054e0a9414c8ecd1cde3abc87b90e91d8e186c12090e91d8e186c1538ecd054a39bc14c8eaf21ee026413d833d21ea3b443058ed11cfa00b40ee80990c66087c13d8d051a02340c87e86e90e7e09ac1c8838f091e193c05c87bf09331e84381448f83ba106c2458499091e110c2c5879b0aa21be42e085b90f46176c57350fd805a077420d86fd0f9a02e424584430a821aca87dc02d03ba106c04c821f071a0554135873f0dd21bf438980b902e6122c2a08442a1eb0cf4319821f06a23b04768838d0c161a8c135873f0dd21f3435750e9854a39bc14c8eaf01320a9c7668633043e09ec306849721d243d4760838d04d61cfc37487bb0c9d43d6018841906a243d473e50f98dfe1f543b950e9854a39bc01882a71d9a125c306841905323abc87b80990c66087c13d8223048217b4768864f0f761ef437486eb0e7e1dcc135842b070e0e342a18ec121d239f287bc09904f6008c02580471d8e39f420c860d092e43d60ee80b90dfe1bac3b9842b0a863b42300c22321e23b1c87980090046010c0238e6f1cfa180411e833d069a3b04768822102aa1a8c2a181dd02e61c4c374874b064e0e1c1c682711d5d18060238e7d008639bc01180090832088c2f586010c323b3476884970a8610ac3b986eb0dfe09d47578099050e077405c50f3a1e23b1c111823b047e0cf41a9834d0bd6180473e8ec11da205542a182210d461ac43e686e90e960c9c1c3838d04e63aba878c2230096186c11f50ef8faa1cd2876c05f049900ce3078033046543ae32380a904ed43a60ae83388f671bac3d985e6a1cf190c13a46678b72178a331c6630bd6199a872c70901f71f7c39440f981f2004407d4f6f86920d2c7b750e3815216a2870c0a50b51437e051863d04f1437631386370d01436e7518eb905723aba86cc5cd0a5a178a86bc5cd21ab14e42b84e9984b6094c74c50d38b9a147423f84e8a17f173c85f50d18c8619ea695cd2b1a5a15c2867c3fb1b8518fe31f86768d971b2c36485fea16742cc0ff864183a6008231fc6410c7e16a2866c7a521971f6c3c850c983a602aa3c9c5b50a8e077c392c7930fae1c92863c5b103be175c862c7230fb61e9237ac6f50f1515762b1855d0dad430e2e7844b08fe146c27450c18b9a148485fc44b09d942f622585cd0a4213a285dc6c70da519fe32182788cfb19fc2f8867ca1731ca43ef871aa16f172c0e786c103ce42d636b839f8e5e1eb43f3439d873e169c1ce50b3833e07440ff50b1a1622abc1d48a7aa1630eac1db8bd2a15f0c3428880b1022d42b62e581c5214d42ae32886570bfd42a60ea81f8a14f0f3c85150a58b8a15cc2d685d8a14706540f250a18b8a14642bd85dca13f15ec2ea40a1813a02842d4509d82ba0cda84dc21b0461) (ReplayFast.packedGroup 6 0x1e2e2ac855706c11d4e29c915e8ea302c427c81168df314e488b46eb8f921f1a2a6c19316bd10c6218854c85c31b1c37c8be5162a075417083f107420ca41da8bbe85c32f943978bfb0dd627d40ea85b10d8e2f343c583a107460c7413381930af6171417983cd048a0d6c3a887530fbe1f5c38d87a30e8606cc84f82e105c601d427880d70cd2133c5f590bf17e11e2e5f286eb13ea1cbc2d885c5226245048c846eb86f61cbc5f282f3033207542e8888b0d8e2f343c5911d03fe0e8c10080a30dd62f943978311079a459a3c5c72f17ca2f34179819903aa16c42e2888b23221db412287ad06261eac88585db040214644b146f98f161be44444b0b8f561eb43b6895f85e60f5420148898e5e2c442e483d50b620c24201876d0f5a1eac2ed90a50baa14345878b0b161a14e42e0915e8df3257c44486c703aa0e8c1d0822923020cbc37c80a3065244cc397837b043204ac09282750bd608f417983d51d6a40c412a900e8df3028c02f86f921da17d4010488992be22245e483d11e0d22263979193232a0f4444451958b92278c584c2f307aa2c228c9c6c703aa0e8411483a30ba2066488e81ff0402028c375872f06222f041e882f322cf0914818495f87860fc44af8f06a29f1d9c201510f8aee459a783c72f17922f761798bc58d722f0e2e486710806446c36d495f87e207544af45518a7217042a8495f87861724397895f1112278c1798b09a2e62d92444c5b10b9222224afc5b1078617442e4872f03322c245e281f305e6100c3b3876d0fbe1eb43a887dd0f5617642ed85590aae15e427886db0cd2463c4af90bf17852f16188872f17820bcc1228d9121e63e7a5e0c381076a2ed2584c1990b6217442e4820103ee03b4444895f8b922f14179867508061d9c3b687df0f5a1f743d586db0aae1762444c6b905e6091420187670eda1f7c3d687510f56453c1b0478b96122f840ea86c70f160e84444918122660ca45dc80d717c217241bd89e70432059c0768bdd0cea2d945af87a30ac2158c3ef87870fba13642c286d491131cbc5f08bc11112279c35c83e7048a443a444cbc10d8e07541d185d11112066488e81ff0402028c37583e712be1cbc188824505ea40c23c5c72f03aa174444485c90d8e0f0c1f88bc10d72091488789e703323c1c2e1919312be0c4417a910b03e646545ee86750a06037c3c55195a18611fc5ec85a900e6070467c510b8ba207dc8858f9ea32706643978bc1048a1744444820103ee03b40748bdd049219d433e8faaa21f064c2bd83610ea21f7c38d81b102ca05a45b38bde9e0f2f6c39783f1178209141e185d1111206648c9895f0622034417a80b11e0e34948875193833207542e8820103ee035c0768bdd09ea19d435c85c90f171e2c1ae8361063a15841d284d704ce1e3417487498ee21d223c5c5c90eae1d4c3d687d70f161f8c26a85850db946461e1918ca31f09141b0518d85e6100a8c5c7e50e8b1f243a251898b861b4a8c3c5390aa146161f190b58b9242d28c1c18102f600828c0c5d1034a07540ff517f8b821b4a8bec0b103bd45ee23f85a8a2f31ca43ee81e50b121b5a85ad0b503c944ce2e89132a2ef0794890d121080501f6041807d00411e663ef87508acb1f7c3cc8564a2eb1d6c1df5173a282100a89ac58922691dbe3b8876ea2e31f943c4c7c90f1145b603881b2a2cf05a40d8515587ca428a2a8c17f0aa145162e483eb225d17562bc85130ba944ee07690c2a25b19f46d6511f8ae2139433e51198ac206ba5b4c5d116d143fe2bc85150bad2da61f690a896cf14e488c4b658b6244c25b1c7670eda1f7c3d687290f56453c0f24b5d8a7243fa529d13103221ebc0f287318ee21cc24e6c5bb0a56178a397ca530e5e0e0c4e6837916ba064c5b485c922ce1b8c5af8b6496c31f5c3a94b5f8b6215ec89881b116b71e9c38fc7d70e3d1cbe5ad8a530e5e2d848b9913b04252d6e8968a5316c22d6c5ae837522e12d6e2d88b6116d2172435c83d116b62734898819307561e8c3d58b5f16ce1f7c3d681d50d8e1d443ee876d06be45b418e83a096b745cc5b04aed8ece1db43ef87ad0e521eac0f285830bb11cbe5b08b6916c62bb41eb85c914a607148b989cd03220794394872f0fbe1eb43d187e7076a2d9c5ad837516ba1b7c89a8b650b0244c25b1cb632259446e88f87dc96c72d845b18a528f9f1abc3ae87d50f9d2d8e5b485c90b6245cc4e691310f461eac3d387df0f5a1f5c3a887dd0eda1c7c5b191450ba245b48544b638af6063c2b481b102ca45545b1911b0aa145ce1c09171876a2d6a8b7c6710db545b62e483c307e2100c5ae86b903261b6c1628360a2934524394516b89c219ea8b4c01701a5459e1bf838316b6059c4e645538a72154a8b2c0ed09d1458e29c85bf0aa1458629c8550a2bf10b42a6515d8a3e11fc261515b88f213228acc5390a99455e3d687aaa2ab05a40b689cd07022d6a8a9c15d066542e685c81b08127068c2278570812302440038092a2a3172c06d81e8a29f15642ec514d85f6100a8a5c3290741449e2e49126a2931f7c3d151478ba20fbc0d281f8a24f17643d187df0e521f74893514587562d7a8a1c1d301ca07da894c5770a6e44a23acc7710eb145063d587ad0ed944fe3d1913d8fbe1f7289dc6df16cd44e62e486b907a21b5a89bc7a32149)) (q (ReplayFast.packedGroup 6 0x432c3d285d68ef716cc211877b0a8d46ae37a87caa353067c01051a783fa46960fb81d507e9468e2bd85dca343111c26b519f8ce6135a8cec6c107b642d28cdc47b09a546660cf8162a32f279c8cad1230fce464e33886daa3231a0c2685185813e034a8c0c04b0c36090a895c0fb22131e8c2ee50ff88f6134287dc5b122ed433e8ac9161030210fa863c049087d42de23f84e8a16719c474cc3e70db5340e33784d097a7112c2374b6380aa016c2744b5f807600fc2a74aed80b615c2538c43522b11a5e5e98a708343068401045c78b8e1a5a445c34121f517162e28b5e8fbf171457647db8b8a2d8a3ecc5d121651e4e29b87928f93171486347c18d72222a3dcc5ad22551ed62e890ce8f630f8c85b47ad8b8a43fa118c6150461024e2e880928f43089c681479d844e4422374c2591d31180600c86008b9708843744033843600ca0f3c5cb03cd17762e285dc864b0884192432384420c8a193c221064d0c861108320884f10642134429883210a2117c21b045d08ce10d823289a7171c26945498a6e15222a2c5370a89176e2e285da8daf172436b41e38b96078a0f4c5cb03d11b662e486d88dab172436a46dd8b921b7226cc5c709b1135e2e384d689a3171c26844d58b8e1352116c21b04591dfe3d6877e8f0b1f243c2470f8f921c3a2c5c7db0b151e0e3ed87828e831f7c3a047658eca1ee23bcc7650ef11bee3d086fa8e2f1f0438b45e78fb2179a373c7d90dcd1c1e3ec87068bcf1ec42f346f18f6a179a2c5c79d0b15001637880048ddb1bb4002517d8d82073c8c24247843a091a2eac5c50ba945e60ca81e58b9607928bbc57b0baf17142eb47538b7e1d4a8b7c19903f11b6e2e486da8863170421849cd8b9a27328a9c22922a544762e8911c84d700d41354ed1844e3b42876c22521d9444e1139112a1bf089c86f51678c4e434233fc2270cfd090e11182428483088c120443b883610ea220c41b08811aae29e86aa82c714fc0b1423d844608f211fc223047d0946112825084e3089c13845e38b9a178a126c2250499092e112824a84930894124454f8a72153a244c41f091110f620d843c887f106c21f44e98b9e13a213cc22704f109ce113827284ef089c13b4275844e09d2275c5cf09d5139e2e784e689db173c27644ef8b9e13ba74bc0231d2d0ce61148338867708a419d433784520cda199c22906650cd61148334a13b08a484e41fd8ba207f20fbc5d103ed42a62e890a883f317440fc41fb8ba207ea8b2c3f123011cd61138734a1d7089c875439185320e428afc03f011507fe2e881fea2b711342b851558896148c23a509f832615ec2e281b316b6427a898c57b226242928a1c47f098d44c687e87aea25f449401051298072022a218c5390861449e2e7844b0ae144962e89142a24311e405684c697c7150c7124bd385c22f8a3e2c5cd0b76149c2f1454d8b8a15323bec69b0f8a1df23bdc77b08c12d962e28b649623039407480208e531f7c3948b108bb317142ec4b0b838a2c42584c2052265279e2e5819103c90b864f38b0b0e5e0b841d58b0917a5445e88d840296130eac2e28bd716122792585c9e716160b841d58bd38dbe2f4a5f2c5bd21b12f8636286c30bfd2c2e4f382e10e5e0eac5eb8b0b076a2eda585c55117a22c2c8524bcf8b2a169c36947d78fae1df25dccb5b03591dc62be81b28e431c8423187710f011c9e3b887268fbb0664100808903851f563ef85c90fba1b5a3a6c7d50e99279e5f082e1179e2ee45f289e7221717145b290e78f461f7c3ee90a78d82429a5f0c6df17c12ee61708bb9179d429e1f085c9225d428e36085c907ba1ae436b4bb987020ebc5dc50318b621b040e583e3201f449c783c5590aae42d25fdc0b11ded1a5e34b84d10c92456a5edc5d10896148c8b24bd9818a00822a3c5370a8d0b8636f82e0979305a48944bc18b9645da5dfc669217d27d6223846493e31e1c38449eb8b6e45f23e2c7d70f89278e10690d885c30b843978bd91782278c4f8819113d61ca43ef876717f60f5c8c649eb838a172c0f283d717f527a60b28b6693c72f041708bd90b9616c44f185590aae15cc2bd857913de27a42e0875313d627d41eb91790a1a1f7c3d185da93c70b845ec8bc1076a278c5e48375177d2f261da83d71d6a0dd44f049e385c22f645e089e313ea2f341e78eb493c716c40e285cb07ae176475a87a313c61f7c39490a697830b845ec81c50b961cbc5e0837b1792429c1e7830922412f061bd8bc10ae60b845ec83b50b6207147838bdb0aa22fda5edc5cb176a0f3c5ed4f0785c22f642d881c50b960f5c5edcb63231a1cba5e0c2e117b20dec2d881c50b962f6c5e04bdf884611825edd125214d2f661708be10b962f643ef872917ca1f741f582e1038a2f942e58f0697b316c43d185d90bb642942bc8bdf17b217043a9850d17b53c1e0f2856322dd3ad62d881c514a7172c5294ea9844e439a74ec19103612fc60ec84830b512fae2e583e921452c462e59154829b02240a7814d0136034c022804108e215bc0e142e18dbe0b82388c7710e212c3e38f870c961b3b4c74e82571d511e1e3ef878692c71b1c8a546ef8072032a0dac2270ddd06b60da85590359222e1f3918e91131e643b347c78e3e1daa3d5c5030b62171423d87510e121c3c3ef87c90f0e1ea426985550bad) (ReplayFast.packedGroup 6 0x173c2e6895b12ae13d44aa4dff855638142e685d1042204e43498dfea64b4c8c6f982a51a454c8e14c829f1a4d4c7e68c829f054a363c6c982bf1b5a4c7c6c953218b9e19f298fc2bd0572350c6c5931d8c4e43b298dc02f04594c5e2e785d1262d4c662e785d105760b1c7048d65262f028c02f80fc960f38446f982d51c450d761f083eb160d0d6e1ae856306b54c5631e829d1da145ae31b862722d54c4e10689cca6230374281912b03cd4c3e33a86d8a61b19cc28084d4a59300e408e92c886db057c1b68336a61718dc32e53098b8245628efc5c323bd4c1e2bc84fb0bad4c162bc85dca60728643a98a1aa60315542b085d72292079297fc1a507de081c0fe52fd8a0219bc97d86d50aae157c2eb91fb09a14bee3f287e70f12455c26885550bad4be63378d030d72479a97bc08302fa070a92dc5790a26496a7fcc63d0c320a843304ff59ff23f343488ff4a5eb0a7c02180d2a5e704c409f84c2a5e31bac3d44ffd8b82170c7664ea1837e060a748cea104c2096c1328e909d433ff413182571d413ff67fe8e92a5df3a347d382551f2d4bb60c99256a5d70a0c1408f029e1f3c3c1499006a5d34ba4141829320114ba678982811e094b9e090813b09d14b96003801303094b8e30c823ea5c31c443d7411b8162046a96fceef05023baa96ec04304754b6e05091daa5b3190c1394ffd84ba3ff296bc2530e5d4b5630c823ca5a71354968c57f0bad4b3e2d785d6a59b16bc28685d6a59703c40778020a593026c06652c7813e0332962c0470096153a33dc5f50bf219ea961c5eb0cf5491692285d8a3db47b439552c18e5602c42db91eca57f161426852bd8fca1e2468152b9a2b24ae48b052bba2c245640ae92b98092060a95bc5930b2a0e8a919c3e924662faa95ac44b09c211d2959c71504a14ac62b781a309d24abe2438020a55b18ec24452ab857a0b2c7de529b808201142a74b11a5362c4284ec3a3213a0e72588cb110c834a6c0fe81fb03461902933c04324cd4aa62bd85d8a54f17b419a52a58a02496a951cfc1071a3eba950c5a3098148d60ea81faa2f348d48bc529f8322495a94ec45301d613a2940d29d06824a0294ecf5f068e3e4294dc1d1033e07e28d9c5ad236548969128426a33307448cc52998322171294bc19324bd4a562708530a52700e4066529189ea4a3e23d84d4a3631b1c1d051a9834646a2681c50908f6111c68151918a1211ec8c891b0a51b02c476f50b982d215dc0e290b8a51719d479e52898ce63372943c52d08e92f262da819317914a160e289e6a50712242d45281867e3d5a85cc195217245e293fd27f05120a041498f08a4ff49fc7808283200949fe13e828d1dfd49f60ac81a8a4f73c8c1419052a4f349dc1f583e1164d49de1f283d907ce2ce293ac1912172279a939c0491d9949c62c085d8a4df1b6c89f85d6a4cb16b42a4448d891a0f027edd2651fb5496e92d85d6a4cb0d0c93252678c320aac12141b1832606c27edd2671fb549b61f48c74a4d7108c2a35269801209d2933c33f1f3549961a48f90a4c70a8c0da4f378b06160485a4ed784de17fa3acc7590fd139ce76b8e73021a3cda930c5190bb5490e921846ea4bf059c2e2525d82ce06c2917c195245d496e3ea87a2831b01bc0d64187831a002c0c352598a1e02c43e4525782d2171292ad1fb09ad465e1f59196a4a71b8c34b525197d6448c3f383e90d72464a927c043019549360518020a4971384299524980de1cba394c7290f45125631e8494a48f027c13a5245a3a61e8a894c0592251490e01f8ecca483107c2d4523f81c2078a91ec073023148ee21084c2a4731ebc3888118a2a30fac8a852378b5a175a91ad149214948ce1cf86daa4631b8453e522f87ca4542916c647015209d289ac3df03cd1d5e3ab8b6122461f8c89a496383aa258a915c1cf07c61b0480746f18de21ddc21351f381ba47cc26a522994de428c53f522781ba078a84fc06f213d48963bc873aa447185c21f522183a603bc0fb4beb838a2faa90fc1c503c946760ca919ca18b43142ec521da2ae176290dc0dd1e75486604d80caa42f148c90ac44b09cd484e8f587a4a423455c2ed520f808a10f2906c5a5098d482e06e81e6a413111c87f52078b5a15cc2838423235948160758020a36746cc2a45203a3ca1b4a3ddc7bb0c9d480619886aaa33f111c8cf51ff8c363b328fecfeb1f4a095c7ca51fb8f121ea28fcc4f521fd47de1ed81cf22f147d633784d709aa15848f9c58703c547c62258530a3df18dc33051ed8e46077a8f5c0b123b947a62d186d2a3cf1e243f286daa3a3011421f509d8d52427288cd1d10fc9119e23384650a864462376c75f0dd947962d184c8a3c7178410c519d839e46728f0c0130305477e5f085a8a3bb16dc391878303be161c24e51db8082032a8ecc5850da9475e2c486d6a3ab10cc23851d381f644f489ad13517d547463c484d4a39f0e6c2d451cd8786472e0ea81fea393005c0c151c781463aa2231cb6702ca45640d784210ac2118a8e2c6490d31470e33a86daa383112c27451bf8ce6037c7a751bd8906130a8ddc03f0879120617e8118834f12042d441a1834e06828dcc3eb1d6943360c881c503c515168668544a36f44fc2ec51b58a8e46ce86587a50bb146c6211854709361e143ca51af89ae45c436c51ad8a8e))) (q (q (ReplayFast.packedGroup 6 0x2e6433a85d115ea03842e68b950cfa14046b2812d1ca52bce2e68b950b9e2e445cc867d0cde14046d681431ca5254e2bc8ca88d4b166c2cc8af3173e254c5c183a1099e1a92593c3d707a20f2c59346a5800202b439982ad056e437c35387a10d4a3842688c2c31bc1133e2e7814302561a9c33e8e3f1c6a35642678bb18ce22ea24a9c5cd15e617444a94b9f8b9a174410a4af395e6365a5c4c29d06452e0e2e883fa95e70cf413d80010e66361c98d87370fa236c430986a30d5d1cce2cd85990ba21ccc1a683a112ab0dd41fd47b59b2610046cd47338e661cf65c085cd172a2e642e88af52062296a399c5d10e660eac51c83530b9a2994534922b0b5e16b452f916314c51cce3538a590b9e2e142e88af30b9a2e2475a81c513a62e2c2a88b87214a1e8c07d80e103cd1a9e2e88d150ba21a9c57a83e317311a9e2e883c907962c02352cde105863562310c2cb058a356498b8de08bcb17ac13c43db87be0f845a3432180b2189c12642d1857e173c71f82b921ba3782027c5d107aa0f4c1e38b388003173c0278b830b9e19f4000804f07b60c8415182d0864716642e6858d0da61b92190c2eb055e0ab42e785d10642026c07e80f900be047c6c582b91b1d0c862e7832121ba0c8c6a782b91a950c8e15e8e048643382415e8d6485a339843488e5a848f015407e404f8002013c12382a30b9e1744165832101f2048c16843218d0e3582168c68d0d0e393a123c001009e173c2e882bf058a0b2c6eb8d4f00be026c07e415781fe0332027c00105d60f6c15682c50596347c98b8d1080031ed419e856b0ada1744698800117621ccc39e8157053634ac0278d1f081a08be1b383fa809f0a6c2e7804f1a220b745c1404f8536173c2e880a301f203f4187804f07f619f41ab8d390c42091a0abc0011a62173c2e881571a5a37e49908e3f05ae2e7c6ac4157881a000e2e8895507f500062e785d11a4e00046f993211c460b5c6a9809b01fa017c1688dd8800334c469387b504f60a8c19e8e1f0c1e08bc39c86fb0e66054c7088157000234cc00141cd80b20082001c5d115e9000619e85cd0ba20ffc1fd83f906ae0e1c1c98e0d064200040018d93042a084c07f8131035601dc67d4157867a387c307822f0e66054c39e8e110b9e174469b83ff07f60fe41ab83870726383419183210bca1a94353800302ae07341238dd9262e354c85a80e1175134de19e8e1f0c1e08bc39b875f1c22174469e83871a6d34f619e83bc9a6f0fe4699c40f1b2534c62cd8599078634a41d083291a6234cc1f58b7e9a6734c42e88af09a6317441f383e5160134a66948b8d07d634a42e88af29a530f841ef85d116010b6e16d8dd9262e0b7c6a94bb184f608bc304860f176134565c08af307ae2e325d8ce57055234da5cfc12101f11ed61ed8d1d173e1ed24a9c37304251ed668a895317620dcc3da4d159b72173c2e88d15061e03e433e8d4705ae374a68acdb91b7a4c8415f8dd292ab25541fc47b58b3616642e887b507f60e8c675c5d124f1194e32985fe976317342e882131b0d2e7e1ed8d1d053636f45cf93171a8e2e8c1658dd29747173c8b34b9f8536173c2e88b9f1a8e03e408f8d86973f36d41618dbc92a7173c2e685d116022ec45d480e11a8e03e40638123174613d46e343db87b60a7c9918953070e2e7c2e78ba90ba22c040708d1101464c5c33f8d1f058a34e25cfc3db053e254c1c3931f0ad615b42e88b9f07c634ac20783f8973f173c2e88af90cea2e0e33e8d3892af028c33f495387b60a7c98f85cf0ad617342e88953174a2bf40708d1101f204940968d3719d611d4699845f173d254e1ed9323053e0a8498f89530b32166c4ab83a106ea174420783fa92af16642e8858d07260ca43698d2d17662bfc1f48b7c92a72e0c4ab8ceb0b9e2e142e88af312a604b40708d1092a717442e78953020e03e468849578b9e174409f89531bfe344405189569707173c5c285970b1a34cc2638b8292b707142d881de87b70f6c4ad82b307b634f46918237046a166c2cc858d069a0d4c1d28d291a2a45841c68b871716150c32d8ecd1a612e9e1c0821292b70f6c691859b0b320a9c1a683a51a520e3499543db8b3616642e682a512b60f6c5d3834d074a38341c68b88974f0a941ed895b263e2e9c1a685cf0b3616641d28e0d071a37fc5c289530272031c70b8b8389ea2e0a5d3c2a507b64c7c2e785d11aa6047c07c47b18f4648da1edd31f264e0f6c3d849558b36166499647b1855617342e88ba70b9e17343d889550a62173c2e880f91ab92e9e06382150dc225723d8c139023e35843498d5c87b74c9c4ad85cf0b9a4ca45d381cf07b60f8c36081e70e621fa43d8930f17491ec60e783e303ce03ec3d187b10aae4c4628c85dc87b70f6c1ba8b7e87b717345d881cf07b64c442bd838113bd4c462e68bb10b9e4c445d452378ae648da5d3c2ab0b3217342c68ba70da62eba5d3c2ab05762e9a996c32907492e9e5d3932b971616642c686d2974f173c2cd85990b1a0e9419483510da645845d38b7d1756140c0ca8573246e45240f45329855616642e8858d0da62bfa993c2bd12b54c968188a609bff173c2e88af301ba2e124adc2ab263e4c946ff837d12b538161618dd692b7166c2cc85d10b1a0d341b983a50da60fdc6fc8401172d255e02a80f492ab) (ReplayFast.packedGroup 6 0x3474206827d051e36e45808dce881b000402782890d2d0b5600082d5081a08fc2f58001009e1a5c1668275013e34dc1ae440d8002013c34b82cd0b9a17440218ba706bb364c1468d1885ab000402786970b3616641a683a505aa2be41ae42d58b320d342cd83a50ba20b521aec59b0b3237e41d18d3d050634b2166c2cd0b3616641ae83c307462be41b885d119d6342493b83df18a10b3616685cf0ba210346ac80f90256366a166c35d081a37e499082cc86bb00042068b15262a18f4990827304ea1cf4008835d1ab238fc16e82491bc10d766888b15081a0d74000863d04ea0024971809f082e2e7a58acd11082e10340008d9b1b520d7467e82971a32027c0218b059a5609d21aec0010ba22f5c58a8b050e7a0d725ebc00107d60f7c1f28bd70e7a2f32684c5d124ee33ac5984b058ba22c541f38b0497072ff433a8bee881b10345c14cfd9b520a546c34ba38452089c1d24b01813e498a027cd15009d163602c808a809f00041c0858d009e2c041ba82d1160d2e165d18d92960f2c1c5c247b58b3616642e8822f0741013e3da8375009e0ffc2cd85990ba2000c1a68d468f6b0e04000858d8e5e0c0c1ff87b51b250c463ef8402809f0ffc2e883f9009d085e00680d2809f342410b83ff0002013c69e8d9b0f6a07040de8cfd1af216346e1825f1c2204dc188458d800216642c6804321e208fc8ac8e311c8218642a186d317e934f669e8e3b0e6a37e41408dc31a87010c9714d3d850a0a546fc8dc3013e09dc0218d2b8bd608fa684c0010e5e0edc1d48a5899eb15cc9224271813e09c24a5c043047d0b561ba83f6842f252c1ff85cd0ba2085c5d38d42842f0ffc0008d5316020b541b982170e7a013a5cfcd091a31085e2b585cd0ada17446cd8d2b1b86352c6ae821685ab2c046a980010b3616642e882d507460e8498b834f173e34646c38d6b1b360a4c67a4b9f869e0ffc00085d1173e04ac6b084011a4e35d469e8cf583ba33d26b0c56b0ada34ac6e18de11c2234f496b42d59602354c1ff80010ad615b416a8d9b1a56370c6a58b9f1abb0a4c67e812b1c22097c3974b019aa60ffc2cd85990b9a17441a683a116020b545d38d9a96030ffc6a985990b360d341d085cd0ba20dcc1098b009aa70ffc5c14d4f8d460c9a6a5c5cd0ba2070409282169a8f0fec1d04d1d9a7a349c1448d1c9a7b0a4c1468dbc9a730984145872e9297252c1ff8d378b9a17445d34d33839e279a698c03d047d34a619483fa9a2b0ffc688c001062534261498d8692970ffc2e8837507f6252c6cd4cf594760f3c5364bb18b9a1b925d4c1dd0a8629e2188c3ff06212c1e5838d0904be372a583c261160d2e8e6c382611b492e166de8cfb04c6386a353c0dd1a850b562e882d48d4b1a8c0aa832485b7016412842d5a4ee33ac0278c5e800300042e882db06ea0b5412486a500b20c8c5c242d585aa0d341ba82db00021744191859b0b320e843538de104b638e2353c5d1058249dc6758ddd07123142352c2c9174a4c62191c40907f50b561ba800105b60c8c99085d105aa094c6f686a507f61a9a352c2db00020c8c16a8253264237b435286a78592378216ac00105b60c8c99082d48d4b0bac35343238646092402c86a51b962c1e1328cf48d4b098412f86a486470dc41b3873d15f2370c1308e3885b72e8c2e8832306ea0fec583932105b6388a580caf91b350c8e000859b0b322e0c19182a7053a0dd41d18af91b8638e412b826316020b4467e4af98ba2013c1ed8af89747173c5d18ba9082244b25d4cba30b9e19f47114ba58c4e092a5d1cba3082a364a5d1c5cf0ba20c3c202841101f2350c16f8d9a87830f0405a876189321d825c4c05f04912e1667e82651c712c062cd85990746375c5808de0960f38442cd85991be60e8c580c38b15f3013c2e88b3315e70fac643494b8ba2252c1ea83e107d60f9c599873d1651252e2e8894b168e013c1e6873d1661252e2e783d301c233023dac5cd0ba2084a39ec59b0b32452a399c05904991a9e2038d931b0e094c130825f1b161a9612480591a110b4602c82488007000c1688db504c2379a168c25b04a6372a001cdbd1c36095c6ec4001800600042e7840f0cfa0b446d6452f8ce203846b242d18b9e0b4216acdb5058a374a168c6731761000600180010b32166c1d0832905a101de080805100ed0b462e882d105a70b4c58083e516fd0b4e1f583e715e10b4620a8d9a8003000c0008d290b9e17441698d5905aa0b4457c8b01129619d41878e3f1c222e8c68842d581c214ba169c5cf0ba203e4051830f0cfe0b6c71f42d18b9e174406f80db15f1000600185cf0ba2000418780f90cfa0b441698d4f05be3822169c2d505a63592168c5d10b9e03e46fc8d59059b0b5c71f4001800202b415982cd0d4a0b446fc46a58b9e0aec16082c91bae437470442cd8b9e38446f982cd160e43746ec46218d724672297c5cf0b9a17445d28af9170a4c945d444cf88ae14ba001c73d0d4a1ccc00080ad0b9a174400182ad099e2e9c3da44cf8ba20e4c1fc40039712000c2cd859907461a9c68a84cf1b350b6e31082c905b518863108e108e7b1cf42e88af517320fac3998001015a0ab40018af31a2b2e7c6cd473d8ba22bd45cc83eb0d4a34546cd83930e79345668a8b9e97070dd45c14d1fa5f61b6268ac5cf1722)) (q (ReplayFast.packedGroup 6 0x1b643f39383a2ae448c954858313cd42d62bd819107d21ae492282cd0b0642d29c0c6b921694dfe90887e6a6fb112c28d8474a6f70fac987520b89ea482a896c649225938d62918e34819f010c067537987a607a293bc19124ed4dde2808c32a6eb120c05552418a76490284ad0950f454dce4c18503194d4dc6289851913054dbe28a84fb130d4db623f84eaa6d7196c36953698e2e1dd296bc53f0a7a0cea277c47f25ae13ba8bdc5cf22f510de21b854ea3eb03748fa536787d6464a8f9c0dd23e5471623f851b26c6131c33491c4a3e747cc2b084d6a26b073c89a536580e611929b1c47f0a364852968c72d01f61e243d192d109a54d862c185d6a6bf078c8f985830f0e1e8c8bb52d38e5a03ec3c487a325a544d606d91348e531ca42eb42559d96409412a903ea6bb0ec464150c58b6243144ad535b8a02329a9acc4510ae1479e33791e721fd4d5e6d88c00a6ab01242384e5f8b5e397a771cee30f454d4e1c68fb8a6a30ec434b534f8cde2ae29a6c65b0d2d15260b4854887bf0f7c622534b87be3ad29a4c00d003a060a5dfc523177d4d1e05080d2a68b144c2868ca4a687185c766534182ba4cfe023818aa67b19c47e6533b8eda455c98253378a264cda99cc5130bb94cde3d193049c3f49d474e85831c3d45d60a99174a66b111c98287a30f0e47e290ed21d0ed94cce2e180c70cb64b12945c309171505de07e868101c24a2a0b1c17702c54cc60be804ca65f1dbc4af4dbd87ae36f2978d2f10d354cb60e2816724e94cae114822707394ca61e9914ca64f4a74381532587d6079a8c7c19507ca463a991c61722b14c7e0208184a6331e3439881e29dc71e1c77150b78a3e42da98bc4370985440e0309102a5fb015401052f58322065450447938162108c3c952eb858a1b6a0b1c1d702c54b8e25a920e97170f3c0ca8bc08f9b0bcc5c545e78bce1f32582c043013e0a7c58250e5a1ca079a962c47f0a3e131a94dc609046548261848a62a35719cc8d5404d88662d7c94d92c5009913ce2799208a5af159c2d452bf8a3a178a957c52d0ccd10d621a8d4aa4f30ed455851ab8d3646ac26b527787a649ae17d8bc089bb13742b8519b89ea466a067c29f019d498e30b843aa4bb02b41564dd9860637625efc50917bd47fe26591ff087d490e3238488a417157c87f5205889614842384d01883a34028ffc617055d04663848118a3e33d3c2f08f3ca383148422592431bfd46b60d09126a33b1dac20151918c9a1282872d0e5022d452e292929ca25b108424d50dd8a4a199a86dc3d7079e31da694c3a51a520e8a85fc6570da542ce29190be9dc713dc0708e048ab7156c87f4d478bd23b8a4ecc5f5083a17e420f8d46925b2764039892ca12b44f436d5093809647fa587cb0f023141161a98047048140d60ae8338a057092412580630e2940468458289205d400e89e8db0a00302a413c44a38446089c156449f893e15fc25144db89b616a2787c6190481197631e865c9dc717c432e4ed380aa022a4a5c2a512953a9686d83ba9d230dac19d4e61854e198a72fc47b09ea19d497d86da9cb713d496742438c32090a067c09f019d039e07392049caf09b41d14e5388a613ba727c5cf08964352720cc4700e225c271dc47323e211da71cc61724e538d622584868a8b141c21185450bad38c627584ef089614d2711c07f08ed387e5ad92a89c2f16240f34e1196be070a706c309061a25726dec3cf07923142593cb271b7a2ce2704c6731c0a46ac34c4e058ce64a3a6ffc5210f2137e618483030e5d37b60e783c91781379e80b8281209d378670e8e550d16397a6eec41d0a7615c26ecc64d0d31375e05e80c30041058e1958162832f3c8c2a18ee282c7065c0b14dd3a0220a5483b40678336019a6dec3c91b79265e288850d09ee265a6e7c845108e0082418c8331062008242ec66f0db645c4947485b90b62174010487590ea21e40104dcb8a4647026e3c5210bc5370e29285e28b6716cc9354dbd878a0f2c5984db98b6249126dac19324b936c635c90b29b5b027c97a4963807a08ea118c3f112c5086e10d82309b5315cc2d691ac9b1706646c54da58cde4afc36c4d8f89da13ac22992ae9b17080c5b44d8789f6111c2684d7983aa174436385c30b5135d60ea81f69ad701c42404d658d824bf26b0d06104fa41f26aec6b924b5352e2dc915899fb107c2fc841d0bea14946a54b0d99fa2c3412e8263200534262948d089ab31b0446e4d53a12641ec34390949a9719e42734d478cf213ba67eced3208a095481546e99d2233f4374900104be3a9269ed2eb1e1d34de1f18d2d8dae34ae2b181e49a3308ac14a92e8872b0e542d44d1587c6482a688c7850f51342620d841d011211c267ece911d76405412a903499d714ec20e819d0ae12f5e473842311dd121e073848709d11dee22385b70afa108c0b485470ef61e3c3c39190974f2d9489f90a2973f17342e88210970b07148074af98bb645240f34a538e621fa48e142cd8b021624529400180022be439782cd162a347404f92630e792c5658a827d051236e258acdbd050237ca57cc2d5059a10545c2473d8e7a0a2414a8e1e8e7b36f41478dce88572e6457a83e916f11036022861708550b561668001009e1a5c16a8d1d081a36f414082951be62c0470f440d859a0004027869705aa) (ReplayFast.packedGroup 6 0x503ea07839f228950d622391aea867017c07b51cfa39e16caa18c219042a06648e550b9879e42e2a17d1a90ae113fe22384ff09ad46be33a91aea85b19d4a15c6c10db150a633a91d7a3ae48da9f9c58527e5509e35c94248e931d243c6533ba676100aa12d3070cea1e8c3c3913d23b347646c3542382d2151aa10c3d71d694fbe225852308e1425684a8b64a39f1e3c3c384f287330e648e745498b6a1522869c7c703591c862be916322b20594210872083bf16d40b481de8e431c840d644358b7214e421a93ef22f6434c31286caa83f460c8b0541d8b8216a2a0dc3ff0dc950664f8850f2425505e0ea8199040207e2a0ac199040235d2a09c5d30dc9504606f93c8a81f036c99252e1a5c2176aa06c3d51cbd467638f919c92b316bc27a8958a81716942ca8529085e0314261540987c219d436086dca80f170c32d9202a7e3138433e505ba0b63ffc12e8254a0b708ac13182549d5f416c22e8eaea65319c49f89328a80b0fac8a2839f243d500e17a93c6a8030bdc33982e6a1d749fc156869697732ee42ec4277a1d618f406a8276a7ff04040d74b8b838a2e2a9fec53d06714fee24d868308c14fe60cc81f6a357037c8d540a5814a03da9fbcef102023a1a87cd0f90171136e0fa84daa7eb15dc0e2816d24e94e5607692fea57f074c0fb51198102021c72bc0210e06395a68fc5c30cb642ea4ced0f32055266e0cc82051ae9266633a80df22321b524c4c787227a43fc2af86d492fb16ec95f49758a1a176a4b5d3830fce429a4a1c99b12861b844c449598cea11ec68f4943928626744ba83d10d724ed43f4876f231a25624a7d0030f45250e4ce83d513321e8c4a18b9d129d250e9ca897d1286266c11883b512d54e568738999933a0f549fb9395133217642ab93f50e621fa49da899ca7ef4e544cc85b112854fd64cd9395133217642ac894307560ed490f897d12d608c44a753f38abe13629f8cd2b0ecd069e0d385fea7df14749b653958dbe266a8ebd3c90f4543a63b393950fb644f42ab91d6973b19c469546f18de234dc3d14a278182032401049918c221eda496c92d173a01d40378990925b24b4513466184f619823dbc5430f6e43a435951a59b3636642b850f386d243ca019c29500653ece1c4838d1f65407e8d283fa9f03032c04e81f69ee30044004808c9edb3db41a38349067e3e027b6cf6d06820d2c80f4f6d9eda0d0c7b853ed8022002404552e987562f5277fd2e9052e0a1477f43258d460c929f5d0910bc23f8a8b6c57d22d94fa61f492f8a7cf07440fb4dc38a4a370a8dec19b040203a40fb46f9811216fc21686f90a524cc423881791a0202fc8de485d87ae385c17c914e8fa713dc42e417182aa150c35181710fa61ac20b7c15502dd4f9671d8534a7c7004c00b80f6a3cf13dc8f341db82b6076a9f0c66f27914f7e2d685af0b622b429eec1c522f1256e2d8895b0e461e942ed53dba056019a9ecc79b08e52be60e28af8a7af27c4970d2e1022d4f5678782b304754f4e29f8539031538460be8e10a7a3070404553cf814609e2782c00901ed3c067828f0088cb15642b08464a79b191413b4da19b3e36842d453cb8ac61f529e4c787227a4ec29e3c24505cd482e89e87870cea482c36a53c59d524f0e008824ca78300b40ee80b4a77f025c05b4f0585120a541498f1e9e033c1414782971e013c1680b828d1e094ef635c8360a777191413953b98a362f4a8e2d0c301ae0c348e249f18b5e143c2ed44d18f861f2c3c391570bb617742bf855509a11d4623d84f901be13544f88750a76f056c0c153b587aa464a9d6c205033246949d64d6b8a2e35aa9d9c3cd22994ec626b84d50abe47626e1c0ed1b8608242c8859509d215bc0fb53af8db645c426c539f858a100a702c50323e61e8c9cf8e0483cf07a40f385610ac6161c2c484d922e21b729d6c199040a07f29d5c3e7048a40ea9d4c36704914e9e1508242a74b4dfc6d8536181fe4dc428b8caaa6330c4c6fc8fcaa60318f476852d382d249d2968c5b10bb115761eb855c9e0f0dec45246f1839e1b0478385dc8abb44f407d855c8d5b184435686f0a4cb07a40f3855926c147ce3c380fb23e548f6183923ca2571cb496987890aaa135a702c5db0bba15fc98c4d33a25634ca6dec4f71c092c9e6de8b269b8708246e150018ae649922d9c5750b651e7e32390008ee70dac1c987730f3e09e2231c5c108c5119e2be846691170a0c44552b1833e4ac23bdc4f70ef534561f181cf01ba140c68a930125a14e8e3d18e1787d6385a69bc1cf227a03ec3608d36a72f0fac3389396a7030f5c3378d2aa38b045c05691c4a2a306549c04f378a32498479b85dc9c2f03ec70b9150a7430f3c1eb8c72a633156498c4e1781b6385a9cfc5830bb54c6606e931909a94e768e993909e6f15642ab8f368abb079c0f485890ab94e6e28a9304a73314042ed47d58faa1d9a9cbc7a31a5703ec89e86d90db61624695539587ae1d9c3b687df227a455c938855ca7270acc78782aca2a344f407d83eb0aba45429c8c7a30bb54e3e91791490bb52e764ac807117393d0e5ad81ae9db73b6c0868f428d5f14fc29e83368bcf179c357538d8db64e2e2af8da4a6f303849bc44d3a3f6134a729c47f1ca54e268618c1ea6b7144c9ad538780de06ca84fc519213d4e161f58671059a)))) (q (q (q (ReplayFast.packedGroup 6 0x4b0445490a311f51ec647984fb0f6223ba9d8d22b11f54e7e44c92418dc64902974c2091399490636f88f6921f21b44774909879650b2483c5b10b5a22b244cc8190756213c4568853079650b43f386df1131241620d89192612248a464c41b119123ae3378f669193246c9848910915b106c007801f003600546e79309109d22668ab83ab214a212a436c41b1a9520669d8881890871b1c92048199212243c9cf881925d223ac483857b10862d94a1087a710da1c7ca1488c90d8e49042e0890502d206c44568231113150a697483ab11d54e7e9cf890727631b7c484539fa73e22b448793b1120a253c85253b188364c24484539f90864ba44758ceb009e22661da8898a48317440ea9240a71b17346ee5319a89a513a974c6e112114b062e881a51bb94a9e0e292c1243d494e2cf85990ae149260628085029d479e1e38ca09e0b19cc66040d182720342734c1031cd11e160c580071e0912763c2849ca2db4a9c120514f8dc20532872c5c322f542be983844724a92ff60978fee97df29fc0a68bef0dc21a5a5f7c66314f62fbc8998a6f214e1f9c8ab8bfd134a0dcc1d38a6a97fb15ec96690a526722fe653a8a790ea629ca5f7ca6d17db36c43f48be98ede4eca5eac50128512f2e0768a76977b0f7435c8bed21452c4e35c83e71cbd29f60fb85a517b527ce3b593b293db144487247c788061f1c8b64961a33a06ca493c30d07a245a48a7478d81ae42ba331c6df029915262a49423090318442f3414d829a27b44f98481162629f475a83eb17f912063c68bcb124e2f548b280d7226627b44f98a7d16ca1ebc3888663040e25845de8be909012ef64b089ed249227ca331c78d179627b44f986630d2d249e53e89ed13e62d943d1913d214e2ff23c6c14d13da27cc4938bbd03261e325f6c759226d2fa628c850d0a02144c4b08bed17de44ec5f4414d829a2fe2493c9ed13e60dfc4938696a26f064c18f835e93db0e0c4f64df98d7250325fad439226d27b64f6869697071ae49da49ed870229f41da8bbc924f2ff40a68bf90cc62f2c1e886b9032629f45b290950f461ebc3cc876f273e0d821a0c1930af617743d187a70f321c7c1af834103611e3692f8a7c8cc72ff40a68bf903560ffc53e942107562c4c5ea913322ca0dd410c80ed177a2e0c92f83d50ac642520a6ca7d029a198c4b0820d13e61b8c6fc86968cc71b8c34b8a7d029a03fc331820f076a0e045de45df8a0a27b20a6c14d12c2177c929414d94fa05344e68bed0a12115c5fe89270f1a2fbc292866717ea108c7f29453241e3d840ee8ef68f1b111c3378d0325f2479c3c687891796158c39887e5243e1b6458986c122662f522efca7d01fe053428b9319061a0ffc2ef46638dc61a5c33182051bf227ca331c6e30d2e25840a6830d0a2e4c642efc5df0a3a198c5f745df92c21a5c1868bed01a2177a6fccbfd1bf22c4c974871b0e3e1e1c3b5938d12c20c344938402a71b08246e189cd029a2fbc6818bec9bf32ff40e2819107ae37e45e052e9a71a06b4974820924922582974d38d029a15f40d88bcb22664ba29c6c16502d22d745fa531992c2178c2dd8bed14fa03445fd5169a27a1e1c33785052719249e5fe86e307aa1a5a243c0d722c905363718927090e053436f8a7c829b1b7c0a693190a424ec434b916917dd4ec636f8960a6331f140a680d10bc616f44b0946117d927b61eb89ec829b1f142968313029943660cc83f503f127b633793b101ba079a243c487124f1b7c5f445df8162177a243c6e30d2e121c4f985bd1b8e43644f6892722d30c34331c67d062e19cc7e644878f8a1b8c24390d90dbe034434b8bed14fa2584058830d0bbf0c5c77844878dc61f142de945f0d2e177ca3185b917ea05a45f685910cc6121c5f784f71ec201048b48184890f112c24392e701a637e40208f5c8cc716f4a2f86970f8a177c5f686630b72163ca1b93191bf20c4c2498ef0a86f2fd40b48bed0cc63fb477b8f61092e3f9493980490bd217ac0c2943702b2449c33b546397da03444b094618a222feaa2fc5bd14f93a760b58e9ca8bb0f4c96950e5838a036c872545b83261f02394c5b1038a1ca2872c2fd01624392a2cc1e30f4615642eb477180ea1dc2a2bcf8b04c23e9aa2ac3671749514e024843ca51b059c94652d3838a15dc96954518af636d293ac57b1f6b064c9c34f5b838a49d2587c071161e45b2777cb5b03613a1617c86750ea105c630681708f6f0a14a28864904f63e34742845728a63ed477780430f6e08ec1a98f5a8f6f00d43db5453a8a23e347dfc27b21e13a167dc94511f1a09ec7428f71808e0d4c11d4e859ee23a14a288f8d04f643c47da845d005619247ad8eef0f6f43c47da860d008608ec7df833d0f6d3dc67b8828f1f5d3dc6a288f8d04f600f43248eef02663dc20bac26b006a150c0ba54518c9251320dcc0570372022aa22c01101953dc67b880ca9a9f05546a7510d81364432777d4451dde0a1477d544f9f1a0a147cc544d852a0a047dd544b807e488aa24c28305263e32a23c27b0cc5511614b82831f7551069b49441051a510e13e8eeea8834da47d782831de14da613d80d082eb4da40ba543f8a8600d473bc1550d460d1473b543d860e100aa1dc209226550e61eb8d2aa86f3fb47f586831fdd4ec639887e90e5a1e2406e866f2761) (ReplayFast.packedGroup 6 0x66400d801510151fee1e684028fe7038433a83eb2256079a3f8c5d1226633ac10c41fd900620643fd841b2612250c40281fd0dc21fe20fec4f5246e1e8c3c3866f032b47e42af940c809f0654027841b10064c244a181fd0fe220640708bd5100907f60fe804f083e14ec6bc8802832b20640ca88091022214c33987f29023202440c86751c0920262e988091032140c43d866f120e176c407d4110f45203635c885a901703dc6ba48098ba2080e0cc8ddc832b07f420f853b040606546bc881e832b2064281888d103648dc3d180fb001e007c0c28807009e174c00d801501ea202410880dd038a3cd4913816d032a203c1ba8810840715ec40c85030ba6080c96089070bae1e8c446880b0cde5042405c91910a64bb445f47f581ee206406f8f348407013c2e98819001e007c4468211030a080c41288eb10dd080e2bd85030ba6241c2eb87a301f6202c0c89227038a19bc42941fd809e09a440c87f50a0620343d3871f03fa204c101885f0ce6202a101d2c1114249d443f41fd903209a402787f50a0620343d1878701f6106c46e9309119e237c33791f522d2475c42f83c301ae066496081fd1142080c1e888c2901b106c91b88cf2612237233dc5d304d220643fa850308ae14cc13487f51032006c00a80f70cf646fa027c80d04d2013c4098859106e2234467925703224b0442f485b8cde476242cc80d04d2228441b880d04d2013c4098193111a495c467404f901a174c13488191a122314223857909f620dc48383831186175c3d18787227a013c450885511bd013e675804f076a225242ac3d11b49203642d837b1032174c483885512b24e643d180fb10b220324b5c0e1264925662e98855120e206428088530bb61e8c42cc67507d634aa406c80d1041215642a885b001e007c412885906f62024446886f030a23ae0b4887b103217e42fa867711d522be31789f490b3215442d885910aa0ff242cc8250ba6219c1098ceb009e0ed442c485b801e007c00d801510b622bc42988310ba6241c67a88ac915f216c40c88af038a22fc491890522f20f3c37088fa915f174c483841b12d622ec4ac866f261222a45fa88ae92d7474c3d1939892b31b8445d485b90aa2064007801f0036005443d885b12b20ff443349598ba6241c1e889591a1221a422384fb260e1e8c3c3913d1b4925664128809111a064c92b886e911b106c2df915890ab206442a888c913314049e4488da266107c29d8d790ba6241c42788bb111a207c6848923284e23f2446c8bb0326171492b816522c6245a43ec1690361215610385d3083e14ec6bc86e4901b06440e2923e9017064406e850322564d7a3f9c5b1038a140c06e912b23e651623f5c01b002a03dc8b246a79ece17847c245fd8b82106c8ac44f989f2486a2a7c91b120225644914545a0a20a2480544f3a0960a2480343e3a59a47ec279431f8a0248dc3d387d70f4a1e0c2d68579088e11ec21193fb26690b3e2e0854e84d30f8c35382690dc2207a134c819273e1a9c13482cf063e140c2bd85dd0f4644f48518d3707c60ff437092c111750ff6370887887c7226447b831f0d4e226440b857b04d22064281939f059e106c98488ef0b5a48dc68a87a310ce44f485192c111510dae2b98544863f22649cf82e8861f3ecc7e842e9a85223ca167c821123e140c429857b0836072c87d87a50e460ba44f587c912060ec449180ad280e2232134c26927620b3a174c41b02ca05a42a98918859f09a444c88fa84d31a9c9cf889910321b0413488f3102e15ec1678867258222a435c83dd120e4a92167c6a7113209a440b83e3039e279c39887e9285a2062134c6a7103217e42fa83e10cea1a043f587f306d609a406b92c10cea0f841c385fd003e17d400a833b1022094435c94090fca1d1417482cf071a40e2174c2e9059f091440542698bf20e1c00d82790bfa007c2fa801525fe0cec408825107fa09a482a831f06fe203a134c269059e0af4406830f206d0ff67a58f411e7e101415c8f4686d717d42fc8681070e006c13c86a71032005440480fd01c20ff47a58f4104d22034187836a8fe717d42fc8681070e006c13c88190cea0f849cf80150fe603f41fe887d10aa3d2c7a0840b06d73d1c1c682b91e920dac79f48558bf20e1c00d827901c22154207905890ab09a416782bd10aa0c3c838903706d6223e1c6906a87fb17e400d82790bea005412883fd1e9640ec167905890fb19d43f985f9070e006c13c8fbd1e7a09a407092ab10aa0c3c7e647f38cea0f84103888f0fe6064c43e488f87de3f8a43ec3e10d82003c00f801b002a22d498787e722ae2d9441847f3801e007c00d801506fe1fcc44783af10611fce1f086b928121f8c5b091370f8221f23f5c7eb0fe61fc23f5d39f0ffa1a9c3f583e112d51fce960939f0ffa1a9c3f588190fe61ae4a0487e722ae1fbc40c850121f51a9e1c186a68f63346477f46a7913220649cf86a70f621fe447d88f30a06241c9bf90a28d4f1ec49cf88991032006c00a83830ff222a467592c110ce03d410a86a690eb106c007801f00360054437930910e9241e483884b0b6a23223d8d39f103222641c187b0a8531b8448d53b18dc2248a3d8c41b11e623dc98488ef0b5a1ec44718d0911ce11ec6b288fa8f6323cc20d88f7261223bc2d687b1227a50a49d88866a853)) (q (ReplayFast.packedGroup 6 0x26c97e48a191420a5c1428f0891433c7c141904e85230a2c1488dcc8817102c0958318912b125c721488d8bd217ac33c48858926391a43fc237056921ee00a801b01e521e68a4913489c7173c2b384e30b5121d6201911b0db121c6656842319890e5e33c9111220d0e561cb8394832f065c78c411987ae4ca206dc2f91c2e036c08c41fd860a07f2437c45d08511236246823290d7026c09184e128651bc61eb90e8806b00d44c8421b87921bc201bc037043501de0128076832b15cc0ca48698a52492242fc611287d216e2bb942290b304f49e8436b8b5e0daa24ac2a1092920de1a28d4e80670d1c019483193b2013a410ccfd009d207e1558d42903b02a4921481b8b7e29c2177c2f905de1a5a40cd0ed0be23b42231c57d08c5204e27b8e0889df173c277480f8af6387a405c579267113fe36a917109fd201628793d69007455c93047fd83324bdc58847f5807248623f8c9ff02d22a4a364c6c92401185631987770f7e193a10dc615244a086a383c045097a11d491144378b7e10da353c6a70e0e404c12d90248e0f095c129907a8d4f40fc81982611ffd1a067f684971fc914be34986851efd105e7fa83fd87fa1a1c3458ff287fb3f2c3418fc885d31c1c37e42698b622be2101c3ed01da48d20fec0af022d06560b491b282ef170442140f58cea0f5436d40dda86248d2027c1fd01ba013c36f887881bb065406e820311f5037602786e3032a013c06e85bd11ed03760ca804f03fa20642fc801b0bea005410186770cde05dc07a87f901ba14148f841778b9a05dc1348ceb13c64c4c45488e327d2239a0bbc41b083e107427884f709fa178c473817711c509a6337890f102e20ec2a0800f003e05a40c286a684071b8c0274195832a013c40c85df07fa20641eb804f271a063c9bc841b083e107439687310f121fa48e1855f1b4a13c427b84fd0dbe240447e89cd0b7605de9798470809f013c48f804f05d2080c02781fd10e220642fc801b0bea00540bb4203809e212c0fe887107fe20642fc801b0bea00541098203116a33ac07e86810a5d080e02781fd10e220641eb8beb0d72294a0fec04f04d2206420f853b03fa080c20b88d50ffa247c425891b1af23a1447f47d38f6e3f2a20bc20303fa1b7c49183fd0dbe4b0440c892711750ff636f8802840707f410186e304d2230c1fe8805102e1fe4007801f0036005441d886d11de06140b487f487fb1fe440c8505001e007c102881710da061441d88ef02d220642fc85f50bc223ec33b866f1f09080e02788f3009e080c425826911aa247c6c581fd0ffa206420f85f90a7617d433b866f082e1f4c05883fc882f212c6c5881d0ffa003c00f801b019a2234488818502d2105c7bf830b11091f4e02787fd10321414425881d001e007c7968531111a24440c281691dd1080e027826911aa0fb40ea81fd0036005407b81fa83fb013c13488190bf217d400a81fd2482235447981d507da081c8a3891f116a1a041288675275622120fec04f04d220642fc85f5032a07f440582030cee4b0436f867511761b7c007801f0fa621b40c2881f109e1b7c7b38169122d1f4e96083d10d720ffc9d680d70fa5080e405881904d2013c0ca85d111aa44cc45a884b0fe2080c40e480b9032013c0ca82090402207442592c1116a1fc635c83d103262324887871b227a470a0fec41f0a7607f410487f083fb107c29d81fd0fe323541fec8ff1af2246a0fec6df139a24020cac04f123e1b7c491404f809e07f40ca87f107fa203c40588130402208440892c1117d204e2e89133117e20441018820902315ec9d991412599203e40581d5103211ec47d82071b160fb40fd882101ae15ec98691fb2599202e13488de8fe3206402781fd032a0ff413487f1101619d427a85af08f64bec2a786db07a24b04450480b903209a427a88c30cea0c7c3708d588fe3013c0fe819507fa206427a85af0cea153ca068e5f07860f9c3f880d710134f249c847f1a2ca48d410388a88a9f13d42d785570abe175c8fd90fe87fb153c1fe47eb81ae50522a7c50110310ff64818269118e20642fc85f50cde19dc1fe88e70cde0f542a793a50bb622ac3d191650cf7035c9e4454f8ba616ac2c088430a9d0ff610383ed22663f8c1f388aa832b013c0ca83fd1032140433d43fd809e206427a85af032a3b8c2ed4195903221ac1fe886709ea21ec3378875246e1e8c3c381948cf71fcc48144f9a60a50e43d141fd809e19ec0fe431f8b5e11ec97d89890daa1e8c2ab85d683fb20640fe85d30836107429884f901ba21ac43a831f08de21a227cc7eb0ba614c400a801b01ea20640fe85030bf217d433b8f4f0cde21ec481821509f11fae2e98531002a006c07a881903fa17e42fa86e10cee1fac06e88788fd7140c3398f4e8cf7013c0fe88190cf61fac6c586e10a06248c480881f0b5e45dc337880e8fd7013c40c81fd0a06174c007801b0fd6239c066883b016223ec40c85f90bea14c433b88088fd7013c33d881903fa140c2e9841b001e17e400d85f50fd64c249ef80cd0fe214c433b88110bb61e8c40588ab07a245a2405c5031016003c00f801b002a4e944184811801e006c06685031206214c05886731e591fae027867b1032248c48087eb1bf222ea33dc5d304d2106c20e85310cf611bc462480b8162202633a8f2c900b) (ReplayFast.packedGroup 6 0x34fa05bc2bf1b0101ee01e93d0805300a46db80b706a601ec6f8831b046a00a46db80bb008602dc2d0859f0b1e0d341d286d306fa0c940b783ab1b1a0704098808b00b238046ea840784b6299a0b7c325005236dc05b831b0b1e167c3698e0b069a37d411a8d710a7233140b7816911ba288a192c31b0b3e163c36980bb064a38021bec07b1be21f34642437388020e24642432599ee01ec6f880291b6e0994462863117410c6e05d8029103e36da158cea50b9508d66b880bb016e00a46db85a10b3e14e42c7834d06fa37d41d28e0b103e1b4c0b78d8d080e37dc1c48c9b02d228520b7c07b1be202ec0148db7103e380c147814d0a72217c6fd9093018e251c1858a66817702dc1bf807b1be2348414680b7005236dc05d8235007a1cbc2088cf6817714e429f816f030a02ea110c1251da502ee6908d7103ba02dc03d8df1005236dc29c834d1bea382c42f8dfb098a02ec2368902817714e40148db71ae2168469081dd016e0d346fa859f074a382c42f8dfb2126122c26286a302aa0884016807b1be20a3419e8cf7021a02ec37f86fd0e9a0c9c192838906ae37dc15891011b190ac603d8df11a4233dc0868d4d00a2025c37387ed0a5205220b7c07b1be2348414680b7067a00a46db85a10b3e15a40d582b11ae200b40ee834d06e637d41d28e0b02aa05bc35187130e2e054c38083270e960e246a68df711ba44040e142b1816e00a41a98db6816f14fc29e859f0b420ac405b83a4856314f429f83391bea0ac429e853f067237d42708d210c3e33dc03d8df11c02099418d46318a72159c2398475096a424a30fc0291b6e499c15880291b6e167c29c858f00ee1e6c70586d31ae237ec2c6c5431875138603d80291b6e02b42708cf7007a4f52270c0ad0a7a14fc19c8df500f600a46db82b109c2011c9c98f7089c301ec6f88d7103ba2954208c2651c01101629c853f267d0c6e7008069005236dc2b3879b1bf611cc22e8b6e80f700a46db85a10b3e14f429f807b069a0ce405bc33706c60e8a03dc0291b6e02dc15382a51a4201ec67b85a10b3e167429c858f1bea0e9418d83531ae2382c36981dd1562217c1c48dfb1bee424c26288b5098e14a44a3431b805236dc05b8df50562167c2d083a5054e380c1528d210b3a163c3cd8dfb0992125c608831b071230742028df68637163c2ce879b09920eac54442b18686382a05bce0b016e00a47b88db6816f02dc700417183ba217a05bcd71005236dc8788dfb0a8601ec67b80270ace15a422e8473016e06ac0e1841105623484021881f0476380c19e834d02e237d2158c53917ce16742c780ad0562333c261814306350ac60598ac6816f159c03d847319ee37ec22e859d0a72163c4968d8d026e050c6908dfd09861244667407b805236dc2d0859f0a72163c70580771ae201ec698896321e218641a68dfb0da637d41d2854310be326c1d8814c80f700a46db80771ae2382c2cf859d0a72163c15282a71a421b4c0ee8ae30a8637ec84984c508da131a03bc03d0a7214fc1a981bf031100a66c6802900ee04f405b40778052070403b8d4d11aa08ac6f882ad007204c4161858d1ba901de01488d50456015403b8d8d038201ec46382ac80f700a411588d500f602de208831880ef00a402a803f11d638046f880771baa1a2c487407b824e04741564079807e4d0a03bce01005200fc46a822b0a7237c41618d4d00ee110423686951bf901de2f7861711520ac2029c457012100a647b8cf70052380413188ff0e721bec02980ff00f2115c22f88c500e237f469080771202353470186830a66138470340799c0233dc014826311fe1cec3b2860900f637f403c8e070c3e18c203dc05319ee21ac6f888d5021e348415488aa80f3380402980ff19ee00a413188ff0e721bec4358df111ee01e46a6805100f636340d58411043101e6700805301fe33dc13188f711aa08ac2b384e1252a14cc488847309660ad2029ccf70052098c47f87390df612644358df111ee235413d88bf1bfa22ec70380b700f201440298d4d263a375205bccf708ae231469088cf091602dc04b8d4d025e492a467c457119e14d245dccf7005221ac6f8826311fe1ce437d88bf1bfa245c48088ba922f22fc6fe807900a2353409788fd88260c6245fc45f00f201440298d4d1baa4c743448e0690d7240c67b82eb10d623f4700486b99ee00a412f88ff0e721bec17588bf1a9a21ac690810d00f2014c6ea89171c0121ae67b886b1c01244646a827b122121ae12f802911fe1ce437d88bf1a9a1a2c703886b1baa014c17e8078922f37c446a822b056245ac3458e0691fb235411588c512020ac247bc8f711f9244624584b5006e37ea487d31d1c0d23f66f888fd120737f434a8e0091ef104c47b49018a72115c22e8dfb0966498a47bc8f7063123fe46a827b2136184c70548f791ee23f62f08d8c91ef33dc2ce85670b1e37f42f182090256353427488f71c024a1c22f8b9b01c22bda47bccf704c63802462c539118923ae42c8d8c91bf0d9c16848d591be0c4c46a48df91aa10446c648dd8382363246acdf105123804130872e919f050c6c648c78072159c047808b026a11ba462c45708ba117c6fd92e31bf922fe028810700f122ee3418e02808301049e948b5820204346a68d8d081637c2455c68f1c0522a601c853b0a7e))) (q (q (ReplayFast.packedGroup 6 0x187e28c92392141184e2dd85e285cb099c17245cb8cfa22348e044e18ce61d42261c51101623cb2246c5c326d5104602390350bda0902187c30f1f660e2c7d8440f8e621fa46d8438f8a52196c1c7440781be46ba200d3e30f0909d62d28595018a147c07684c3007e051a139c275245a09cc0ec85a887bf2c9c1ef83d907ca2cca1efc3df16510f0632a84c8872f06c438f89f2872718340188426821b3f1c745810d1ded0df615390f086e7001c76643718b86131a192c5bf22f50c6e2e184c285eb1a0477b42cb800e4782164c8790bb50b0e0b68167143d0b0600491c8857746f489742b1837a3db20b5c16b15750a461d78c84851715e42898728845b0eac60b407d80fa070a115cacb238a2b520e6c3a724f1040e29f93fc816f0c6c44a8e4c812b040c05b8029012a0aec1aa40958456025471e868b1c6d0256158833d012a040c19281cd051608b439b875f045602dc01482c7059236046b181dd08020a4215dc53d0a7e0e4c1b1833a8563025408181cd05d602b415b872e85230eec1c390de8517040c1158dd10d16372213fc46d237508d62f890ec839b0a2c08180b700520a4413d822b1ba24c040e64103812a08ac05b8029051a1cbc15081030456025405b8029051a1cbc15082eb0d2237820b7cd7f1cc6150c7234095845602dc0148567012a0ac40b7862b04fd05be0b78234856308d412d822b020508d61468095046a37a411586871bd508d611a80951ade02dc0148539054243c46f18ba91bdd08d604a837c839b0b2c6a24095812a08d419e828d03ba0734168835705760d941b38dbf0562370215dc35704c20d941b38e291c6e0ac61c48401056107360e6826104be341a0e6ccf304ca372204ac0b70052025411582bb044e4f0c0e68d0d21da0b2c67641cd8a7614fc01e81cc857709fc13281038206396213fc2270a7a14ec31e86190bfd025611a822b016e00a429c809504ca396472e828d03ba040c15090f114f2150c72241038d0e395204ac235045602dc01480951a1a341c14681dd1a1e040c15086831a15040e29c90f114f2150c67f4095816e00a42f4803d047e14ec29f822700b2008413687a101460a842cf858f012a0d341b383711aaa1b4c1b98d56812b02dc01485e9007a08fc29d853f044e0164010826d0f42025413d823504560d5c19e834d02064f0437f874d059638b43528e64846b08ac05b8029044e14ec29f8d81046a35f41328cef007a016401080a3059634fa11acd6d04c235f2115c0b7005208ac13f82bb1a7e02b41618d6f0c4e0e5c11a42bb84fe4c746b782c1045609fc05b802912ae0bd46bb427f816e00a4115827f238e255c98e838704f60c940ee82bb058208ac05b8029238e255c192827b070e4c7415d816f067a0efc3ae90ef26360f020b7c25302dd0f066e082f587260d5215dc33d057636cc11687370ebe0eec1ff84011b12377c0f9895485774c741be427f84560a340ee82bb04fe0bd46a28d4904be189c3998cec85eb08ac192874b0dfe43bc17a437d9b6609846f242f5867a0d542708db306ca2e9213fc2bb051a08ac19280b700520cf417a874b0dfe1c04877875f263636cc13f838707760d5420087731b810bd619e8d451a9208b413f8737070e1d7c1dd835508021dcc6ab42bb84560c9414682bb067a094c11687370ebe0b0c6af8609067a12341df83ff08020e1c6ab837507e90aee1618d4484ff189c9e1867e846b189c9e2422b816e00a411582bb1afa08d48e382a104fd0aee146834d0a72077415d82f506fa29e4161854321e2356a1bec59f0b1e0a843698a6704b60b0c6af42f58586359a15dc33d0b3e163c8e3895705420e1c36982bb1cc61a4472e42bb83ba0aec2038e288577077414682f484570a341159455016e00a41a6833d1bde35bc6ed81dd0576255c1c382f5a2ea20da15dc1dd051a0aec1c3802d1bde376c6a488370e9612643a742bb83ba00b4146833d0b3e163c15d92d90cfe3524150809502061b4c53382f3078108ae1a680b700520cf42d0859f0742255c15d828d0456377c6b78ddb1a92100401681dd07120df43a542bb8c86089c29e853b0c4e17fc11b92d884ff1a446bf4235858634fa115c2c10586355a05bc2f504560aec05b834d27e208d2115c27f01320cf401784110456172c6c1861304661ce424c840f0169172e185872e845709fc017822b067a138439c84991a7209fc04c826705d602b46d193c1082a0c3487544e1a53608cc3098e5c882308ac13382eb24b9103e15c81dd08210c96017802d1ad90c7629c856706490aee15d831c864b4d0c931803f08e90c766bd86951af90c6e248888485770bd413f809904ce0cf418d8e4b057638cc1a6802d05d602b46e2929b0e7212649e0830d1b3e103c875431b85ea02dc0ee8099005a044413f80b50dfe43bc15d8695067a38dc1a68dc9045a094ca2a8de485eb0c7417a8e270d2a38a217ac31d016e0af49f88d54816f02dc15f831a816f0c7405b82bb05ea0e1c19242f584ce16842cf82f5074a0ca415f82bd1712358a192c53d0a7e0afc7168e911c790c761c685a10b3e099c18e83a505ea0c92208cd6f057e0af46c0931d1a7d0bd613f8099067a077452c82f505e64f041bec76107750c9615f8d81064a0ae46b74325a63a02ea18dc2b91bd508d615e8d4482df096c6e440bb857a) (ReplayFast.packedGroup 6 0x47ac2c381c703921284002860d0ef210a2423c847145d247e2d185a50741211e4ab8ce28f171e2c57089b50af62ab45728ae103f2233c87392cc8f171b8464d892d0f16211a47bc0b323210b7e16382df0d3123360e29196908f1b8467142cd888e0bf48d541f9891607e41664845839e503a166c6e10dc6338a0fcc8cf059a1d1c0fc47bb8a324e3a0fcc1f9136a1eec55d8381074e2a323ddc1f9070626d20fccae503f2240c4a141f98f762b940fc8abb07df0f2c360821b85f619c443a41f98436069457286c1108a211c1f792ff272a081c58881f901ae2b64a0583e10a0250d456347bb95ca2a743dd88cb923e2aea10dcae5149623344a1891f1576086c57185010752232a466cd370f464c442ac855722f9232e56c933314f11eee0c9857b078a1b0489c86b912021f8c38f8b6103660d8412c8a628e8f0b344678747075633149a88cc721ce16c42ea87df19521eec4a147df8b6249823ddc65b018e4ccc2948371197611e46b2474787061d1a2fdc5fb00410b262d8851905911d1e16687bb0e8e1f065b287a3227a0eac8538cc68f770b34496878b96ca1e8c89e86e1214e339a3a3c3ab143d1bd61d58c5885cf0ebc61e42cd859a0b9c37a47438b56471237ac37b153a247c55d8ae51b621fa43b783cd231a298a36ec20122650b9e17388cd119616c416688cf0dba2cd41c18c810dea176c3d187a9227a1bac64e860385f60f543389193076e1b6434d86990d6a1adc35f86030f751bd628c85130a02250c644913b19291b762d881c5070632041e98c9b076e170c5e8865b193a1b4c35d900e85cf0b3446788f70fbe0dec1c082e685db0f3412282ed28790ff612282ed8ece1db43cc91570f161762173c9c705ce0bb41db82e085db16c417683fd12850bb62d8933312b10b9e2d88c591682331c68f869713221ae41f394151726035c076824505da32ec33a82e70e8e1d0c3a286f516c21f943e086dd0ac2161426c49919322250a3efc8f7059a1f7c46749e7a4221db23efc37b13ce27bc68f87df19cd27be1db8bc724a22fda4f3c1c5198e0fac3388d2b0f464b442ac8557232a07924f1c3b51875271e61d83b519890ff61da83fd1879264662c890f198d25661da8c07187a4ddc9d248f791ee0b3248cc0af25c123de1bc86e119ce1b846c58b510dc21f7e9288c7087fb243c60342cd919e246447b8aad15c6247c55d85d315ca0dd454682cd2266459410c80d7025603b41ea8ad90cfa19d417d88b4859b2b944da8abb0af6174c1098a4b03220f5c9c182cd0fbe1f9c36c8abb08060ecc1758a790cb60ff248fc6e115c523de48f895911ee233c64d8c8116ca1e8c89e8c9d0b860f5433883b70db22f4435d936a91ef256448f891911ee0dd466289c716ca1ebc3b7895f175523de2e9899122664594118821901ae04ac076812d030e278c6638c3d11ee33724f1cb650f5e1dbc3d189e312be0ed45b849e3913232ea4c8c375132127661da8b1e9323264466389c7876a30f24c8cb6523721ebc5a0932f15f52566370895919352626034937c913319d444c49598dc2247c48c89592266081c8b280d712860bf430f806f1755256648f86e112af339c8dc8b50923f2464508892d143e174c48f913322ca0fc410c812b01da28c451583d50cea19f417d9070923f247c518492d8dc228ba48fc671138e0fac69587a325a215642ab9195243d246648c891f145e0dfc638892d15c5255605f8bd8925b33145b287af0ede0f3420182f31755249e25a82b69247248c4da85b1140a4e9451849238a3214044a18a2b0407081c101491f92322b8c48f891918e22d943d3871f28a230ea48fca2f1233233c3708919123e2aec54e8ae5241224061e8857b1201247e48c891f1896316468f83b7178d247e5b287af0ede4ecc663894f16c9246e1e882c4923326d45088a1f076e347c4f74917876a301a488c94f2621243e28c93a49207439c85048eb8a324e8c2ed48d587d62e72467cad1120632cc46a837518c6233c66a8ad111d632cc481c6e119ad2406463840311ff160490e48f785f614040b38f7a91d7174c46a8cd519b20f44162838114512376338923291ab0ed461648cf8dbe335a463d11722710e5640e8394918b09c478048bf89964562457c57d00ea22ba45dc6710ce63382271c5bb22f5029603085670b52138c05248b5a0e207cc7a348ab845a3092162cb650f5e1dbc3d1879903261ae49de8403058a4252161c3af170108b61168a9082d70b0c0b589ac8a0f141c98248a1a53a11fc43c48958af62ee21adc24506b522167b5834b20351e160df916089e713cc140878490f3001c00880d290d70a0414483471ee91fd636383a48fdb41341418f1c8f9b3c6414190488f0b13cc13e90128ee71dcc14082891f5d1dce7c7827d1f191d9620e841f09ce013a3b0c7610eca09f414790088ecb405c14290048ec30a2414a8de68ebb29340708ada8d430cac35047518d8e4eea3a6d269047d085e00b85c12571006600c82168e9749ec146827d1e291cee39d8d27050637ca39dc27d051a348a394c8a104fa0a3c1468f128e2f005c00580d28e2714e4a0e449f8a12108c24f47018f6e3eea37fc0390fea3e0237ed1812611058600581611d8d1bee00b800b01951b9e0c8925e8d4b0bac08981071db51a1e16093b725051a0674082571d05)) (q (ReplayFast.packedGroup 6 0x1d0489e90cb10b610641ea82fb0ce24ed436c83b5043912461ff83d505f60ed460483f122ca44cc5d58f78872f0e5c214c3b513fd0e5e2148541030e16d41ff83970aca42940ca87a52196216c20c84210e4e45948998219025a0494076811f025619f417d81971ef639e47bf80250922144c280866d0cd630dc48586ac8e4f0ed4606456587fe31dc17d916522660864076812b0cfa337c3398f7e843f087c2b2872706ea2bda2b2c21f0e4e21dc19e85b50aee159485287a30f4a1d0489e90cb10b610641ea82fb0ce24ed436c821d8d6e1ad435f821d0a9115962bb833d0b6a0f5417d867107562344469856490ef0dd42ef47f1818e501a393c727072e1c72393c53707561c9c509421f835e08c431f87f1043e281c439c3d505f620068b990a4843f06bc118863f0fe20cf42da816907aa0bec33887ff214a42543d187a50d6e1ad43a0913d21961b6442d86bf0832120410ec21d043e0b8a3ffc67105f60f542bb833d0b6a22cc45885658aca100a3f8c23118ee282c17d90a50f5e1c443f889790a320edc5e68d1f18ce046c0378b7e8fe342943d7876f0f461e1c0b4823105f60edc5e68d1f18ce1714201818f0786472c06b80ed1b7a31b231fcbed0c7d14de17d85368c7f0e5c51a90a50f5e1dbc5e889de8c4b189431f47b9875631323cbc3ab07f70ed460c435f86be0fea3c9c3ab076a30523c7c3b518811dee1da8b208e4f42943d7876f07a246344e947258756328238ec3ab142d180e2e1915c8bbf0eac62843fb946a272c5cd8a0a86bf0d7c63b929f16610d7e85c8b5725da2cc20d7c35f07f60bec38e83ab0b6a28544c08ca311ae236c0b4857707aa19c41da9117276a1b640d786b70d6a162435f89eb0e4a15220d7c169076a19c41ea85770b6a4ed436c85630d6e1ad42c486bf0a921e543cb86eb0dee1c9c30181af021e077a1afc35f28360fec311877b0bbe04644f745df8bbe0c341ff899b1612081418c8b891f3e2dbc1da824516e91dee1c0835e8c470e042e445df87021e3a1afc35f0ef60feca0d835f0a820ffc0b486230f261ee40c387f1041e0ed44f783d70322177c9538c3512fa30ba3f8c5cd07e245940d283d50ce23e0c6bb911e8f730dd41af479386ea1e3e1da896c8c470dd42e4c3b518850d7e3c7835f14120f446d887e90ede2aea1afc3fb0f1e0d7c1868577076a0f5420187670ed244f48658b828a6f0f448ce862286bf17242da8537125e20043ff89770aee188c0c98bc907a21ae41af478f946e0e5c63c4481a14a1e9486585730f7212042a3442982da1fc21fdc3fb08521c761c08b708c6b19c45fa442987f627d41d5857702d20feca0d863508522cdc1eb8f5a8853370c1048671192e273433e8ad10852324a31ac3fb09270eac65143fb87f60deca0d83fb2876124c31a871d0ef70dd44e341e587ae15642ab81e5073e4ed238ec3d725a518d6a0d83fb2876124c2da89c910e621dc2bb83d505f619c41da8aff12be159643a87670ed21afc35e913d2196152435b9192892728dca2e8b5887f7506c1ff8b8b0aca4c4c106863518ca0f5417d86710e3a0fec7e18fe30cfa22345ec85252616178c7ee8fe1256e124c14d8ef28e3b4c4c632820d1b864eb433e8c6b1f9a13dc5fe4635a8362e2c35c83d10c6a36c43f387e922461dbc59a46359b8622ec17d91170db51596a0d8b8b0b6a159445b88b9141215dc1ea86710c6a2cbc0e292f527ea465c695871ba80a1adc35a878f0f2518d66e182090cfa31ac4e68c650ef613dc5f38c608acb1ae4a0d863511ba159231ac6b907a2370c45d86db0fc61fa438f876f231a2774311c57710f9159635c83d10b9216d429b887310ee27242bb8193179221f41afc71b0e3a0ed43cc913d0aca432c9de835f0dae1b6c31186a30c6a15225c5c3ff18f20e5c51b82fb17d62e2c5ac4beb841a31e46e193ad0cfa22ec5c48bb3048a3eaa5f3c52d1fdd2e0e2da8b83116e22e450483d50ce2464c36c86b70d6a1e4e35f85488cb315d43c946538cb2194a5ecc3b70cc52f461e6918c978f16ec28e9142977314048fe4bab825608625d4cf9f1f9209747434ba181be500a5cec3ab076a2c625cdc3d327b92dc61ff83b511552dbe1da8c0a966b0f34856918d15fd2c9e2d081f6963f16540fb4af987560ed44fb4af787562802568cc97191a473c6494abba31a277254ec0ed216d0e5e2bb8169072d29c6317869a94530eac50948af89fa22ba4fdc3b513f527d61d58a1493e719cc6c349ef876a2c8a4f6c3b5187d271e1da89fc932331bc1188c3883f311ec27b85b70ce217240e590a70d8207e23c6c6dd22ca1e344a149598756326a4abc3d7173924b628293ea8ab708c48b280d701da156c5b287a30f0e4a441da8c3289c30bf427049239b62331a48ac4f7251d244e339850501be1a6426a81170c92448237ac6f51895211e05285708f0322bc03a90fd0f01201696382ae800b0e0c002478ba74627c22c5c3eb13d9156e3389288885314b427b8fee83f31f843f2858b0f12156a002c6e30dc20014571411585fa01b6058880480d738c429840058dc200143c5884719c6248c671800516ca1e8c89e8c711b62339a002ca2f03f21e2c4238375119e44cc10389430162459406b85b719c6143c4f8857b0f4a1ebc3c18711022a01b4038806b1226245461d816724b2) (q (ReplayFast.packedGroup 6 0x17440d781d504de14e41b786c70b822d9c98484890b52059421083b50da631044b784ab0b6230c428c921324c10dbe04983b5133e33a462185b106ea19b463c41a78d96069a176c0df0f550b9e27a88b1252109be4a1885719ca16dc1da8c3d06ea31cc1768bac812706bc173809304de4ba41048dc30dbe2564957836f083210e61ba8b708833313c6358c6518c20f2c95e942c86df0eac64b8c93191a0f4497c426fa8761b7c1ff81b304de2dbc2e886df0b720754974873f0412199c95785391b8619f441090cf1a9617bc21c8417162204ec1ca887f062509be10492af25d2370c36f83d104de0ed461a8c2f25f230a2137c2090ba21b7c2dc81d525d21cfc33392af0a7220846e188bf219e352c2f7843916220e545ec91ff02760ad20d9cbed18e1024e17381af0366024c137836f0832156c1d585650e370dec37ac3b517fd159620c826f15f1156e20c9309083609bc1ff835707560ed44fb88930a9308041fa87fc883309bc2a8837515ee154413783d107562f744e943fd8aa228a21b7c1b304de2dc40d9826f070227d2137c5390ba207541b786c70b822d9c98485a9009212241fe92b9257605641da83b70fea42ec4f0826f264612ac3438e4f087d0ff65b39309009207543638177033208048de8179224a2e8c010436f876a0dbc1c086dd0a6e2dd46058c3517a21ae420c436f86de16c44e3837507aa28244ee83fd17a10dbe4f683811465024e173809306de15945b2436f87561e4c1ba8bed18990b1629c836e812706ac0d782e7036614e42e881d5058a152436381770b822d9c984809325724aec369804902b20e843fa81512446393c1ca4549876a2d943d1913d0f0e156c37a916501ae03b42a446f59236302a2adc37516ca1ebc3b7891b12be2df2244c17701250b160ea81ab035e0b9c0d985390ba20b141da83b713da2eec36385c116ce4c2468f85a90da64ae416080490ca205649118e4f09110b160d782e703660dd44648093058a31d2049c1d50a72174436380930b8221da162cbaf28b622244af41b387fe0b140d986f50ab60eac1bd8a108ab7156c5b287af0ede0b141d5895f170d06ce16281b307560ed45088381182506ce1e882c50326156c48083ab0af62d943d187a70f321c7c9de81b304b22e1a2adc873058b1c6c4678bed058a156c43e86dd22ca03b43e08a2a90fb281429b8c690f8319d42a7940c8ab731bc36e8a2c858b2fb43e082c50e36233c1da8c390ab6301a3e0c2c5067a08c41c08bed132228145b287af0ede257c5bd478f8a1a4e923c0c6b92766446c8c942c593c60dd463882c5070228ba162c3d1058a338a38ec3b518711c6e245874719c6347c1db8bf285cf0b9c36f871b09261b7c38e85c88e7f14e4991873e8e3b50ec104866709e24abc6e186df070231e451b819319c233442be878117651c6e0d782e70dbe339a173c87d035e0b9ca0d44298af606c2173c9050f1e0b9c29c85c116ce4c240248429040205e438d85fb8332080489285d103aa1b1c29b91bd0b5217ec24444298852177e3cb8b6702ca0dd42ef442996ce05942e085390ba2024c95c92bb02b21c74214872681271b1c0ea8ba301250b9e2d888570f820dec1c08bad18e60b9c29b8cdd17a213d44f347c187fe28c445987c1193922ce51888571166156c63948b39462204442b478f920a3394392891d01261e3a38ec3f106df26741b740938ba217040ea85390d8e16a45b39309009242ec0bd922301260084054834f0fe90b9e1738c9c8bbf177c38e48b1a3f6176a44ec04b08ed226e1da8c12912313a4027487da5d221f2443cc51075e30322efc54d0bbd10a62a6842890fb122c0d7887d03320804a0d8857120a14e42a88b6726124bdc0bc879b11221c6e1bd85d107fe0fd438d902b16223e8c45e8245110d22460cc8201224a17440ea86dd0a6e35e48de902b094a008448e890d1772221a43ec1af283621f438e88910ea61c945b287a70fae1c7c1d58c8f0a26118c03a8b8c9123122c42b487d8b86122c2e881d50d8e215c29c8877a612054485d48738756326232fc7190cbd215e3a38ce490032c7c2f147ff80de434c4af471b879a0f1c62846ad8b4207fa336c2ed176519ae28580730235152661a821d87aa19d42a480f4835f06bc36f821c8c7f211c8b2453781da505220cd11b01e9087620c821d05f614dc1ea880106f60ed41ea82fb178a30222a4d3f30db114de10e84190f1e0dec39390a509032fa43d74419870208721cbc6710d7236c491987e90ede2f4457e421f8d7248ca10ec21f043a27ec85287af0ede1244214421d843e08742da8169072e14dc852929f0f461e9489e90cb10b610641ea8671276a1b641da86b70d6a1afc42b84808a6f0e5c2bb85b50ce20ed444e889b1642064446694390e350e5e3c7929f06bf0ed4592421f843a087c1af8397214a1e8c89e86711b622fd41ba89be872f087c1ba863f140d0d7e2da89cb146a07141e982fb0fb6100a10fc21d043e0f54338837506be42542b1925686bf087410f85370ffd087e1ba835e843b087410f8af9043e08743cb85b50aee1e4c85287a30f4a44f486583ab10b610641ea8671276a1b641da86b70d6a1afc4488548843b087c1cb821d10e627ea2b2c7af0ede12461ea914c843b087c1cb8541030e16d40b485770a6e124485287a30f4a) (ReplayFast.packedGroup 6 0xf1c1ea8ab28e3b0f1c1e68a948e370bf417d893c8deb19c437a42e98c8a4f3a071c2e901c51bee338867319bd1bd63398ade81ab035413c46cb954a0f84560466d8ce22522221c79f088519ae76f8ef50a863bf231fc6fb263d188e7da8b988bfb09ec18b45ef840e44ca2efc51f08fe4c9c8bd45c987d6294c4b544ab87d6038425543e987d245422b2c30b0cd5158e337891489bf36d462244db85ee4f1a255c675275d126e0d08e4e8927013c076883088c716d42db88ce836711fc0d991de863f13d418f422d8eca363a0e6c1cd04590f062e183c0871f031c1c744398c0e21ba21bc12f252910461a884108727125c1c943fd8b6a216a1fdc05f27510f8e9959118879f173c26d43b787aa479a1dac57907c50eae034905a872f39cc9fb81071cd10d7e29585b90a7211fc271914b03ae255498b87028367173c9ac41af8a0619d440441778cea0b9a03ec1990402449403e407181da42ca001c17706f6000c0388177035e1b7c08c81b285c31aec8a241b3838a49dc51b41af86ea1b7c4f74177800605dc03881af05c206cc2dc91870dbe2dba0d9c6df0b72461c0d942e18dbe16e48c389ee83cb083486e41b3a15a1cc43f483b51b62310a0d7c003035e1b7c0e281e525ea31e41eb81b316f907961e790ad01f61cc43b387e9231a36c45d941af80061b7c0388b2f17da2d620bbc0030dbe06bc0388b510232339a001d41b00e206bc0bb81e505c20e5c1bd83ff04260d7c1da8b6702ca170495d93492612106c02482c103424a641d593b707fe14e44fb86c9076e278468f90bb0fea488c7fc90ab053a456c4e787b500050d7e1da8b6726924c2420d8049058206849db85c1257614e41d58b190d920edc85d87f516064c8c14e8d1f21560d7c863439785c205dc1bd8b6726924c2420d8049058206849db85c125760ffc10983fb0f262d9c98480490b8214e4364839687f70ed41db8bba872f106c68f90bb0fea488c855829d06bf456c17d8d9285c305dc170835f0e8e16c428685db0f460ed44ab8c3c86bf05dc4ec42e182ee1c720f2c071283606bc0bb82e1072e0d7c1d583fd0dea0eac1fe81e507f50ff60e285b1261210842e083fd07ae403c2c281e5076e0ed43638bb51a3e300c369850d0c92176c688849a886b039c85941e59b7207140f243fd8e4e07142d883cf076a1f6c8c68b7686bf2e741af84350d8e16c42e083d1076a0edc3698b030cb62c7428683fd15dd10d61da8b16872f1dec0e283b518124a2c5b942e182ee1c742d8874713b214342ed87a301f642b448b417786ea05dc1cb843516ce05942a8843707ae07142d8900f0d765084378855107fe0edc170848d087246344e844398de20f5c9ce918d0a1a275a21bc1c50b6210dc1e7854d0fb646344ef4437a532282a21acb6702ca154421a83ab087215344e086c7086d10e64df8af116ca0c248b944378b620ffc2a689bd076e4634170876d091a455c4ba89c4886b15445b3816507aa2cc42a689ca872f05dc2d88747072e2cac5a98afb0a1a0f441fec9e723190e5e9d085b10e8e14342ed87a301f644f4856921f18e6158c9b3417786ea05da0d9c309178105de0bb81b321b607142a88397140e4a2c4ed4397838a064493541b3965a0e5c5ab4177969e31bc9288ce4814b05f421b4071814a1b7c038409387a2231a038c1af01260294038843905f6124c1ea83ab178a313a038c17700e20664102899b0cce06cc26f90d683670bec33393f107fe22ec18c8fcc80e305dc03881b30b7217441fe81a507e20b1695d82c487fb0bec1378b6e83670dd40d983d5125e28246d887e90ede50f44ee41b385f62d740b281b304de1ffc5be426f8d720f445e141b387aa1e044bb417780e206cc1ba89e280e3188c67385c906ea267c43681d5146e31e46a5842116ba05940c9807119b602c428891dd0ed24eca038c30d124216e43a98cd100e2145c587872101ae111c21a8ce0814b024c0d7826f02ee506c1fe80a508c615441d584ab0e362d9c0b283ab261210842d883b5076e2edc28c92610f461e9489e91eb2272177c60844ab8aa20ed44b34463814a0eac1c0889a814b0ff42e883ff043212ac29c85c116ce4c242fe80490756118c95d92b905824d249db801302b207dc2b880f7014a11443628be104f2206c991861b019a3f6c3d882b5176d118e5b3816507564c2421083750aca17bc5008b650f4a1e9c3eb871f0a3247ac6248753188e390423145ef875616c42a683b713ca146493087a30f4a44f48f59139141e177e35d848c8acb25c42a6892889570ff44a1874713e20eac50887af0e22143c17c811b00de2e1a1fec79307fa0dd43dc43fd895621cc1d583fd03262d9c0b283d1061a1f1c4638403191616243b487530e4627ac64844ab875625fa0bbc26f012617440d781d528361b1c0bb819917da12ac29c85c116ce4c2424481650842156c2b285b1076a42ec4b281510a3249849098c028acb12241da8c088ab707542e8863e89572fb40bb894309561d1c4f887af0e220ed41c0878d180d12ae1da899082ef1b1c0ea85d107fe08640bb8bed07fe0864899894318de28145b287af0ede0f5420cc2f9080505de29c81770b822d9c984848926920b0402491a9108e35d21b7c675174109be0d7826f06de106425585510f2d12ae2ef872488330eac64e426f8126)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x303a0e3c003039228942d881c708ce280c6d887e722ae175450c87530f1e286a0e3c0030392289433885b1040e28348b280d701da071c50e4207834a000c51285b1214e1f9c8ab85e70baa15cc50c8a1f0ea6393c50d81f91439072637081c884072d943d1913d084a2e9c16c41c9840e02bc0e4857b16ca1e8c3d3871f0a9a07541f685ef04062da40fd867d031e035c3118db501ae013c3c39003113e30dc58886730a020b9c26b8fef1862111c09788691855188e5b287a324be303444c8c048a9b07241bc80af0a9a2d943d3871f0af636d43d1913d05b22e9c621454d815e221c5b287a3227a10941d78c4e884b429c5ff42d99b6230620e4c2d907da17bc10181a3141222ec0e442d9815e27f41d78a14839319f44e741c78a02202206cc003198902be2a682d9113602bc1bf88af04622d943d1913d070e09ec19e84891a3e03646d880030c46263a06ccb650f4a432c39180031146229c4b98c5918aa0bf40b483fd13d601b421283bd0392071c06c86ec915f153405782d911362d943d1913d06fe122468f890d1b6222ba486c48904622d943d486eb0f4a432c39187a30006317c62c8c550ce205a41fe850d240e314c5bc82f70d32192424b90bb03be16442c48bdb2416315a468c97309c6315a311cb650f4e1c7c2bd80030c4522be00192ed198d226e1bf80031446244c2a64611824a08622a6c37f05b20dd4457854d00061844622454d8006226c5b381652216153462f489ba216000c44d92ed18bd22be1ba837f0b62000c45785e70baa15cc4ab8a1e915f1e8c89e88d1144922869038c7c9137000c62c8ba7198d18465b287a3227a36c464345e78baa24ea249c4930ff1119e2d88003121a280a16cc5d306fe1b920cac003113502be4b88b650f4644f445788a104620dfc00189db12e22d943d3871f0f4644f445788a109120dfc00180af0326443c49140af80060dfc34b82ff12e22d943d3871f0fae1e9486587a3227a22bc450848906261b1c118833d0ba6228c4538c5f18b219c40ca816907fa119c3088c53015e0b641e191930db21ad435b86bf0bcd0b6618981d503460e8c16c922d17b502be0018697043202bc4b942d998be19c433e8c5720e240dc16c889893b72de46d88b9892e32284457891384620dfc2d8800314061224486ca1f144a15cc6d883e70d7219c43f3926f22ae144c49d48af86ea000c1bf86970b6222bc1d88c451702427c4bd89c7274a321a457c003115e1a5a450c00306fe25c4666489b876232122bac57517bd107e20f92b0816b04c444d4025804a02d2444c8a111111dee002890c8dfb154437e46c3897a1dea355c6c30d551a1e17e89128c2b4f4c343455b834a156a2fdc8430bf5058600b816082ef16bc0bb4287850e18521b7c3e706dd0b9e2d782e6859b145c16649d985ee10247e149d78a0242424e9c2fd125d136e8c584da83472e2412481a3239527462d88a09125e243c51b49cf93ba4eac51b49cd88fe147c94e917b03a6074413a8020938f271c2898c7a938f14042868c7f227631f249dd2cd1275271623f851f258a4a744aa46f187ae1bc24e0d1b7214523ce8dc8a149097212c00188f29337316c0018a9e932329440018b4692ff000c559497d9686000c52646f18ece1bc407d913d0b0616046964979999a000c57549718006288c1ba8b65129e31724b2d0e7214924ee50d893b1431257e7be90770a86422a4a9c57312a525662a18fc48fb3089c92687d892af176c286930288cf01d4289862f08cd24ee3ef85d71256140489d8a1c926314542878ca49253315c06f89728f2b04046a8449d8f2a161c24e416b82ca2d9c0b549218d822ac242bc541000605a442b41cf839e2a9248ecadd000632fa48dcb450006293a48bc62f134524563178e7e91cb429c506484191ca000c420490d9682000c525490b80062902482c97b000624ea46ec94d000624c246dcb3b0006291246bc983000624fa469d23b07f9234650690a3140522be1d88a0c8efb18bc3be88ae8c7f071459940af860a02bc7ae863f1de123363388f0491933a1c7e482631f1d126e71a849a918f10bc23842f380060bca366c5f10be61b32390c0030e41138e28293e081fb138c07e48bf9d0e3f1422e8fc8917b042c0888e669173043c76c48b7916e3b740878f4e916f04240808f2c916714344c2489186d215c2424c63d054218643a6443982f62d9a015c02b08711f6e448884887eb089c320901f0fb60fd2458c03d0481224600188f0833f067c9f3441f883a107c448479d8c7a22c43ce433380160cca458c6c704e509c614f827091370704894489387c2332a444c007288921fe098929290fb027c14f924e90ef115c29a487380ae2bb2065c27b019521be2c990f490b7164c8f2485782d627e2423c5952419206e0cc81fe8fff08640fd47fd8f8e44123c0c0990f0106260ac81b70311190e32190d11c6a09e21cac0110012023a06ac81d072a0352179c2f905e624ca3edc26d23511f1e2e8942e87370e6c354833a8f73010c02584c88f57115c21f40f381fe03ca0dcc039026606e23cfc6430536491a3cbc1c104311e4e3388a7e8f1b18641538d308f0300c487c84268ef7185c8e840b5812e040405a476998b609145ca473f8aee3a72393c2fb05ee2e52392d34f15811c7638e8aa507b22a5a365c6cb0e43) (ReplayFast.packedGroup 6 0x2db226bc90f06f6315208ac115119d120e2fa85f90cf21d9223cc003022a32921fec00304060aec2338325015e10942e186c703aa120c2d88953033211e42779165239619a41e1926f0d720ff223cc20301ae347c23c44838ba64d8223cc5b100061a5c177891888cf0c9415d820301fe000c233852f0d8e16c42ed87a30f0e07542e885d30a66135c3898479090623a447088cd1b0d120e19281d50a5e1b1c2e887130b62176c3d2804f015e066410180030cfa19c47f7930916ce10840b2804902f206ec8f58ecf090606bc6584483890612b401088b700c2435226bc0af06f6080c0018953057603fc2338325015e06642d884d701ae24a48e586b90786171226bc0030b62176c3d180ff121e234215dc325040602bc00182bb0a6e260c2a4837b12e50aee19280af040616c4001935b057623a447087f7260e5054466867b0f450aee26b84250b820c9436380af0a72080c001930916ce0aec02481790bf6260c2ad84de8577135c05780a5084a013c19281d50406000c5b3837b02f20aec4c184df8a9225ca26bc325040602bc00181d111d223b43fb87eb17a9124e5b3930902ca10848ee432583fe080c0018425064a135c640930916ce10840b2849318f61d4ca0c8c7c892707fc1018003015e0c942d884930f59135e05781ff0406000c85284938f4644f46d8837b18890c960ff82030006230405781d10a82135a0e8c445084a080c05785b1000607440ea86c709be14dc249894312d215cc2a6808706f625cc35c83e7040e0c92043c44b0b86146c861917b01e203bc29f8021010e231a2a6c16d015e14dc10188d7240e02bc29b8203000626140c7cd1f031d137e21281d1088a137c0018203130e250c33a854d130a13d458991d7090e25ca2a6c0030406261c33a894312d205b42d885c3080225cc35c854c88031b1c8b2855b080219f46c044df83a202bc101800306f65054a0b80d70786137c5ea8c571722136e33884db1b6117169ad83258ce249ba0e8c0af088a07fc10181990b62000c46189051902303c100837b02da0c9462285950b42169c0e8807d0316171416289cd114231ea2e2cc7f284e31eca058b1318f90aee0cc8201057515362b985d317aa19bc28080d724de0f0c06e45498b62253c2ea44df840602bc4a186dd09bd14d66438537131d14be10185b1000606bc65f44df800631643a38b131975135e0018493120a32041bd8548835f037c0d744d580062632233d36f26e5081e28c88b283ff081c22283870406000c1d78969184e1f7c0ff87a288c3201415b4445870202ba212c20328250ff65bc8c5305ee1754289862f25e1081e05781990402080c2d8800307020dec1d78206864b080486c42079802309c85186b907ba1b043f3925b22ae306c1038c1f058b03b453e42079aca140423d9237183a1d4c6104203870602ba0e3c68320fd06e62e88b89164e40aa0c7c3b90d2d02be1628203040e059c2bd818f0006071c5b283af0f4a1e9c38f8db512e6311428c83b90d2e02bc62e86c72612123421091eb18a902be00181c70406081c5b287a50ba6063c0b382c50af61e9c38f8db512e60ee434b80af0a320ebc62290cb0432061c62c8d691ec20ff437284211a3e315429a853105fa4a3471d912703723d72162c5d3031e071c10c91330406081c0b3800316ca0ebc3d3897b0e3e06345c04207831e000c0e3892b144a1f7c3d18207227a36c45014207831e071c001892b0fbe1e8c89e85d3043244cc4724203815e071c00189f916ca1e8c6138203227a4d5a101c1c7000602bc4fc8b650f46063c2e98219226607fe89e8206838f1b840e38b650f4e1c7c057820303fe310c0b3818d176507fe0e38203015e07fc16281c716ca1e9c38f8167031a15ec6da837916f90b165b287af0e221e8c89e85b105fa36c4605916501ae06bc6b5806d0c3e30d46148989185d080e0c781c716ca1e9c38f857b015e25b46da837912ed07fe0ff81c7075e2d943d3871f0af636d41bc8c4e83ff07fc05781c71886240c60b41ff838e2d943d1913d031e02bc0ff83af130107fe4b390a712dd072629c8324838f1b841bc89d1031f071c2bd81c9015e2d943d3871f03fe063c0018c271b6a317a0c7c1ff038e2d943d3871f0f4644f42bd81c9015e000c885820326ae059c6da8c5d0d8e000c0ea8b650f4a432c3c185d10b62063c62b80ed058a0b6462a842518b217043899309217611e4896442580060ff42d9842118a6148c5e942d98b862a742b3917a858b144c2868c53218631520c7cb650f4644f43c385011132109406b83c32396063c2e2420396ca1e9c38f857b0006137c10141ff815e07240e39413034a2d943d187870ba2000c0ff916507e244cc06b812d025603b433e88cd058a1404947889909aa394465c84791af10b1600188cd0cfa307c0b382d91f0a061c2e082c485b3000c286935b19621d4c0c3852f1efe3e24178934c83ff0724057800305b202bc0e481c728262d943d1913d0006081c00183af138e06945b287a90dd61e9c3eb87a3227a1e1c2bd85d103fe31fc1dc8697266631f42338c81261243547278421088a31ec230862f1701119e1d7816716ca1e9486585b100060ff42d98421112a31ec03493ee83ff19c40d285b11012035c21283c305be07fc3248bce884b4e2c8c942d9984e0ebc6434207a14e)) (q (ReplayFast.packedGroup 6 0x3f6a161cb6b0b8a000c1614713996a000c569470180062b3a376c003154e0e9c54346e38b8242fa36ec8f100da20e233dc897000620ba311c8810006209a30fc2271dad17ee1d183630fe917be61183af19050eb61dc83ad07662a922f3caf5000628e22e2ca5b074e29620e3c1c720f6420c3429084838f071c34786892111071e0e3907c8ab7354c3468693213115363458695212d09561d582551d463a5a2a4c17d16cd151e56083eb148514de29b829505263bea29bceeb052e3e6229ac27d1dc2150c786452f851a0a0c7ba85432091143e3e9827d0e01137e26f8289052a3f2a26fcf8f051e3e6226dc283208d135e46287608927512496f44878af615e44d74409934a4e1453f43fd88120ff454a447983b209b43fa44679aba2a02222c2f714e1110e0e291ed250910d646a9336884b16c45c24415886a013c29187648827429c541440f8f3645621f4c58107d11006207922e87db110c13c438387ce136a199cdbd0e925002043c6e30dc2021a0d1c33322d9021e1bf81a30706021c1f6438386fe104c1c183790801104e0d18ab088130ff41f08aa288032bac5508a91177a26e21fec3d907ce2aca1f6cc9f075e30fa19bc8d515ad068e37081a283a323240e88e8104ca3e5a192c5b111290bb61a9916085a73d6412d8f62859312cc49341a38dc6068a15dc5ed066d084612582490be607fe009833683470aec10881ff07da07546c582c906fe0de40d18a33175e30fc63a945b07ce09140b387551ee61d1484e826705ee19c417142c9842233a215dcae704230de40ff806d1b16084453389b905922a82108c1ff00da2baa0ffc1ff175e104c20a840906f22d54674926d0575080e1f5932c83ff0e0c20984150812080c1bf837903fe0b4c10889bd15de4a5c57842119d6a27720ffc1ff04220aec1768b650f461e64a2d8b2e85db0f9c4df421193962cc494b8b2483ff0aec1f581fe84070e0c209841508120de4101821114a2268451f82c9a8b61d646d84211840608441f582bb9f8636646cd8fdf04b640ac7d1421195460f944ec420394d2268c51c90b514ad07fe62186e7146d062e00d818a83bf096c741418b8022002400b818a83a32324130825f1d1906e643d8830831f3fac7d2825b1f8d062e9958e56822b15ec0c88f43255102be418812d0905021e03680af166e021c6498ca30b6214349cb85da815f021c2d880af2062336c08a8c7923ee03ec3d18974822b02bc8188375031502be0368b5900da021c5a585b10a1a439c2ed4087822a02bc04385b111d6328a08ac0af0592021a057c06d166e01b404381b90fbd021e0578ca3022a02bc04385bf230e062e1d78c42810f02bc0438ca3269628da057c1150b6202bc818818b1302236437c818f1919062e0c580af80da2cdc08a85bf00da07448c380ae83a301b488589c8831f4e5c2ea418ba06223ca08ac6e1000a07440b68573031604542d885d9031e0cf407f806d0ba60e0c108818713a6104c7ae418b8b62045403683790315074608a80050ae616c40e885d900da2c8c3d18e17188507460028573022a0dd403685b1031617643d180fb245e385c63c41b98f4644f48538b58831f1e9c38f87a50e461e8c07d81c502d2064486693ff03bd062e597890f16b104563708005022a42943d1818b11aa267a08ac06d022a062e370800503164a7c85287a30706235451b418b8dc20dfc002806d06f2062c5ac806d0b622c8c597816d0d7215cc33883e71b6249bc3f084f10a02144c8658b4d1692151c044844b084211c20c5c57300da16c42ec89c90f4e1c7c5918db5165d04563708950815f0ebc591408796b201b60dc8087031602bc0368203000610942a88c27022a063c65c41b9810e062c03682030b62000c66384250ae6146436385d70f5e1c442228c2702da0ee46d486970842123465c82fd08460bb408d8caf198201a42258472831702bc036819903fe080c0018087131e14d4a0a82010dba33040dc8c5f17320914280867d119a0bdc820812f206d021e03681ff0406000c643406d80da0aec19282030b62000c0438425022a170436380ff0a721d4c2ad8478822b27c428780b109261e92043c06d015e0aec19282030b62000c21285c12662021c24585c10d8e14e45b381790bf6156c10393a512e5021e00185c1266214e45b3875302f217ec4c2406d864a062c043806d0e8e27c43d1913d0406000c08a84870a5d01b6222818b03a2143c85287af0e221e948658573010e03fc15d8325040616c42e98003121e0bf4036811b01ae01a48b28e3b180210840b6854683a3080c0438003015e135c0c5408785760c940ea8203015e000c2458747214a1e8c89e84250d8e170c42181d126c619a40438f070d723a620e8c5b1031606bc2458747084a170c07f83250406000c338890f18ae08c4200816d183d062e15d80af0406000c0e8800d003a1fdc3ee838103150aee19282030b62000c15d846707fa137c49885db0f4a109429b80b1092514de1fe80af064a0aec23384df0006080c26bc5b109ad137e29c847f1af2109223cc90f18a90ff60018203064a02bc15d85b112a617643d1913d08f2459429783fd09be11149ab84ef09ad14be4918c5889df05b490344df921e314a23cc203057602bc1fe80d708f216c400189530bb21ebc3888381022a135c903856502da) (ReplayFast.packedGroup 6 0xa1482345358a6a187c841453584fa0a3c8314197832e0a341478f271e66150c773452f8a5e1d2a0cbc95f052e065a297c52f0a6a065a30fc2852099003e007861e8e53003c5134723801e4b2a381c00f0fb11b5600789c48937003c24d46a9801e1ff21fac00f07e9177e00785de8d2f003c3e341a7801e069a03ec00f00f906ce00781b286bf003c1af4653801e194a343c00f283d19ee007895481cf003c0734663801e46a21f1c00f07c5190600791ac8bff003c6eb41a1801e06822fcc00f0e0517d600786408ba7003c5f04577801e460a2b6c00f2155154e00785fe8043003c010453b94ba1be452f450396023ac21bcc379052a0a5c78144ff89fe0a2414a908289ff40a414790148947420c14b8f1c89070a1482444679ac20a14147904a883b40bc147901a88373aa410e4419967a000c523405d801e15b42b4805d0e0643840104409a6b632ac27e8cbc880f003c2b887c703e243221f0d37126c2262a1cfce1317c635ca1bcd02705263caa1bbc2971ded0d664cb83590a0214144ca4359932e264c28c8cd2856300ec9aa41838f6e3fb20b5c08706f223d40b5808706f2225c1118229056105ae043837910720ddc036886307c2229444b85d3003a00341128229030605ac109839f1ebe0d647ac43e1810e0de444b83770ba6088c00e800d04520dec41c818300da101a1eed0a516b61cfa1bcc37907ba000c1bb808710a20f84411440784264a021f0c3d70de2463431143dd8006089c11483e107ba20d21f0c087074e19ea1eec1d50fe90dde043837706c21b7c47a439f810e20e444b801d001a060c40a93f511ea2d9c476437786ee0d821bcc00310990dde00186df10990d8604387da862f089c11184a324fe020a157c2af0ec2020a177cd1f01050ad63fd88ff012506e62f492c2835b164c9504115801e089c92640afa5aa08ec02182b2809f40d435486d2803f1b8436f8c2300062a3a00dca8115062a1c36083dd08cd005624b88ce801f021c007804f002a147c2414015803e0054001800f0bf217d442980af0cf20bec99e40158836006c98480151096239c41d88ef0a1a01b491b88670f46235447d401f8906003c097883080371b9400ac821001f021c0dc800f102e000c403400f810e06b408a82ef062e007c00a800f0036373c2bb883b06c20ad43d387af0e3e1dbc1bb882503224e1c4144377a5824ecc4194361810e06b408a82ef0dbe213a18bc54111590bbe0b2841b000605a42a988ee835b1fbc00187f8822b021c0dc804f0836003c00f801501160454414806f035a1c7c3d382b510da48140c28915107d0ad642589070af614642eb4115802a003c0dc808b010e000c441806f056a212c483806d022a219a15ac0870372013c20d800f003e21b4902818511c639ec28b8bd70a3a39f20dcc04f0b9e14ec20e81b9033215c2159c7290566020a151c2a32309087615a87b10105082e10583d315e5082e59c83d5166506be77790a4832715cc2d685d90f5e1dbc20c414d8ae616b42ec87af0ede1e8c89e879907a2053207ac5730b5a17643d7876f0f461e641e88193277a100c12c91308107020c001914f0d2d020e918869701060f5453f4083a29e1d5404180f50d2d05360c986b90ff64bac1b040f589e21404286851301ea29dc53a8a73147611fc90a87530cd21c8c5fa8a7e81eb06bc280850d0a2629dc53a913b14e5020e53f808301ea28ec0a68381134905362bd85dd0f4644f433886d90db61b0435c814d14de08c453640f58812020c0a685510e464e5c91b40838d2e29ac0d7882d10560bbc53680f514761fcc53b820b0ae615e43918a730af6126c291844b134a020c8ea420ba72e177207ac1af01ea155c2ee83a70f4629bc3c3913d22ca035c076821d14ed03d60d7820b134a15ec2ee83a70f4629bc89e916501ea2f2a177ca6b035e1ae41a089a505de082c51d42ef8d721d5c8c7872e841708045f741af835e29b41bb8a7e835f0e7c51d820b14e624d43318a7b06f21a5c9cd87a3227a0bbc0d7831714fe0f5485386710db229bc35d81d522ca0fc407790711d520e8a1cfc20b14e624d43318a7b27360f843d1420b926a082c3d1839f14760f8670b8a7e873f198c53d8935035e112c2e78407033243543918573073e0f84536439f8cc629ec1cf869704161ebc38887a90dd606bc203844b0b9e06642b889350b1e14648e282ef062e38543d1913d09fe4a548b28a6f214e29fa27fc7931c41101e331839f0d2e082c3d7876f126a0bbc0d7844b0b9e08643fd8a6d034a15c418b8d90873f198c53d893506f229b410587a301f644f49178a3b073e26942bd83e1922229fa1cfcd8b24510dde4a7820b8cc629ec49a8519246e4e6c4f88bf8835f29fc53b89350cea06bc4d2866314f6381410541e7a6f60e7c0f3420b86ee28ea0d7c50501be19d42818a7b035e4f2438487c3041613fc36a899914e61f9423d878914ea16ec29386868417037c33a850314f61d6451d81af0abe1ae42038a6d07aa0f840d2869714de082c5b445038a0615ec9e49108835f160433181af14f51d6633a8e050eab198c53d4377926a1d5434b8d8b06ee29bc53f8a6d21461f943a2836f0e5d1d5649a866314f629fc3a4c50307aa06bc2c0857f080e157c4cc4723800a1a5c0018a788a9b0bac2a6855a8b8b193438942b18562))) (q (q (ReplayFast.packedGroup 6 0xfbe0018a930fe20ffc1f7877c84370f2c10d47f180062a4c3a19165226650ec076812d151e2a2c338867d07aa275a3a1c00307e222245438507151e2a4c1ff877d0d82104c33887e722ae1d0c545831f0a022a2491b87f08e87000c1f88889150e141c5478a9308261f9c8ab87e50dd61c3c225889715122a7449b85190e86498244bc5af12e9141e1ff850691130ffc1f888890a0f1b7c4554275a44205ac001939b0a0e24dc54480ed0a3e11fc0fb819f253a09d4010488980062a3c405800315260fc43d1913d082518468b28611226517ee36385fa8a8f21a42a34887a7aa0ab233ac4fd233d017e112805e855b49fc15641b38b9e06ca1fac08707e9058629f816083cf038433a81e6856f3c0415b4883994e000c5624881805209f41428e1c90f706141aa48799596000c65647058e0a36ec1478dcc8e0b0a2414a8e1c8d4b015408a41138226008c35287051ce921a61ff83d307aa264234ec86920f9044e34e811290db21b414782951d2521b675e82891d3521a614a901290cf3cac1478f1a813701b452d405f8136017c01048518bf20e92352c8510d4a008a42accfb19f216a2429ce191c3616a2428c6a511790ec61d6877d07620ea4542484f98b601b454b484b931601b449e48439dee0a4c7ca477981f61e8c39687891cb615548cd408f88ae023a0ddc1bb043106de0db87148e8f1ba40df83848e0b042c0828e6c8d3b042434e41139db6044c45c420b84160f1c1ed421186ca0842135c509195500c6018808704d6150c3bc87050172194e0018747198513762e784dc8a7b159c29e862b0ca506f60de8212840f20fc10383e0907f1434288898a840f20fc41d9363040d20fe65a9363107520d628685010e0220d241dc83b197a14144c5483b8a3214044c348398812000c41448358a1a1404658483380062a8a418c003152920be0bc802090570914a004827800626ea411c7d9099120862bd8d32901b242433787e50f12361a3f8c75315191e3e8528a8c8efb2a0c0018c0e877f0efc00183bc8d3b1a9476d81011e35187e6418003155d180e301906f04fa415a301c28f0c3d171e84590810d1e421a1ecc3d9190515363c7935d157903d63068d0480fb021c41186df04461534005804700fa209c411804b0086180c07a800300da10245108ccb195632f43378b950efa0bfc3f840f590461534413804b2612010c301882901ea205c55e8ac115722ad491b8bd5088e1e8c06b8787227a20346d28a9722ca1b2a07ac5c71046153402580430c064c2441380471052088c005807d05f61a7441588210f461ebc3c3913d0ede20bc07a81a5069a100c1e1871d03aa46c207ac83114ba2b3456380f506ea2a62418c62f14c229a4223866f234224246d280d7239a2962417c917135d20ae4158a870c5e2952415c3b30fe11a762e38827159218bc53245c79046153402580430c064c24413882b10521a742e38abd061229922e3c04b0086180c416882b1052170c17d8817156a1c9491b844723f6171a416cab90612298234ec8230b861a743249202905720a43e18787227a20ac55e8ae915b62b24484844727c2215455780d722ca266a415c7cb22ae1f0c3c3923715ca2b64563866f0baa15fc6c3482190520e0441089b5246e26da410c829104a20a456d8ac914ca20843be482990522b6c27e8ac89053144c2808ac4904f1534025803d0a5211da410cae90cde2b6a2a6c8230a9a209c7df8820904f14a432d80c710de1232411d2e90dc915362a685c31046196c0639202904b121c2ee48238a9a2086111855b0b861b4c5e781ad10b6048c09c80bf1033198c0fb4817919601b4661455b8c3208fa2a6c4c522c6186c82241c7838e1534348855a8bdf000c03685ee902b000c0368cc8900f1f642604195832a201c55f480986a60d348cc480787522ac2332d3230cc9106e2e9856d0da509ee13d841a8ea309ec3a840af84f602ba23cc27b25b9020e23c808289af09ec26b46e38dc6020a007c00f01051ca6394808288c3118404142c98592020a0c5c18b01051bbe13d86ee8f3b09ec3ce43f587ea020a37ec27b0df9201613d91da8ca7194c04147f18fe2020a32fc27b0cbd06d613d81b48e9b09ec3a647fd84f64d1a38bc27b0e2d006613d80188ff709ec44447f984f621e23fbc27b25b509ce13d82728feb4ccc041438f871e020a0b0c27b02c109de13d82768dff09ec37f47f384f620623f7c27b1ee1034613d80d08fd709ec98047e184f647ba3eec27b22191f6e13d8d308fb309ec8c047d3a80e020a1f1c3e301051f1e13d93cc8f6309ec916424384f6090a2ffc5ff01051eb613d89628f2709ec88946018c02020a2b6c56d01051946328808285570aac04142a7854e020a14fc29f01050a96152808285530aa404140c98192020a150c2a101050a6614c8082853b0a74041429b8536020a3c7c27b216103060608082847b09ec11e423f84f608fa11dc27b04750c4e13d8312862b09ec18a466584f61992069c27b01a50ade15b80828caf195c04142398472020a11bc23701050ab61568082817b02f404140c38186020a136c26d0105123624680828cb7196c0414765a196234a063c0c701051d8695f80208eb300a413e82811b751d5e2de86d28eab0a3c798473f9de20a3c77d472f8e5e0a3413e8e6a8e5f39b41418eaa8c3f) (ReplayFast.packedGroup 6 0xa1c1c94005800a009c020805f0ef204e46d7405f804e010400280cd00523894018827d0556167c2c786d300860204687834d0052021c2d0859f0a7e0e94717838d057a359c02f8def04b225741868b808103009c0208005019a00a47128223115205d2013c005004e159c152847302664da2020c005019a02041cf8041103e2202020c0870b3e14e42c782ab0081020600280cd0052010c111859f0b1e02ec13e808705561b4c04080b7057a356c29f88a900be33fc06c8de28177001406680290086088c2cf858f04fa021c15580810da6150c05b80cf115202ea067c53f19de033c0838d3f00be35bc06cc2591c1a2e5a067c95d0612263205bc53f0ace02dc238813909c903360138dac810300142cf858f05561b4c04040b780fe17fa040c0870a7203640dd40058ace001423940418da6036457140058062115c002878d010202dc1cf8041012a34ea05bc78d067a14e40dd8e251ae600d47094081806200143c680870a7213e402080d9006200143c684f9008214e401384630006021c2d0859f0dbe3fe440b8cc719861dec9158c8100f70d341d24041873e025403d40058062009c2cf85390b1e1b4c0438005000613e46628cb700f6167c2c786d30a72000c6628095073e02c405b8141131900162cf858f0da614e45718031000a115c0b7804100f6167c2c780310da6009c56a8087012a02dc066839e8083392469d83930c1a125c04a8287073e0a6401440058b3e163c3698005008205bc04082971a75010629c8ae2800b167c2c786d30a7213e40408005008102060b7829700f7344c2a18d2e808314e406c4031868a00f47878031008210140678345030a1324044808100f6109a27ccd8303ba34ea264c0870ace0d1423784c9027e478a264c405030a00c402080cf084f1a446d343458ace11ca179c2130a5a083a0ddd2091195033e29c8d731a4a0e7c712834b03ba2a32020c567008211ca066c141063101062b3846f028223f2018c567008200c415287ad08e500c6043856727b2159c2378135004e010c06680cf0052088c454926727da00c4933818502ea499c29c837b0d5e1a441798e2b1afe05bc1a28c208063167c2c786d30a7235cc1cf8030830b167c2c786d30a7235f472e8e45069616320bac2bd1acd00c6712834b1875009e01387790a5216742c7817509920c5430c8031005218f43a641758ef212dc0138529062a2c1444040cb805200c6141827d1a49009e06584050b3a163c01384c902ea0a8401487790a4e122c29c8d171b3a36bc6b480990061032e04387790a4e14a422b85670702032c2394175810e1de429385290ace05d40dd847282eb1de429480870a4e08640d582150b3a163c01384c9054e196c2458175102a1c6a0bacd731c263894692834b03ba05d207ac08707020862013c2230a7e159c3948027010211ca013c29f00520aac04387790a4e14a424584570a7214fc10c931f0196369c6ce8d6919e2183401384270eee1efc07a40cb8432367411185390a7e00f40c28da31ad2181c06584f910fa0a9445480291b220af46a044f99b3a122c2ce858f0992345c150802903ba1e02065c0cb09f11de62b3846e8e87001450f8003136919d600d89f889f3345c14685fd1b21032e065887d0e8600a430c827d12963642065c4f9019619d227cc4f90e8721f43db8da68ceb2c04014465f8a1a14644a04507851a1f3226dc50709b518de3e6827d1e190f1e1e38f108bbb141c78b457f9a4a0a2468d455d86ca0b6a2a2c02904fa3852121c243100d141e146827d1e150a0634a868905021512275c4bf0e32197c33086cf1d890a061409018897f1b4425f944688a311fc9b6863709d213ac228867889f3369c14a8d8489eb22343f042c58f620b1441144e59b3a35a42a18dae89a73edc1408f94890321cc04544139f2a0a547f643ff87fe0a1414a900687ff4184140902687df0d646d040cb8502361204ed369019612fc04e80a10d9e197a1e3c27d1e390aee00d8a84847b0014610423b847608f400582ba858b06d400493a6815f02bc15641e988f613d41e980e10ef207a4932856109a5006e001801b147a2a4c16283c7150e144c33884f8878f006c1628003152628f41e38937272e0f5c79b43c7858a000c1e387a30f1e000c16283c70f46225c3a98a88878f006c0018a93147a15749c0943901ae2efc54542c580062a4400186df151d006e00183c71502006c4d382c5151e15ec1f784810bb90fbe28685190a26140454483ef126d006e001801b003e2a421f7ca8722762a2a00dc00300362a4a13ac7c30f961e1c8ab89f30afe175200dc00307de24dc1008199078e2a040b58db10fca1f9c3c4915704ea2a2c6fc801b0a022a246ba923701ae2a3433a86f9150d0fbe00183c715020b1454785191526243c4888db10e9216ac2d785790fca2a2c5448a870e1e1bac8e242c580061b7c54842758332000c1008dc3058a2a3c13a8a86803719bc1ff877d00062a0485187e722ae1b040b58501063e48dc5448a8d0df2006c543857f10190f1e0018a93082645941e383ef126e0c343a181a50ba20ffc1bd82190ce20f5428384e50a2e2a1c89383191c1d13969f593f109ca38cc2b84507952619c4545867d1259104e1e383ff07de141c1bd8218878f000c54983ff22661df400183c707de24dc18691170825)) (q (ReplayFast.packedGroup 6 0x26c57a8065173210945bc8779082a081c1f44425810e0fac21285850b62067446a87a3214a17645c985550aae15e42558b8f1c9e2e4220ac087173215fc4ea8a5b0a7a026c57a81c500ca188c5bc8779085636e41f4866922f22e5c2bc8b9326122d9c5c78433085a05e420a88348aff021c29e806501362bd49c28b988a7b021c29e80030dbe2e5a18cc5050cde021c18c82fd0cfa41fa29ec6df14cd141e7e789591eb90c4e0438815157d0946043831280bf021c02f41ff86ca07fc12844f5810e21e2279c30d07aa19c420188750eda16044014451810e295c0018b78845b021c55b806d0e25039e073822d08a213d2275c087268a143428986f68927021c41c4429810e1b92205c087042a136a1f9c4a308523c7a0cac08703290ee604383f284ab095435343ad881613a21b5c36b0696481a1bfcf33051e3c8a1acc81f0a1d01de2988076868b0d142bf8ebc868b0a141478eaa82c3141c29e40c58b1a3af203bc359001b003414b8866801b41f41468f2a8003021c00f80770caa1ddc367800d00020582006c777001a03120b0c0c50eed003600f8077097a4c240068077096e1b7c00f877702c20e041a2837f04321dca1a2c67b0ff620e4279813709a5058625e84b7070211dc23780390c7e02fc6804001800214fc0b084ea862732ac0368ab48523000c0368cbc82c300040ad816106a901de157821d0eee01dc3c740c586260ab200fc6df05221ddc06282ad003e34f40a18492803f031415686e10522007c3bb83b307722af42898501156a2ae48aa8127218503163708777018a1b1c1d840c5a3120a44370801f02d61ddc32a86cf096e12f40628b150eb213cc27587890cf61fec7118838818b1b8425784b70d9e0a4400f816b0eee170c09b83b307720eb455e80c51572140426940c5818a4b9c2b385de8523007c37087770b861e0436785fd05220d14435888485230a441564781855e17f63708780803f1b843bb801f0bfa007c36f86e10eee0ab415784b709e6006c611851912d1007e36f86e10eee007c15682af096e13cc00d8c230a2614043b98c1b183e047c861401f8eee1edc090813726321b843bb84b7003e134a3dbc6e10eee124c0958143003e34f23c7d3190eed1e260b0815b1ed9007e00f801b0a2614049c48c1a8f0317f43bb477994b62e6410f8b788eef196c10e8087018e0c6415747698576006c0368c228e9b000c564473f80861f7238ec34d042108ee1a6823a8def000c56146af8dbe251a148cb150eb21fda0e6c8ab039a0a4234ec21509bd0dfe1bf85fc8cb3021c189463fa7da1bba31ec151268518de3318d748c63084c03e82188c1b40f424b904285230a4455f45f38be617b42e9848c8c0f25849e58402852b3df414a8f6a84ab095409e91fc8bbb449c2ce8dca87b30f7c38e800300da0f6442745b7865600822d9cfa9051e3e7a214c2970851169e1468e708b1b0a3c14b8e6c8b070a148254507851e0a147ba44f98a0e13e22bfc27d1d6514f67bb827d1ef913e627c908a8a0f0a3c13e906489f30a1482944e5a0960a0c78d43c7878e0a343f6409d8086186404e44db89b60a341418fae89b7510c77844d99a2e0a346c844d589aa3f2c1468efa89ab0a5c39f435186a24d02264c4db0bb91076808829508390ae615c8fb882eb4bbc586868302ea3e62263cf2b1e521a0c796426b8a1a09aa24ec6e10bf90ede1db8893190510a63418f20884f1bdc21382bb156210a424e8aac88532d9c2a88165085226aa24ec357084e2a9485287af0ede296438e918c88c7109c55283cd093a155c2318767227a4ed45594463884e118c552449d884e2a941e693110f5e1dbc231d43d14b10fa69ce858307d1109e3708ab085b3236c46b8ac31052075416c4405935a01b451041cf81361da403684048397073c0e5863e839f073c521417d82fa20ba211c97d0a1a1062202c245152d08ee1b2823a873f029c871432580d20c92032cb950006299200ec0b10b6e19642d98423093900361c08229001a007443d406380ca018c2b84393872640841a1901c87270d2419f908c86fb0df474f83431d290df619f83491d850d161828303050d013e85d804e836f088c11382ae80cf06dc03342938d3a0a3c1449026850f0a4c143894d068a262c49e85b1131e25cc9ce821f040f19a4103429386f62634040898f0dbe262c143829283cf0fac0f343458dbe2632143c28709aa24f2149d38512990a1e36f884a84ef141c31b4221807a22720ddc6c70f8d06162d3827680cf1154033417584c6095c753416f8a86233a083c25d1f15026e04d8b9481b3027c06940cf82764da2066c57f051a0a4c6dd40bb8f12136205bc84d000623d204ac7a3112d0206497892500061b844954077826e17f2018c00311b62b345fa8ac8800b00147df80050a72424c2cf848d006211b405b879b00ee0e040408e191c9602543498d35081a3952040c539000a424c025846d0102088486180b70446168429f80bb081a0a849ba802100b219f429e40bb81761a4434a8e4c817738543478e1c816f14e4849859d0b1e0df415284c68103367c6d186950d1e36441be8da68063001430d80870a72424c2b3863108ea14a4293879b208a0e0410c8d6919e2345c0ee8a67128e01bc4dc400580620d4c002405f972e000c53340418f9e0efa013c60d092e) (ReplayFast.packedGroup 6 0x1c6c5e140818db20a1c0018949128a020404d857b226624e438d82b48db30a1c41286d9074e006a36cc825050e000c4a288631286252436083cb214a1e8c89e86d9050e000c3364863850e000c4a489450aa202042bd8863128216bc4e0886490c70a1c00189490ea600c443187a3227a428c432c3751271218e14380031016251241fc9410ea6202c01847c78a0222643d191a28f1320fc3e685190f8d08e63c480031491003e2b682b7056608e400746dd9362000c36e43e19076430c1f047b795be000c3db486183ce20f2105c2af02660872043c08704150f6604383d88d3b021c34e4631810e18c23b4c0870ed109ae043826a8847021c21143b7810e0eda0e5c0870395073e04381ce8ca7021c3294405810e1012179c08705e519d60438674850f021c14340b7810e02da308c0870c21213e043884e8577021c15d4857810e25e23a3c0870e8d0ec604383b0837b021c0de461f810e187a20cc08708312136043897c905b021c41645ef810e17ba41fc087107d20d604388348efb021c3be454d810e153241dc08710750f8604383e087b7021c1ed4713810e1c4a2a3c0870a8d171604385c49097021c4cd4845810e2642392c0870e492106043891c907b021c48d4839810e215a417c08710e120a604388cc904b021c4824823810e2372410c08710811e5e0438796845f021c1174727810e1c9a38dc0870e351b2e04386ca839b021c0e640dd810e037240dc087203d205e0438d2885ab021c16a4815810e2ec23dac0870f6908560438214901f021c432480d810e2182403c0871729200e04388628fff021c4784213810e084a1c2c0870709083e043820e8ff7021c62f47f7810e31723f8c08719711fb60438cb08fbb021c60e47cf810e31523e6c08719691f1e04389848f8b021c55c47bf810e307a3dbc08719811e3e0438a1c8f13021c59f4781810e315a3bcc08719791dde0438cc68e9b021c62c472d810e330a37bc08719911bb60438cc48dcb021c65b46e1810e2db236ec08714351b560438a228d4f021c510467b810e280a32ac087144918fe0438aa48c47021c62245fd810e31f22f3c0871419177e0438abc8baf021c55b4589810e26b22c2c087157d16060438ac08aff021c6124555810e308a29ec08711f10fe604383f88a77021c52144fb810e2d0a27ac087165112ae0438b328913021c58d4487810e270a228c087184d10ce0438cca8857021c6434425810e321220ac6e900bd041e9778263020d102629c800509890fde1fb8f9b06963d5a1fbc349068e3da21f4c0870db90f7e0438ac100da332a1eec087234d0f5e0448030879311dc01843ad810e0f7c1fb86028683021c555800318fd0b0e36d86d90aae49c2158c4fb215d079e0f3858901750a463e2803083c707142d8912b03c615642b092550bad02ee07081e712d617242c2872d0abe02ea026c2b100990946043881b0ffd081e04382911571034606884de83031bac0bdc44500bd029617b805e806300c420a80a481cf45cc8d1409387922082018c4f500621b7c1f440318126029401886ec812702940188003154e439c0528093000600c45538251040e20f427a857b0356209485285d9214213c42758ac70b5624fc8b1817b0fea060407386d484a31404484913f2345024e0528031000626bc1c086ec806313d436f808704a2029400182bb09ea024c01885c126122d9c85d804924460ecc1774093858602940018093226607549fc8a9901ae0b661c1805e8587021c052800307d2094415d84f50d8e024c4d784870586236c8998a990d720f4415a8341061a143416c42c3814a0fa427a800307ae0f7440789e9158d094604380a500060e044d7825111b60eb49c283e884a313d436f80a500060e044d7809322662a6427a83e9091205345634031810e02940018ac70ce200c210cc40311fe21d2049c3ad010e02940018093154e0fa410c88db042623543d18381112e0aec56183b305de13d210cc087014a0fa410c820109e6235a10cc087014a000c0498aa705f60fa44d7821912022a648b280ed0585024e0528093000609445654093875a021c1098219014a1b0400183a91596102454c80930612017a204c0a500060fa416187f51586439c44b43ad814a000c36f8aca84a3021c3608251040a083446d884511ad0946052800307d209442a88965158d094605283870dd907262b3859d1b3e38cc1d68e14814b021c65686df010e32bc12888db07d22ad4372903118f61b1c04383e904a2236c55a903118f616c447091b911aa28643d185db214a13c420483e109d632a423f81c9014a4a742fc419387aa064a20ac00315990fa6043874d19550b0e001820715920fa43d182c315990fa60018ac90926000c1bd88248587000c89e88991212035c8b28aa6840f021c441409b810e0862032c62f0a2e4d9202fc53d010e019404d800314d2017c2f382c31266385c3c587a314be42949cd82068587021c02f85e70a7a026c0018a6900ca188c9c288d50ce2268c3d18bf5112e202c29d8a6280bf017c22880870136000c534853d00ca36c43f39157214a202c44b83e880bf021c16180870136000c1bd8a690a7a019489991650432035c09580ed023e29840bb8a5f0c620ab415b87eb0cb6017a161c37505850fa652f820794ba1d4c531409b810e15fc4ea8a5b0a7a)))) (q (q (q (ReplayFast.packedGroup 6 0x233c2de811995c2232c077c5ab01dd02ee2e085c3016e233c2de85ab042602ec57088cb01df176c3d486eb0606376433486d1098e050c1f940bb8b821dec2de85ab00061cb42ed87a30b820dec3bb91d30e9902de05b81431e5e3b94368854306f23efc79240b78b82170c36882b72126065a032c32306520fe2026c0650006215c02686f7062620f405b8435006102de0328003009a1bdc189883d10ae02dc9cb92d0816f0194001804d0dee0c4c41e885723721b5405b87f7033a07142ab85730b92046437640b780ca000c0268313107a494442b404d80ca000c05d86e5009a210405b84e1010102de02688410cfa019400180bb0dca13dc42b866f02ce14b47f781e7041220f2026c1670a42019400180bb0dca215c338804d218248542c88dc70f22049496484c3010101360b38521017602dc0269115217a16442ce85a30b4a121433c91271d82015c2e58b5f0d0e107c0d08021039a0c8c0af83a0809b019400181670a42112c05d86e50b9a215c05b85cb1bfe14e42dc8667009a0494040858b107a03bc35440bb82ce173405b85bb0a4e184c05d883d02d24d8c86181ed03e2130429f8723085e4ee20b4c1690102059c29388570632210205dc85700ca07140c688410cde02ea0c6c1e102ce149c3098169041e215c032800326c619a410f837b0fed05a60b385270c26086c42093632186049495a416790ae019400180b7040a21040b38dc30a4a20f40c6842503ca16ec23f93130daa0fac94281690e621bb43f482e106bd05a60b485b5250a110c39580ad0ec90796102884102ce370c41e80650006079436a820d250a1cc43f480310afa215c6d887f706ea080c2bf420d840a21040b38dc3107a0fac42b41e5840a21040b3852500ca079442b80030dca20bc10680310a1219c47f7820d111a10ec7f2418d840a21040b38dc3107a215c0328003075e18842bf83750fed059e0408031045601940018857227a429c2128db10fee235441e8b0906ea459436a857f01ae059c6b5870d0e3e063402f422b8102215c33880310a2e08aa102c03109fa215c337806500060814040821b0dca340c3c3822b8f8605ea10dc8570cde4ba44304205859a064e317805e8233393c42040658b0a215c10d8aa100ca1d9c24840db8cde079a032c065227a2354853883d22662ac2032c5850232215c0328aa101b620f4100820501022b9c3a488411b62244448785190fca15e42d585af0e1e1bac11540db90ae0194550811901b60834200808081b7019455088570b0a2b9c37893b280cb04640328081041a2b9c0c980310a2604640328081041a2b9c42b8201107a064c01893972609019602f81930062019428b858510ae0464102883d00e6036a032c0ff032600c442b858515ce08542bc939b0a2a1e8c3d387af227a1f5c388805f247a035c8b28ab112420f2c36b855f00c9064e2c28857032620f4137885d010109be0c9883d023206742c280b7041a2b9c1378ae30df2393c56a81e9108109be08c820d15ce064c41e88570c6a16120c9c119040a2b9c1008081033a215c2c28193224e1d2442041938232081457382010102215c2c2853903262b8a08cc1191542086e2c282fb0b0a09bc42b411982321a7410d82090102161417c858510ae0f548b280d703aa0fc4338840310ea1d9c35d874105ca0e8a34ec21b1372084c04d916501da210406b8ae70f8e215a10dcab10b0a215c490821a823320f42c2811910ad13fe1a1900c89eb3c74841849720e913062b891270c4911c62888505159d107651f800309e90a56332824f80062682068c2b700de031c09a82af013e21fc0688fed1f8e1a447f540d1855e0adc04f806f018e21fc0688fcb02b31a547f940d18d1e1a4c7e4406f856e0abc037886d013e2194377406f856e01bc157809f008a034c25a82af056e1e4c0e3406f80de0344214406f80de0bfc02f406f80de352c20e806905121c1415b84c102b20a5412785430e85056616a931f25ca05641ba92b30829093e03480d1032a0adc1aa832900be137c37480750272093c238803080df352c20e8289055e0adc04f8081100a1d6414a83810a861d0c037805e8983083426f42a383aa1a72068c2af056e027c0dd80d100620a8c254c28908ba13fa151d1890545034615782b7013e06ec06880452312034a068c06909ae12a423b80d1056d12a615b8705098212a429385291af21a72260c2af0b861302432c13109bd0a266e9828f1ba60a24811428588be116476482851d59218e2d691b4907f41cc22e907a906b03fc18a4639813e18e2414c1430a6d209637a80031051208e23980308f6320d438984f70ef31de40018ada8ec32c040004759860a0202121c59705aa090a332c405090d132e2e991888547011426582a28c7306ec21445938b2618e42e986648e371b4406646e18b861b660dd86d28d73026c26a44bf86160c343704145828a0e5c040435986b21dca151c0d9055d028615180d3097e511c58a87590d9e0282241c48320ed1abe0cf87608cdb167c1f644c18f62130232ec45d006103361568d1d019a1e721e8c2b70cba0ab2188c1910af60c42143c44b0061020614380030d5e0a1c0018947050e000c4a489450102208c33688d517ea1e8c4a18897107d0206143800301020f441bd893887a30a1c00189490d720f4414380031292) (ReplayFast.packedGroup 6 0x28401a86591ff202fc05740d3814200d432c8ff90032102c05fc5e109b502be05080350cb23fe439d80cb001a1864330871900320204089944103da1b7c20540a1801a00d432c82b30142028c36c40a1806a0064040865902260e5c2f093e501ea1f6201ac01926d200640408659024a11e416a8035096e027400285450a2e00c201ac01901020c1400686d30cb2049427c8479067a02840188753015e120c01a835302c102be02182230c3605c476085d28143049432c80190102028425a851702cd02860928659068a120c22e853480df00649b4402b809617e431e401980de02840158139026202bc36184bd081a011430b8707063a15ac2268019001a164c3fe40af814200ac0988659027202bc13e8477006201bc05f80d301b2116c580905e81b32c0482e40d3826209f428140bf826209f409c8477006202fc22c845f16023ab205fc13102722c0475740af88ee00c405780bf107e3ae205fc45908be3ada057c477017e00c2015c65900560034066806e805701bc30c87db00de034c32c80d90a523fe439780ef04ee0f1c3a586050ab6011c297802b0eea1f44057833d0d6503be03786590a523fe439d80050c32198431d83170142012c0c684690fb2154420382f281b301bc069861902d1034e018819301a502fe83d80bf1d75034e32c83c7001a034c1628659078e01bc00682d501b20a3469a879c81b301bc32c800d1c321e72069c06f0cb23fe41e340bf88b641d2043c6190fb501be32c806f00fb0464159406f80de196405f82af001a42ec03e8086817f02fc037c00d00de027c36c406f8cb202840c2806f0412021e1fc80870c0501be32c82af00860284069813900de0362050c659014203bc2874185801a42ea037c06f1c6a1ec2077c0a1032e061432c80ee830b06140508197017f02fc37041858142196428740a1832e061405081b50001028605081970cb2034c02187728143065c32c8009017e02840dac81f032f196426a8659001a065c26d84d90f39067603686cb0991065e32c835c831b12cc9a14185813e06d20b8c4b51d9905a6110823e81bb174406e8251030a04ce2b486ac824b00343a88b010da5048638087ec823300343a886d2818b3efc18d40ad8446089c00040778a0a144423880030fd9003632c86d10b82170c0569093001a048406280310232116403b411989460a343aa40c58b86003405685c121261b4406281190b2216f409084d5024a033a090c6d10b86003405685c12126031408c8dad0262143a062c4f108ee00c40628dad050a14d2062c07708b603142c685a680ef01dc146829720ed046636885c10b8602b400685bd01020464018936909e2424c18a86b908ee0e043d641198a2a142c38940ad8da200342de85c3015a02ce04087890a22000c32f8712815b02cc00685bd0b86164405682b7036e0abc38b87f9023e04c404f802110da0114144845b0062033e6e587b0816702cc36884de81671b4400685bd0b86164418a80ad89e21ec403792151b9638d4090827a80df00c427585090e25003603780ad001a1b4405982b710520c52059c00d0166033c0a18314819f003405986d100de033c14b805f023208ec7478ff304ba3ea208cc5c30b8201bc368829721261fbc7fd8fe91eca05c47eb40cf82820c52059c06f015a1b442e085c32126033c05984d4819f0a3414b908b20ee3df40ee834b10be0aec1a690688167170c2de806f019e000c059822d0379033e03786d1051a0a5c84585c106a241a41a180b786a60aea006c6d100de02b432c800c80df170c03793690da202dc099813501b102de36885c300de02dc9b480cf01b204dc08c40cf8da2170c9b485c10272033c28780cf241e00c46d684a910d902de2e1806f26d202dc36880d90272143c077cdad09bd03661498dad08cd02de2e185c10da24da4099813b08ee4da409d9093008a03641ff406f831a12740c682eb00de16f42e085c30b56164405b88cb0bae177c91b864d0f4a1ea43c186eb0942127c34c847b006219a490b87c4816f063417580ef0b7a17042e185c50c9a233c2e085c30b5615cc0b486d102ca02dc33590930a6d063603785bd0b82170c36882b721260dfc03b82f11e3e1714326822d0832175c467854312b505a60369237218a1f243d284190b0e1e0c47b40779e320a3c793406f8b8601bc9b485bd02d2020418086d10d723c7c78d85ab0b22163c03b85c525c23bc406b82151c62066426e416980de0c5205dc4770cb901be2e180bb00de04dc09d86d10233104c6d6818280df02ec368800300de0c0c2e18dad0232059e2c18d6080df01bc1d982ba823304e428740bb8b7a170c18180bb0b8a03be0b386d11e3e050c79540bb8b82170c08c80ef119e02ec32681678da23bea08cc0030b82170c2ca811902ce4fe406b80ed02d2233c5678bd515ad05a618180030c9a05a44098ad882d3000c91b87a90dd61bd46ec41678006046418185c30b2a3bdc77886d1025e3bec0fd864d0786039c36e40efa46e1e8c07780030b82170c36883b30a6e0aec84983530cd503be00185c301de10642e18336823302ec91b87a70e3e15cc05b81650b82170c100818701de1b740d88a9b04620ea455440bb816e05942de85c10b86233c08c80030e5a01b44ad877a816f16f42e080b70176059c001806d0e59059e2e085c3016e)) (q (ReplayFast.packedGroup 6 0xc1ef866928561f94375804d000a1fd43e681a50bba00c4135817a801f000c044800f00de085404084e1045a133441d80df07be138c38481fd013a0bbc026409d8112003c03782150ce6020417e84cd01be19f403683b711fa22d2037c00f099a0204412867d05fa23f47e6400f801e01b4001806f101e203428086730112133403e867d108a02740188429000a028420c8177063e153c0fc8e5f112e134435f86bd05be1e8c325878721fe158422486f30ec60dec001866524be0ef2050c00500da14a41c780c71e5a1d4c21081dd1b521dea04ec00f00de01b44228003101e203428085b10ce602241da8447260e0ac413a94250f461adc35a8787227a361c6d2847d058e0b7c34d862d0f661ef421480050c9d003e044807d013a003c89980a10c3d003e03e809d06f6069404480030ffe19cc266804d000a19f4050861f22ca0fc40ea86110d8e03a408f812b025a46c41d18331065e1c0c0078ec109261c9c83f40a1811201f404e838706ea17ba04ec003011213ec06d8432812b000c1168418812300c4296808080c7018c126407d81120244036807d00060f7c6d8867107ce1f8c3f28b610e1e1d1437588070e4e073ca2d838305c6101406b826703320f74100808111fa0dbc103809507c2430c2228030812b0204001822d0f12159434c811b0062013432480691c7600e4157409180fa024442688451b621f9c8ab8095112e106204ac003109a36c43f3915716ca121c3ef80810b621754018880309161be48528652812301f4048925109160f940e28003086614f42d891790f760a2c75a8653010200c437c86548123000c92884330fe22c2c8a4889680fb000c3fd80891096213c03e841d0f9e021e46a809480fb000c425884f083a01bc3c08087009a00143fa90c30102035c28c807c81131b7c0264087810e107400187fb0062013421a86df1095021e001804d0dbe213a041c527006101f6001826907d61fea037c5010ce603840f140398096186c8498ffd05da1e6a01ac005083500a6089801b8292020200ccfc106863f3a006c03f001a006430d90931ffa15442074019801a006c00c80788037003401f800500360224230808911f9006e00691bb003317043c2400d807e00140068019005200d4766843d04fe17a42f585ed030e00e49f68187041638d413686011eda0aec00d8643047a1f743df883909ee19cc7c24039807201f45f2806e80fb21fc09e82b680df05ac03782b7023a0e140e381a10bba19da037c05f0416049c13c873321761644067825480730204949821d00de026c1fb82bb003602cc01c406f979e17342de8757217619b201ac00d003201bc10585c100521b4c85d8599006901be014915f05962d9a01ccbfb0fb900d62e08539179e458416083ec80530064006803f000a00a421f91bb0dc61b1c01f843f0bd60e540488279041500a600c800d007e11ac014858f05aa00141ba848101a20b542b8887309022164105812707ea49f401a81a8805311ac16a8019001a00fc00280291d9a17ac36990bb0b3e0dd42b888730902082c0688279027a049c00b83f5035100d60af8354805300648bf86c70b4610e4218853908d611b416a800d007e00a410582270d4a174c274867d06ea1e843154029807e120200cc00d007e001432b807928963ff429c846d08d6006416a848106ea017c36f8029044a20841b0850d04a900a603f8b67069e10e416a8539000a17fc2bb90d501061b3c93e839f01ca0ab442c90f70be90066a25846b08da00fc00286571ffa01e40b5853922c20e1400c849b00521b3c10b93b70f621a5c95681bd1b4100660b58019070900a600286510b9a1b3c30a40198032435410b81a0803317342cb85990b36173c5cf83ee801b00fc30d8ffd21260bb44584005800a196403e86df001a001432c803500321b4c85d863900520dec1d681990f2e1bfa014c6df001a001436986390032196404d850e800b00d404386590e362c0401a803900321964006806f000212dc25e84af048602740028029006209f42d0859f1c26385422c8852806b1b7c0508035003202bc3b09368815f02bc3638035003219640068705055e1cf405f8647054616a205fc0350cb20abc39e8705015e00343638272815f00d432c84d7014200d400c873500024da2050c0350cb2003406682b680d71b3c4374035806a00640408659060a02bc159872f0d9e02fc050806b0226037427280c503e6141408783a309920d041c58f0880d702fc01a8659015e0acc065806b094e35e426d83b10bc20e0431840a1817e00d432c80af05661b3c03580cb00320204182847f21ca35e41d880c50a3a0e0405040c5822607b406e40bf815e196401a806b0032102c05f851d08fe031205fc40b017e020407c8112815f003406980af01b21b4a057c0d30032020401a865901de178405740ef8fd6044a06ece87021a043c77840d980d600d432c886f03761784051814481a701ac01a80190cb2003406980d90da61ae442d886f0dfa0664262846924a5036606985d100320204182806b006a196400686cf0fd6044c1cb80dd094e07bc2d488550f2a3492069c0350cb2006410a81450fd61352057c7eb0289028604d84da80d702bc05080350cb23fe439d80cb001a186433087190c761b3c3f0801901a6075406c853100d615341e7819c81b3) (ReplayFast.packedGroup 6 0x3f3c30280691f82006495186a3008101a600a82b31f5e01a41a688b10bda01345e790bb023217ec95b92c906da206a034c34d0006068c1c583631f85005601e8849160a3f2c26a8ef1009a01a405b834d08221e6c16785071f8a047c00a40b780063f2c0268bcf044636446c98fc100320e247e180b70da60fb4174801107f20fd40d286ae816f01342e185c121263f1424b88cf001e02dc28340699f9e3f2c0268069217604642d585bd0b82424c7e284970e26233c283854306a20d4c0df8895003219d20a5c0ab1f82052c1b383691f860e2400190a90367003c2a341afa17601320a5c2d1174a2e240e88145103e105a055c3650e3a0b440e8408f844a0aac0a2805905b600f444388510bf2168c36380ab0042058c045808f029603646a3416182c2000c951800326a62e940d7868b1f7906be1c68002833b0c3c1ce800282c303bc7d88fc102c20af479c4161a63a0afc7ec40ef81de08d49e740ef8006058407788df1fa1058602f8fc11d12051412f82711f2103be1c380ef0712365c6ca90f281df003c1fe40b19fbe3e4c1308fc2815f0d941b3836924a6469405888910b4236541d080ae81631ed46cb80af8712000a056c0ef001a00c2036c0830bc5000e05880890c3e000c02f80751016144c31787a70fae1c7c23287708007022430f8003068214040ce400382c2000c3658287036602b40d7816105f6022430f81b50112058403680af034a17442b841b58b3a0724274851901d906ce0b082fb011202c430f83d3062106be278819d8112187c05891a30f5e1dbc0b082fb0e42100a0bcc47f01fd02c60bc80b081bb0374984417981120584036837b015d059600280c702390586007863e829b0394357411781ca0082059c0cf0ae101b630f81b3009a187c001819d155a02cc058814d00d902ce30f8003033a2ab42d6857302f2045c0b481990236000c0ce8aad0c3e42943d78357036a02cc1b58426823706040e141178c3e000c0ce8aad022e05940d780b10236031c0b041b5821e2f3c0db416182c2108408f41af8ae606ba0bcc0ad248a01b208dc003033a2ab405981b50702059430f85730efa017c96687a30f4a1e64865900106860d6a033c5c1033238442e885510a722d9c0db817922a6103c0e98bcf0d560e4c010811b03ea019a0cec04d0b820d5c0ce80b10aa21df45b383d922a606ec1dc840f072506ee0b4840f1fb506760ce861e836f43dc8b741b586ae0f620d9c00308c506c630384030aae1f520d4c0cd01dd068614384ec833b06745f6806c833b01342bd83c500060bec15a84030ed61db438f9157036242940b28b6715c9065e143803081ff0a1c274408d81fe02320cac0ff10ed03ee07f80fa811703fc045418d81fe14c207bc0ff01ed014e07f8052831703fc10a418581fe23f204dc0ff0135053e07f820e8103053c0404147828e02020a5c14b0101036606c808081a7034c0404085810a020203fc07f010106061eb8080818f031c040417b8a5602020bbc51f010105c629280808247048c040412d825a020209cc1390101050e0a18080826f04dc040412f825e020209dc13b010104ae0958080827b04f404041298252020209fc13f010105060a08080826b04d4040416d84120202074c0e9010103ae075808081db03b404040e581ca020205ec0bd0101030e061808082d308040404127824e0202033c1bf00cd059e2b58624820f01a408341618ae6218a0a4c35909b504c608784ca824b00142f9411f800a1f4a08ec10f06e1046e002856c823300141774117800a0652089c0050ca1043e002865a821b001432b408d88ae023207dc4570a6503e622b843a81eb115c22040f188ae10f2018c475006103be237803081c3146c01840df88da00c206ec42d0061036e217803081b314a401840d38a4600c2042c08500610346234803080ff01fc01840cf889e00c2066c44d0061032e3e780031535031633d8003135102fe1278486816717f40018aa88163179c00189aa815f20c431140ad921612aa050c78f000626ca04ac7f100062b5a03ec8270ca901c641987fa80db25fc215401d815a06ca007c04d000601b400e80710912028404a800300da00740388803001e08e403e837b000a1b1c371853926122d9c160804905de190421f409580da00743bd804d000a0254001806d003a01c424482ef01430ebc2554095800601b400e8071091205b404484fb0ae6003c11c807d012a13bc43180310842112c1bd8473064a0a5204ec7a3227a429c422406f800a1232036c06d06f601f2036c089000601b421983eb0d4e064490f87310fd201f48c9855704060dd42aa406d800601c403691b90dce1142036c06d00061954026800511aa1e8c3ef889701021fd436e406d801e02243bc85b10f6e0fac036921f0ab24e5c2ec406d81f61cc43d187e9104a0b0a00ec08900de000c026800507d2003c036877900fa01c43b485ef226645941f881d50d8e062c8d8809b01ae03c419780210a921cb40b6801d0cb6027200ec08105fa003c3bc80030f9a02cc058801d022e00c4385844b07c647742108472813b0014363818b004211fc2e187290f7223f415b407186ea01f2037c00307be0134002800f00da1de403e80ed0fea45943e6861f00de01c40188671214e09ac0c087e480df01b403e800f0ef203b48b283b70c3e))) (q (q (ReplayFast.packedGroup 6 0x3c4164025801e0092059c00f0d9502c600787c48157003c57040a3801e26da04cc00f11950236007858880df003c2c0404f801e2ba200fc00f0a75004e04d800c800300040878013001e023402f82bb0002170c0878005018e0c2c037804f035a1e6c00f829b0b8e0d2427f408d8002043c009800f0576023400280c7001e0aec00086df021e05ac092811900de0cd40d6837b0f36026c1fb408d8002043c0378f6d0f3606b2009c069023900060008013023209c43cd811e8027003c009810f0576026402f808d01ba01bc2cc859f02d604942e180051eda0adc1648187019218740c4837b006a1c543a3408d801e026406e82bb00de0004009800505360a6408f8f6d01b60344046409980be01bc2cc859f021e000400980050c5e02640638177023e1e6c15b8141133a19f404fc82516190266007805f057601cc185808f05323db41be81bf00a5007604d803c8003003c2e1810f000201a43dc801d00260014120879b0782031c15282bb00be18bc185808fa10e0d0c833401d82320072046c18924a5007600180e101b2004c087806f00d21b1400782bb0b86043c00087b9000a017c120879b061617a41e08677054a0e9c392888f20a1004e0b5812502320ce40af85c3021e01bc2cc833502062f3c36f800500260364070857101a203340b3837b023e04c404d861d054a105a009c5c3021e013c8b0816b024a046419c815f0016040c5e786df000a004c00e80f5023e03ec06340138016005c009800f05760014047861b00be047c063808d00e618bc76a834b1cfd023e03786c5023209e400f40799ede3e1c1a3902c80ef19f40e3406d82da178c2c880ed09d215bc400406b830a0052034c59123d1010e0cd80b2807717a41b94037830a0bf401d8043021200dc75f86851d7a2c0416b8eaa808700ec021868d0d0a1a247a2806b1ea1010e01d8f530d2a1a3c7a3806b1ea900de01d84f10a2e0684288810b008606147e681c7210a2c040349079103e4064140803704ae02d481b4069897a01da021c10b007613c43448069008501ae41a82a880d32c040c282d72099010e0c281c6807700ec085810500861a240c28f1c8087041408581851e4100ee01d8edd022206147a3403b8d121a340c28f4480672d9c07c402f89661eaa016c00f0bbd009e122884a801b00bc02f802d001a009c7db8feb23fa18bc19081a91fde43b416b8f3a805f00ec016c03d004e3e547f58609001a134c7db819300d2087477b8617013200bc035804304661ce424c802d1d9a49cc03c800700123d8474593c100663cec0cb80f6805b003401384d3043a3bdc7ca8feb0c1200bc11987370ebe0efc01682290fa201342a080271f2a3fac3048113015a3fc406686b10d3e154a035c069004e003410e8feb0326000425c806a80d33fac0c9800d004e01a400084bb00d701b42144069801a009c26982a91fda3fac3418fef111a01140c98ecd0cce19f421482870159010e0138f9506923fc2013c00d1f6e00f4013800503060a0c3c68ef7007612f473040279fd600f402f82a71fda0a9477b800d1f6e010c7f2862f004d010e01e800d1f6e0a9c7f68633054a3bdc025861b0f3641141a68f6111163f4a01dcfeb1d1602ec7f2400d808601ac421800d053a00f2006c06b1f2a0034745805f04c63faa019c0d70202051a006c06b00860adc7f68ef71f2a00bc4218185024e3cec019873909324efc006804c806701ac7ca860f00863bdc0178843046600cc19e833f1ec23f4c01d8068801b122c00682f480d701ac14c803c80d7010c0028377092a3fb2021c0430079016600785d68087010c14d93150e7e104a021cf3b007a2c0414d879f08263fbc1c882dd1f49010600782ba807b005402f402d9f6e0e347e94019813e055a00ac015003200f4a2b802d0032074400a803d28ae237c00c8015007a515c055819c807b096c1298f96805b00640e880590156237c058803d005a4c740518b8921da247c8998629048e03cc09484e6807b02ac00c80b1005a48d40d9402d80060e240774019803200b401e881f0c3201040a487f30fb60512020c2a1033a0d9c1fd808f02c100f60168019007a105c3139455263a067414f8733028900f617f8014805b006400a80b9007a00b414785b304b63fca01ec015003202e402080b70f36010c7f98fd51fce0d0c25f83090d2615fc0c781351df2047c24b87dc805b005400c80b9008202dc1a9823705a6010c7d38fd5005a0a7c15c402d9fe6182c01e8ef9009a00b40ee885f1cee3f9c2a08ffd007203d436980df00d502e602080b7007a207c30c8f0f208a1f6c19e82d3054202e412d82b881733e847768f9d0d46055404c81dd071a0c9c3a7815309321d6c9e083070775006600a834d0e3a010401e80b71e1e006205bcfad04b63fda00cc34d002a0064108834d0f36010401e80431fe63be47f38497009a047c0348f63059e05ba034c15d1d41010e12d86911f5100661a68015008609042f4801900d20106020826503bd01a62f685e903fd01067d382591d19006600a80190aba0b4c1a584bf026a063c3498158803306fc73740159f92052c5d48f9f04ae3e3c7e7803d002a05247d78019103e18647878ef1208a0cf41a680991eba3f049518155005a077441b874f0932123c05c81730916150403c85068033095c7c780150292) (ReplayFast.packedGroup 6 0x4c0c5806a80030004008809480270194288830d0ba2027c0d280a70136004c0408001050e013c2b886710b4236446d5805d03ed029e1bd809f9096017c5e88767227a36c402740958102001c143882280d701ac02f4091811e13cc03f408f81120192045c37b00b1000600081948107000426740818002063203fc001012901ee00080ac80f30004065407780021ec2034c0010845019e000841880cb0004389406380024f7a030c00110410176000843680b70004467405980021b7202bc00102410156000805880a70334411404b883e012c0fb800b8b4a002a025c41f0d5d01263e0807c805f13d412c860c8003013402f802f000101161c3806680870e1c0e540038bf6000a01fc387016500f63648002807735d40014039a2ca000a019c6c7000500ae0ea8002800b0fc40014001800200140448381005500be0c28005805e00cc00280c7000e047a019c02f02f610a2017c02f021e0132017c04d00d20592008c0050099002e22980eb09d1001e003800b0122173406880df0036017c185818500221ba200cc3c307b244741e983cd0839005689980028017017c005800701be006c00a800b030a006c00380df160e002c068830b0021005e1c080408023004470c8dbb04c633e200ac1850dd1002e00a800701be002c00d805f25de041c3404015800e005429c80d301a200442e89321104a06cc1178e3e802b002c00380d901a202bc124803b04950046448902a8017001c06f801b0286105400d813902860adc00380d90072034c156812d01a2037c02f8b0722ce0294008804100160d9481588251c41002e36886cf103a044c1aa8e39037a14e406a800a80232c1c19e8211133a0df404782631b75002e099857103d616a2003c01b000e002c09c8143056e00bc02482c90031002e00d800b030a0b22005c0890329001e00b801b0016001c01782af043a04ec25a8156800f0044005801b000e011401f821d0c2e12cc07c8b6700be351c317803c8017002c00880890036005425884a500be18bc0198001085100ce16a83551b460e6200ac015007e001c00d805f0c5e00cc07c85e9007b09349774033811200445b3842880330adc30b80330079005600d801107ee010400d82d506ea017c3178015030a050400c853920564bba00cc015030a050401780f101ea05dc2f481b9049605d2005c0170022010c00580188087005c008801b00be09e431785f700f201041aa83750675006613c85eb0f56458c07a40178022006c0048017005e006405e821d015209b4053805f0c5e010c03c804080870b541aa837525ae0e6c19d85a90bda12c43d54019801200bc0c280188023006c02582c9030a014c021801b009200bc02584b5043a09b416481770282017c024802f096a0874008805300aa17a407a8057000219f44128b0d06ea1e8202bc539102a1b341cf405580be4344126809e8097014c0218049005e022400d80f10f5614e42f48195099e173c05e804b056d014e02484b10a9603c2025c14100be18bc03192ee8087012401781af0036012401780890086065425a821d044e09e433f85eb0c8a03d429c80fb22f6056c0ed80210e46394a00cc01b05920062021c049005e006c02184b502761eac2f282ae80870124017801b043a089c13c85eb0be217dc01a804c805f185c0174019856e0abc0228018807b1eac02283d0807304e40a182b70c2e0f42014c2130019006e3cd801b0072013200ec2130029006e04483810c62006c01e8299003a0d341fc819c803b00f414c801d018e012c11180290cc6074c072937480530074111804b00460b54025861b0812088c822880922c600842b880f5019d008e008814c803b061401e83810135006e029801d0446012c0b1840905aa02dc01480210036008c111804b00420b5420488728047008c02140378c5e41ea014c1d9018209b40a882b2803b014c01b801b016e0b54204805f0046007401585bb05222fc40a781d522f616a42568029220603da015c09b00290076041801c8047017c025861b01ea145c0398023096600aa029c185003500de00d81850036014c06f804b011601540bc805f0616209433e803720fd006e02d80b70096186c00d84b301b203d4015d17f0099006e06380570056006a02bc0c7016e0b54025861b04460a9c14c802b108e0e9402b8147065201742dd85bf01ea033c318840927b5017642383a506520cb4111804b00ae0b5430d8409034e11549ed8847028e18c40b6881680b70b5402584090446018402d91030bf1016e05b802b00ba019409581630096031c16a840902a20acc02d811480cb031c04082a70532211c03d405d82c6186c025822301b212c409680f500ba05fc0e1406180be0184097812d0029018605b82d50096102411180650b2a075c2fc805d00c215c2032c02b016e0b5402584090446054402d807707462144195811700c901de063829904da045404086a10c6207cc07e405b81d203ac40b829900ed015e42893750b6d00ae02f802b027e050400a402b80560b54025822300fe17e402b805b21a901fe16a82230812012c05b802b0b7e01fc0a880b900ed01fe0bb917b08fe2d8c2fc402b818e02dc16a804b0c36102411180f501b201fc2fc802b017201dc5e390e5085102e60638223027a049c14c881726ea18da05bc6c70099003e007875c816b)) (q (ReplayFast.packedGroup 5 0x2007c02d0112003c05180590141003e02f802103c2003c02c80430f4623543db400f801e1de402b837b004d00b6008804d008e022400080d309e2001c984802100be00b402780ab0ce200ba016c021014a13c4016402f8c5e11143e187cb227a1dfc36d855f00a9007e018801e801300bc0044049803e012400440658362007a031c0e7003d0186049801e80bb2fb400f405b803e1f040044059801207a400f40578666002202ac575001101461738008809721d400f4037803e2044004402da676007a015cded003d00a66818008804b14340044023874e007a010c3d3003d00661e5801e80170f5400f4001803e000402a8037001603b40958089005201a4006400b80aa00240058137027a004402f8029099a14243178f291d963d340288025012e038a005c009011200ac004800b028e00a442683610096008c042400b809a00a4016800b0dbe2132005c011018602f400c819f06c200840058818805300240f0805f00aa1424317801f009a1b7c0148869211e0dec1914055809a0a1c03d403780be002400f8509061200da023c001003d01160238f0e8087225c004402d801200ae286800c80471424006401f80de002401586c1011200b42d78023003e0f6c021900e8047008c0468199001200ac044802d008a02c402a82870b9e143485387e722ae435491b809880ab00240158089005a16bc87385d4808b00242d7847b1ac900ae0048089005a00ac043801e80570114011808d02d200aa022c009011200b428685af004602343c5801f274a0dec427402b80560224011808d27f2005406b82d9109d008e00480230356022404d802d042614342bd92cf0f461e1c89e804500aa429c01c40558012008c04481ab042600b428685af274a213a022c00901ae03b42b180b08047013436f8023003e4e14016402380120224016850d0af64b3c3d1913d1b62429c00a884e803305c4036401381060032004c0550122008c026806100ba01640b48009002603a400c817d16cd0066011801301da015c044807700ba01640b480630032035c03c806500b648dc3d187411056017a009c02300c601e402e8059033205a404493f90076169402280130f4644f4851807e808b008c031807900ba01640cc816900760f14030804d0aa20114020406380ba022a009c06500b6018c91b85d509e2004a02ec07f011201942bd80308047008c047403185f619c41ea82188047019c1e9807f0de24532004c0090332008a009c0ff00ed0006044806b01360704035818b0136004c28c8011061a000402f81990ba20174039801b80be0f24018801b0ace033c1d5837b256501760c28eb88027) (q (ReplayFast.packedGroup 4 0x15ec00f40038002013c02e884a8003000c000805f007e001a001c003002a00e40008025008e03b4095812d104a19f400b907e8003000c00680050072005439380470002013c095812d001641b2006c04f00be0064360800905ee013c023804b00ca1bec03a80208007000c006805f00120644009400d909a002400180250086018404e40078012009417b80628007003c1098375014a003c0268011000200340039309006601040c380030036008c08683f7054e22c445f4003809a00440078001001a001c9848187008216541fb800300be0a6400e40238022003c0268041000e4c240c3816b0066006c086803d07ee00d4458805280371b4c0264017807202d406b8050800313c4000807680270bdc015400f8356002600480890146011c007802100920282007c009001e02fc02380890146202c3d1878700fa00a405080ed227a429c6d88039018900260078089009a004400b8009109a004c40587a30f0e01a442280290472000400393090ef606cc338802f00bd004e00b8009109a011c010823900b62112004c04702d2066401d801501da209433e8077002600440cc804702d2046c0c085d10702017c5c480a50036001c09781231d7e1ba481b8f21008a0974004401b8022011c0c0801b1d9d004e03b8012802f008c00b402181a6) (ReplayFast.packedGroup 0 0x11200240008003000a00dc03840058012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30062 : (runProg 6 (evenMask 217) (s30062,get4 s30062 0) p30062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h62 h64 h78 h84 h87 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have good : Claims4 f s30062 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4043 u62 62),(R Z7406 u116 116),(R u1 Z5 1)⟩,⟨Z808,Z4991,Z808,Z808⟩,⟨(R u30 Z1627 30),Z5588,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨Z2522,(R Z6430 u116 116),Z2522,Z2522⟩⟩,⟨⟨Z176,(R Z4274 u84 84),(R Z7676 u122 122),Z176⟩,⟨(R u30 Z1100 30),(R Z5115 u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u109 Z1924 109),Z5711,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6764 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z354,(R Z4644 u62 62),Z354,Z354⟩,⟨Z1215,(R (R Z5207 u84 84) u127 127),Z1215,Z1215⟩,⟨(R u56 Z2057 56),Z6005,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z3376,Z6934,Z3376,Z3376⟩⟩,⟨⟨Z505,(R Z4857 u62 62),Z505,Z505⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z5363 u84 84),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2300 45),Z6222,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3660,(R Z7246 u122 122),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4120 u127 127),(R Z7466 u122 122),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5016,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1731,Z5611,Z1731,Z1731⟩,⟨(R u49 Z2588 49),Z6482,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4472,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1128,(R (R Z5136 u62 62) u78 78),Z1128,Z1128⟩,⟨Z1967,(R Z5746 u127 127),Z1967,Z1967⟩,⟨(R u49 Z2898 49),Z6794,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z382,(R (R Z4730 u62 62) u127 127),Z382,Z382⟩,⟨Z1275,Z5242,Z1275,Z1275⟩,⟨Z2080,Z6050,Z2080,Z2080⟩,⟨Z3439,Z6979,Z3439,Z3439⟩⟩,⟨⟨(R u107 Z554 107),(R Z4904 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1515 u94 94),(R (R Z5388 u62 62) u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2324 109),(R Z6272 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3756,(R Z7309 u16 16),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4158 u78 78),Z7554,(R u65 Z66 65)⟩,⟨(R Z933 u84 84),(R Z5062 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1781,(R Z5646 u127 127),Z1781,Z1781⟩,⟨(R u113 Z2719 113),(R Z6624 u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z283,Z4514,Z283,Z283⟩,⟨(R u23 Z1153 23),(R (R Z5156 u78 78) u127 127),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1990,(R Z5773 u127 127),Z1990,Z1990⟩,⟨(R u45 Z3121 45),Z6833,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z398,(R Z4760 u78 78),Z398,Z398⟩,⟨(R u30 Z1313 30),Z5271,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2155,(R Z6106 u16 16),Z2155,Z2155⟩,⟨Z3536,Z7104,Z3536,Z3536⟩⟩,⟨⟨(R u92 Z608 92),Z4926,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R (R u30 Z1545 30) u62 62),Z5444,(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u109 Z2361 109),Z6318,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3823,(R Z7332 u16 16),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4213,Z7619,(R u65 Z127 65)⟩,⟨Z1002,(R (R Z5081 u78 78) u84 84),Z1002,Z1002⟩,⟨Z1858,(R Z5678 u62 62),Z1858,Z1858⟩,⟨(R Z2783 u120 120),Z6692,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u23 Z320 23),Z4554,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1169 23),(R Z5178 u78 78),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z2032,(R (R Z5852 u62 62) u127 127),Z2032,Z2032⟩,⟨(R u128 (R u124 Z3303 124) 128),Z6904,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4811 u62 62),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1385 u28 28),(R Z5317 u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2223 43),Z6156,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3603,(R Z7182 u16 16),Z3603,Z3603⟩⟩,⟨⟨Z724,Z4953,Z724,Z724⟩,⟨(R u23 Z1587 23),Z5468,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u128 Z2481 128),Z6372,(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3882,(R Z7373 u16 16),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4056,Z7419,(R u65 Z20 65)⟩,⟨Z812,(R Z5000 u62 62),Z812,Z812⟩,⟨(R u128 (R u92 Z1658 92) 128),Z5593,(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R u49 Z2526 49),Z6440,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z185,Z4330,Z7682,Z185⟩,⟨(R u30 Z1106 30),(R Z5119 u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1939,Z5719,Z1939,Z1939⟩,⟨(R u56 Z2846 56),(R Z6768 u16 16),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z360,(R Z4668 u62 62),Z360,Z360⟩,⟨(R u56 Z1219 56),Z5212,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2061 56),(R Z6012 u116 116),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z3392,Z6959,Z3392,Z3392⟩⟩,⟨⟨Z509,Z4862,Z509,Z509⟩,⟨(R u30 Z1467 30),(R Z5368 u84 84),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2311 45),(R Z6238 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3684,Z7287,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4128 u78 78) u84 84),(R Z7479 u116 116),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5030,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,(R Z5623 u62 62),Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R Z6514 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4476,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1137,(R Z5140 u78 78),Z1137,Z1137⟩,⟨Z1973,Z5755,Z1973,Z1973⟩,⟨(R u113 Z2937 113),Z6803,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z386,Z4740,Z386,Z386⟩,⟨Z1281,Z5248,Z1281,Z1281⟩,⟨Z2088,Z6060,Z2088,Z2088⟩,⟨Z3460,(R Z7022 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z559,(R Z4909 u78 78),Z559,Z559⟩,⟨(R u30 Z1521 30),(R (R Z5402 u84 84) u127 127),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u109 Z2328 109),(R Z6280 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3761,(R Z7316 u16 16),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4170 u78 78),Z7571,(R u65 Z70 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z5066 u78 78),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u43 Z1801 43),Z5655,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2734,(R Z6646 u122 122),Z2734,Z2734⟩⟩,⟨⟨Z292,Z4528,Z292,Z292⟩,⟨(R u23 Z1157 23),(R Z5160 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1994,(R Z5781 u62 62),Z1994,Z1994⟩,⟨(R u109 Z3150 109),Z6865,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z402,(R (R Z4767 u78 78) u127 127),Z402,Z402⟩,⟨(R u30 Z1325 30),(R Z5283 u62 62),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2178,Z6114,Z2178,Z2178⟩,⟨Z3543,Z7125,Z3543,Z3543⟩⟩,⟨⟨(R u45 Z627 45),(R Z4935 u62 62),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1575,Z5449,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6330 u116 116),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3830,(R (R Z7338 u16 16) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,Z4220,Z7639,Z141⟩,⟨(R u23 Z1044 23),(R (R (R Z5087 u78 78) u84 84) u127 127),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1864,Z5687,Z1864,Z1864⟩,⟨Z2787,(R Z6715 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z331,Z4562,Z331,Z331⟩,⟨(R u23 Z1174 23),(R (R Z5186 u78 78) u127 127),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2044,(R (R Z5868 u62 62) u127 127),Z2044,Z2044⟩,⟨Z3318,Z6914,Z3318,Z3318⟩⟩,⟨⟨Z472,Z4828,Z472,Z472⟩,⟨(R u92 Z1394 92),(R (R Z5326 u84 84) u127 127),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2234 107),(R Z6170 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3615,(R (R Z7186 u16 16) u122 122),Z3615,Z3615⟩⟩,⟨⟨(R Z749 u16 16),Z4957,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1591,(R Z5479 u62 62),Z1591,Z1591⟩,⟨(R u113 Z2506 113),Z6386,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3886,(R Z7379 u16 16),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4076,Z7427,(R u65 Z24 65)⟩,⟨(R Z825 u78 78),Z5006,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u92 Z1668 92),Z5600,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u49 Z2530 49),Z6464,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z192 u84 84),Z4425,Z7805,(R Z192 u84 84)⟩,⟨Z1111,(R (R Z5125 u62 62) u78 78),Z1111,Z1111⟩,⟨Z1956,Z5727,Z1956,Z1956⟩,⟨(R u56 Z2853 56),Z6779,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z369,Z4676,Z369,Z369⟩,⟨(R (R Z1248 u84 84) u87 87),Z5217,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R u56 Z2065 56),Z6032,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3399,(R Z6966 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u43 Z519 43),Z4870,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1475 30),(R Z5375 u84 84),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u109 Z2315 109),(R Z6246 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3708,(R Z7296 u16 16),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4142 u78 78),Z7504,(R u1 Z42 1)⟩,⟨Z906,(R Z5046 u127 127),Z906,Z906⟩,⟨Z1771,(R Z5631 u127 127),Z1771,Z1771⟩,⟨(R Z2652 u60 60),Z6604,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z262,Z4493,Z262,Z262⟩,⟨Z1144,(R (R Z5146 u62 62) u78 78),Z1144,Z1144⟩,⟨Z1980,Z5761,Z1980,Z1980⟩,⟨(R Z2971 u62 62),(R Z6813 u116 116),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z390,(R Z4751 u78 78),Z390,Z390⟩,⟨Z1293,(R Z5257 u127 127),Z1293,Z1293⟩,⟨(R Z2099 u120 120),Z6076,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3467,(R Z7027 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4913 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u30 Z1527 30),(R (R Z5411 u84 84) u127 127),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u45 Z2333 45),(R (R Z6288 u16 16) u122 122),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3765,(R Z7321 u16 16),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4186 u78 78) u127 127),Z7575,(R u1 Z89 1)⟩,⟨(R Z988 u87 87),(R (R Z5072 u78 78) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1827 107),(R Z5662 u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2769,Z6662,Z2769,Z2769⟩⟩,⟨⟨(R Z297 u78 78),Z4533,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1161 23),(R Z5166 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2017,(R (R Z5816 u62 62) u127 127),Z2017,Z2017⟩,⟨(R u128 Z3198 128),(R Z6872 u122 122),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4782 u62 62),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,(R Z5301 u62 62),Z1341,Z1341⟩,⟨(R (R Z2204 u108 108) u122 122),Z6122,(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,⟨Z3572,(R Z7163 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u109 Z657 109),(R Z4940 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1579,Z5458,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6338,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3847,(R Z7345 u16 16),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z159,Z4236,Z7664,Z159⟩,⟨(R Z1089 u87 87),(R Z5092 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1885 u108 108),(R Z5696 u62 62),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u56 (R u23 Z2796 23) 56),Z6727,(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨Z344,Z4570,Z344,Z344⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z5196 u84 84),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2049,(R Z5966 u16 16),Z2049,Z2049⟩,⟨Z3327,(R Z6920 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z483,Z4838,Z483,Z483⟩,⟨(R u92 Z1440 92),(R Z5346 u84 84),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u123 123),Z6182,(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R (R u107 Z2241 107) u108 108) u123 123)⟩,⟨Z3620,(R Z7200 u122 122),Z3620,Z3620⟩⟩,⟨⟨Z755,Z4961,Z755,Z755⟩,⟨Z1610,(R Z5493 u127 127),Z1610,Z1610⟩,⟨(R u113 Z2511 113),Z6402,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3984,(R (R Z7386 u16 16) u122 122),Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4096,Z7431,(R u65 Z29 65)⟩,⟨(R Z829 u78 78),Z5012,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5607 u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6474 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4444,(R Z7843 u116 116),(R u1 Z200 1)⟩,⟨Z1122,(R Z5129 u78 78),Z1122,Z1122⟩,⟨Z1963,Z5738,Z1963,Z1963⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6788 u116 116),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4692 u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),Z5236,(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2069 56),(R Z6040 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z3418,Z6975,Z3418,Z3418⟩⟩,⟨⟨(R u107 Z545 107),Z4889,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1509,(R (R Z5381 u84 84) u127 127),Z1509,Z1509⟩,⟨(R u109 Z2320 109),(R Z6262 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3716,(R Z7303 u16 16),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4150 u78 78),Z7519,(R u65 Z62 65)⟩,⟨Z928,(R (R Z5057 u78 78) u84 84),Z928,Z928⟩,⟨Z1777,Z5638,Z1777,Z1777⟩,⟨(R u113 Z2712 113),(R Z6612 u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z272,(R Z4507 u62 62),Z272,Z272⟩,⟨(R u23 Z1149 23),(R Z5150 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1986,(R Z5767 u127 127),Z1986,Z1986⟩,⟨(R u43 Z3018 43),Z6823,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z394,(R Z4756 u78 78),Z394,Z394⟩,⟨Z1305,(R Z5267 u127 127),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6092,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3495,(R Z7057 u16 16),Z3495,Z3495⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4919 u62 62) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u30 Z1536 30),Z5433,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u109 Z2356 109),Z6300,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3800,(R (R Z7327 u16 16) u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4204,Z7609,(R u65 Z117 65)⟩,⟨Z995,(R (R Z5077 u78 78) u84 84),Z995,Z995⟩,⟨Z1849,Z5666,Z1849,Z1849⟩,⟨Z2779,(R Z6678 u116 116),Z2779,Z2779⟩⟩,⟨⟨(R u23 Z306 23),(R Z4546 u62 62),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u23 Z1165 23),(R Z5172 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2022,(R Z5827 u127 127),Z2022,Z2022⟩,⟨(R Z3235 u64 64),Z6889,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4793 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R (R Z5312 u62 62) u127 127),Z1371,Z1371⟩,⟨(R u43 Z2214 43),Z6140,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3579,(R Z7174 u16 16),Z3579,Z3579⟩⟩,⟨⟨(R u109 Z664 109),(R Z4946 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u23 Z1583 23),Z5464,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6356,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3866,(R Z7350 u16 16),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z164,(R Z4248 u62 62),Z7670,Z164⟩,⟨(R Z1094 u87 87),(R Z5096 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1890,(R (R Z5707 u62 62) u127 127),Z1890,Z1890⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z6752,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4586 u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1209 23),(R Z5201 u84 84),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2053,Z5982,Z2053,Z2053⟩,⟨Z3341,(R (R Z6927 u16 16) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z489,(R Z4848 u127 127),Z489,Z489⟩,⟨(R u124 (R u92 Z1446 92) 124),(R Z5353 u84 84),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u43 Z2247 43),Z6204,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3641,Z7230,Z3641,Z3641⟩⟩,⟨⟨Z773,Z4981,Z773,Z773⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5501 u62 62),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2516 113),Z6420,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z4012,(R Z7392 u16 16),Z4012,Z4012⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4044 u62 62),Z7408,(R u1 Z9 1)⟩,⟨Z809,Z4992,Z809,Z809⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5590,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2523 49),Z6434,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z178,(R Z4276 u84 84),(R Z7678 u116 116),Z178⟩,⟨(R u30 Z1103 30),(R Z5116 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u109 Z1925 109),Z5712,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2841 56),(R Z6765 u16 16),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z356,(R Z4648 u127 127),Z356,Z356⟩,⟨(R u56 Z1216 56),Z5209,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2058,Z6006,Z2058,Z2058⟩,⟨Z3378,Z6940,Z3378,Z3378⟩⟩,⟨⟨(R Z506 u78 78),Z4859,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u124 (R u92 Z1458 92) 124),(R Z5365 u84 84),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u45 Z2301 45),(R Z6226 u122 122),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3672,Z7269,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z35,(R Z4122 u78 78),Z7470,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5019 u62 62),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1742,Z5612,Z1742,Z1742⟩,⟨(R u49 Z2591 49),Z6484,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4473,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,(R (R Z5137 u78 78) u127 127),Z1131,Z1131⟩,⟨Z1969,(R (R Z5752 u62 62) u127 127),Z1969,Z1969⟩,⟨(R u49 Z2902 49),Z6800,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z383,(R (R Z4732 u62 62) u127 127),Z383,Z383⟩,⟨Z1276,(R Z5245 u62 62),Z1276,Z1276⟩,⟨Z2082,Z6052,Z2082,Z2082⟩,⟨Z3452,(R Z6980 u122 122),Z3452,Z3452⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4905 u78 78) u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1516 u94 94),(R (R Z5396 u84 84) u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2325 109),(R (R Z6274 u16 16) u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3758,(R Z7312 u16 16),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4164 u78 78),(R Z7557 u116 116),(R u65 Z67 65)⟩,⟨Z934,(R Z5063 u78 78),Z934,Z934⟩,⟨Z1782,(R (R Z5652 u62 62) u127 127),Z1782,Z1782⟩,⟨(R u113 Z2720 113),Z6630,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z285,Z4516,Z285,Z285⟩,⟨(R u23 Z1154 23),(R Z5157 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1991,Z5774,Z1991,Z1991⟩,⟨(R u109 Z3137 109),(R Z6837 u122 122),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z399,(R Z4762 u78 78),Z399,Z399⟩,⟨(R u30 Z1314 30),Z5272,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2175,(R Z6108 u16 16),Z2175,Z2175⟩,⟨Z3539,Z7112,Z3539,Z3539⟩⟩,⟨⟨(R Z613 u108 108),Z4927,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1572,Z5445,Z1572,Z1572⟩,⟨(R u109 Z2363 109),Z6320,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3826,(R Z7335 u16 16),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4214,(R Z7623 u116 116),(R u65 Z128 65)⟩,⟨Z1005,(R (R Z5082 u78 78) u84 84),Z1005,Z1005⟩,⟨Z1859,Z5681,Z1859,Z1859⟩,⟨(R Z2784 u120 120),(R Z6694 u122 122),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z322,Z4556,Z322,Z322⟩,⟨(R u23 Z1170 23),(R (R Z5181 u62 62) u78 78),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2035,(R Z5855 u62 62),Z2035,Z2035⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6905,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z455,(R Z4812 u127 127),Z455,Z455⟩,⟨(R u92 Z1387 92),(R Z5321 u84 84),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2224 43),Z6158,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3604,(R (R Z7183 u16 16) u116 116),Z3604,Z3604⟩⟩,⟨⟨(R Z746 u16 16),Z4954,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1588,(R Z5471 u62 62),Z1588,Z1588⟩,⟨(R Z2483 u108 108),Z6374,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3883,(R Z7374 u16 16),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4060 u84 84),Z7420,(R u65 Z21 65)⟩,⟨Z813,(R Z5001 u127 127),Z813,Z813⟩,⟨Z1659,(R Z5596 u62 62),Z1659,Z1659⟩,⟨(R u49 Z2527 49),(R Z6442 u122 122),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4366 u127 127),(R Z7683 u122 122),(R Z188 u84 84)⟩,⟨Z1107,(R Z5120 u78 78),Z1107,Z1107⟩,⟨Z1943,Z5720,Z1943,Z1943⟩,⟨(R u56 Z2847 56),(R Z6773 u16 16),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z363,(R Z4669 u127 127),Z363,Z363⟩,⟨(R u56 Z1220 56),Z5213,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2062,Z6014,Z2062,Z2062⟩,⟨Z3393,Z6963,Z3393,Z3393⟩⟩,⟨⟨(R Z510 u78 78),Z4863,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1468 30),(R (R Z5371 u62 62) u84 84),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2312 45),(R Z6240 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3686,(R Z7293 u16 16),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4130 u78 78),(R Z7480 u116 116),(R u1 Z39 1)⟩,⟨Z883,Z5036,Z883,Z883⟩,⟨Z1756,(R Z5624 u127 127),Z1756,Z1756⟩,⟨(R (R Z2626 u116 116) u123 123),Z6518,(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨Z244,Z4484,Z244,Z244⟩,⟨Z1140,(R Z5141 u78 78),Z1140,Z1140⟩,⟨Z1975,Z5756,Z1975,Z1975⟩,⟨(R (R Z2942 u122 122) u123 123),Z6806,(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨Z387,Z4741,Z387,Z387⟩,⟨Z1286,Z5252,Z1286,Z1286⟩,⟨Z2090,Z6070,Z2090,Z2090⟩,⟨Z3462,Z7023,Z3462,Z3462⟩⟩,⟨⟨Z565,(R Z4910 u78 78),Z565,Z565⟩,⟨(R u30 Z1522 30),(R (R Z5406 u62 62) u84 84),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2329,(R Z6282 u16 16),Z2329,Z2329⟩,⟨Z3762,(R Z7317 u16 16),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4172 u78 78),Z7572,(R u65 Z71 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z5067 u78 78),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u107 Z1815 107),Z5657,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2746 56),(R Z6654 u116 116),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z294 u78 78),Z4529,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1158 23),(R (R Z5163 u62 62) u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1995,(R Z5782 u127 127),Z1995,Z1995⟩,⟨(R u109 Z3151 109),(R Z6869 u116 116),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z403,(R Z4768 u84 84),Z403,Z403⟩,⟨(R u30 Z1326 30),(R Z5290 u62 62),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2199,Z6116,Z2199,Z2199⟩,⟨Z3553,Z7149,Z3553,Z3553⟩⟩,⟨⟨(R u45 Z628 45),(R Z4936 u127 127),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1576,(R Z5452 u62 62),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6332 u116 116),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3831,(R Z7339 u16 16),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z146,Z4224,Z7640,Z146⟩,⟨Z1067,(R Z5089 u78 78),Z1067,Z1067⟩,⟨Z1867,(R Z5691 u62 62),Z1867,Z1867⟩,⟨(R u56 (R u23 Z2791 23) 56),Z6718,(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨Z333,Z4564,Z333,Z333⟩,⟨Z1201,(R (R (R Z5192 u62 62) u78 78) u127 127),Z1201,Z1201⟩,⟨Z2046,Z5956,Z2046,Z2046⟩,⟨Z3322,(R Z6917 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z475,Z4832,Z475,Z475⟩,⟨Z1397,(R Z5341 u84 84),Z1397,Z1397⟩,⟨(R u107 Z2235 107),(R Z6172 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3616,Z7190,Z3616,Z3616⟩⟩,⟨⟨Z751,Z4958,Z751,Z751⟩,⟨(R u23 Z1592 23),(R Z5480 u127 127),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2507 113),Z6390,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3976,(R (R Z7383 u16 16) u116 116),Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4080,Z7428,(R u65 Z25 65)⟩,⟨(R Z826 u78 78),Z5007,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u128 (R u92 Z1669 92) 128),Z5602,(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,⟨(R u49 Z2531 49),Z6466,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z193 u84 84),Z4426,(R Z7833 u116 116),(R Z193 u84 84)⟩,⟨(R u30 Z1112 30),(R (R Z5126 u78 78) u127 127),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1959,(R Z5730 u62 62),Z1959,Z1959⟩,⟨(R u56 Z2856 56),Z6781,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z372,(R Z4685 u62 62),Z372,Z372⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R Z5220 u62 62),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2066 56),Z6034,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z3412,Z6967,Z3412,Z3412⟩⟩,⟨⟨(R u43 Z522 43),Z4876,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1503,(R Z5376 u84 84),Z1503,Z1503⟩,⟨(R u109 Z2316 109),(R Z6248 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3710,(R Z7299 u16 16),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4144 u78 78),Z7506,(R u1 Z43 1)⟩,⟨Z908,(R Z5049 u62 62),Z908,Z908⟩,⟨Z1772,Z5632,Z1772,Z1772⟩,⟨(R u49 Z2688 49),Z6606,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z267,Z4495,Z267,Z267⟩,⟨(R Z1145 u94 94),(R (R Z5147 u78 78) u127 127),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1981,Z5762,Z1981,Z1981⟩,⟨(R (R Z2972 u60 60) u62 62),Z6814,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z391,(R (R Z4752 u78 78) u84 84),Z391,Z391⟩,⟨Z1301,Z5258,Z1301,Z1301⟩,⟨(R Z2100 u120 120),Z6080,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3488,(R Z7032 u122 122),Z3488,Z3488⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4914 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u30 Z1530 30),(R (R (R Z5417 u62 62) u84 84) u127 127),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 Z2334 45),Z6294,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3769,(R Z7324 u16 16),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4188 u78 78) u127 127),(R Z7576 u122 122),(R u1 Z91 1)⟩,⟨Z990,(R (R Z5073 u78 78) u84 84),Z990,Z990⟩,⟨(R u107 Z1828 107),Z5663,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2770,Z6664,Z2770,Z2770⟩⟩,⟨⟨(R Z298 u78 78),Z4535,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1162 23),(R Z5167 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2018,Z5818,Z2018,Z2018⟩,⟨(R (R Z3209 u94 94) u122 122),(R Z6875 u116 116),(R (R Z3209 u94 94) u122 122),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4788 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 Z1347 92),(R Z5302 u127 127),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R (R Z2205 u108 108) u122 122),Z6124,(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,⟨Z3575,(R Z7164 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u109 Z659 109),(R Z4941 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u23 Z1580 23),Z5459,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2435,Z6340,Z2435,Z2435⟩,⟨Z3848,(R Z7347 u16 16),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z160,(R Z4245 u62 62),Z7667,Z160⟩,⟨(R Z1090 u87 87),(R Z5093 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R (R Z1887 u108 108) u116 116),(R Z5697 u127 127),(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,⟨(R u56 (R u23 Z2797 23) 56),(R Z6732 u16 16),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R Z347 u87 87),Z4572,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1206 23),(R Z5197 u84 84),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2050,Z5970,Z2050,Z2050⟩,⟨Z3328,(R Z6924 u16 16),Z3328,Z3328⟩⟩,⟨⟨Z484,Z4839,Z484,Z484⟩,⟨(R u92 Z1442 92),(R Z5347 u84 84),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2243 43),Z6186,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3635,Z7207,Z3635,Z3635⟩⟩,⟨⟨Z758,(R Z4964 u62 62),Z758,Z758⟩,⟨(R Z1619 u87 87),Z5494,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2512 113),Z6404,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z4004,(R (R Z7388 u16 16) u116 116),Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4100,(R Z7432 u122 122),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5013,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5608,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6476 u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4449,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1124,(R Z5130 u78 78),Z1124,Z1124⟩,⟨Z1964,(R Z5741 u62 62),Z1964,Z1964⟩,⟨(R (R u56 Z2865 56) u64 64),Z6789,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4704 u62 62),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5237,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2076,Z6042,Z2076,Z2076⟩,⟨Z3432,Z6976,Z3432,Z3432⟩⟩,⟨⟨(R u107 Z547 107),(R Z4892 u62 62),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1510,(R Z5383 u84 84),Z1510,Z1510⟩,⟨(R u109 Z2321 109),(R Z6264 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3733,(R (R Z7305 u16 16) u122 122),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4152 u78 78),Z7543,(R u65 Z63 65)⟩,⟨(R Z930 u84 84),(R Z5058 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1778,(R Z5641 u62 62),Z1778,Z1778⟩,⟨(R u113 Z2713 113),Z6616,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z273,(R Z4508 u62 62),Z273,Z273⟩,⟨(R u23 Z1150 23),(R Z5151 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1987,Z5768,Z1987,Z1987⟩,⟨Z3105,(R Z6824 u116 116),Z3105,Z3105⟩⟩,⟨⟨Z395,(R Z4757 u78 78),Z395,Z395⟩,⟨Z1306,Z5268,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6094 u122 122),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3496,(R Z7062 u16 16),Z3496,Z3496⟩⟩,⟨⟨Z602,(R (R Z4920 u78 78) u127 127),Z602,Z602⟩,⟨(R u30 Z1540 30),Z5438,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u109 Z2357 109),Z6302,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3810,(R Z7328 u16 16),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4206,Z7612,(R u65 Z118 65)⟩,⟨Z996,(R (R Z5078 u78 78) u84 84),Z996,Z996⟩,⟨Z1850,Z5667,Z1850,Z1850⟩,⟨Z2780,(R Z6680 u116 116),Z2780,Z2780⟩⟩,⟨⟨(R u23 Z308 23),(R Z4547 u62 62),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1166 23),(R Z5173 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2026,(R (R Z5837 u62 62) u127 127),Z2026,Z2026⟩,⟨(R Z3236 u64 64),Z6895,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4794 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1381 u28 28),(R Z5314 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2216 43),Z6142,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3598,(R Z7175 u16 16),Z3598,Z3598⟩⟩,⟨⟨(R Z665 u78 78),(R Z4947 u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1584,Z5465,Z1584,Z1584⟩,⟨(R (R Z2459 u16 16) u64 64),Z6358,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3875,(R (R Z7351 u16 16) u122 122),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z165,(R Z4252 u127 127),(R Z7673 u116 116),Z165⟩,⟨Z1095,(R Z5097 u78 78),Z1095,Z1095⟩,⟨(R u45 Z1892 45),Z5708,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2836 u87 87) u120 120),Z6757,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4588 u127 127),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z5202 u84 84),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z2054,Z5984,Z2054,Z2054⟩,⟨Z3357,(R Z6928 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z495,Z4849,Z495,Z495⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z5357 u84 84),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u43 Z2249 43),Z6210,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3653,Z7232,Z3653,Z3653⟩⟩,⟨⟨Z774,Z4986,Z774,Z774⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5502 u127 127),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2517 113),Z6422,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z4020,(R (R Z7393 u16 16) u122 122),Z4020,Z4020⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4048 u127 127),Z7411,(R u1 Z18 1)⟩,⟨Z810,Z4996,Z810,Z810⟩,⟨(R u92 Z1656 92),Z5591,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u49 Z2524 49),Z6436,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z180,(R Z4296 u84 84),(R Z7679 u116 116),Z180⟩,⟨(R u30 Z1104 30),(R Z5117 u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u109 Z1930 109),(R Z5715 u62 62),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2843 56),(R Z6766 u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z357,Z4652,Z357,Z357⟩,⟨(R u56 Z1217 56),Z5210,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2059 56),Z6007,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3380,Z6942,Z3380,Z3380⟩⟩,⟨⟨(R Z507 u78 78),Z4860,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 (R Z1460 u84 84) 92),(R Z5366 u84 84),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u45 Z2309 45),(R Z6234 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3675,Z7280,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4124 u78 78),(R Z7474 u116 116),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5020 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,(R Z5615 u62 62),Z1749,Z1749⟩,⟨(R u113 Z2613 113),(R Z6486 u122 122),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4474,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1133,(R Z5138 u78 78),Z1133,Z1133⟩,⟨Z1970,Z5753,Z1970,Z1970⟩,⟨(R u49 Z2908 49),(R Z6801 u116 116),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z384,(R Z4733 u78 78),Z384,Z384⟩,⟨Z1278,(R Z5246 u127 127),Z1278,Z1278⟩,⟨Z2084,Z6054,Z2084,Z2084⟩,⟨Z3454,Z7016,Z3454,Z3454⟩⟩,⟨⟨(R u107 Z557 107),(R Z4906 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1517 u94 94),(R Z5398 u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2326 109),(R (R Z6276 u16 16) u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3759,(R Z7314 u16 16),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4166 u78 78),(R Z7558 u116 116),(R u65 Z68 65)⟩,⟨(R u23 Z941 23),(R Z5064 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1784,Z5653,Z1784,Z1784⟩,⟨(R u113 Z2725 113),(R Z6634 u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z286,Z4520,Z286,Z286⟩,⟨(R u23 Z1155 23),(R Z5158 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1992,(R Z5777 u62 62),Z1992,Z1992⟩,⟨(R u109 Z3139 109),Z6857,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z400,(R Z4763 u78 78),Z400,Z400⟩,⟨Z1317,(R Z5275 u62 62),Z1317,Z1317⟩,⟨Z2176,Z6110,Z2176,Z2176⟩,⟨Z3540,(R Z7113 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u45 Z622 45),Z4929,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1573,Z5447,Z1573,Z1573⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6326,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3828,(R Z7336 u16 16),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4215,(R Z7628 u122 122),(R u65 Z130 65)⟩,⟨Z1008,(R (R Z5083 u78 78) u84 84),Z1008,Z1008⟩,⟨Z1862,(R Z5685 u62 62),Z1862,Z1862⟩,⟨Z2785,(R Z6702 u122 122),Z2785,Z2785⟩⟩,⟨⟨Z328,Z4558,Z328,Z328⟩,⟨(R u23 Z1172 23),(R (R Z5182 u78 78) u127 127),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2041,(R Z5856 u127 127),Z2041,Z2041⟩,⟨(R u128 (R (R Z3314 u120 120) u127 127) 128),Z6911,(R u128 (R (R Z3314 u120 120) u127 127) 128),(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩⟩,⟨⟨Z459,Z4826,Z459,Z459⟩,⟨(R u92 Z1388 92),(R Z5322 u84 84),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2225 43),Z6160,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3613,(R Z7184 u16 16),Z3613,Z3613⟩⟩,⟨⟨(R Z747 u16 16),Z4955,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u23 Z1589 23),(R Z5472 u127 127),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2496 49),(R Z6382 u116 116),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3884,(R Z7377 u16 16),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4064,Z7423,(R u65 Z22 65)⟩,⟨Z821,Z5002,Z821,Z821⟩,⟨(R u128 Z1660 128),(R Z5597 u127 127),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2528 49),Z6452,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4368 u127 127),(R Z7710 u122 122),(R Z190 u84 84)⟩,⟨(R u30 Z1109 30),(R Z5121 u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1950,(R Z5723 u62 62),Z1950,Z1950⟩,⟨(R u56 Z2850 56),(R (R Z6774 u16 16) u116 116),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z365,(R Z4670 u127 127),Z365,Z365⟩,⟨(R u56 Z1221 56),Z5214,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2063 56),Z6018,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z3394,Z6964,Z3394,Z3394⟩⟩,⟨⟨(R Z511 u78 78),(R Z4866 u62 62),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1471 30),(R (R Z5372 u84 84) u127 127),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2313 109),(R Z6242 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3688,(R Z7294 u16 16),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4132 u78 78),(R (R Z7481 u116 116) u122 122),(R u1 Z40 1)⟩,⟨Z904,Z5042,Z904,Z904⟩,⟨Z1768,Z5626,Z1768,Z1768⟩,⟨(R u56 Z2640 56),Z6522,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z247,Z4488,Z247,Z247⟩,⟨(R Z1142 u94 94),(R Z5142 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1976,(R Z5759 u62 62),Z1976,Z1976⟩,⟨Z2956,Z6811,Z2956,Z2956⟩⟩,⟨⟨Z388,Z4745,Z388,Z388⟩,⟨Z1287,Z5253,Z1287,Z1287⟩,⟨Z2093,Z6072,Z2093,Z2093⟩,⟨Z3464,Z7024,Z3464,Z3464⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4911 u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u30 Z1524 30),(R (R Z5407 u84 84) u127 127),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u45 Z2330 45),(R Z6284 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3763,(R (R Z7318 u16 16) u122 122),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4182 u62 62) u78 78),(R Z7573 u116 116),Z87⟩,⟨(R (R Z985 u84 84) u87 87),(R Z5068 u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u107 Z1818 107),Z5658,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2750 56),Z6658,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z295 u78 78),Z4531,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1159 23),(R (R Z5164 u78 78) u127 127),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1996,(R (R Z5788 u62 62) u127 127),Z1996,Z1996⟩,⟨(R Z3153 u127 127),Z6870,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z404,Z4774,Z404,Z404⟩,⟨(R u92 Z1335 92),(R Z5296 u62 62),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R (R Z2202 u108 108) u122 122),Z6118,(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,⟨Z3557,(R Z7158 u116 116),Z3557,Z3557⟩⟩,⟨⟨(R u45 Z631 45),(R Z4937 u84 84),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u23 Z1577 23),(R Z5453 u127 127),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6334,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3842,(R Z7340 u16 16),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z152,Z4228,Z7661,Z152⟩,⟨Z1076,(R Z5090 u78 78),Z1076,Z1076⟩,⟨Z1876,(R Z5692 u127 127),Z1876,Z1876⟩,⟨(R u56 (R u23 Z2794 23) 56),Z6719,(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨Z335,Z4566,Z335,Z335⟩,⟨(R u23 Z1202 23),(R Z5193 u84 84),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2047,Z5958,Z2047,Z2047⟩,⟨Z3323,(R Z6918 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z478,(R Z4836 u62 62),Z478,Z478⟩,⟨Z1398,(R Z5342 u84 84),Z1398,Z1398⟩,⟨(R u107 Z2237 107),Z6174,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3618,Z7191,Z3618,Z3618⟩⟩,⟨⟨Z752,Z4959,Z752,Z752⟩,⟨Z1601,(R Z5486 u62 62),Z1601,Z1601⟩,⟨(R u113 Z2508 113),Z6392,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3979 u78 78),(R Z7384 u16 16),(R Z3979 u78 78),(R Z3979 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4082,(R Z7429 u116 116),(R u65 Z27 65)⟩,⟨(R Z827 u78 78),(R Z5010 u62 62),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u128 (R u92 Z1670 92) 128),Z5603,(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,⟨(R u49 Z2532 49),Z6470,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,Z4428,(R Z7834 u116 116),Z194⟩,⟨(R u30 Z1113 30),(R Z5127 u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1961,Z5732,Z1961,Z1961⟩,⟨(R u56 Z2859 56),Z6782,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4687 u62 62),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z5221 u127 127),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2067,Z6036,Z2067,Z2067⟩,⟨Z3415,(R Z6969 u122 122),Z3415,Z3415⟩⟩,⟨⟨(R u43 Z531 43),Z4878,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1506,(R Z5377 u84 84),Z1506,Z1506⟩,⟨(R u109 Z2317 109),(R Z6250 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3712,(R Z7301 u16 16),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4146 u78 78),(R Z7507 u116 116),(R u1 Z44 1)⟩,⟨Z926,(R Z5050 u127 127),Z926,Z926⟩,⟨Z1774,(R Z5636 u62 62),Z1774,Z1774⟩,⟨(R u49 Z2692 49),Z6608,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z268,Z4496,Z268,Z268⟩,⟨(R Z1146 u94 94),(R Z5148 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1982,Z5763,Z1982,Z1982⟩,⟨(R u43 Z3011 43),Z6821,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z392,(R Z4753 u78 78),Z392,Z392⟩,⟨Z1302,Z5262,Z1302,Z1302⟩,⟨(R Z2101 u120 120),(R Z6082 u116 116),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3491,(R Z7037 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4915 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u30 Z1531 30),Z5431,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2336 45),Z6296,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3773,(R Z7325 u16 16),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4196,Z7585,(R u65 Z115 65)⟩,⟨Z992,(R (R Z5075 u78 78) u84 84),Z992,Z992⟩,⟨(R u107 Z1830 107),Z5664,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2777,(R Z6674 u116 116),Z2777,Z2777⟩⟩,⟨⟨(R Z299 u78 78),Z4536,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1163 23),(R (R Z5170 u62 62) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2020,Z5823,Z2020,Z2020⟩,⟨(R Z3232 u64 64),(R (R Z6876 u116 116) u122 122),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4791 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1358 u94 94) u122 122),(R Z5305 u62 62),(R (R Z1358 u94 94) u122 122),(R (R Z1358 u94 94) u122 122)⟩,⟨(R u43 Z2212 43),Z6126,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3577,Z7167,Z3577,Z3577⟩⟩,⟨⟨(R u109 Z660 109),(R Z4942 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u23 Z1581 23),(R Z5462 u62 62),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R Z2456 u64 64),Z6350,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3854,(R (R Z7348 u16 16) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z161,(R Z4246 u62 62),(R Z7668 u116 116),Z161⟩,⟨(R Z1091 u87 87),(R Z5094 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R Z1888 u108 108) u116 116),(R Z5700 u62 62),(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,⟨(R u23 Z2807 23),Z6736,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z348,(R Z4582 u62 62),Z348,Z348⟩,⟨(R u23 Z1207 23),(R Z5198 u84 84),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2051,Z5972,Z2051,Z2051⟩,⟨Z3337,(R Z6925 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z485,Z4843,Z485,Z485⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z5350 u62 62) u84 84),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u43 Z2244 43),Z6188,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3637,Z7215,Z3637,Z3637⟩⟩,⟨⟨Z764,(R Z4965 u127 127),Z764,Z764⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5497 u62 62),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2513 113),Z6406,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z4008,(R (R Z7389 u16 16) u116 116),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4104,Z7436,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5014,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5609,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2574 u116 116) u122 122),Z6478,(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z225 65),Z4451,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1125,(R Z5132 u78 78),Z1125,Z1125⟩,⟨Z1965,(R Z5742 u127 127),Z1965,Z1965⟩,⟨(R (R u56 Z2866 56) u64 64),Z6790,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z380,(R Z4706 u127 127),Z380,Z380⟩,⟨Z1254,Z5239,Z1254,Z1254⟩,⟨Z2077,Z6044,Z2077,Z2077⟩,⟨Z3433,(R Z6977 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u107 Z548 107),(R Z4893 u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1513 u94 94),(R Z5384 u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2322 109),(R Z6266 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3735,(R Z7307 u16 16),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4154 u78 78),(R Z7547 u116 116),(R u65 Z64 65)⟩,⟨(R Z931 u84 84),(R Z5060 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1779,(R Z5642 u127 127),Z1779,Z1779⟩,⟨(R u113 Z2714 113),Z6618,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z276,(R Z4510 u127 127),Z276,Z276⟩,⟨(R u23 Z1151 23),(R Z5152 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1988,Z5769,Z1988,Z1988⟩,⟨(R u45 Z3117 45),Z6825,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z396,(R Z4758 u78 78),Z396,Z396⟩,⟨Z1307,Z5269,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6096 u122 122),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3498,(R Z7065 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R u92 Z603 92),(R Z4921 u84 84),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R (R u30 Z1541 30) u62 62),(R Z5441 u62 62),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u109 Z2358 109),Z6304,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3813,(R Z7329 u16 16),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4208,(R Z7613 u116 116),(R u65 Z125 65)⟩,⟨Z999,(R (R Z5079 u78 78) u84 84),Z999,Z999⟩,⟨Z1853,(R Z5670 u62 62),Z1853,Z1853⟩,⟨(R Z2781 u120 120),(R (R Z6682 u116 116) u122 122),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z309,(R Z4548 u62 62),Z309,Z309⟩,⟨(R u23 Z1167 23),(R (R Z5176 u62 62) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2028,(R Z5842 u127 127),Z2028,Z2028⟩,⟨Z3237,Z6898,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4797 u62 62) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1382 u28 28),(R Z5315 u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2221 43),Z6148,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3601,(R Z7176 u16 16),Z3601,Z3601⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4950 u62 62) u84 84),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1585,Z5466,Z1585,Z1585⟩,⟨(R (R Z2460 u16 16) u64 64),Z6360,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3880,(R Z7371 u16 16),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z172,(R Z4264 u84 84),Z7674,Z172⟩,⟨(R u30 Z1097 30),(R (R Z5100 u62 62) u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u45 Z1904 45),Z5709,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z6758,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4616 u62 62),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z5203 u84 84),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R u56 Z2055 56),Z6000,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z3372,(R (R Z6930 u16 16) u122 122),Z3372,Z3372⟩⟩,⟨⟨Z500,Z4853,Z500,Z500⟩,⟨(R u92 Z1451 92),(R (R Z5361 u62 62) u84 84),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u43 Z2251 43),(R Z6214 u116 116),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3654,Z7234,Z3654,Z3654⟩⟩,⟨⟨Z775,(R Z4989 u62 62),Z775,Z775⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z5508 u62 62) u127 127),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2518 113),Z6426,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z4032,Z7399,Z4032,Z4032⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4052 u78 78),Z7417,(R u65 Z19 65)⟩,⟨Z811,Z4997,Z811,Z811⟩,⟨(R u92 Z1657 92),Z5592,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u49 Z2525 49),Z6438,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z182,(R (R Z4310 u84 84) u127 127),(R (R Z7680 u116 116) u122 122),Z182⟩,⟨Z1105,(R Z5118 u78 78),Z1105,Z1105⟩,⟨(R u109 Z1931 109),(R Z5716 u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2844 56),(R Z6767 u16 16),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z359,Z4656,Z359,Z359⟩,⟨Z1218,Z5211,Z1218,Z1218⟩,⟨Z2060,(R Z6010 u116 116),Z2060,Z2060⟩,⟨Z3382,Z6947,Z3382,Z3382⟩⟩,⟨⟨(R Z508 u78 78),Z4861,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1466,(R Z5367 u84 84),Z1466,Z1466⟩,⟨(R u45 Z2310 45),(R Z6236 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3680,(R (R Z7285 u116 116) u122 122),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4126 u78 78) u84 84),Z7475,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5023,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1754,(R Z5616 u127 127),Z1754,Z1754⟩,⟨(R u113 Z2614 113),Z6510,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4475,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1134,(R Z5139 u78 78),Z1134,Z1134⟩,⟨Z1972,Z5754,Z1972,Z1972⟩,⟨(R u49 Z2911 49),Z6802,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z385,Z4736,Z385,Z385⟩,⟨Z1279,Z5247,Z1279,Z1279⟩,⟨Z2086,Z6056,Z2086,Z2086⟩,⟨Z3458,Z7018,Z3458,Z3458⟩⟩,⟨⟨(R u107 Z558 107),(R Z4908 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 Z1520 30),(R (R Z5401 u62 62) u84 84),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u109 Z2327 109),(R Z6278 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3760,(R (R Z7315 u16 16) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4168 u78 78),Z7570,(R u65 Z69 65)⟩,⟨Z960,(R Z5065 u78 78),Z960,Z960⟩,⟨(R u43 Z1789 43),Z5654,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2726 113),Z6638,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z289,Z4524,Z289,Z289⟩,⟨(R u23 Z1156 23),(R Z5159 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1993,(R Z5778 u127 127),Z1993,Z1993⟩,⟨(R u109 Z3141 109),Z6863,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z401,(R (R Z4766 u62 62) u78 78),Z401,Z401⟩,⟨(R u30 Z1324 30),(R Z5276 u127 127),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2177,Z6112,Z2177,Z2177⟩,⟨Z3542,Z7115,Z3542,Z3542⟩⟩,⟨⟨(R u45 Z625 45),Z4931,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u23 Z1574 23),Z5448,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6328,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3829,(R Z7337 u16 16),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z139,Z4216,(R Z7638 u116 116),Z139⟩,⟨Z1042,(R (R (R Z5086 u62 62) u78 78) u84 84),Z1042,Z1042⟩,⟨Z1863,(R Z5686 u127 127),Z1863,Z1863⟩,⟨(R Z2786 u120 120),Z6713,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z330,Z4560,Z330,Z330⟩,⟨(R u23 Z1173 23),(R (R Z5185 u62 62) u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2043,(R (R Z5862 u62 62) u127 127),Z2043,Z2043⟩,⟨Z3317,Z6913,Z3317,Z3317⟩⟩,⟨⟨Z471,Z4827,Z471,Z471⟩,⟨(R u92 Z1391 92),(R (R Z5325 u62 62) u84 84),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2232 107),(R Z6162 u122 122),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3614,(R Z7185 u16 16),Z3614,Z3614⟩⟩,⟨⟨(R Z748 u16 16),Z4956,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1590 23),Z5475,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2505 49),(R Z6384 u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3885,(R (R Z7378 u16 16) u116 116),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4072,Z7426,(R u65 Z23 65)⟩,⟨(R Z824 u78 78),Z5004,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u128 Z1661 128),Z5598,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2529 49),Z6462,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z191 u84 84),Z4424,(R Z7803 u116 116),(R Z191 u84 84)⟩,⟨(R u30 Z1110 30),(R Z5122 u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1953,(R Z5724 u127 127),Z1953,Z1953⟩,⟨(R u56 Z2852 56),(R Z6775 u16 16),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z366,(R Z4672 u127 127),Z366,Z366⟩,⟨Z1241,Z5216,Z1241,Z1241⟩,⟨Z2064,(R Z6022 u122 122),Z2064,Z2064⟩,⟨Z3395,Z6965,Z3395,Z3395⟩⟩,⟨⟨Z512,(R Z4867 u127 127),Z512,Z512⟩,⟨(R u30 Z1474 30),(R Z5373 u84 84),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u109 Z2314 109),(R Z6244 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3707,(R Z7295 u16 16),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4138 u78 78),(R Z7484 u122 122),(R u1 Z41 1)⟩,⟨Z905,(R Z5045 u62 62),Z905,Z905⟩,⟨Z1770,(R Z5630 u62 62),Z1770,Z1770⟩,⟨(R u56 Z2647 56),(R Z6526 u122 122),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z261,Z4492,Z261,Z261⟩,⟨(R Z1143 u94 94),(R Z5143 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1979,(R Z5760 u127 127),Z1979,Z1979⟩,⟨(R (R Z2968 u60 60) u62 62),Z6812,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z389,(R Z4749 u62 62),Z389,Z389⟩,⟨Z1292,(R Z5256 u62 62),Z1292,Z1292⟩,⟨(R Z2096 u120 120),Z6074,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3465,(R Z7025 u122 122),Z3465,Z3465⟩⟩,⟨⟨(R Z587 u16 16),(R Z4912 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1525 30),(R (R Z5410 u62 62) u84 84),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2331 45),(R (R Z6286 u16 16) u122 122),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3764,(R Z7320 u16 16),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4184 u62 62) u78 78),Z7574,Z88⟩,⟨(R Z986 u84 84),(R (R Z5071 u62 62) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u107 Z1819 107),(R Z5661 u62 62),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2759 u62 62),Z6660,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z296,Z4532,Z296,Z296⟩,⟨(R u23 Z1160 23),(R Z5165 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2006,Z5790,Z2006,Z2006⟩,⟨(R u128 Z3186 128),Z6871,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z405,Z4778,Z405,Z405⟩,⟨(R u92 Z1336 92),Z5298,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2203 u108 108),Z6120,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z3560,Z7160,Z3560,Z3560⟩⟩,⟨⟨(R u45 Z634 45),(R Z4939 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1578,Z5454,Z1578,Z1578⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6336,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3845,(R (R Z7341 u16 16) u122 122),Z3845,Z3845⟩⟩⟩,⟨⟨⟨Z158,Z4232,Z7663,Z158⟩,⟨Z1077,(R Z5091 u78 78),Z1077,Z1077⟩,⟨(R (R Z1884 u108 108) u116 116),Z5693,(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,⟨(R u56 Z2795 56),Z6725,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z341,Z4568,Z341,Z341⟩,⟨(R u23 Z1204 23),(R Z5195 u84 84),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2048,Z5962,Z2048,Z2048⟩,⟨Z3326,(R Z6919 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z480,(R Z4837 u127 127),Z480,Z480⟩,⟨(R Z1412 u123 123),(R Z5343 u84 84),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u107 Z2239 107),Z6178,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3619,(R Z7197 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z753,Z4960,Z753,Z753⟩,⟨Z1604,(R Z5492 u62 62),Z1604,Z1604⟩,⟨(R u113 Z2510 113),(R Z6394 u122 122),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3980 u78 78),(R Z7385 u16 16),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4084,Z7430,(R u65 Z28 65)⟩,⟨Z828,(R Z5011 u127 127),Z828,Z828⟩,⟨(R u128 Z1671 128),(R Z5606 u62 62),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u113 Z2554 113),Z6472,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4430,Z7837,(R u1 Z195 1)⟩,⟨(R u30 Z1115 30),(R Z5128 u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1962,(R Z5736 u62 62),Z1962,Z1962⟩,⟨(R (R u56 Z2861 56) u64 64),Z6787,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4688 u62 62),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5235,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u56 Z2068 56),(R Z6038 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3417,Z6974,Z3417,Z3417⟩⟩,⟨⟨(R u107 Z542 107),Z4884,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1507,(R (R Z5380 u62 62) u84 84),Z1507,Z1507⟩,⟨(R u109 Z2319 109),(R Z6252 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3715,(R (R Z7302 u16 16) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4148 u78 78),Z7509,(R u1 Z45 1)⟩,⟨Z927,(R (R Z5056 u62 62) u127 127),Z927,Z927⟩,⟨Z1775,(R Z5637 u127 127),Z1775,Z1775⟩,⟨(R u113 Z2708 113),(R Z6610 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z270,(R Z4505 u62 62),Z270,Z270⟩,⟨(R Z1147 u94 94),(R Z5149 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1985,(R Z5766 u62 62),Z1985,Z1985⟩,⟨(R u43 Z3016 43),Z6822,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z393,(R Z4755 u78 78),Z393,Z393⟩,⟨Z1304,(R Z5266 u62 62),Z1304,Z1304⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6084 u116 116),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3493,(R Z7056 u16 16),Z3493,Z3493⟩⟩,⟨⟨(R u92 Z594 92),(R Z4916 u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u30 Z1533 30),Z5432,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 Z2338 45),Z6298,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3774,(R Z7326 u16 16),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4201,Z7608,(R u65 Z116 65)⟩,⟨Z993,(R (R Z5076 u78 78) u84 84),Z993,Z993⟩,⟨Z1837,Z5665,Z1837,Z1837⟩,⟨Z2778,(R Z6676 u116 116),Z2778,Z2778⟩⟩,⟨⟨Z300,(R Z4545 u62 62),Z300,Z300⟩,⟨(R u23 Z1164 23),(R (R Z5171 u78 78) u127 127),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2021,(R Z5826 u62 62),Z2021,Z2021⟩,⟨(R Z3234 u64 64),(R Z6885 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4792 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1360,(R Z5306 u127 127),Z1360,Z1360⟩,⟨(R u43 Z2213 43),Z6138,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3578,(R Z7173 u16 16),Z3578,Z3578⟩⟩,⟨⟨(R u109 Z663 109),(R Z4944 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1582,(R Z5463 u127 127),Z1582,Z1582⟩,⟨(R Z2457 u16 16),Z6352,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3861,(R Z7349 u16 16),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z162,(R Z4247 u62 62),Z7669,Z162⟩,⟨Z1093,(R Z5095 u78 78),Z1093,Z1093⟩,⟨(R (R Z1889 u108 108) u116 116),(R Z5701 u127 127),(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,⟨(R (R Z2834 u120 120) u127 127),Z6742,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4584 u62 62),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z5199 u84 84),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨(R u56 Z2052 56),Z5978,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z3339,(R Z6926 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z488,(R Z4847 u62 62),Z488,Z488⟩,⟨(R u92 Z1445 92),(R (R Z5351 u84 84) u127 127),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u43 Z2246 43),Z6202,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3639,Z7223,Z3639,Z3639⟩⟩,⟨⟨Z772,Z4980,Z772,Z772⟩,⟨(R Z1621 u127 127),(R Z5498 u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2515 113),Z6418,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z4010,(R (R (R Z7390 u16 16) u116 116) u122 122),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4116 u62 62),(R Z7442 u122 122),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5015,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5610,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),Z6480,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4466 u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1127,(R Z5133 u78 78),Z1127,Z1127⟩,⟨Z1966,(R Z5745 u62 62),Z1966,Z1966⟩,⟨Z2893,(R Z6791 u122 122),Z2893,Z2893⟩⟩,⟨⟨Z381,(R Z4708 u127 127),Z381,Z381⟩,⟨Z1255,Z5241,Z1255,Z1255⟩,⟨Z2079,Z6048,Z2079,Z2079⟩,⟨Z3434,Z6978,Z3434,Z3434⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4903 u62 62) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1514 u94 94),(R Z5385 u84 84),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2323 109),(R Z6270 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3741,(R Z7308 u16 16),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4156 u78 78),(R Z7552 u116 116),(R u65 Z65 65)⟩,⟨(R Z932 u84 84),(R Z5061 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1780,(R Z5645 u62 62),Z1780,Z1780⟩,⟨(R u113 Z2718 113),Z6620,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z277,(R Z4512 u127 127),Z277,Z277⟩,⟨(R u23 Z1152 23),(R (R Z5155 u62 62) u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1989,(R Z5772 u62 62),Z1989,Z1989⟩,⟨(R u45 Z3119 45),Z6826,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z397,(R Z4759 u78 78),Z397,Z397⟩,⟨(R u30 Z1312 30),Z5270,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6102,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3517,Z7092,Z3517,Z3517⟩⟩,⟨⟨(R u92 Z605 92),Z4925,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R u30 Z1544 30) u62 62),(R Z5442 u127 127),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u109 Z2360 109),Z6306,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3816,(R (R Z7330 u16 16) u122 122),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4212,(R Z7618 u116 116),(R u65 Z126 65)⟩,⟨Z1001,(R (R Z5080 u78 78) u84 84),Z1001,Z1001⟩,⟨Z1856,(R Z5671 u127 127),Z1856,Z1856⟩,⟨(R Z2782 u120 120),Z6690,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4552 u127 127),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1168 23),(R (R Z5177 u78 78) u127 127),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2029,(R Z5846 u127 127),Z2029,Z2029⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z6901 u16 16),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4803,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1383 u28 28),(R Z5316 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2222 43),(R Z6150 u116 116),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3602,(R Z7177 u16 16),Z3602,Z3602⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4951 u84 84) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u23 Z1586 23),Z5467,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u128 Z2475 128),Z6370,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3881,(R (R Z7372 u16 16) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z174,(R Z4272 u84 84),Z7675,Z174⟩,⟨Z1098,(R (R Z5101 u78 78) u127 127),Z1098,Z1098⟩,⟨(R u109 Z1918 109),Z5710,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z6759 u116 116),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z353,Z4632,Z353,Z353⟩,⟨(R u56 Z1214 56),(R (R Z5206 u62 62) u84 84),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2056,Z6002,Z2056,Z2056⟩,⟨Z3375,Z6933,Z3375,Z3375⟩⟩,⟨⟨Z501,Z4854,Z501,Z501⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R Z5362 u84 84) u127 127),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u45 Z2299 45),Z6218,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3658,Z7235,Z3658,Z3658⟩⟩,⟨⟨Z776,(R Z4990 u127 127),Z776,Z776⟩,⟨Z1625,Z5587,Z1625,Z1625⟩,⟨(R u113 Z2521 113),Z6428,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z4041 u62 62),Z7405,(R Z4041 u62 62),(R Z4041 u62 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30062 ok30062)
