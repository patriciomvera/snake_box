import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837761900606865448) (lf 57349) (lf 57349)) (node (lf 128104984289445) (lf 112162400469046) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259986953) (lf 9002749779680795328532) (lf 57729259986953) (lf 57729259986953)) (lf 16846250155)) (node (node (lf 92919001391241) (lf 7600815242275805528080) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819194023) (lf 13691191372) (lf 12819194023) (lf 12819194023)) (node (lf 44535388905489) (lf 15570763880) (lf 44535388905489) (lf 44535388905489)) (lf 17114783987)) (node (node (lf 114361021636750) (lf 864774699392434200) (lf 114361021636750) (lf 114361021636750)) (node (lf 105015642841239) (lf 103363220307976) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 8560136018197622521894) (lf 1777753) (lf 1777753)) (lf 3522847)) (node (node (lf 14765490330) (lf 9371900839435329765406) (lf 14765490330) (lf 14765490330)) (node (lf 17114341567) (lf 1044926379994693644) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714764496) (lf 1098986073566904388) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3318163))) (node (node (node (lf 1597587) (lf 12482723875) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 9371846811632964010042) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769540) (lf 91270471270436) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1648386740300103782)) (node (node (lf 11476885643) (lf 105562780467216) (lf 11476885643) (lf 11476885643)) (node (lf 1369121227708629008) (lf 139653010145376) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 114912724066449) (lf 134153572876356) (lf 114912724066449) (lf 114912724066449)) (lf 17114816747)) (node (node (lf 117108257235077) (lf 9371900836136794882072) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638710399027) (lf 6936768480020026228744) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564270233) (lf 8707718980185845383210) (lf 14564270233) (lf 14564270233)) (lf 3244337)) (node (node (lf 352291) (lf 7527136365566029725736) (lf 352291) (lf 352291)) (node (lf 1441187619047702576) (lf 127555697704972) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315726437) (lf 8781695117560772362300) (lf 7315726437) (lf 7315726437)) (lf 3244397))) (node (node (node (lf 882795696851320965) (lf 13691543628) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 33538393350181) (lf 9371846814931498893376) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162629) (lf 107763280150566) (lf 59928820162629) (lf 59928820162629)) (lf 1958121)) (node (node (lf 113809185431691) (lf 9664659472) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879686289) (lf 13959323728) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 9002776810074652622884) (lf 1744981) (lf 1744981)) (lf 2089153)) (node (node (lf 1253401) (lf 9371702681051725103134) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 101164599328780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810587) (lf 8707709976285125509168) (lf 1810587) (lf 1810587)) (lf 3522881)) (node (node (lf 1026913085091496068) (lf 116559507521576) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630403) (lf 90169483231246) (lf 1630403) (lf 1630403)) (lf 15369543845) (lf 3219847))) (node (node (node (lf 13745036271621) (lf 7600743184681767469072) (lf 13745036271621) (lf 13745036271621)) (node (lf 130304812884133) (lf 139650862661696) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929432590) (lf 104465416306736) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846315699)) (node (node (lf 26939175854089) (lf 9371702677753190219800) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852154917) (lf 738665108095467528) (lf 7852154917) (lf 7852154917)) (node (lf 974937) (lf 7010609514903689986084) (lf 974937) (lf 974937)) (lf 3244301)) (node (node (lf 972878684850651272) (lf 7379562407478526738462) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35738356244511) (lf 13153894412) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810637) (lf 9002866889763781591090) (lf 1810637) (lf 1810637)) (lf 3408207)) (node (node (lf 26940786663461) (lf 11543707692) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 7674692289463813898254) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257865) (lf 837759151089598488)))) (node (node (node (node (lf 1106053) (lf 107213927415852) (lf 1106053) (lf 1106053)) (node (lf 101716705222793) (lf 9371900852629469298742) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729796874249) (lf 8707655917696434176020) (lf 57729796874249) (lf 57729796874249)) (lf 1639370194860933164)) (node (node (lf 6198790635083801870468) (lf 7379472327789397770256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040419471) (lf 116562057658446) (lf 16040419471) (lf 16040419471)) (node (lf 114912858317001) (lf 104466221613116) (lf 114912858317001) (lf 114912858317001)) (lf 16577781943)) (node (node (lf 10403094675) (lf 7822320290746845429784) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 127552476479496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 6936768498711723900970) (lf 5973385241) (lf 5973385241)) (lf 3326245)) (node (node (lf 10551960965571011592206) (lf 1144001175227400222) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200551866551) (lf 1062942977795899404) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990885) (lf 1062977067757174888) (lf 1990885) (lf 1990885)) (lf 3473761))) (node (node (node (lf 4630585349) (lf 12886237248) (lf 4630585349) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 954865383637680186) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769480) (lf 12349374500) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1958123)) (node (node (lf 42332338626571) (lf 7822320286348798918672) (lf 42332338626571) (lf 42332338626571)) (node (lf 11879686289) (lf 1004399483054063624) (lf 11879686289) (lf 11879686289)) (node (lf 15101206729) (lf 129757942218856) (lf 15101206729) (lf 15101206729)) (lf 1144052310303654074)) (node (node (lf 2080579607) (lf 1143997876692516888) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124558541550665754) (lf 1044936277747367944) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761883) (lf 828760199782613040) (lf 761883) (lf 761883)) (lf 3359031)) (node (node (lf 1400995) (lf 105564391079976) (lf 1400995) (lf 1400995)) (node (lf 175926223011888) (lf 882808885621522444) (lf 175926223011888) (lf 175926223011888)) (lf 7315693637) (lf 3211631))) (node (node (node (lf 2617368583) (lf 14228676692) (lf 2617368583) (lf 2617368583)) (node (lf 59927477755949) (lf 112163071557696) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344237589254090412032012) (lf 97867943788586) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906709713)) (node (node (lf 113810124972175) (lf 7084261376612771282968) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 1004399484933111844) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 8707655926492527198244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3187075)) (node (node (lf 10330573011789929414664) (lf 7822239229252087496734) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548349) (lf 792714901499052044) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 8707746005082144538672) (lf 1663131) (lf 1663131)) (lf 3227973)) (node (node (lf 10847144904496058220550) (lf 139649252048936) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681079912863791333380) (lf 127552879132686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449927719) (lf 3408255))) (node (node (node (lf 40134926016521) (lf 83572547584016) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877965025450) (lf 113263120072776) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 8191291231262545068174) (lf 129754184122416) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8121131123)) (node (node (lf 44531361882121) (lf 819738703118647320) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852236821) (lf 846751500762972168) (lf 7852236821) (lf 7852236821)) (node (lf 581655) (lf 8560226089090658467876) (lf 581655) (lf 581655)) (lf 3490065)) (node (node (lf 1269907) (lf 105563719991326) (lf 1269907) (lf 1269907)) (node (lf 69823350956063) (lf 15972810764) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 1062952878501363772) (lf 778271) (lf 778271)) (lf 3539279)) (node (node (lf 57727649128487) (lf 7600896327959819272246) (lf 57727649128487) (lf 57727649128487)) (node (lf 6912860231) (lf 90169885884436) (lf 6912860231) (lf 6912860231)) (lf 15638012073) (lf 13087473688)))) (node (node (node (node (lf 1597573) (lf 900827140072210486) (lf 1597573) (lf 1597573)) (node (lf 8560081976655523119240) (lf 12214796342) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485861384) (lf 846777894948012052) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906726093)) (node (node (lf 7379454317793767399558) (lf 8264961079325340647440) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1071953479747289230) (lf 139651802185806) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123709085573321) (lf 129754989428796) (lf 123709085573321) (lf 123709085573321)) (lf 1693419988264583256)) (node (node (lf 1220629) (lf 8265060162915189489688) (lf 1220629) (lf 1220629)) (node (lf 101717107875993) (lf 6936714436824497684488) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120901705) (lf 6936777505910978658346) (lf 8120901705) (lf 8120901705)) (lf 3309863)) (node (node (lf 86441664369572064459407374) (lf 7527091329569755938856) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 936845484885409804) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1099008063799459948) (lf 1990887) (lf 1990887)) (lf 3162467))) (node (node (node (lf 4630683653) (lf 109964249989192) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 123157785346106) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 127554355527716) (lf 13893214411) (lf 13893214411)) (lf 17114718415)) (node (node (lf 9887797121270329483274) (lf 918813496874467344) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1450153) (lf 122606552645644) (lf 1450153) (lf 1450153)) (node (lf 8265082710607389065360) (lf 6936723459416915230756) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 14093884496544902398014)) (node (node (lf 10671562903) (lf 7084306415907579953182) (lf 10671562903) (lf 10671562903)) (node (lf 138001528627387) (lf 7231970428395444469768) (lf 138001528627387) (lf 138001528627387)) (node (lf 679963) (lf 882806693846089776) (lf 679963) (lf 679963)) (lf 3522871)) (node (node (lf 3020201989) (lf 109962437656616) (lf 3020201989) (lf 3020201989)) (node (lf 12953575601) (lf 1098981670956531724) (lf 12953575601) (lf 12953575601)) (lf 16443580645) (lf 3375481))) (node (node (node (lf 13355786375) (lf 1144037463741677664) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 113262583201856) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472298815690) (lf 107763548586026) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1908945)) (node (node (lf 10671480967) (lf 86871619387416) (lf 10671480967) (lf 10671480967)) (node (lf 837769598262853778) (lf 122607895887910) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470204565) (lf 9002812838871671652388) (lf 134704470204565) (lf 134704470204565)) (lf 3350935)) (node (node (lf 101715094446217) (lf 9371765731446508404766) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575917) (lf 11006148620) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 846777896961278002) (lf 6510321749) (lf 6510321749)) (lf 3375433)) (node (node (lf 15503532199) (lf 105564659515436) (lf 15503532199) (lf 15503532199)) (node (lf 125907840344261) (lf 8560036925811680657422) (lf 125907840344261) (lf 125907840344261)) (lf 15503777959) (lf 3539327))) (node (node (node (lf 92918464454791) (lf 7084261372214724771856) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819243179) (lf 123158724870216) (lf 12819243179) (lf 12819243179)) (node (lf 1712209) (lf 103366038880306) (lf 1712209) (lf 1712209)) (lf 16443654356)) (node (node (lf 10035389073414974177288) (lf 7379535382582227583000) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 34638307680295) (lf 78074452492296) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023641) (lf 828755801064947750) (lf 2023641) (lf 2023641)) (lf 3424537)) (node (node (lf 12550660251) (lf 8265042151815214858270) (lf 12550660251) (lf 12550660251)) (node (lf 69823216672799) (lf 101166075904012) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826975) (lf 936853188446388286) (lf 1826975) (lf 1826975)) (lf 3473749)) (node (node (lf 57727112224777) (lf 102266795671606) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512007) (lf 12349243412) (lf 13490512007) (lf 13490512007)) (lf 7315742763) (lf 819744752982736926)))) (node (node (node (node (lf 1597575) (lf 12215148598) (lf 1597575) (lf 1597575)) (node (lf 10994736873683535806474) (lf 9371810782835944980538) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912455614601) (lf 1062950677062189076) (lf 114912455614601) (lf 114912455614601)) (lf 15906480301)) (node (node (lf 2885804043) (lf 102264245534736) (lf 2885804043) (lf 2885804043)) (node (lf 35737416605737) (lf 1144030862041350228) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573265) (lf 134153170223166) (lf 123709085573265) (lf 123709085573265)) (lf 2056315)) (node (node (lf 10268876947) (lf 113259898847256) (lf 10268876947) (lf 10268876947)) (node (lf 105565532897432) (lf 6936723444023752441864) (lf 105565532897432) (lf 105565532897432)) (node (lf 14564368585) (lf 1044936280029069354) (lf 14564368585) (lf 14564368585)) (lf 3244331)) (node (node (lf 999903581552427150) (lf 7084387486198430908456) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9371810785588751548574) (lf 101167015542796) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925283) (lf 8560172059089269456956) (lf 1925283) (lf 1925283)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 927853686511222860) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 139650460008506) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 93469628776486) (lf 13893197963) (lf 13893197963)) (lf 17114718415)) (node (node (lf 43432789811215) (lf 113259361976336) (lf 43432789811215) (lf 43432789811215)) (node (lf 106114751766697) (lf 14966718512) (lf 106114751766697) (lf 106114751766697)) (node (lf 1745107) (lf 828755800930730020) (lf 1745107) (lf 1745107)) (lf 17114816703)) (node (node (lf 12282159251) (lf 7822176178857304195102) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 8560226073697495678984) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608356753915930) (lf 1098979475960266800) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3375425)) (node (node (lf 125905692598437) (lf 7822347321140702724136) (lf 125905692598437) (lf 125905692598437)) (node (lf 869299194305118384) (lf 1062977062656868364) (lf 869299194305118384) (lf 869299194305118384)) (lf 15906676933) (lf 3473785))) (node (node (node (lf 13356032135) (lf 17047249022) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884139) (lf 1008911877701107776) (lf 130304812884139) (lf 130304812884139)) (node (lf 61028331806735) (lf 134151828045866) (lf 61028331806735) (lf 61028331806735)) (lf 16577896691)) (node (node (lf 1187857) (lf 7084306412609045069848) (lf 1187857) (lf 1187857)) (node (lf 4094058533) (lf 129757338861676) (lf 4094058533) (lf 4094058533)) (node (lf 9002984002601856041108) (lf 1044936279626416164) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227913)) (node (node (lf 972861642219094152) (lf 8264979101420431556638) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 11945787404) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 1098979476094484530) (lf 15101305037) (lf 15101305037)) (lf 3539273)) (node (node (lf 15503646887) (lf 113261241024556) (lf 15503646887) (lf 15503646887)) (node (lf 117111747289221) (lf 846777894545358862) (lf 117111747289221) (lf 117111747289221)) (lf 13282196222757368004680) (lf 13087408144))) (node (node (node (lf 110512261111943) (lf 711647914015047696) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040468647) (lf 113263388508236) (lf 16040468647) (lf 16040468647)) (node (lf 53331750412361) (lf 12617973820) (lf 53331750412361) (lf 53331750412361)) (lf 2023543)) (node (node (lf 114908697059465) (lf 102264782405656) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015777091763) (lf 93467615510536) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023623) (lf 1044936279760633894) (lf 2023623) (lf 2023623)) (lf 3359007)) (node (node (lf 14832607381) (lf 927828392710619166) (lf 14832607381) (lf 14832607381)) (node (lf 140200686117051) (lf 1098968476816801804) (lf 140200686117051) (lf 140200686117051)) (node (lf 12986944728738600517712) (lf 936856486981271620) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424599)) (node (node (lf 92919941079177) (lf 105565330604086) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 134150351650836) (lf 44535120453701) (lf 44535120453701)) (lf 15906726091) (lf 10940039198))))) (node (node (node (node (node (lf 90117) (lf 1008913530189774888) (lf 90117) (lf 90117)) (node (lf 101716168319113) (lf 113261912113206) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 828755799856988180) (lf 57729796874309) (lf 57729796874309)) (lf 15772246187)) (node (node (lf 110511187435657) (lf 7822176171160722800656) (lf 110511187435657) (lf 110511187435657)) (node (lf 11476983951) (lf 1144026463994839116) (lf 11476983951) (lf 11476983951)) (node (lf 53331750395921) (lf 15839199340) (lf 53331750395921) (lf 53331750395921)) (lf 16577880247)) (node (node (lf 936845489248256136) (lf 105563317338136) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7010591510958326464662) (lf 104462731952136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288981) (lf 8560226090190170095654) (lf 6510288981) (lf 6510288981)) (lf 3178789)) (node (node (lf 120958896783508) (lf 123155906297886) (lf 120958896783508) (lf 120958896783508)) (node (lf 140200686117023) (lf 792726996127137804) (lf 140200686117023) (lf 140200686117023)) (node (lf 106994141370981130044981282) (lf 1044949475108126800) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 12483584058) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102815948431499) (lf 112162668904506) (lf 102815948431499) (lf 102815948431499)) (node (lf 7969930299079227113608) (lf 93469494558756) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1648378493627318350)) (node (node (lf 13624500363) (lf 9371810759746200797200) (lf 13624500363) (lf 13624500363)) (node (lf 1369129474381381648) (lf 17046683768) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 15101206733) (lf 127557308317776) (lf 15101206733) (lf 15101206733)) (lf 17114816699)) (node (node (lf 14295408773) (lf 1008889887468552216) (lf 14295408773) (lf 14295408773)) (node (lf 34638710399019) (lf 8707655911099364409352) (lf 34638710399019) (lf 34638710399019)) (node (lf 778333) (lf 8560226092389193351210) (lf 778333) (lf 778333)) (lf 3326257)) (node (node (lf 417827) (lf 7822284270745919422504) (lf 417827) (lf 417827)) (node (lf 175926223028284) (lf 129754720993292) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852597349) (lf 9003074060844199149628) (lf 7852597349) (lf 7852597349)) (lf 3309933))) (node (node (node (lf 1006706695) (lf 13691805772) (lf 1006706695) (lf 1006706695)) (node (lf 26941055082509) (lf 7600977398250670227520) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 127554489745446) (lf 44535388872717) (lf 44535388872717)) (lf 1958097)) (node (node (lf 87420906365063) (lf 1143993478646005776) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751733905) (lf 16376291444) (lf 106114751733905) (lf 106114751733905)) (node (lf 64327135043605) (lf 828759099465662500) (lf 64327135043605) (lf 64327135043605)) (lf 17114603713)) (node (node (lf 1261021641035644936) (lf 94568603549726) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9224227824150619963546) (lf 846754799297871884) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826971) (lf 8781496952580097933360) (lf 1826971) (lf 1826971)) (lf 3547567)) (node (node (lf 1026915284114751620) (lf 123156577386536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 96766553096206) (lf 1663171) (lf 1663171)) (lf 9003074085041038983332) (lf 3416479))) (node (node (node (lf 22541666164741) (lf 7822104113566684741648) (lf 22541666164741) (lf 22541666164741)) (node (lf 846773498580123812) (lf 112163608428616) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912858300559) (lf 107763951239216) (lf 114912858300559) (lf 114912858300559)) (lf 9224480056519836713138)) (node (node (lf 44531361898505) (lf 7379472332187444281368) (lf 44531361898505) (lf 44531361898505)) (node (lf 7852154901) (lf 747672307484426248) (lf 7852154901) (lf 7852154901)) (node (lf 729111) (lf 7674692301558441803812) (lf 729111) (lf 729111)) (lf 3293453)) (node (node (lf 1269787) (lf 7527136360068471586846) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 13959299084) (lf 69823350956091) (lf 69823350956091)) (node (lf 794719) (lf 855787295641944124) (lf 794719) (lf 794719)) (lf 3440975)) (node (node (lf 22542605918217) (lf 1144008871808794668) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 7674728318260832927758) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257833) (lf 918841536568459288)))) (node (node (node (node (lf 1138821) (lf 11544059948) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 1008906380142968886) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135164195684672269221896) (lf 828760197903564820) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13429720636300764741676)) (node (node (lf 7379382255801213173892) (lf 94567664025616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819161231) (lf 123159127523406) (lf 12819161231) (lf 12819161231)) (node (lf 123709085573325) (lf 107764756545596) (lf 123709085573325) (lf 123709085573325)) (lf 1144050111280365750)) (node (node (lf 12013707411) (lf 8265042148516679974936) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 129751499767816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 8707655929791062081578) (lf 6510288969) (lf 6510288969)) (lf 3162407)) (node (node (lf 10551960982613777399830) (lf 139648580960286) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325087) (lf 101166881308684) (lf 12819325087) (lf 12819325087)) (node (lf 1876163) (lf 1071984267011932264) (lf 1876163) (lf 1876163)) (lf 3490145))) (node (node (node (lf 1409392645) (lf 13087801408) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 116560715481146) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 103365099356196) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 17114718439)) (node (node (lf 42334217707533) (lf 8265042144118633463824) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450157) (lf 679948) (lf 1450157) (lf 1450157)) (node (lf 123709085524113) (lf 134155988795496) (lf 123709085524113) (lf 123709085524113)) (lf 2089087)) (node (node (lf 3691192343) (lf 139648178307096) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 1062950676256882696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778315) (lf 6936777509209513541680) (lf 778315) (lf 778315)) (lf 3408183)) (node (node (lf 1466531) (lf 9371810772940340330536) (lf 1466531) (lf 1466531)) (node (lf 106115691421881) (lf 936852081955274764) (lf 106115691421881) (lf 106115691421881)) (lf 7852564549) (lf 3342703))) (node (node (node (lf 9597689991) (lf 123158389522528) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 9371864829330008408128) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132676) (lf 12349423658) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906709681)) (node (node (lf 13892722831) (lf 7379409281792660979736) (lf 13892722831) (lf 13892722831)) (node (lf 3959873587) (lf 116010826104868) (lf 3959873587) (lf 3959873587)) (node (lf 102762974708232082422267924) (lf 9002803831672416895012) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3195139)) (node (node (lf 1261056275853262856) (lf 8264961087021922041886) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4362575931) (lf 101165002031116) (lf 4362575931) (lf 4362575931)) (node (lf 2056347) (lf 9002947953457562779696) (lf 2056347) (lf 2056347)) (lf 3293509)) (node (node (lf 88859811120682653817520134) (lf 7822239236948668891180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 134149948997646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577798375) (lf 3441023))) (node (node (node (lf 40134926082057) (lf 6198817656675055681552) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062952877763674276) (lf 9371873840927309676616) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8781650092566125297806) (lf 130853695766576) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8121131093)) (node (node (lf 44533509398541) (lf 100065759117336) (lf 44533509398541) (lf 44533509398541)) (node (lf 7852040213) (lf 1044909887320064008) (lf 7852040213) (lf 7852040213)) (node (lf 974871) (lf 8781587017975575740452) (lf 974871) (lf 974871)) (lf 3522833)) (node (node (lf 1269899) (lf 9371810767442782191646) (lf 1269899) (lf 1269899)) (node (lf 34638576148511) (lf 16375513100) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843423) (lf 1071960077756121148) (lf 1843423) (lf 1843423)) (lf 3244369)) (node (node (lf 57727112241161) (lf 7822257256844736544822) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 93468420816916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1049465172316979368) (lf 1144003925751349272)))) (node (node (node (node (lf 1138823) (lf 918841538581725238) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034123400) (lf 1144014369366933558) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614661) (lf 855785094202769428) (lf 114912455614661) (lf 114912455614661)) (lf 15906726061)) (node (node (lf 7379454317793767399556) (lf 100065222246416) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1071961176731369614) (lf 1008922872817385556) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 14027448521) (lf 130854501072956) (lf 14027448521) (lf 14027448521)) (lf 13872496543863466164312)) (node (node (lf 46730922074131) (lf 112160387203096) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115288604825) (lf 8707601867903835865096) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973286937) (lf 8707664936990316838954) (lf 5973286937) (lf 5973286937)) (lf 3326247)) (node (node (lf 999886538786652302) (lf 7822239234749645635624) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325175) (lf 1044931877552914444) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 8707718990081450033212) (lf 1892547) (lf 1892547)) (lf 3309923))) (node (node (node (lf 4630814725) (lf 13422362659) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416811) (lf 9371954898024021098554) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772262603) (lf 129753378816036) (lf 15772262603) (lf 15772262603)) (lf 2089199)) (node (node (lf 9887797121270128132100) (lf 112159850332176) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953460881) (lf 14966784012) (lf 12953460881) (lf 12953460881)) (node (lf 696403) (lf 7674593222366639472676) (lf 696403) (lf 696403)) (lf 14093884496544365527102)) (node (node (lf 10268893319) (lf 7379454321087469649950) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648939) (lf 7674692286165279014920) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007691) (lf 936849889374634032) (lf 1007691) (lf 1007691)) (lf 3359035)) (node (node (lf 6778363941) (lf 9371846801737359360040) (lf 6778363941) (lf 6778363941)) (node (lf 12953559225) (lf 1062957271447273484) (lf 12953559225) (lf 12953559225)) (lf 15638241477) (lf 3408249))) (node (node (node (lf 10134610055) (lf 1335416) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723149) (lf 9371873836529263165504) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062970472097464516) (lf 114360618450986) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1908913)) (node (node (lf 13892706439) (lf 9371657641756916432920) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376620322978) (lf 122607895969840) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9003002018649834406084) (lf 846777896021753892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3514795)) (node (node (lf 119307280490633) (lf 7084387480700872769566) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115557187757) (lf 11140382732) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510321741) (lf 882806693980307506) (lf 6510321741) (lf 6510321741)) (lf 3408201)) (node (node (lf 100616656707719) (lf 109962706092076) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377215173) (lf 828755799454334990) (lf 125908377215173) (lf 125908377215173)) (lf 9076870068535266164902) (lf 878301992559493136))) (node (node (node (lf 110510650499207) (lf 7379409277394614468624) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879669903) (lf 9371954905720602493000) (lf 11879669903) (lf 11879669903)) (node (lf 44535523156041) (lf 104465550524466) (lf 44535523156041) (lf 44535523156041)) (lf 134706416615636)) (node (node (lf 10035389090457605750796) (lf 7600896311467144855576) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11437512784544503578646) (lf 6936615357632695353352) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777815) (lf 828759099599880230) (lf 1777815) (lf 1777815)) (lf 3473689)) (node (node (lf 12550627475) (lf 109961766567966) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405495) (lf 846766893925957644) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 1044939579503476798) (lf 1843297) (lf 1843297)) (lf 3490133)) (node (node (lf 57727649128457) (lf 9371783759039157452854) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503843527) (lf 103364025614356) (lf 15503843527) (lf 15503843527)) (lf 7449960491) (lf 878301993499017246)))) (node (node (node (node (lf 1204363) (lf 13087719478) (lf 1204363) (lf 1204363)) (node (lf 10994736881380117200906) (lf 7822320309438543102010) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107132035269) (lf 1098979474081218580) (lf 128107132035269) (lf 128107132035269)) (lf 1067481769849749676)) (node (node (lf 10403045515) (lf 7379562399781945344016) (lf 10403045515) (lf 10403045515)) (node (lf 35737416605713) (lf 139652204838996) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448465) (lf 114362363281476) (lf 14027448465) (lf 14027448465)) (lf 8523833459)) (node (node (lf 14295408787) (lf 8265096191712208519192) (lf 14295408787) (lf 14295408787)) (node (lf 101717040758936) (lf 8781397851398063046664) (lf 101717040758936) (lf 101717040758936)) (node (lf 14564368537) (lf 1062950678538584106) (lf 14564368537) (lf 14564368537)) (lf 3326251)) (node (node (lf 8191210140077751713934) (lf 102265856147496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 103366441533452) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 8707746011679214305340) (lf 1990851) (lf 1990851)) (lf 3342697))) (node (node (node (lf 11074183301) (lf 954875282128011340) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898317) (lf 8265042170506912530496) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634004080183119200394) (lf 96768163708966) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1958125)) (node (node (lf 9961593089371192508422) (lf 116557896908816) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318390276241) (lf 1507411) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728707) (lf 6936741473815424745508) (lf 1728707) (lf 1728707)) (lf 17114783935)) (node (node (lf 10671546503) (lf 8264898036627138740254) (lf 10671546503) (lf 10671546503)) (node (lf 138001394393259) (lf 9002947931467330224136) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810643) (lf 7231970450385677025328) (lf 1810643) (lf 1810643)) (lf 3440961)) (node (node (lf 774711505958748292) (lf 113260972589096) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 565315) (lf 1099008059235991564) (lf 565315) (lf 565315)) (lf 15906676901) (lf 3506553))) (node (node (node (lf 7305658333200028598407) (lf 6346364587667236257808) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915728511141) (lf 123158187999296) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465414) (lf 97868346441776) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16846332147)) (node (node (lf 9346855575561) (lf 7822176175558769311768) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094058517) (lf 134154580066420) (lf 4094058517) (lf 4094058517)) (node (lf 9003002017000365523092) (lf 1062950678135930916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293449)) (node (node (lf 972878684850667668) (lf 837756400163045406) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105565801365676) (lf 1507340) (lf 105565801365676) (lf 105565801365676)) (node (lf 1843421) (lf 8707709977384637136946) (lf 1843421) (lf 1843421)) (lf 3391821)) (node (node (lf 127005875298439) (lf 8265096202707324796972) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172896167502018) (lf 1044936278150021134) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13282196222757368004648) (lf 1144021517400522768))) (node (node (node (lf 84122371432581) (lf 86871082516496) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819243151) (lf 9371873843126332932172) (lf 12819243151) (lf 12819243151)) (node (lf 44535523123217) (lf 12752191550) (lf 44535523123217) (lf 44535523123217)) (lf 8523817079)) (node (node (lf 96766755192968) (lf 9371783742546483036184) (lf 96766755192968) (lf 96766755192968)) (node (lf 101717107957927) (lf 96766150443016) (lf 101717107957927) (lf 101717107957927)) (node (lf 1630359) (lf 1062950678270148646) (lf 1630359) (lf 1630359)) (lf 3440927)) (node (node (lf 12617728148) (lf 113260301500446) (lf 12617728148) (lf 12617728148)) (node (lf 12953575607) (lf 792724797103849484) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 1044942878038360132) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473751)) (node (node (lf 128104447402149) (lf 9371810780636921724982) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 6567779561946705330196) (lf 57729259987013) (lf 57729259987013)) (lf 15906726059) (lf 13087522846))))) (node (node (node (node (node (lf 90119) (lf 13087604776) (lf 90119) (lf 90119)) (node (lf 128105521160357) (lf 954863184614424630) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 828759098391920660) (lf 44535120437257) (lf 44535120437257)) (lf 9224444023324234301610)) (node (node (lf 110512261177481) (lf 92368640737296) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040419495) (lf 139651667968076) (lf 16040419495) (lf 16040419495)) (node (lf 53331750363153) (lf 15973417070) (lf 53331750363153) (lf 53331750363153)) (lf 17114783975)) (node (node (lf 114361021636744) (lf 9371810764144247308312) (lf 114361021636744) (lf 114361021636744)) (node (lf 9076653869361651925158) (lf 107761266884616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 8781695105466144456742) (lf 5973385289) (lf 5973385289)) (lf 3195173)) (node (node (lf 14765490324) (lf 9371954882630858309662) (lf 14765490324) (lf 14765490324)) (node (lf 12819325111) (lf 101166478606348) (lf 12819325111) (lf 12819325111)) (node (lf 1892581) (lf 1062963873617641552) (lf 1892581) (lf 1892581)) (lf 3408225))) (node (node (node (lf 872488965) (lf 13087752250) (lf 872488965) (lf 872488965)) (node (lf 12550758539) (lf 113262180548666) (lf 12550758539) (lf 12550758539)) (node (lf 8560226109437932765320) (lf 96768029491236) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17114718443)) (node (node (lf 909820593553129611) (lf 7527172381168909221904) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11879686313) (lf 1004392885984198664) (lf 11879686313) (lf 11879686313)) (node (lf 123709085556881) (lf 129756331606096) (lf 123709085556881) (lf 123709085556881)) (lf 16846315707)) (node (node (lf 954846693886673028) (lf 123155503644696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33539064487979) (lf 846777894142705672) (lf 33539064487979) (lf 33539064487979)) (node (lf 761931) (lf 8781695107665167712298) (lf 761931) (lf 761931)) (lf 3391797)) (node (node (lf 1351843) (lf 8265006128515753967656) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 130854232637452) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258181) (lf 8707908152260916215888) (lf 7047258181) (lf 7047258181)) (lf 3342701))) (node (node (node (lf 2617319431) (lf 13826023502) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416805) (lf 8265060184905422045248) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 129753513033766) (lf 59928820162573) (lf 59928820162573)) (lf 1958065)) (node (node (lf 9731956871) (lf 139647641436176) (lf 9731956871) (lf 9731956871)) (node (lf 11879653521) (lf 16376389748) (lf 11879653521) (lf 11879653521)) (node (lf 102762974726248130400632900) (lf 6936768495413189017636) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1843393)) (node (node (lf 10330573011789929414664) (lf 6863008537417445982238) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224218816401005428890) (lf 9932275724) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728667) (lf 9002857881465015205936) (lf 1728667) (lf 1728667)) (lf 3178821)) (node (node (lf 1368103) (lf 11275272232) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 107761669537806) (lf 1613893) (lf 1613893)) (lf 7449944167) (lf 3359103))) (node (node (node (lf 22541666230281) (lf 8264825971336519286800) (lf 22541666230281) (lf 22541666230281)) (node (lf 8707709976289488486564) (lf 9371864833728054919240) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532717199) (lf 114361021104176) (lf 131405532717199) (lf 131405532717199)) (lf 2007157)) (node (node (lf 44533509398543) (lf 94568200896536) (lf 44533509398543) (lf 44533509398543)) (node (lf 4093943829) (lf 792708304429219848) (lf 4093943829) (lf 4093943829)) (node (lf 778263) (lf 8707709969688055742500) (lf 778263) (lf 778263)) (lf 3326223)) (node (node (lf 3959676955) (lf 7600923336363444011038) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211743) (lf 15570108428) (lf 35738356211743) (lf 35738356211743)) (node (lf 778319) (lf 882808893406216252) (lf 778319) (lf 778319)) (lf 3457359)) (node (node (lf 57727112241189) (lf 139649520484396) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 9002947934765865107470) (lf 1630279) (lf 1630279)) (lf 15638241481) (lf 107212585238552)))) (node (node (node (node (lf 1204357) (lf 13087637548) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 123157516910646) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135754527523827993837576) (lf 6936777493816350752788) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 13429720636300764741676)) (node (node (lf 7379454313395251101828) (lf 6863008529720864587792) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040583335) (lf 13825409102) (lf 16040583335) (lf 16040583335)) (node (lf 14027448525) (lf 114361826410556) (lf 14027448525) (lf 14027448525)) (lf 13872496543863466164312)) (node (node (lf 12013723795) (lf 900803496411463704) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719529) (lf 130851011411976) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120967257) (lf 9002803834970951778346) (lf 8120967257) (lf 8120967257)) (lf 3211559)) (node (node (lf 10551960982613777399822) (lf 94569274638376) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325179) (lf 846773490995822604) (lf 17114325179) (lf 17114325179)) (node (lf 1876131) (lf 1099005864776204392) (lf 1876131) (lf 1876131)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 918844288233209928) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 9371900854828492554298) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 107763145932836) (lf 5302231115) (lf 5302231115)) (lf 16040911055)) (node (node (lf 9887797105876965343236) (lf 900799098364952592) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12953460905) (lf 1728524) (lf 12953460905) (lf 12953460905)) (node (lf 14027399313) (lf 134156257230956) (lf 14027399313) (lf 14027399313)) (lf 69827243663423)) (node (node (lf 3691241495) (lf 6715371534432717832222) (lf 3691241495) (lf 3691241495)) (node (lf 105016045559987) (lf 1098979473275912200) (lf 105016045559987) (lf 105016045559987)) (node (lf 680011) (lf 846777896827060272) (lf 680011) (lf 680011)) (lf 3424567)) (node (node (lf 1351717) (lf 7600959370658021179432) (lf 1351717) (lf 1351717)) (node (lf 12953575613) (lf 1044938474622779404) (lf 12953575613) (lf 12953575613)) (lf 6778560549) (lf 3482023))) (node (node (node (lf 10134560903) (lf 15033720928) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 8265069192104676802624) (lf 33538124849165) (lf 33538124849165)) (node (lf 990906280989769924) (lf 103365502009386) (lf 990906280989769924) (lf 990906280989769924)) (lf 1941713)) (node (node (lf 10671480971) (lf 7600770210677578252312) (lf 10671480971) (lf 10671480971)) (node (lf 133603213631667) (lf 122607895871524) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311307415701) (lf 828760198977306660) (lf 119311307415701) (lf 119311307415701)) (lf 3252619)) (node (node (lf 1261056275853246472) (lf 819742001653530654) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 35738222026797) (lf 846758097832804364) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956932425629850) (lf 8707908134668730171440) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3342661)) (node (node (lf 12282306727) (lf 100067101294636) (lf 12282306727) (lf 12282306727)) (node (lf 97926681115943859833552900) (lf 828752500919402510) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15638257863) (lf 3473791))) (node (node (node (lf 79791760605864921497911300) (lf 6715326490739862650896) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062952877965025444) (lf 8265096218100487585864) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8781650092566125265038) (lf 134152230699056) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 134706416615636)) (node (node (lf 44533509398537) (lf 9371765728147973521432) (lf 44533509398537) (lf 44533509398537)) (node (lf 1387172460931350548) (lf 1062924286097981448) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 103367511432038938879508502) (lf 8781695104366632828964) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3375385)) (node (node (lf 1532059) (lf 7600959365160463040542) (lf 1532059) (lf 1532059)) (node (lf 69823216705591) (lf 765702099425329164) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827023) (lf 1098981675520393276) (lf 1827023) (lf 1827023)) (lf 3375445)) (node (node (lf 26940786647049) (lf 8264979114614571089974) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893181639) (lf 96766955749396) (lf 13893181639) (lf 13893181639)) (lf 1925227) (lf 1144021517937393688)))) (node (node (node (node (lf 1204359) (lf 954870335600754742) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034107016) (lf 139650191573046) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147973) (lf 882806691967041556) (lf 128106595147973) (lf 128106595147973)) (lf 15906676941)) (node (node (lf 1006739467) (lf 7084387473004291375120) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176731336846) (lf 123159530176596) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858284177) (lf 134153036005436) (lf 114912858284177) (lf 114912858284177)) (lf 1693419988264484952)) (node (node (lf 5704425491) (lf 9371864807339775852568) (lf 5704425491) (lf 5704425491)) (node (lf 864792845495894168) (lf 8781388844198808289288) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8120901657) (lf 846777896424407082) (lf 8120901657) (lf 8120901657)) (lf 3162411)) (node (node (lf 999903581552459926) (lf 100066832859176) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200551833759) (lf 1062946276330831884) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990891) (lf 9002866895261339729980) (lf 1990891) (lf 1990891)) (lf 3178857))) (node (node (node (lf 10000343173) (lf 13422362691) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898341) (lf 12483231802) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980235) (lf 130852890460196) (lf 13758980235) (lf 13758980235)) (lf 1958095)) (node (node (lf 9887797121270329483268) (lf 8265069165716397735952) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1581233) (lf 14966439950) (lf 1581233) (lf 1581233)) (node (lf 680003) (lf 8781397866791225835556) (lf 680003) (lf 680003)) (lf 14093884494345342271550)) (node (node (lf 12282175639) (lf 7527028273677414498334) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648923) (lf 8560136001704948105224) (lf 103916399648923) (lf 103916399648923)) (node (lf 614427) (lf 1044936280431722544) (lf 614427) (lf 614427)) (lf 3391803)) (node (node (lf 88255274378863047984037892) (lf 7600977385056530694184) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559217) (lf 1062963868517138444) (lf 12953559217) (lf 12953559217)) (lf 15638241445) (lf 3424633))) (node (node (node (lf 11208351879) (lf 1597560) (lf 11208351879) (lf 11208351879)) (node (lf 103915460059301) (lf 116561118134336) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970472298815684) (lf 127554758180906) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 1712305)) (node (node (lf 13892837519) (lf 6715371531134182948888) (lf 13892837519) (lf 13892837519)) (node (lf 1089971177395601554) (lf 116010826219570) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8117540287063797563540) (lf 855785095276511268) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3547567)) (node (node (lf 119309428007061) (lf 7379535385880762466334) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559227) (lf 11408850956) (lf 12953559227) (lf 12953559227)) (node (lf 6241820749) (lf 936849889508851762) (lf 6241820749) (lf 6241820749)) (lf 3424585)) (node (node (lf 127005875314855) (lf 112161729380396) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111478853765) (lf 8560054940210190172174) (lf 117111478853765) (lf 117111478853765)) (lf 1908841) (lf 837759150552727568))) (node (node (node (lf 92919001325703) (lf 7526983229984559317008) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819243175) (lf 13422755912) (lf 12819243175) (lf 12819243175)) (node (lf 53331750412365) (lf 114361155321906) (lf 53331750412365) (lf 53331750412365)) (lf 134706416615636)) (node (node (lf 10035389090457605750792) (lf 8264979098121896673304) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11437512780695877238806) (lf 90169080578056) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728711) (lf 6936768496512700645414) (lf 1728711) (lf 1728711)) (lf 3490073)) (node (node (lf 12550627467) (lf 7600977379558972555294) (lf 12550627467) (lf 12550627467)) (node (lf 12953575611) (lf 936838887815544844) (lf 12953575611) (lf 12953575611)) (node (lf 53332555800657) (lf 1071961177267748926) (lf 53332555800657) (lf 53332555800657)) (lf 3539285)) (node (node (lf 97318121824421) (lf 7527136373262611120182) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893165191) (lf 114359142055956) (lf 13893165191) (lf 13893165191)) (lf 16040960235) (lf 864780749256523806)))) (node (node (node (node (lf 1335435) (lf 1144021519950659638) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 8265042167208377647162) (lf 12550774955) (lf 12550774955)) (node (lf 114912455598217) (lf 8707709960891962720276) (lf 114912455598217) (lf 114912455598217)) (lf 1957999)) (node (node (lf 11476787339) (lf 8265006115321614434320) (lf 11476787339) (lf 11476787339)) (node (lf 35737416572945) (lf 15033368672) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085556937) (lf 127556503011396) (lf 123709085556937) (lf 123709085556937)) (lf 8523833403)) (node (node (lf 10268876933) (lf 954846691940007960) (lf 10268876933) (lf 10268876933)) (node (lf 105565532782744) (lf 828755799051681800) (lf 105565532782744) (lf 105565532782744)) (node (lf 15101272265) (lf 1098979475557613610) (lf 15101272265) (lf 15101272265)) (lf 3178801)) (node (node (lf 303139) (lf 9371783751342576058408) (lf 303139) (lf 303139)) (node (lf 35738356260913) (lf 104465953177612) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990819) (lf 8781532987974186729532) (lf 1990819) (lf 1990819)) (lf 3178861))) (node (node (node (lf 13221666949) (lf 954875284275494988) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723179) (lf 900825486644019264) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679437) (lf 12349390886) (lf 1679437) (lf 1679437)) (lf 16040960209)) (node (node (lf 87420906365067) (lf 123154966773776) (lf 87420906365067) (lf 87420906365067)) (node (lf 106114751766673) (lf 1507423) (lf 106114751766673) (lf 106114751766673)) (node (lf 1990867) (lf 7674611236765148987428) (lf 1990867) (lf 1990867)) (lf 9408965512754617893054)) (node (node (lf 12282224791) (lf 756691606870229022) (lf 12282224791) (lf 12282224791)) (node (lf 7010609527555859234970) (lf 8781695088973470040072) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810635) (lf 7674692308155511570480) (lf 1810635) (lf 1810635)) (lf 3473729)) (node (node (lf 1026915284316102818) (lf 9371873823335123632168) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 614467) (lf 81373390077966) (lf 614467) (lf 614467)) (lf 16443547845) (lf 3539321))) (node (node (node (lf 1122313) (lf 6715299469142098378768) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 12885884992) (lf 130304007577765) (lf 130304007577765)) (node (lf 100948774286038799349235726) (lf 12349472816) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16443662515)) (node (node (lf 26939175854093) (lf 756688308335345688) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852236851) (lf 134155385372788) (lf 7852236851) (lf 7852236851)) (node (lf 778329) (lf 1071957877390688292) (lf 778329) (lf 778329)) (lf 3178765)) (node (node (lf 7969822186296669536392) (lf 102265185058846) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564735) (lf 12616957964) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 9002857882564526833714) (lf 14832804045) (lf 14832804045)) (lf 3457357)) (node (node (lf 8486322021408760414342) (lf 116559775957036) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 1062950676659535886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13282128667113555558440) (lf 878288798956634136))) (node (node (node (lf 92918464454789) (lf 9371657637358869921808) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040583345) (lf 116561923440716) (lf 16040583345) (lf 16040583345)) (node (lf 53331750412305) (lf 13154844740) (lf 53331750412305) (lf 53331750412305)) (lf 8121147447)) (node (node (lf 114358941237384) (lf 7379562404179991855128) (lf 114358941237384) (lf 114358941237384)) (node (lf 135802102669491) (lf 97865662087176) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023575) (lf 1098979475289178150) (lf 2023575) (lf 2023575)) (lf 3473695)) (node (node (lf 14765211796) (lf 9371873817837565493278) (lf 14765211796) (lf 14765211796)) (node (lf 106115691372703) (lf 101166210138124) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348688) (lf 1062957276547874884) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3539287)) (node (node (lf 101716705222821) (lf 8265042165009354391606) (lf 101716705222821) (lf 101716705222821)) (node (lf 40136939708425) (lf 828752501322055700) (lf 40136939708425) (lf 40136939708425)) (lf 16846282987) (lf 1144021518340046878))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144021519011135528) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 116560447045686) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 6936768486617095995412) (lf 57729259970569) (lf 57729259970569)) (lf 1941613)) (node (node (lf 110512261243017) (lf 9371702673355143708688) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819193999) (lf 8265096221399022469198) (lf 12819193999) (lf 12819193999)) (node (lf 12396576851988690042896) (lf 16376070260) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17114783927)) (node (node (lf 10134659219) (lf 7600959361861928157208) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 114358336749576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 828759099868315690) (lf 8120901717) (lf 8120901717)) (lf 3227941)) (node (node (lf 1302559) (lf 10604183582) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 846770192460890124) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925349) (lf 1098992670636671056) (lf 1925349) (lf 1925349)) (lf 3440993))) (node (node (node (lf 1409359877) (lf 918839888039215168) (lf 1409359877) (lf 1409359877)) (node (lf 15772115115) (lf 8265096210403906191418) (lf 15772115115) (lf 15772115115)) (node (lf 8560262138234951729288) (lf 97867541135396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040943823)) (node (node (lf 24740152582155) (lf 7600959357463881646096) (lf 24740152582155) (lf 24740152582155)) (node (lf 12953460909) (lf 1004393985495842824) (lf 12953460909) (lf 12953460909)) (node (lf 14027432081) (lf 134154378182736) (lf 14027432081) (lf 14027432081)) (lf 16846250171)) (node (node (lf 1237015) (lf 10201530392) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 855785093397463048) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007709) (lf 9003074050948594499626) (lf 1007709) (lf 1007709)) (lf 3522869)) (node (node (lf 1368227) (lf 864783495485456424) (lf 1368227) (lf 1368227)) (node (lf 175926223028272) (lf 134152767569932) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258149) (lf 8781713156148537688168) (lf 7047258149) (lf 7047258149)) (lf 3162479))) (node (node (node (lf 4764803079) (lf 14228414548) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350157) (lf 918839885153534016) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928551661581) (lf 96768432144426) (lf 59928551661581) (lf 59928551661581)) (lf 1941737)) (node (node (lf 10671497359) (lf 6198817661073102192664) (lf 10671497359) (lf 10671497359)) (node (lf 12953460881) (lf 1004393987374891044) (lf 12953460881) (lf 12953460881)) (node (lf 102762089264516544363790356) (lf 7674638258362913259556) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17047486656)) (node (node (lf 1261056275853262868) (lf 7084369466302363254814) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9224227823600260169882) (lf 738671705165299724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056395) (lf 7674701315354766327856) (lf 2056395) (lf 2056395)) (lf 3195205)) (node (node (lf 10847144912192706764834) (lf 1144006672785539112) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 46734412161093) (lf 114358739402766) (lf 46734412161093) (lf 46734412161093)) (lf 7047274535) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 684626316250775568) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062946280693907620) (lf 8265069196502723313736) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781650092566125297862) (lf 127555160834096) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66528306159701)) (node (node (lf 26939175837705) (lf 7527091320773662916632) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852236837) (lf 101164196659208) (lf 7852236837) (lf 7852236837)) (node (lf 974919) (lf 9002857874867945439268) (lf 974919) (lf 974919)) (lf 3457297)) (node (node (lf 1302683) (lf 8265006123018195828766) (lf 1302683) (lf 1302683)) (node (lf 69823350956087) (lf 15838576652) (lf 69823350956087) (lf 69823350956087)) (node (lf 1040479) (lf 936852088934760508) (lf 1040479) (lf 1040479)) (lf 3490127)) (node (node (lf 26940786663433) (lf 7084387493895012302902) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198343) (lf 8707908115977032499214) (lf 5302198343) (lf 5302198343)) (lf 15638241449) (lf 10939990040)))) (node (node (node (node (lf 1335429) (lf 837769597188259894) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123428) (lf 9371954895824997842998) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877768) (lf 9002812830075578630164) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1639370194458083372)) (node (node (lf 7379454317793297612932) (lf 7822239221555506102288) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176731369638) (lf 1144027563506466894) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858316945) (lf 127555966140476) (lf 114912858316945) (lf 114912858316945)) (lf 1693419988264583272)) (node (node (lf 12013756563) (lf 109961363914776) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719513) (lf 134149546344456) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288921) (lf 828760199379959850) (lf 6510288921) (lf 6510288921)) (lf 3227943)) (node (node (lf 10551960982613777367054) (lf 7379517376979811090472) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551866527) (lf 882802288551657484) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925351) (lf 1071986466035187820) (lf 1925351) (lf 1925351)) (lf 3539297))) (node (node (node (lf 4630618117) (lf 927851487487967304) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350187) (lf 1008908579166224442) (lf 33538393350187) (lf 33538393350187)) (node (lf 7181279307) (lf 114360215797796) (lf 7181279307) (lf 7181279307)) (lf 1958119)) (node (node (lf 81000834017446539126980612) (lf 109960827043856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879653521) (lf 1826828) (lf 11879653521) (lf 11879653521)) (node (lf 15101206673) (lf 828753601907441700) (lf 15101206673) (lf 15101206673)) (lf 14093884496544902529118)) (node (node (lf 10268893331) (lf 6862945487022662680606) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559979) (lf 7010609499510527197192) (lf 105016045559979) (lf 105016045559979)) (node (lf 1007699) (lf 855785096081817648) (lf 1007699) (lf 1007699)) (lf 3506487)) (node (node (lf 3020234789) (lf 7822320299542938452008) (lf 3020234789) (lf 3020234789)) (node (lf 12953575609) (lf 1062952873400696844) (lf 12953575609) (lf 12953575609)) (lf 15906709733) (lf 3252619))) (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723173) (lf 927847084408291392) (lf 59927477723173) (lf 59927477723173)) (node (lf 1062963875027697860) (lf 104465013653546) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1941681)) (node (node (lf 13892706443) (lf 8264852997332330070040) (lf 13892706443) (lf 13892706443)) (node (lf 133602945163411) (lf 1004399485067329574) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206549) (lf 6936777502612443775012) (lf 134705007206549) (lf 134705007206549)) (lf 3293443)) (node (node (lf 101715094462613) (lf 100066161770526) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094124077) (lf 1062930883167813644) (lf 4094124077) (lf 4094124077)) (node (lf 1810525) (lf 9003074054247129382960) (lf 1810525) (lf 1810525)) (lf 3293511)) (node (node (lf 11342766215) (lf 102266124582956) (lf 11342766215) (lf 11342766215)) (node (lf 117111747322053) (lf 8560027918612425900046) (lf 117111747322053) (lf 117111747322053)) (lf 15638257831) (lf 3506559))) (node (node (node (lf 84122371432583) (lf 6862900443329807499280) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879669927) (lf 116561655005256) (lf 11879669927) (lf 11879669927)) (node (lf 8781650092016033906830) (lf 12349489202) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443654372)) (node (node (lf 10035244958226898321416) (lf 7084387477402337886232) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1499191) (lf 1098953083653816328) (lf 1499191) (lf 1499191)) (node (lf 1777863) (lf 9003074047650059616292) (lf 1777863) (lf 1777863)) (lf 3408153)) (node (node (lf 10671579275) (lf 7822320294045380313118) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705567) (lf 792723697592205324) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 882809992917844030) (lf 2089183) (lf 2089183)) (lf 3391829)) (node (node (lf 57727649128485) (lf 837769594302578742) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503794375) (lf 97866467393556) (lf 15503794375) (lf 15503794375)) (lf 7449976939) (lf 878296495940796446)))) (node (node (node (node (lf 1335431) (lf 1008913531129298998) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 105565599039546) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 936849887495585812) (lf 110514274869385) (lf 110514274869385)) (lf 15906676909)) (node (node (lf 2885787659) (lf 8264979093723850162192) (lf 2885787659) (lf 2885787659)) (node (lf 1450033) (lf 14228062292) (lf 1450033) (lf 1450033)) (node (lf 15101206735) (lf 114361960628286) (lf 15101206735) (lf 15101206735)) (lf 1693419988130267224)) (node (node (lf 5704458261) (lf 927825094175735832) (lf 5704458261) (lf 5704458261)) (node (lf 105565532897448) (lf 828753600028393480) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101272277) (lf 882806693443436586) (lf 15101272277) (lf 15101272277)) (lf 3195179)) (node (node (lf 999903581552459918) (lf 9371765736944066543656) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325151) (lf 1098975073886666764) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 7674728343549600366652) (lf 1925315) (lf 1925315)) (lf 3211625))) (node (node (node (lf 11074084997) (lf 13423370312) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 1144016568390189114) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772278987) (lf 134151425392676) (lf 15772278987) (lf 15772278987)) (lf 17114718439)) (node (node (lf 1171471) (lf 927820696129224720) (lf 1171471) (lf 1171471)) (node (lf 1450129) (lf 14966620196) (lf 1450129) (lf 1450129)) (node (lf 679955) (lf 6494019616045590200356) (lf 679955) (lf 679955)) (lf 17114816759)) (node (node (lf 10671546515) (lf 7600815249972386922526) (lf 10671546515) (lf 10671546515)) (node (lf 138001394393267) (lf 8781496930589865377800) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007643) (lf 1062950678941237296) (lf 1007643) (lf 1007643)) (lf 3350935)) (node (node (lf 95119098552453) (lf 112161460944936) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953526449) (lf 1098992666072973324) (lf 12953526449) (lf 12953526449)) (lf 16443613413) (lf 3449251))) (node (node (node (lf 13355835527) (lf 17046986878) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125925) (lf 9371900858127027437632) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 129753781469226) (lf 1695823) (lf 1695823)) (lf 1071986469257216176)) (node (node (lf 7600770206283894702214) (lf 6862945483724127797272) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1089973376418857106) (lf 122607895986226) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002018649834406036) (lf 936849888569327652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178761)) (node (node (lf 828746454143238280) (lf 7822257243650597011486) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685107373) (lf 11811553292) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 1062950679075455026) (lf 15101305045) (lf 15101305045)) (lf 3457353)) (node (node (lf 12282290311) (lf 927836089292013612) (lf 12282290311) (lf 12282290311)) (node (lf 125908377247941) (lf 6936768483318561112078) (lf 125908377247941) (lf 125908377247941)) (lf 66527500509225) (lf 1008913528579162128))) (node (node (node (lf 110511187370119) (lf 8264852992934283558928) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879637135) (lf 139651399532616) (lf 11879637135) (lf 11879637135)) (node (lf 44535523155985) (lf 134152364916786) (lf 44535523155985) (lf 44535523155985)) (lf 16443539668)) (node (node (lf 10035389090457605734408) (lf 837753101628162072) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11437512784544503480342) (lf 91268592222216) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023635) (lf 846777896155971622) (lf 2023635) (lf 2023635)) (lf 3522841)) (node (node (lf 12684845205) (lf 112160789856286) (lf 12684845205) (lf 12684845205)) (node (lf 106115691405471) (lf 1062939679260966924) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517712) (lf 1098982775032021054) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359063)) (node (node (lf 101716168335525) (lf 7822284278442500816950) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 129752305074196) (lf 1646665) (lf 1646665)) (lf 16846266603) (lf 1008913529518686238)))) (node (node (node (node (lf 1597579) (lf 1008913531397734458) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 109963645616186) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 9002857866071852417044) (lf 128106595131529) (lf 128106595131529)) (lf 69826438291535)) (node (node (lf 13624270987) (lf 864770301345923088) (lf 13624270987) (lf 13624270987)) (node (lf 1369129474381414440) (lf 1144037459111116896) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14027432137) (lf 129755526299716) (lf 14027432137) (lf 14027432137)) (lf 17114816755)) (node (node (lf 14295441557) (lf 116558433779736) (lf 14295441557) (lf 14295441557)) (node (lf 1531963) (lf 828759097586614280) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 8707709972986590625834) (lf 15101272217) (lf 15101272217)) (lf 3211569)) (node (node (lf 319523) (lf 7379562412976084877352) (lf 319523) (lf 319523)) (node (lf 1441187619047702576) (lf 107764488110092) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 8560226102284798001212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195245))) (node (node (node (lf 13221798021) (lf 1008918479804039244) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 109964048269376) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921925) (lf 103365233573926) (lf 44535388921925) (lf 44535388921925)) (lf 16040960177)) (node (node (lf 9731956875) (lf 9371954874934276915216) (lf 9731956875) (lf 9731956875)) (node (lf 12953460909) (lf 14966882372) (lf 12953460909) (lf 12953460909)) (node (lf 1728659) (lf 8707628904894762926116) (lf 1728659) (lf 1728659)) (lf 2089185)) (node (node (lf 12282159239) (lf 92369580261406) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 9529573388) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056413) (lf 8560136023695180660784) (lf 2056413) (lf 2056413)) (lf 3506497)) (node (node (lf 8412490009117514285188) (lf 8265096200508301541416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 7674512145478718750734) (lf 1614019) (lf 1614019)) (lf 16443547813) (lf 3187075))) (node (node (node (lf 40133852209159) (lf 7084234350616960499728) (lf 40133852209159) (lf 40133852209159)) (node (lf 130304812916909) (lf 1144019866925072448) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929465358) (lf 103365904662576) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577880243)) (node (node (lf 44531361898509) (lf 92369177608216) (lf 44531361898509) (lf 44531361898509)) (node (lf 3422855189) (lf 9126903816) (lf 3422855189) (lf 3422855189)) (node (lf 729159) (lf 1098979475154960420) (lf 729159) (lf 729159)) (lf 3195149)) (node (node (lf 972878684850667656) (lf 9371783745845017919518) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738356244535) (lf 12751192076) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810645) (lf 8707718984583891894322) (lf 1810645) (lf 1810645)) (lf 3359055)) (node (node (lf 1384489) (lf 123156845821996) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 1098979473678565390) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 108807751456828358694338600) (lf 819744752580083736))) (node (node (node (lf 110510650499205) (lf 7084306408210998558736) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040468623) (lf 123158993305676) (lf 16040468623) (lf 16040468623)) (node (lf 53331750395977) (lf 13960151120) (lf 53331750395977) (lf 53331750395977)) (lf 8523800631)) (node (node (lf 936845489248256136) (lf 7527136356769936703512) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015642841255) (lf 12349145096) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002143725928598) (lf 7231970444888118886438) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3490079)) (node (node (lf 120958896783508) (lf 116558836432926) (lf 120958896783508) (lf 120958896783508)) (node (lf 12953575583) (lf 846767993437601804) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457315920) (lf 1071964475802632260) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391835)) (node (node (lf 97318121808009) (lf 109963377180726) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874311) (lf 6936714443421567451156) (lf 57729796874311) (lf 57729796874311)) (lf 16040943819) (lf 878301994170105896))))))
set_option maxRecDepth 524288 in
private def p26069 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20c6f24f0d9bce05f2785cde10f653c2603d806f00453c1e33586909c4312e47104f05828e396c6de4f0387020ee2395c2f306521cac39ac7c30e6938fe71f82f28e531f1c394476f8ede1f0c780c7b30d213a262af8e889cf312cc2a88db70cd639e277fc6911c7f38fc3944efd9d1e1ec277dc3e70eef1f1c3bb84ec9df31a04342859e9def0ba40a34ef59d2e0e9a70fc4b91c3d3bce29b8e869de30b646144eef8aa219ac73a47418e861d023b2c7ad0ec93bb6033814a9dd719f46e24dc98ae20e3c6e44ee98ad63b8a742cde91d093b9e1b9835507710df60b3837c9dcb12f42a64e85870a0d041a182cd1d093b8e09e83911b693b860338afa9dbf03340114edd893611b2207c4e7081d3b6e28584850af118ae39c873f0f8e1e3437c878b0c56062a76cce8302521e3c0c587018e861c0276bc559094a160276ac6fb1da70bcc396c7b70e593b460a38ecf8f0e3b363db86f09d97156c759416f87461a740b287390f8e05ba764c0cd01a23b1e08d80229ccb39940c54ec58e721cfc3e3878d0df21e2c0c585290af539fe1b38e7f1d19398673087c49d8715c41c58dc89d8315c472fc38b1cbd3afe31884669d7b04ac1b58eb89d7715bc1c18db49d3f3a7c37c4eb98a1e158c0b28ea303153ade350869f0b3d3a5625e869f0cc51bfe37f8e9507493ad62b786a3071e1af226bc4b90aba135a759c4b909ad3ac61e784d29d5f1584247843108993ab60968e769d5704f46da4ea98972134a753c78d0f153a9608582d09d47373c0a34093825239da048c0910012024a750c6a306b518ae271857a8c4b1894315859e9cdb159c7364e9f8f8e1e0a0b7c56702dd0df62b8837d027a0652736c57b0f061f1c0b7c6f90f8a39b2061c13b018502f60b780bd03253a762ad817e9ce314242598e708e631d0c3984e9b9b6e3a661d18e978f163a563c6873e9d2712cc2848129022e051c37686ef0f8e1f0c37c876f031614a42644e918f063a3e3e387c49d1b159c33f83670d613a2e088817e9d13047c0bf4e878ace19fc1b886b09d0b089c2cf4387870e04f46e44e838a1e15ea740c6b11cff1f143e38e7d8e720e8a73dc11d0232008a739c509096615447394e799bc6132273bc56906c205940c54e73822e39ca3a9c7c30ea539d625985031ce713246f18db69ce313240a38e6f8ede1f0c3774e6d831613ac3584e6b8f1a1bfa734c6911ccf1e2c3c687ba9ccb0e8c731c6f91cc31f1c39c4e5f82623722707c56b1c1d06d601981b49cbb14642af84d48e1715741e784d48daf14540a545d180da1c2c3df86d680b3069c2e880588b3316542cc810f05ad396e3dd8e598f1a1bd20bac5bd02e9395e2db861a814302842a6471583561c5272ac1251ca7157c0c04e518776111c1e64e4f887a02ba726c1ab0cc20b523a5c7810e95392e38787029c9306ac2c482d49c8f16dc3374e4587e2008a721c3bb09860f2a304c5ef0c1139062d88e3089a3146427f417589a219da02cc05903b905ce0ba817300451b7e3e086de9c7f1f1c3d846cb8d96001a3d0c7af0f4116ae1dd85ab09860f326d6c1a51b591bde0a586d58daa1bda0e0c1a50b6a070271ec5bb1c7706940e04e3980ae13fa1f1c3bf07c51b262f881a10d9138de36f87c10e3d1e962df81bd834a06f2364c097088e1b2238ac10b1c311b26305879d0d921c5410c46d18da21e92387c7bf0e151b360d2803f0b8207022fcc6cd0e1d17de2fb85f90a9938d60bc854c8e3b0a7c38587bf0e39076e2cf802303b6167c0118689027e0c22719c71d054138c632e866e9c5f1c3438bc7c10e2d070e0d281c28dbb389c36e4e2d877e00fc2e083de9c570efc01f85c107c1071e0cf81c69c5306942da81bc9c4f1efc38a445589e60c22227c4550a7a113a712c01507e2049429084289c47379c0c1460d8c1a1e8e05986e38f461e043714e218a32387e2af84d69c3b1b8470dc7af0e91386632e82d6837706940dd4e17834a00fc2e081be8e0f1ebc3834e158c06028c1144e138216197419982d69c231b740594e0f8aae145c2c04e0d834201240e44e0b8f8e1be2704c0450b8e0722703c1ab1bce008c085817c9c0b05ac051854c9c0716c43364e018cf61a546ffc3a71bfb1ed43db873a9bf70b040804df98f5a1d5a255c56b0a3a12ac2c040c3818637ba6fbc56b0972145c27f4df5802a00246f9c12502f937c62b5848b086211a26f7c167032537b62b68dd49bd70d146f4c6a70d4a167a215c16f0045109621584ef084917fe0d285c1038517f62ff85fd0a99379e0b4816b00453796290815e9bc71e146f0c7c30edd377e21684489bbb10e4237476796a207f45ab46d38da61d9a6edc38b072e2672272c4eb09ca1ac26ecc56d07da10c424484689baf15ac2488dd587da11b26e9c43108953746351866105ad373e37c87c70dd90cfe2b481650d3a06340b0c6b10dfe1e343e7415782c213cc0ab433986720284114433d867e152c19e4dcd8b8a17cc3114dcb86960e8a6e4c1710329371e1af8dc585960bca6e1c12b022e05226e0c4f909e236fe04384269b7b14543484dbb86ca36ca6dcc11f0a4705640ad8081062d137625984dd0a4613226dbc5630a0615442bd4db582ce06526d9c12d031536c62a98483089136be2a98563090615de28785769b5b00ec0e14dab82160b526d4c19d0369) (q (ReplayFast.packedGroup 6 0x3ebe37d87630f853eb67d18e5b1ee11d263a484c49f5713a40a54fa98d3a3ace33d86b08bfb199475944658bfa119421d4fa7822e3d4a7d2c43508993e8e095814a9f430f9c22e4f9f80720f72255c55b09551f1e09f87c69f3b032c2354ec7858a0414038807d1d8d3e6e31a846a9bc7378c2624ec7886215847578de708a204040be861501823b1c1f04f998ac23c327cbce910af53e566f087850af53d4e2a88f529f27131c6f087850af13e462c8866e9f1f156c7864f8d826e008a7c5c50f0afd3e262798dee9f0f16f41ef4f019e16131233bc43108cd19c633b85890ce139c62648e711bc213ac7804f858ab616027c1c69d06d605827aec53508b93d4e2bc87851bc2389279fc5791bc6132276ec4010eed3b6e0e683089d8b07341094e939d26052a2ffc03f0bfd3a4e76687870afd39d67058e518f0615fa22dc42d08b5389633584c89c1300f41ef4dc387da10826dcc03500721352471c05109fd1f1e09c80228f8715947ae47c18a3636e23dfc5631d8918ae2b1862a8f6f002471247b58a423d4a3d7c1651e7d1eb62a88e748f5715a474946c9847e1b223d3c5091b850cfe1b7833e8ea70ba43a9479f8926238a3cdc56d1db91e4e2b18eda836b16b40da46098b4218223c6c5a91ca11d0e0f58e08831b15a40c6457f8ac615fa0e4c19f039108660d082188437068410d43c987760f221e5c3bb07950f361dd83cc899712cc265445d8aca1172264c4b30991131625984c48afb158c2be46b18ace1ac20c8c569032106262b48188831f15a40c746b38ace1aca357c5670d5d11862b2846088b7159422d445f8aca117a393c7430e4d1ba63c686e88db31ebc36c46cb8f821b2a3a3c7c10e8d1c163e087048f231f043cf475d8f5a1d72373c7ad0dcd1d3e3db874e8f031edc3da45398f8614e23adc7c30eb51c963e187248e671f1c39947378e6e1eaa3bfc7370f351d3639b874c87d71e041f546db8f021b6a2c1c7bf0b051df63df87a68b071e442c1477b8f26160a29cc77f0a7113b63bd84ec8ef31df4276474f8ef213b21f5c74f07d53e0633d8f218d3a05947904f7f8b8e072e0cf81ca9efb16c43374f7b825a062e2b4818a9ef3143c2bcc5630af13dde00d82d69d6314642ae8eb09eeb059c7b9c13103291ad62b386b49ee319f46de4dbb8ad236ea76bc56b1dad3d162498f449d4b06ac7524e5d897239722d5c0310b55030e2b880c29bdf15c46f74e19835638626eec56d1bb937460d58dd087b70efc1ed43e1877e0f82331c4bd0cc50ce60d48338837f06940df41dd834e07722c0c56b0b01136e25c84da89ab12e426a44d98972136221dc3c308750f761df83dc87bf0efc1ef44698ada11a2114c1a9045111ae2b6846a88cf15b4233446d8ada11b2237c56d08dd1af62b786bc85af06ac16b42d583560b52168c1ab05a10b4e0d582d29b5706ac6d541998ae206620c9c571032506562b88194893b147424e4e958d023a5270ac1a91c293dbe0118e7b025e05627b6c55b0ad6147425485809ed700e42264f69822205f27b3c13d0722066e2b8819a9ecb15447384ee38ae23b8a6dac5711b693d8e0948f61822e051a7afc56102f93d760c4853508b93d6e00a81248aef143c2b1814b1d9e15da7acc50f1eaa36da7abc43108a13d5637b878e9d7304a475c4eab818e05c41c581978ae2065a741cefd0d211ee62b783951d551e8608b8f368f1719ec37c440d8bae10323abc56d07da13fa3a9c2eb19a502f62b880bc8e930f1421146f5825639c224ec56b0ab212742c046f38f421d22378c3e71bbe102c3a9875a89a7158c741878b0f0e1e343db87bb0de23c9a206c4b900d614543dc84eb09ce052c37986f50f5a1e343ab87bb081a1a5c1e2866509a53c9e28a806b0bae3c9a2bdc5630af53d4e256808302b23d4627d84289e9f19f434847b9897214542eb8f4d0d2a13a43dc87bb0f5a1e343ab86f5081a050c1e2811109a93d3628a806b0bae052c72d86949e9715a4094818a9e9304440a14e619cc20e9a759c1111d651d563db87549e8f3b3c0a14f279e4e052a7a2c6351ba93c4e2b3869d1e253d0e34a87b10f8b1f1c2b387c50d613d0634e856706da19fc3584e6d9cda138c27081609e7f143434e836f1cd93cf633e86949e771d7c3a84dd58ae203546ea44c78966131a79ccf3107513cde3358e709e2315a47884f2789d61a52367c2b702010c161b4867b0ad204a428a8f270609001e00387810d9d3b662b48ed89e6b04a40a34f33810612b40814ebf80ca052a6d9c56906e236ca58dc157162b056409a831691c70fb475f47738f1a1dca375c7430dd5222659e8b1503ca2c6a3afc7c70ebd216e032806911c50536444806b10b5050e0a684e30285397e2b58e5e9e63051c797cecd0e753ac625c8eb08e1712e43854f2d8f1e3cae3a083a89e530d9c1d14f278f8e1ce43d886ed074e1a540f9814a9e4b124c6f64e658ad23992791c3610252398e1d18e631ced3c861b781618ace0582782c5151e093a062b38e809e3b1a1c2b78f1c9e3f10c42a64f1d87121a8c31986bc9def3bdc34846f98a1a36dc3358e68860b1be43e2818b0a6e1ac2181c30309fa0c1278dc1291ce1103e207868c82c305840c54f19823e3c5e09a851b02b53c5629f854106810e1e2b883869e2719ec1b18e809e23062c73183a69e1f) (ReplayFast.packedGroup 6 0x19f433d8a148d2741bc33585071fd21a4429387b10e523a3c81681670d2628544c582cb02560dac17946938d623d041b7894e89bb0c340ca8313022213741fe894b0cfa41ac83b8a3089bb0c341898111032a13740b383fd20d61a4c550866b0d3a3f92349c5512122423226ec4dd213e41ac84386f90d2628347c18aa089bb23d426e894d1415137626e836d06e2256a47ac92107fa23d450488ed12a2283c2a881291e6d248633e895712921be44904949929228ca4abc67d06da0dc434986f912ad23d633d88f512952a4e54990611f6a34241268b82a0c308b41218241170d3ed611a823717192a4e5498cc516de08ec65b4a9395262db41238cba9eb708b412282411a3d3c6e11a82391a812a4e118822f16e528b60048f5a942700ec4f7c5bf038527ae0b381808037002c00d8124929b27bc509894d06de41f24acc5511e35252e4f9867b13d524865048a2d13023af4490494986d6261247ac36f12911a4e8308a9313da23d45138959146619ac83f8fb487fb1434549414989660ff43b687751bc21ddc36a87b3029210043494949929641dc4a449eb93da41dc4f5509f8cfa420c830867b13e63ae44a8509382523a8c7a5504d807a0f8a26eca9f212628da1fec4b309ba132c1fe81490dda1b543bb87bd20990ff61fe84070eee1ec43494fdf80ce3f7a84ec5270af5424e4c48ebd12512a4e2838515123517362aa84c88b9717342e584fe923b24742878a92a0ff149c7f4507d93de253475c88e88deb1bd483f507b825619ac7b250778cd60de282fd05f0af11bd683d82dd20f90de62a88fe8832b06541bc831306aa05b4088830d0302153c2ad8561212619ec37a850d0df215ec48f8a070f0e04ac83b50999da236ba845c12b028d41fe64a907f18ed42260858124832b0c341bc8195130e2a8c84c8a10832b0d540b6811106ee065409381810a9e422454b85092116426e0a38ecf0af542661aa867f025a0dc481e82f321320b741ba8671193142661d78c88a12f141c84ac66b0aaa3fa2849ca9b150a28542838555212319ac33e8fe8a11f0f1c263508d8a0e2854335867b1fd1422e2ad8a9ca1130c4c49350858d22399e7338578a10719ec33e88eca0c319ec33e8a0e86f30c4c1aa816d061a0de43519061068636ac085865f024a1af401a83b70d8618e4144819701f642148439089210622f44498ff7117542265018a8b1fee2a22843c97f129e3fdc4c1508581f6261c4608a8d210702e483450818cbe36aa37aca95124a283433586f4a0ff0b6461b507d85ce309a83dcc7105c230aa83cc5290a4e0582836c21d06851f462b081808e631cc43e85057a0da249a816cfe5142a40b44954fe58a0e19ec7f486910aa215543d887b30f763a3c6f08e590d62132c7478567096641bc82b8f411fca04ac839877707fa287a82bc35d0ace27c45068a0106de12744a789ff032a049c82b8148a0ef3b340a35075878e3282839ca31093a288a838c66b123d41be4758927125623e4741c67d0a0e19ac741506d94222a8c51a8ed39e820db409582cb0cfe3b4a835c91f140e2a6c54b8a2b025619f47a0836d05963b4e76987ca8e2f1c5c38f4e839d063d02834cb3f15e2039c5e1506787da124c214506586ca04b43df83a2a0c7021c18881351bc941860b6903487ab0f540918e5ca0bf1f143c1505d80ca050a82dc00b01153b161568ec4a0b30274011505787fa1dda82acef30f05414e17987290dd94146246846aa09f0f0c2a6504d87f61a4a825c3c5089941262a88578a08f13bc2334e9f9d3e36da822c4fd0335410e0eb8022a08336dc1b581650f06382c7bd503f8cf63ef281ec72f0e5a39ac6d9c7cb1b6539b60b2836f0d3a39b281dc67b0d2140e60e6820ea06f01942bb50358d460d0229ac0b90a6a117a819c227068503c605c80f0a06302e40c4502f8ac215327f3c1651fcd40b633e812b1f791d363a68708a05716e41ef4f83825a3e0a814c0b91f41409e2628f0b0d193fce7f98188a04b0fd40698df0a0471c043de50219d4e15ea80fc65b0cdd40763c08690a0371a8c35e501989f210a280bc13502bd40561738c28a0270fb4233501182660562807c08302ad40362538450a01713f40ad50098a92114222dc3e708b53e4e2a8850308fe0f1c7c94f959f2a1322803c5611d5e10c4802c3e10b721142801c0cd01a2008a7cdc48d08623e6a7e4c3e71f91374e2468dd2881f01a42eb840ea00318d43cd4fff8102055a05ec131017a030c73d4ffd859a198a7fdc5e9095a0b142128215007a3fe62e083e29fef19f437c4ff5826237ba3c4c7650f113fce274845c9fe311d422d4fef86d605947bd4f6f82663dba29ac53503113bae1b58eea9fdb013c1074feb872a06527f4c76f09913f9e1b78f4a9fcb04ac0a44fe38cc236aa7f0c63508cd3f7e09480b9028a3f767668fae9fb7156c0c04fd9827a0e440ca4fd78eaa102a7eac3c5022213527e9c5130cca136c1e28fab9f56102a7e8c1d50d12174a7e7c687072a1af27c1c1651f053f36025808a9f9704a47e4c0b90f853f1e3b286fc9f4f143c7d34fc5828e3f0e27586909cdf39bc0a14fc18a6e1ac2779ce0b1d1e36ce7798db29f7f04a47dec66b022e3c127ddc59f1f7310dc31384669f6f1e443cb4fb59d0e3bf47b84e5b9f46396c79e4fb382e2066a7d8c0350115))) (q (q (ReplayFast.packedGroup 6 0x20e629083bf078217a46df482f8d0e2fba416c82d08ea11fc417482d907211e441650bb8a3642ea881c3bf0782020c2908422a2032e2c5d18233170943fe2568088a1fb157c26a4bef826a13fa21ccbef05c22fa2060c0c1087211a287dc5030af1370e2498dc2a1f3155c26a50f7839a0e141844e758a1a39d276cc5270a6e3b6251dc481147518a631786290b3d43d60d581a906891d0e0cf87429e5b3cb46db471995a6092c56c46d98db21c62879c1651e95410e2b7856b0d8d36a62da8207006e06fa568c2311b51173e2e781dc959f013c02582909433087c821496b943225aa4f3c36f13cd2b265698ad103c22b32364c5a90d912b1e02781dc955317c410c4aa78aa21eba552caa5159e2aa40f18ac8954b2a9c0f081e715492a9e55381ed158d43c62f7860a8087010c0364f838cfe3e0a4a2c36906ce0d8c4a249ab86de26aa877c36312811c5e2f8871692a70dc41b68952a1db01148714a1986d62862875c5f3043143a62e285dca1cf012487150e588ea417a4cec3691339438e2e481c8a1c3171c0e450498a06412286fc5dd0efe1c4a86ec04b01ad436e66f8d8d03de34e2056c02f079238740564e378b76095c30d47098b8a1c226d4c0971c6d1c262d38709005b00b46d44e378be61c5e1508717043102be1508e37015d436604b8218a1af0dfc4a450d58a3e3b5a73ac0b908fa39d40c650d387ce11e422e483b907a20ec01150d185660ee2316c62d07e6119a867c55d0862123430a83d70895107e20f85b300720f82078c47701e1433628584790af1432e084809b00454326285857ea18f146c03d812102b1431608f90c38abe05f2860ce990af542fe5c68cc504a2350285ec0390b66107c1ef46af8cf61aba85dc11f09a942e601a808ea16b42e485a8b8704722dca85ac23f216942e65d78ce5046e347a11ac2350476093465f4235971208d45bb4f3f8a063cfa85bc6eb0f1d338e6718bab048634f285ac251197542ce1188b98a1631dd439382ec999733046778233199542be5bc8cef0496332a856c1ff0375302e6ac8c0b05d63332855c5bb037942a6286857aa14f14942bc50a58aa615e2851c03b09b5428601d803f09a9427e2af8ea8a0f304b433e850d06e241e482ad0550af5426e0b68182a12311c42bf45fd8f023b342fe41a3833e068c17a508d8222421e2af84dca1071bf43b286fb0ad202e41f3874f0a5a117283fc515028d41f60b681808bfb14547b885fd028d41ee32e8e469dbf3aec3bd8db502ce065c091813b1dbd41de33785bd09a941ce29f8541068541be0e885d28d5f1a4477e86aea0d710e4011506188da11ac27d854903351c2e28c870a9fc70ffc3bb4fdf95f6101c63141858abe048c0c24f6580e23a8e06280fa9d3f0d0c7f1833c9ce3379c729442b9d7606640cb813b0855239e05f80c500451dee2af816702f910be0b5816907d701f4038802282f705ec2a08184808f14b4216842f0eee1dec02383ea90bb143c2bd47098bba1dfc38443819d3e3dea0cacf651d460c4c1c083fd1fbe06543358551022e39c20cacfdf06260c340ca86c120dd1a4e75d82d0832b3a8c7ef85511eca19ac189838107fa065418684dd0ac2239c42e90610d221ecc6f084c512260f1423f8693121d4186360908291cf15e43c387810d2219f4475485d9fee239c241885ca0af16543394693810a1a4a816c67b06f13f9616d82f29fbf0c3418981950d8241ac7dac35502da05ea7cac57b0f0e1e047668ef69ecb2a5c1898f65124d3e362a88f949ecb3a8c2a88503061a045c508812b21353a8e1c08ea315391d363a683c89e6f12b40824d2b845a34aa775c36b025a28240b2872f1cd60642751cea306260e044924ea3870206547518a949d7704dc6da4ea38cd6045c3388bf89cd339a42bd4e79848609446044d6191d60b2c47c4a338bba01b436d879892b71994782494d941225347f7495782763e324a4c0c7032d24861bf80c703310e0e02e842287030c341898195070625244ab83810ab6137433582cb12b6045c3388c0f05a205a4490495b8ab613744ad4a0f878e1dbe3b784c4941304b4775495b8d8641ba1c0c55b09ba19c4335838111f1255e0ca855b09ba0c4c18686c320d52536735872e92932a5c1898195070625242ad84dd124e045c2848a35129a261a1c1c30d14220c341c18a069293156c0b38921876605fa26ec16d06aa05fa1c1c66b032a0c4c186867111d60e0608b8bf8832b248418683131292065450383fd022239e45064195862625241fe838309ba19c418681951d4a04444ab8381152a28ac75e891e87030c4c4ad8a310cd60b2c1b583811ac1256e2a8812d0cd613243b687291eca3bac47c495792fe260c83d88d0929b05941b5894b825a3a8c7bd470787ce3f7a1c1c31309ba0e0c0b381971d7613f409b81250076252c4a4830d1d7604dc092803b09fa059c1c1819702220ecc1db86c313d60ff429f854f0d7a1c1c1448a928e0f273484889dc8dc31c1c370494b85720d6413181810a7e0a2435e494989ba19c4189830d032a3a940888a351422249c4908a9d1d7a261c75d8137024a00ec1d986f492431b0c26ec19506260c3426e90568d2717a4256842489bb13742b9830d032a0c4c088906b0a0e23d434989f1147223e4095866b0ace3fa40a4855520e6287a349c69311eb) (ReplayFast.packedGroup 6 0x469443d443f8f4212b44f491a9087e12e41ea85191c42397484383bf07a61b04286855311f219bc495836f0d3a030433d905f08ea2462060c6830b3a030221fcfb5235a24ac33d850d0aa6158c47c891f20e205941b7869d22f2417c3e48de1087e1d228d6c6ab235546a625682c70a1a04a48bb87871d9a052c02e8104a3073f2c7f3916314553f2e8b18a9a93d327a48438fcaa1370dbc8bc4fcb8aa6426a4f4c8eb22c6281a2e6c1170cd617323d0c55313d21e8428c8e211cba0f4c8c18fcb11f21ebc8d54fcb8cca143409491770f061e1c705875f0f023b340a586910d1e0174273867b0baa419c36088c51522120c7e5518386aa05b41b991828f431e848d44ded892637b28d5c6c1125546a6360891f0f1624aa21fc43f09891e864f4850d025245dc3c38ecd0f42052c45d805d00ca27042f48ec4a34f175476251998a1a1a424f4d1a711d6154c4f4835521371b048cc49e98a32388433285530a1a15ec3c18e0b213627a47f386c11429426e2af909a93d304a42a9850d0af61e1c76687810f061d7c705888d0906052c348868f00ba139c2ea90671f9627a28d3c8eb1126281c8d2c4831f4d468e309859e88ab13c422a4fed9fda022a8bcc67b1d6645e434e88f8a3430dbc7d4519f86f60ee250cc29514320a4a8cec8f90f5e24aa8cdc05d1d8946664f8894f0f5e285289cc4932271465e34e91958906417a8c9c55f13d546463358de2a31f04ac84c4fc58a1a15ec3c387811d9a3f128c6d0631629462e2418ca6a09b16e48265189823e05ea6f1c47f078e378c2bc5187a266379a734c67b1cd103061f6875701821f1a8c2c5bf0cdd10462eb8410a307407c33782cd0681460671684daa2ff19948bec51b225d45ee1bd90d09d8b0c3476241db8352089c11281daa2f33b6435851778aa621728bac30d05863b9a8b9c5531e6a45c6767885ca2df074c109516d8aa61eba87bc4f109e643da8b5c11f1a4e45a66dc8158a2cf05b48b2c357030144961a58f1293e704a4790495f86ca0d844f94945928a44944af5163a25613ac3d04e0186d21f142718e00a2c30d2c7914ef7825219ec1b48ef722af382c7479156a2bf0d4414d83a8a2bb0da473285371d013a1e095814712961bb429b8e8f1d0d456e0b283611e213bde39c8ef707451e862aa87a0a2b3046c09180229def14543d886ed1ded1f1633d8369074e3c4439c85370f89455e1b491559d6614dc7a5515386c639848904dcf86c204a48798dcf0dad45467058e8f031a14dc759514f8a2a1a528a6c5e30bce3ada8a5c63307260a52836ccc91e36342a775c38d0d46356a6c9c96914a222844fc8a1701723baa6afc66b14a9356e0b6835720d934860b581809a27344c6908d5f064a364a689cd5b1a3e0c846894d5b864e0c8c6ad51498452161c0e14f6f878212ec27f4f018a0e3c02693ccb50a363e1c8974d0d89e63dba291c4f109fa1a1c2914ccb99963434122822d1a4d34366a782391a1942c685885cc96932e5c2618b48a01f161c2c785eaa01713c48054b158a42020c58a900ea28f14fc2a5817ca21b19ec3b74b47969e2d1c1228b489a8b0adc08086430525301e69d8d450986301a87dc08321f64432892c3612249451621484230b660f8a8a1c38d0c66406a8a0c52102b2056c0438316a27f44fc2684f078a0e3c1a89fc521196a047c20b8158a27b1f2439a8328a27712a42c047498966155429c46978a0e19ac84a869102221ecc0ac8de109f61d22347c68f09c21a5a89cc63520253c0678086969dff19f477f8a08a18f32d489790c71f0d3b6e09a80810622057a6eec3930d0e04d41888eda8fe7033c6ee47f18fe21fcc011513786c20d9444651358ff21fec0115133826601dc0ac5131823e05f23b7c5110aaa0f1c335876ea25f047c70f50578b0e415a6f6c6351bd944b6343868105a944ae28a8117212944a62778580a24f12642c084ef09e611a42a48192a11f1554847512586be0d8c4a84f65855e3d92816c50d2059448e28a8ebe9f5b14547d64e5b8a2a396a4a9c36712a5436611890d89e7f154479f4e378bf638da78dc22d1e3524761fe891c9e7b145479e500d8ac24032856c5151f453fae01b90ac9f4b15847d2479f827a3faa0dac56f0f3d06760ce81b48f1b00bc3c64e138356384a87cc51721f1448634e83631d6541ae37f818c87eb11b423583f520d5134625c84d088cb12e42af854d013e1192889c3bf0b36162c2af9112a23f10b4869511b857a446a88ecc7b073a31724a4c1671291435e0b390d6a2370d6413451198566041288bc2bd04d920c688b8359106205ea88bd11710623ffa88bc3bf196a43ec42a858b0b3619d485d82c7100a162c00881c321b543ee2c9858b221e17aa85dc66b109120c608883bf196a20c44244eaf877e0f0c2b084a7089920c6418855110971b14427483190620efc42a866b099237843c286c5109e43ec2389103106e3e4c86688431d5e2112418c5030a0e14144258f6d106132d62af90ba967b145c2ab8ea891132cf444481eb03e232d288ac3bf0b36162c28d91138cde3aa2888c6a90a993d4e1df83c308a534162868f52967b2cf468281e319d9443e2569102a21b0efc1e08521084d442e1b791098d62441e275818aa20b06b485a824f046936fe6958d1b048a341a695c22d047234da5f7cd2b199d)) (q (ReplayFast.packedGroup 6 0x1a0c87c8e2107a619ba8e9c1cd0562452a8e8c2ab095217a432b51cf8252285c7c086bf14c1473653091c90cf6472e8958a54a39312bc70751c58e8601142e849ed86c227b2829c29907513ed631986bc9e0b24948e291c91f6938fe1b2812923820e8c33e81291c7e0ba416e905320fd38fe33e81291ee238fc78251c982523b5477b8aa11dd628341b291c107460d444ef51c5a38a2492003c0070e21471e1a883a0a38b3b5477b8fb51e3a2a828e1c385052945567058e8f22a93b560138a5a929704a44a58f7b05b63b528e0c67d0a2a1ce439d87290f023b341798f7105c6051a888c349074542563b287709f6b009c34549ed86ca27b2318c6311f693f962c6859d0cdd3e462c28f909edf1f1c8d24f379ada0b9466f468b924a28c48b08a5a804f1b1401345938b26166c3458f6e9b2b166c2cb83c32221236e3358c868893141c7f4415b8a661122013c8db152a19ac33885550a0e3cdc01386c1154219ec6ca815b02223fa20adc67b11b619c454a8f37004e056c8e04d958cf619ac283830f075e3c1c84a8a0d0f6204b41b887291fca36520adc5210cf619ac283815b024e04d45068f07212a35b41b88e3ea3832a548dfc76f14e138fe16d8e3ea37b0c24181868305ad3cde1d683b311b619c41aa8a9514623cdc3608aa09e6f19ac1b78d769e1b020c79b48db887a009c08f851b11b60f548998cb50a3644bc2de811f0abe4454337859d1e19236e08f8cb51a4e462401c83b302ad218e46d806910c53fe601f8ff8a3770f7401e817aa3730f741ed8e2d007216cc10a4f438cf61a741b78f42a36f00ec71d503da07a0dc417951b58d221ec47058e8f1f823d2a8d9c03b0e9146c68b18a949e4323d479091af929a28528d6c10b05ad46ae4a68a0ca353090c5d740278d8a009a8d3c41d1b720f7a8d2c3f109a1467e70a854ca33b17ec114519b834a06a4131519985b2337a811cf7120463fba013c187004d075e0eb830aa32319c464351838c72406a8c0c03b024945e6153919ea2e7196c3544f0582523c1288bc5870b2a19ba87bc0b908b9426e094903094db19748c243738a0e144453641db87e210a2013c02703b60dcc0888fed0d8241e4495507788ea42927fdc0851ff53fb609691771d9e41fa1b9c925004e076c08885150d820dcc5504e879fde28c23a4c5bb03850dce1b88e8683b7009c0ed874911d6009c0ed87491fda04442a991ab0cf605b41aa850d06e60c3484b891f0abe15ec3c387810d221a5433287e90fce237c2eb862f121d3fb63a486c10aa646727a6c0cb02011d26286811122e518be31785e50bc23a120edc1db12490dce15a8ee683b71b0401387491542283433d81290a2a04440a38f050daa19943de86950baa076c8958a9483b7213442782b506e605b41aa855f0246046c3178a711e9a270c18681da8c5f146475483d31d0a1a241f781d90c5e174a0edd0f7039a3aa4181820f059a17040ed8629051d1d2636087489d8b16fc71d47358c9a0402176c1af05d9009e01389830e6a009c7624fb5893611aa7cec55f1c424602762c9250d821454096867d15420dc4743903d1b660bcc3c082e31ee136ce37d8db298271bec76691228e6b009c39a89828f43157c2a64735804e2494013873514191d265508a310cf627ca39ac6c102f614541a48355154228c433d869d02ca0dbc75987c90f961cd43c083290d220b8c1d9837b182514b624d86351f39137610e828e896f157c25ad0771c3d068e04e82948183034c01140278182009c468867d0a1a154c25a912b0f4212dc2bc81a30f0512de23f8972896b19f489587a1096a3dc43328e2112fd12d63d881a39d1e1b043a440278182009c26e405f8cfa4662013cec50a1a45dc3c38ecd1e6a42b401387811ee23cf433e812d0f061ca40d187850eb6382c2a990550ac63ed423f805f0802101c3bb85310a5a12d425b81890892025417186cb05ea1c343a14fb58d8229da762d1770f0e1e047b886651c4214342a990550d823f2a72ec55f09b51d264ae8f411315137628685530d82415449540c189ba234426e80c10a1a154c21e8749058e253c4b9847f13d215e43c387810d8225fc4c5855f0cf61a4434a86650baa175c26d893f1c5a0c3481c47a1a10e25fa3a4c50d0aa625cc23f85790f0e1e0476686c10f421a44286855308fe15e43c38ecd0eaa1d223d0c50d0f411d2643d874900ce157c7e947a189d619ec776887c89bb030428685530f4239742af84dd121e11fc2bc87831d1e23e4360909b125539a67f682149ccf0d640bd4e5d921e247c4f4c50d0aa646423d0c0c10a1a154c09491770f061e1c70587811d9a27a43d0814b00ba399c84386c11cba11fc2698e690cf63f9c34a91a7133539a64e4830d18fe19447624e67a2ee458c3c18e0b0aa61b048c191751382134c53747a1a2ee1e1c76687831c1604a4060850d02961e8436090871cce019c4628fe71131399e8bb87831c16397653b8fe7143d1e868bb87871d9a04a4286814b22c629bc03388ba887f0d6488b40c1887e234421f894f0f4212e41ea85191c4239741df83d30d8239a425686650a1a154c337898b018219ec4bd869108ea399a734c7a11c421b04332850d0aa639a4286855310fa120c6d787870f021a4434784eb0baa40dc2bb919b12811e86360897f225619ec4c5474992fe) (ReplayFast.packedGroup 6 0x18bc0c8851f0ab6160425486bf02b610f454d811f226245ac0b1816d024e05ec4af83491cc91db631781910a3e156c2c084a9095e1afc0ad843d026a45ac54d8a6f11761db48928a2a8edb0da43b688a386220e1463d476da3d627021e9c37113cd056e1e9867b0c5e056c0c8851f0ab616040138507098212a46af86910f6637843f983c7147d0f4e0ad83d30c5e064428f855b0b02009c3b684af11451db633583d3004e056c31781910a3e156c2c084a9092e290452983c7205242543f9415b8cd6056c1e989bf0a0e276c33d86910f6637843f983c70eda27fa4edc76d142926fe0c8855b0c5e147c89d415b8c5e064428f855b0b0212bc1e9862f0322147c2ad85810952056c462910d115d056e33584c10c5e0644338851f0ab6160432a84a907a6321c6368311053a141c4e489b106d2056a3b8c42d23c50f4e35f81918c5e47c41e9918703223b5431789bf0cfa0d943b689db13da144434887b10f7a1dc470587411ef60e8c0b183491d1127b681e8a1c93b73bac0b68a710a2237fc348829b0f7a276c3a091111d111db61b2876c937f37e450647f38a0e155426243d38c5e47c41e989be8ee340f4513476d825a19f428385551fd241d434843d38c5e47c43f991870ee21db40c88ed50c5e3bac50689ed0536276c65a811f1c42450c1e986810cdd27b609683650cfa0e34351816d074e1ce439d87290f020bcc34782c90baa0d1c0d48227109e450c77c89c3152a0f4c6e047f3a30e3b540c88eeb0fe60a6c4ef47f38a0e1db476a91e914191dc63b681911daa0a743b889ed074e1ce47058e8714191dc631787710cca45f454a866b0ee3077c013876d062e461c317852103223b541c6877106ca28323b8c29d0c6635dc697901b0cb213e432a86530ce219bc1e984208edb461c3178df90cca45f43b6866b0ee11db63178df90cca45f43b6918703223b5414e91f3144e1fcc05b80b9150e47d63198f24a3e719ac6fcc76d137f3b5481e8a308ee337744df476da30e1a1c8a191868ebb19ac81e415b890219ec2aa83c7098a1db43b8815b1c163a3c8a88df901b61ac4205853709d2062a0adc76d0ee23a3c3ae815b0d6147c633291efa2fa41aa8f6c385039a0ac414a51eb853a175c7004e9d817210b474e51bf86ae060a899c6c70c8642c63438389203541d63d887bd0e521d0417982db074506460c888bc9e0316e41ed43a18a42047c1ea9133196a0efc8f54191a30e3b5431781910222047c78083a1237e41d21d0d06b152a141c2aa84c9212e1dd46f0867d0e821ecc3478a0d20c628c44e1836106960e840f790b0a37f425c33c9142a0eb18bc0c8811f15293c0621e862f0322047408f83dd0ce241ac54a907514e1064631780270f6a009c317843d032241ac54a91bf141a47b45388555078e3c044e151bf8cfa46fa0c8c523196a157c28d912f218e349c8628e2d0cca049c09a8db9030a058c2a5816d02ae27b41ad8317057603ec05b81910df61e0434785d504220a2c7da4d5b85823c3224ac3ed092a451258ac3851ab51ed658a85e90f6947b61888ffea3d7379c8625187804e1b1a88accb50abe146c08f912f222a16f4337859d07aa461c86251e182da4312780c5d71e01475e2af851b22d541ae3358a94a07b05941b0834b204e138c732502786c205941a58dcb1cca407439d4f058a0e409a317c0270c5e3c126ebc1cd0421283e33d90968fe705941b0834b20d518be8ef840d141e21a435f892b0c5e19ec1b4891f1e0e1dbc3d8890f1d1e454435a80b7017218746eb89188c5f145c20691df141e21a48f588f902da1f9c3f4855b087a24ac33d83690fe6199459e8ecb0246478448c80b922a21ce48af83a70746239414b834905ba08748eb862f11d604b481e51d79c5a475c1ef47f3a3be103449583690cf6283c43491eb11f21fcc48c842d017245443d8869109c6137c74ec18f1f8e478a3f9c92b0cf605b43f387e91d3a47843f991db11d60d24096915c9d3b0da433d87e70fd2243c28886910f7a1d041d191e106923a728f5d1250d7e24aa507ca0f081a47248384a0f881a12ac48785110d7e24ac8e4867b123e155450751e98cfa0d946ffcdff0d21479e301843aa3cb0c6463c501d89d640728f1c47708b9478608d8123092e18d41fa80d3019e4562814c481085a40a219fc67b067d477e2068902a3bb0d240c04e458a2e3b2a206c6bf0819124628e83ed0922108a206cf6d08192aae1e08e44881b2aac2068ef7239f38fc50a440da39e2aac8ee91e10252477c0b6855b0a2e3a74088907f0dda3b34705875f22ae1cec20651d78b720992206c12914ee457c1c28481081a3f244f289c91522087415591d6a3bf477c8f0cef71f95477e8e48ef71189477655591cf06920d5c8ee812923aa29dc03386d71d9a1cec1d4829b13c947760948aab069247547e591c91189476e0b68e9c9557473c55591d982da3f6a8ebc1cd0c6a0a3a555cf6d155547363328e211abd2aae35f91cf06ae27448e681290ad22284530867b015614548eb8665147e357c28b8e1f0222051c7078aab0dda125c3bb83e714a1475e28a86910f7639640a58067147d3e3e009800b003a006c7c751d58cf645728e7c6bf239e458477b8a38a36b1a1c1c986bc9bef145433d836923691fce1ea851722260fb431a87f31bae1f1c0698df722b2)))) (q (q (q (ReplayFast.packedGroup 6 0x3c45118671203e0f3c2db845287af1afc0788ac30cca19ac78e8df90a22381c1eb8e3f06920b746e0872f8cfa04b43974e3f944e0e8c50387bf22fa04a447543d78d460d9450088191036281c8a1855d09e21a043428ea907ae18942cf86110866089c3024e078cca28348358e3f22fa24926fcc66b0cca37e42868e890cfa0d940968a2705ba1cbe179872f1d4e39ac7034e899402281c75889fe9bf3199453f8a711d6241aa561c6bf01e22b0c2888f1d1d120d246fc8e871b813a262888e89141a28048a184f90cf21a443dd86331d4e432423884790cee280a744c3651e9e37f41d1429987461cec14c87be95871afc07891430cf21a1c56183491bf2143434887b10f76382c753857b0a5236ec6e0cdc114012b0e8a186810d0e19e427c84f101e23a242868a270df21a4450089ff140e1eec5618ea721213a268a1868709fa1afc1cd8a71141a0e341b28e3f19322494338811f22813a1e7a787b10f76382c7538e079b7637fe294857a9bf329fc6e0c16d0fa1112e2a3853f203e0f5c2254d9386b62b1630c8450889716dc2254ac39d620f3c7be8420950f14348424a418c6646d23aec8bb0eba22624f3c66b20e2458451549cb943e458448748db94464584489488f82c643123f9c0b90a2219f41b2812d2106063a3b6cf2b0f7915de34381d683170734157830b020a00d470340f789c63f0a078c18b01ee03c43b6850d0aa615ec3c3878f0f021d0427f8a390cf63bdc348917f11f1062e07b80f1087a1db428685530af61e0c3c3878f1c161ca43c08ecd0e821fcc27f89f10abe1a1c2bb81630a9610647a5818b11f2049c28d911522d515de2af90c511f23da479a44d58252062214cc4e3203903de07b876d0aa614342bd87870f1e1d0476680f102da157c86291dd07460da449581291ed241fa07bc76d0aa614342bd87830e521e1c3c087f30f1e1d0476680f1087a0e6c0b6855f01ee0a6486283a9052e3c744ff831911d611fc09484d30aee41fc8a18c7f132a017408884f10ca2085471684d48fe714344f3429981e214643b685530a1a15ec3c787410f0e3b343c080f7144e0ea478e8eeb2286273427c867905360a6434a8893132a1754042862f895a10a207bc55f02da0d241a8817f1d12044479a8eeb11c903c607880f7145605941b080270aa618ac2de441986ba3ed2078c76d0a0e03dc335902713d203c450f40f788321db42a9850d0af61e1c3c087830e5203dc54344198eda1be44f4867d01ee03c44ff4191856e3cca078c0270aa614342bd878f0e8203c40c885bd004e03c40c8850d0cd6458c81388f8832306442a9850d0af61e1c3c087830e52247c54391571e3a3f2a0c8c671073603dc18c88da81ef0e6c2b989ec81e303dc33880270aa614342bd87870f021e0c3948419150e009c2a9850d0af61e3c37587870f021e146f0866b0fe613240c8811108e2124c256864d01e2111c6564191804e154c286857b0f0a37841cd84c9032204443da441981ee19c401385530a1a15ec3c78741083216f651584ff86c2372a20cc0270aa613fc335850d0af61e146f084c9158a2b0c088841889ff009c2a9850d0af61e146f0839b0b7a19ac0c84495853a0e9a0c8c50d2316409c44c40f7804e154c286857b0f0e1e043c18729032212b424a888f150e009c2a9850d0af61e146f08e25022205ea078c39b228213ec290862f01e2021c2f48427078a19ac3f940f187360c5c0ab805d01e203dc14e89ba892b0e6c2b99132883304d42908159083213fc33c86f8832319c401385530a1a15ec3c387810f061ca40c88a87004e154c286857b0f0a37841cd8e2502221ed45204191892a14fc0b68521004e154c286857b0f1e1d041cd843d139606448c68083221e04740bc914521ea03f408283f11cf6027414b907306ba0e9a0c8d0630ce2154c286857b0f1e1d040c888bb1382120c8c5829d17ea0ba41d449cb826a125429d85210ce2009c2a9850d0af61e146f0839b139616f62de918c9aef18ec80d49cb8aa614342bd87870f0219ac783918b194e19e423a87571171223e01385530a1a15ec3c7874106920d5c513888f0aa614342bd878f0e821e1c3c0862f22be273224ac495095a11c401385530a1a15ec3c7874102b604444e5816d1176457c8b289dc939734140134495804e154c286857b0f0e1e043c28de10f061ca424a89cb02223894543c50d140e279e33e8365025a0bcc4f38a26939712540b68671004e154c286857b0f1e1d041cd817f0f6a0d241ab8a271482223e4e5915f111d29062a9850d0af61e1c3c0862f0cd6462a513c50d20c918be449867d1e0d12562908027087a418c317815b023a0644041849522ce06ec4e08a8913ba11d40d78c2e8323418c33885530a1a15ec3c78741032127b678e86c6832322ec4e084832316064414e86cd07520b9c617462f804e154c286857b0f0a37840ad85bd822238920c8c483053a31fc63281510ca610920adc16d02f9009e31781910a3e056c08f843d196a156c2c08ecb0b7a469c0ac81350eda009c898816d030e12bc24b8d9282b7009c3b6815b14a9279e16e869093b732d4693811f0072055a4dfc6870712460a3b6c9bf0eda18bc0c8851f0ab6160424b84a9095e056c21e89db023e45ac093817b069247524edc36914de22ec5038a89025a0f9c74e49bf8eda) (ReplayFast.packedGroup 6 0xd844ce495f87ce43243c1875f1fe11ede366826c8f6b408439f47a9807606ea3c8c7910f51123e24790068f5f04b41b2818e850b3a5c6db41098212042c14247738356069c185472f81f6041405b847108b91b3e283866b1dfd1a5e1b4895e8d1f0d841b48a208c63199472245bd83ce43b22bbc13f0aed1326286836520ca3a1c16e872e881706ac0d4833c87f300ec762414781e2051c48183f90b7a296a1fcc0f1099227e433e812d0816295428384b30ad215443188a3f1abe3d3c1fc8a871fc61ec2346c0cb200118c607884c913f219f42058a550a0e051c4818d5f0f6a04441bc44c981e2102c0a389030992147c76d89a914aa43545248555095e1afc530867b0c6228fc1e385d71abe3c12318c55501061a5a264c14701e2240c2058a5b14aa154428384c9147e357c4f48a49094e158476589a90eba1eec7538773219a10c452844c994aa154409a8507105220ac0418521095a05646af8111023a04642648d05205a378453087b30ade1a3c2ea8429084a419c3db84f507de2aac5288de708ea03f4524809f0ac20f447b5440b828e03c4481840b0ae616f686a8539804e2922205c14701e2240c52d851b105220ac2af85f9225e0e848b58a490cca28fc09a855308fe3cac4fc4401810204121fcc50709661a3478287b10f761ddc75383f90af10b0630c82c104d90a16343838920360c2c1428346858b0f9c239840a83bb0a4c02a81dc828f03c40a38a5b0d7e03c4530867b01e2051c52d82c51dae145c7df8a5483131da43808188858b03c40a0814714b6477c524414781e210042b0851502520504253853902da459c7af89d10222051c3768ecd1c161e1c2bd8529031202dc08080fd058a3fac4d4831d035e30a229cc401094e03c428a8129142e14e437d8ecd028e04442de453982ca04a40c480b70d9d10060788a4922ee1e1c76687810f06145409481410ad214e44fc8f711e7a3fb4856867d02220c6455d87770802473451f453981e2292429c8a1722ee1e1c7668573025205b4524851522661b1c2b786a307121a1c35e91630c8a052c52a805d08ca040a29cd1770f0e3b343c087831c161e142a9812901e215a47f790f302ca1ebc4fc835d0312298434380b71f6a1a642a38553056e18c45618a51135211d42168f270a7228fc2568ac09ed73adc2a64ed582da3b52765c0811d951dce75387730af21314238904a9e6717ec19c4f2b8cfa2a1a76ac3550fa13b2e16281049d8f15842a48f6b1bcd3aa62a4900c9d1315240c04e3f91ce03ea703c607220208fc1258d069bff290436345bd894e15842de4df9a28e29026fbc101020a02fc02580229beb129c0824dc1825204b44754d21a00a113264cc4a51c1d2b0e0e6914a94c7162c01149e7894e04024e5c55913cd0f6679783a880830f646dc90a10081116e239845a914714341b4867b0252455c76c81918f0637fc0b040f183220e6c07886c68ebb175c347449d879e32d20c5c29d075103c6078855915860644078875d0ce212740c589cb1dee2a6c53b88c50cd6045c0338bf9161e1fce5168fb081e3062c0c880f111662a1433d83691dee44944898a230fe619c453e866b1e0e32643c083851b6628023f9c51f01e2064454283691c1e155c238913b092e298c53c91eb0fe626dc4518a009587147c4f3c4a30b011eae31a83d68ebb128c707418ba3921d742ac84a521aa3b5c27884f31d5e3e3c33881910736272c77b9161239e2a6c51c866b0f56045c0b68c8706ba2fe46fa818b0639272e3388191073624ac8388369224a321c64c88f911b70e1418c475d832247240788a7d150a19ac6fb89130d17147c2ad84af0b0117e6862851b023e32d40b5816907b2008c78490108b7b3d7c0bd85491b25112e2fc90e288330f3c3858fa51b810f5e2ac848b225219da14cc55d2261064635f83d705321064225819101e21994335868b07ee143446d8847109216f439d873f0f7e1e0475384eb21921a542388479090a175c544875d1d8e270246dc50d0cca15748be88db09fe0e8c47c834905d2424c0b1818091b70fdc286873b0e7e1efc3c08ea709d604a486486950fd21f9c2388479090a175c48c88691d8e237a345ca7d22fa236a0c8c6bf07ae0a6420c844b0cd619942b780f11bf21a1c0c884ff0b7a288c7588a1e8323143433586650e721cfc3df8e0b1d4e049c094857f0af614a40c680b70d16272c4f38a6f1bb22a2423e81910eb9272e758917d13951a2e5318a7d227e244a225c665073647bc345441987360f5c14c866506c21afc51880f1144619ac515850d06ca27c434384190a8e152c225855d0301112e7588a1f0aba45f40be88f902223cd47668787219211c46c9429987ae1afc078903d1462288c286844b05320d242b0817b030204440b1909311f2047c703444b87ae40f45618a1f0d7e28c42868e8713e21a1c0788a230736106429f85470a96112c0c0835b1b261864253848d055611c444c8a2518da114c5b590c901ce0f9c1e28fd70f0d112e338901f089611c486487830f0e382c3af878101ee433c2538a251f922262561d03d07ae1afc518850d1d0e27c43438825104603c4511856f1586106414c83490ac234840bd81111b82381e7c68a2a9b830f547b79158958740f429f854b23ba151c29f80f114460e6c5618c95093e364a561c5470a7e)) (q (ReplayFast.packedGroup 6 0x25fa8d3cb5701b62bea70ece1d016502b620380ac905f15bc41751998266238a8c5c3971b69026e04d816701ad3c6e78d8c249e6f08fc65b4f1b988e08dc5ab4d5f918219ac45d4ce59abe2972662c1a703520a4265dc67b1e0d30466088f5b1e363422608ccc519ca08cc65d475398221d4c79b518785ce33328c1c2dd2251354666982e11aa108061008e288c4f189c809516984b63faa89ec30f1dcd44761bf83b8a16b1a741b682cb227a3d0284ac7b5074940862709020a0c30d8c1d14e638696398a827c3971ee9411628f8f849f2f14347cb91208f7f1ce43df862b1d1e3f062708fc09ef704f46da4e6f872239ba6aec37f1ee901de09980771bc9339e33d8e8099a3143c82783a2989f411435e46ff8dfe3dea60fc6150b3d126608b84989213447463c48a986ea08a2441cc7917e20ba4643486390c6220c03580651151218e4318908981f16cc1f04c0d888210141e4448788b2121a600c2df05c630da190c32519120c841938c4c864b0c841928c4e97ff18642274a3b947622725fdcbfb1aba303417382d9181d2fee5fd8bff19ce0b8c6674bff85b60ba46684bfb97f62ffc16e8c00981b357460682e1183d357617582e505be3572389c0df16ad08d685a823504a608f45b642198e261c6c0e4800504313bb61cb863901aa41824f5c5131dd914ae1ac89ea894b14ac84a845c83a712940e987d102f6152401e844c83a732640e9512f9bc244ba8b2cbf11d4a31ba737c13d01aa066224cce6f0a5511a624c8468a18f146c1d085f9218d458e1c88f74a2af047c84343ab87560c628aac00b22a943d61ba90f4a2ab02745b9514b834a069c189820ca28b120c05590d5216f42dc0795107a20e30a289fc01f003a004c283513b9c7a09a40dd4a63834a298c71d41218a3604848b451318cba0b4a897cf690a5524860988920891b1584218848d158942fe1e487470e1926be85f89ae8347068c11446018c0208a2894cd59233235b27f9c57102ce3fca893c11d02f544568888e9122414446286857e8c630444318510d861e3c62885c037038100b60f7802c99b3330c66c81e9195d2ff65fe82e319bd065e0b38196a17f442c85f8241235142fe8858b95049a42fa885c24f04a209145c649afa21626bc5b78253217d26be12489aea21733245bb824719c9441e62e81ef1901236e1ba88daa1eb0a9c1a983b8a1ab154c241857ca14f12e425e86749e7f121479f471182ce0d540c046cb8d0e1af2234c0c9224e14f42a0846908c313ec0c9445f861e3c3a0c4c47d08c21e0c22f818881530eec38687110e8e1b2c36d83c9015201b2847c00d00160ccc12a82290b2a0b5a708c4471c21420e0b68e549fe300942d084471ca3101c1e44c119822306c1738bfc9b9f0d840b2850d1b9e3d2c7f88e0b01da39420c6c16506c206327fec3691d1e382c86a44618ebe382c23041898afa15fc2928188928b11f47ae878309bd1a5e34b8944898b140c2624fc78d063ff21b9c50d06e514ae282908e808f14ac0234f958a1e3e520a4c5130291103e288840e9c2300bc7084e7188f6420a283c1851ce10de628383788de311cc378460581222c1a1c1c3cf07aa1c2c28c8fa50222046c5558383028910ce219860489c705947478e0b0d3a442a26fc0b908fa429c2bf85290a4a137c0c68fc721ed0626271818888bf14a42be41898172062422f50f38c32114a876c47d1eb943560c6818f0a6e1392867c4852191429e23e857d1eba1e0a850c6510c8e113a849c619043a0aac1ab82689da33b442bf5091871a406a359ce0b1d1e1acc35a8537220d1efe1b487390e7e1efc7478ea7213a13925b9c2691c7a098a4d7c24b16e5220e4418067135d42162da8daca0eb3b3c0a250679546058450850558a1e419276cc6ed1d9a382c3c38ed89bb31bb40a5427f9bb209fc2444ed990ba14a47a541618a1e04a41b8867f20aa3b6429481609ebb1d7c70580b9031e06342748f5ca0c704a40c7505182223882712c50d1c49413e74b857ea0971e1c766902683233b64094850d0cf645540c850078bca401a816cf1d1255409e2868f34a03b13cc18550118c6a2a42806c66522fa357a803c5e10b3d40162538d92a003146c25b4ff38976413a7f8c12922b53fb623c89d89fd319ac5154fe386d20e8a6e1c34f142d19ce2c5859b0ce51f0e6e18a51017211f43e140cf819e29527ebc66b1e9d38962a88e249f9705b48df4fc9825241fa7e1c66b140d13162a884c49f7f0a6c14e898c9d5318647544fb983b20a3a7dac51908413e3e2f484209e3f10c4828456d8ada3c7a749c4312271256e24f84248a6b12140338e92819f1c2c758811112b5030606780c088c302e429a84e908c11226218848920253cfe03380f48dfb1bf470587650f06429c22e4ee58ada18b47724dd3822e3cfa1e8c48d086218b42b683ed1f723b9430a83d11ba53b962cf8de91dc93e3621680b91fe53dbe23e8a789a0711f451241b5886206d24acc11712b11a361f6868c95832b041334b39967233a40f18d02855f0abc71f4f6b8a9205f2795c11f02ad36ce2fe8db29e4f199481d4f058aa2045c3358fc49dff05b487a41d38956074a76dc1bb0d9a048c26d4ed7839a470a0e9c4a50fa21524690405b83a6016a743c25118d12b0e8498f350a5245c2560c2890cad288639b8712933b) (ReplayFast.packedGroup 6 0x181e30388e49b6704a46d94e43831e239472189df0c0f3c1430389dc9c871b0c4e8418f91ca250c1cd818f1dee383635f89e48c0f222c4a188e51c1a063c6108e0f1782181a0c7c9d10252222c28a89df114614d44f286a3031e29041b289cc9c1b222c4a186c513be3834241848508fa27544e98e9313b1383636289df11ca14542bf87871d9a3e9c813908d13b930f61cd868b13be0d6c405880d187a250c05e817a987b273c406880b06c230f44e68135218e0d2c74d89dc987b273c0b2836107362034405838113ba349c1ad8184986b30d44ec8f450c6a03544e98f1f08fe275261ac47d08ea222c4ea82b7018e279a26fc12b0a1e15fc66881b58f061e1c3948ecd05e60b6c845418f93a604a444581b51c16063c05b80b923ea27620dac88b13a61e0c61089df22ee137c0da89d498433db44e9474f9dc6250a397c2c500ba1cba298ce710e9e14c48184bed87ce3a725e0c0b908f60f9c0948fdd13d52d566378ef118f12d1634082d2967300a459c439f873e27aa4a5ccf903de33ca378c3c70de1176601a812486e30dc433f812b0d3a0b2c2ec485b8a1e04ac75f4767939a0db44e7474b86fe3b7a395c49320251b962c885ea836b06d44ec46698f4a3b6a0a6c85b0299181e24b89d88933019c24c45d982ca252c3954209865a0b4a021c2090bb2010c5f58c7c8bb3010c5aa823f0466483c1158b5116c21d9c70b40bb8b92116405d86230e6e1b92021cb55047e08cc907822b00862d445ab820116c9010e5aa823f0466483c1158043080e17645a88607037600dc56f460783fa080c57d45d9a402010c2038bed16aa08cc62e916915fd010e5aa823f04662d5c5aa8bed008608242d483bb047e17c40d08607045647040dd916916d600ec56f8b4500621d143a5870f0f321d0c5a9827916d217142ec86690b0508265aa823f241e2d4204dc1eb1c85010e5aa823f241e010c0148b51013608cc0ff8ff0813708cc9028afa80872d54119920f0086171c90b80430b8e30f490780430b8e171461a404396aa08cc9078209242e082461e920f008608245e082771841010e0ef92150b522d5411f920f1c1a48643cb87990e8e1b6c1e4843d00862d4c0fa8b508087077c5aa8233241e309461d809b03f203640218afaa433077c2d485dca42f309461d81f718b930d66108279186930f60fe81f5187948562d490de8413077c7218b550466483c7f8920503fe08249005205984a080c62e4ff195ea2bec0fe8afe9c87171c20385a921be1d0a5f6c60717d9308e11581ba806300c47214beb845617fa5aad20f1846485c9029217241e308c1158b55040231525aad20f184608ac3d4921515f2483c611822b1c2e31445f58b551fe21d1438781bb001a1e940de8c590b12312c1718c4905aa0bbc17d8c39039701142e381eb0395485e3039202a42b483c61192130406312a909c22b242300dc0dd4feb84563faa907c23904a22d52906ccb50ce1480661482391895470611587a5238248040fe8c83047e312a8e0d1c103fa2d6a5f6cbed16ba2d5411e8b66914b110c07488a4a4171c3c3a1415b8abe056a904c22b1b99481e6548407193d48160fe8c4a97db2fb462b823b19212fb6129823f189916561159203013617d42dd85951b5a00fc01b8bed04622fac6288af901ce481462c84c31f3a22ea902c5bb1b992fb604d85f5240616ec1158bed16d6373688b861a97db026c2fa8595006e2b7c01f8b610456480c2dd8dad168a130c5f688bb01da19345b14bed8cca19262dd8dad1f3917d62fa8b55045a2d422fac2430462308a2d5c22f16a9165611587492405026e901822b188e2d5c11b8c250136165401f87488b2b08ac11b8c250b7636b45f6861b222e31b463184c30abe22ec0558a7c88af165430d409b96ae08dc612822b0b7636b40be861b0b2a17d4635866f16ae08dc612822b0e9231b45ab8237184a08ac2dd8dad1f3a2fb4004803f006e318c57d84c3117602ac8d380e90b562f0c6328745013619243be84571b9a319a901d20123810cde19b866105ad4806900824b047e311a900cc57046231a28e0cb5716ce08cc5aa4f2f8256470226cce1709b117f609585fc873f3cbc1cf51f989e647e28ffc3690d65477e270814a9f633ec40be50a3807e428a869c79f0a963f3a7ccc06f00f615842538f9923be3482397c3e7085a1cba161c2c3010203ea3e6c741074d149628684790a4a434c3af87650f061f342bc85271d651496286867b0a66149482f4f978aa23e5a8fec5711dc6164a198c1670ae212ec7f983311b29129621684a481eb0a7407a4fd388f63e827a4cf491fa547ee23b8f8ca3f3031c6f751f7826237bc13d8f74a0c30a141a590608f8b04a43e246e98dd21cfa295c5610a553436686815e9a4f17e41d08d26a3e7158474484529ca341cc83e4cb38356069c1814b398b4a39420d6c1ad196607ac59c41ad835a07c459c4e9d86d204a474e51f1872e035435e85470a9611bc27d819aa3df400c1438eba9e8f3d1c2bd44498cd61122050ce150bf6028411451eb869625728f4c3511285456e096915aa3c712f416b4dc79b8e05b44ae51df886a39ea0c9c1310325477652e91cf9492009c4b44f0994ba051c4b44e3f81e221b2404cf091c7d1fbe40480f10fdd473685d8854a38731b462d82e1184946fe4c391a98cd6))) (q (q (ReplayFast.packedGroup 6 0x12cc42444b1828e1fea045c84f0ea2211421e882b0962142c83b87830ebe3a3c216847907ce004400c87d910aa43dc89087fb10b2413c04586d5160d1d5e09e81988ea3210c3a7c5611ea615841df83c30e9719342264731894e2ffa211c08908451cbe87c8a1316791c4628b91128df715841df83c321e51bb61df83c10a3a12a47c746d58fd2019c41b432599120c9463946c382ca426a297c52f18160b845fe46b5a252461c6a8462b82ee38d2303c37f1ee515e634e88588acf18ac1d145578a3e04c48fe452f9816306c16f8cde89db081c8854235a20a08d2272c471220620b203fc07f0209137e5b88b8504722e8a247d0b70af1122612d87a488bb185c8d140bb8bde02ea018c5a3080e00c2207cde50a423d421f2c255066645221eac5f121b10f4606e8ade87432e2c5b8822d17090e061f383c7085a0b1479d845c86d704ac83f8ecf21510c1e1f384b3078e1ddc27687510eca1cba0c7c52709c906260c488e5031e27944f0867b060e273c4f9838112850c1e1d089d106aa0dac4ef89e1031e279433d818911ca0c1c4e68387128604a47de89dd0aae41f21d0c9e1031e27940c488e507023bdc4a14381860e3b8c4e6418f93c20c1c4e6818911ca0e4c7bd8943070227448b089cf028e063a1c0c36b0d86277a1b5c307139a0e044e789e10e9e0dac4e8818911ca373c0a3888a87030dac2b9830713da27321b5c573060e27340c4837d06d6273c30389e086d71d5c18389cd06fa250c0c488e502523e044f0430793c2062447283a113be143c18389430c0e273c0b28fef06d6408c75e86fb1c163b641c0866502221e043c190ad13ba388479e857f0812274a1d0c30712860e844f086c5028d0e864f0867d060e250c0c488e5025625347de89cf13ba390c28b85571b662792183c189060e277c17783d10632274447289e10a2a19f40958c2107ca2af455d83a108d21ec477d89d887a30c1c36289de860f062447282ef101a202c28783d513a20c1c1e889e521ae1d9c44587110e9615844ee89d5022e463a1e8c3d5091d0c1e207818911ca04ac1ea89d102ce143c36089e507a215fc3c187291d1e0c1c17986b1139e0b2434c837706aa0d021e8c18911ca04ac1ea89d102ce143c406880b21ae222c29a848308fa274c4ea89d90ac212241e8861d139e1ad4398830687ab0f541cd85730d8d0f560c488e5081e0f5461a84de87ab103c0c488e50256059c287880d10160d741af89cf1292222c29a89d313c2450c37c84f109fa1a044ee819b096e0f54764440f8cfa27821ffc12b0cfa3cf476e90ac87f70e5c4a443e5831223944f085150cfa222c0958c2113d6019c37686d51cb63a3c1fd83ff0ef20f9c4ec849707c90ffe2978e8d1c190fee2b38e0c87cb383c1fb83e507fe0fec5838c9b1f3e00e47e68df0874327842888fd723922772183c12b1b89062618389cd081e39c44ef8db7074227943c18e8f1e82273c0c48ec112850e860c4904f12850c1e0c489431eea06241c88942859b1a0c16683068313103c73889df1b6e1e1c3c08503031227347eb89e0831339c40c4888f139e0e8445189e08743103c73889df0742222c6db878f0e821e0c4e889bf13ca0da47fe91ff016e18741d382971dae3efa447c40f1ce2277c6db888f13a20d841a58e98911f39c44ef840f0aa239b43abc6c113c906262078e7113be0e844458db70f0615444ec90ed0312273c736836113ca123e36089d083130e844458e7113be27640c4861d081e36dc3c190ed216227941b489d1056a44f2207c3a1111639c44ef89dd0972146c24789431242275424190d50f06382c3af89db139e103c4ec90ed017210b487b83e522ae27443d78369139a20bc4f2440f9ce2277c1d0888b091e250c49089d521aa1e0c4ee840f13a6146c25c888f13ca3bcc4e681350eae1a0c28d811f096d223e4ee888f0742222c24789431ce2277c49089d521aa1e0c70589dd0a36103c4e983ed097220bc4e689db139e36ec8ab89d093b739c44ef83a11116123c4a1892113aa43543c1875f1c16120c2a989dd081e274c28d84b902ca39b47f78f8d13ca27344ec83ed105d24864ee840f093a274a247c41113b9103e1d0888b1ce2277c867917d0cca1e1c3aa87811ce2277c285840f13c245f4332811f1e9e3c5c4e6440f93c20e844458e7113be1214285840f1e9e263418889cc8823059c86243a1987a274449089cd074244344ee43a1987a274449089cd061e39c44ef83a113a6142c24789d508fe0f1c7c99049022227843c381571ffe1d5402e84111319123e2608c3d13a224844e6830f0742274c73889df13c2276c0ab8111023a34142478fec93b713041d0880d10163e62490c9e10742274c4908943187a274473889df101a202c74989dd1a4e17e489383b313b53a4e4f486cf13aa3b544e743a19d26044461e89d10a42020c74e89cd1ce2277c40583a113ba27841bcc66b0cfa0de274ec30f202d3a4e0418921128630f44e8880b02ae0c3c4f089cd074205ec4ee83550d9e273a490cc3d1242274261ecc3d07363aac4a1814713c139c672989d513c2147c2b986bf0ab63db401389e51842250c33d876f026245ac4ee4e5389464112451c9df0d82279433d91570df22772303c94313be181c45189e50d82051a451c8e5025219ec45189d11f7a27740b683551ca5) (ReplayFast.packedGroup 6 0x140c28489228fdf0c8463847ed834e06a414741d583aa0c223f2ca0308fa224a3f1c50d0a062a5a22fc13508bd1f762f786208fb7146c25a47d7807607023e9c4bf23c51f362458f568f7f1a741b183a31d02408439f47a1883a3e7a2edcfb70bb51e362d485ef088e182a39bc5c9038d1c6e2f990eb0b8a1c6c39b86208ef300ec0c14777840a07023b5c1510bb11d9e25e84b91c05121e07184868093037c02444878882121a311c5c921ce28843114765845e2eba3a8c7510eca2e0c11e8b8c8ecb094c11f8d088ea32e54685823b1a811d3670391010462346a384ce071a6d08b61168243049608c465f422d8e122ddc1168b888e1308cc1228b6c8e0f102438446f38b6e429a376c4b90f411ad62b08d208c4f14f423340bb880a229200fc01f1aa244a200fd1830d690076009801d003e388a024c0490175121e31384051c361dac24340bb812a02ea36acb49171d0e861d086d5198608c465c46d5848608dc68345f58bea3c6a0b8c17120691ade05b81988797101c1e546a98b4217143048fb70bb91a561b487be8a6b144c29a433580660cd2045c5130115189e2d48c0c805b090c01643e5a11e0f92104c2f9041110de21b86268ce719647be4577872615da1dec2591e65028e05191e6808f0ef4023466d998a2862084c1070211183e28790988b37143c8c745938a1e2b0a2c5c50f1e690a662a4829887a70da41e941d983b20c222bcc6a51f8d155e2b0855f07c513663d284d889cb1694223878d0de6183a19ac5ad0e9a0672087c335021e386226dc24504962d42020c55d0081134666d824b16e1108e2118b1719e607cc67c44238846079c0f48b2888472c7c0f58d3483cb108c0f28cd88847252c65741e583c2079469a44218bf6395a1ffc1bd0376161c005822886e70954509434d9b9213f475a42f38c7247c2010c3970c7203548f886b7189d004601084211daa0bcc210801110aa0d341b990872226044428c882d10861fa42a9904b1ef10dce42a834d05e6211485d884910861fa423a8dd2869b0ffc008834d10a90bce1ff884f0842455c42a83ff084620c40ca90fb06e642ec18784d109ca0bcc3c387810d2219f433d86c11039108e2108011030e2154422801f0032035c3ec859b0b16455c33690bb0845134676a842087ff10841aa91d8811711ec38340219056004407888548023022c41283ff109e1fec26884db09e605c400880210ab6444c6f944db9d861fea268c7fb1d821fec1ff808b103e1afc2ab44bb8cfa04ac3bb4421811620921ffc08b0ff6209421083ff10aa21141c5894910b21f6433d83bf196a143423e857f0f0e1e0476687e9222614642af83bf196a36f433284db02221b540a1442190aa2114424838b12923dd43ec87e908fa3e9a1ffc3ff108a0efc1e0884308ea372427984fd1d6a1874321864112be108441b44b1871e25221ffc6a30ade0f0c25d816d205d0c1e63782df185103d603280f48117215404586c5109e0ffc183808b0d821fa442c836f0321108e05c8bca860f0ffc0458845084612c4183830f10621b043ed430790960efc65a91cd0fb214341df8cb51d5e443c1638307102a204c40885511bc50c1e2b2867d025a210c4248307106d12c600c83ff030e007c06c80d7108a02e41df8cb50ce647345e5442381161b141df8cb507fe0594422836f0962108c73a884a8963022c36283bf196a0ffc757910f10620dcc18784b1129a205a258c4e523423a4417944238fae2a9c45d43ff8ff6022c42283ff08461b041be81670ae20c7c25d8d950af2153c2af856107fa216433d881b109e210c1b690e4892b08148db44238d8a022a1ffcd5d01150bce85290491079022e42a808b1056211425d83c105e6108c1ff84b10a4220bc1df8cb5092a22ec7cb87da892b20e4286847d0afe44543c788070ea21d0424a86a906c21ff2258c7e9108a20ac045885505e6108c1ff84b10fb22114415808b10aa0bcc211813d0ae20f0423e911510b21a1c2688f05109112c6415885501e21fea1ffd10f224a0ffc3dc84b087ff3abc28683ff150a41dc3c18e0b01263b8c3fe43ff87fe1fb423a91148847022c21182f310aa022c41584bb078214847b68839221e20bc40187d710a20a748a942f3811620ac17984230a423db441c910f102e200c3eb829d0b26456c3fb45938ae204c47ba83970b25108e42784ab08450bce42a808b10562114376881b0d2a0bcc23e87d885e70d7c33e850d0afe1e0c3c387290f023b347a787e90256422c17182f28d2b19f428683bf002200841e0801f00323abc25687650e761cfc3c08ea70d2a36dc83b85d51f6a20ea3b2c35f1b951bb642a808b105621141df8cb51072443c37687650e7e3a9c6db911108fa22ea3b2c35f074e1f643a8c29d10091bb61df8cb50022008400f8019102a1ffc3e9855108fa0a742be878f0e821aa424a83610fe1108e1df80110782006428e86ed0952108a354cf7506ba1f322cbc4e10d610d36013883e811720ac04586bf069a21542ad859b063e165c3548ff30ae60044010801f0032210c0139134869b156c2cd831f0b2e1aa47f984a30df641143f7834d0fca03c43ee434d869a3c8c3fd43ff9d5e1f8a045c837109e1d44422808b10aa142c83b87830ebe447c05b87871d9a1e042b284b11bde3fd4279813d2226142c3f4881b07fe)) (q (ReplayFast.packedGroup 6 0x2d64ab8dee816300fc22940038162000c05a4b95813a014e06b80531c71229e516808880db0094036488181720e02430c88110c201ac4534b8b95d22bce0758b068e3b1c7457480dd15e51c7607080e716851b760b4812480a7014c06b45dd81da32322dec71d0b7916b61fb83de888306a46f48600806716b401981e3008a101485f90e28167025c36e80b28837106c716433588820cd210cc5c70bba1dfc10c43c9805e38741e4474984561d225c4c53d1d1125560a8817a815b168422380ac8a1314247b149058e1e38ca480c12923a923f67ae8e7c91b304a401391d51509232e42f88fd00d22362192c325119601a4463432580ca0c922ccc8ff004e24022a6c5990a9923ee53f8027153923be0138a5891af0d8c437468f8d1e23bc46b8363128221f403288fa91af255446b886e91df267c464468f91de2674347836900d623ea477c99f120a0dbc4774ae195c224aa488cb8915091b7636e90ea919f2444467802712452e26511836f12ed2e1e4ae8f41129d2e0e62c8c6d04622daa5c0c2431855137664884dd18552dee082864d135d20ee1258b5a8d13090c41d41bba42206ec01d815688af162422b41d98d1207624cfc99f10fe01ac44d499f80ce01944cf4b778cd62a8a0eac68903a918968a685e70c4a1af2317c0830c5d2dbe2f98045144317240e48a210c412db61188b5c96ab40ac1364b498ca2085221ac00b086914ce2998fd2965707443144435886a34823b6c5e913911a463b6869096530d9c7978f28963f0e8c6fe8dbc91af019c03488d687eb24841fa45a78b4243c2243c029090d0076005801c879716941e544d98f521362210c259084100b62d3802c886f124c21b40a9804a02a2084c6a30211117e22f918c8977145425d44e58496139258bc5b71b9906b602e81ac962706a48f74449822e11221e8d069234e03841e84aeb87364792311c6890c452aae55584288c6314543c08ecd207618c482e4ae388f62c1a55ec92b1e2623e247dc8fb06c2234a311c4f90d063eea237c4590c4510b62ff872e882f261c8b08926878710b455e43c187820f0c237408d882e0232570d161147115b681281730ad92b661968ea495a7004424d8920958b129c56241dd843a0772561c1291cc92af62398fa095773a543124ab19d324352282ce81074613ac2708f3087031414239838093c315644f04a338022239a245c635091512961f38473094913761288b5c82bf3e4c53b4133826601bc0af448b891619da0eec1dd09b91f362ac87cc85e70e5c0cc8ebb002210aa0ccc39705e6035427e819894333ad41c784fd1f6518e661d8c6703d62bea312c6390022189237fc3650dfd279677e903a93c3128c56246e982524572077c06507521ba407747598c32195a37bc6f70eb1277e099815e93bb151c2a4834093b70ae478149d9851203fa4eac0e718b9274e3088c1e8e63389c70842c18e621b34160446f88de00423dac3670a1e0e8c3da8e7e8297143c74689d302561f2c3e78ecd1d4e052c076857e8f6b149c3da49d39cc23a324e7c0a30a9920362c68fe51019207e28f881e8adb15642b649cd83ca108c01b8e3c937f06ac0d28bfa92bf11fc864494b847e2caa409cb2d03d633f23cdcc051a720b8c69444df8a1e3d1a11bc8131a36137c11b8cda819318d4064849b08d61e6c230c54908c11b962c486e492930c4c7ff4943808a171c51946298c520a3a490c3c10786119c008491d98222474490822f049232fa490ccc9047a32da48ecc111eb6093c83648e591ca24745c582491745247612982471a6d23966968b9b049635a2452c3c10786004424d8fe09147027408046298c6a004431447658eca07a40f38aea8ecb2b8c0f98b808ea32b945bd81eb172508ce3a88233114608c43b248a38466347c1238b88846709241258233170d212e0dd803701f520b6425882c911f34a466682451aad222e0218c828857400c215482d905a330a40dd1bd0612042c80544db9036136c619824316cd206e6128e8716ad08b6116881a910708c46024859980634741718d0e90a31d24384474d9072423c0e147098e9a1c2240dc81b10a2094479b485196de08e45c1484b9b7e32e41198cda907f1c6441f8ab0908b09145d1483f95a6091456c45cb8b9617aa41eccc3180a0b7c69444d189a2330a41dc24b19b520e62c385891eee08a2416cd2b1a0d1f763ee824504962b823eecb1304862bb238acca9193e100c6524685843e099a2e2c5c50fb918de31b868521210c96033893285bb1a7c32c86bc85b70b6c16e87ef0e2a20b216ec32505b731e46378b5505b60b745f883f9190d0d0e19e8e4d068520b663c8c2905ca2fc23f7cc79202a321a192c323110638640068ec4864700ec8d685891c750c8619283210fde0c8c624482b80f6055a403c807100920961638df48d5f149c357481f8262056240ec6a3068d206e1168cc91a1608dc5ca4817a2ca30a41708c86902b0ce48cf44cb8cd63c1c78584ca9027137c11f82511971204669c8cc305c234a22b3c16506c2159a406cb3d1c1239121ecc3d90295202e28987551d9a3eaa0b8c38f02e1201e40380e501da2bc2403cafb01c62f0a402cc65160e039c5b148038c8a1af23ffc1eb004a47123fec04316ce315c11b8c328abb15747ab47f78b7609846d647f1a08e16021fec91d07fa) (ReplayFast.packedGroup 6 0x12bc08180c71e110cc607786c50662240c2168357142e3b4c77189f8885b1b14077848b120614547b680ef0d8a274402188a1147e2924033848101562c1c24b864d14a214e452a842d0fba2b9229cc5550de1122e48188a1139613bc7b68a3f00ce128c2458b0708f62942198c0ef0d8a0cc4282c9690ae614e2198c4a301de1b147b689cb09de122c19844a586de2252198c903114228fc528806715c50c9605b906283c72bec631840718cd03be2ad80ef0d7e0d2455181e3208a3db423884a3095e125c53a8a8111822a34198898702ce3fd486280b7152e0f0c897876083c703bc35f8aa30086249c7b68a75094a078c25784970c86193432888c1151a0c940338afb161a2c2c584829d0c3e18242d085da83c7059c7b6855b1c1e078c28280c71181141653a832500ce062458384810b322a02252cf6d14ea249c551898708de128c2578497150223045f68a8c88df249c4c38aa30692383c54b8369022e2b0c29b850486630da447e40ef8d7e156c7b680ef02ce11bc8228f751fea394c40f90c5092e0cc4088811d023202dc3228a77150a2a6c2528a908c8b191442090028c8b19ec84b8847200518c645788bb0ede22ca243cca718da03b4587446f81de010c35f86c508de121a313c4af23f23e12243cf6d14ee121c0d688c4890f24ac0338aff1dd20c62237c0ef008606b47b686bf0d8a0d2423784a3092e1934008848706ae2af47898b291dd227c2243c35b03120e1c18c8627085a2034416832f1dbd11be33d81671eda156c1a48e0f03c6121c1ae846f06ae16643188f131fd22c7a318c90f123e1dbc48945998c32113c0be803d1c56303c560446f9c1e0d6c0c483870632189a192c29b1dc103be35f857301de0c9482284a3150a009c4c5432581de1afc36283491eda15cc495898b14ee051c46c88c509462f04808832481df3db42b9834901de411423884a3095e102624b867b081225cc4bb91250ede25748f0897e8813009c1b488b311fa29e2077c6bf008606b41a480ef0b3206220d6c4af020903be7b68573069206b4077829b18ce2bec20484a308de234403389728813383c3388c6d18ca46a420487c5121d03be07788688c4f19c462e8c870536357a2ccc35707af2af41eb898b1e4628e21ebcf131dee25720d6c3490baa06b4077829b07521cec3c08ecd229e13ac33d89eb22461db453b41ad90d224ac468829b1c0103be43d89011189010e021865507ae03bc3628f0903590f662cc88c8835b03bc021864f0d8a09cc15882ab13a20f647b6899f0359116622c8ae687b3195482280ef0d8a240a182c58109f6189a077c0430caa193c35f86c5060a03bc1ebc27b090d03be82280b7052e0d2413982b1056e0aac1eb89e31186271c49480ef01560f6454143d786920f5a22cc94b16390f5e4e288c1130e249c0328458864b231453b892b00ce2c1c23d848115220f5c54243058d7e0a5c32a8043056209ec24382b7064a02dc8228349060a27244c5892b00ca01a2182c67b06920ea439c873b0f0218c449f830511a118c61b49150890f156c6da84f30b010f662278e17063a08da021c2b10085078e2ad8f890b0101a628a812907b1010e32a86530c9e191435f80690086078a22cc12906d20e9439d8ecd08b111be01388d9122511668ef915c860b18c48df8dbc8087156c8228f6d029a16042798def08b20c141558b07131a2c345858af10bde010c237826f15ed11661558b07161a2c2c578845913ae2a3c4bc804306d209c45814305960e2c345848af108b2175c5358907060a25b2192c0f110f505360a6846c83c71b144d486550d8a19143298069056e3db44508b071612078c192889f147a120452343259e3e078c51e847b149d078e2eb8a3e835b010c585414d88d613bc035c53d0b0101a632a86530c9e191436282ab029a122470b8425056e01a45e781ac80d3385c21287a9208a01a418e81e280d341140348e4510c6156c2c084ef09e611b46f78487064a2f945df84c317c501a6035806500d22432035c8ad00d6219a192c5d7115e019419280b9120d121e2048bab178a2ef42618bca83c7360c6c58bdb1b12121c6bd414d85561954329864f0c8a2ebc15b814d035b3db44dd888501c62f220a6c55b208a3db42c084ef08da05340d681e301c6218422c88891b4e33b41378b32975f19543228baf056e3db45e7cbcf1377156c822858109de13cc2368def110a0c945e380b913752f3e20489b0975f2f3c36281f10caa2ebc66b4bcf8d8a0adc0f8865508123db45d58bcd175f411418e4bab81c622ba0d6cda519d206b411c826f1a45078e5e78be703c608e45e8826f17a92cce11c8d248bbb1774599458f8b0a163a5c6c7470e3d163e2c7861a879700a41e54b43821a0b42599cd9f1666101c6cb40df96862ebc06f4b43971a2d0a06fcbd701be34f25c6cb8d01ca2eaa5d8c01320b52ebe07580dd17c12d365a68ba909862ec2229c45316422e340748d3c86e3143c1b848a7806a229a5c5c659230928862f78a20866b101419a41c98b8e00140e4471d8e3a317a471c04d11c501b6022806c92af150480447a39e2a41f22d3c7a30b4d17762ee8d9908122cc21e4c0970791177620184051669036e3d4817a815b2a0453a8a9707022a3204ac09501b602b2047c0130016023a2aece2d0aba38aa229c5dd1715))))) (q (q (q (ReplayFast.packedGroup 6 0x28e447c8a3102c227c209fc359057e466c73386d30abe061489f811b0302152409f843f0a5a004432688e71bf50c6e08181df063607c615f83592336399c0ef9127023205445b980fb22aa0a24569880882071b4c36081031546261c51a88c103e2138449341f1861e3e0c50841038d82040c4c5867b10f6077c15f835903e223443db8977225625fc1e986c513050f4e43d80650aa6120c26984df150e0f4c4b941f18cf61b4c4ae869d057e0d6418787fb0f6e253c286897706da154c8ca4103901a1b040ef82bf06b220742de830f0f6e040c40f81f102521c94542481f925645b448945bd8d82203440e81df0b79040e013810303e22a122dec2bf06b21fec3db91af22da16f240ec1df057e0d64369881d061e1edc47c8a2302521c94013481d8da628e44f890790d8a28c2406c6c1118a19ec369889906de1a740b286b10f9e39ac7c18893061e3d2c43447fb857e0d6436287bb0f6f18643db91f28fe73b4c4c547dd9402288c7698a848f8b0df46ae831a8f77260c0138a7e83af28ac4ae8a310cd6256209fc11b061a1b347628a630646427c09f84f106f6075a3d3cf0512fd1e867f289be83e33f9c0948c1283df07c40f78af503e630c23c6c03d09491dbe50789768de31bc4494437786ee0874728476591f6260a369c37506a6087483982a70da61d923b6c48308fe22ba3b2cfcb16e600ec13147258aa61c923a8d1710b151c96241903683df07c40f781ed16111bde83389268da706542af91668d6b143c0948f5510b91abe287812920ea21722dec94d140114e605f821f1a8910ae2618dde86ff0dfc21544b589e21a0425a44a59c5a2d5220ec483083908c629c84a483cf079c2de40b3846202ca0a5c3670295016e09f805a8c5f1484317466d84961e321e0c3c10cd907ae0f589428d4f006462f46978eca1d4234ac1df139918c606a80112005189e35390328bb32a4c8ce89ae8af3202c3c3456988fe226a2b2c01914b62a841a48ce7153914461b4851080ff12b415b807f1bed14ce24d8f4c8a6303c451b4513845617d48ce84da80ff12b403f45118e721a547058e8f0a52149c884450181aa22e2265c8f31baa23c2247cc091a92130c6a7448b872a3dd2237c0671e9111a61af83a2883b154c055848e882f0a6c84a4409872a1d5a1e9c66520a10bde319834c80d328fc4508069120507160e2867905ed0b1628986f705890e7e33c8e8087030f9c2888569025a19f42988fae826f1a5c1e9406994a22f044b4404382560d7c1cf401980321b1403481370d16240a00cc019083a0064822840900d21b1402185731eda125c8ee805d1fea02dc52a8a3f14a20e045244019881204dc03486c5008615cc00c83d8881304dc03486c5094641144814137828201a436280430ae61afc52e8a610cf604dc8e78a49003247248e541378d8a01a40a0855b0086102464c8f09018e04da204c4a30d8a01a435f8a6114ba19ec0a08043003225a40948e0f1f7a295209bc167026e37ba1ebcf5f082e152400486b48293040c49340ad86ae0622034c0ad00861afc034851f208a3db420e89cb0f422a143388a7715360f1c5bb8ca08033156c00c40698d7e02b41a4892b00d228e479187c5131501a635f80ad12562a8c362804300ba0d241ab81890292262c0a388c5053601a20a4c0ad0d7e2a8c495876f08d23db48e48387152229dc54d8a1511ea159408b8b7702560522056c409015a0f5c35584af208a11ba20bcf5f0a923b1c00786b48813189c056c3d7015a10247b690450946125c20e804300ba261c4608a7515022a344408a96815b10241eb8ff5016e4114021805d1eda128c24b841d015910263b7848b07ae105c51a43d787ae41142578408883b411428f855b008645f465a8db9083a128c7c3440987ae4114238851f0a6615cc1a48f6d139610221ebc5330d8a0f5c2658147095e3e147078501237e40ec3d88e8f22422572265c6c507ae051c299804300ba0d241ab84af1c1e46fc7c2850120761eec72c87b30e4a19c4277867b03121fe43fd88d112fe1e9c08b912b0d5e253c17684cb12ee18742bc893f078a113c8508fd113a50f5e24585330d560d241eb448b8ab6010c2b5816d1eda3ec42ec84b90a2e383c4e58655092e190c2458ace8bb33db4021816d0ab61fcc0be45338086059c3b687c5208a3dd47fa835d016e03e4822851f0cf63db44e58497218a18c429987b1197628ac5378a8914fa0f0c36987cf224114ce3af8e8f22423acc50f8533144904de0be81370bb11f16313876f8ab6010c00ccf6d00311db672f8f6d0ab6010c7558018874321441d0401982ce1db400c8fb08edb059c7d88bb10012005c02580b48d5f145433d84490cd61aba3b0c03521111bc64698027122919164d381471261138e5db8b3b01ce352a270c12913e6019427184e11bb1187e6008c7705d6309a0f8cafb18ce07c461245db98c22d7c0738b028b9b24c44d589988aab2bfc4ea8b5a87a70f4c4b589fa894b129443843d387a615522cccce5232110ae75d842a8aab254c4a3453986d2235a282c12305e5122e19d89ce885b0e3440e435b84560d6a198c5150b99040e489802711a103be33890711ac23562021c0ef0d8a297407786bf0d8a298407786c50cf6010c82284a30a0a059c40f90c50222292484b8a54808703bc02186c50662) (q (ReplayFast.packedGroup 6 0x20a2156c50f21810a960b6839e803f007c152882306ae06240d481a50ffa193c2fa42a5854a0ab43f3916106be1fe2156c14106f21fe41a782ad0b3a0c9a1bcc59d06c20ab4193d001003e0d241528e9b108d0ab61528111023e211c7778852803f16740d2858d03560ab43d08823003e1fe48b083af0fcd007e3d08111054a15cc00b81a503563f94429801f0d8e0c9c40c831906f2047c42343af823e19d437a42ad855a3bfc34c853f0816459c0c483511cfe0e1440c42ad855a215a1cfc1a9035610b21afc34b0a1e057c40c8327027a0e4442b87730d3a0d8c1cf434f86ba0d7c1b1834f1eea1faa1a7c327209e1f7a19ec131023e0a648a091d6854b0a9442643278d0e069c0d58395027a0c2a156c6a31dfd0a9600c859d034a16340d5866f0de909961528188847306a40d2919b05590226132891d0311005e00b83ad076a06a40d380890c760a3a044c01707660ed402a818903520694416401780aa06240d481ab01120cf41a781a5075e005c2bc8327199e08e43278d12869f0d3c41143af83520694178c055055b2a4c0c4408980aa06242ce81a9034a06ac1d8891d075e391c00f4017876e06a40d5833d00aa06240d2800f034e005c15982ad0faa20040d78ce119620bc44078cb3061e1f84044806516210ede0d481ab067a01540c481a51a22333c29681af055a2002193c57900aa06241a78327076e358a2bcc05503120d3c0d483b71a2914b60d281ab17dd14ae39d8ecd0e723a3c7058f4b1f823cd2275cb5b18fa320c3648c4a89c300440d4905888df42ac11943d3802200641f5817b023a379a1dfc01100aa0af42c742af802225240408119023a0aba1bbc05503120ddc0b1860686ef0d3c85a401190aa00441df874f114a210c3ec8cb52226157c38887e90a32213c1e98daf106e14d43c384eb0f021d54766846f1b790046270884f10922154008874f10860ddc24989e9106d0dde1bb801089c3004424b83768893059c1f542a98552062221fc05509b606221f5c0191fb509a67758188846708cc134818887af18c47fa43d3909e120c42143778c6a24821accc4d16da317a135c26b046a0622165c50d02bf0d7c23482cb0e721cfc3998ea702be15ea194c3b901f506160c28d26838b18cc8a1838d038a0a52023c0471b610c963c38ecd02563d8218dc5111fc50b0e08d83b883b30e140ec8e84857f140c2a8857b0f0e3b3428442bd8ac2129c412843500de39ec1eb424f9d7618c40cb41d386c204b4731415f8a52149c194414580ce433c2428578827f156c00c81d28207040c127824d16cd040e5a88253186503be1708c28819348448558e29046603ec14186390d2e091c1258c9081872d5c5ae824116a102f6326810480ef129c3ac40558d8a01dc15e805506b2399c360919b01de03241be80c3064a004428380bd027d03be03b835901de0154362876481df3aa43e8405580ee399c08882bd06b2466c08186c100aa138415f814501920df429580c300223a942838ffb02be03bc3ee82c3146a3b4c50842c38cf616f484b8ed3140d03be0778926828b0d6403b810321a20d74733811117120af436082c3063605144ae8ed322f6253a0a2c1450322153c2a98ac515010c6e4c58eb914710b0e03b8e6702220af41ac919b02061b0449387e91256234447c850d23423d0c3e487cb0baa37843968e251412247c475913f0236141c1f5916e857f0d6403b810321a20d747338111057a1b0402a84e11daa45d48b383250636153c2af88f5057e0514224897e80ab138403b82bd02062524040914b10623b2c16186510c9a084c88d8055013a39ea1a9c13510360c0a192c35306ed057e542815f153505162878ed910ba04a40a2878300ba382c19280fa8773032c519437f850e04021bacaa3004e2a121b8c14103be019430242a781ee448a03bc07706b20dc203bc6c500ed058603a82da80ef0a9c1ac8103223a01da09fc13f153e282c5178ed3124501de1ac80770a5a040c1dc837502c10c6e37b89868573204c6c64077863613842c5852d00ee2a7409fca0d152a28c47418aa080ef040c1ac813f0572162c03b83b906ba0dfc0f887e31546230451a8a11150219fc8cb40778fa2186437d919b1bce47cc13680771c550dfe286858b0ce2040c1ac82b907720d7409f83d3034a23d41bf843f142a27c4503869d0aa2417c8cb87e5091a280221fc58b1aba10fa2deca2b144627a450f443f8a1a10fc4a6898b237e27945c3443f92ba41e451c437f8fb20dfc21f458b86b24622296c10306b2276c270c31b06b2040c16d44d3a0d62a7221fc8991176230443d86cf11250f4e00f8ea50ea5076e03c81da80eb01d44ef4371820645e218dc10321e90c3676989fc8583154c54341f18aa6154453e41d7822e137a09fc359224d040e1ac8103027e464c0ca413f8f8a040e08186d30d8204fc18683130d8a05860b0895d11a21fcc4a7416183ae05848d58a9c83af15cc0b081d7124e2a8c1b88a1083af3704790413f938a266c49f89c906de04fc36289c2827f41e40c88995061e237a081c35903be040c733811106361b0409f82c103ae261c4c5876f12fd075e08186c51cce04440ef81f106360d64360813f05820afc36981d70eca162c75c86ef06de24446f08aa306622a6a15fc9271226247c507892a83af28d40eb88f882c3) (ReplayFast.packedGroup 6 0x14443c986a30736051c07e81870f5e290471f47af8abe02b4094850f06920a6c79c8111096a450a3c9c39b0dff0064363451186920c6c07e8aa30d462904508450b869203c41b2831b12510d9607880fd1e3a23a20e9c34920a507160a38a3482c703c4517412d81e228d207ec349038a02b42888a2703a603f482a88f681fb074c1a48511144e0714056812d06ca419474d8e650746142c0b185290e721cfc7058ea70f5e15f405b847101fa28a41b2812d1cca14a41d1873f1d4e15f450f8899093a120c51140fda18a03f450d4511825a0d9473181c5015a006451840fd810603f20e2c7c5038a14441a48a27025a0d94731831b146d14460e283490f8a289c1b2816d20aa0c6c74d8929218a2a620e2c511025a0d941cd8349056e0d6c1d187391c161ca43d780b7038914461b2839b0f8e471c39c8e0b0e521ebc288835b016e04b417781c5071a0ac418b8c7a8a231f143e38365238e144446287c506ca1f1c8e387391c161ebc05b873f1d4e0d2437f85290a2243b43c98a911bda3e6c86a8a648f8f0a6c1a487c5144e23023e2c01901e22a723dbc5fb0c2d05be1b0816e8f530aac00b82591f7211723d2c2a902091e861ad848c8f1b45fc45d4041824601023b9c66522fa46fa3b7c0c702011d662da865683d7169420381ea8e9b2c2c6418b67040a07dc65492070ffe31121ebc1670fa108ae08c811d002e0f5a0d1c22b034519a6115874c88af08ac22b412f845604ba2ecc22b0cd1062611585d880ef01dc0c445398a7206223aac78d031106ee11581ba80ab01540c444a5894a062206dc22b01b51106115844083bb07740c4475393c206223a7c22b10711cbe115872e8d0b1a140c4472d84564212392c22b1029028611580a08e3308ac8ce445d88ba0622388c22b0f511bee1158e288c9308ac32446f78456395a37ac22b23d1080611582008ddf08ac3d246d584563a82300c22b0c01123624681888da708ac4f746cfa126062234bcd5b03111a268e881888ceb08ac8d943c18782062231cc22b229118c61158da88c5f08ac85546258456284a311c22b1c2d186e1158e1484c309840c4425d84ba06220dbc1b70311070e11581c284bf097c0c4425b84b6062219cc22b0671096612c818884af095c0c4425584aa0622110c2210311087e10f8188837b08ac0de41bf845606fa309c61303110aae15581888c3318640c446178456186a114c22b045109b6136818884cf099c0c441b983720622303c6170311098e131818885770aec0c44223844606220d1c1a3051d181631880b48bff2c540c445f986960b2a2e7c11d023218c22dec019231116be1e5920b0e89167e1248bb8891f2d5c1248b66830b0614247824704922ecc5dd84c3169d123e24782530da9167602a81890bea2abc55680a08b1f2b6489884d28b1b134c70c8306830b301c5a6824b183a366c2618da2802300440c241d980220762060c011018101fe008807e8883004422040b5802202d22c5c0110c4915e600886228adb00442b6445d802211722a6c0111a1914b60088b128a0f004469344d98022401a237c011218d10660088418885f004477243ff802210ba1dfc01122990eb60089158874300443e3437b8022432a0b9c01102e50d4e00885068627004476f430f802239ea178c0111df10b1e0088eb6857b004471142b38022379a157c0111bd5090e008859e80470044011412f82f646cc2ff91f280b30164189812e80b3016400b8011058e17e412140598d8a0b1c02c82af1e1a270c4db89b1138227a44e242af8022146c16380550312005c26c818522fa431458b9117067208b2097c12f002e0acc08e8119055e0ee439a42af825e005c159811d023201540c483b9055e212c26d42439e1a0af2097c0111056005c6938055129206ec33884d280f7353469f82531725016602c865100f5032612190ae80b3015402c830f03be0b1c0dd910680f7016418782c700aa0dec773835303120414080807b05060e8202cc2c703be01540c480590192016409782c700aa06244aa8b7a83cb3f0c508412f858e077c02a81bb03c901661aa805907660b1c0ef8055025e0ffc237412f858e01540c489af058e0154326812f11464672097c2c705e10166163801700b2055c07d811d02320ee202cc01103be01540978059075a18bc0dd8017058e062403d8ac71a4e16447c883bf05a60c9a1d6c01103be005c16385cf0012004c00a880883cb0eb4868412f802201540ef81bb058e07940978521201e146c00b81890a5a08b42d782bd0c3514b60ef81bb03ca14848078229013a1944080412f80aa077c0dd82c703ca2b2400b8f0d0ca2004480782c700aa06240809119017e01ec4048229097e04bc11685af0b950eb61d6805503122a4c4d785fb0c9a228c45440339ace35ac6b28cd3164a00cc67b44dd979a2f7c1738bd8843b08740c444d397e2321c1758c28860f0c1c5f8442d81d62b421dbcacb15b60b8456a401f9706216400f83b688170064269401f85c6007a1dbc88316950ed63e9854c87630ecc18a4103820613721d7c83b18b90e7e1718c8686f330646ab82e31b210d7e14180fa84a339e45a342458e322aca121c24504a2353c121824486af3304677823f16f10d3e1218844848b2eec1228b96864f20444478689174e0b845b8401fa16634a200bc017003e))) (q (q (ReplayFast.packedGroup 6 0x86c1f286570d8a068c233853d0a9202ec3bc81c0817718d424b86bf01a6032c143828301aa09cc1c4821b013a0f9432b86c5030a1f3411081a90d1206dc10285e3040e1574270824301760b3c18140bb826e2e7459380bb1ae1068e2b584ef09f613d41f685cb040a13e427d8309026e31ea05dc0bb1add061624b82730c6a027410d83e50cae0a0c14380cb034618c421b809d07ca157439790570ab602741f287cd030a18e21f2c71904ad086e24b863504e60e2404e821d044e086c30b821d092e18d413983890032195c1f2853d0c5a44e42f5820511c90f9610e863504e6125c32b8631013a032c10d822707120a1c00c81a907ca27745368339030b006401d803f2146061424888bb14fa114c055842f090229ba217cbb504922e421f2c49702da10ba1c4c5bb0eb10ce60e187490eb1086e0d486770ab21f3421884f507e616ec2268441007e15b204cc5f30132086a197c32f097a461432e865b06b610e4236833900320d1c18c83890d8d0cbe25e835b0dde10e40fb846d0da6002c5f5862507ca0cbc23983190a1713c480e44bd876610e621c8475875e320a239d0fd0ce111b65f5920c88871b1c8a1835a887316fc21c8561241110e619c862502f90ce65f585410a920ce48c2874b08ad0ce688b833924050eae101921282bf0d2c0af439986761802192cadd05c22b3218dcc8d16c6093461742ff827a2d0a17dc2c70d790b7e0a8810483db03ac22181ed03390a4e149886a857f187c21c8bf8852703f443f40ef990e03bc6374261823a0c3c8cc854c84bf19647234259864a3de20f6c6e10005074631d81ed05be096412f820903a202b4752420985f60be414741d185be074432e831b057e0964130805505260824355864d0c8e11b465382eb17e90a4e02a82df03a2197c33080190d7a1b1a104c32d073107460f682df0c0e096412f801700aa117410486290f52074418b41ed85be181c71882df057e0984326863b05fe042c0f682d71b560cb43d441ed83da096412f863b04c20afc32682ff05be015482180ad05250bfe66b8c1705d6361a149cacf002e042c01a80230cc212f4752862b013e0a4c17f829083db191c15f826104be006402a82150c9a2c1c363863b0c9a0c6c15f825904c2097c02a86ab08da34cc0f68460865700d487f90b885bf19341d582bf06562fd416f8c748757098415f8c2e86570cac30382bf0756006402a86c6875718cc3378671203e0b7408f91b5075631fa195c261057e30bc15f832a88db2dd465e8ce919d611ae04b871a88c324fc07e89a8869b1a1c185431b8636006402a863b0d8e0e5c869834d0d250c6e15f826100aa0c6a1b2cc2f065731d41708ca68637005c00c86c7072e18cc869864d209e0c4c18c86711aaa335c1708d86861b31945b180dd178d0afe00c82bf061a186453f4041802e146402083cf0e163e9408d8604861b0afc186831b0c323dba18dc2bf065603f4238825f0c320d92186c63b08e20c3406a846b08c211b2186c2bf065603f430c8976857f0cac07e831b0c7611c415f830d090611cc6ea887a88e70c3423a8483063622e2186c31b038a006423b8a8b057e0cac07e80191e8a260a15fc32b01fa0c6c31d847104b2097c00c876d057e120423b897114ce02b477680d5143a29cc1498ff507220c3448542bf86360cac00c876d01fa18ec238825904be01540e988ab08e602b40b388b5112e008406a82bf05263fd41c888651da62242195c31b00320154195850b1476120c2b4450b8656015400c831b0a16227423b8a4d1e8a23bc4b3450b80aa120c450432b80aa1864524431b8a1603f4195847104be006418d450b8656006402a8a5a8657142c2a9847f08ea097c238876f0c76096402a832b0a56051c7a68a4e8a572594346896086571dbc06c834901fa14ac156835d0526032c195452b82020414065896d01062332285c25f08e21dbc30c89770c32015407e8147148d13fe178909086cb22cc3b78976865722e43b7897a86371dbc4c142bf803226143b788be842f006449d80fd1349074e00c887701fa22720b1cd191b1208fc5d040fd81fa058c10b916103a5085e10b87c506920afc18d8aa2857f058c3e28361069240f48928e9b0cca45f454d421782c60c7c1cd835b02ca0d841a4839314821a641d187391c161ccc0c6832b016e085c31982ab0525074e0b1831f07361f141b08349124e13fc0a385670e7221a42a990ed12261e8448c41c5803222f20b1c16301fa0e6c00c89ec81fb03f40788a1082c703f44f882bf02c6074c0e288991bba29044cd853f0d3e062c39f8ea71b6e28ac08f87da838b0e6c0e242bf857e14c20c5c34903150afe1a4831b02c700640b141d381fa04b428581d3057e03c450242bf869214ac18d81d301e23c7454c41d3815a14ac07e8db7057e1e3c3a081d30aca1acc1b288ec8d6714ac0568db70f1e1d040e98565057e40b22b2cdb70f060afc2a8850301fa0d241b486b31ffa425430e88eb11be02dc14b8ed68a571e4c00c87af123615941b4852a8f5f0064492879306921424766873b07460da42b2cf1d0ac914ae00c8349074614ac08b8a948acb0064550450b825a15941b487af0a16006478e80f1153d159609687af0a16159400c850b124915961a48ac30a6e0e6c78e85648f5f142c3c9c0fd0a230064506450b8a16) (ReplayFast.packedGroup 6 0x33ec02287430e1a02a43a3811507950d6611d8d69032a35f42d2866506b21c440de8c2318320de42c4800d00620b5c17e8745063e0bbc3878e27039633ec13b827917ba02646c74359880e077c0fa8cfb0b8e0d642ef866b0b5d0d6620387970f321d1c36d8b39015601b2184c589096d0ab61a588f884631eb445d41918a8a238c1594131826208c41c3819110f508c60988355112622840e2823106921ed4434423182620644760887a832304c41aa80fd114104c61a48191113204c40b290b5112504c60c8889310f62264098823111323b4c434423186ee0d6a098c8991da621a402a88991e821f3c7538349216a14a41b68191038a005c0988ff501aa0344066830f228208c445b90cd115908c605b81c50a02149445741919132064445d8309038a08c43c5889e8463064445d90610389064634e8309038a005c1a481910ae2458c118889f10ce0d8c66882ad08e23a042a986791162106445684791cde22da118d125114106461848231032221c489288788323071407e889f0a1a3ea40c887cb10be1e04793917c861307141be889910f60dbc4608aa7032222ec8868868838712e425f9180832b2fac12d41838be2060a092c5a9088e0f2200fc2b5024a0ecc00f812506aa01542fd86170e9e16ec21080ee824b0154061801f0bf60c2402a401f80aa0ad400f812502f6007e15a805506aa115c21785bb0fee0cbc31781c30c9200340ca82d7003d093669e824d198d0b865b58b5105c22d62181c30306b110be15a85f500a90fce6b4823f17350fb601d817a870300d415943718ac20d0a1b4c5bb007606fa1a1c2b303010cfe591830d84a62b92184c5bb0c2d0c1633a817a86070c0c12385aa8607311c11d8b5685fb308c0de800d1c910b3e1b383a70e721cfc7478ea7213a3a320eac1d5207206e412142af82f61c4406142758a7a3daa136c01902f509ae0948369074e3c4439c873b0a6e3a3c76691df0d61098e02c87c0843344ec0c941eb80b2148a014c02903d501de1548076842b19a412a41e9845a099a0ecc6f703a1064e549826283130bf4840418383d208620b7c2b70a6504fe7808ff90171033e224801d0ae622cc43d8027118102e64d7826c80670aac0e680330c5211740dc8088816b00642ad907d089202d405c8a35019e0d2c0b740cf816a261c05cd1250ae6009c4ae40b5803a02e405a90450d16125c224904508e229f44bb88b3150229e41b48cbb1eba1ec205ac449003a02d205cc01d089216f405ac977150215cc77b814880d3005c0b38193003602d200ec01d00d21b1409f88a080d304fc00e88c1017201a400e83030cf611241a886e910f502e635f801d118901a62519045027e21a400ec449003900ce2c8858505622caa00ec7ab003a25ec54686bf1522128c82286c512323bdc528401d8d7e060c362801d130e262c4b98e5311a225a433d8515224a2574367829b0dea1a443328eb1235100760c180b90946411401982b10d8a036435f8559003201a40678aa314ee24ac28e85e9025214540ed8ae10d9e0a6c1a88bd71e72035c088801c819f128c8228369019e249c8318e0b0e72458451a915f0d9d033e1b4833f22a21ce477b915f0d9e23e2034c0d900d229744818a61025219ec81f80ce830711ec0c186c509460fdc06c8e5311a20dc449f89870d7e262c4b48189224a25720c4c2b10d9e0a6c1a886a68307128c82284a30d7e2f04493892b017211ec1fb80d9070223ac362806906d200cc19f82b111f21b3c1c2829b1a8d04961198675152500ce25189cb0a3a145c0198e2b042a038e30c844e80671b1418e84a30d8a00641678033139604fc28e80910a2e08d40718273050e0492071c67100320d4426e8d6d164a359c0718d5e824b147428b823500322422019c4a30d8a0064167818902da272c28e813f0a2e13cc27884ef0ab210f418e801703062a4c13586150c9618fc0ec8e9f006609d408585d3055d00ce18e80910686049413a803d00660d4411ac671012233940f68b2c8313006416789cb0a3a145c2ac84a3086a062432784510c3608d2181c01917121d4a167c619055609b210dc6590cdd0856311862f089d07b64cf88ca83c32dac0c2cca701d631b20a6c04b09c1039618680e5167e03ac5e140e581ca1c4a065c1b704d901ae24b863500d6053205dcdd706320852035c4970c6a09cc035809d019609cc05d806b0032191c4d740cb8cae1c640b683ea8187032c06182471701032e0618c5f049a3092035c21d01aa032c03580bb04e60a0c143848d00aa1afc09b81df092e411418c820d041e34bc66a8d71217a35bc0f68b9c819701ac11082730c6a125c0d480cb03c21a0c0c284ef092e3e120c2c2730176061431a849708ce151c29e81a900d6032c139822103c20a1c05d828301a60274108821b0a160c2c33183a11b7219c210dc019059e138401a817a81970fcc06541e188ba090c2f386568197178c7e8406b817609cc1418287035201ac0f080cb0c6a125c303857900aa0c7422a83050611078600c826c83472bdc57d81e115e9032e24b904480d7015410e86bf01aa04dc05d827305060a1c0658635092e0c5c0c286570d2a01ac0d18cd5173a2c9c6b98d710e0e35d20d1d045012101ae24b872b0a3a01aa0c2c0190c8e09b205dc27301aa0a0c143809d0c6a125c35f80190712)) (q (ReplayFast.packedGroup 6 0x2bfc6428c8318962d6c116886900c6089a0f6c1ed1d4908b62aa8c5d190a312c5688b5a83db042c6e891b4821b04345a181ed1ba21b2a113c44501650896175825084373814133421785e21af20fac1d1063a312c5ad8c8318fa025c3988aa883db0c045a141d98d7a1b2c5a241d7805e16a4223860c8367360460a82e31aa506be1bc80a304961e6a0b7c1b31079028e0d78b4a811f0c9456b407f8c66005c25c82a904d215bc02a807f001200547b280c506520c740b789e7159e013c05182950d72075c12a862b0b1901fe31980170552036402a81d9063207b4091811b075a01fc194821f011e31745ad8c851896077c56841ed80aa076418c801706a618cc2af83fb055209a40be84b5228e05a415986bd03da07d401b858c83eb0d741a482a900aa1e9407d84710ca20a2c21182170c8a03f466888c683db0ffc0db8b490f49076600b8393148214e41d6914683af005c1a980111eca0c7416d41bd8aa2140c12c890283670d3c26841b186b60ccc11641af974e0b8c5cc41a9840a1bea0d0c09d03d106562db82f10ade02841c68d76831f0e841a641618462074a06ec16101ba0c6400c818f230a196c6ff418f81ba058418c867102460c740e68031002e063c0e885b720f60d6c2fa821b11b608941d0830a831f037400c8161063200c4338801703d2136c709821f075a15dc36340dd806219c426784b9098205d488b80550d8212f41aa917300aa0e6c26d85130bea07642ce809d014210f455a8ab901ba2adc55c8abf036606bc0d882a3171a0f320b0c67102ea32d2098c2a906510226822851f0ab60064098864d0112063c83e816107a502260d281a90111063e2de8671031e065413681190ed62c3a0cac01d00323db42de91bb208a1944338818f0342065465041a19eda1afc51f80b514ed06562038caa831f00742de84490d7e15cc67291bf016a2a145bb80271531058e1268b9082073a2c71240dba24e0dc2018c10300620aac15880da82bb161c11440c181820fd2098c6552089040e327803102060aaa08ac1a9044e13fa054c38d02da189c27f409b86a2370a024c33306b5010e2a881d680830ed43924031856a1bfc01882b705560ad415880950082010c27884fd09f20124100862324261c44213815d03da2b9a024c2b5055601240d782b1012a30a2024c2b500620ac44d4404185560ad41588031008206bc4d4404180820aac15a86d5056202543198031056e0d6c84884f109fa13e432786530092424434084f1071a46d404d82731799026e0b683471b5612dc3388ce506ad010631982ab056a0ac404a8031056e0d6c84884f109fa13e432a864f0ca626a40d780410093188c90987110136109c0ae8234808308dc66e8cd719b609bc024403185560ad41588041035e00c40548633012a2dc466e86550c9e335c11b8cdb04e609bc5e68049809232ba054c2b50dfd010e31982ab056a42441ad403185620ad41558031012a484c31182010086010407e82b7013602a408a813103161cfc75390cf1b6e43544b7895b14f9045607e887d13020a140c540a9856a0ac401891f7063900c600c82b500621b1a04dc55f0bb100c602082b105561bbc10092130c5e00c413782b91846002c1cc8271037a1c4407e80a9100646fc2788308808703f400c8983056e02a40218019026222fa021c2b5056204540a0831d05620aac020809b022a01940d7804302ce0e2c7ec851106ce33549098b26822b47dc00c892481530aac15a82f706b5026e1558019056a0d6c17b8aa08083006402082b11385010e15582b506b50106021827b01363dd415b82b1110a0ac4021809b01aa02dc1558297228a457c74b90cf1b6e010408a857e808311c423e89b5135a01044dc409b808602dc07e8349056e0aac15a82b1052e0a4c8a289350136231c28783a90e7a1cfc3738ea71e7e15fc499847d04fe24da04dc0fd02c5010e07e82b705560ac4021809b0262065c05488c702c7058c3c7874122bd058e86a8db7219e24d449c849d126502a615882b70086026c098819701fa0d2414b850f07521cfc75390d50afe24d423e8f9b126d026e07e809b01510456287850d11b902a6158893e8137010c15882b50556059c0cd84fd139218cc36a86bc80870ac415b80fd06920a5c13e80a902c6063c1cb83911bb6045404c809b132e010c23e89b31e4a26f20c7c0fd056225041c68393125e057c49641638562143c286893d022b0e5c7fa88e0815309f415882ab056e03f41a482970d5604c404d8471090a11f4241893f1fea0e2c054850f0aea1efc26540a986ba0d241d2873f1d4e36dc39d8ecd0e723a3c00b82cf082e063c7fa839111aa264c4c88383131d026e1ae8349052e026c1d287390e7e3a3c753857d0afe149c2cb409b86ba0ac407e834912823fd466888e0813304c444340958c661b548da8316806308dc0b18709015200c422c9169012a2e1411e8b9a812b08fc1298d14806302a408a8709046e026c018823f19e209dc04a8bd280632df45c281f50dde1c440de8c23174e2d2c2c4800d05c600c413b8b990e8a09e45a082d71c4e2e9418f8098813702a404d81158e1208dc08a823f04a6345c0ca8d14822b1c2411b8b9f170a065411e83f281531c2411b8d1b1746068411d8d6922d2065422c8d7d080e16941ac8d91091218940ef81f51832) (ReplayFast.packedGroup 6 0x2344a7867d00be1ec43de87290e82043413190c5024e371a086c0fd069221ec165915f015a2572046c0190d8e03f4060897f023e157c04640c181fa261c7fb894f018221ec6db878f0e82062c6ee893e8183261c0718349018204446828e2508e21dd46f08ecb0e4e1ecc49f82ed0eba1a5c4b940c1930e117c060897313d225da060c5611ebe15240b6900480a30064363856f021a047c2af87db0d3e014424580c080a3047c52e801712d201444fc894d02b6285a086ca5d201a006452d86c7000604342458969028e228452a8db70f0a378426283c50f0e1e043c1875f1c1619c46558a5d01ee1be42cc84e7062226a42eb8a3f0a421f0a086c01914b6295452e8ff713f1038e332917d044d02363ed869f1481014609a84b9023e157c65a8f190a3611bc417812106220564028808c8183059c19e86ec8167392c39b40a38a1e057a024cc8316ce025c18e831903be080c0fb82ef161631140228f7f00921d3438683f70dbe393c716409598de0e7c5f8408f86660852031c26f06bd012602285d1039501066348b6701ce2c2a012d0ef125d0036199861b0081000e00c800d0092018c3298003004a028c3638651020a13b4047852f00fe19c2047c65300c6074400180490032194408284ed0202068402586c70146009404a800d002e0eb4338808f0bc2178c85c408f9d2a023c2978017058e045412140a3804a012400b8019063a0c6436383bf1481009600186530092006401286c70ca23b2c16f8df9062d0096001800d002e009405180c1016605e47ff81c10ce214ba060c0030146005c0128653001a19c43288ecb020a07040a9852e8167000c051801700c6194c0e88133056605f418780b309da1a12059c0030ca6194408240a3823a20aa012c55f0a0e146c6dc8f2a8007028c024801900c6000c32086510d8e15bc338855f222e025480f87670ca607440068017004a086c1838123023618ac0ba80c101c610ea012c06301461904328865303a213b412a8c8318ba2d6c57f8c7f190a312c22280250165028e001801900921b1c04a901f014603ae52083188147000c03186710a3632d408f801900921b1c7be864105ba194432981d1015a028c85e8b1b040a08d4403828704cd028e2af82991b25000e02483490006028c075917d021a071445d8125114103ae051800d0092000c075831c821b00340248651021a089c170865309da138c57780ed172d043602480190d8e00343dc831701d7081417040a38092006400186510d8e194c00680a3021a055c0758185044e0afc3dc8205062d03ae051800d009203ac0014157821a01241a481c51abe22ec73988a110d2049607e8e9b06ba3dd443d410d81460034024800322fa03ae18e8205057d028e02480950006018c00c86c7001a3a540bb81d10ca61254133810d0ca2470c05180eb06c9028e0018095092a05dc08880490032018c32886c703a2028c064879f03a504362b7801722fa0c742f183bf0486180c37640c99abe08c2051c3170632077c10585e922fa04746078d5f046d000e04a800d002e032474a80a30006090c2f187d701dd000e031810d0c8219442b786ab0ca602540e8800d0bda1a84807811503be07ec27682550aaa10cc704800316fa2b9c5d28b6f1709000e09280031a6e36146c7842d1a3504966988d791a2e10b46bf40038b52111c30586e30005028e00680c91d2a025400b80a3058e055c12140a3801a018c29780a304aa21640e883790bc61b34092415780c60034297825510b2194c32081d106f2028c064810d201e10cc7ce91b9024b1b240d9410d801a3a542b7806303a2005c1fb84d90bd21a84092852f06f20954366810c824b194c031800d0fae04560e883b704ce180c315410d90b2028c09281b28193012437f40958ca616c42da800d01de02540bb81110b62012400c86c70ca2179c18b831d0f3e45f416f822703c2058204ac5b10b6a003415f4063801a018c0d48201065e1cb4051879b0496191c1bc40638c8e018c32981e880c700c4031804900320d6c3638641022a179c04a40638092003400c83270ce6110a024c00d00aa0ecc1aa82b50c8e01240f48327107e05bc30d85b10ece407c31540498c8e0ad41d98055001a0cbc39681ae801b3904006805507660d5415a86470092085430d87d30192018c8d68661048a18aa031c22509a101260068647056a480c02a400d9c821bfc0318049021a0ccc19686530ca2190432390b1203613c4340912d1b56003425b8339105a332c18c81eb1abd012603180490ca606a432381b0821b0d6c031404980c604340318653009217d2086c4ed04021552031c6ff1c8202b4031917d03b204341138f75072a3a942c784ed02ad043608686510ca639040f0410d83b2018c37f80ad0c82043411f823d1e1e1b9416991ad1bf108fe03186510ca6100411ec6ff00c608d682788a101fa21ea0ecce4100c645f43288653015a1bfc0ec831705a217a4105800d181e038c8278234846f32846568ca7161e0cd461b4235a2fa089c24387a503a6228445d80fd10e621d44f4887883b3190405686ff05f2076434f91ad228d089e3b980fd19c9018e32080ad0dfe005c031831d06320be41df81d883db15546af8c8680c7390437f80ad0ca6194432081ed00c6041427684d280c7074405684d309da085463f855518ba)))) (q (q (q (ReplayFast.packedGroup 6 0x2e220f9c0030ea907be00184a483db000c22940df8006037a0f5c0030e3907a60018aea83cb000c83e41dd80061fba0ecc00305b50756001821883a7000c1194171800605c20e8c0030641072e00187d0838b000c72841c3800647ca0e0c003210502e600180b88367000c48441b1800641ca0d7c00306a506a60018e548343000c15e419580062dfa0c9c0031759063e0018d008317000c5d4418580062cc20c1c0031a7506060018c8a82ff000c67f417d800636720bdc0031a8505e60018b3682ef000c6d041758006324a0b7c0031855058e0018bf282c3000c644415f800606020adc003068105660018b2e82af000c59a4147800634fa09cc003192904ce0018cf4824b000c574412180062d7208ac003187d043e0018b18821b000c62f410980062c0207ec00318f103be0018b2081d7000c1a240dd800634b206dc24704960232012c5cd133a0092060c003191902f600181928177000c18140af8006036a056c00302f5027e001817e813317bc2e4860b0f22188204ac0032311023e05782a1000a112c390408d8006324203fc00307ad01b60018ce30006058c120824716e901660018c8e80ab0dd44c540518f12257a026c0c500962a945ca404980761dda020c4f1203100de0098088803f05ec36e81808037091c576401984920c32009c2b500aa000c181800300aa0ad400580c3003e00362b0818120fa05ac1f2400b80163244634824716cd002e0058253091d002e62f824b16b9000e00683b3056a015400180190fee11d2001c003001a0ad421f4003801a10bc00182b507661b0400f864d0c220ef4009805900aa0d542b0861b045211340be800b013a05d408f8d21081e021c00d80e51abd006e0f090db0131004e006842f077a007c308864d0d820ecc15a805500060d542b0861b045211340be80130016027400d83cf02023ec473483d103de026200cc00d07660ad402a80190c760104197862f0e9202540ef8037011e08b2020c4d320f60c1a00cc00d07660ad402a84db065e0254047888a801b00c403f804d001a00641ad832f02da02540479203011a00ae01b8748803301fc12a800d0006006436386330d562d6c6408c4b08d63212006c07f001a014400c80c1037200ac363901f01d500ae03f80c104aa00340db81b903a2080c0fb804d00620144001802b00920fdc020806d1fbe02b404f8c40815b027c6288b61160a0f547178742813f101c56f86c915f101b66338c5516ca327404b873107a9012603f80c104aa003410181f703be00c4001804918ce31545b28c431612039c1ea86d900d9012603f80c104aa003410181f7006216840248afb15f2060c57b40498b4201fc0608255001a07dc0ef8031009230ec61c8b53012e039c38b4049801a077c3a185c721bd0106018805100320f841ef84d70d8e0c6431983930412142a015cc5716ce01045fb8ca900560122046d20302fa158405e8594809b01fc01880190fee0134085808f066e480c0568dff1d49013602680dd00fe0dcc3fb817509d5013603f87f7001a00c402681f7190602341d78254811b003403f804d0fee00c490181b9013e003403f81f903ee077c018808d002e073405d8c7b026e2aec11640bb801a01fc0fc81f703be00c4146822c813f01fc01887f7240602b2026c0190d8e00c403f87f7013e0d6c028804d08e9027e03f805103861fdc0068031011a000c00c82550d8e15bc319828f0522195c1c986b9063218ac109809f08c603e486e407f81de044403f81d1001a000c00c86c7017603f46418109015a205a084cc2919021aac0ef817518fa06743198703190a1df42e240fd800600c400690390177014418c80190d8e0e4c03f81d1006203bc13380190d8e014418c800d000602ec08d8123002e087c52081cd1ba2063a05dc017003602ec0e680350ec2063a077c07f001a00c40288003003202b4084810d01fa03ba086c07f03a200c4133410980a2006418380fd8d8e37e418c40ef802e083c08784d30b1a0a0482b865d226204e40ea407f806201fc07e80c186b6014400c804d0d8d01fe00c86c706b600c42fa833b09b617ec1998179002e01fc07786f3032901fe1ad8051009b3c7418c400d8062014400b86ff0ade043402686a300fe12e408480c103a205b40bc85f50bee00340ca831d01dd042638881148183136c056407f809a0144046810d0dfe00c400180ad0e2211840f79107076204243b5404d80a2023408686ff0062000c1ad81d1009a28b43198657063a0cac62e8c8115fe07cc230404d86b6014437f807f021a005c1ad81d10062014408a8267043e0eb406086ff0ade0484026804b0122013c8d286bb05290486028808d0062000c0f78293063a155208ac1d10d9a095418e84ea821b043408a810d0dfe00c4028838d0c6e18cc78e831d228607745c5862f05fa06ba08ac6cd00a20d6c12a81f4821b00c40468003021a441c230410f860e134c08790c2821b014418e40fd89a60c1c83d81b081c7143c768408d811a01447718318811b0064363808d002e14143bd408d85ee19c40288167011a01743cf8c8700320ff4672840b03ca057c47c8043145502361fd808d06b619c4071825b01dd038e33881ec811b0bfc8c5405180321b1c827801900a203f404689828183006431986c6811b014407180190d8e03f44c380c112fe) (ReplayFast.packedGroup 6 0x1c8c0e3862106ce0a7a017c5ef0b8e168421e80990c160a1c3ce86d102b21c3c39186ad005d01be0bc85ef0b8e1684077819f030a08d403783bb01321e7436885830e1e1c8c34d802f838e39fc14f402981b2129c2568e2d000e05fc0bb802901de04940c28235005e023a014c045013a051c0148182813b241487140778082193432a800a80df03bc0c281250cda05e2026c10f0266039c0ca4041800600c4026806f0082058c029c0ff057e16e43db4041800600c4026806f008208447168ff90a32076c01f85c101fe07e42ab82c3034101060018031009a01bc07f81f900ee195c36680bd013a01040f9904d007a046c2668aaa808300c4029804d000603fc03780770cae1b348a380a309e2010412f8e1f027d028e0d586bd022501de31d81bc80df028403b861913b2074a026c0310099014e0188003003a014c707813e80a700c4255804d83da003a012c04d03b2014c0ae80ad004a00d40f281c10abe005408580d3114d014e0268053022601bc0d9838d009a0762037c053022602b40128035023e05743388153009a07e415a806f001e0784326864301721c4471d858903b215bc056811903ca42c4111853b05aa098435d820880df02b4012803502ba04640a6804d03f207d403780a30e2202940ec40d386560dfc104405782020394007404d804a0864122402583f202b40488025026201342e7822c809b05740128091050e3dea012c131004a02440fc80ad02ba0274069830f0489009601281a3038a07ec10e4025804a0914098402582620244114805303f202b408c811d02aa053c0ae82870512018c1dc84e1001e015c2ed81890d7a04dc0268024831313dc155882f022504de35e830b026d013614181890fa60c8c02641ab850e02f2098c13103470244143815d83aa085405e4131826207e40d781b3057104c62aa80fb9d46003a048c0fb0261014e1f580530ab600dc0fc80ad006a0acc025815d006e3db4257809082bb04042c0851d0121014e1f5816b0892014c0d6800f07a201ac06b406380c60a0c098c3d1001d014e0fc83eb02ba05a40048131035615140b6855b0a9611240b58037001e02f42b583d1050e176c0698289050602e40df80530d7a147401282b7034506fe278864d0b0106ae056821507f238ec10a80370ab6170459e801e82bb05b40b580ad0a2608541b481bf02ba074a0c7c2f1022505f6060818108060162030c64700c105de0bc817d080e05da0bfc10f02fe101c0c74003884a000c0034161895a001a067c407000d01e603c8006801f09f4460800f019e22f209cc6710271003e2b981d1001e3b8c78e81ab02c107462b9811283570d2c44c400f81c6003a064c10b225a450a007c1e9072e06ac0078313015a044406441ab83d20e5c0cb82690592093c29681ab03a107a613482cb226e1324446834b207a3a6c3c681e8859709a443785f910d90b263ea888d05e61324437416184fa21ec164889307263c740b0836111310b2643d84c911790b1e28e8006836b04ac0da42bf8cae06f614481d28027004c0de409b8026026a09bc013026d00960098024857b004c1ec42b98026166215bc0130d1d0ad60098ce48563004c89942af80261032155c013062d0a8e00987f48543004c4fc42998026292a149c01313410a460098a42851b004c4b1428b8026291a142c01313e90a060098a4484ff004c413427d8026228213dc013149d09e60098a5284ef004c4b242718026295a136c01313ed09ae0098a5084cf004c52a42638026297212dc0131491096600989a284ab004c4d34251802626a2126c01311fd092e0098902848b004c18e42438026298211fc01312cd08f600989688473004c52f4201802629620b9c013142d01ae0b9803100d6074a0b9c63b03ea125c2ad87f082e3004c18c40a1839615042a285430a9600c40b88beb017a05b4050417180622fac26d416397d602f2089c0130d8d03ce079813902de0bac0b140f381e630dc1748be881e70b9c1728bf881c700c4068c00b0402030a066c21f03a50296011817304460292041c083000d029e2128006810f021c00340a38e6a02e2030c64d0005001e0038a1f00c2029c07986bf14e2059c0718017121e29d40518f05072e27fc53787570abe033406883ad013d03ce079897281c703cc071897281e708e40304007800e1afc053400780c2001c53a40e3a09e029a054cef51f15029e53b8061016a0082032c06504d501860098a3e8043004c35586c6800f004c363816d047a12c44578007004229a2003c23d071e3dd44878f1d13fe04ac33e8a71106a20cc0b882c9054a143423e911101c609a4319914301521e0c3c3878f02220a6c50c84f10e521e0476686eb061202dc17a914f215a3afc0798a6f008a438403080a70226001a11ec0f112e508e60788a74846f059c2b88fcf08ca102211ac185088e0492119c21f0179024e48f897f012628aa118c01314b508b600983148113004c044801d122508a629f854b02bd000e00185dc801b000c006400b8006002a00fc003003d089e00183428207000c08142258006476a054c0030151086e001831a8187000c06140cb8006032a10cc00312a904fe001813e842b000c1f64033800600ca104c0030f450806001830483f7000c157412f800604ba03dc00300f50046001801083f3000c11c41f58006)) (q (ReplayFast.packedGroup 6 0x69401f85c10aae00747fc801500ee1b3404180cd03a601bc0d2803f0b82155c00e8ff9002a16b402280e5083604c410f802300b6073c02640838d9a09940414015802a046c0d04083800201be00e8ff90b8200fc2d685570d9a06940ff807900dd014e038800e803b014c02280ad145a04fc2e0803f029e1b341328053002a011400e861903a605340d489570002058a00ec4cd0c321b3413281d3003a014c00a8045007e17040d281a90122055c110818e80eb0a841188ebd0479011602285c1007e020c36681a5012a3fe40a780af010e01d40fe8000808b1b3401f85c1034a00440668ff9029e011203bc0c509c100ee0188077017a00ec6da81071eea03e203bcdb5027604f40838f75032e138403b803b02aa09cc0128171041900ae01580c9022500ae015815a8107023c28d814e80c737741424059871a010202bc2690081012610e8040808b020c010c137001d007e22486bf016a25f4013809c8017007414880b50d7e29ea002c03d003d000602480250002001402b806301b6016400581b9036e011401080ef003a16b432881e28043016407a800100ae018c06d804518d2008461d404581ea002c0738b6716a601140f38a21016a0082036c2ad0495018e024863d037a024202bc0490c9a03ea002c005184a02e408682e705b231b483d8c5a800b02e400080e702422d4417382d916d641ec5ac4001804a000405c805715e9000602c80490ca22c2c0e98afb02122b7c12381b70372012407a8b090c86018c06d8af700da130408482470d521824272879d160a1c3c2d690e1087a000400285a680db17bc08482470d5218240a7879d160a1c3c0e481d680b31934024405782120b9c16c8b0f20f62bf2024c00d025a034c076800e800f001c053821102323fe2016c085001d0036016800d18a60304024823b16c5012602b804903fe0034629825d194a17c45b1809703ae1b3464d404998fe01b402c8049015901b602b81fd0d9901666518b07018e326a02bc02500b2080c63f400d805a00c4632805700b20094006828900d900b6018821b185e2d8c06080f518ca015c02c81ab004a325c016839d0e0a1c7c14f402d805a328c1058c7e80db095c103865680b32014007402b8d46044a006c0c300b20034012800b024a028401580a680b3002c05d80c2801b0094006806d019e17d426d85fb0c2e179c02c40cf8016003405dce37017501b6060806d049208bc6528e3718a5003600680c1048e2d8a006c0c3001a2fac067824902fa18c400140cf8e2a327c318840516150036061800d017501662dc805902fa100c0674177869609420b9c55b058e16020a5d0b1008104b656f8afb15e6003a069c0d3001d03ee0aa81d281eb077c01240a98a1e0a747c580a90f0e1e3c1ae8ecd0dd63afc07a81270d6d01060b9812d008101fe0b881b2808301fc4f88173008211244ae407f80fe026e1148a4080ff05cc0e88a31016a28e2023c17701f50106020803512ba28c42648a34808301045188a2b1fee28d2020c0951462011c47c812b0a6a026c51a867d1e0a3e5451585531446186409f8041089d011e023807f082223e40238a31029601fc01a812b0a6a04642af8a350bfa1e1c7c581991a05052e51887b5147101fe4ae807f1462415451388f680ff0254023ca31008e28ac281906512b9011e518807f145628c474d8f2d06ce28c401a8db70f0e3b343c087850eb61e0c28184b302ce158c51c882111f206640958f590a6a422c5128a3501ce044479e867d09763d3c7af85a307d2199c2618047144501fe01a8f7506ba3a6c558807f14f9019614e8064820b0d9c33f850f0f6a052c0da909c81ab03547b340d98536107206bc0d901ad003e082800e820304040074137826e003a0b0c161001d0216042800e80e701cc00740838106003a0bbc2a9001d058e253800e82bb126c0074159895e003a03ec07d001d033615d800e80e301c400740c5818a003a05fc0bf001d00d601a800e8127024c1334059819a01620abc54303210556137806282a70fdc1ed414f87ee0f820a3c3f707b9001e21480068287124c003413f879e001a09bc4a1000d04ce20a80068263104c00341258bd2001a042c085000d047e2f2800680e701cc00341198a32001a087c3f1000d03fe1f7800681f3059c0d440118022003a014c1df01fa080c0fb8205005103be25480068103020400740eb8696159a06dc0db18d503a614180e5900e03fc00740db961a039c5b440d395f620140748b568033006400140cf848230b2066cc310482319a03dc0cd019e036c0c1401b80f6036c2cf819280330cfc00c801a819f033406d82531a9103365c78bb30492062a063c425019d029611080bc81473b344058fd50285027603586bf151d0266078891680d315cc15e80b50de100d60638031020202440b3815f0abe02b401a80f900d1023e2908006811b05b4075407782ce02b401a81a880df068406683ac80a706942b08215044d01360b88212800700c400580bb0c8e013432680030142014a026c00f001619340f64041893e001a017c10900b2101c0c040298082193404686430caa074c05c80770052003c026802f00de05ec3538021808a0082037c0e7024100860108a20805f003c0f580ef02ae05e42d085c70bde01bc01f802f03de0fdc87482870f2a1dfc0ac870f0efa) (ReplayFast.packedGroup 6 0x9402b8077016e0362012c003072e00ec6fc8015003a003c48990d50f1e1d04475804108d1008600a8395046e00ec34f84b6803b00144928011800608ac056400b80620092001c00b00220074001802106960d4400a800f0ee625dc4c38483058219ec02b898a8043025400187730271000e00a8011012a07c40758011012a003c3388003000a015c089400385360d44001802102a204340ee81ff0375008600180f307563fac06e401d802a00143b24011800a004400e401b800a012a008c23d003600e4022800f002243543c28de10f06038c00d8057006203d401082a11de6090a010c0490072005c010801f007e0954081825880230054071801b00ae0a6413f8031051603d483c829300220a1200dc0150062006c04a80f503e229f41498e6d2082018c14c401b801e43543c1875f02ca382c8fd85531cda120c00d827904720254006827113d2050a00dc00f21aa1e0c7058fef003637741504023802a154c12d401f80420124041803d0065002e0058019800a044a005c00b0062016c02c807f0495002e00a800f001600642418912803300540a4400b802a003400288cf04962344018800f01ea0d844a28099028643243c18e0b1d5a063405b88df23a623aa002c037000a249c01b84490ae6001446880270111001600c80050016003c5e08172803300542248977000a002c00784770019002e00a844900d615cc0058277003e25d2005c06b151a01ac2b9802700150016002844900d625ec00285730032009c0358a8c800b0054224802312ee008c01b844911a200b4077800f00ce001401180b508e2156c224802f0a2e028c39d876322be0f0c22d804d016e187487e8123023600d41a5814b131500d61d483a3052e0d741e0402f8046001405a80ef0892003c24c86bf130100b6077800f00ce001401180b508921afc4c4895102563eb41628665078a0f1c59e8980804703bc00280b50ae6003c00c8027178200dc35f89288033005400280b50d7e2a12002c01501de00dc224806b001e0014146829117820932002c06b000a15cc224806c800b112400780ef000a40a411e4005802a03bc01b84490ae61da43808019057a003c36180048033112411e40058116044400240118092008409a831100f200ca007c015006a00640078573016a1afc02a400f81c600c4012801103f200640078161009a00b401c816b02d200bc01180cb00fa0d2c030402f82c200c4012801900e20d2c017402d802a02b4088815f153a2a042af8f93152d003e012800f005a0034040805308fe2a72017c651005d004600a806900a200c40fc803500321d9428685530af61e1c76680ad0122003c08880b702ba05840238f9312f62a247e48011013101a600a8051006a00644bb8765099214345008015006a1d944bb80190062024400780b708e205740b08a7907ce1bf40c6804a80a300c402880810049014e00a805d03f200d401280ad020201f4038811106f6057c4bb87651226153c3574051803203c4018801500ba07e401a8025015a01f403881110566057c46887650a9e137a023c051078500660718031008e006405e404781c600c402981d30033011c0568111003200d403480730091014e00a8215008e02b40888019006a01a471b805300e701d412540478062011a029c229015a021c0858072808f05640294019808e005401881f9002200940568081023a003c0b0864d028e0062023c03103f200940408091015a011c05f830e80d301a401b82291482044a034c2291482044c00a80350d7e01a401a823d002a096c157826280a707e401280ad07d6003c0298380805b00b4012401d803a08fa036c277004e09ea00ec0150502009c100401b806203d41284015803a006c0188014803b00c400e4041863e01b2015c02b0081021e0468040810b0c7c04940838bfe010203dc2a5008101e6166804080ef286402040738382010202dcf1d0081013e8f6804080970ac4020403f8362010201ec6a5008100e60b6804080430e14020401b8036013430c81c2803700c432680b903a615840e5854902d605b405886388033006403d84070ca2006a00ec1cb02d615840f2812f0a25005630c803f089d002618f91eb0479001e0188000800b0894020400181ea013c003828f009a000402d87ed052a009400e820f0422086401c814d0aae00540024001803a013402d804f000e0a3c3f68295043e000406280b9015a00f41d6904d083e053c010400180e6013c003828f043e0a543f6804b000204cc00e80b9001218648264009809a016c00e80b904ea119c06b80090c320f8a025c01d0172013402d804b0c32054a025c04f000e0a543f68001835e012c0004073800e00ec0564007800e01dc026805b0072107c1f186190cad001e03b80390abe0074119804d00b607e405e8015043a0a1c011804100f242f42d6800700e605dc06f4079803a186405c4077809a007405e828701c9013e00e804d009e00e407480bc809f069c026805b003a155c05e828300ee068402780e480ef0074026805b0aae08cc0d38025039e0eb4187800480df0bc417d405b8b7216cc32b40138462099c00982a0809b0074018864d017101162af815e800b0014056403f81720076022825d003a069401f85c11ff216b436681af00f200040234007821e01e40e78006808b1b3404180cd03a6))) (q (q (ReplayFast.packedGroup 5 0x1e1c7668fa30086137c0a2826d02220f1472e400981360062003c0150002003c00e8001000e0a8400c87b9001a19540688003001a050c00c850f0002008c2bd87831c16015c0008003001e08f4361826a800f000c007850f0002008c2bd87871d9a216c17780190f021e0c70586330012002c1cb803b0022001c01280170c9a004c2e1801a802700541778003000205040028f9d0025005e31980070062005c00f8656804b000400185d5024a3cf412a401f8c26451c10b401b8c6600c40018141014a134c10b82f100de08b434f858b01fe41ba00bc607023e0e242e14011801a002c00c83970076066401880110c9a136a008c0150006143c0078001004615ec3c387810f0a1d6c7ce826304b6099c135836b1ee202ac215400b80620064001850f0002008c2bd87831c16002c7f780d100ad002e000823c801318cc018800100f61fb47f7839705450006005801b004a004400b80090001005e002801b0022260c01280170006003c02b801f131604144a74011802200143bd803b072e044a012c031001e0d440124001800a00a40b780fd022600c40ef8003028218cc0b8800102ea0bbc0e68181022a02cc0ce40258536043200dc00322c2005400281870eca000c00280110abe00e404f81110b260d740154011802a000c0078141004e143c0f8857b0f06382c00d8025002200b454d808512fe3ff48ff8065016e187402789c0805b00540018011004e143c0f8857b0f0e3b3428491bf1ce5004600a802d00222a02016c011152e009c001800f090602a400889c5002a004400d8aa310a6009400180270a1e003c0f8857b0f1e1d04830915f003d009601280111421006e012801114221ee400a8027001e004454084830006143c0f8857b0f06382c4c3800d025239dc00d40278022001454e4025802a000c008800f000a2a7454b8a81022e166a008c0ad002a0444001800500221eec0f887510f4d004600880150222000c002802f00760d7401680150006003c01780250a2a07c426f857b06d6019c3c187850f1e009c5008a070ebe37843a081250c1e131c1d384e9078a03843b880a70286280a017c015000600143dd81f106d61d444a74025802a000c0028025005b46c453f4025802a00940b3805d0006145400781f109be15ec3c187870ebe1e0476686d7215a049c27480f7005a29f4503848305d233441ae819b016e03543b88a88805b3c140014027802a000c00789951402120c0544025802a01740018515000a1d940f8857b0d6a1e144bb897f1bc20cc2001c0030d56006200ec48304b500461c8803a800700441258011002a0074001800f125618cc48989270a1a) (ReplayFast.packedGroup 2 0x2600a80010022003c00e80150012000c008850f001e001c33280011f161e1c3c08013051640ec07b805f053214d400582848027000c00880090abe059c00386650aa6004c7b48fc4802700041314011800a0004118400b82320082004c671000f000400282310012000c007800700ce000428780230af6)) (q (ReplayFast.packedGroup 1 0x1e0c70580050012120c00680070cca000411e8263054e094400c804b02ca135405b91d28017004400790d50f0e1e0400386650002000c1318f710541) (ReplayFast.packedGroup 0 0x60054000825a8007002c008800f000643543c38ecd0f02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26069 : (runProg 6 (evenMask 217) (s26069,get4 s26069 0) p26069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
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
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h62 h64 h70 h78 h80 h87 h90 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s26069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4270,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1028,(R (R Z5685 u62 62) u126 126),Z1028,Z1028⟩,⟨Z1847,Z7200,Z1847,Z1847⟩,(R u113 Z2725 113)⟩,⟨⟨Z184,Z4792,Z184,Z184⟩,⟨(R u87 Z1185 87),(R (R (R Z5835 u62 62) u124 124) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2062,(R (R (R Z7357 u16 16) u28 28) u80 80),Z2062,Z2062⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z5018 u124 124),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1398,(R (R Z6770 u16 16) u80 80),Z1398,Z1398⟩,⟨Z2242,Z7534,Z2242,Z2242⟩,Z3467⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z5302,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u87 Z1607 87),(R Z6954 u70 70),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2483 u80 80),(R Z7752 u28 28),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4545 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1072 87),Z5724,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1884,(R (R Z7293 u16 16) u80 80),Z1884,Z1884⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨(R u65 Z237 65),(R (R Z4866 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R Z5868 u62 62) u126 126),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2088,(R (R Z7381 u16 16) u80 80),Z2088,Z2088⟩,(R u109 Z3145 109)⟩,⟨⟨Z500,Z5046,Z500,Z500⟩,⟨Z1467,Z6820,Z1467,Z1467⟩,⟨(R u107 Z2277 107),Z7608,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3547⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5374,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z6996 u28 28) u70 70),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2523 49),Z7788,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3813⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z4642 u62 62) u126 126),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1106,Z5760,Z1106,Z1106⟩,⟨Z1955,(R (R Z7313 u16 16) u80 80),Z1955,Z1955⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z330,(R (R (R Z4901 u62 62) u124 124) u126 126),Z330,Z330⟩,⟨(R u120 Z1243 120),(R (R Z6269 u16 16) u80 80),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2155,Z7421,Z2155,Z2155⟩,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z565,Z5207,Z565,Z565⟩,⟨Z1515,(R (R Z6891 u28 28) u70 70),Z1515,Z1515⟩,⟨(R u109 Z2317 109),Z7656,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3619⟩,⟨⟨(R Z933 u90 90),(R (R Z5406 u62 62) u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7053 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2558 113),Z3868⟩⟩,⟨⟨⟨Z152,Z4744,Z152,Z152⟩,⟨Z1139,(R (R Z5788 u62 62) u126 126),Z1139,Z1139⟩,⟨Z2021,(R (R Z7335 u16 16) u80 80),Z2021,Z2021⟩,(R u113 Z2937 113)⟩,⟨⟨Z359,Z4951,Z359,Z359⟩,⟨(R u26 Z1316 26),(R Z6716 u70 70),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2213 43),Z7453,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3375⟩,⟨⟨(R Z617 u80 80),Z5268,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1575,(R (R (R Z6925 u16 16) u70 70) u80 80),Z1575,Z1575⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7710,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3682⟩,⟨⟨Z990,(R (R (R Z5506 u62 62) u124 124) u126 126),Z990,Z990⟩,⟨Z1781,Z7139,Z1781,Z1781⟩,(R u120 Z2660 120),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4360 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,Z5697,Z1032,Z1032⟩,⟨Z1856,Z7234,Z1856,Z1856⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨Z188,Z4804,Z188,Z188⟩,⟨(R u87 Z1190 87),(R (R Z5841 u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2076,(R (R Z7362 u16 16) u80 80),Z2076,Z2076⟩,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z437 65),Z5023,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1411,(R (R Z6774 u16 16) u80 80),Z1411,Z1411⟩,⟨(R u43 Z2246 43),Z7569,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3496⟩,⟨⟨(R Z746 u16 16),(R Z5311 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1611,(R Z6967 u70 70),Z1611,Z1611⟩,⟨(R u113 Z2508 113),(R Z7759 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4582 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1093,(R Z5740 u124 124),Z1093,Z1093⟩,⟨Z1888,(R (R (R Z7297 u16 16) u28 28) u80 80),Z1888,Z1888⟩,(R u120 (R u87 Z2817 87) 120)⟩,⟨⟨Z251,Z4870,Z251,Z251⟩,⟨(R u87 Z1230 87),Z5984,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u120 Z2092 120),(R (R Z7388 u16 16) u80 80),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u43 Z519 43),(R Z5055 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1489,(R Z6843 u28 28),Z1489,Z1489⟩,⟨(R u45 Z2301 45),(R Z7633 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5380 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z7002 u70 70),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,(R u49 Z2528 49),Z3820⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4688 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1110,(R (R Z5766 u62 62) u126 126),Z1110,Z1110⟩,⟨Z1965,(R (R Z7321 u16 16) u80 80),Z1965,Z1965⟩,(R u120 Z2878 120)⟩,⟨⟨Z335,Z4927,Z335,Z335⟩,⟨Z1254,Z6304,Z1254,Z1254⟩,⟨Z2178,Z7430,Z2178,Z2178⟩,Z3318⟩,⟨⟨(R Z589 u28 28),Z5252,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1519,(R Z6905 u70 70),Z1519,Z1519⟩,⟨(R u109 Z2326 109),Z7669,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3635⟩,⟨⟨(R Z959 u23 23),(R (R Z5417 u62 62) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1754,(R (R Z7063 u16 16) u80 80),Z1754,Z1754⟩,(R u49 Z2588 49),Z3882⟩⟩,⟨⟨⟨Z160,(R (R Z4749 u62 62) u126 126),Z160,Z160⟩,⟨(R Z1145 u70 70),(R (R Z5800 u62 62) u126 126),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2044,(R (R Z7339 u16 16) u80 80),Z2044,Z2044⟩,(R u26 Z2950 26)⟩,⟨⟨Z366,(R Z4999 u124 124),Z366,Z366⟩,⟨(R u26 Z1326 26),(R Z6722 u70 70),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2223 43),Z7474,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3397⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5275 u62 62) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1582,(R (R (R Z6929 u16 16) u70 70) u80 80),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7737 u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3688⟩,⟨⟨Z996,Z5656,Z996,Z996⟩,⟨(R u43 Z1801 43),(R (R Z7173 u16 16) u80 80),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u120 Z2673 120),(R (R Z4116 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4480,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1038,Z1038⟩,⟨Z1863,(R Z7248 u28 28),Z1863,Z1863⟩,(R u120 Z2763 120)⟩,⟨⟨Z192,Z4844,Z192,Z192⟩,⟨(R u87 Z1197 87),(R (R Z5852 u62 62) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2080,(R (R Z7366 u16 16) u80 80),Z2080,Z2080⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z459,Z5031,Z459,Z459⟩,⟨Z1447,Z6784,Z1447,Z1447⟩,⟨(R u43 Z2250 43),Z7579,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3505⟩,⟨⟨Z750,Z5355,Z750,Z750⟩,⟨(R u87 Z1615 87),(R Z6976 u70 70),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2512 113),(R Z7764 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4612 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1098,(R (R Z5745 u62 62) u126 126),Z1098,Z1098⟩,⟨(R u109 Z1918 109),(R (R Z7302 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 Z2821 120)⟩,⟨⟨(R Z271 u14 14),(R Z4880 u124 124),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u120 (R u87 Z1234 87) 120),(R Z6044 u70 70),(R u120 (R u87 Z1234 87) 120),(R u120 (R u87 Z1234 87) 120)⟩,⟨Z2097,Z7402,Z2097,Z2097⟩,(R Z3234 u64 64)⟩,⟨⟨(R u107 Z545 107),Z5198,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1496,Z6849,Z1496,Z1496⟩,⟨(R u45 Z2308 45),(R Z7645 u28 28),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3579⟩,⟨⟨(R u26 Z900 26),(R (R Z5388 u62 62) u126 126),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨(R u128 Z1660 128),(R Z7007 u70 70),(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u113 Z2550 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4708,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R (R Z5772 u62 62) u126 126),Z1114,Z1114⟩,⟨(R Z1993 u70 70),(R (R Z7325 u16 16) u80 80),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨(R u87 Z343 87),(R (R Z4935 u62 62) u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1301 u90 90),(R Z6364 u28 28),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2201,Z7442,Z2201,Z2201⟩,Z3328⟩,⟨⟨Z605,Z5257,Z605,Z605⟩,⟨(R u26 Z1530 26),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2330 45),(R Z7688 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3652⟩,⟨⟨(R u87 Z969 87),(R (R Z5471 u62 62) u126 126),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1769,Z7090,Z1769,Z1769⟩,(R u113 Z2617 113),Z3886⟩⟩,⟨⟨⟨Z173,Z4774,Z173,Z173⟩,⟨(R u87 Z1176 87),(R (R Z5809 u62 62) u126 126),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2049,(R (R Z7344 u16 16) u80 80),Z2049,Z2049⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z375 u16 16),Z5003,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1371,(R (R Z6732 u16 16) u80 80),Z1371,Z1371⟩,⟨(R u107 Z2229 107),(R Z7491 u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3434⟩,⟨⟨(R u109 Z660 109),Z5280,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1591,(R (R Z6936 u28 28) u70 70),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7742 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3712⟩,⟨⟨Z1005,(R (R Z5661 u62 62) u126 126),Z1005,Z1005⟩,⟨(R u107 Z1819 107),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2688 49),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4506 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1065 u23 23),Z5716,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1870,(R Z7253 u28 28),Z1870,Z1870⟩,(R u120 Z2776 120)⟩,⟨⟨(R u1 Z206 1),(R (R Z4857 u62 62) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1212,(R Z5861 u124 124),Z1212,Z1212⟩,⟨Z2084,(R (R Z7375 u16 16) u80 80),Z2084,Z2084⟩,Z3105⟩,⟨⟨(R u78 Z486 78),(R (R Z5040 u62 62) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1462 u90 90) u124 124),Z6797,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2270 107),(R Z7592 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3521⟩,⟨⟨(R Z775 u80 80),Z5363,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1621,(R (R Z6982 u28 28) u70 70),Z1621,Z1621⟩,⟨(R u113 Z2517 113),Z7777,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4624,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,(R (R Z5752 u62 62) u126 126),Z1102,Z1102⟩,⟨(R u109 Z1931 109),(R (R Z7307 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u87 Z2833 87)⟩,⟨⟨Z309,(R (R Z4887 u62 62) u126 126),Z309,Z309⟩,⟨Z1238,(R (R Z6248 u16 16) u80 80),Z1238,Z1238⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7413 u28 28),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u107 Z554 107),Z5202,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1500,Z6869,Z1500,Z1500⟩,⟨(R u45 Z2312 45),(R Z7650 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3614⟩,⟨⟨Z922,Z5397,Z922,Z922⟩,⟨(R Z1672 u80 80),(R Z7027 u70 70),(R Z1672 u80 80),(R Z1672 u80 80)⟩,(R u113 Z2554 113),Z3862⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4732 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1130,(R Z5780 u124 124),Z1130,Z1130⟩,⟨Z2006,(R (R Z7330 u16 16) u80 80),Z2006,Z2006⟩,(R u113 Z2921 113)⟩,⟨⟨Z353,Z4942,Z353,Z353⟩,⟨(R u26 Z1312 26),(R Z6556 u28 28),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2205,(R Z7448 u28 28),Z2205,Z2205⟩,Z3353⟩,⟨⟨(R Z613 u80 80),Z5263,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u78 Z1559 78),(R (R (R Z6921 u16 16) u70 70) u80 80),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2357 109),(R Z7695 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3660⟩,⟨⟨(R u87 Z980 87),(R (R Z5492 u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1775,(R Z7128 u28 28),Z1775,Z1775⟩,(R Z2649 u56 56),(R (R Z4044 u62 62) u126 126)⟩⟩,⟨⟨⟨Z177,(R Z4781 u124 124),Z177,Z177⟩,⟨(R u87 Z1181 87),(R (R Z5821 u62 62) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2054,(R (R (R Z7353 u16 16) u28 28) u80 80),Z2054,Z2054⟩,Z2999⟩,⟨⟨Z386,(R (R Z5010 u62 62) u126 126),Z386,Z386⟩,⟨Z1387,(R (R Z6766 u16 16) u80 80),Z1387,Z1387⟩,⟨(R u107 Z2238 107),(R Z7526 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3460⟩,⟨⟨(R u78 Z716 78),(R Z5295 u124 124),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1602,(R Z6944 u70 70),Z1602,Z1602⟩,⟨(R Z2457 u16 16),(R Z7748 u28 28),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3719⟩,⟨⟨Z1018,(R (R Z5670 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1838,(R (R Z7186 u16 16) u80 80),Z1838,Z1838⟩,(R u113 Z2713 113),(R (R Z4246 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4296,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1029,(R (R Z5691 u62 62) u126 126),Z1029,Z1029⟩,⟨Z1849,(R Z7217 u28 28),Z1849,Z1849⟩,(R u113 Z2726 113)⟩,⟨⟨Z185,Z4793,Z185,Z185⟩,⟨(R u87 Z1186 87),(R Z5836 u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2064,(R (R (R Z7358 u16 16) u28 28) u80 80),Z2064,Z2064⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z404 u80 80),(R (R Z5019 u62 62) u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1407,(R (R Z6771 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u43 Z2243 43),Z7552,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3488⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z5305 u62 62) u126 126),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1608,(R Z6959 u70 70),Z1608,Z1608⟩,⟨(R u49 Z2505 49),(R Z7754 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4546 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R (R Z5730 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1885,(R (R Z7294 u16 16) u80 80),Z1885,Z1885⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨(R u65 Z239 65),Z4867,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R (R Z5872 u62 62) u124 124) u126 126),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u120 Z2089 120),(R (R Z7383 u16 16) u80 80),(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u78 Z503 78),(R Z5048 u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1468,Z6825,Z1468,Z1468⟩,⟨(R u45 Z2297 45),Z7618,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3551⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5376,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z6997 u28 28) u70 70),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2524 49),Z7792,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4644 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1107,Z5761,Z1107,Z1107⟩,⟨Z1956,(R (R Z7315 u16 16) u80 80),Z1956,Z1956⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨Z331,(R Z4902 u124 124),Z331,Z331⟩,⟨Z1244,(R (R Z6286 u16 16) u80 80),Z1244,Z1244⟩,⟨Z2175,(R Z7424 u28 28),Z2175,Z2175⟩,(R u128 Z3300 128)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5220 u62 62) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1516,(R Z6892 u70 70),Z1516,Z1516⟩,⟨(R u109 Z2321 109),Z7657,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3620⟩,⟨⟨(R Z934 u90 90),(R (R Z5410 u62 62) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7056 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2574,Z3875⟩⟩,⟨⟨⟨Z155,Z4745,Z155,Z155⟩,⟨(R Z1142 u70 70),(R (R Z5794 u62 62) u126 126),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2026,(R (R Z7336 u16 16) u80 80),Z2026,Z2026⟩,Z2942⟩,⟨⟨Z360,Z4957,Z360,Z360⟩,⟨(R u26 Z1317 26),(R Z6717 u70 70),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2214 43),Z7455,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3378⟩,⟨⟨Z618,Z5269,Z618,Z618⟩,⟨Z1576,(R (R (R Z6926 u16 16) u70 70) u80 80),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7733 u28 28),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3683⟩,⟨⟨Z992,(R Z5507 u124 124),Z992,Z992⟩,⟨Z1782,Z7152,Z1782,Z1782⟩,(R u120 Z2661 120),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4362 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1035,(R Z5699 u124 124),Z1035,Z1035⟩,⟨Z1859,(R Z7238 u28 28),Z1859,Z1859⟩,(R Z2757 u56 56)⟩,⟨⟨Z189,(R (R Z4811 u62 62) u126 126),Z189,Z189⟩,⟨(R u87 Z1191 87),(R (R Z5845 u62 62) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2077,(R (R Z7363 u16 16) u80 80),Z2077,Z2077⟩,(R Z3047 u124 124)⟩,⟨⟨(R u65 Z440 65),Z5024,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R (R Z6775 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u43 Z2247 43),Z7574,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3498⟩,⟨⟨(R Z747 u16 16),(R (R Z5312 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1612 87),(R (R Z6972 u28 28) u70 70),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2509 113),(R Z7760 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4584 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R (R Z5741 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1889,(R (R Z7298 u16 16) u80 80),Z1889,Z1889⟩,(R u120 Z2818 120)⟩,⟨⟨Z263,Z4871,Z263,Z263⟩,⟨(R u120 (R u87 Z1231 87) 120),(R (R (R Z6037 u16 16) u70 70) u80 80),(R u120 (R u87 Z1231 87) 120),(R u120 (R u87 Z1231 87) 120)⟩,⟨Z2093,(R (R Z7390 u16 16) u80 80),Z2093,Z2093⟩,Z3211⟩,⟨⟨(R u43 Z522 43),(R (R Z5056 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1490,(R Z6844 u28 28),Z1490,Z1490⟩,⟨(R u45 Z2303 45),Z7634,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3574⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5381,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1652,(R Z7003 u70 70),Z1652,Z1652⟩,(R u49 Z2530 49),Z3825⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4700 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,Z5767,Z1111,Z1111⟩,⟨Z1990,(R (R (R Z7322 u16 16) u28 28) u80 80),Z1990,Z1990⟩,(R u120 Z2879 120)⟩,⟨⟨(R u87 Z336 87),Z4928,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u26 Z1255 26),(R Z6310 u28 28),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2179,Z7432,Z2179,Z2179⟩,Z3319⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5253,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u26 Z1520 26),(R (R Z6907 u28 28) u70 70),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2327 109),Z7676,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3639⟩,⟨⟨Z960,Z5448,Z960,Z960⟩,⟨Z1755,(R (R Z7066 u16 16) u80 80),Z1755,Z1755⟩,(R u113 Z2603 113),Z3883⟩⟩,⟨⟨⟨Z161,Z4768,Z161,Z161⟩,⟨(R Z1146 u70 70),Z5801,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2046,(R (R Z7340 u16 16) u80 80),Z2046,Z2046⟩,(R u26 Z2962 26)⟩,⟨⟨Z369,(R (R Z5000 u62 62) u126 126),Z369,Z369⟩,⟨(R u26 Z1327 26),(R Z6726 u70 70),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2224 43),Z7476,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3399⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5276,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1584,(R (R (R Z6930 u16 16) u70 70) u80 80),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7738 u28 28),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3691⟩,⟨⟨Z999,Z5657,Z999,Z999⟩,⟨Z1807,(R (R Z7175 u16 16) u80 80),Z1807,Z1807⟩,(R Z2678 u124 124),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4484,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1040,(R Z5706 u124 124),Z1040,Z1040⟩,⟨Z1864,(R Z7249 u28 28),Z1864,Z1864⟩,(R u120 Z2764 120)⟩,⟨⟨Z193,(R (R Z4847 u62 62) u126 126),Z193,Z193⟩,⟨(R u87 Z1198 87),(R Z5854 u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u120 Z2081 120),(R (R Z7367 u16 16) u80 80),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R Z3076 u28 28)⟩,⟨⟨Z463,(R (R Z5034 u62 62) u126 126),Z463,Z463⟩,⟨Z1456,Z6789,Z1456,Z1456⟩,⟨(R u43 Z2251 43),Z7584,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3506⟩,⟨⟨(R Z772 u80 80),Z5357,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u87 Z1616 87),(R Z6977 u70 70),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2513 113),Z7772,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4613 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1099,Z5746,Z1099,Z1099⟩,⟨(R u109 Z1924 109),(R (R Z7303 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 (R u87 Z2822 87) 120)⟩,⟨⟨(R Z272 u14 14),(R (R Z4881 u62 62) u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u87 Z1235 87),(R (R Z6064 u28 28) u70 70),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7405,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u107 Z547 107),Z5199,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1497,Z6850,Z1497,Z1497⟩,⟨(R u45 Z2309 45),(R Z7646 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3589⟩,⟨⟨(R u26 Z901 26),Z5389,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R u128 Z1664 128),(R Z7018 u70 70),(R u128 Z1664 128),(R u128 Z1664 128)⟩,(R u113 Z2551 113),Z3859⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1115,Z5773,Z1115,Z1115⟩,⟨(R Z1994 u70 70),(R (R Z7326 u16 16) u80 80),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u128 (R u120 Z2884 120) 128)⟩,⟨⟨(R u87 Z345 87),Z4936,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1302 u90 90),(R Z6456 u28 28),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2202,(R Z7444 u28 28),Z2202,Z2202⟩,Z3337⟩,⟨⟨Z606,Z5258,Z606,Z606⟩,⟨Z1547,(R (R (R Z6918 u16 16) u70 70) u80 80),Z1547,Z1547⟩,⟨(R u45 Z2331 45),(R Z7690 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3653⟩,⟨⟨Z970,(R (R Z5479 u62 62) u126 126),Z970,Z970⟩,⟨Z1771,(R Z7097 u28 28),Z1771,Z1771⟩,Z2626,Z4004⟩⟩,⟨⟨⟨Z174,Z4775,Z174,Z174⟩,⟨(R u87 Z1177 87),Z5810,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2050,(R (R Z7345 u16 16) u80 80),Z2050,Z2050⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R Z377 u16 16),Z5005,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1383 u28 28),Z6739,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2230 107),(R Z7502 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3436⟩,⟨⟨(R u109 Z663 109),(R (R Z5283 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1599,(R Z6937 u70 70),Z1599,Z1599⟩,⟨Z2435,(R Z7743 u28 28),Z2435,Z2435⟩,Z3713⟩,⟨⟨Z1008,Z5662,Z1008,Z1008⟩,⟨(R u107 Z1827 107),(R (R Z7179 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2694 49),Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4508 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1068 u23 23),Z5719,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1875,(R Z7255 u28 28),Z1875,Z1875⟩,(R Z2785 u126 126)⟩,⟨⟨(R u65 Z231 65),Z4859,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1215,(R (R Z5862 u62 62) u126 126),Z1215,Z1215⟩,⟨(R u120 Z2085 120),(R (R Z7377 u16 16) u80 80),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u78 Z492 78),Z5042,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1463 u90 90) u124 124),Z6803,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2272 107),(R Z7593 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3525⟩,⟨⟨Z776,(R (R Z5371 u62 62) u126 126),Z776,Z776⟩,⟨Z1625,(R (R Z6992 u28 28) u70 70),Z1625,Z1625⟩,⟨(R u113 Z2518 113),Z7778,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4626,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,Z5756,Z1103,Z1103⟩,⟨Z1939,(R (R Z7308 u16 16) u80 80),Z1939,Z1939⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨(R Z323 u23 23),(R (R Z4892 u62 62) u126 126),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1239,(R (R (R Z6253 u16 16) u28 28) u80 80),Z1239,Z1239⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7414,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u107 Z556 107),Z5203,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1501,Z6872,Z1501,Z1501⟩,⟨(R u109 Z2314 109),Z7653,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3616⟩,⟨⟨(R Z930 u90 90),(R (R Z5401 u62 62) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7032 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2555 113),Z3863⟩⟩,⟨⟨⟨Z139,Z4736,Z139,Z139⟩,⟨Z1132,(R (R Z5781 u62 62) u126 126),Z1132,Z1132⟩,⟨Z2017,(R (R Z7332 u16 16) u80 80),Z2017,Z2017⟩,(R u113 Z2924 113)⟩,⟨⟨Z354,Z4946,Z354,Z354⟩,⟨(R u26 Z1313 26),(R Z6562 u28 28),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2206,(R Z7449 u28 28),Z2206,Z2206⟩,Z3357⟩,⟨⟨(R Z614 u80 80),(R Z5265 u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R (R (R Z6922 u16 16) u28 28) u70 70) u80 80),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7701,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3672⟩,⟨⟨Z982,Z5494,Z982,Z982⟩,⟨Z1778,(R Z7132 u28 28),Z1778,Z1778⟩,(R Z2650 u56 56),Z4048⟩⟩,⟨⟨⟨Z178,(R (R Z4782 u62 62) u126 126),Z178,Z178⟩,⟨(R u87 Z1182 87),Z5822,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2056,(R (R (R Z7354 u16 16) u28 28) u80 80),Z2056,Z2056⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z5011,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1388,(R (R Z6767 u16 16) u80 80),Z1388,Z1388⟩,⟨(R u107 Z2239 107),(R Z7527 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3463⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z5296 u62 62) u126 126),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u87 Z1603 87),(R Z6947 u70 70),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7749 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3721⟩,⟨⟨Z1019,Z5671,Z1019,Z1019⟩,⟨Z1840,Z7191,Z1840,Z1840⟩,(R u113 Z2714 113),(R (R Z4248 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4308 u62 62) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1030,(R Z5695 u124 124),Z1030,Z1030⟩,⟨Z1850,(R Z7228 u28 28),Z1850,Z1850⟩,Z2731⟩,⟨⟨Z186,(R (R Z4797 u62 62) u126 126),Z186,Z186⟩,⟨(R u87 Z1187 87),(R (R Z5837 u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2067,(R (R (R Z7359 u16 16) u28 28) u80 80),Z2067,Z2067⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z5020,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1408,(R (R Z6772 u16 16) u80 80),Z1408,Z1408⟩,⟨(R u43 Z2244 43),Z7558,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3489⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z5306,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u87 Z1609 87),(R (R Z6961 u28 28) u70 70),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2506 113),(R Z7755 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4548 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1082 87),(R (R Z5736 u62 62) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1886,(R (R Z7295 u16 16) u80 80),Z1886,Z1886⟩,(R u120 Z2815 120)⟩,⟨⟨(R Z244 u70 70),Z4868,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u87 Z1228 87),Z5972,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2090,(R (R Z7384 u16 16) u80 80),Z2090,Z2090⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z509 u90 90),(R (R Z5049 u62 62) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1471,(R Z6839 u28 28),Z1471,Z1471⟩,⟨(R u45 Z2299 45),Z7624,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5377,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z6998 u28 28) u70 70),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z7833,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4668 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1108,Z5763,Z1108,Z1108⟩,⟨Z1959,(R (R Z7316 u16 16) u80 80),Z1959,Z1959⟩,(R u128 (R u120 Z2875 120) 128)⟩,⟨⟨(R u87 Z332 87),(R (R Z4903 u62 62) u126 126),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u120 Z1246 120),(R (R Z6288 u16 16) u80 80),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2176,Z7425,Z2176,Z2176⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R Z587 u16 16),Z5247,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1517,(R (R (R Z6901 u16 16) u70 70) u80 80),Z1517,Z1517⟩,⟨(R u109 Z2324 109),Z7658,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3632⟩,⟨⟨Z936,(R (R (R Z5415 u62 62) u124 124) u126 126),Z936,Z936⟩,⟨Z1731,(R (R Z7061 u16 16) u80 80),Z1731,Z1731⟩,(R u49 Z2576 49),Z3880⟩⟩,⟨⟨⟨Z158,Z4746,Z158,Z158⟩,⟨Z1143,Z5795,Z1143,Z1143⟩,⟨Z2038,(R (R Z7337 u16 16) u80 80),Z2038,Z2038⟩,Z2946⟩,⟨⟨Z363,(R (R Z4964 u62 62) u126 126),Z363,Z363⟩,⟨(R u26 Z1324 26),(R Z6719 u70 70),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2221 43),Z7457,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3390⟩,⟨⟨(R u45 Z634 45),Z5270,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1578,(R (R (R Z6927 u16 16) u70 70) u80 80),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7734 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3684⟩,⟨⟨Z993,(R (R Z5508 u62 62) u126 126),Z993,Z993⟩,⟨Z1784,Z7161,Z1784,Z1784⟩,(R u120 Z2666 120),(R Z4112 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4364 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1036,(R (R Z5700 u62 62) u126 126),Z1036,Z1036⟩,⟨Z1861,Z7239,Z1861,Z1861⟩,(R Z2759 u62 62)⟩,⟨⟨Z190,Z4838,Z190,Z190⟩,⟨(R u87 Z1192 87),(R (R (R Z5850 u62 62) u124 124) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u120 Z2078 120),(R (R Z7364 u16 16) u80 80),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z5026 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1444,(R (R Z6776 u16 16) u80 80),Z1444,Z1444⟩,⟨(R u43 Z2248 43),Z7576,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3500⟩,⟨⟨(R Z748 u16 16),(R (R Z5325 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1613 87),(R Z6973 u70 70),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2510 113),(R Z7761 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4592,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1096,Z5742,Z1096,Z1096⟩,⟨(R u45 Z1892 45),(R (R Z7300 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 Z2819 120)⟩,⟨⟨(R Z269 u14 14),(R Z4873 u124 124),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 Z1232 87),(R (R (R Z6038 u16 16) u70 70) u80 80),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u120 Z2094 120),(R (R Z7393 u16 16) u80 80),(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z3226⟩,⟨⟨(R u43 Z531 43),Z5196,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1493,(R Z6846 u28 28),Z1493,Z1493⟩,⟨(R u45 Z2306 45),(R Z7643 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3575⟩,⟨⟨Z883,Z5383,Z883,Z883⟩,⟨(R u128 Z1655 128),(R Z7004 u70 70),(R u128 Z1655 128),(R u128 Z1655 128)⟩,(R u49 Z2532 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4702 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1112,Z5769,Z1112,Z1112⟩,⟨(R Z1991 u70 70),(R (R Z7323 u16 16) u80 80),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨(R u87 Z340 87),Z4930,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1293,(R Z6312 u28 28),Z1293,Z1293⟩,⟨Z2196,(R Z7434 u28 28),Z2196,Z2196⟩,Z3322⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5255 u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1521,(R Z6908 u70 70),Z1521,Z1521⟩,⟨(R u109 Z2328 109),Z7678,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3641⟩,⟨⟨(R u87 Z967 87),(R (R Z5452 u62 62) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1756,(R Z7072 u28 28),Z1756,Z1756⟩,(R u113 Z2604 113),Z3884⟩⟩,⟨⟨⟨Z164,Z4772,Z164,Z164⟩,⟨(R Z1147 u70 70),Z5802,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2047,(R (R Z7341 u16 16) u80 80),Z2047,Z2047⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z372,Z5001,Z372,Z372⟩,⟨(R (R u26 Z1333 26) u28 28),(R Z6727 u70 70),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u43 Z2225 43),Z7480,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3432⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5278,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1585,(R Z6933 u70 70),Z1585,Z1585⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7739 u28 28),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3707⟩,⟨⟨Z1001,Z5658,Z1001,Z1001⟩,⟨(R u107 Z1815 107),(R (R Z7176 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2681,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4492,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1041,(R (R Z5707 u62 62) u126 126),Z1041,Z1041⟩,⟨Z1866,(R Z7250 u28 28),Z1866,Z1866⟩,(R u120 Z2772 120)⟩,⟨⟨(R u1 Z195 1),Z4849,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1199 87),(R (R Z5855 u62 62) u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2082,(R (R Z7368 u16 16) u80 80),Z2082,Z2082⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u26 Z469 26),Z5035,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R Z1460 u90 90),Z6790,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2252 43),(R Z7588 u28 28),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3517⟩,⟨⟨(R Z773 u80 80),(R (R Z5361 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1617,(R Z6978 u70 70),Z1617,Z1617⟩,⟨(R u113 Z2515 113),Z7774,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4615 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1100,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1100,Z1100⟩,⟨(R u109 Z1925 109),(R (R Z7304 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 (R u87 Z2823 87) 120)⟩,⟨⟨(R Z273 u14 14),Z4884,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u120 (R u87 Z1236 87) 120),(R (R Z6108 u16 16) u80 80),(R u120 (R u87 Z1236 87) 120),(R u120 (R u87 Z1236 87) 120)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z7408,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u107 Z548 107),Z5200,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1498,Z6851,Z1498,Z1498⟩,⟨(R u45 Z2310 45),(R Z7647 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3591⟩,⟨⟨Z906,Z5390,Z906,Z906⟩,⟨(R u128 Z1666 128),(R Z7023 u70 70),(R u128 Z1666 128),(R u128 Z1666 128)⟩,(R u113 Z2552 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4724 u62 62) u124 124) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1126,(R (R Z5777 u62 62) u126 126),Z1126,Z1126⟩,⟨(R Z1995 u70 70),(R (R Z7327 u16 16) u80 80),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u128 (R u120 Z2886 120) 128)⟩,⟨⟨(R u87 Z346 87),Z4940,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1304 u90 90),(R Z6494 u28 28),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2203,(R Z7445 u28 28),Z2203,Z2203⟩,Z3339⟩,⟨⟨Z607,Z5259,Z607,Z607⟩,⟨(R u78 Z1548 78),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2334 45),(R Z7691 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3654⟩,⟨⟨Z971,(R (R Z5486 u62 62) u126 126),Z971,Z971⟩,⟨Z1772,Z7102,Z1772,Z1772⟩,Z2628,Z4006⟩⟩,⟨⟨⟨Z175,Z4776,Z175,Z175⟩,⟨(R u87 Z1179 87),(R (R (R Z5814 u62 62) u124 124) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2051,(R (R Z7347 u16 16) u80 80),Z2051,Z2051⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R Z378 u16 16),Z5007,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1384 u28 28),(R (R Z6764 u16 16) u80 80),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2232 107),Z7503,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3437⟩,⟨⟨(R u109 Z664 109),Z5285,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1600 87),(R Z6940 u70 70),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2446,(R Z7745 u28 28),Z2446,Z2446⟩,Z3715⟩,⟨⟨Z1016,Z5664,Z1016,Z1016⟩,⟨(R u107 Z1828 107),(R (R Z7182 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2708 113),Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4512,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1070 87),Z5720,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1876,Z7261,Z1876,Z1876⟩,Z2787⟩,⟨⟨(R u65 Z232 65),Z4863,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1218,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1218,Z1218⟩,⟨Z2086,(R (R Z7378 u16 16) u80 80),Z2086,Z2086⟩,(R u45 Z3121 45)⟩,⟨⟨(R u78 Z496 78),(R Z5044 u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z6808 u28 28),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2273 107),(R Z7595 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3545⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5372,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1627,(R (R Z6993 u28 28) u70 70),Z1627,Z1627⟩,⟨(R u113 Z2519 113),Z7779,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4628,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1104,(R Z5758 u124 124),Z1104,Z1104⟩,⟨Z1943,(R (R (R Z7310 u16 16) u28 28) u80 80),Z1943,Z1943⟩,(R u120 Z2869 120)⟩,⟨⟨Z328,(R (R Z4896 u62 62) u126 126),Z328,Z328⟩,⟨Z1241,(R (R (R Z6255 u16 16) u28 28) u80 80),Z1241,Z1241⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7417,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3263⟩,⟨⟨(R u107 Z557 107),(R Z5205 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1513,Z6875,Z1513,Z1513⟩,⟨(R u109 Z2315 109),Z7654,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3617⟩,⟨⟨(R Z931 u90 90),Z5402,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7037 u16 16) u80 80),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2556 113),Z3864⟩⟩,⟨⟨⟨Z141,Z4739,Z141,Z141⟩,⟨Z1134,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1134,Z1134⟩,⟨Z2018,(R (R (R Z7333 u16 16) u28 28) u80 80),Z2018,Z2018⟩,(R u113 Z2928 113)⟩,⟨⟨Z356,(R Z4949 u124 124),Z356,Z356⟩,⟨(R u26 Z1314 26),(R Z6564 u28 28),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2211 43),(R Z7450 u28 28),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3372⟩,⟨⟨Z615,(R (R Z5266 u62 62) u126 126),Z615,Z615⟩,⟨Z1572,(R (R (R Z6923 u16 16) u70 70) u80 80),Z1572,Z1572⟩,⟨(R u109 Z2360 109),Z7703,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3675⟩,⟨⟨Z986,(R (R Z5497 u62 62) u126 126),Z986,Z986⟩,⟨Z1779,(R Z7133 u28 28),Z1779,Z1779⟩,(R Z2651 u56 56),Z4056⟩⟩,⟨⟨⟨Z179,Z4783,Z179,Z179⟩,⟨(R u87 Z1183 87),(R (R Z5826 u62 62) u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2058,(R (R (R Z7355 u16 16) u28 28) u80 80),Z2058,Z2058⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z5012,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1390,(R (R Z6768 u16 16) u80 80),Z1390,Z1390⟩,⟨(R u107 Z2240 107),(R Z7529 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3464⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z5297,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1604,(R (R Z6949 u28 28) u70 70),Z1604,Z1604⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7750 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3724⟩,⟨⟨Z1026,Z5675,Z1026,Z1026⟩,⟨Z1841,(R Z7192 u28 28),Z1841,Z1841⟩,(R u113 Z2718 113),Z4252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4312,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,(R (R Z5696 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1853,Z7229,Z1853,Z1853⟩,Z2734⟩,⟨⟨Z187,Z4798,Z187,Z187⟩,⟨(R u87 Z1188 87),Z5838,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2072 u56 56),(R (R (R Z7360 u16 16) u28 28) u80 80),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u65 Z434 65),Z5022,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,(R (R Z6773 u16 16) u80 80),Z1409,Z1409⟩,⟨(R u43 Z2245 43),(R Z7568 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3491⟩,⟨⟨Z724,(R (R (R Z5310 u62 62) u124 124) u126 126),Z724,Z724⟩,⟨Z1610,(R Z6962 u70 70),Z1610,Z1610⟩,⟨(R u113 Z2507 113),(R Z7757 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4558,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1083 87),Z5738,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1887,(R (R Z7296 u16 16) u80 80),Z1887,Z1887⟩,(R u120 Z2816 120)⟩,⟨⟨Z250,Z4869,Z250,Z250⟩,⟨(R u87 Z1229 87),Z5976,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u120 Z2091 120),(R (R Z7386 u16 16) u80 80),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R u109 Z3151 109)⟩,⟨⟨Z512,(R (R (R Z5054 u62 62) u124 124) u126 126),Z512,Z512⟩,⟨Z1477,(R Z6840 u28 28),Z1477,Z1477⟩,⟨(R u45 Z2300 45),Z7628,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3570⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5379 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z6999 u28 28) u70 70),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2526 49),Z7843,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4686 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1109,(R Z5765 u124 124),Z1109,Z1109⟩,⟨Z1962,(R (R Z7320 u16 16) u80 80),Z1962,Z1962⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨(R u87 Z334 87),Z4921,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u120 Z1247 120),Z6296,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2177,Z7428,Z2177,Z2177⟩,(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5248,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1518,(R Z6902 u70 70),Z1518,Z1518⟩,⟨(R u109 Z2325 109),Z7661,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3633⟩,⟨⟨(R Z958 u23 23),(R Z5416 u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1742,(R (R Z7062 u16 16) u80 80),Z1742,Z1742⟩,(R u49 Z2579 49),Z3881⟩⟩,⟨⟨⟨Z159,(R Z4748 u124 124),Z159,Z159⟩,⟨(R Z1144 u70 70),Z5797,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2043,(R (R Z7338 u16 16) u80 80),Z2043,Z2043⟩,Z2949⟩,⟨⟨Z365,Z4994,Z365,Z365⟩,⟨(R u26 Z1325 26),(R (R Z6721 u28 28) u70 70),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2222 43),Z7459,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3395⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5272,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1579,(R (R (R Z6928 u16 16) u70 70) u80 80),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7735 u28 28),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3686⟩,⟨⟨Z995,Z5653,Z995,Z995⟩,⟨(R u43 Z1789 43),Z7163,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u120 Z2667 120),(R (R Z4114 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4470,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1037,Z5701,Z1037,Z1037⟩,⟨Z1862,Z7246,Z1862,Z1862⟩,(R (R Z2760 u56 56) u62 62)⟩,⟨⟨Z191,Z4843,Z191,Z191⟩,⟨(R u87 Z1196 87),(R Z5851 u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2079,(R (R Z7365 u16 16) u80 80),Z2079,Z2079⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u65 Z449 65),(R (R Z5027 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1445,(R (R Z6777 u16 16) u80 80),Z1445,Z1445⟩,⟨(R u43 Z2249 43),(R Z7578 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3501⟩,⟨⟨(R Z749 u16 16),Z5354,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1614,(R Z6975 u70 70),Z1614,Z1614⟩,⟨(R u113 Z2511 113),(R Z7763 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4596,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1097,(R Z5744 u124 124),Z1097,Z1097⟩,⟨(R u45 Z1898 45),(R (R Z7301 u16 16) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u120 (R u87 Z2820 87) 120)⟩,⟨⟨Z270,(R (R Z4874 u62 62) u126 126),Z270,Z270⟩,⟨(R u87 Z1233 87),(R (R (R Z6040 u16 16) u70 70) u80 80),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u120 Z2095 120),(R Z7401 u28 28),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u107 Z542 107),Z5197,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1494,Z6848,Z1494,Z1494⟩,⟨(R u45 Z2307 45),(R Z7644 u28 28),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3578⟩,⟨⟨(R u26 Z894 26),Z5384,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u128 Z1658 128),(R Z7005 u70 70),(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u113 Z2549 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4704 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1113,(R Z5771 u124 124),Z1113,Z1113⟩,⟨(R Z1992 u70 70),(R (R Z7324 u16 16) u80 80),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R u128 (R u120 Z2881 120) 128)⟩,⟨⟨(R u87 Z342 87),Z4932,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1296,Z6356,Z1296,Z1296⟩,⟨Z2200,Z7435,Z2200,Z2200⟩,Z3325⟩,⟨⟨Z594,(R (R Z5256 u62 62) u126 126),Z594,Z594⟩,⟨(R u26 Z1524 26),(R Z6913 u70 70),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨Z2329,Z7683,Z2329,Z2329⟩,Z3649⟩,⟨⟨(R u87 Z968 87),(R (R Z5462 u62 62) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1768,Z7077,Z1768,Z1768⟩,(R u113 Z2605 113),Z3885⟩⟩,⟨⟨⟨Z172,Z4773,Z172,Z172⟩,⟨(R u87 Z1175 87),(R (R Z5805 u62 62) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2048,(R (R (R Z7343 u16 16) u28 28) u80 80),Z2048,Z2048⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z374 u16 16),Z5002,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1360,(R Z6729 u70 70),Z1360,Z1360⟩,⟨(R u107 Z2228 107),Z7484,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3433⟩,⟨⟨(R u109 Z659 109),Z5279,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1588,(R Z6934 u70 70),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7741 u28 28),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3708⟩,⟨⟨Z1002,(R Z5660 u124 124),Z1002,Z1002⟩,⟨(R u107 Z1818 107),(R (R Z7177 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2682 49),Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R (R Z5715 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1867,(R Z7251 u28 28),Z1867,Z1867⟩,(R u120 Z2773 120)⟩,⟨⟨(R u1 Z200 1),Z4854,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1201,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1201,Z1201⟩,⟨(R u120 Z2083 120),(R (R Z7371 u16 16) u80 80),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u26 Z475 26),(R Z5039 u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z6796 u28 28),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2269 107),(R Z7590 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3519⟩,⟨⟨(R Z774 u80 80),Z5362,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u87 Z1618 87),(R Z6980 u70 70),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2516 113),Z7776,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4616 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,(R Z5751 u124 124),Z1101,Z1101⟩,⟨(R u109 Z1930 109),(R (R Z7305 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u87 Z2831 87)⟩,⟨⟨Z300,(R Z4886 u124 124),Z300,Z300⟩,⟨(R u120 (R u87 Z1237 87) 120),(R (R Z6236 u16 16) u80 80),(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7411,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u128 Z3238 128)⟩,⟨⟨(R u107 Z551 107),Z5201,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1499,Z6853,Z1499,Z1499⟩,⟨(R u45 Z2311 45),(R Z7648 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3613⟩,⟨⟨Z921,(R (R Z5395 u62 62) u126 126),Z921,Z921⟩,⟨(R u128 Z1669 128),(R Z7025 u70 70),(R u128 Z1669 128),(R u128 Z1669 128)⟩,(R u113 Z2553 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4730 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1128,Z5778,Z1128,Z1128⟩,⟨Z1996,(R (R Z7328 u16 16) u80 80),Z1996,Z1996⟩,(R u120 Z2889 120)⟩,⟨⟨Z348,Z4941,Z348,Z348⟩,⟨(R Z1305 u90 90),(R Z6496 u28 28),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2204,(R Z7447 u28 28),Z2204,Z2204⟩,Z3351⟩,⟨⟨(R Z612 u80 80),Z5262,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u78 Z1553 78),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2356 109),(R Z7693 u28 28),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3656⟩,⟨⟨(R u87 Z979 87),(R Z5491 u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1774,Z7109,Z1774,Z1774⟩,Z2648,Z4032⟩⟩,⟨⟨⟨Z176,Z4779,Z176,Z176⟩,⟨(R u87 Z1180 87),(R (R Z5816 u62 62) u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2053,(R (R Z7351 u16 16) u80 80),Z2053,Z2053⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z379 u16 16),(R Z5009 u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1385 u28 28),(R (R Z6765 u16 16) u80 80),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2233 107),(R Z7522 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3439⟩,⟨⟨(R u78 Z703 78),(R (R Z5290 u62 62) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1601,(R Z6942 u70 70),Z1601,Z1601⟩,⟨(R Z2456 u64 64),(R Z7746 u28 28),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3716⟩,⟨⟨Z1017,Z5666,Z1017,Z1017⟩,⟨Z1837,(R (R Z7184 u16 16) u80 80),Z1837,Z1837⟩,(R u113 Z2712 113),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4536,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1071 87),(R (R Z5723 u62 62) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1879,Z7263,Z1879,Z1879⟩,Z2804⟩,⟨⟨(R u65 Z233 65),(R Z4865 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5867 u124 124),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u120 Z2087 120),(R (R Z7379 u16 16) u80 80),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u78 Z498 78),(R (R Z5045 u62 62) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1466,(R Z6819 u28 28),Z1466,Z1466⟩,⟨(R u107 Z2275 107),Z7601,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3546⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5373,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R Z6994 u28 28) u70 70),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2521 113),Z7782,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R (R Z5759 u62 62) u126 126),Z1105,Z1105⟩,⟨Z1944,(R (R Z7311 u16 16) u80 80),Z1944,Z1944⟩,(R u120 Z2870 120)⟩,⟨⟨(R u87 Z329 87),Z4897,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u120 Z1242 120),(R (R Z6268 u16 16) u80 80),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7419,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R u107 Z558 107),(R (R Z5206 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1514,(R (R (R Z6885 u16 16) u70 70) u80 80),Z1514,Z1514⟩,⟨(R u109 Z2316 109),Z7655,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3618⟩,⟨⟨Z932,Z5403,Z932,Z932⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7047,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2557 113),Z3866⟩⟩,⟨⟨⟨Z150,Z4741,Z150,Z150⟩,⟨Z1136,(R Z5787 u124 124),Z1136,Z1136⟩,⟨Z2020,(R (R Z7334 u16 16) u80 80),Z2020,Z2020⟩,(R u113 Z2934 113)⟩,⟨⟨Z357,(R (R Z4950 u62 62) u126 126),Z357,Z357⟩,⟨(R u26 Z1315 26),(R (R (R Z6715 u16 16) u70 70) u80 80),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2212 43),(R Z7451 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3373⟩,⟨⟨(R Z616 u80 80),Z5267,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1573,(R (R (R Z6924 u16 16) u70 70) u80 80),Z1573,Z1573⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7708,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3680⟩,⟨⟨Z989,(R (R Z5501 u62 62) u126 126),Z989,Z989⟩,⟨Z1780,(R Z7135 u28 28),Z1780,Z1780⟩,Z2652,Z4074⟩⟩,⟨⟨⟨Z180,Z4789,Z180,Z180⟩,⟨(R u87 Z1184 87),(R (R Z5830 u62 62) u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2060,(R (R (R Z7356 u16 16) u28 28) u80 80),Z2060,Z2060⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z402 u70 70),Z5013,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1397,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1397,Z1397⟩,⟨(R u107 Z2241 107),Z7532,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3465⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z5301 u62 62) u126 126),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u87 Z1606 87),(R Z6950 u70 70),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7751 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3735⟩,⟨⟨Z1027,(R (R Z5678 u62 62) u126 126),Z1027,Z1027⟩,⟨Z1843,Z7193,Z1843,Z1843⟩,(R u113 Z2719 113),Z4268⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26069 ok26069)
