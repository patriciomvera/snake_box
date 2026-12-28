import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s29656 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 197951) (lf 3589) (lf 3589)) (node (lf 8175442375036040) (lf 30110433326) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 54366919) (lf 8951423500331062) (lf 54366919) (lf 54366919)) (node (lf 62771943) (lf 16241715607602) (lf 62771943) (lf 62771943))) (node (node (lf 27022144137) (lf 203659) (lf 27022144137) (lf 27022144137)) (node (lf 16378903745678) (lf 7892177451498520) (lf 16378903745678) (lf 16378903745678)) (node (lf 62235341) (lf 29973575716) (lf 62235341) (lf 62235341)) (lf 32409243343)) (node (node (lf 40185479) (lf 13216058474526) (lf 40185479) (lf 40185479)) (node (lf 5586648824694721558) (lf 11980315843614) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 6165082517612825622) (lf 12113702576142) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 33353271)) (node (node (lf 85543) (lf 17484863044704) (lf 85543) (lf 85543)) (node (lf 8740697631) (lf 7894516061208616) (lf 8740697631) (lf 8740697631)) (node (lf 49759) (lf 15964957603876) (lf 49759) (lf 49759)) (lf 34560926401))) (node (node (node (lf 99979) (lf 211277) (lf 99979) (lf 99979)) (node (lf 8245948290520738) (lf 28502960186) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 14114132489) (lf 8952248670928954) (lf 14114132489) (lf 14114132489)) (node (lf 32407670441) (lf 17616915692600) (lf 32407670441) (lf 32407670441))) (node (node (lf 44899979) (lf 211867) (lf 44899979) (lf 44899979)) (node (lf 25950509737) (lf 7189589516114968) (lf 25950509737) (lf 25950509737)) (node (lf 7825252091006094) (lf 31193878588) (lf 7825252091006094) (lf 7825252091006094)) (lf 32409246417)) (node (node (lf 29165431433) (lf 23396675630) (lf 29165431433) (lf 29165431433)) (node (lf 94777) (lf 7260508821941278) (lf 94777) (lf 94777)) (node (lf 23374409) (lf 8600948797657102) (lf 23374409) (lf 23374409)) (lf 6777925770117435448)) (node (node (lf 6415535501558918) (lf 39907352) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17062194719) (lf 13768368099382) (lf 17062194719) (lf 17062194719)) (node (lf 52837) (lf 9019865952186406) (lf 52837) (lf 52837)) (lf 206089))) (node (node (node (lf 43330181) (lf 214359) (lf 43330181) (lf 43330181)) (node (lf 8468586027) (lf 30117249096) (lf 8468586027) (lf 8468586027)) (node (lf 31329723081) (lf 16521181046856) (lf 31329723081) (lf 31329723081)) (node (lf 65919723) (lf 16793889441852) (lf 65919723) (lf 65919723))) (node (node (lf 27824823947) (lf 50415168) (lf 27824823947) (lf 27824823947)) (node (lf 16655125669538) (lf 16517678789656) (lf 16655125669538) (lf 16655125669538)) (node (lf 30253882057) (lf 8594763239398408) (lf 30253882057) (lf 30253882057)) (lf 9023792654438608)) (node (node (lf 49102491) (lf 13770116599866) (lf 49102491) (lf 49102491)) (node (lf 16257413673) (lf 7472852006637598) (lf 16257413673) (lf 16257413673)) (node (lf 47643) (lf 8597651068055572) (lf 47643) (lf 47643)) (lf 17488499299514)) (node (node (lf 6587435529) (lf 45174824) (lf 6587435529) (lf 6587435529)) (node (lf 33849905) (lf 30109921376) (lf 33849905) (lf 33849905)) (node (lf 124611) (lf 13491852310570) (lf 124611) (lf 124611)) (lf 202021))) (node (node (node (lf 43851399) (lf 209251) (lf 43851399) (lf 43851399)) (node (lf 14914706983) (lf 63023188) (lf 14914706983) (lf 14914706983)) (node (lf 54367883) (lf 17484844953696) (lf 54367883) (lf 54367883)) (node (lf 16524545476812) (lf 17624968783932) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 22293011) (lf 99960) (lf 22293011) (lf 22293011)) (node (lf 30702137) (lf 7895888303269912) (lf 30702137) (lf 30702137)) (node (lf 6128983214411523140) (lf 12662653612040) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 31779413)) (node (node (lf 25461279) (lf 17480559688768) (lf 25461279) (lf 25461279)) (node (lf 8471209515) (lf 17475986583582) (lf 8471209515) (lf 8471209515)) (node (lf 104091) (lf 11704338502692) (lf 104091) (lf 104091)) (lf 17626477227230)) (node (node (lf 24874667657) (lf 50419776) (lf 24874667657) (lf 24874667657)) (node (lf 11428729413) (lf 32257929262) (lf 11428729413) (lf 11428729413)) (node (lf 64344805) (lf 14317294483504) (lf 64344805) (lf 64344805)) (lf 203057)))) (node (node (node (node (lf 4650039322884967428) (lf 222127) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 10492234943714850) (lf 25012237366) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 54365831) (lf 17487007120438) (lf 54365831) (lf 54365831)) (node (lf 62770855) (lf 8177091893829682) (lf 62770855) (lf 62770855))) (node (node (lf 13766483841670) (lf 215971) (lf 13766483841670) (lf 13766483841670)) (node (lf 8737021481) (lf 6766964731039768) (lf 8737021481) (lf 8737021481)) (node (lf 14919441935) (lf 28363487270) (lf 14919441935) (lf 14919441935)) (lf 32409231023)) (node (node (lf 41758343) (lf 15419376713758) (lf 41758343) (lf 41758343)) (node (lf 24878343847) (lf 23126929438) (lf 24878343847) (lf 24878343847)) (node (lf 126681) (lf 8597650262749198) (lf 126681) (lf 126681)) (lf 66973415)) (node (node (lf 5298136284355380230) (lf 22588444696) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17062723127) (lf 16520098912296) (lf 17062723127) (lf 17062723127)) (node (lf 115423) (lf 17614231336996) (lf 115423) (lf 115423)) (lf 34560663744))) (node (node (node (lf 9703941) (lf 210255) (lf 9703941) (lf 9703941)) (node (lf 23801976485) (lf 34140126266) (lf 23801976485) (lf 23801976485)) (node (lf 5912387943877871624) (lf 13769696645184) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16524007557320) (lf 9023991536740408) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 105099) (lf 221567) (lf 105099) (lf 105099)) (node (lf 13217941772456) (lf 7190139271932952) (lf 13217941772456) (lf 13217941772456)) (node (lf 107089) (lf 31999188028) (lf 107089) (lf 107089)) (lf 32409244337)) (node (node (lf 14863981684872) (lf 13770115551286) (lf 14863981684872) (lf 14863981684872)) (node (lf 8739122729) (lf 6768202486936606) (lf 8739122729) (lf 8739122729)) (node (lf 31769177) (lf 11289874155540) (lf 31769177) (lf 31769177)) (lf 6777925769845846072)) (node (node (lf 8104935922943110) (lf 23395327006) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8740698681) (lf 24472776758) (lf 8740698681) (lf 8740698681)) (node (lf 118501) (lf 15965226039334) (lf 118501) (lf 118501)) (lf 200975))) (node (node (node (lf 3936775) (lf 215387) (lf 3936775) (lf 3936775)) (node (lf 6589009423) (lf 27702369356) (lf 6589009423) (lf 6589009423)) (node (lf 8177645701663940) (lf 14595940984908) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62772939) (lf 16383181627452) (lf 62772939) (lf 62772939))) (node (node (lf 27829018247) (lf 54101582) (lf 27829018247) (lf 27829018247)) (node (lf 16020019) (lf 7190826466705432) (lf 16020019) (lf 16020019)) (node (lf 15421268400328) (lf 11288263542792) (lf 15421268400328) (lf 15421268400328)) (lf 9023792653377712)) (node (node (lf 113301) (lf 32263468090) (lf 113301) (lf 113301)) (node (lf 25952611993) (lf 7473126884546590) (lf 25952611993) (lf 25952611993)) (node (lf 6237280849675981850) (lf 15962810120212) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 30726717)) (node (node (lf 14103628297) (lf 25813876776) (lf 14103628297) (lf 14103628297)) (node (lf 34410426544) (lf 34136456312) (lf 34410426544) (lf 34410426544)) (node (lf 117349) (lf 16378081343530) (lf 117349) (lf 117349)) (lf 200999))) (node (node (node (lf 6977933276680327) (lf 207209) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 23802500751) (lf 58781792) (lf 23802500751) (lf 23802500751)) (node (lf 14649955909) (lf 15346759126024) (lf 14649955909) (lf 14649955909)) (node (lf 16524543891628) (lf 8601368362277956) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 55913107) (lf 12528862129176) (lf 55913107) (lf 55913107)) (node (lf 16009749) (lf 16522779082776) (lf 16009749) (lf 16009749)) (node (lf 32940337861) (lf 14311925774344) (lf 32940337861) (lf 32940337861)) (lf 32946899156)) (node (node (lf 22051) (lf 17481641819208) (lf 22051) (lf 22051)) (node (lf 25145463962) (lf 6767928951204904) (lf 25145463962) (lf 25145463962)) (node (lf 25475669) (lf 6486178557617188) (lf 25475669) (lf 25475669)) (lf 131713)) (node (node (lf 23800924809) (lf 55662676) (lf 23800924809) (lf 23800924809)) (node (lf 28642218693) (lf 7471893155181622) (lf 28642218693) (lf 28642218693)) (node (lf 62245573) (lf 16791205083184) (lf 62245573) (lf 62245573)) (lf 214325)))) (node (node (node (node (lf 83589) (lf 206149) (lf 83589) (lf 83589)) (node (lf 25144679083) (lf 28501911606) (lf 25144679083) (lf 25144679083)) (node (lf 10890808901) (lf 8950049647657018) (lf 10890808901) (lf 10890808901)) (node (lf 119401) (lf 14318368225336) (lf 119401) (lf 119401))) (node (node (lf 19668491) (lf 201607) (lf 19668491) (lf 19668491)) (node (lf 40818991662) (lf 11980314270744) (lf 40818991662) (lf 40818991662)) (node (lf 6020685853485732878) (lf 29976721456) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 8953355324476622)) (node (node (lf 78361) (lf 17480961031198) (lf 78361) (lf 78361)) (node (lf 33200369319) (lf 7189590321421342) (lf 33200369319) (lf 33200369319)) (node (lf 126687) (lf 14312731080718) (lf 126687) (lf 126687)) (lf 16271600233)) (node (node (lf 5299825684776764422) (lf 25004373016) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8471211567) (lf 15415742873640) (lf 8471211567) (lf 8471211567)) (node (lf 115297) (lf 9023988852385828) (lf 115297) (lf 115297)) (lf 201987))) (node (node (node (lf 18106885) (lf 203089) (lf 18106885) (lf 18106885)) (node (lf 62216875) (lf 28504533056) (lf 62216875) (lf 62216875)) (node (lf 31327621831) (lf 16522789568576) (lf 31327621831) (lf 31327621831)) (node (lf 16524007542952) (lf 31703727164) (lf 16524007542952) (lf 16524007542952))) (node (node (lf 27425576068) (lf 51199006) (lf 27425576068) (lf 27425576068)) (node (lf 91699) (lf 16517141916696) (lf 91699) (lf 91699)) (node (lf 13040392777) (lf 34393341500) (lf 13040392777) (lf 13040392777)) (lf 32408720081)) (node (node (lf 14868143220872) (lf 15419383005238) (lf 14868143220872) (lf 14868143220872)) (node (lf 16255315481) (lf 7894102402167838) (lf 16255315481) (lf 16255315481)) (node (lf 59093717) (lf 12114507882516) (lf 59093717) (lf 59093717)) (lf 63035)) (node (node (lf 5513169417) (lf 26885001246) (lf 5513169417) (lf 5513169417)) (node (lf 17331158585) (lf 32261101626) (lf 17331158585) (lf 17331158585)) (node (lf 117411) (lf 17614499772454) (lf 117411) (lf 117411)) (lf 213273))) (node (node (node (lf 10231303) (lf 213345) (lf 10231303) (lf 10231303)) (node (lf 14911036943) (lf 53538892) (lf 14911036943) (lf 14911036943)) (node (lf 8177645701663880) (lf 16522794811476) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 8812479994762410) (lf 16386402865212) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 14179603649670) (lf 58803808) (lf 14179603649670) (lf 14179603649670)) (node (lf 16016933) (lf 7472851201331224) (lf 16016933) (lf 16016933)) (node (lf 16522794080456) (lf 11425702497288) (lf 16522794080456) (lf 16522794080456)) (lf 65923827)) (node (node (lf 16530959) (lf 13770118172736) (lf 16530959) (lf 16530959)) (node (lf 25818393752) (lf 8951007962242078) (lf 25818393752) (lf 25818393752)) (node (lf 128733) (lf 17612083853332) (lf 128733) (lf 128733)) (lf 13378873084393532)) (node (node (lf 14107824649) (lf 28498241576) (lf 14107824649) (lf 14107824649)) (node (lf 34410426544) (lf 7894516866514990) (lf 34410426544) (lf 34410426544)) (node (lf 27576869) (lf 9023989657692202) (lf 27576869) (lf 27576869)) (lf 197931))) (node (node (node (lf 9293627404848132) (lf 203117) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 32124526223) (lf 66649208) (lf 32124526223) (lf 32124526223)) (node (lf 11687544482993220) (lf 15972884860936) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 12886153764588590) (lf 9023997979191400) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 55913093) (lf 15419375140888) (lf 55913093) (lf 55913093)) (node (lf 10844766130431012) (lf 17475181277208) (lf 10844766130431012) (lf 10844766130431012)) (node (lf 7755433910044820) (lf 16785836374024) (lf 7755433910044820) (lf 7755433910044820)) (lf 32946899156)) (node (node (lf 91811) (lf 15421668114516) (lf 91811) (lf 91811)) (node (lf 17205014647962) (lf 8949360036965416) (lf 17205014647962) (lf 17205014647962)) (node (lf 47701) (lf 12666411184164) (lf 47701) (lf 47701)) (lf 17347441249)) (node (node (lf 31317117577) (lf 66672766) (lf 31317117577) (lf 31317117577)) (node (lf 28642216581) (lf 13218598649910) (lf 28642216581) (lf 28642216581)) (node (lf 60132005) (lf 16241447173168) (lf 60132005) (lf 60132005)) (lf 213303)))) (node (node (node (node (lf 83591) (lf 213321) (lf 83591) (lf 83591)) (node (lf 31590275755) (lf 34139077686) (lf 31590275755) (lf 31590275755)) (node (lf 14114132549) (lf 16521177376826) (lf 14114132549) (lf 14114132549)) (node (lf 6489412817325690920) (lf 16792278825016) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 73355) (lf 215421) (lf 73355) (lf 73355)) (node (lf 32392961709) (lf 15416288133144) (lf 32392961709) (lf 32392961709)) (node (lf 32132404935) (lf 16792278836792) (lf 32132404935) (lf 32132404935)) (lf 8953355323415726)) (node (node (lf 20574972553) (lf 17480963652648) (lf 20574972553) (lf 20574972553)) (node (lf 16929735402662) (lf 6556821374921758) (lf 16929735402662) (lf 16929735402662)) (node (lf 126615) (lf 16786641680398) (lf 126615) (lf 126615)) (lf 16271069753)) (node (node (lf 24606232199) (lf 27688737816) (lf 24606232199) (lf 24606232199)) (node (lf 17062196783) (lf 13767294357550) (lf 17062196783) (lf 17062196783)) (node (lf 15491736383696) (lf 9019316196368422) (lf 15491736383696) (lf 15491736383696)) (lf 209815))) (node (node (node (lf 51712645) (lf 217429) (lf 51712645) (lf 51712645)) (node (lf 62216869) (lf 34141699136) (lf 62216869) (lf 62216869)) (node (lf 28104297097) (lf 17487009741888) (lf 28104297097) (lf 28104297097)) (node (lf 28628523) (lf 14319978842172) (lf 28628523) (lf 28628523))) (node (node (lf 10615537167) (lf 47793718) (lf 10615537167) (lf 10615537167)) (node (lf 32664022707) (lf 7190414149841944) (lf 32664022707) (lf 32664022707)) (node (lf 32401366733) (lf 16795923703876) (lf 32401366733) (lf 32401366733)) (lf 34557252305)) (node (node (lf 79499) (lf 17479217511478) (lf 79499) (lf 79499)) (node (lf 14963225) (lf 7190827272011806) (lf 14963225) (lf 14963225)) (node (lf 59093657) (lf 12251946837012) (lf 59093657) (lf 59093657)) (lf 66975467)) (node (node (lf 14105727527) (lf 30106239006) (lf 14105727527) (lf 14105727527)) (node (lf 17070649) (lf 15421662085204) (lf 17070649) (lf 17070649)) (node (lf 118435) (lf 8315766725174314) (lf 118435) (lf 118435)) (lf 218399))) (node (node (node (lf 39654023) (lf 220075) (lf 39654023) (lf 39654023)) (node (lf 8468059663) (lf 63020110) (lf 8468059663) (lf 8468059663)) (node (lf 20223499) (lf 17487014984788) (lf 20223499) (lf 20223499)) (node (lf 32408721069) (lf 16799258171452) (lf 32408721069) (lf 32408721069))) (node (node (lf 39660179) (lf 123043) (lf 39660179) (lf 39660179)) (node (lf 30696997) (lf 7895338547451928) (lf 30696997) (lf 30696997)) (node (lf 124627) (lf 8174887233413128) (lf 124627) (lf 124627)) (lf 8813030826419378)) (node (node (lf 29838093454) (lf 14594751899712) (lf 29838093454) (lf 29838093454)) (node (lf 95803) (lf 16522780655646) (lf 95803) (lf 95803)) (node (lf 108235) (lf 6203878945082404) (lf 108235) (lf 108235)) (lf 6886012574028577854)) (node (node (lf 31317118629) (lf 34135407656) (lf 31317118629) (lf 31317118629)) (node (lf 101059) (lf 7895341500241966) (lf 101059) (lf 101059)) (node (lf 30722629) (lf 8597654826151984) (lf 30722629) (lf 30722629)) (lf 208171))) (node (node (node (lf 22722974343) (lf 201071) (lf 22722974343) (lf 22722974343)) (node (lf 32123997839) (lf 6555171302161432) (lf 32123997839) (lf 32123997839)) (node (lf 53843653) (lf 16787447004692) (lf 53843653) (lf 53843653)) (lf 34288819947)) (node (node (lf 14430743) (lf 20432586264) (lf 14430743) (lf 14430743)) (node (lf 8470687271) (lf 6766965536346142) (lf 8470687271) (lf 8470687271)) (node (lf 61017) (lf 10189557213198) (lf 61017) (lf 61017)) (lf 33354359)) (node (node (lf 15691170269858) (lf 32271058528) (lf 15691170269858) (lf 15691170269858)) (node (lf 31291) (lf 7050091124785192) (lf 31291) (lf 31291)) (node (lf 115421) (lf 9019865683750948) (lf 115421) (lf 115421)) (lf 33878593)) (node (node (lf 31321313929) (lf 26889195566) (lf 31321313929) (lf 31321313929)) (node (lf 8036632797480068) (lf 7895342573983798) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27577895) (lf 9023990462998576) (lf 27577895) (lf 27577895)) (lf 212283))))) (node (node (node (node (node (lf 5637) (lf 209815) (lf 5637) (lf 5637)) (node (lf 8175442375035016) (lf 63003694) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 60658375) (lf 16522786947126) (lf 60658375) (lf 60658375)) (node (lf 64869095) (lf 16791473518642) (lf 64869095) (lf 64869095))) (node (node (lf 11565309168772) (lf 211321) (lf 11565309168772) (lf 11565309168772)) (node (lf 16378903743630) (lf 10878109891608) (lf 16378903743630) (lf 16378903743630)) (node (lf 62233285) (lf 15971281588260) (lf 62233285) (lf 62233285)) (lf 32409243311)) (node (node (lf 48050839) (lf 14044987168798) (lf 48050839) (lf 48050839)) (node (lf 5588619561984091158) (lf 14179339115550) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111315) (lf 12113703100430) (lf 111315) (lf 111315)) (lf 31247927)) (node (node (lf 7394316839) (lf 63014520) (lf 7394316839) (lf 7394316839)) (node (lf 17062723131) (lf 13216719601704) (lf 17062723131) (lf 17062723131)) (node (lf 48719) (lf 16239836559396) (lf 48719) (lf 48719)) (lf 34560918209))) (node (node (node (lf 83603) (lf 212301) (lf 83603) (lf 83603)) (node (lf 8245123388097674) (lf 30113579066) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5912387943877872708) (lf 17487008169018) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 32407669449) (lf 8598480533620792) (lf 32407669449) (lf 32407669449))) (node (node (lf 53288587) (lf 213375) (lf 53288587) (lf 53288587)) (node (lf 32392960681) (lf 16516068170776) (lf 32392960681) (lf 32392960681)) (node (lf 8389164252632206) (lf 31197024316) (lf 8389164252632206) (lf 8389164252632206)) (lf 32409246385)) (node (node (lf 29173822101) (lf 12806293058614) (lf 29173822101) (lf 29173822101)) (node (lf 17068599) (lf 7471615056047134) (lf 17068599) (lf 17068599)) (node (lf 31765077) (lf 9023985899595790) (lf 31765077) (lf 31765077)) (lf 6777925770117427256)) (node (node (lf 8104935923207842) (lf 34131213336) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 17062190623) (lf 14043246008374) (lf 17062190623) (lf 17062190623)) (node (lf 54885) (lf 22296426534) (lf 54885) (lf 54885)) (lf 208137))) (node (node (node (lf 51718789) (lf 218455) (lf 51718789) (lf 51718789)) (node (lf 6589011471) (lf 63017032) (lf 6589011471) (lf 6589011471)) (node (lf 29180138121) (lf 16522791665736) (lf 29180138121) (lf 29180138121)) (node (lf 62248651) (lf 17618526308412) (lf 62248651) (lf 62248651))) (node (node (lf 27829018251) (lf 51216448) (lf 27829018251) (lf 27829018251)) (node (lf 16654588003474) (lf 12802255254552) (lf 16654588003474) (lf 16654588003474)) (node (lf 32401365705) (lf 10188751906824) (lf 32401365705) (lf 32401365705)) (lf 9023792654438576)) (node (node (lf 49100435) (lf 14594750326842) (lf 49100435) (lf 49100435)) (node (lf 16257413657) (lf 7895064474849310) (lf 16257413657) (lf 16257413657)) (node (lf 42523) (lf 19880507412) (lf 42523) (lf 42523)) (lf 32303725)) (node (node (lf 14105727525) (lf 23397948456) (lf 14105727525) (lf 14105727525)) (node (lf 5769115597764849712) (lf 17484857015392) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 124579) (lf 14316489177130) (lf 124579) (lf 124579)) (lf 207141))) (node (node (node (lf 52240007) (lf 199017) (lf 52240007) (lf 52240007)) (node (lf 14910508559) (lf 55636052) (lf 14910508559) (lf 14910508559)) (node (lf 8247326714725514) (lf 34154282104) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16524545476780) (lf 15970863194174) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 22295061) (lf 66668158) (lf 22295061) (lf 22295061)) (node (lf 14961173) (lf 16521168463896) (lf 14961173) (lf 14961173)) (node (lf 6128138514200037396) (lf 9019861925654536) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 62069)) (node (node (lf 25461273) (lf 17480969944128) (lf 25461273) (lf 25461273)) (node (lf 5660817894048293914) (lf 6415535471877160) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 128667) (lf 12116655366180) (lf 128667) (lf 128667)) (lf 17626477223134)) (node (node (lf 31321313959) (lf 52516936) (lf 31321313959) (lf 31321313959)) (node (lf 5840188786643076100) (lf 17478134067246) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61196997) (lf 15966568216624) (lf 61196997) (lf 61196997)) (lf 208177)))) (node (node (node (node (lf 69253) (lf 198981) (lf 69253) (lf 69253)) (node (lf 10492233332311050) (lf 25817546806) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 60657287) (lf 7050093540704314) (lf 60657287) (lf 60657287)) (node (lf 64868007) (lf 9023990731434034) (lf 64868007) (lf 64868007))) (node (node (lf 13766483841668) (lf 219513) (lf 13766483841668) (lf 13766483841668)) (node (lf 20899323730984) (lf 7892864646271000) (lf 20899323730984) (lf 20899323730984)) (node (lf 14918913551) (lf 29974100006) (lf 14918913551) (lf 14918913551)) (lf 34288293551)) (node (node (lf 48053911) (lf 32263453726) (lf 48053911) (lf 48053911)) (node (lf 24878343831) (lf 17477874023454) (lf 24878343831) (lf 24878343831)) (node (lf 111255) (lf 9019862730960910) (lf 111255) (lf 111255)) (lf 66973367)) (node (node (lf 5299825684777029154) (lf 45166616) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8740691487) (lf 7895890450753576) (lf 8740691487) (lf 8740691487)) (node (lf 114383) (lf 16789594471460) (lf 114383) (lf 114383)) (lf 34560655552))) (node (node (node (lf 18092549) (lf 215375) (lf 18092549) (lf 18092549)) (node (lf 46488235) (lf 26893914176) (lf 46488235) (lf 46488235)) (node (lf 28104298181) (lf 8950600208781376) (lf 28104298181) (lf 28104298181)) (node (lf 16524007557288) (lf 26324532284) (lf 16524007557288) (lf 16524007557288))) (node (node (lf 88709) (lf 42807320) (lf 88709) (lf 88709)) (node (lf 16516476655784) (lf 7260508016634904) (lf 16516476655784) (lf 16516476655784)) (node (lf 10892384841) (lf 32804497468) (lf 10892384841) (lf 10892384841)) (lf 34557255377)) (node (node (lf 14868143221908) (lf 14044993460278) (lf 14868143221908) (lf 14868143221908)) (node (lf 8739122713) (lf 7049677465744414) (lf 8739122713) (lf 8739122713)) (node (lf 25473561) (lf 8596276678510612) (lf 25473561) (lf 25473561)) (lf 128635)) (node (node (lf 86569) (lf 24469072926) (lf 86569) (lf 86569)) (node (lf 17071677) (lf 17479219870774) (lf 17071677) (lf 17071677)) (node (lf 120549) (lf 16240104994854) (lf 120549) (lf 120549)) (lf 203023))) (node (node (node (lf 6033927) (lf 218459) (lf 6033927) (lf 6033927)) (node (lf 14911036967) (lf 28507678796) (lf 14911036967) (lf 14911036967)) (node (lf 7614145052117128) (lf 16522792714316) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62772907) (lf 16795500060732) (lf 62772907) (lf 62772907))) (node (node (lf 27829026447) (lf 55658068) (lf 27829026447) (lf 27829026447)) (node (lf 14968357) (lf 7894513913724952) (lf 14968357) (lf 14968357)) (node (lf 16520780028104) (lf 8174062599686152) (lf 16520780028104) (lf 16520780028104)) (lf 9023792384942256)) (node (node (lf 57750676) (lf 25007288378) (lf 57750676) (lf 57750676)) (node (lf 24878338713) (lf 14040011151390) (lf 24878338713) (lf 24878338713)) (node (lf 114397) (lf 16237689075732) (lf 114397) (lf 114397)) (lf 13378873891805276)) (node (node (lf 7663276553) (lf 26887622696) (lf 7663276553) (lf 7663276553)) (node (lf 67207864) (lf 7893829671742510) (lf 67207864) (lf 67207864)) (node (lf 28627557) (lf 16790399776810) (lf 28627557) (lf 28627557)) (lf 202023))) (node (node (node (lf 70153) (lf 209257) (lf 70153) (lf 70153)) (node (lf 32124526251) (lf 34150087776) (lf 32124526251) (lf 32124526251)) (node (lf 14651005509) (lf 15348101308424) (lf 14651005509) (lf 14651005509)) (node (lf 122479) (lf 9023993147353156) (lf 122479) (lf 122479))) (node (node (lf 40184453) (lf 12803740038168) (lf 40184453) (lf 40184453)) (node (lf 30702117) (lf 15413595389976) (lf 30702117) (lf 30702117)) (node (lf 32940337813) (lf 15961199507464) (lf 32940337813) (lf 32940337813)) (lf 64349412)) (node (node (lf 84643) (lf 14595960645708) (lf 84643) (lf 84643)) (node (lf 33603544234) (lf 7893828866436136) (lf 33603544234) (lf 33603544234)) (node (lf 25475661) (lf 12254094320676) (lf 25475661) (lf 25475661)) (lf 33881721)) (node (node (lf 31319216805) (lf 58808416) (lf 31319216805) (lf 31319216805)) (node (lf 30791799493) (lf 7894105623393334) (lf 30791799493) (lf 30791799493)) (node (lf 62245541) (lf 17615841949744) (lf 62245541) (lf 62245541)) (lf 219445)))) (node (node (node (node (lf 99973) (lf 209221) (lf 99973) (lf 99973)) (node (lf 23533541003) (lf 30112530486) (lf 23533541003) (lf 23533541003)) (node (lf 14112034373) (lf 7895343110854714) (lf 14112034373) (lf 14112034373)) (node (lf 16267907625) (lf 15967641958456) (lf 16267907625) (lf 16267907625))) (node (node (lf 11286027) (lf 211325) (lf 11286027) (lf 11286027)) (node (lf 20899323730984) (lf 12530070088728) (lf 20899323730984) (lf 20899323730984)) (node (lf 32132931275) (lf 15972895346736) (lf 32132931275) (lf 32132931275)) (lf 8953355324476590)) (node (node (lf 6564361) (lf 13426111840296) (lf 6564361) (lf 6564361)) (node (lf 24608853655) (lf 7471065300229150) (lf 24608853655) (lf 24608853655)) (node (lf 114327) (lf 15962004813838) (lf 114327) (lf 114327)) (lf 17345867369)) (node (node (lf 24607806119) (lf 25809682456) (lf 24607806119) (lf 24607806119)) (node (lf 8471211551) (lf 8952246255009832) (lf 8471211551) (lf 8471211551)) (node (lf 33866321) (lf 11704606938150) (lf 33866321) (lf 33866321)) (lf 203659))) (node (node (node (lf 70277) (lf 211285) (lf 70277) (lf 70277)) (node (lf 46488229) (lf 30115151936) (lf 46488229) (lf 46488229)) (node (lf 28104298121) (lf 15418964099136) (lf 28104298121) (lf 28104298121)) (node (lf 16524007018664) (lf 31972686908) (lf 16524007018664) (lf 16524007018664))) (node (node (lf 73231) (lf 88227) (lf 73231) (lf 73231)) (node (lf 15494707) (lf 12527377345560) (lf 15494707) (lf 15494707)) (node (lf 23100636305480) (lf 34418262076) (lf 23100636305480) (lf 23100636305480)) (lf 32408720049)) (node (node (lf 15482395) (lf 32260048438) (lf 15482395) (lf 15482395)) (node (lf 17068585) (lf 16517680362526) (lf 17068585) (lf 17068585)) (node (lf 56994505) (lf 12114508406804) (lf 56994505) (lf 56994505)) (lf 33355379)) (node (node (lf 14103629349) (lf 27421874206) (lf 14103629349) (lf 14103629349)) (node (lf 17071665) (lf 25009647674) (lf 17071665) (lf 17071665)) (node (lf 120551) (lf 16789862906918) (lf 120551) (lf 120551)) (lf 218393))) (node (node (node (lf 10235399) (lf 215393) (lf 10235399) (lf 10235399)) (node (lf 8468059687) (lf 34144844876) (lf 8468059687) (lf 8468059687)) (node (lf 8177645701662856) (lf 15421648453716) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 121453) (lf 16798721298492) (lf 121453) (lf 121453))) (node (node (lf 14179607584394) (lf 58769475) (lf 14179607584394) (lf 14179607584394)) (node (lf 16016917) (lf 16519557845016) (lf 16016917) (lf 16016917)) (node (lf 43603) (lf 8174200038640648) (lf 43603) (lf 43603)) (lf 64349875)) (node (node (lf 5155429569463331854) (lf 14044996081728) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 24878076056) (lf 7895889108576286) (lf 24878076056) (lf 24878076056)) (node (lf 113307) (lf 16787446987796) (lf 113307) (lf 113307)) (lf 130687)) (node (node (lf 23800925861) (lf 30108860456) (lf 23800925861) (lf 23800925861)) (node (lf 35395) (lf 16518489866286) (lf 35395) (lf 35395)) (node (lf 30726757) (lf 12668021796912) (lf 30726757) (lf 30726757)) (lf 199979))) (node (node (node (lf 4758337233296296964) (lf 207213) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 23533014671) (lf 11840996260888) (lf 23533014671) (lf 23533014671)) (node (lf 11688645606021706) (lf 16795907975176) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 12885122300288046) (lf 9023998516062316) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 14588969297028) (lf 32263450648) (lf 14588969297028) (lf 14588969297028)) (node (lf 10844766130430996) (lf 6133646834028574) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 8600134121530516) (lf 17610473240584) (lf 8600134121530516) (lf 8600134121530516)) (lf 64342228)) (node (node (lf 10280713976038404) (lf 32267929172) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 17205014647962) (lf 6768203829113896) (lf 17205014647962) (lf 17205014647962)) (node (lf 47693) (lf 12666411708452) (lf 47693) (lf 47693)) (lf 17347441217)) (node (node (lf 24876765833) (lf 24473267246) (lf 24876765833) (lf 24876765833)) (node (lf 8036632798268098) (lf 8950049110786102) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 8601235784829092) (lf 16791205084208) (lf 8601235784829092) (lf 8601235784829092)) (lf 214327)))) (node (node (node (node (lf 99975) (lf 214345) (lf 99975) (lf 99975)) (node (lf 25144678027) (lf 25818595386) (lf 25144678027) (lf 25144678027)) (node (lf 10890807817) (lf 8951424037201978) (lf 10890807817) (lf 10890807817)) (node (lf 12674634408824872) (lf 17616915691576) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 79499) (lf 219517) (lf 79499) (lf 79499)) (node (lf 25950510761) (lf 32257421336) (lf 25950510761) (lf 25950510761)) (node (lf 32132404879) (lf 16792278842936) (lf 32132404879) (lf 32132404879)) (lf 8953285932850350)) (node (node (lf 24870465173) (lf 51206264) (lf 24870465173) (lf 24870465173)) (node (lf 16929735402646) (lf 6767927609027614) (lf 16929735402646) (lf 16929735402646)) (node (lf 8670640303869078) (lf 17611278546958) (lf 8670640303869078) (lf 8670640303869078)) (lf 17345860153)) (node (node (lf 31052354215) (lf 28494047256) (lf 31052354215) (lf 31052354215)) (node (lf 17062196767) (lf 14042172266542) (lf 17062196767) (lf 17062196767)) (node (lf 17622443342040) (lf 12254363280422) (lf 17622443342040) (lf 17622443342040)) (lf 222127))) (node (node (node (lf 76421) (lf 218453) (lf 76421) (lf 76421)) (node (lf 16241464267940) (lf 27432884296) (lf 16241464267940) (lf 16241464267940)) (node (lf 31329718981) (lf 17480549986368) (lf 31329718981) (lf 31329718981)) (node (lf 29152811) (lf 15969252575292) (lf 29152811) (lf 29152811))) (node (node (lf 9502945590383622) (lf 51211318) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 32662972051) (lf 7260782894543896) (lf 32662972051) (lf 32662972051)) (node (lf 30253883081) (lf 16798746208360) (lf 30253883081) (lf 30253883081)) (lf 34557252273)) (node (node (lf 95899) (lf 17480967322678) (lf 95899) (lf 95899)) (node (lf 31748649) (lf 7472302250819614) (lf 31748649) (lf 31748649)) (node (lf 56988313) (lf 8597238751192084) (lf 56988313) (lf 56988313)) (lf 66975419)) (node (node (lf 7661178377) (lf 62995486) (lf 7661178377) (lf 7661178377)) (node (lf 17070641) (lf 32267917396) (lf 17070641) (lf 17070641)) (node (lf 124651) (lf 12667216490538) (lf 124651) (lf 124651)) (lf 220447))) (node (node (node (lf 43848327) (lf 197987) (lf 43848327) (lf 43848327)) (node (lf 14914706987) (lf 54063182) (lf 14914706987) (lf 14914706987)) (node (lf 5948486421909898250) (lf 17483234340948) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 32408718029) (lf 17623895038012) (lf 32408718029) (lf 32408718029))) (node (node (lf 47000211) (lf 122947) (lf 47000211) (lf 47000211)) (node (lf 30696981) (lf 16520094717976) (lf 30696981) (lf 30696981)) (node (lf 108179) (lf 9019312169836552) (lf 108179) (lf 108179)) (lf 125557)) (node (node (lf 15277104901262) (lf 15419385626688) (lf 15277104901262) (lf 15277104901262)) (node (lf 8471737907) (lf 15414400696350) (lf 8471737907) (lf 8471737907)) (node (lf 128723) (lf 11429460593700) (lf 128723) (lf 128723)) (lf 34560931567)) (node (node (lf 24876765863) (lf 45701166) (lf 24876765863) (lf 24876765863)) (node (lf 102083) (lf 16522784849966) (lf 102083) (lf 102083)) (node (lf 30722597) (lf 9019867294363696) (lf 30722597) (lf 30722597)) (lf 210223))) (node (node (node (lf 27017941639) (lf 203119) (lf 27017941639) (lf 27017941639)) (node (lf 12118160657550) (lf 7047752515075096) (lf 12118160657550) (lf 12118160657550)) (node (lf 62233291) (lf 15346766466084) (lf 62233291) (lf 62233291)) (lf 32409245391)) (node (node (lf 14433815) (lf 17480959458328) (lf 14433815) (lf 14433815)) (node (lf 7664848407) (lf 7892865451577374) (lf 7664848407) (lf 7664848407)) (node (lf 45591) (lf 11289068849166) (lf 45591) (lf 45591)) (lf 31780455)) (node (node (lf 8033879178167428) (lf 32271074912) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 33341) (lf 7190828614189096) (lf 33341) (lf 33341)) (node (lf 58043085) (lf 22027991076) (lf 58043085) (lf 58043085)) (lf 33866305)) (node (node (lf 6486041818646664) (lf 27426068526) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 101959) (lf 7895480012938294) (lf 101959) (lf 101959)) (node (lf 29150759) (lf 12668290232370) (lf 29150759) (lf 29150759)) (lf 215355))))) (node (node (node (node (node (lf 34309) (lf 211265) (lf 34309) (lf 34309)) (node (lf 87595) (lf 45674542) (lf 87595) (lf 87595)) (node (lf 52792967) (lf 15417621921846) (lf 52792967) (lf 52792967)) (node (lf 61198023) (lf 17616110385202) (lf 61198023) (lf 61198023))) (node (node (lf 13764332424324) (lf 213369) (lf 13764332424324) (lf 13764332424324)) (node (lf 16378768215182) (lf 8947708622027800) (lf 16378768215182) (lf 16378768215182)) (node (lf 8318658068976836) (lf 15972892200996) (lf 8318658068976836) (lf 8318658068976836)) (lf 34288819919)) (node (node (lf 41758355) (lf 14594742986782) (lf 41758355) (lf 41758355)) (node (lf 5588619149531696150) (lf 14591655979038) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 114393) (lf 12663458394126) (lf 114393) (lf 114393)) (lf 66973427)) (node (node (lf 7392742919) (lf 34154317438) (lf 7392742919) (lf 7392742919)) (node (lf 8740695599) (lf 8950047231737896) (lf 8740695599) (lf 8740695599)) (node (lf 65119) (lf 16377276037156) (lf 65119) (lf 65119)) (lf 34557248193))) (node (node (node (lf 99987) (lf 216397) (lf 99987) (lf 99987)) (node (lf 8245948021818506) (lf 63009850) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 5911824443228325896) (lf 7261750335934528) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 32407669417) (lf 8600954434801720) (lf 32407669417) (lf 32407669417))) (node (node (lf 53302923) (lf 215423) (lf 53302923) (lf 53302923)) (node (lf 32397157037) (lf 11977621527576) (lf 32397157037) (lf 32397157037)) (node (lf 8389164252630158) (lf 31730751548) (lf 8389164252630158) (lf 8389164252630158)) (lf 34557255401)) (node (node (lf 29173822089) (lf 13425310200886) (lf 29173822089) (lf 29173822089)) (node (lf 14970393) (lf 7893827524258846) (lf 14970393) (lf 14970393)) (node (lf 23374361) (lf 6274108103346196) (lf 23374361) (lf 23374361)) (lf 6777679273082794040)) (node (node (lf 8104385361822854) (lf 22590017566) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 5733016363415923742) (lf 14180684962870) (lf 5733016363415923742) (lf 5733016363415923742)) (node (lf 54887) (lf 13491315439654) (lf 54887) (lf 54887)) (lf 218379))) (node (node (node (lf 51726981) (lf 210267) (lf 51726981) (lf 51726981)) (node (lf 14911036971) (lf 52490312) (lf 14911036971) (lf 14911036971)) (node (lf 31327621769) (lf 32264745032) (lf 31327621769) (lf 31327621769)) (node (lf 62248619) (lf 15970863194172) (lf 62248619) (lf 62248619))) (node (node (lf 23529856647) (lf 52528712) (lf 23529856647) (lf 23529856647)) (node (lf 16655124874386) (lf 8949632767390744) (lf 16655124874386) (lf 16655124874386)) (node (lf 32405562061) (lf 5851894024521736) (lf 32405562061) (lf 32405562061)) (lf 8495820645179568)) (node (node (lf 49100427) (lf 15418170064954) (lf 49100427) (lf 49100427)) (node (lf 16255308313) (lf 13765133242398) (lf 16255308313) (lf 16255308313)) (node (lf 63051) (lf 13488899520532) (lf 63051) (lf 63051)) (lf 33876589)) (node (node (lf 7661177353) (lf 24471694376) (lf 7661177353) (lf 7661177353)) (node (lf 34544644785) (lf 63002744) (lf 34544644785) (lf 34544644785)) (node (lf 100003) (lf 15965762910250) (lf 100003) (lf 100003)) (lf 208165))) (node (node (node (lf 43855495) (lf 201065) (lf 43855495) (lf 43855495)) (node (lf 5444222897855679502) (lf 34146942036) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 105037) (lf 14521856968712) (lf 105037) (lf 105037)) (node (lf 16524545464492) (lf 16798721298494) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 22292997) (lf 66684542) (lf 22292997) (lf 22292997)) (node (lf 30700069) (lf 14588961663000) (lf 30700069) (lf 30700069)) (node (lf 6128983214411523092) (lf 18269894664) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 31779413)) (node (node (lf 18979) (lf 14045667956808) (lf 18979) (lf 18979)) (node (lf 5660817894048289818) (lf 16516072365096) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 8811378329097370) (lf 8174890991509540) (lf 8811378329097370) (lf 8811378329097370)) (lf 17626476174558)) (node (node (lf 31317118601) (lf 53565516) (lf 31317118601) (lf 31317118601)) (node (lf 5840189336398889988) (lf 6768205708162102) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61196965) (lf 16241447172144) (lf 61196965) (lf 61196965)) (lf 211253)))) (node (node (node (node (lf 71301) (lf 200005) (lf 71301) (lf 71301)) (node (lf 10492234942923786) (lf 26891292726) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 8106588688450694) (lf 7472306008916026) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 60657319) (lf 24712345656) (lf 60657319) (lf 60657319))) (node (node (lf 71179) (lf 221561) (lf 71179) (lf 71179)) (node (lf 20899323730984) (lf 16515262861336) (lf 20899323730984) (lf 20899323730984)) (node (lf 6020685853485732934) (lf 15972892725286) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 34288291503)) (node (node (lf 48049799) (lf 21918969886) (lf 48049799) (lf 48049799)) (node (lf 33200369331) (lf 6767377853209630) (lf 33200369331) (lf 33200369331)) (node (lf 126675) (lf 19075201038) (lf 126675) (lf 126675)) (lf 64868023)) (node (node (lf 5299825134215644166) (lf 23393754136) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17062723119) (lf 16521172658216) (lf 17062723119) (lf 17062723119)) (node (lf 130783) (lf 9021514951204900) (lf 130783) (lf 130783)) (lf 34556985536))) (node (node (node (lf 9710085) (lf 216399) (lf 9710085) (lf 9710085)) (node (lf 45438629) (lf 27430787136) (lf 45438629) (lf 45438629)) (node (lf 31325523653) (lf 7895481355115584) (lf 31325523653) (lf 31325523653)) (node (lf 8460291869348008) (lf 27938290748) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 105093) (lf 51195928) (lf 105093) (lf 105093)) (node (lf 16518490709164) (lf 7471614250740760) (lf 16518490709164) (lf 16518490709164)) (node (lf 13040393805) (lf 34393335356) (lf 13040393805) (lf 13040393805)) (lf 34557255345)) (node (node (lf 7612489329617032) (lf 14594749278262) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 16257413687) (lf 7190414955148318) (lf 16257413687) (lf 16257413687)) (node (lf 31765065) (lf 9018489146722324) (lf 31765065) (lf 31765065)) (lf 65147)) (node (node (lf 6587436581) (lf 25005945886) (lf 6587436581) (lf 6587436581)) (node (lf 8740696625) (lf 14043782879290) (lf 8740696625) (lf 8740696625)) (node (lf 124645) (lf 16377544472614) (lf 124645) (lf 124645)) (lf 206095))) (node (node (node (lf 10228231) (lf 207763) (lf 10228231) (lf 10228231)) (node (lf 8468585999) (lf 30118297676) (lf 8468585999) (lf 8468585999)) (node (lf 8177095005538440) (lf 15420574711884) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 65918635) (lf 17620136927292) (lf 65918635) (lf 65918635))) (node (node (lf 11978432910470) (lf 55674452) (lf 11978432910470) (lf 11978432910470)) (node (lf 14968341) (lf 13214572118040) (lf 14968341) (lf 14968341)) (node (lf 16522794081484) (lf 9018487536109576) (lf 16522794081484) (lf 16522794081484)) (lf 124531)) (node (node (lf 81439) (lf 17479754382394) (lf 81439) (lf 81439)) (node (lf 25952604825) (lf 8950870523287582) (lf 25952604825) (lf 25952604825)) (node (lf 113363) (lf 16375128553492) (lf 113363) (lf 113363)) (lf 13378873891797052)) (node (node (lf 14107828777) (lf 27424495656) (lf 14107828777) (lf 14107828777)) (node (lf 67207856) (lf 7894104549651502) (lf 67207856) (lf 67207856)) (node (lf 30724709) (lf 17615036643370) (lf 30724709) (lf 30724709)) (lf 207143))) (node (node (node (lf 9808654857) (lf 199021) (lf 9808654857) (lf 9808654857)) (node (lf 23802498703) (lf 123000) (lf 23802498703) (lf 23802498703)) (node (lf 14654151237) (lf 28355622920) (lf 14654151237) (lf 14654151237)) (node (lf 17074789935) (lf 9023994757965904) (lf 17074789935) (lf 17074789935))) (node (node (lf 55915157) (lf 13425302336536) (lf 55915157) (lf 55915157)) (node (lf 30702101) (lf 8952244107526168) (lf 30702101) (lf 30702101)) (node (lf 32939281045) (lf 16236078462984) (lf 32939281045) (lf 32939281045)) (lf 64349396)) (node (node (lf 85667) (lf 32265832012) (lf 85667) (lf 85667)) (node (lf 33603544218) (lf 16517146111016) (lf 33603544218) (lf 33603544218)) (node (lf 49757) (lf 8597240898675748) (lf 49757) (lf 49757)) (lf 33881697)) (node (node (lf 24874666633) (lf 123052) (lf 24874666633) (lf 24874666633)) (node (lf 28641168005) (lf 8949636793922614) (lf 28641168005) (lf 28641168005)) (node (lf 64342725) (lf 13492657617968) (lf 64342725) (lf 64342725)) (lf 220469)))) (node (node (node (node (lf 71303) (lf 209223) (lf 71303) (lf 71303)) (node (lf 31587130027) (lf 63007798) (lf 31587130027) (lf 31587130027)) (node (lf 9816541705) (lf 8950874281383994) (lf 9816541705) (lf 9816541705)) (node (lf 12674634408839208) (lf 16242520913976) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 19682827) (lf 212349) (lf 19682827) (lf 19682827)) (node (lf 40818991656) (lf 12804947997720) (lf 40818991656) (lf 40818991656)) (node (lf 28105870991) (lf 16246162642992) (lf 28105870991) (lf 28105870991)) (lf 8460704723606702)) (node (node (lf 14955017) (lf 14594745608232) (lf 14955017) (lf 14955017)) (node (lf 33199842983) (lf 7893277768440862) (lf 33199842983) (lf 33199842983)) (node (lf 126663) (lf 16236883769358) (lf 126663) (lf 126663)) (lf 17345866345)) (node (node (lf 23532490375) (lf 26883428376) (lf 23532490375) (lf 23532490375)) (node (lf 17062196791) (lf 32256356392) (lf 17062196791) (lf 17062196791)) (node (lf 6345578553394901072) (lf 12116923801638) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 206083))) (node (node (node (lf 39129733) (lf 212309) (lf 39129733) (lf 39129733)) (node (lf 31856089765) (lf 63012928) (lf 31856089765) (lf 31856089765)) (node (lf 31325523593) (lf 8952249476235328) (lf 31325523593) (lf 31325523593)) (node (lf 29153899) (lf 32779566140) (lf 29153899) (lf 29153899))) (node (node (lf 10611334667) (lf 100012) (lf 10611334667) (lf 10611334667)) (node (lf 30174771) (lf 8949357889481752) (lf 30174771) (lf 30174771)) (node (lf 28105874121) (lf 32804497470) (lf 28105874121) (lf 28105874121)) (lf 34557254353)) (node (node (lf 81563) (lf 32263466038) (lf 81563) (lf 81563)) (node (lf 17068569) (lf 8949633572697118) (lf 17068569) (lf 17068569)) (node (lf 56994457) (lf 8597101312237588) (lf 56994457) (lf 56994457)) (lf 33355323)) (node (node (lf 7663276583) (lf 27690310686) (lf 7663276583) (lf 7663276583)) (node (lf 17331158577) (lf 17479756741690) (lf 17331158577) (lf 17331158577)) (node (lf 124647) (lf 8600952018882598) (lf 124647) (lf 124647)) (lf 220441))) (node (node (node (lf 18632199) (lf 217441) (lf 18632199) (lf 18632199)) (node (lf 6319525391) (lf 28508203086) (lf 6319525391) (lf 6319525391)) (node (lf 104011) (lf 8952252160589908) (lf 104011) (lf 104011)) (node (lf 25028547102796) (lf 17623358165052) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 14179607584390) (lf 58820192) (lf 14179607584390) (lf 14179607584390)) (node (lf 30702131) (lf 13764327936024) (lf 30702131) (lf 30702131)) (node (lf 109267) (lf 11700580406280) (lf 109267) (lf 109267)) (lf 64874163)) (node (node (lf 29838095510) (lf 14182024780864) (lf 29838095510) (lf 29838095510)) (node (lf 13219017609368) (lf 14589766969374) (lf 13219017609368) (lf 13219017609368)) (node (lf 128735) (lf 9021512803721236) (lf 128735) (lf 128735)) (lf 17347436095)) (node (node (lf 24874667685) (lf 63000616) (lf 24874667685) (lf 24874667685)) (node (lf 36419) (lf 13217524908078) (lf 36419) (lf 36419)) (node (lf 28625477) (lf 12668022321200) (lf 28625477) (lf 28625477)) (lf 203051))) (node (node (node (lf 9293627408781830) (lf 209261) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 32123999911) (lf 6132958833949720) (lf 32123999911) (lf 32123999911)) (node (lf 11688645606021700) (lf 28357195790) (lf 11688645606021700) (lf 11688645606021700)) (lf 12886153764576302)) (node (node (lf 77335) (lf 20432569880) (lf 77335) (lf 77335)) (node (lf 10844766130423828) (lf 6415121812836382) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 8600133718083732) (lf 16785836375048) (lf 8600133718083732) (lf 8600133718083732)) (lf 126583)) (node (node (lf 30781297317) (lf 17483244043348) (lf 30781297317) (lf 30781297317)) (node (lf 17070651) (lf 7894103744345128) (lf 17070651) (lf 17070651)) (node (lf 59095765) (lf 8316178236731428) (lf 59095765) (lf 59095765)) (lf 17347428929)) (node (node (lf 31321318057) (lf 25010140206) (lf 31321318057) (lf 31321318057)) (node (lf 7473132551373956) (lf 7895067696074806) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 29151847) (lf 8598479459878960) (lf 29151847) (lf 29151847)) (lf 220471)))) (node (node (node (node (lf 75403) (lf 216393) (lf 75403) (lf 75403)) (node (lf 31590276779) (lf 26892341306) (lf 31590276779) (lf 31590276779)) (node (lf 14116229701) (lf 16522787995706) (lf 14116229701) (lf 14116229701)) (node (lf 12674634408300584) (lf 16242520915000) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 87691) (lf 221565) (lf 87691) (lf 87691)) (node (lf 32392961705) (lf 23125356568) (lf 32392961705) (lf 32392961705)) (node (lf 32132402831) (lf 28371355708) (lf 32132402831) (lf 32132402831)) (lf 32409246441)) (node (node (lf 24870465161) (lf 12530341407790) (lf 24870465161) (lf 24870465161)) (node (lf 16929735396502) (lf 7049402587835422) (lf 16929735396502) (lf 16929735396502)) (node (lf 111193) (lf 16786641681422) (lf 111193) (lf 111193)) (lf 17345851961)) (node (node (lf 24607805063) (lf 30104666136) (lf 24607805063) (lf 24607805063)) (node (lf 8470158879) (lf 14591928084526) (lf 8470158879) (lf 8470158879)) (node (lf 17622443342032) (lf 12666679619622) (lf 17622443342032) (lf 17622443342032)) (lf 198921))) (node (node (node (lf 84613) (lf 221525) (lf 84613) (lf 84613)) (node (lf 89647) (lf 27701320776) (lf 89647) (lf 89647)) (node (lf 29178038921) (lf 16520107300936) (lf 29178038921) (lf 29178038921)) (node (lf 28087851) (lf 16244131530812) (lf 28087851) (lf 28087851))) (node (node (lf 9505146761122822) (lf 48842298) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 32664020627) (lf 7471889128649752) (lf 32664020627) (lf 32664020627)) (node (lf 32401366729) (lf 9776435043336) (lf 32401366729) (lf 32401366729)) (lf 32407659185)) (node (node (lf 41760403) (lf 13219146793018) (lf 41760403) (lf 41760403)) (node (lf 31748633) (lf 16518485671966) (lf 31748633) (lf 31748633)) (node (lf 48733) (lf 9019451219403796) (lf 48733) (lf 48733)) (lf 65922747)) (node (node (lf 14103629321) (lf 41480222) (lf 14103629321) (lf 14103629321)) (node (lf 17068593) (lf 28499308628) (lf 17068593) (lf 17068593)) (node (lf 120515) (lf 9019866489057322) (lf 120515) (lf 120515)) (lf 198949))) (node (node (node (lf 52236935) (lf 200035) (lf 52236935) (lf 52236935)) (node (lf 14910510607) (lf 34145369166) (lf 14910510607) (lf 14910510607)) (node (lf 54368971) (lf 32271036512) (lf 54368971) (lf 54368971)) (node (lf 32408717997) (lf 16799526607932) (lf 32408717997) (lf 32408717997))) (node (node (lf 7400970914441363) (lf 123075) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16020005) (lf 14039205845016) (lf 16020005) (lf 16020005)) (node (lf 109141) (lf 12250336224264) (lf 109141) (lf 109141)) (lf 60019)) (node (node (lf 17055257) (lf 32263471168) (lf 17055257) (lf 17055257)) (node (lf 8471737899) (lf 8952244912832542) (lf 8471737899) (lf 8471737899)) (node (lf 108187) (lf 8174203796737060) (lf 108187) (lf 108187)) (lf 34560929519)) (node (node (lf 23800925833) (lf 47798326) (lf 23800925833) (lf 23800925833)) (node (lf 104131) (lf 15416548180014) (lf 104131) (lf 104131)) (node (lf 26511909) (lf 23638603824) (lf 26511909) (lf 26511909)) (lf 198961))) (node (node (node (lf 27022135943) (lf 209263) (lf 27022135943) (lf 27022135943)) (node (lf 16378903745702) (lf 7188490004479000) (lf 16378903745702) (lf 16378903745702)) (node (lf 54893253) (lf 15348108648484) (lf 54893253) (lf 54893253)) (lf 32409245359)) (node (node (lf 40185491) (lf 26217626654) (lf 40185491) (lf 40185491)) (node (lf 15986880039) (lf 11566109970462) (lf 15986880039) (lf 15986880039)) (node (lf 60999) (lf 11426507803662) (lf 60999) (lf 60999)) (lf 31780407)) (node (node (lf 15690632610948) (lf 30107562080) (lf 15690632610948) (lf 15690632610948)) (node (lf 8740697655) (lf 7261197358891048) (lf 8740697655) (lf 8740697655)) (node (lf 113365) (lf 13491047004196) (lf 113365) (lf 113365)) (lf 17345856065)) (node (node (lf 8175442375036068) (lf 27694505006) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 20746823) (lf 7895892329801782) (lf 20746823) (lf 20746823)) (node (lf 31247911) (lf 8597655094587442) (lf 31247911) (lf 31247911)) (lf 219451))))) (node (node (node (node (node (lf 5639) (lf 220481) (lf 5639) (lf 5639)) (node (lf 10488934797427722) (lf 34136980526) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 60661447) (lf 8952248134058038) (lf 60661447) (lf 60661447)) (node (lf 61197991) (lf 16241715608626) (lf 61197991) (lf 61197991))) (node (node (lf 13766479907972) (lf 214393) (lf 13766479907972) (lf 13766479907972)) (node (lf 90673) (lf 6415121007530008) (lf 90673) (lf 90673)) (node (lf 106063) (lf 15348109172774) (lf 106063) (lf 106063)) (lf 34288819887)) (node (node (lf 48049811) (lf 15415081746462) (lf 48049811) (lf 48049811)) (node (lf 5588619561984085014) (lf 32257424414) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 111303) (lf 6908800389902350) (lf 111303) (lf 111303)) (lf 64874167)) (node (node (lf 13838864935) (lf 21246262296) (lf 13838864935) (lf 13838864935)) (node (lf 8740695583) (lf 7895340694935592) (lf 8740695583) (lf 8740695583)) (node (lf 48671) (lf 16789594470436) (lf 48671) (lf 48671)) (lf 34560663776))) (node (node (node (lf 6836920372497540) (lf 218445) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8245948290253962) (lf 48820282) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 5912387943877872648) (lf 7895069038252096) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 32407655081) (lf 8601229312710712) (lf 32407655081) (lf 32407655081))) (node (node (lf 88715) (lf 217471) (lf 88715) (lf 88715)) (node (lf 32397157033) (lf 6556820569615384) (lf 32397157033) (lf 32397157033)) (node (lf 8389164117101710) (lf 31733897276) (lf 8389164117101710) (lf 8389164117101710)) (lf 32409244369)) (node (node (lf 12664958429320) (lf 13218609922102) (lf 12664958429320) (lf 12664958429320)) (node (lf 31748663) (lf 8949358694788126) (lf 31748663) (lf 31748663)) (node (lf 25473609) (lf 6485214337452052) (lf 25473609) (lf 25473609)) (lf 6777925770114281528)) (node (node (lf 8104935117636742) (lf 45169694) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 98881) (lf 14593001826358) (lf 98881) (lf 98881)) (node (lf 6381115388755739682) (lf 14315952306214) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 197903))) (node (node (node (lf 69127) (lf 212315) (lf 69127) (lf 69127)) (node (lf 8468586023) (lf 34143796296) (lf 8468586023) (lf 8468586023)) (node (lf 31329718921) (lf 17487011839048) (lf 31329718921) (lf 31329718921)) (node (lf 65920747) (lf 16245742149692) (lf 65920747) (lf 65920747))) (node (node (lf 27824823943) (lf 53577292) (lf 27824823943) (lf 27824823943)) (node (lf 8527424342803602) (lf 7050088977301528) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 32405562057) (lf 6203737748031496) (lf 32405562057) (lf 32405562057)) (lf 9023792654426288)) (node (node (lf 79509) (lf 15419384053818) (lf 79509) (lf 79509)) (node (lf 25952612009) (lf 8950595645378590) (lf 25952612009) (lf 25952612009)) (node (lf 63003) (lf 14313536387092) (lf 63003) (lf 63003)) (lf 33872445)) (node (node (lf 14107824677) (lf 25008567336) (lf 14107824677) (lf 14107824677)) (node (lf 50688176) (lf 34154305662) (lf 50688176) (lf 50688176)) (node (lf 8530729332999330) (lf 16240641865770) (lf 8530729332999330) (lf 8530729332999330)) (lf 197927))) (node (node (node (lf 52252295) (lf 202089) (lf 52252295) (lf 52252295)) (node (lf 23802500775) (lf 63029344) (lf 23802500775) (lf 23802500775)) (node (lf 10891859525) (lf 15346490689544) (lf 10891859525) (lf 10891859525)) (node (lf 16317982808236) (lf 17624968783934) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 40184467) (lf 11222520970264) (lf 40184467) (lf 40184467)) (node (lf 30700053) (lf 8951419473799192) (lf 30700053) (lf 30700053)) (node (lf 6128982939130169364) (lf 13487288907784) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 59989)) (node (node (lf 20003) (lf 32264783432) (lf 20003) (lf 20003)) (node (lf 33737762475) (lf 8948810281147432) (lf 33737762475) (lf 33737762475)) (node (lf 113245) (lf 9019315927932964) (lf 113245) (lf 113245)) (lf 17557085609182)) (node (node (lf 24876765861) (lf 54089806) (lf 24876765861) (lf 24876765861)) (node (lf 5840189336935760900) (lf 7049680686969910) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64346853) (lf 16378886649904) (lf 64346853) (lf 64346853)) (lf 212277)))) (node (node (node (node (lf 75397) (lf 202053) (lf 75397) (lf 75397)) (node (lf 5372024291182003210) (lf 27428165686) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 102985) (lf 16518493012026) (lf 102985) (lf 102985)) (node (lf 8671741968485542) (lf 13493731358776) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 11279883) (lf 199555) (lf 11279883) (lf 11279883)) (node (lf 40815057960) (lf 11565304664088) (lf 40815057960) (lf 40815057960)) (node (lf 6020121941324106766) (lf 28366108720) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 34288279215)) (node (node (lf 6414433838244998) (lf 17476666063902) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 24878337687) (lf 7048852832017438) (lf 24878337687) (lf 24878337687)) (node (lf 108183) (lf 13488094214158) (lf 108183) (lf 108183)) (lf 17487962426550)) (node (node (lf 5299825683971458054) (lf 24467500056) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062723103) (lf 16522783277096) (lf 17062723103) (lf 17062723103)) (node (lf 114335) (lf 8601226628356132) (lf 114335) (lf 114335)) (lf 199555))) (node (node (node (lf 18098693) (lf 221519) (lf 18098693) (lf 18098693)) (node (lf 31855040165) (lf 27699223616) (lf 31855040165) (lf 31855040165)) (node (lf 27030030985) (lf 14594330372160) (lf 27030030985) (lf 27030030985)) (node (lf 16042568028328) (lf 31165807676) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 105133) (lf 42810398) (lf 105133) (lf 105133)) (node (lf 16518490709160) (lf 7893826718952472) (lf 16518490709160) (lf 16518490709160)) (node (lf 13040393801) (lf 34415116348) (lf 13040393801) (lf 13040393801)) (lf 32409232049)) (node (node (lf 14868143221896) (lf 15417633194038) (lf 14868143221896) (lf 14868143221896)) (node (lf 16255315497) (lf 7471889933956126) (lf 16255315497) (lf 16255315497)) (node (lf 31765017) (lf 11427313110036) (lf 31765017) (lf 31765017)) (lf 63083)) (node (node (lf 7661178405) (lf 25811255326) (lf 7661178405) (lf 7661178405)) (node (lf 17071673) (lf 15418172424250) (lf 17071673) (lf 17071673)) (node (lf 117443) (lf 16789862905894) (lf 117443) (lf 117443)) (lf 211225))) (node (node (node (lf 18616839) (lf 211297) (lf 18616839) (lf 18616839)) (node (lf 14914708015) (lf 63019084) (lf 14914708015) (lf 14914708015)) (node (lf 8177644761352328) (lf 8952251086848076) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61707947) (lf 16248963387452) (lf 61707947) (lf 61707947))) (node (node (lf 14177456166022) (lf 58769443) (lf 14177456166022) (lf 14177456166022)) (node (lf 30700083) (lf 7191376222523416) (lf 30700083) (lf 30700083)) (node (lf 16522794081480) (lf 6203875186985992) (lf 16522794081480) (lf 16522794081480)) (lf 64875251)) (node (node (lf 16530971) (lf 13769707917376) (lf 16530971) (lf 16530971)) (node (lf 25818393768) (lf 7895476791712798) (lf 25818393768) (lf 25818393768)) (node (lf 113355) (lf 16787446986772) (lf 113355) (lf 113355)) (lf 13378460767533116)) (node (node (lf 14105727497) (lf 27692932136) (lf 14105727497) (lf 14105727497)) (node (lf 34410426544) (lf 7050091930091566) (lf 34410426544) (lf 34410426544)) (node (lf 27576901) (lf 16240641866794) (lf 27576901) (lf 27576901)) (lf 208167))) (node (node (node (lf 9291426234108932) (lf 200045) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 32124526247) (lf 66707582) (lf 32124526247) (lf 32124526247)) (node (lf 5984586550283113540) (lf 15971274248200) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12886153764588622) (lf 9023448223373416) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 28628560517) (lf 15415080173592) (lf 28628560517) (lf 28628560517)) (node (lf 30689813) (lf 17486999256088) (lf 30689813) (lf 30689813)) (node (lf 8600134121530564) (lf 16373517940744) (lf 8600134121530564) (lf 8600134121530564)) (lf 32946899156)) (node (node (lf 87715) (lf 17482178690124) (lf 87715) (lf 87715)) (node (lf 33603540122) (lf 12529524829224) (lf 33603540122) (lf 33603540122)) (node (lf 24422989) (lf 9019453366887460) (lf 24422989) (lf 24422989)) (lf 33881665)) (node (node (lf 31321313957) (lf 88184) (lf 31321313957) (lf 31321313957)) (node (lf 30791801541) (lf 7894517940256822) (lf 30791801541) (lf 30791801541)) (node (lf 64342693) (lf 14317294484528) (lf 64342693) (lf 64342693)) (lf 210231)))) (node (node (node (node (lf 75399) (lf 211273) (lf 75399) (lf 75399)) (node (lf 25144153739) (lf 47771702) (lf 25144153739) (lf 25144153739)) (node (lf 14112034313) (lf 7895892866672698) (lf 14112034313) (lf 14112034313)) (node (lf 12673603213496360) (lf 16379960391736) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 9364133860875275) (lf 213919) (lf 9364133860875275) (lf 9364133860875275)) (node (lf 25950510765) (lf 14041898588184) (lf 25950510765) (lf 25950510765)) (node (lf 32132931215) (lf 16795918460976) (lf 32132931215) (lf 32132931215)) (lf 8953355324464302)) (node (node (lf 5047131659050690568) (lf 26216558632) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 12668992310422) (lf 11978426833950) (lf 12668992310422) (lf 12668992310422)) (node (lf 102039) (lf 16374323247118) (lf 102039) (lf 102039)) (lf 17345866297)) (node (node (lf 31050257063) (lf 27420301336) (lf 31050257063) (lf 31050257063)) (node (lf 8471207455) (lf 17487003450408) (lf 8471207455) (lf 8471207455)) (node (lf 9022690991124688) (lf 8174891259944998) (lf 9022690991124688) (lf 9022690991124688)) (lf 208131))) (node (node (node (lf 43324037) (lf 214357) (lf 43324037) (lf 43324037)) (node (lf 62218925) (lf 50393152) (lf 62218925) (lf 62218925)) (node (lf 31327621829) (lf 32262647872) (lf 31327621829) (lf 31327621829)) (node (lf 28628555) (lf 34393324604) (lf 28628555) (lf 28628555))) (node (node (lf 10611334663) (lf 51207214) (lf 10611334663) (lf 10611334663)) (node (lf 25146779283) (lf 7049676660438040) (lf 25146779283) (lf 25146779283)) (node (lf 30253883085) (lf 32807643198) (lf 30253883085) (lf 30253883085)) (lf 32408707761)) (node (node (lf 79507) (lf 24470417462) (lf 79507) (lf 79507)) (node (lf 31752761) (lf 7050089782607902) (lf 31752761) (lf 31752761)) (node (lf 59093705) (lf 6486176410133524) (lf 59093705) (lf 59093705)) (lf 66975475)) (node (node (lf 6587436553) (lf 28495620126) (lf 6587436553) (lf 6587436553)) (node (lf 33849919) (lf 32264771656) (lf 33849919) (lf 33849919)) (node (lf 118467) (lf 12117460672554) (lf 118467) (lf 118467)) (lf 210207))) (node (node (node (lf 37556871) (lf 218465) (lf 37556871) (lf 37556871)) (node (lf 14910510631) (lf 30118821966) (lf 14910510631) (lf 14910510631)) (node (lf 20748875) (lf 32267890772) (lf 20748875) (lf 20748875)) (node (lf 32408721101) (lf 16386939738172) (lf 32408721101) (lf 32408721101))) (node (node (lf 75283) (lf 122915) (lf 75283) (lf 75283)) (node (lf 13388309) (lf 7473126079240216) (lf 13388309) (lf 13388309)) (node (lf 108227) (lf 12112897269768) (lf 108227) (lf 108227)) (lf 65922739)) (node (node (lf 29838095502) (lf 14182435036224) (lf 29838095502) (lf 29838095502)) (node (lf 25818386584) (lf 8951420279105566) (lf 25818386584) (lf 25818386584)) (node (lf 114331) (lf 9023986704902164) (lf 114331) (lf 114331)) (lf 6886012574028586078)) (node (node (lf 22726658697) (lf 44101672) (lf 22726658697) (lf 22726658697)) (node (lf 38467) (lf 8950597792862254) (lf 38467) (lf 38467)) (node (lf 28625445) (lf 8316179847344176) (lf 28625445) (lf 28625445)) (lf 207147))) (node (node (node (lf 9293627408781828) (lf 197999) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 32123999887) (lf 6414433812757528) (lf 32123999887) (lf 32123999887)) (node (lf 54893259) (lf 16795909548046) (lf 54893259) (lf 54893259)) (lf 12886153763527726)) (node (node (lf 8139287) (lf 21917397016) (lf 8139287) (lf 8139287)) (node (lf 93751) (lf 6555859302240286) (lf 93751) (lf 93751)) (node (lf 48729) (lf 9023985094289416) (lf 48729) (lf 48729)) (lf 31780467)) (node (node (lf 11842341913732) (lf 17483252431956) (lf 11842341913732) (lf 11842341913732)) (node (lf 17070651) (lf 16517682983976) (lf 17070651) (lf 17070651)) (node (lf 59095757) (lf 8597653215539236) (lf 59095757) (lf 59095757)) (lf 33878625)) (node (node (lf 31319216777) (lf 25815449646) (lf 31319216777) (lf 31319216777)) (node (lf 8036082504795268) (lf 16519565709366) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 31248999) (lf 8600953361059888) (lf 31248999) (lf 31248999)) (lf 210235)))) (node (node (node (node (lf 83595) (lf 206155) (lf 83595) (lf 83595)) (node (lf 6556273527833738) (lf 27429214266) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 14112033289) (lf 15418158792762) (lf 14112033289) (lf 14112033289)) (node (lf 32407670473) (lf 16792278826040) (lf 32407670473) (lf 32407670473))) (node (node (lf 104075) (lf 210303) (lf 104075) (lf 104075)) (node (lf 32397157039) (lf 17477872450584) (lf 32397157039) (lf 32397157039)) (node (lf 8389164252632262) (lf 28374507580) (lf 8389164252632262) (lf 8389164252632262)) (lf 34557255405)) (node (node (lf 24870464137) (lf 15416559452206) (lf 24870464137) (lf 24870464137)) (node (lf 16929599868054) (lf 7190140077239326) (lf 16929599868054) (lf 16929599868054)) (node (lf 25473621) (lf 8598474896476174) (lf 25473621) (lf 25473621)) (lf 6777925770117435480)) (node (node (lf 31052357287) (lf 62992408) (lf 31052357287) (lf 31052357287)) (node (lf 17062194735) (lf 12806295417910) (lf 17062194735) (lf 17062194735)) (node (lf 17622443339984) (lf 12666680143910) (lf 17622443339984) (lf 17622443339984)) (lf 201993))) (node (node (node (lf 100997) (lf 210263) (lf 100997) (lf 100997)) (node (lf 6589011495) (lf 28506630216) (lf 6589011495) (lf 6589011495)) (node (lf 31325522569) (lf 7895894745720904) (lf 31325522569) (lf 31325522569)) (node (lf 62773995) (lf 16381571008572) (lf 62773995) (lf 62773995))) (node (node (lf 23529856651) (lf 51213370) (lf 23529856651) (lf 23529856651)) (node (lf 12806297306258) (lf 7894101596861464) (lf 12806297306258) (lf 12806297306258)) (node (lf 32405562063) (lf 9776435567624) (lf 32405562063) (lf 32405562063)) (lf 34557239985)) (node (node (lf 41760395) (lf 13426116558906) (lf 41760395) (lf 41760395)) (node (lf 8739115545) (lf 8950045889560606) (lf 8739115545) (lf 8739115545)) (node (lf 63069) (lf 12664263700500) (lf 63069) (lf 63069)) (lf 65918651)) (node (node (lf 7663276581) (lf 34132786206) (lf 7663276581) (lf 7663276581)) (node (lf 17331155505) (lf 32271063136) (lf 17331155505) (lf 17331155505)) (node (lf 120483) (lf 22833297450) (lf 120483) (lf 120483)) (lf 199973))) (node (node (node (lf 39657095) (lf 207203) (lf 39657095) (lf 39657095)) (node (lf 8468057615) (lf 30120394836) (lf 8468057615) (lf 8468057615)) (node (lf 61710027) (lf 17487018130528) (lf 61710027) (lf 61710027)) (node (lf 32408705709) (lf 17624163474492) (lf 32408705709) (lf 32408705709))) (node (node (lf 76309) (lf 83576) (lf 76309) (lf 76309)) (node (lf 16019989) (lf 7473263518194712) (lf 16019989) (lf 16019989)) (node (lf 15725791765) (lf 12662653087752) (lf 15725791765) (lf 15725791765)) (lf 30729813)) (node (node (lf 25443865) (lf 26222850112) (lf 25443865) (lf 25443865)) (node (lf 8202774059) (lf 17487000828958) (lf 8202774059) (lf 8202774059)) (node (lf 128715) (lf 9018628733160484) (lf 128715) (lf 128715)) (lf 9024756340350174)) (node (node (lf 31319216807) (lf 48846906) (lf 31319216807) (lf 31319216807)) (node (lf 100933) (lf 8952247060316206) (lf 100933) (lf 100933)) (node (lf 62247653) (lf 13492657616944) (lf 62247653) (lf 62247653)) (lf 201009))) (node (node (node (lf 27017941637) (lf 218023) (lf 27017941637) (lf 27017941637)) (node (lf 8385998717799566) (lf 7469964983286808) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 58041037) (lf 28362962980) (lf 58041037) (lf 58041037)) (lf 34288819943)) (node (node (lf 41759383) (lf 12803741611038) (lf 41759383) (lf 41759383)) (node (lf 8470154775) (lf 8948396622106654) (lf 8470154775) (lf 8470154775)) (node (lf 60951) (lf 11701385712654) (lf 60951) (lf 60951)) (lf 31254071)) (node (node (lf 15691169481860) (lf 30115950688) (lf 15691169481860) (lf 15691169481860)) (node (lf 8740697647) (lf 7472303592996904) (lf 8740697647) (lf 8740697647)) (node (lf 113357) (lf 14315683870756) (lf 113357) (lf 113357)) (lf 34560926433)) (node (node (lf 8174891678910600) (lf 28499814446) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 5876288089845695494) (lf 16521176328246) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 27037223) (lf 23907039282) (lf 27037223) (lf 27037223)) (lf 220475))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa082b57f2cd0e3c65ea37a88e457f1cb123c19ead18cd12e442462f18b8a3218c5fc33988dc67efc6f23a65fbb3c087957edc1da0818a6a0955fb32a88aa61b65faf2698dc22725fab204810d7b5cb1e7b55f1b24b81a52a5caa62a59f197e9cc3a4425fa33728e457e7cdf27b15d9b26a9d997e6c6063f8c6c63f88ff344b8ff17e5c9a61f089c17e4ce5a7bf5f8f78586053f7d1423f75f8b2c781fe73c5f032be9f01345cd167de5f8704c804d7e0ce46785de163f75f7f7c2910541fd14241f8a017dece0a3848b8d765c9aa7655f772c4898e29b8b2d403d0124035f7306f8295416d0fe4165f6f3718e4573fcdfa1939cfd7bedd427be5f6b09a9f1d7d9c9b22b25efb1b686de15c9ef97d8cc0e3165f5f05f804d7d6caee2628b2d740cb1e7404a232888a327405e6b26a9e693ddd0123dd5f571759add7d4c6063f9d1123f95f4f342893d7d2cb1a3b08ac60aa5f472c69cf17d0ce7239b8b8d7cfc9b239b8db17cec4ba6f35f372c68e763b349e726a89e57cccbbe33149df26a89dd42bd0b242b41172c68d0e3b2411304480160455e2b3008bbe78a4d1b3458d1a2e35f2f39886ee3a65f2b1599bfd7c9ccf233f8b8d7c8c64a1815f1f2c79f1b08582a97c5caf20a54feb4048fe97b4ded241a5f1332284457c3d09e7c2d14244f5f070a08b1e74086da08282161615f0307682957bfcb0a38087423ac5efb10e8b8d7bdce021c49ec57bcc1d6073804d7bbc8022285eeb44b912941bd06e3a6911244c5ee715985e57b8c8527b7d06a40cd12e40c5edb444906d7b5c2167405ec72c28e5a3b79ec63ac912a7b4d12e4515ecf3008ebd3dcd0b23dc5ecb42b90b244546370818e1618d5ec73b79ec33968e997afc1fe7404cd32c48cd109fc27e0aa42e701882e57aeca662be89e17adcaf61f489e175fc13a13a9d7d3e3c0e23e3911e3ce5eb33068c1628d5eaf39d8e163b05eab2e68e2a30a5e270b68c1a7895e670b6869e1888a363069e657a9cb7e2d980b60d25ea34458f6742c8f657a7c76a1465e9b3039e972ef8c557a4cb422d18ce17a3cbc23155e8b2da8dd5798cb76375444b322813a1125de77798f7d17cc5f22fd9e617a1cc0e03083517a0cd662ef8c0e0ef8c5543ac2e243a5e7f31d84ba047841579ec4da30383be77a5e7706680be28d5e7306d857f0b8857d79bc11e12a841579acaea2795e670338349798c2ca0d784c20c55e5f04e8161796c2e23698585795c2e236b8585408d09a4085e532ef8cc1793ddde3de5e4b2f38dd5791cbc23755e43202804d78fc7a626f87c978ec2e200b8585112c4621125e372f09dc178cca6628d5e2f2f08c5978acd3a3165e27033834d74ec08674e5e2304c8199433cfc20a2d10243342870a282860135e1f2329dad786cbca76c5e174509105784cfaa3c98f6d783c49e1465e0b3268ac9781d1024385e033e885251fcc7b224187f13dac7a62ec89be1f34f373cd8f690bec2d62f282f977fc2d60be5dfb0318a3577dc7b21fc5df30338a3577bdde64375deb0308349779d1223ef5de30d0834600a8b6611342f30b582f143ac1b67634f333cc90e9777d11e3e342ef11682ed776c2d60228be20be5dd70b58bde01e82f93e5cd9a3774f273c98f95430cb4e3cc90c1774cc721045dcf3309dcb3208c862b24fa33e3911e3ee4f1f3e88f1e771cfba1475dc33698dd53e9d1223e95dbb0e99db9768c3a60b584ce76f82f62d48b567685dbf005801a0d28b661115dbb11982ef0b5807a0bb5db709d86d90bfc2d60bf5db30b5807a0bf5daf1ec808a2f887ed76ac2d62f282f1769d11e3e85da30d2802a1115d9f2858639766ca66765cafa2795d93440901d763cda61625d8b0b582ed761c2d60228be20bd5d834388f834408f8175fcc961115d7b32a9d773e8911e4364cd32ba8a622cc4ccb3328b563344f6f0b480a212a831906ad1423db41a7069802a06a5d73521949e25594b1543c68219686865435d6f3b58ef261c5d6b37394c5759c09a2fc8319758c92e0695d5f0528ac9756cda62f08dd140ec1462b24c6743f9039318cc662d48c61755cd7e1575d532c489aa2988a35665c3720d69995753cb1225b88ba2505d1f2c59d1d752cc9a1115d473238d21750ce7e39e8b8d74fdd0a0ad88a709f804d226c8a6283889974ec7b22768bda1fc5d370b58be20bf4c8f3248c8e2b25d3322f8aca323894d096ca760965d2f09b82720135d2b29d825d749d0a230ed12e41a4c3730e8b4230d48e322b88e1748cb1620088ba25a8941747c8022525d1b2008b1225d8941745ce763b15d1322e890934cce7636b858934bcc9611346d734c8b6634b426310f844609d8c9a3278ac9093c262285824d1b4c6d62b186d1743cbea31d8ce5742c20a09e82b5741c4f20d45d030a082a973fc5661815cfb29786623915cf751b94d229ec2c24de49ef26989ee29e89c973cc26a0aa57e373c866a19297e173cd59a191956504dc13604f8ac973bc1b61615ceb0b282e5) (ReplayFast.packedGroup 6 0x7d08ebd850cdf23915fbf3989fbd84fce761b6613b1378d2910ec43a1b761377d08ec184cc3826ed612f4098f8984aca7241261272f487ed848c81a28d504b2bc9ff1238cade238904a270611f3989005846cf2e445611728091493ffc6c63ff9139844cda2375610f1938e45842c80224f6107081825d840c0f2080825183fcd0a3af60fb22b900583dca1228c825183ccbe683bc07e1fa418b1fe9d0505fc17e062804d3acc0c23ac60eb2bf9d2e0a55d1325c9d1136cc57236c6063380a061839cbe277d60e307f82b1837ca3209750ab41690a9836c1fe09760d7080a04d834c0b60fe60cf28a894d832c67a391607b2d4a0797b8c7c22b79ee227160c77f489c9830c07e1fb60bf36b9ced82ec13205860b74518c3a27260b328c82a981dc97a81d4c6f31b9dbd82bcae20718dce2724c1f0cd8e1a30760ab01c8109829ce163b360a302b8109827ce763b0609b29581c679b609727f8e452a2ca8a3ab609304d8161823cb8e822c8be33d893d821cc6a2e58c2e32a909643260833968df23ab5eff7bf9f7e73e607f0a082b581ecb6a37448532149edf7b789c1323c066058802a0424937323893623160772008941247c7fa247607301c87e9083c21a0835d2774989c1412d04a41c606f3f79cfd79bcad279b5dd377482b141acade1f0906a27150332119032237606b082804d819cdf2818ce5a2c2605f2f687ed7e9dfa62704de722e893d376cde62d68dd9816caf22cc601773a9de614a5fff1fe88ae2475fe32e89ce97d3cad23bb9e6f3708b2a74989c9778d07e4195dd3059891d76fcf2a4215d6739a8b09758ce163b05d3f2f187ed74dc32618e5d333bb8dc273e5d0722b8919665c0861fb514301a8072278512f086912302e8a35447cca63a5420f083804d444cada7ff510f2c79d3d098c2de09851033809fe143fcb1674c50fb01e9d3543bc5da80550df25e9f4d0b9cbba0b950d70b79de142fc2ce79b50bb0db999542dc4e275850b30de9d65426c2d277450130b79dbd0c4c2ce0c44eb30b69d050c6c2ce0c643230b383210c5c2ce0c544170b48415103c2d2103441b0b48419104c2d2104441f0b4841d1f1c7a61f147cb1e987c91f3c7a61f349cf26989cd247cb0624749cb26989c9270c9a62704b2b2c08b292c2cb0a3ac42a72c382a53abcb0a3ab491b2c18919248cb062484fff4048ffd3f6d0123f6503f42c903d3cbd0b23cb412f42c812d3c8d1023c84f3f4408f3d420d122420501b44890193dfd1223df509744890dd412d0fe4124a034448a01411d1124434fd34448fd13d2d12e3d2502b44b90453f3d12e3f3500745090293fbd1423fb4fb74508fb51ffd0061ff509340190f9423d0064355027401902522dd09a22d4f5b4268f593d0d09a3d04b4f4478b4d422d11e43b500344790013d3d11e3d34b4f42d8b4d421d0be2d3508342e8b4d2a4d0922a4503f4258a9140ad08a2a44f4b4238a91280d0822804f2f4218a0122dd03e22d47ff40a87fd04bcf4a04b40133cb80113c8cf2200460572fc831f0b3831d814c1fe0aa5cfb37e9cf97b3cb1a7b3427f2c7827d7aec9aa7ae4f6b0178f697a1c2da7a15e7f0b49e7d77ac2da77a5d7f0b79d7d763c2e27635d4b0b79d49745cb1a7454d330b88d3134bc2de34b47e71ec87e536cc9b236c41bb26d81b90bdc2d60bd434f0b6834d0d4c2da0d4443f0b7843d2cecb122ce4b332c48b312cbcb122cb434b0b683490d1c2da0d143430b6834127ac9aa27a49e326a89e1231c7ba23147eb1ec87e91fbc7b21fb49432c589412cfcb122cf481b1ed8819113c2de11344430b78441111c2de11149472c5894524fcb1624f494b2c58949253cb162534ecf2c68ecd3afcb1a3af4ec72c68ec5162c2e2162458f0b8858d161c2e216145830b8858173bc2e273b42b32c782b10aacb1e0aa4ec32c68ec13b2cb1a3b2498329b89817cfce0a7cf444b0b7844979ec2da79e5da31149da1742cb1e742604f0139ef207e8251812caf22cdcb1229b8b35811caf22c48a6e2638b31810c26a08582b72c782b573ccb1e73c603f2a8829580ec02e07960370a082af2c782ad80cdf7e39160232c6a02180bc066041602b2da8c55809cada3968df27ff60230859cf17b3ce127b3601f28c8255806cb162008a35805c5ce1779ae1781c86a28d49832c48981407de06407504f44d90b2413601341d91357d6cb127d6503340c9045803c3066d8506b7b788453d8d06a27f912e3d8822d260caee2608b317ffca523bb9ffd802c65e37e8e45801c6323a660032bb896e2425fff44a8e9938fd10a38f503744490357fece4e441913f4508b0a44f8eb17fdce6a2c2872a3808eb1271c9a62715ff32c48b357fbcc265db4f2b004909a3ca5eaf2c69ead7d3c8027d3507742c90757facb1229c8b357f9c0c6068505345090517c4c2de7c45fe31cf9fd97adc9aa7ad5ebf2c69ebd7f7cb1e7af5fdb0c1860d7f5c97a747512b391863318c91297f4dfa63915fcf2c78216)) (q (ReplayFast.packedGroup 6 0x79c81be1908dfa3f59cfe5f48eee2b68a7e0af95795f4d82e5f48dc61bc9c0573fc64237e8dc22b889ca41e8fda8778eee7b99445555c72673f4fd737e8e4a3f595535a9965e41aceee2b68a7d3f5cdfa2b88dc287789ca3bb907a5988fda7b949cf44689ce3c1869a2bc9ff228e89ee1a3960a06f906a4d58dc64d686427b98fd641d936e82b930d41acaf22738f062cd911a3719ff228e8dda1a3960a79c81be190955241a95561bca19d555d442506cdfa07b8b0e371882a50e506b508941207b8b0e3719ff228e8b3a2548b362b8a0ae7b691325069fc220a89fa389942a41aa1b650755532c3911a37189ce3c1869a2bc9ff228e960a06f868e7bf955a55389a62b88e6209989ca4199006558a1e286d955622b95517bfd11a37189ce3c1869a2bc9ff228e960a06f86424cd93222b8a1c160dcdfa877580339c8ecd5f4d82e15997f9446c68e50b960a513856644651533438d0a068511b376868e5829e7253186f23739c0527bc9ce1a689ed3f2e1be7b949ef8729f45273d60a1a6868e2739e7206f864245489ee5314f5f7b9983d27bcdce86b49cf58281be1a3864227389ee3718ed686e94323b58af23b49ff228e8ae2272907a3f69ee651449ef58281be1a6868e190983637ca1de27b8f5e297955a3718fc93d7c64206f983637ca1de3968dc63918fca4419f0a2c28736855964529fcdc686949ef19081be37ca1de396960a1a6868e5f4957a4468dc609a9efe59749cf1a3960a1a681be1908e4a273826a29f8f5e27b8dfa60da1da446ce5a58291193d7c68e1a681be5828a7e392864260d8f5e55fcdc61bca025446cdc68744f5f37c8f5e7fd914a4119f6d3d7d11a87597f929fc64229f49cf2738a7f29f8ed63bb984129fca7e3b58eee6034a7f3928ed63bb98aa5768dc67b9a1be82b49cf2738f5e37e8a7d3d7cf5e371957d29fc9ce3928a7e60da0b61caa221273ce4a60d89ce6008ada2b8a23129fc1f61c9980229fa22a4528b0a60d622b3f99cfd273cdf227389ed087c1b2087603b005a039883c082873cbde0bf615709aa1cd570c01a00e81e527bd7da37c89ed55fca5237ea1f255f95c28929579570dff61ca914a8938fe653f81f686c557f88396ad446cdca5fe49cf1cd89cd3d7e20657097d655f982e5989842372a22a7bf4e4b29495c120ac9a620a906641e8c3a41f8f36442822e20b8e49273d64a59189ce59349ef5f597d25f689cf372a21120ac9a627b89ce20a822e3d78f3641f911a855482b20a883e41f9106392624f07c82be73f96ae3f9914a7fd624b0af965d7c3df0e2ca624707d81f254155c32918a5e57062432b789c988fc8822188a3588ecc0a3018a3588aca7e83162270af9539884cee287c5f570b482e5705dc168849f56702621316a85b26c45c176c89c16730513f44f8b29880cbd611c82fd87fcdf288f61f32b4a0c5752ca465a4cdca2b7a0c5582c69a01d81e606c9d0206d803a87fa1f209d81be1a386421b686d22aa8e56752879a5a4842258260b72b8a239271c7c227158938049ec1582d60a538937a6248ae2531589354e94c675aa0b650b560b624a2028899609883c2be57358932b8a2295a4c07607989b600e829206f8262057a20e6248ae22b9a2265a458932b88ae6624620f8848f0a536a22a880ca468838a46880a23f37e943188ee23637c8dfa5936237291a20188ad36e889d4ca508a22a4cd621387ea21260094ca50887424db5d4b150853675260b7292a0b67e45803884980288c8a52889623357098aa5fe96a688bce5a88acdc67bf622788882be88795cd888d6ae887cdc6886ce5a80c8b09885d55a0af9645600cdf237e9801884ca46884a20237c8dfa55a82be5936213291a206880620f3728df2831620b3919ecb7b28b2955acdf237e9569881cdf237e980d880cdc283161ff1a6a13e06da1c587ed3424de82be53461f739da13e3b08daa73b61f33b4869a09d879a150853601d81e600e81b687bc6da75286d187ac7c223861e7047848610361e325f8b397c4c4627c45c171689c15868c4221b755cb10c8b8d454cdda5728dce8684feb3fa9151877ca46876cdc2875cae283161d306f869a1908fca55e9efe597a1cf0aaa1cb082a1c701d81e53f2dee67fd9f0a3f2583787195ce60098363719cfa7b98fda44661c72918dc22b8a0c62728dfa7b697da44c9fc1870dee6272a1bf41d8fd586eced653261b72628b3986cc72a73f61af292a0ae41e8fda50b944e7b9c6f27b961ab2b1a03d868d5861bca1a1869d12a7f05f533809f5245261a3559a19f1599c05866cfa63ef6197200897a228619304086960819d2984fc27684f47db1f681e27ae61678598891863cf3232a618b3438ec544fd13e427618715c8de1860c142013617f065894d85ecc9613a844585dc59a1b1617304e844585bc972251616b02da02d859c07277d61631ee8ac9832cdc6832615f1538791856cd0e74561572098e49854cd0a24f614f3428ec9852ca320ad6147) (ReplayFast.packedGroup 6 0x21f87ed3abcdf23ab627b152852e3495ab31358445667c1da278598f2078c51662d98e0e183720e79989663d98e0e48366667598f6ac998d89dcc9685c62733428992365626f0d983726b1626b34e9e95899d446898d322897c2be4d6625b07a86a5895c4d632584416acc37a6ac62530f49d89893d83e1599809892e24a8939ada1739a49893c5ca1719a75892dbfa69b85de6b442f32f582f13accc123ac62472ba8a627fc4c073018e1d884cec63b28e127d06197313a195082ca2e08282128848941759cdf275962332b58b2988acb622e18dd5888cb5e2e08dd5885c18e884c1820136203264a1d7365892e36161d3020808a27861cb2db8b7a34a60bf0d48e123048ecd826cafa53b5f8786d9cf209a81e20849f860ab5f7f0ac8ac228b894d7d7e1b64009cf209a82ae07882127d75eb73758bda2785a6b2a88aa61b757cf3b58e5a3abce467df8ead573c8c201355bf2999eb556bca66228556b3c08799554c07601f89e1553c6de82f86d1229e1b60ac82ae08488a541edf7a3b250032be9cf286d826a28582120ab89e204c807e0134fdb01ea2013f5ce623a64f5f04c81a13cddf42345cec23458ec53cbcc2e273d08e3e2482309a8afe0a5474b39a913d178ca1628b889d07ac1ea1a685e23f68e4a5548f5e20889ce3768dca0719aa61ac86420af8ad22728c3a44295ae1d3835674c874a4008fba3bb9aae1e2852a69a41eb3f6955237288220718f5e1a685e23928ad22728c3a44289ce1a38dda74c8e4a3728ad207189ca41e8f3619082be30e81ea08b80d64428fd673c8a1628b8eee8268e522548c2221088a26a786f25f341eb07a81f273c8fd5208cf5e5548fda1a685e2392868e190882255a8ad23cb93222b48ed28744f2f3b4954e3cb8a7d55acf5e3f68eee1a3869a3d78fda1788e4a5548822372956a37e95bd55acad2190869a29f9321208c822273868e09d879a53b854214d8aa22bf9fb21b7813a11181622dd801e16148233d795522b48fda372869a1788e4a273868e19094ee2a89fb20b888223b48b2a42990463918dfa3cbd56a3c09561208ced22b48dca269931e37e8e464428c3a2708ed239191064459f0a208931e4c39f924cf8f024d148231ef895209d86de04e8b0273ca1b67c18a1607a8a2e0848b823cb804e2088066225932956fd5be5534ddf2dd8ddd56fcdda3bb86f273055af37ca211568c1f6556dff63faa1b1554cf5e2b68fda3bb8dc61a685e239289ce1a38642872a21637e8e4644191167c290ae2ca895255494ee2a78afe87594fe56b9f92256896257395be571955a56861d70af936d556c80285455538858dfa2b68eee39295520af9559872cada3bb826a73ca1b60ab8296084a1ca5108a7e37e9421556d55a55ea1d337e8a7d872c1327ec82e21618b82870c04e05593d13f6cfda53161b709e820a0aa5eff3b487993f6c9ce3f685e21a6868e09da1fa740a1ae53b82120ab9fb216181320b88b8201381564f74fdb273869a3738dda4d081c67bf944d3d7c5e21a6868e86d864260295d687e98a629281c64be92fe09a8dce82b907a3f68f5e740a1ae08482ae04c9782055804d86dc5e286d94bd84be12e1f161b71a385e2509a1b6071864237ea1de17893d686fced286ec5421e64fe309986f23988fe186dc69a178933986bc20a7404ea339186323a861a730b80e23d090d1867ce762888ec1855c92e266492322b892182dc5861b6606b2af8ec57d2dd0263cc21281a4fe315987263f8903d555ca4629695a1506cf0647a9ff22848a167d24e4f8468e4d47cced653751eb2a98aa282c8ec1446cd0e3614f732bba1b53a7ca6e2638b3d20ac1960ab45e31a3869a273911a1788e9e20a8dda3dc503f07d95553dcc5663728af253b86f23dc482b5f48af253b86423768a462698dfa372882a53c8b0e07d91ea39191064429f0a41f8c3a7e4958a3c18b3a2cd956e40f87fa25b957547acdca29189a63b48b36560956e878a1b655d903e1fe9de120acdca2918dfa07181f263ca1de20a8ed22cd941a595503f2b8a0ae270956e1f095713fec26e2318ac93a7c9ce5f48e9e4db4f730a59c0609b857d3a7d11a2738af253b868e0a5826e15f9442381c5661c986f26ff4c6f2b18ec1178d4c61a6868e273911a3738af219094ee5f485e2071a1ad180c57e09b8295178c9a689191f247a9586541856609987262c38ae23738e621bc86c63fd8ffa3fb8fd23f98f7240f91267b985e218086060a98e9e07281c237f8e0604880a22eb8c6d7bfc6f26a7511b1a3942e446868e5085cff2b98a7d5f4caf2582c26a0a5511b2738af244694ef09d8295446c9ce376868e504911a1a6868e4c7511b1bc8dca27b4fd7372963253b86f227bc1c66a749cf27389ee446960a1a6868e3928fd65f49cfe58c94ee5928ae23bba0ae8049fc173fc68e1a6960a44689ee3f597d239281be5098ad237289ca7b691322b48eee7f082be55357d388597f93f5c69a4468e4a27b8dda1a3960a))) (q (q (ReplayFast.packedGroup 6 0x916ca6a8fa556319e864e558474b1cd8749915d4ce914c2be4cf6313076a0d67b8d14209457db1c387025f6566b8c49ee259a644f1bd8dc63a6644b29b89767bb644707481e2013644318c8e9590fcc423129f41871cd0e1415c0f87182956e7ce761b05b7337e8df25f946c309da1a11afc6c26e79c0e1af9c611b0c6c26e386b66dc46c31b086ba700643b1ed89ae28d4ffb00e89b63fe64374c9a0ae5185fa72919fa590cc4de3b360d76678a6a817a3e9807ca168355c5b07e81b96f8ca128075bdb08080d1699da661d987566ef9bd226f9a61699dbe21dd9be669989be6f65be36a19c5626f9c696f7dbde1d987566ef9bc22359bc96f7dc5a1dd9bde6f888d66f65c5b7189c562359c5990be42e1dc877a6f5642f6ed877670d5bab6eaa42b1dc875e1de9bb96eae42a6ea8776706642b1d987566e9642720280d17b8c7027b8642322888962f19df5907cafa29aa3f1906c0ae905c06604364138279fca7cd640f29d825209581021a7640b50982c24d563ff8ff9e31901d36e0b094bd7e8ca467e8640329d999e076887209463ff29d999e076885e0945edf4518ff21b14f4b7fc8b322638f11394c9a62b78f49211ca5a2b987c237080ef7b7884503ac0ea00080ed390ce4227c8e518fecd1284263e337c8ae637186f67b1611f37e865a8f85fa77e98e517e0c266847503f37e9f8240f588f623981262c8dfa8fb5d3738582061a59d358fdc20203d82518fcd99e8fa8bda55487ed10dc43610881618fbca5a8f563eb0769d958f9c7061bba3e5377cb5637763e737c8ade3709ec58f8df7287763df29b89762cc63db1bd8dc644a63d72b987c27b063d329781c65a463cf2838b318abe2ae514871250449c72b789c58f2c21206c804d8abc6fa1c194317b8c6fa1c1964d79bd30e0b093395f3c3728ab565337c97cd22dca5279b47ff2909ee1173c712594423317382311ebc7ae22d47ab1ea87fd8f1cee68f163832b4a38185ac3ba85a626b300a269087c0b20875ab33259ab1894c06e8945557297955582bca4a82b50df2c690dd0b9c2ca0b9637f298a37d8f1ce6a1c18b098a7c692081a29d2c2cdf22c255cf252894620495cd8f0c54e8eacf021e45fd33848e0a7d09f263b15e3326a9e317b0cdc27f489c1246c95e1fe891924dc9aa2be81472b2814624d512b37c912a7b0481b02e885e2065c4f1ec8b822d78afa8ea5b1f3bd8eee4af5aeb6c79c4e17085d66ba5c4f70a9cb21729b056c7dc4e6c785ba72c506f373906e27263bf37391998eed1467ba8e95667cafa66760031ec87ba80063b72988aea27763b31ec8b822d78a622baa3a98ebc7b22e08b5e29aa3ab37589dd8e9ce822b263a32d78b7a331a39f0578cc16aec74273259b3349894d669c3d20bd598b46a82be45650bb66299b242e9aba0e099a58e6c52e1e463978a08475857c1ea857638f15287a1854ce168e35b2f6ef9a1e1219b81667ca6a6675acb1ee87b685459b366299b26b283626cb63930f59da98e3c20628d638b4a987c24ac63874b792d21f092ed8e0ca3e2ca637f2ba89e18ded3ce05c93b57d3ca527d362b30508c968ac63770af93158dcc7421cd973d8dbcbc2317636b0058d0700a81611fcc07e2f487f133ecd0633e8b8d8d9c2be4d16363514872650c635f62e8eda6315f1304e9f111b8c2e20b786e18aac0a28aa50b30b390b1635c0b604158cf63398d58d6c9ce30a635730383458d4cbca0f8806e0bd633b0f2a3398d3d08a431634b1c7870659663473e18f420375927038990b3d08f85638c9123d381792abc91252c4aab2ab8aaa86858cf63398e20e09909633c38663358fb304834d635d8fa63583926496343303834d8cfc0b602b84fd59dd6761f0966d8c2d37e1c0945159fe30a59f57cb1cd97c98cecc0e02d834d8cdcc7210558cf0e798cd75ddd7679f590f304834563dc0c20d058d3634990e635836263e58d3634835a0db98cd634d8d20e098f58cccc6a32a632f2449d0d8caced65ee632764099220d699158c8c06a043631f02d83498c6c0b60d063173038349646e3168c698f60e199198c6c3720d699098c5d8fa649836664356e33b68ed65c855ff8c595fe1ce96e18c5c7461cf95e98c4c71e1c4870658c56531d0872a594630f026a2e58c2c726608630730483498c0cfbe14762ff026831d8becc7610562f72fa8c2d8bcc0a2131a2e58bbc54a3c362eb08a80dd8b9cbf60c662e30508d2d8b7d7025be895a5bd62db0388f3e3f062d730ba2d34238f9d8b3c0ae06762cb4d2a2c74e982be4c462c33049de908cc5be1719b0d087c23208762bf0149ce98aec0ce03089418addd8232a619b31d848a147a19a10562af028a2ad8acc4ee11162af2fca2ab124851e3e883198a9cb422d28ca98a8c0e24098f4569be2a269b85d26b462a316985a2693629f29c82558a6ca323b0629731f8cc18a4cd02203893d819ced6819628f293895e2ca628b2938ada2ca6287030a0bd8a0c13a113627f01c8bc6) (ReplayFast.packedGroup 6 0x6035d9f76787361d19799767d8421cb97bd5d7cdf28874b031bc975d0a7c29e4dc8b020a780127679aa9843cafa766a46583fcbce3745d9f4ce866209d85ee2329d9e3c0a09e28695a62bea25a3768dc67145d9f88b866237ea3d282698a96aacfe28994b030a780126aa8b02592569f2be8ac92c0d50219e8b0259898a25ae8df28f4a09a5a9568715287992c0c67a2978ae637186f27f08a7e44a912644d8dea27e96ba41490763c0a0ae3b296a63358d0a2c0969e5a189567415aab0a7933a0a780125098ae66aa9d9e7e9e2667addd665355d9f6aa94d68268df252f9d9719ea3d1710c42213e5b7b2be9b1b7ad9d956aacf02385a1aa3b057f70a89a452c0ca667669eba1f59c4e2c0564f3098ade1f09fa51aecf02385a3aa7108eca70d854a8959b7a1ae975d58ec8aa22b90de5fd52f7064804d0a7c0120a792f64c3963a294964642990463719cf958ec66237e8a522b58a7e371963a89852f70a780120af8dfa2948dc63f8864e4c88e4644192f67c29f924d1564788c89624d8563b1988a5273e911642ba232254895a4da94ee2a79562842937e335965158cca9e2b082954bdca523c09d1634292f688c895a4cc52f737e90a64118e4680286428f0a2c50a7d2f60a7930d574c40601995d10a7d2f6004829e58c8a522b5867a371963a4d8937e2588df2882563b2b588ca3c08e163b08eca3958d0a26493622588b2a7369aaa428a1127ba8bde3a685d26c656332948ad6232963a19e8dc625888ce2ca964642890a626a8afa7ba90467f08e4658c8df209d95a6593564311d81614bdc0120a782be2948ad64ca89622ca90a27ba9fc2898a09a4bd55d357484054bdd32a4cd88cf2948ad64bd429f0a7930e0a796427679d9a7ae87b21f588ce83f4b032c08dd583fca522b58dd62c0867a4df8df2834ca7e8985d9f7678dda3c08dc66ab81c64db5d9f19e937e4db8df28f4564319ea0d27669eba82687d658c8db62948ad629f9fbe8448dea37c913659390ae767a2322569641834c67a89696460718dca3769a817b2c20e8065d673719d65234c8d2451a065767cf0283f429f2b592660a79d9a7ae87b21f588ce36d8dd62c0a2628d99d6791c9fbd2c0ce0e2e18b6a3c0a135233c27691a429f49982be2948ad62c0829e371a2624cd9fbe0998e62269912644d900642b907688c88ce270429f2948b026288dc68d994ee4cd8a9e69a829e88c89522569332842820a335a276594854a190878d0a7ce5a42790a27c288d20a7a065628cf027ab58130b78475601ccb22e357ef2849d9d574e0d204255c789c8d85569cb1a3c08e767459d5e2b28cf234288c5558caa23c08ec61e69a6a343854a89d52f31cd9d65499c2be4c7430b14f8799082c97a8fe40130049f8a0049f6a082830a57498066218a5e1988dfa499a3d262881e24bc52677da980637e8ae68f598a28268a7e60e430b0c29f6a3718dfa2949562391911642ba45e88c430b569830a7da97fe078926549acdf260452677da926a4999ab1569cdc60c295a62948ad65828afa571988273e89627b255a77daa3ca5ff430b2948ad60c292f73729d250c2df6a0c28dfa84395a50c2c9ba2948ad63708309082c20a57497ee62887da8f292f34bc92f66ac63cb2be96095fbdf6a5fb9805843c6628f4420b37182096acc26a8f29cf1082ca527da820a6ac9562582a10e37e8e464428fce7da956209a807606f91b246e9ee65129d028f2c2ae04ca3c9843df6a50a5ab32be94c15fbc66237ea3d1082ca527da820a06f956287c8dfa50a420b7da95622948ad609a942a37e8e4644590ae88c82962568a9e2548a527da933e50a91b246e94b21988dfa200a10a7b08cd61ef96525379f46285820a01988955a4c1662534013004946946dca128274013915937653380121a49fb63718dda2b991b63c39c5229497ee86486764ea51b729480123718692385820618e86367ed8ae61e391b60738d323b3a43230496925fbd4c274994855a4c2068649d2a03d834946dce160818692093825629da481004c8ca00491b660198be8818742193a21e29191ae62851b729487a946bc1da92147ab537a1fe50a830f1d0864e887401300494cd0c2d7fe74997ed004ca5200481be076942a5308dfa193969104bcdfa84340132948b0e2b988ca9218dc650a91ae46d94c29188dfa07d864e26996927499ec209d8e7684f9fa207081ca1b7856244191161029ab23f7907e42b869a182860688c93aa0c2830e0a8829e25688ce1ea812e00464876678afa29aa3ea8eb9f0201f8bda8358dd68fd8b8674b5ab304e9be26ac878d920c0661e3863a91fc3ba394c0b604348d37ba8c3a2b98a4637089c22348e51749c9621f09d262ca6457915937591ecbde37564771b4861213e55471d1954591cd1261cd9f0a8195d5f2c68e7675786dd234c8d23a5646f1169db16acdf361159ab191ae11237585721b6646776b89e9918d42a512903f193903d568d42a51295a2537645f2589485)) (q (ReplayFast.packedGroup 6 0x22a0e58f0c1be53b63bb1fa87e676b80722f184058e3cd423af4a932808a917fecdf239a87367fe63630209dfd88bc88a318587f06d858927acafa27a9d9a61fa0c17a8c81228d5cdf2979ea273760d33678dd62d48e1d80ec3420d180ca7ac5e63301a23d792ca6279aa05e8df5d6321c91421fb5d3f2f6a0c1737ca5e07b822d690c14a1135a172029e31610dcca0a89a415e5c7461d0979546dd1b61cd872660351b761087425f54c873c191b67fc486f3218bd22b28e7e330430f21b9d3d0a7c29e0c35a1314d878d5fdca467eb57eb09d978f39d86dd5d8cf0e1e555df0a38ac9570dc3e0a89a11321cbd23218cc142dc5421e84e57150878d1f2c0622ee87ca215d0223e182e51eacb66330429f37188561ea874e0a6829e5fa8e561908af206f95c25778b3a7fc8a125e3879a3b29cce42d97f5577c8561ea874e0a6829e395864206f8f065e355471249385395c74e0a6829e2bc8f0a1eaa1e25fa8dc60a695c280e819e69182a273348571d3829a0a7a47239587aa1d3829a0a788562bc827670381b6798551b14b878d395c74e0a6829e2159e4a23acf0a8e348571d3829a0a7a4721ea807607987aa215807606d9761215d7ea1d3829a0a78af23c2a1e22ce87a214f8d6e35e9a162158e3272a8e9273748570a681a68de9a451ead7ea1d3829a0a7a246334a3b63c18f0a546878a2159e4a09d933e2548dc629786421ef87aa1a39dda88b8ca611888ea39586dd215c74e0a6829e8918f0a54d874e0a6829e33497ea8ed8a62546a2463c18f0a834827619081e226a8b1206f88ca79786d25538616186868e28d8856371a465546c74e0a6829e5faa2463c28f0675895461e3854254655478d895de371878e70f852e55157eb5fa8dd9798c78e11586d15e3d4de37ca1de530576323288d279786d1234cb0e8ee978e5d882662345a170a681a68de9a155fac8ca1d3829a0a7a2463c18f0a5faa3c21e2a3d209d9e624cf864229787aa91a8bde88bc476108a22d1eaca5e1ea5e631d3829a0a7a3c28f48276891878a3c281e226a88ca8839e628448bc20589e5e00a86d255386121a3810642e93a9919c1ee297978e37c8e464458f665db9382036822d8f4c74e0a6829e8918f0a3c19e49798caf22c4a0912d5cb5679863c31d3829a0a7a2463c28f06758933e8d8c67a1e38a5e14ba22f537a22e5015e4b537a25651257eb5fa9e49758c74e0a6829e8918f0a4f6551b19e86765465b238d887361d09411560c0ae0414e973969b210c3c30e3a5a3c22bc82962b181ea19094ee1a995825bacf0675855835ba8ae656094de37ca2568f498318f0e3c20c38af253b96ea1e3a46691ccf061e548d31cd88d1919cae63719582834846619ea465234d78e2349775919da82915dc321749aed49acdfa49a643337ca3d58f2da6a53b63c33a58dd9887c066413c4567974e970c38a6279aa37e2f68cd28918f06713a09a2c48afa26a88ca0a59552830885688748eb2b988ea4138e958eece623969845887cbda5ba8dd62e18d9e74b8a3608695a1560d58275995dd834d78e89597610c3c74e0a6830d7e0ce163b25b238eea0656abc46e3324a0b2828ac96aacfe2509587f2f38bd227a57eb2d68b7633056eb1d3829a0a78f0a8918af23768dc66ab829673082725a18dda232816201e85d26c856472c39f8158eca46296987d569cfe25ba512b3718ae62c397d688797fa0998e627f089a6291912644d900641d963a27087c25fa45eb5e1912a89586765ba429f004829e0c385ea4dc54e720288a117ac5ea569964609d85ee2949aaa542864e5d7873e55394ea10894e5591d5a65918a52198827617b975e1cf954e4d484224d3564717b9aaa4df55a72948ad656994f237e864e29f55a737e8ad683445eb4c395a68f0935637c8276294867a371a3d25948e46335911645791624db934e42b81e2152a232591814e1e3895a911820e17a93698f0d37e6289aa9569cad65698df2834ca5219ea0d1569d37e55a854a4d345eb2c5881278c897a842861a2af86d90c3c0120a785ea0c395a58b1c95a88c430f8b18a5237e85ee6aa830e8d962c73f8a26187dc1aa0a95aab3c0a1f5569c5ea00495a60a742ff2f582fd569d33a06f88ca6aa8dc656962733c0a159569c27637e86628779cfa4419f0a52f9f9226a8afa56994d517ac5ea499801217a82be8b180128f0a2728f263fb9108e4589cc6422948dc65d796521d18cd64c5931a152a2718f2c0124c5854a1e363c3628a3658b1c2be8b1a36655a854a4c562c7895a26110bc42e1b745eb17a9339895cae675945eb0a7801217aa2566289425895c0120a785ea89594d6509853e297867a371965233593d61e3a273108a475895d4d6297867a5d78746500622f1d1975d7e9cbde77f46bb610982e8199ed27eb45eb06f9fa62b9867a1aea266371867a07b8a5e7f086f244d91323d98fd2411822e17a8e4250983921a393a51aecf021ae9c361bc97d57e9cae67e9621f5f59d66) (ReplayFast.packedGroup 6 0x3f7860e0c194026e793d54ccc0fe17a93a604d933249a8e1652f8dc25198dda87194467aba4123c69f368599401871cdc22698ae67cb912659194ce22a88ae43794ad17ac13652f8dc229189a62b988e24cc8a7603f94662c38102864942637e865a07d8e467b091061ef907e1fd889e31394cd096cdfa1a086ee7cb912644c913a3f79046403860e39083721e1413703f946609693a61a088e24cc8a768fa999e2f681da49a88ca3759dda36981361a785e904dc1da2c68135096c8e24cc81da096942603f810229da3ea6678bda1f68afa26a91aa468926a2c68fe2844944609da40e807caca04fa01d1f9cbd21f9533352080fe51988e24cc93a61a0a1c652f8dc259353335208a5a03f946649a88e288794be8929332509624b52f8dc274d86965008dda1c5866e70f621f238a1c7232a41d859c7161448d5a6f9615b37e8ea1843c7c2720425b08181021a582595ffcae67cb526b5ffa0c653548e303f88e249a4b2f29b89762cb60b73448945763ddae76387ed757ce76757a0971b7988f32788c5238c8e25b6a0464cf533337e865a8f5532b411a095238c8e25b6933d238d6da843988e55593364ca93321f08dc225588e1623d88e82d610f2bc99ea82de0b65b69346831c71e8f860b75b693257f2cefe8565fbf6e984566dd5ecb2989e697aeca6e20089762255e431ed9e415b6c2ba5b65d8f2f484755b6d6da7639eb72bc99b251a5d8f76396d962ccdf27db56db5b698b25b68dda37188ca515946a5188efe1f0a0ee735588f3bfa2455b6c67a6238a5e5b693c17a2ca625549e495b6c8ca4609472461945651a8ae6371975e3968df259487421d1a3d68fe8cd650593ee5188ca610885321b0847613e814e5b6833a9115d8f29b8af23d25d673bf9ead733c9762008a6e859a4496c5cbd22ef88916aec3ea1ab588f0ae988d6a9ce160455a6f053820d691cefe04559eb3bfa1e1608c32614ea1c5606ce163af5817606982290c981566ccefe7dd588f2b9988e50d9fc244d907662ca43565bc1c641b58b389198ab3bf9469623cae650d9d6651c588337e865a39158332ef8c51603cec27f28ecd5ffc0fe519571b41690715bbca1671356db8438bde84443335919125086c02e0cc821a763863d568cb527a2526b03f946646bc29a0ae9e6d04dca667ae9d9a1f59c4e2d58dd68448b8636787da04d827274b8fff0839a1504dc7da2998afa26a8aca04d9eca23145eb69b9ae26fd85ae69f429f3ff9fbd03fc29e17aa12a3c28f062bc8a722c4829a232980e03f86421a691ae568827653b954e06f81ce075823608f82de04e8e56813926a8f78436069a42680e89b22ada0b549ad26a6238c623768dc675296da62097fe3099ab9568d80e84a8f0a3c195a15b6d6da5c6864e87740ff23280fe2bc94ee0758276603878e413954d234deb20d347ab2d78b6e315459b2d487a903fe12a3c18f0a23480fe60381da06f926a5bb40ff234980e2bc8a722cca12a3c28f060a6825609381fa080857e60ca3de21c80fe6679f1609c819e46e9d2e0b58dda49a859a5bb58332348a720958202905824d395cb6e2e08e1e90e48d3232a3d284a8f0a3c18e56234582f2e08b7a1eea3a5570cb5e2db8c51230c7ba2309ef1166d82e8928dca16695c1603e12a3c28f062bc8a722cc8b1223286920819fb68a7825e37681d660382761e39aae41386d21b782e22ad8abe39f983262aa3de03d886628d8e1a18a9d4662c904e14ba0ba14258b384a8f0a155814e46e9ef162ae41a8c88996920802a02e8e1a058a27a25358331a4878e41386d20b882761b79fb6081a19215083d20fba0ee92081622f98e1a0109d41603e29e07386927ed820629c825e84a8f0a3c1980e5cb858a02d88d20b6814e14b9ef22db83495cbc6921e356ef60b9d4a19d972e89596ed60bd8b28959831603ca728a781ce0818692097878e0ee85895e5cb6e1ed8b7a1ee99b15e1cb622dc8c5517ac5ea1d380115dcca4683145eb17aa4663768dc60a688ca1e69cce152853e0a89a4604c819a5c5c01605851b72538d56250512b04c8b0117ac74e004912a09da4660a785ea3718dda1e286921a686423c0a20646d81be091823e553a1de62a97fa5c587425dc996a65b9be667a84220dba03a6d951b73c0912a919829e17a8dc6376869253ba3ca2a893d61b0845a46d9c6a6a985d26c551b75e5980e1ce97bd44ac74e0048ae63c09eb651145eb1d385ea00446bb119a25117ae4660a786ba17a4b0302b81991aecf02232878e153854a1ae81be5e18df25dc938219d9d491aec78e093a21e8f245eb9198dda1e3854a2c08dc62b9829e3c0912a1ae85ea06f9786396a25660b8a4641b45eb0818ae60958a3a17a46bb0a782063718ae646da19206f81ce58e858a0c99d9e1ae9d665e1458b18e862e383858946dc2066f8824e18e83ae0c99d9e70f9aa61719b1544acdc644a91b61939c3d919c29e23291ad8f4c1da667869a093810201ca0d542dc1ea42d60e7)))) (q (q (q (ReplayFast.packedGroup 6 0x9119d99469c2e20b786d1467cbc6315484b1fe89562125087030834d401c1f61ce9fd92f3cbd22f389dd3fbcdc604b4e4f297866237e8e4d3d2c7465e7492325681722484e5f2d98cc5390e0667b4816937dcae265b4def35d8f19319cdf23969ec239188d68fe4af702b804d2a3c8fa83b49ff3709f2d25bca768fd804d23ccb5e01347e3385980d1f7caee2628b311f4c1be87747af03081991b2c7c24cc8189183d9ea342856b25f8a9e2a8893e28a8ebd0c9d576255956d062c956062425f0c981cb385863906ac2767c0416f06f816b2b897f5048c1aa05b825e0a682c2048816a2918a5a901949a52087d266741230b0812205b94d506ad1ae05bc1221d3816e2bb81ca29c9fea06a8b31072c74e0728982555816a0ae9345072ccd289181ab2628f1105bc122097874e2bc816e29c8f4a5299476296816905bc2ba4cb416b19b871e5d7412319b82c20978b0e0a68dc61bd812205b87ae1b2a40a901949a46791a637e870e07d89a62918ae22bfa1de7e89ec23a881ca070910644287be3298baa06a8fde41f9eea744860e1818bfe02aa44e52b856a2a38e5e0a9816a76f47af05b86f6371874e3c6881a1b2c16e04882ba0b08b1a097829a26a949a2bd9e6e902999e9168fe21f7944684488f105bc122371866e1d3816e3bfa2463769c5284a86a105bc122371825e5a4816e1eb87e21b247af29c89fe2608aee2cc896e19b8b0e50a948652c87ae53049ff2bc8276525a11e50747af37e81f629687fa269a11a7e8416f5a48122371816e1eb87e32608c651ebc25e1b2d41e3f8943d05bcaea07694ed048c6f6371866e0b0825e2c3829a593971a1f88dda605a406511919e46989a62918ae209987023988a7e7f0906e27f8df637b912644d913207281c206a8fee401907641182a61b2812231e89c23908b9e76f908605b87ad605ce161d3829a9049f36342940206994ae1c597cb05c9a395c6d64e1bd8dc61d38f1a1f8881b3769cc11f8c25e593971a3858b1a26a91ae0818a6a28d9fb6076999e8ff881a1a582521f89fa95c6c2c2526564f59388e25f2971a376964e2bb89825a48a722cc896e605871619b94c251294b22918ae2099817229f9fc227fa1f644958173719406521944a74d870231893aa3099cc95f2d71a376964e2bb8dc619b8b1a1d3829a75997ca29c82062cc896e605847a1c581a670f996a68e8696799855e6d984926f9581739d94061b093d95f2dd665a4571b5938e163348a62262896e5a48206754881b91681da66795a220682515a4c2ba4cf564f0ae825e5278efe84a932d4cad87a30997114abcaee25ba3ce37948f309d8aca23c999d3ffc7da3ffa4454aad0923e2529f2b68e47294a209245cd0e82948e33bf8f711f5c9f64ca425f0b087d504dcd0a09640ff238813603f81da2328af27a28a7207688ca6678af22cc9e6a2f69d621ec89aa1f68a7209482022bc8b1239140ff1f580fe09794611f5c1362bc88e229c88ca1f5a3f22454c675218a5a91847d731988e204d8a722bc8b322c4810224589aa1f6999e0769e6a900a3ae1f5a102391e1123758b8674ba01d319cc6623880fe232869e391891641cd99e83581da01c824d391c0fe319869e238813629c8af22cc891666781da21c824d319c8ca04d8af22388a720818c668c48915319c8e204d8a722bc8b32081a402245c91609794c1245e0c6238813684a8a722bc8b322638efe09788ca8fc94c90ccc7425f2425f0cc88e204da12a03f8f1203f964e0cc825e6dc88e204d8a722bc8b327578e45097c8e204d833284a80fe3c488e204d820629c9692190825e035825607581be5938ade29189ba2bc8b32254a12a03f898e25f8d563768dc62729072319891603c929e1f0884a1fe92aa4ab97194a7d29e4a8971b7bc814e4f0491726e88ca1fa80d6291810e02b971a1f09a3e734884a245945d5c6c6765bc56935c68df2238964e0cc813629c8af22cca12a03f8f12391cade29189ba2bc898e3718e464428a7e5a498155c6d64e0cc80fe51c53335c69331593c66e372964e0cc9c4680261671f09331802ca468028df21c7a219802ca4687fa3d65235c470cc81362bc88e229c80fe3d2564f0cc88e204da12a03f8f120cc8ade29189ba238813629c8af22cca12a2638d7e376a00a8f58df237187c226e88ca59393b21a5a3ba711600b8f6948d757c64e505433303f8136238a12a62a8dca04d88e22bca12a3bf8332291a46250a82768474333372866e0cc88e204d820684a8efe2918a722bc8b32254948659387c28f5933227e9072319884a035825e1a593a90ccc8e204da12a2bc8efe2b789a68f794b21bd88ae757944a0cc97fd757c136238a12a3bf94b226e8dda0a693da6e781a6501817268c569309d8a4630e9f7289053332918ade270526b7578ac922ac45a79745eb06a81f6099872659182a622a9691096ce167cd413703f946649a8ae604d94be2918dc217a93a61a093325098dfa1c381f6802825a4419446) (ReplayFast.packedGroup 6 0x531933619e94aa4ff8dda3719c3e0af874652f9fc653254ab04894aa51853a304894621a493a252ad51a4f453a3048946228093fe4e894ca62894c14e8cf7604894621a48a021e394c63718dda7f7936e3a987463c39c3e15386764e84f770488f7651854430efa315453cf0a3a74a973c28f71280ca0251094c62a5936e4538ed23768dc63b594ca5309f826a98d0a4ff94aa069872e5f2514f5318a964db8a02510914e77494ca4bc91467ba9f3d774c12251894c645382be4cd8692099863637685621bc8ada371829e1cb93fe74d93a219d9c523c094c1453d4c652f914e4cd867a2979dd253287365d75dd3531933619e81225188f065ba8dda2a88dc671481ea2cd9e06802514f52f8122518a12a3ddcf0a5304a977da8a032808a967e2936d2a5d4222a59441280d4422808f764db505f0af94bd3ddd4222a5cfe25314a03508933607c864a510856628094ca1ca8e021818fe64529ff63b594c5280d44250893360489462192941a90c94bd238c5667b79ff5048c8e29018a0223894be3bd82c64cd81fe7da9d020489441280ca024db88e252f826a7c7a4365109ebe90048e3238936e280c5a653142a72c390564178a023dd82a5238d4c25319f6a508865a811947e2968ef22a588e253287125d748e3811947e2bc8efe23899ea4128b3a52594aa28589521fe88ae7744a975318ef2811947e2969f6a5088dfa4159046732492b29c82162c48e167c78a96838827e2ae8b3228d892a7f9505b0f2810d048d422531a4361be874e532a0624538122416936e86c933607fa12a90282b23c48952262897e059a04652594aa7ff947d86cd4221be94c6818914a3f981f286c643750894be191a433531a40f37e90690a7ce620a7640b29ca05903dc20203d9d29900c2c64cd60fb256a23283e909d8ebc51a3f08f268bc5e1378490bd789c4e63039de9781d3364e880da51f5b1f23588361f158bf29c8b3d259c91225940cb285861e0324eeb62f8ee9106cc721065adb2239e05032de260d380ca28d52ff3599e954addb1e4ad8ef24bf57ab21fa3ad5e8d7aa5ee8ef25e857ab3bd8eee5ea5a7724493f916dcbf60d6a2a9169cef204845a316985d290085d61689a75169e40a1699b0e16d9ad5169c5a61769ad9902da4a69485aa69564031749a7216c9a9d174c5de17485ae70163ff3bb8ed653563fb00a801a0415a8b8fe805a0189a898feda520179af98fdc6228ce63f356080ae7e2819d8fac24a22381118f6c882318590b015990a03863d70479e7e05e8f5a3eb63d33e78fb28f3c31a00384158f2c216829a3bb2b182b5851cd0a7dea1458ebcbc631763ab3c2a1e18e9c0ae3d75d63916999e2f681da2be8a6a0939d623345e6f4c582ba4d35adf4f082c64f55a7b79b9325696e3a669e9a5a1699add69ec5d21689a798e9db126a885ae702638f679883e72163230108026058631322f894d631c02e00e81a13bad86e62e8eea63158bf62f98723b8986162fcee63be98bd5caceee5ca5fdb1bc9fd9896ceda5b05ddb3bba259642d90a0b958cf80e834630398cd227ddda77f8bca227627b050844d896cdc64a7440710183fa02d8351895ceee3b598bd23cc2d623c9dfd892c06e0be5ee3050843d077ca6a0779ee1890cda6160621f2e58bf22108c2d882cb9e42ca14b1f19bfb4068f91051c146852427b04c81060138b0209e9c596bbdaee6b69c0616e9bf96bbdaee6c3859670c5aef16485a26bb61f72c7826a7a261f33c1a245871c6927ed618b2bc9f8585bc26a82e82b5858c93e2518812066614f02884920c6467319c867654e612309a82ad847deb28484443326844183ecb062b5a0f9846c9aa26c8de1401cdfa19790057e1c26a86b94ee7e19c0d2a1deae385844e3268ebd0a9ca860a95a8339d8ebd69fc83e1f1445f047840d0bfc45e0bf5a4f69f9a821759a4d840cdce41bd06e27c9ec541aca5241a60f7372a0c5837c276054815e87b58773bd987559ae25a1a8564f593966936cce0e36c563b2949639271ca4227160cf29da3f5690cc9e69060c7291a1f1214ca422146033385a1357c1d1a67c1601f8338ec9802c11267b5fdb2b68a3e41b5fd326d89b216158773b698757ebcf028625efb00d80421ed819a2505cd32949cd10cfc33e7be5f2f3119f2d7eac07a22a5f6f285863d7d9c7468195f3f2b69fc17cbcc3e2e35e8b26ba161711cd0a7115e6b35aa38d799cd0a3c65dbf22e894504bcdca04b5cd32b49fad732c66e7db48933138891711c8ba85b5b7b06f9b794bdc54a8ea48f724088f624f418706192f56dce2a21f1433f0cf85056d9d01a4325a3b22e896a842596f2e39d427d9587b385a14d605c1da093580f7cf9f2540dca12837484b415903621257f77f48ec11b8c2761b857db19e8676544579f1478fa20c449e74248f9d278c9e281789e55c3c0fe5c3571b0209d89425d09643c569383d8ecd40fca46372903d593c71e5f6559f03f959d555cdf280ca3c54ccc36e8c351af)) (q (ReplayFast.packedGroup 6 0x77843374f68d0a67a4087021a072093425f4f7978a3b4904a1ff85ea15a978a1cb8a122858a7254d86621a2942a4e096ea097863a39c833634a47ff17a978a506856a5838e2e38d8ed2891a1ce1cb8d1e1ff942a38596ea2a89ff22ce8556285892e18e83be37698411ffd78a15a8ed2198a12a54d45eb5e2941a15a960e38e8e2e38d8ed28919776269872e7459f8250a866219795364e09fea62f8aa22b38aee2548ebe28c8a2a6f890365f281be035976e26589ca1ff906617a975915ae1ce5e28ed215393828918e9e2a593de38d8e2e197997e7e0856a5d397425d1a1d25d2597f873854e4e093de197978a3b48d5e2ce997e4ee59eb5e28ed215ac56a67a61d32b980ed873c72e3b4879d847e1d28735df377ca11d03bca421f089561fe80ed85bd3ca25893c582cc88a26860338dd934d760dd820b95fef382858169fc05669f5f2b7e08cfe80c4fcb37381c682b864a3f25c4b46699a131bcd0e0458c6e3b15b376ca9a0212a9b6d61ec30661e4abb26d89aa2ae9c0d681c06a079408702187e91cbe43a1cb93d531bcac682c42af0ac82ae28c8c6d61ec7226cd585f25ea1095dfcbc237496072da8c5d1cbced21cb977e84a86a52cdc26a85b892b01d82951cbd3de24a93c21cb93b64f68ed661793e11cbc92a4f086924c593de1cb978a24a93c25df8ed27da96065e48e165ba8eca2a893ce34293828918b3a7fc8b36376892e8f69fee5189841581ced25818ed6583987a585597f2a896e91cbd78a24a93c24f79f6a1cb81724d3472f243847a1a4977e3b481a668197925ba8aa24d393824f693be7dd872e04493c6036997d681ced27ab97933b593e15e2e43a4f5492b90c977e4e08ed25e297926a993b6144874e7e08d0a24a9f2a1c581a6154a37a681492b6a9874e24a86ad5e4cede5e4577f5df868e5e0d3c23bc93dd5dfd782712977d5e4cef25e45f2b3bc96115e2cef25e25eff1be9f295e0d77e3b4a24659a577f90e97823bc93c25df854e7bf643b3bb93dd79ade6a2ce64372bc8b3990ccef63bc9781901e24607a64032ef8d3a33163cf85881a55e9d7a63bd97b50c3c8fa0c3638b2f1a0c138cce3221083a230d62ff137a3058b5ca3618888d188dcbf230ba2d23db621b4228ce587aca6a27761c335f8f1986cc37a86c4f47019813290684e28fc9a3a05840e777790d23d1a2fe30c866203961b32fc883e2eaa2d642c5e3f0179e3d08ec0b208e8105854c4de0d2606f21c9fe60425d9b0ef9f611fbc07e1fb9d9a77d606b84a89a1807cbf269359a701b99a5802c0728495fff6d98c357f9e0d61fa5fc713687ad7b7ca6604449c77b789c57e6d8f228d5ecf7b38c5d072c69207253d32be81da58251131bb8e6237e865a4f4911164bcb1e7da8e5564acdc237ca2192a2d92a6478e9264b427b02b806609e491b8a38cda42790527c28a8a2465edf41990520625dd33b4a245770e06a8074c932968dc287a48c732488c575ae2463769c5174ae12a1f58f11737e1f23c1966a1e7482f09a882d712ced284a46d724b86d570fcbde77086d118bc2e20b6862d69fcb9e69f578f0a0978d6b5cbf631d84ae8f35ad37779da63db8b4a42f5a4f0c6a2d230a593772f9b9a12b9b6164cc1963b38abe2b1894e28b82b562bc66e37c8ee688d58ab2b88dc27e7585f3c09aa5614d4e23b694d136bdfd273b8dae2b257cb0409d295a1c0c21398341531ceee61b403f372867a5dc403300c803e068523731c9e11449cdfa1f44ff7531946d1f5c7d684a8f0662a4a8316993551f5df8a48d46c73988dc61bd866e1598dfa1b18a829138a7e44989f681b46c737e86c67e687d63fd523784a8efe53251fb48d85a647e54cb53685a64dd54c74d794c303f945952fcdc637396a952ae38a4a854972c6a15151fd85e1f09851397cb5239754633719d69508cdc6373985d4f4cdc64f453ff0b682de13f53d336da45a75a53a33718dce62b536f70d9b120d79b614cdc0fe5ec519b0e283766ad50ef69390ee91545d71759ad116ac5aa6bb459f466859e1729ad5466dae216c9bf5465c23243b9c3110bc04e0a1842d34cce1618d8d323b048531f08851417ccf6842493b24e81a53d9c23e3d94f77014a2fe7939ce93d9c06a0f99581280c496339482f2bc87f70a5822f01d9ab1048c22e048946253096864f4422f08b8f7652f422f1fd94c629493a250881225188a0208b9fde4db8ed25308f0253287425d747f753193a2193942108bd4c64e8942204894624cd866208b966a3768dc6712878e35d94c108bd05e53193a2508933619881f22978dfa3b48a02308966a3768dc6832993664c9106445907e3d987f609d822e035882e51f8f7652f82be4a7936e25482aa28588a1417ca02466919609d905e4dba12286b82aa04c8212870505f28081be4cd94ee2bc905d4e8ca0204894624ff9ed64db81ea53193a24cd867a3b482be52f9fc62bc80fe53294ee5258df237181be2609e0673753ff4e881225189f6a4db8a02) (ReplayFast.packedGroup 6 0x6ab592f04c892e030992d69dcd5e85540cb28c80c964cc4ba8f546c73bc86c564ac4a269d58bf015a2094cacae24ca52630189261072c206072588f2ea9b1d61eceee7cf582f193a40d2b5cad662f528f2ee928d5f6cc7e900505f22f905d5e5c3f28fa4bb32ec9e3d5d3ced682052d71ee92d55b8d79604555af01b974d11cc4668e442f311c82f1052c14a62355636b281154ffe002045433f4ff833d4caca467b05303297a0c94b8cef27324e973b58e954b7cef2913412f291812d4b5defa045529f19b97d90ccc71e0cc528f01887cd36cce7a36c527f1da9e0d49dcafe2be9df5498cbba84b82e5495c0b68bf524b29c8f19488c07e1fc890656ba12513cc4f28b0520b2eb9ce9481c486047a33547dc95a52c51db0b7801a010814222951933e091872eba2bd45dd6e24ec50ab13ba2e127ecfbe14642ab1468fa20c5408309a80820b5a1b62c782aa8148a160799ab22be8b5e1ec9e8a84489dd224d6a637096b5178cb5a80a456b347993107fc47a0d19879045c1fe045856a66285e227e81aa15a82761d381164709192009804246a918e0488eee29490aa8b19f4e42781be7c294ee2a88162868916e0049f6655891c9178c15e45a456b15a8b0e46e456b15a89f907fd18604585a6470411747081fe04591764768a5e224928e458826a2bc85e249f86867c7a3b24928ef24a18dfa7dca1d9478c9ae60b45e3458811622491764a38af209a8b1e26b85e145dc1fe224916247091764789f6a74092622858dfa1989c4e4b891f606fa1de3b48ed6867930147dd1622e094ee2a89f0545fcdc2594517707f856b8ec8569447ced64b141ff4589fde4588892045928e1f581fd224d1622249f8a045911e45f515b37e81f241f511f7408a16713a0367b5804200d81a2447853e46e511f59a878d42ac95a46349fb045917d224d16204589fa49f88927e2916134cca1674049fb46182c67f7915927cca227cd49c72b886f627148930b191d91adc95a2b589f227e8b2a42a9d05182c562182456b09d8af20129c0d045d1c204591921ad91ba15a8af2224a3b23c28a962ce895234c4e4b152816134cc1224628c92463456b15a86b66624c6737092ed212cdc24b946b746e856a045804a1ad884a4728f021d2484b3f891751d2c69234c46b70458b0e1ec999e15a919237c8e6a09987b21ee91aa0488a522b48ee2269874a83e92f2254918e4518afe2429eea370911d15ad16215a8116464804200d9f8a1ad884a14f81a2848484b55a9f6a09a8b1e1ac89ae60b8e622b38afa2bf8e4a1e3879a1908ed22128c6649892e21ca9929319d1f61ca925a319925547dcdf264a913e25692d5212d2764c091f64b792ee37e86622568dc24a746b7045826a2c786b226b8af2178d41a60b456b04586b226b856a2c48af2458941a212456b485811601080367e28e3e713a12215a81ea481878d15ac1164829f4628c9f6a1788eca872856a1a9879d178cb5e2db8c56045920a8e89f461ac804a2e09f6a163874e1ec802600d8ed204185e2267986a75c92227319c121ad9c89488c0124ca520b7da920a1a99762045520b38f9c4e0458f0e07a804200da1221e7920714d81a138fca1673c4a6f48189fd225cdc238f48931ec80261ed803629b88922638895481c6327e851fb29d9495393c1f2393484b09a982d045d1ba4619b3247e81161f5915a0ae9161045cefe01080364128a12285811621251fb8ec91fa4708af22e086b22de8e8287d85a648192228f9920947ecaf22e086b22de8e8287d815e47e5b3346191aa0b19a0e7e29159683c2c24584897041889567acdc24ac597f8dfa20e8ed4e3f3a69eea38f48931ec87b629b898e224592f13c81a162fca3e74945d76bb98be175859d62fdaee170859d591cae626987c2290964641090662378e8a27049c73739ef5212c1a20ac418b1f08a4a271818a089884961ac7b21ee8afe242584739d8b122bc82767a2580729286f637d57cb1a18df27e84e933a488dd07fca7207f992d319cdc22b68eee2948c655f1c3e28924cef8ff94e133accea2d28ced5e2d78a61d98c15e4c702611578b3bc8eee61a578332e98055dbc4da77a575f4248fb15d6c452669574f0f69fa55d2c8fa7f9574711aa3915c5c1325c58f5d5d0ced65d756eb3bb8eda5f1560f3b59929430c2ce2fd90c144bd9920db9ab5111e1ee1118b7616150370df9b3138ec72a3808e3a7fd4feb195865a54e4e9f44b91420414e3b3fa8e39183cefe1834e3b07c85667c84e2f3728dfa193a0c52c3ca723c290492bbcafe8f0455b13885591ffc98e334472f8119d29097c25e4f145eb2918dc2856456b138a1210cdde4e8af425f81193d903bc0fe4f740874f797925e080ee0cd808503bd3da5e28ed23a793c5021d78a506934e20793da097978a506872e3b480ee29c9fea8919f5a2a881224f280867eb87c2069a37a68340ef4f38b0e1fe93de29693da5e28ed28918a964c581224f281ee2698ade37080ee8598e26))) (q (q (ReplayFast.packedGroup 6 0x8ebd52689190b6812a3a30448c621199725782c4768e59a4278261eb70d9b124db838a41899e559dcc9a3a0489737c8e5a225567359d9671847ca6a43ea11e87a637b1cfa0618dddb061659c018bbe2ee1e5634f1299b6d8cbd3920369455572dd4257251034528fe64405f7f3c2a2455f5c82a0659f7d5e6d79a1bf97d58bec35a6c457f70baa12d4fad3ea5fd62e331d809a2fd84ae8b0c31a2798ce15e6c6fa1c29799892d4261b19445887c61a28d55cb57286dd5d2c07e5d24a6f2b88a6d280cbf62804f770d88f75238ce6a2385af37f79af1862e3b28625d5f19b9d5d573c93e5735b1f2e5a331194c74e194496701589652aeceee6c749ff2b889fd2a6ca9a2ae560f291960d032ca1e032620f0dea21d33ec7b633e46e739d86e53cdc0523cd588f015988d0c3c07e0c3505f25e905d882ccfe33c8d0a0458b8d87bc4e27c661db0538cc929bcef229b45eb2b885e9874c4928eb48e31ca88e1862d3d286256db08896d9456ca5e45649ff3bc89fd5f2ced65f25f2b12ea32d737cf027ca4c932558c9137dc7d67374a4b2928df500fc1c600f60872faa0851b1c6fa1b161cf169930d823ce1a28a8e0e8235e8b24484c673253eb1be870a4fa48bf33d843222f491f22b891d33ecb5e2e08cf9346c7b61ee9e89345cd1a34561cb70b9b7612e9a09869e246048485f217810d247c95624761a313a8d353a7c9aa3a74bcf26a8bce773408b022889985fc77e7064cfb33e87ba85f8115859dc8a6bf83666d3565b00a8351595d6561f09659316cbc631649cb62489c9856cd0a7f56133502937a5368efe18381a652d817268d568b1f0968984bcb523128405229dc6e1d69c3515ac56a86d8116229456b15a819628c82b1849ce168494e733b18e7289e607f81f9f35849cf1a3b25f3b6809f3a6db5feb7fa9a01846ceca3b18a328ee60fb827a07f28ca07d1b9c2821b95f876af8475191c64655743270c995715fdd4121bf93e5328c35a6bf48bf22f8ca15b3cabe2b086d94bbd6ce5fd52eb4bb92ea0135ecb16f85da8505e8b253811577ccdc66f45a1307a9a116edc7360998e6a6ed414739d81456edc6f223841470a08b1e82781467454e1f1888e1d6d0c6221879df1665cb6288a99956bcd1a67e14857215928d6b3c5861685abf01e82f95f8c2e20b585a15c9d9e66c4839272a4ee74eb8ee65c9529f4a797e1671c1162c59e895c9d7065c08ee25c24ee73be8ee65c94e1f3678e1d581cb5a58159b70268bf28694b9b2e68e2a693599b6e484a267f503766699b68ce90366ed835a6d050370d79035666daf26b383960da999a8ce9abd66ddeca671837e66d5ecb0e2a1312d0cb422d18ce524fc7b61ee893e0455dab0f79da96a7cade6a74cfb344811633e5d9f7b29d9e58a87325ae60071249b2515dc57618f5ecb7679661229c17e2295e5788e8c5d5d4d5264e0572b1159a695c7deb28c756c7812899557fe24684a81e5579c6d279586dd559d72a5c75527150854a4ea551f57f95e65b1507b2d48b6641e550f2a88ebd3facae23968ede1a18df2370a0067e84653547950e194467f5498fea5d4465319f865255941472868145199c6661448785665e3b66659ec969eda7a83e82c60ae937183ed4660af935d5ebc4ee02b892e5b4c142068551f5b49512543951d5b4d7ae5b486625c157af195950e5b747171c5871a1c7961d1c5d7ae1c5968d3b0cece3568ec13cdcba20e49ce934acc7612b8415348c11634a8f3634860cb0ec84f13c7c4863c79205831c4760214d1b39b8e7234690797c9cbf27845bf70b682de13e56cf39b8e727c99079277dbf6668463718d9f811e7c64a5b3474b2f38d862f18bc227746371a481ca1d286361e781b6418824d820c01e04360732e58c6a30aa02b8d38ce1693c0a22fc84926935bf76fd9b51800ca6a6c65feb6ca84c66f35f970de9bc56fdc3926ad56cf1599bf5579d6ce1d095e50c5c4960c5596b21ca071641c4a214758ef63b82a265a55271a18fea54958df63f838665058cb63283860e098dd632d8ca0e799057d6c37278f5f3f0eba31d0c5cbf60c55f230e685197c3c48a8be5f0740890e6434a2a630b5b676d98c2d780d332125836e7805efb0f782f97b0cd6a3305e3f2fca14d783cba20d98bf230b5a0714a82c603a5877353a1554ccc4964cc578b08f9a0516ad78a16a987661958bf20f98bd5decdce371977977acd4631f8d29778ce3651b5d27222a4152bdc0920384a0b2f0a11926bc06626b89b604c8af5281ca0628249672358965732cbf68bc89e63395cc72fa80520e488423cbcf2e73a569f26a969d6bbc03601081995e2ced65e25a9f2909f9543bca9e24f45c311b84662f945ab3b7978908cd0ee170823269485ca6a7459f16a859e6bb5a572969741175c02e00e819916ac5aa17545c343b823216e85c26955c132fd8f75495c2e64829c79418c3ba4954967623883676490622595b3320c92616c7cada2949f0e5d35acb370a1656accd66) (ReplayFast.packedGroup 6 0x191a12a2bc8166195886e7dd811267982720ab82d26f5840e4e0441324a8435103c3820e5839e6c49c3676a9ca90b4c2d235ba4350b4c2ae11ea12a2bc9f7604499e61ac9cb64e0840e6d884da13784ce68d9cbe6e680920478c6a0b4841e3eb8fb23cc84127619c3e721997e73087a60159e063ca89be06b807a0799aa1104db125c98bae35ea38a32a9c9a2359c85103c3620de9b1211c9ca90abc47a84a8af27dd811267986b214c84226f59b9a0ab840e0e082f26c4440f7719dde769a1e6103841268d800e2d28c760c69cbe13c9b610abdb9a6f5a12a2bc9f7604499e61ac9cb64269da63ee926a1474273191a12a1958af2059886e7dd811267982720ab9bd619493810abe12a2bc9f760448552412a3aa8918b3a83b8a1635e9c862cd9caa484a38e4d84273191a12a1958af2059886e7dd811267982726f582ae194c3820db839e6c49b6272a8c0e106cbca31742af0598646195886e84a8af27dd8112679a24687893ae781939a4e58c924e7427311b854a84a8af27dd81120ab8466679a12a6c4838a09c42af115846672d9b9a152a12a2bc9f7604499e61ac9b124618f7a769841a0479a362cea1e20ab81a67b5865121bd3da34c900a812947e6f5a12a04499e621b83820db839e6c49b6272a8bd67d8486f51fa12a0448af209d995e6599dca794886e72aa38e4e5547f6f5842251f500b34c842211e86b211b9b9a84a9cb64268faa3e0a04a04499e61199b124618c625c94d334f6a12a2bc827634c9bd6402a04a04499e665799667729e5221b9caa8e3839e4e5500b4028d326f5947f84aa04a04499e64ea926b0e79f8672a500b34c9bd684aa04a402845a6c4500b04499e60e093a934ce12a157a04a8e89525195c646059865634c4bff04c9a35195cbfe19580ef4d380ee4f24bff2bc9f761958bfe89190b64024d33191816634c926a14d879949acbfe195947d47adb6231a9cc9392ce7649a4d331918d323928fb790187a1392c166191865684a8fb64d794da56496da5164d3305986461958af23928fb634c8fb6059864639286564024f4b59b8f4a615500b891a0ee5309c853edc1662ff86450f5c3d20f59689392e04a150a24683b97767214d332cb81a65879a352ffc6562ff4c6f56794f52ffe04a554465734c9049191c6560599ed6191489318c92dd19ac81e2644647533865605986461e5879a1538669191c6561919f8a61997de56586628f04647195816609d86467c09ebe3769cc237198c260289c66294647191a3c119adfde1a9464719a864502acbfe02a83191e1df5a6d846572249371132c4561b7418b343a119059c18a38f81650c1ddde77142af679854a35e8546119a32e5c99511059c18a7da81660ab944650994d638e93390abdf8a062418f0199581059c18a7da818a59e8c6e062967a0ab94660599bd61d99c6d059c18e47a82ae519a122059850e2079f8a500979a52694261959c361e1900a3ed830633584ca1518e49132d42663da00e4e9430714384ca0c195aa4e9549b526854654c549b55798f68039515392dee20ed9935063c2ae848818e7e294024ce8e4a1519add47ac992726949a52b89565204e4b50993a60d0a00d0abc26a0ab91ea0a5879a01d8132392568b8e39ca959ec18a5338e3f38f9049326cc9a89e55ab0d583ea0f983ce0ed9caa6799b126d88ba28af89ce783430b26f9c85062d67a0628309567d59e56a56734fc80da4e1561f4d793ee05c945d194c6521aa9c35566d89e03f98c10c2c30a811a24683b9c8655494c35309671554e24683b9c8684a968a566430b73d937109cc6ae70d418b09c967a5548af2812904a8788a6283b9c86062830a484c1a668d812248487c28ee418b812904a298a0ee7218af22cea1e284aa3b6595830a721981e0699a360629bd61538d7a0449c6e72aa38e1cc961d554c27259e830a7679c6d25bd70e4eb427359e827225b860e4128a1269181a668d921203fa131484d3f605c949125bc60e2bca12a812904a87ca0ee2848b3a7219a4660781a668d818a6f58d5e3b2418b04893624da936625b84a2062496f58787c2589427309c98724dc42736268271224e3ae5344273484920e224999e29a8afa91681da7c0826e09c9d3e554896d224c892206568b0ae932d530d4c251b565f5a5968a5aa5657595965d566d36604887c24d8559356480fe566532f4d080fe4cb63c31a89c358eec0fe52263b75a696ae1f0968d8ebc0fe526567b59ea3b68eb589b62680fe534589b18d98266268fe25fc63b759ea12a52680fe62e63af84a96b1873cdce7305cf752680fe73d567b59ea1ce8eb9371873d67a8eb987352680fe87e581f53e94fe1f094f559ed4ca59e5793873934159eda7a51fe24651fa04a83b967951fd45a891a04a83b9c8603f947d5afc7064d6567b59c9c85599d666607979261c566759e96be1c19665607c71e1cd981d8ebe246812a0ee721977642da3ae0448c626f599e672a839e4ea577752797761f0825d)) (q (ReplayFast.packedGroup 6 0x342920a7c093b2000939204889c60c74273019904e6e68c720f983ba09c810270d9b6243190ca2fc9dde3df841e482933e000864a0c7485b72a9c9a72d80664139b9a31ca16e1948546360a41a418885a68d440f89f9c86225881e1034787019904e6e68bae31c830a72a87862078872721886e0b99cbe218cf8a423a2f51e1c30a72a80664139b9a2688d5e72f8bea107a41a0439a3602d9e126d8441f019904e6e683ba1519b620589e122ff430b35ea0b1027c09601981666f5809e10783565f19caa0dc839a6d89c3602d95ae7308106916823e8399aa20c28121017c7c60179aa1195c23a0438866221a2d5107dcb66f58b22195806622a9b9a31c841e207878672a8d962e588824ea83ae6d847877269cb689f83e272188d64e6441f2c886567268652365841e0f89399195dbd601988aa6e68656207888a2279caa68d811e2d1465701988aa6e69bd672d89a2264890e1959a36218920672a8d863ea8d023448f267cf8785218c3e28d49d26353845a02d9cbe64d91e9027dbd6025995e6599b1202783560df83860d69c3672a9b6202da33a8fd861e6b6a415027dcb66c48096059809e2189cb66c4809e2079c9a2259c8689f8d964ea81024cf879a0b19469225c8d649848632078bae25488722229c8672a82e61f28f8a8e0908e4298c2e30d90462fb9f4e1719fa1027dcb66c4809e726840e3658651103cbae308a27e72182e62358f8a49888563cc895e2938ad28cc86525249cbe34294a222594a5027dcb66f59b120198b222688992243809e2188d8668d8d121039e5e3239b9a7f9999e1219c865ce97321f09735103cb22268899272d80666f59b12243809e3618cf62498d02344886265984768e582761039c861faa05e5a786ce705440f68d9caa72d9bd66c48bae01882e63de9dde7d69b628c783c2103409f89f8d4e7219cbe0b98c6a3de908a2809b6202d9059025c096301809d341c3567624c076799cb611c9caa119807a41381626e6813268d9dba6d884aa86c887743e9c85216df266d8409f025807a67981666f5809e0d5839e0be9ca9027d9e672d8b2202788767268d96216889a8398a667bb8bc747d949d21ddcb672a8b966f58876207889e68d97ce3c79b626e6813a116a17a72fa2f6279d0ce641489f72d9caa2e59bd601e8132058845a6e68c722209b6264b9cbe361a2f62fa848a26690c6243a219220c47e2fc8c2e423a3d121ddbd672d8876218e202268409f6f599e672d8bca0279c9a216886268d8f1e91b9b99218c13201e8b22058845a6e688624ea949e0f794da70d866e00448637269bd63638c4e832939a6d8895a11f939e3449385216ddae1549c862359475027dbd601e99e62c8830e7218056027881e2189a362bd8f3a769920621648632c899e60278882218881e0c39c86015807a61d9cbe2799b620ec889d279c09a3e39331027c09e21dda3601e8f1e216c8aa6e6409f2f2807a26498762439cbe31a809e6d883b277f409f4cc89e628040976799cb60599b120259bd602780520e091863e18f422078bae03a82c6805419b03084e60669f6a7a1409f6799cb66c481660259bd60e091863df8fbe3e18f422c8809e2169cb66c49bd60e091863df8fbe6f589a2264a1d668d9c6e126851d216c1666c49bd60e09cb64618f863d08f7e3ef809e2c8885a6e689a23539cbe122851d216dbd60e091863df8fbe3de9dde2eb80520598b222688d4e72f93326d8990668d9e260f1840f90ba015027dbd67268552681409772d9b122eb99e60148b222169c9a02791860258f7a3e18f8a0c3807e4228f424239caa4139b9a103881e8bd9cbe69d8af668d440f31c9c9a2c8a05e26889927308d5e2439cbe2b68e862faa2f67438c2a3378a4e12d8e2244f409f6c499e665799660d597260d8838a35e9b6270d899a2689e7a303a3da032880228d8622178a03a30184de77040977219c9a2c899e62eb82e63e2908e21d89a220787ca8e0909e28f995a658840e72a990a025809e41f8bee30b440f6428092026840d21dcd7a3579caa72f883e8bd485b6c499e665799662548f2a721807e38c83565c983620e2a38a2f188762169b6270da42230380ca78c8622315a03a23485323414e332548bae67980524618f863e28f42423900a2d48bc62f69caa73088428838c2e38c80e26d88bea70d808e72f95aa854500b01f99e68309df62078a66038808e024809a68d9b6279e84da7bb8f5d3cadb122eb99e620d88d6623926240883565c983620e290e66d89c368cc8c0e72f8d52137a3561849e8e7054b478669cbe34c851e3f08fba0a29da61058b462d28c2d34cc48611f9a366d883ae13c4b372f5846a669492b350a15521bda764189a366d883666b48f7a0b946b320c87c5195c06e02ba1d60f8810d194e45e527441f7269cb636588d610746472f4a0c1154c84220d9caa107e38a721440f68d9e7a6d842d36799b125c983622ef9d9a6d842af0d99ca909cc81e0fb83ba72a9e0e6d84167) (ReplayFast.packedGroup 6 0x259cb672a88ca23e805e23f8b966f588ca0299b620dc8bf202a9b9a11682ce0f693810b3c45a04a40a701b82d6657996602d83ae63e84f2304810e04182068c7898625a886622191fa0458a367519c6e44386220a196668e68129017dc8672d9caa6f5995a6589cbe0179b6212583720b38bea31a87a62e5a0866c7883a20990da4388f32777908a2d3828a3f183160c68ce237f8e6630a851a1c480a68458b09017c06e72d9bd602d83ae04381062078b968219b1e0e690e270d9d9208f805d191c09e17fd7c604f431302b810d02acc7211fa18e8f4409f02780aa049cd96049409f72d9bd60259b122eb88ca0c49b620d684ea72f85fe68d809e6e68c7211f8caa43690e27698f828cd8006482409f027a2b117fc4928aa851e77ba2a513ac35a2eba33212590da4389dde3e0a2e600092090c4dcb66f59b122eb813e02588ca30383ca8c7831213c84ea68d9b9a31c9d7a481431302a8d8e049c09605793d902adcb66f59b122eb813e02588ca23e9c8601880aa72a838648288563e289ba3cc908e8a98c2a370881902adb120189cb66f58bae6569962308840e6d8835a48292622158f7a3e28a427779da63cca33272f83126e6847611f93828cd80aa0fc800e0499c350c4c952035995a65897ae68d8492028a14e02a83122fe884e40b907e17f9c6d103c0b60f29d2504fc40e3f6813d17ec90202545f73048c9624b90aa3ac9eae34d441f42ca2d2883440f103809e4f68d96786813d103dcb604f99e66f5809623288fa7218baa0279e1a72a839e8e39f0669f412b6f588a61e493c1049cbaa3de8f867779da640883128cd909a1f385fa17d812604a8ae23988a91059c3b26af413f679809604f9bd66c4838223289022419c9a7218836498413f02588ca6f59cb66c48bae67980520e0920a3e28f328cc9cbe3df8fbe32a851e31c847a6e6815e89d409f0578097059809604f846e0278066058841e72a81324139b9a10386463519aad191dc9a68d9cbe24484ba74390f23e99e7d107cd66876440f04f809e019840d04fcfda04f4417243866904fc09e1059c9a019841e058813204fa16e4f2895a4f3a0764f6441f02784167269b126f58066118814e6e6864672a83861e18806207841e72187b21fc8bd249d886e2169b6121bc38611f8809216c2da02d9d2e9118295202cba22fc9e0e43190ca7778f7e0c686bb0009ce9107dbd610786b9201cba20e186528029c8601888327d587ca49886ba3e2895a120908e51ea01630d98aa342948d1e1dcaa2e89bd60e19c9a72f8d92194881e8bd90c64329da63df9f0e0019ce9191c4626e6a27e721864672f8d3a1e1835689a478789f9c864ea83ca1ae847e6d84647019995e659848a191886a22386ba0d5837e0d69c366d8a3f608e8a351aedf56192cf7e8c0464701985520d5835a04380b66d845537d58f7a7779da66b59e7e6d89a360f2a419105db126f580662c884167979b9a1919cbe3508cc9105cb221549caa0e1895232984626e6864672f8d4285589a268d881e21c84860479c867d587ca4988f7a2b4a38276990a2105902a31e88e5191c55272a8ba20e1864620788728bd9c864328f7e7d54647122855272a8386264a00a2439c8674392aa7d54553358a0b1027cfda027440f11b8d6e8768161027db121549caa2e897261039c9a679809e11b995e6598646226807e2f492768248c82333464721086523519cbe2fa8c2e4348f4203a939615382c651545536ac809d103c09e35b9aad027cfda6799bd66c48382014995e659809e726840e72a88422e899b66d882da154889a1ec807e1fc8bd24888afa20188022029d2e7728b8e333814e79091ae3688ff9154dcaa6f599e672688421949476364895a51e8d127c493f26e6841f1209c6d103dbd66c4840e2ef841e8a59c9a1078bbe65799662f1a10a2a78ac2773441f20783820148d3a3139cbe4e084626e6848a866851e003a2d9103dbd67269b12194a38a1548d3a7219cbe2ee83828af990a4f18f7a00384627699f0e6e6409f6799bd66c48b220279caa103881e3cd8ba20e080523e18f8a3d0908e2bda2f668d892a72f440f6c48ba26799bd60e089a23509cbe1919c868e3830b8bd82734328f7e0b9409f6c49bd60c39c862ee8b2235889a220789520e08052329a2be1f292623de8f862b4a3827779da63d090a22bd902a68d88e624a88b272f9f0e4cc9b9a6d884e67c44097059809602786ba0199cb665799666c482720d5830a72a838e0d99c366d8823a85a80b608f824a2348612696430b2c89b120c29c9a0d580664139b9a2eb8c7289f9c8601888d6103881e1f190224398ca9103e27e72188d6019904e6e68c72194a41a3549a3632a9d7672f430b0d5806665799660c29caa0e3836670d9b6208ea16a02d824a04388d2219831f1888a3509cdcb6019904e6e68bae2c88786726840e72a885a20782724e093aa152853236090626d88bf288d9e0e68d90c643280ae560912a3d79dde3df826a))))) (q (q (q (ReplayFast.packedGroup 5 0xd8809a20da14a8b9426301784ce7c441c31558f4614241af01780a6359811a3229f3104add920b287a64a38f2226e81ae070978a6a8411b029846e01740a772f9cb631a805e02588ca0299caa2fa9b1e43690e2769908a764812a09899e60f4806e0b39b620bf9b9a64d9e7e34a8ce668d811a243a3f10bfc3d25d684522f78be27309c863da971a6a842cf01b83d2657996676880b66e69e7e68d976e1369582043a31a0818a767ac426304a9cbe02588ca6c790e276490da7779a7e72182626d890b21309c6d098c05e0e98466761412b72f80962329b1e4388f824369da6777805e6c48f36679812a6e69e7e68d813e6d883666b5413f13683ba02b8f5e68ea41904ac0962329b1e4388f826c48f36679828a4369dde0b7812a6d88366783920a8bc82e6207805a68d9c8604e9aa202b87b27bca0a904adb123cd99e601783ba1339ea6049c45685c40a7029847201740a772d9cbe017809602999e60fb9b122eb8c6a23281266e6812a68d9d7a79f412b2eba41a207887e721a332018901e1f141276c48bae31a88ca6579966115813a2bf826211e84d21339a366d88bf60499c9a8cc891288690d9049c3ee35ea22d029db122eb9cbe01780960299b9a0499b6264d809a0d88bf60cd8319049cbae2329e7a68d9e7e3ec8f328cc40a72eb805e11580a66d883628af93823de83ea7779c3617c9c6d029c13a017845602583be133938210fa3560e29c36184a0dd017c0a672682fe72a812a049805e04f80966f588ca24182f272183560eb83da2e788326d882ce2fc9b9a30b8d3243190ca777901a0c680021f142ff17f812b6c49bd60bf9caa0e180a6726805e02588ca04a42ff6c4809604f805e0499bd60bf9b620d68d3a30088ca2419c86498881e60c42ff34e8c022ef8c7e0b683ca78a84f27488d21049c0a67269bd672f805e04f809604985fe72a82fe6e68c7624182f272183560eb88322e788826d842ff049805e04f806e0bf41270299c9a0179bd602588ca6c4812672a838604ac9066cc9c85049db126f59cbe0499a3604a85b66d8412b6c481260178bbe04f8c0e8ce83ca8c7850204f80b60b680a624f805e019844a0a1833d049dbd672f805e04f809623281266d8835a241812a7219b9a498881e154412b11893820fc8129049c0a624f805e04f809665799660f2a33a30382da2ef806604ca41a083886a2238c5628d8cae3839f2d029c5fa017409f0f29e25017c05e1918125017c646027813e) (ReplayFast.packedGroup 4 0x4f9b9a31c88ca04a99e64189b620d990626d88bf204f9b9a31c8b967849a3632a90da4389dde3e0828a4828c2a000805a8159aa21938f6670d412b2e588ca8ad8f35046c0a601780960469b623008d5272d88ca11c9b1204f9b9a31c82ce0d5a1ea0d899e60cd9a36028811e42f8faa04a82fe721412b01881290cdc06613880ae906912a5609d263d7887e81488ba2a989090b3c4726c4813e6e68bae3008d520b39a366b48f7a46182e66799c860fb82ff21f8c590b3c4726c48d5213882fe70d826267983ee0b34263014a2be3e18f4209842ff0fa82cf5d4855d098c09a8ba413f1358c96049411b029805e354809613783be0578555029c05e0259cbe029811a2cd99e604f9caa0989b620de8bea67988ca2419c868e38b9e6d99a7d098c05e029811a0e982f104fc05e0299746046c0a60259b120469caa04f9b62240890606b9c9a721902220c90d278341af2e888ca24089067269c8601886b104fdcbe0469caa2fa9b122e880a6017809623281ae6e689022419c9a721806220c87c6405902242290d27ca8c2e68d813e5c941af09880a5046db1204680a672f805e02588ca3599e826d881ae64d89022419c9a72182ce67983ee07042cf2ee8062)) (q (ReplayFast.packedGroup 3 0x6fe8f6d084c46e35184e215685560f9879504adb1204680960849b6204a9c9a026805223289067218bba20d9b710a2c11a029805e1359f11084db12029811a31f805e35180961378c1277a8d2622e812a8ae834a0d483b67ab9c3617285c61659cc26a890ea702412b17e811b029805e0259cb60469caa04a9b1201e8466341812a6c48466084a252679421304a9b1211988ca0a29b6208482ce726421304f9b9a23288fa72198be12a821268d42cf88390ca4069a7e21d42131388d5e24ba1ee1b58f5e0849f450a2c0d61378c120e9834a761808e721a38e69f80568a8412b) (ReplayFast.packedGroup 2 0xbc9c8672a83a60f383d62e7805669f9b6270d901640890260268bf2039412b029805e04680966c4812a0d581ae67990626d8836689a9ca906bdb1231f8d4603583625c982d26d88c0279e9d2284e412b04680a6017809604a99e60a29b9a4189b626c4846e0849a365f69caa2fc81ae))) (ReplayFast.packedGroup 1 0x17c05e029811a04a8b3611a8bd6679a39272a80960d5837a0bd9b62005a2fd025c05e046812a0258b3667988ca2418472)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(4,8459659675736640),(12,27694548623),(15,4511930545908249),(23,67174460),(32,43335317),(33,88193),(34,8177094996856965),(39,16034633162377),(42,1007188544331614801959),(50,8107686178672279),(58,18151616032777),(59,14041900187744),(61,27026076295),(63,8812358572575),(68,26887663753),(69,105667),(72,108628),(73,31453437099),(75,25855734884919),(77,17555867399863),(79,62743211),(81,9024752302782111),(82,27702433451),(89,61165221),(90,45665790484),(91,45673149013),(95,3500961729889246852),(97,3735818307338051204),(98,9024755113737870),(99,22588497545),(102,16034633162378),(105,27694546063),(106,55932569),(110,12252775786643),(112,2217902955166873767049),(114,17549418646681),(119,15146913442949),(122,28504847017),(127,1087826157248697011297833),(130,16589230019247),(131,6838365632402564),(134,8672216818209415),(135,12528190827145),(139,26080788117),(140,32797444244),(142,12735691428484),(147,24736245896),(150,34288006839),(151,59070536),(152,3522359598008841),(156,48470708261),(158,1792546871731911990921),(159,41757835),(161,6838640511356036),(167,1182684532175419499546),(169,3091958432413905595406),(170,1839724165221339175),(171,4619857596908850725),(172,41757838),(173,21381065870),(185,39209685029),(187,44912805),(188,62214309),(190,31316855428),(193,39607098408),(194,2003299475251286053),(195,61186757),(196,13766481482372),(197,10351840516657191),(198,10351220965264902),(199,2051487104609281724054),(200,10351222040579590),(201,1903696626564680938520),(204,6768205724679711),(208,12530342776454),(209,15829952975015),(210,15828877659782),(211,15829951401606),(212,15829952974470),(257,2143972110662565974692),(259,31327604361),(260,7754605777475226),(261,15421267811913),(262,16042560671909),(263,3842322986454537),(267,2309344393912365157508),(269,14043917932164),(270,17211459460762),(271,12805221734026),(272,17273598859435),(273,1728055325344053929098),(274,62223531),(275,16105367754378),(279,20486200776207),(306,17205014387354),(314,3912965938236965),(316,32122162831),(346,17546997218948),(349,8672078972136595),(351,25012299410),(352,32529542323),(353,32528492178),(354,6556962197679250),(355,16655125669522),(358,32274501324),(359,32797451428),(360,32795871380),(361,31752735),(362,34150121601),(365,7634448828943),(368,8600960495608493),(371,6768202503454263),(372,32795806229),(373,23395378831),(376,32677941928),(378,2310107751364194359),(381,4620109469126053519),(384,15143297181332),(386,5590769656972200982),(387,34288812751),(395,48328355),(396,195449),(397,17626462252697),(402,39338662952),(404,16520107311697),(405,1050306038854765380963460),(409,5769115597764845097),(412,23125324329),(415,12530070094393),(429,4511792034520653),(430,20079519484423),(431,16241731885115),(432,33603542701),(433,16257414711),(434,2183831177381321289),(436,49112234),(440,65631907),(441,17548612031647),(453,4582706074240451135),(459,30251778201),(466,2365533101122509712048),(487,6486164599762457),(490,32273434280),(491,11979644804746),(497,11406618723912196),(498,5782117830693),(500,5251283805579832),(501,66962073),(502,55939717),(503,32405565645),(504,8989224867032751),(505,16315023724741),(506,14595962014340),(507,16798207543956),(509,15144365670042),(511,32405564105),(514,3699313056173605),(520,53821076),(522,27829026458),(523,30249927839),(529,2183407246257721926),(530,16521179755125),(532,1071787896534285455880),(533,5782654701605),(535,7015250367155332),(536,10316663003058216),(544,979572471141701013543),(548,25923649058881),(549,3840672517083173),(550,15970888681608),(554,27425327748),(557,4511927725498388),(559,4512095310435940013),(560,7297136859622022),(561,16451657373322),(563,4511927725496905),(564,2051487103507484191878),(568,4512335069474330),(570,16591643570349),(572,5922332856618116),(573,16387099433670),(581,17557084270255),(582,1182883607762180018735),(583,22962928652814),(584,6020686059509407263),(589,4512023976665494671),(590,16450709961871),(591,62496963),(592,14321487285390),(593,16383207117966),(594,16383207115918),(595,16383071587470),(601,3912966614556169),(603,4042414440107233311),(608,59087561),(619,28362481289),(624,11970670340647492),(625,17067967031),(626,1182883537049303152660),(627,185125),(631,4185192348230111782),(632,3970782161138690180),(633,24822642135055),(634,16799417866388),(635,8595172863801369),(636,34288006815),(638,26946637683752),(639,26129663820347),(641,17209454072986),(642,64344787),(648,64845471),(658,8812489898009),(667,4265429346580024),(670,21237908033),(671,2310108439505827384),(672,12528182919734),(673,4620674413153048202),(674,16799283109936),(675,28509049029),(677,32405560001),(678,108184),(682,29979664045),(683,16520352408079),(686,8743642776144),(693,4511584128113225),(699,53835285),(701,9293627406422532),(704,11978432910473),(707,32405553817),(714,12393708111573072),(715,17622442811081),(716,30256771280),(717,31856085641),(718,34418833616),(719,34418831568),(720,25166253169710),(723,7011619336587609122),(725,125675),(742,2327981201389800975),(748,22280832846357),(755,2217886527369828997274),(775,8389854532038313),(782,213845),(792,32273436840),(793,8951425245180533),(795,1885176344813626232856),(801,17553723327163),(804,8326485940809),(806,17273598858895),(808,3752770632618889767),(818,32274487468),(820,59091664),(826,25168269057070),(827,34150089342),(830,16587612308639),(837,9024753373896354),(838,62490254),(843,16448965138058),(875,4006950936773473429),(876,32812922551),(886,125652),(887,64345812),(889,16383207119558),(891,17692237070513),(893,17553716243632),(897,23906250271),(903,8953837165048487),(907,4511927725485588),(910,8813154168345),(911,67224223),(912,8743636204564),(913,1182775522677467684920),(914,2355966820887724914330),(915,1182775028582410907161),(916,13766487773828),(917,8952115276639382),(919,32274501292),(924,4620674413555701391),(932,3064270443331539470397),(933,4476745909581886),(935,1163753714160272794529929),(936,605581067611619371022392),(939,1182883750152165175352),(940,32125832847),(943,17626477227246),(944,17557085610673),(945,34426713326),(946,34426711278),(947,34291182830),(953,8952249487262248),(954,17487018164353),(967,7497010925583),(969,203559),(971,1895107531070523908),(972,208749),(973,39219120649),(975,203529),(976,207625),(978,2346346144440864768063),(979,199439),(982,207631),(983,27694538374),(984,6147102886848636936),(985,12736898866825),(986,22280833894933),(988,34423030477),(989,3595685158734345),(991,201509),(992,203557),(997,32943220851),(1000,156455),(1001,201515),(1005,17622435717289),(1010,11424001561),(1011,213813),(1012,215861),(1013,13378873080182843),(1014,121509),(1015,211767),(1016,16255839775),(1017,215863),(1018,4476741737543705),(1019,25855734886455),(1020,213819),(1021,7190827285659712),(1023,1163753587530411975191178),(1024,14663329332884),(1025,10915477798539807),(1027,222017),(1028,6133923488812677),(1032,207685),(1036,261619953289292855430646852),(1037,2365387082742606397481),(1038,4511425704485265035),(1039,4511926108057119),(1041,215929),(1042,67224280),(1043,27426903684),(1044,211791),(1047,32408182473),(1048,32124522121),(1050,8330919835192),(1051,310085877708971049177610260),(1052,14664681484441),(1053,219989),(1054,9024754725782690),(1055,7444104811786046486),(1056,7083676930625537058),(1057,15829951401615),(1058,199535),(1059,208745),(1060,208751),(1061,188269),(1067,220001),(1069,17620690885289),(1070,8174891275718697),(1071,20492642438671),(1072,7335878853892539431),(1075,185137),(1077,6556823552086183),(1079,17555867407561),(1082,32932193941),(1083,16384952213190),(1087,4241138670512977038),(1088,6903986900071895574),(1092,5391537022465591),(1094,4620674626440224943),(1095,8950256612209216),(1096,4439367835568378503),(1097,5251283796914231),(1098,23395376777),(1099,2996169743511343652),(1104,15147331818117),(1107,32405557953),(1108,8988608392139910),(1110,7444210364093853209),(1117,17484855968296),(1119,4476745099029048),(1121,20080727443977),(1124,27296272501257),(1125,16792291407893),(1126,5851883828957705),(1127,16524007541416),(1129,95907),(1133,9058972856847502),(1142,44908171),(1144,8952115813512346),(1148,34154283641),(1150,8986473002528409),(1154,20080727443972),(1160,8354667072948872),(1165,3842111726177807),(1170,17693174759577),(1173,5268521353662712324),(1177,12527371316255),(1181,30659676804),(1183,10704928842211880),(1187,22276404709925),(1191,13218611277881),(1195,32002907853),(1197,30115987585),(1205,27968494750),(1207,26129807489089),(1208,25854794575937),(1210,2346560696264755838036),(1211,9024755127649442),(1212,13449243308357151),(1213,17555863728301),(1215,16317849100968),(1216,25855734901785),(1226,4511930544064568),(1227,7188074471636504),(1228,20218437193225),(1229,2069716404444506119199),(1243,4618171372370163753),(1256,63023221),(1268,55918233),(1274,12806295945791),(1279,31734471363),(1286,34284602015),(1288,28504549952),(1296,16035440316038),(1304,108661),(1317,8986886527348377),(1322,3826243866034473536),(1327,28495637022),(1329,16518478086720),(1330,62995521),(1337,8177645701632135),(1339,57767572),(1347,17626476174557),(1350,25952345773),(1351,4582072756907572776),(1353,25950509608),(1361,6133632202722831),(1363,12875014419605),(1365,1182883714620425795128),(1366,4512343256755734),(1368,34288804035),(1369,16522783293992),(1370,34288796336),(1375,8743639348792),(1376,11565310743172),(1382,4583552556742524959),(1384,125671),(1385,2069391933680700379167),(1391,28642218644),(1392,32273436867),(1393,1211282129273552777613488),(1394,2236207379969595491482),(1395,4294759441364491396),(1396,4186389996668012696),(1399,8811378329097365),(1401,12875014419602),(1407,17622424167556),(1409,32676090024),(1410,57753236),(1411,8743636204600),(1415,7261198185168911),(1420,104084),(1422,15421669438041),(1424,4258587777631851652),(1425,1191349036678690141727),(1427,8949636802314815),(1428,4476745910104120),(1429,1959036858786611754014),(1430,15829952974475),(1431,3826243861049543198),(1433,8953349003623487),(1434,28502748312),(1436,7048854167368201),(1437,17488499274923),(1439,2346201817042747686455),(1441,12529940123279),(1444,8989226735839368),(1447,17209721459866),(1455,6555167948570142),(1457,9023722183040204),(1459,53311154),(1460,14179610992262),(1462,4060003876428070425),(1464,17487010552974),(1466,17478134841902),(1467,55936663),(1477,14183638325391),(1479,2051487102957728377993),(1482,29711229613),(1483,25952084121),(1488,8743636991032),(1490,28104034969),(1491,51304526446),(1495,188203),(1496,17487018164920),(1499,15829280312975),(1500,1182775522676794748948),(1502,55662709),(1503,16867600208040),(1504,4367980190405057186),(1505,32273420451),(1506,14593398482057),(1507,34274628767),(1508,21246280216),(1509,31329710729),(1511,1903329531678214),(1512,15418978271790),(1513,8459668279591470),(1514,16042559885449),(1521,61164169),(1522,13238067541606937),(1523,14105726479),(1524,59063956),(1525,31998172831),(1528,64046740),(1530,66942634),(1531,29173575334),(1533,2226964444595749477033),(1535,13378873076253243),(1536,34290130155),(1537,8812489900569),(1539,2356363878522562372770),(1540,16241464264867),(1541,28636689032),(1542,17626477223095),(1544,8988600884351630),(1547,16265803319),(1549,4511926107270676),(1552,8600948797657119),(1553,34284603067),(1556,34150089336),(1559,16593392080073),(1562,31730014915),(1564,4042413756142108703),(1566,51034505787),(1567,32529540757),(1568,6777925769841639991),(1571,22279761463817),(1572,12006684051421244),(1576,17555863729847),(1578,4476741737544764),(1579,4476742682313236),(1580,13238137075839032),(1585,27694540431),(1586,8177296181584425),(1587,523249332865300922278940713),(1588,7858231926919209),(1589,11567326368388),(1591,8177296161661481),(1592,7011512057945920518),(1595,16795909548063),(1596,6836922120737924),(1597,12530342776463),(1601,20905631961103),(1602,2538021812703750),(1603,16448428265639),(1606,8178122433841193),(1609,10313974195424260),(1610,7259952758678031),(1612,7638342180358),(1626,14596634151561),(1627,566865534806481813436712090),(1634,30115967007),(1635,16524007557193),(1637,15490524221603),(1638,4293417954743442986),(1639,55937177),(1644,17555872135369),(1645,1895035233885753860),(1649,33612203674),(1658,7472512982379072),(1667,26213925441),(1668,28504841897),(1669,8670639898832007),(1680,27295046827),(1683,2165429058742013455),(1685,8743633058872),(1686,17616119867520),(1689,8598479468276289),(1690,58029738),(1691,6838367111687812),(1694,30115183768),(1695,22279223282185),(1696,17626476174523),(1698,13491067975685),(1703,23380213668425),(1705,17626474835631),(1706,7893822558205471),(1710,16037456470680),(1711,61165733),(1714,23380884757065),(1715,8601641373739154),(1716,26737658318351),(1717,10505161318092839),(1722,16799276025964),(1723,26218151055),(1724,29578851999),(1733,8354461990884038),(1734,16659698002580),(1736,17479759330847),(1739,3537026258733922351),(1741,3176526907431739439),(1744,2051487105161051336359),(1758,32537422357),(1767,34274631341),(1770,48324673),(1773,8813154168351),(1782,6977933679333511),(1783,8317831816976961),(1784,33200091796),(1789,31990046371),(1795,15146779488402),(1796,2003120387992078857),(1797,17624981915776),(1808,8386754767575718),(1809,17555867409038),(1810,2996169743513440806),(1811,56732355),(1814,12252776573075),(1841,3912694289943049),(1842,2003333144297623055),(1843,4187377981426866377),(1844,23380887906836),(1847,4602166747720937122),(1850,20079519484420),(1851,32528492181),(1852,81558),(1854,13238136269205017),(1855,2310108438966072888),(1856,49102486),(1857,11759150178277958),(1858,41756302),(1860,8495681052187332),(1861,34426707131),(1862,15489718391438),(1863,16383207117454),(1865,16039733695110),(1866,32271335577),(1867,13353362459780),(1868,13237652003515929),(1869,17548074373785),(1870,32936921749),(1871,32936923333),(1872,8847113526539938),(1874,2310108438563418132),(1875,15489719176334),(1876,16935246204054),(1877,9056771813760168),(1878,32944531635),(1879,25817575993),(1880,15490524213401),(1881,17555872118455),(1882,9022685866682424),(1883,17487009743481),(1884,16520376848465),(1887,32123213479),(1888,49007579173),(1890,23129574020),(1891,3681987731756766340),(1892,203589),(1893,4511930544069145),(1897,199467),(1899,27432946341),(1900,59857061),(1901,65631922),(1903,16383207119502),(1904,17626474061454),(1905,52089347112),(1907,2217886738614036568218),(1908,59091585),(1909,64311461),(1910,8330919845944),(1911,199463),(1912,13211481178169),(1913,156453),(1916,16791206393904),(1917,15696548432516),(1918,4439367835568381575),(1920,7636464717321),(1922,571663385148730237976397978),(1923,24753123380773),(1924,3736558609911311),(1925,193335),(1927,26895272525),(1928,23395376774),(1929,16034633436815),(1931,8636695169306792),(1933,64344755),(1934,32528492167),(1935,10351427526348303),(1937,64349417),(1938,7931148401453188),(1939,151333),(1941,2153160793249573589142),(1942,32931145362),(1944,1201717347862051247451286),(1945,9059939230260928),(1946,2365785726085162713820),(1947,23126945857),(1948,25012299413),(1949,1163753641890540521332362),(1950,31319215759),(1951,40026002959),(1953,16036111404687),(1954,3912760448536079),(1955,16868545252520),(1956,25168269068846),(1957,16524545215656),(1958,16524545183911),(1959,10704922396089384),(1960,4439367835583327367),(1961,16172475043465),(1962,12675254495530024),(1963,34426681015),(1964,8142874722520726),(1965,17553718345792),(1966,15489718126728),(1967,34274623129),(1968,9058701609640652),(1969,2291988350435097660),(1970,6777926182829586965),(1971,4620675244511826088),(1972,196437),(1973,49114783),(1974,215893),(1975,14940758945929),(1977,10844765996215828),(1978,213885),(1980,6836921314907270),(1981,4476399079684151),(1982,31321311876),(1983,12240806770231),(1984,55915673),(1986,211839),(1987,20493315102218),(1988,62217387),(1989,59061396),(1990,16452052139151),(1991,48053914),(1992,10703273264964142),(1994,12885122160547343),(1996,16524545479340),(1997,34290130107),(1998,4293630996130062383),(1999,15828877396617),(2000,8989294401258658),(2001,66928278),(2002,6838640512406660),(2003,8328098127892),(2004,6903987312525075478),(2006,20217631886863),(2007,14663332742303),(2009,26267917508127),(2010,93855),(2011,16934164587686),(2012,57750549),(2013,17624591612105),(2014,8989020060222626),(2015,32405564097),(2016,34426707127),(2017,8319547118802088),(2018,81561),(2019,6795584262119384086),(2020,26268053302815),(2021,4185537033309277705),(2022,595841864647958121852769412),(2023,2292093903551364156),(2024,13238136269744696),(2025,32927468164),(2026,53565093),(2027,17557084275375),(2028,58029746),(2029,28636704409),(2030,34288796344),(2031,6485821001588778),(2032,26130612795451),(2033,12185803234954),(2034,17555872118447),(2035,25146769038),(2036,55405747),(2037,16593392079502),(2038,4511996444964372),(2039,49102489),(2040,20080190573060),(2041,14045668520580),(2042,4293630721252155439),(2043,17556667198643),(2044,34418833624),(2045,26268053304887),(2046,1182883713795790499871),(2047,22349963628584),(2048,16659697185428),(2049,3068292482136298511),(2052,195413),(2053,3522841842567684),(2054,8670227180917398),(2055,2165429058339360262),(2056,66940575),(2057,4476745906681912),(2058,12710231904144430),(2059,22588494470),(2060,23126945889),(2061,49102478),(2062,4006810749039628455),(2063,65877140),(2064,48053902),(2065,63292105),(2066,67224265),(2067,1995748863672387177604),(2070,59093200),(2072,26268053306423),(2073,51304526398),(2074,9023720034242713),(2075,7367579016694916),(2076,1164310517434684038184),(2077,16589230019214),(2078,64343764),(2079,17555459489422),(2080,13766482530950),(2082,16592989691590),(2083,2282522399502236216994),(2085,4510861654089348234),(2086,55932564),(2087,34426711227),(2088,13764333998724),(2089,34291178679),(2091,89172505),(2093,8493755160682126),(2094,27425578628),(2095,8989219225161350),(2096,30655221957),(2097,16241463478401),(2099,27017947271),(2100,34156178102),(2101,14664681468548),(2102,14868144796296),(2104,41759374),(2105,28507736741),(2106,7226149638835332),(2107,28507738309),(2108,2254762353580395565220),(2109,2310108440176128020),(2110,17626460667534),(2111,32946903764),(2112,605636479055425428813844),(2113,14868151087752),(2114,16383207118025),(2115,4402417356131045948),(2116,65923812),(2119,15146918431385),(2120,81550),(2121,8988539559706807),(2122,67224217),(2123,2226964444595749474980),(2125,4620674969231262882),(2127,66942642),(2128,6777926182836940856),(2129,1211282129203047132136610),(2131,10351221367918095),(2134,17555867406990),(2135,17624588190377),(2136,4294759446740548746),(2137,4186670233060145193),(2141,2898338761752728318997),(2143,6482798017280049),(2144,3500820990655270020),(2145,8635867705732787),(2146,15490519745695),(2148,27025822361),(2149,8494304916230792),(2150,7634449879050),(2151,34426680991),(2152,4584082397619377831),(2153,67224148),(2154,128660),(2155,49102483),(2157,81555),(2158,34410420905),(2159,25949459073),(2160,17691025178801),(2161,28639063705),(2162,4293912471106777135),(2163,17624968768060),(2164,3909869935545871),(2167,4511930544058388),(2168,17624591612111),(2172,34284612289),(2173,33612203679),(2174,30106267768),(2175,34139075191),(2177,8952248132759136),(2178,8988677405264034),(2179,12673878489058825),(2180,9024754724996258),(2181,3735817413582200452),(2183,2051487104609281730198),(2184,125635),(2185,11840182600223),(2186,125603),(2187,16524002021513),(2188,12393708110520397),(2190,8213862748890262),(2191,4439755275993715350),(2192,32932195507),(2193,67224277),(2194,7894105629966401),(2195,7894105629704243),(2197,17487018132089),(2198,8947705533481502),(2199,12803054531609),(2200,12803068969530),(2201,15418168782906),(2202,32140284584),(2203,6203733590430247),(2204,17555863729839),(2205,32123738283),(2206,16105367754383),(2207,31326309001),(2208,31455796395),(2209,8989219225161359),(2210,24206461149257),(2211,12393708111568457),(2212,16592452820682),(2214,34426713239),(2215,15487834337940),(2218,7015973801487),(2219,17479759331903),(2220,32123213455),(2221,20149464254540),(2223,20079519484425),(2224,1164148211437266816518),(2225,12393708110519885),(2226,15415752863784),(2227,14177456166025),(2231,2069753493177038569512),(2232,4440864526978569),(2233,10351839440555526),(2234,9292596612697092),(2235,8952249625698989),(2236,20218434833935),(2237,12674015933009960),(2238,4617465059608908327),(2241,16447352950406),(2242,8949633572700735),(2243,10351839440555529),(2244,16386830994574),(2245,16035036089990),(2246,12530342776457),(2247,15828877659785),(2248,53577388),(2249,7858231926880297),(2250,7893273884278830),(2252,25028816324684),(2254,31320526473),(2255,8385998717784711),(2256,16036109831814),(2257,10311773024685060),(2258,3681492463885779519),(2259,3176519818316635687),(2261,16036111405223),(2262,10317281478887464),(2263,17487018132088),(2264,30645766805),(2265,17475181265439),(2266,53565575),(2267,16867604926632),(2268,6556823272062495),(2269,8315765919873081),(2270,26268053302831),(2271,30254925972),(2273,4583130353959238725),(2274,31326310597),(2277,4259643996797229732),(2279,16524545476781),(2281,27694538377),(2282,16591650660033),(2284,59091651),(2287,55674485),(2289,26267917517371),(2290,17555458440846),(2291,4294759099380866698),(2292,7317582353863036967),(2295,30256766665),(2296,8743634108990),(2299,2310108438563426872),(2302,22588495497),(2303,34150089337),(2305,17622435721897),(2306,59089049),(2308,8988949989127855),(2310,26887659145),(2311,28641955993),(2313,7083486392946823),(2314,46170681),(2317,67224272),(2319,4602519490029769378),(2320,13273320775538780),(2321,7507624615810182),(2324,32252150303),(2326,64072345),(2332,34284602040),(2333,4294019060548591274),(2334,64349349),(2335,13767695733380)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29656,get4 s29656 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29656 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2981460b38d860b487861f39a2a8aa9b551f3c7be1e1828a1eb47bf12584a267e47af0b987ae1ef887283ba24626847bf687a2aa6d247af66899d65f399791e1cbea2fd9b510b4e0c60b382d26769a2a72784a22e886d670a87630f093a91b5cbea38d877e30a90ce14642d3055813a0b782d211e866a0b986b21ae80b681b46bb08499c91acdc56084c76a084466b3df828a3ef8bea49f9c5d0b4cbae0b482e6482805a50184a265e9a1e67c80b621c87b2911a0ed0b4cc6a3de8f8a422908e0b484a26898bea8bd8c2a2078ed626585532438cdd0b4cf7e3ef96ca0a2851a2fa877e67583c270942cf0c382ce0b4855268a9c7a191e2f279382e5154c4962fd830e0a282e68aa9a1d0b4db4a67e82e61288f7e3ef82d10b3c30e10399ce0b98f7e3ef927e672414701780a605199da0b385526d584967188eaa49f8fc23ee8f823c9908a8b99e921ae45fb86d804d154e0c604e83d21039c9e2e885fa2bc82922689a962078872016a2f627392550b3c0a667680ae017a0c636180960c39d266d59c7a0fc84960b99c2a3df877e27e4147017a0c6029815631a8552046814611e83361ef86462fd828a48280020b3a2e5051e0c60468bae05581462be8af20a489a2207866a1ac84965b290b65e946b36d4830a191466b0c3888a6a299a249585cb2fd84960a2414783182de046815604e85ca051864612596ca0ff85fa2c046476d299a221c855b7f9a0a1051cc6a83182de17c813a0b98f7a3e28f7e777908a3cc8fbe12a88da3a2855a64599a22c0826a0519e09172cc6a055830e17282e63de8f8a3df9dde4228f323ef84aa2368e8a15699a2222862302b85ff81a8109046c13a13983d203085fa2a88afa2bc811a42d8eea2a18ebe305835117ec26a0b7829646e822d17cc9ae6364147051879a06b455301780a68318d860c3809617c855211e83370cd8bf60a282e64829c56000927e3e8a2e50a2cc6a3de8f7e4228fbe0a243376d283366d145f30c38c6a2b38afa0a49a8a4958f7a3df9dde4228fbe3a2855a3769b5d154c30e055a0c604e82de17282e61548f8a3cc84a9172d9ce6d28b0222280ae125a0a245b9ef2582455331a82e62368f7a3df9dde4228fbe3a2855a6449916154455b2fd84960c5851a7bd8ce1154c156831813a6688b02222826a8289fde7824097361813a13980c27899e860f18095029c05e029852b0578085149cbae8ad9185133c79a51c44ab2eba3310f4c4e61eb40a701780a60f49ac66f29bce6f18bae4618e8a3e29bd2423a2f6207883e74f9bbd0f4c05e0298d861e082131e69469046df6a0d040a70298212046430720788368e29c79084c09a0849bc26b19bca01491863e190223d0988e6efa38a20780e1084c09a0669cae7249b0a01491863e190223d0988e0389c7e207a389066d3321258305046c05e029a0c60469ac66f29b2a0149bc24618f863a290223d09bd26239bbe8e29d3a2079a620668af6680419b78983c61719ba5046c05e0298d8e06683d20849cae6c284aa04642130298d8e08484ab0f193a9084c05e0298d8e1148212046a38a7239a2a7478aad046c0520848bae461a38a3e1881e3d08af6046419b01780a6363a0c60669ab66d580522eba01611ccef2536419b04e819911ac79a16a412b4bb85a9029c0a604a805d0b4c782149412b0c3812a6b19bbe6f29bce01492562eb87a631a8f8a4308d9a79182fd04ac12a72b9b064cc8052793925504ac12a6c28c6a2fd933212582cf3e79dde4248fba0a2cce23b78519029c0a64ea80a60b483d20c383c60b38c0e0c3805e0849a020bf8bc2024830e6ef998e6424213014828a2ee8212046c11a68242d3029805e0b49ac66ad83c6114dae20f5c77e1e494690b4c0a601780520b49b2a6d58bae1e0a0150b4c05e831813a0f184e67a18a861e4805e06bdd6e53640a701780a60b481ae0f4db2a6ad9b566d699fa0e9d1860cfdde664141af0c3805e83182de30381ae11e833e6b19b066be99f614780563f08f3e3a28af66c3881e8db433f11e80520cf92563df8fbe14783a62f082fd0e9c47a3039bbe6489bca6479bce6ee82e60328eaa3de8e8a4229bd233a890e317811688f8d16387433f0cf828a08482fe2f087926e99bce6ee8eaa1d8922634597090cfda1e6809a2e68683370b99de649f41af06b9ac66c299f60bdc4a24e141af017a0c601483362e48bc28af82f63df8fbe06b82fd0cde356303813a2a1805e317898e45d42ff6f28e8a6f442f768a8e8a68c42d38319e260b440a701780a60b4db2a6ad9b5604ad1863df8fbe1e08529029c30e01783c6029812a0b3dac66be9b0a6b899f601599060248fc23cfa2e904ac12a0a2c05271e9c1e6ef8bae046412b0b98f863d08bba014812a02480de084822a6e942130b98f7e3ef8bba0149906805877e70b412b014812906bd906719876a805412b6829a02046c77e80540e726485aa4ada145029c3c6017a0c604e84e60309e86025cf5e2a1897e1e485a9) (ReplayFast.packedGroup 6 0x640800a0d5a0c60b39b022fa839a6b882fe6bf817a67d84a22448ce64228fba1e0852105ec0b6019813a05e8105084c05e002835683183860df835a0a2830a6d49b3a6d5a27e6d282120cddd2622280ba044a12a08f899258c894d0c2c05e831800a0a2837e0e180660d580b60b38d867289a26637994670982fe72289120439d1e52c42ff02d806619542cf02d805e0028356103a33a3639f82019810684a972e3ba428b0d68386019835604e80ae906810605e9b526d5a27e2229b4a084cd8e0f59b4d05edf8a0f440a700280a66c2838267740a700280960468c0e0d5805e8319e260298d8e05e9b066bf999267d89664679af905ec356789838265e99d212889126728eaa1da8cea0b38521046c11a664839e6c0411b0e1838267540a700280960178356029811a6c199920e79b023038e8a7a39b0d046c0a6017800a0e086b9029c05e029800a025835683182de3618c0e0469b0667d84a26bd8eaa1da85223ee908a33a890e3a281166c38bc24bb8c5e2638ced046c05e36180a600280960d5a0c60e0808665e84a20b799ca3aa876a046802e00d817a108833a15f99ba16c99e21338bc24bb417b8d59f82503411b303a3420d29aa613340a700280960178356831813a13983d25a180c20d282162d99d02113409744b83820d699a1002c00a01780a666b80860258d8e6f0815e6f29bce31a9ac60469a027a29b2a05e9bc689f83ca6ef88d65c4417b6f29bce2eb8bea13a9bbe05e90ca7aaa2f66f4881e74f417b6f28f7e48282fe0169d3a698411b2eb83d66efa27e1569bc6207a2f63a290ca6f48f7e74e920a0169a61025c0a600299ae0199bca6f38c6a6b1811a0259a0205e8d866f1821202d9b2a1319cca202890e2078995084cbae81b85fe6ef881e0c2417b0c3840e6ef86466ca411b2eb88ca23e8caa7609bbd025c0a600299ae02b805e0199bca6f39ac62eba06e6ef82e63e2908e0bf8096188881e222a2f66f1409700280a666b805e01980ae831a06e6ef87a66b19bca2eb9bce31a8d86025888a2f09b2a82890c28358f95002c05e14a811a363805e029800a6c199926c28c6a05e9ab61fc8bf61f3417b4ea83c2114400b017811a36380a6002817a0849cae7249a2e4ea949e2359c7e89f9ca25f39b5a0f09c2e38d94d9084c05e029811a002817a084828a6d59a2a2fda2a90a2c7be31a833612aa27e1e1828a48280021478fc23ee8f26422a2e6339891267e44ab31a84aa1729b4a7a29a1d0cdcbae1ef9b4e6888bf6028828a0b9920a71c805a89f85f9084c17a0198086363893e831813a0b780b601382127239a2a128891250193aa52c84220f09dc27429c621e49665084c33689f8212128849e68642130b7813a24f806617c8bae19a920a000800608486d64ea851e0f08fba6389a09084c21271745f32eb80b67229a222fa84a20a286d64829c2201683c26a39ef204143370cd85f21ac84a268984ea68746b319a82e61ac45f37229c726888bea0b984a20a243370f293a905ec066363893e831813a0b785f202b817a72b9c920cd9b5a0f59c7e89f9ca2156881e21e880a11e8b0206898f2842a01a2889a41156c06615643d7235949d0cdd3aa0f083d670b417b019a0c624f8d8e05e833689f87f21d89c9e6d5880a20785591fcc4966d3a4362c994cd1d8cbae31aa27e1e180ae04e82de0a2920a000805a17e94061d8819e2438ce643d908a3c98fba8b9927e6d14763065822e75c9a5e6a4881e20245fb7229b4e6a3a01e74e8e2a72543370cd9c7a6d582e612586490cdc4aa1729b4a1258335172c2e623585ca6d3417b363893e831a43605e849e1d8a0c604e83d20b7822e70685c66a1417b13996ca1eb97a5002c11a02999d267699de002997a12889121478fc23ee8f823d3920a000800605e400b029805e04699d267699de00299a2021893e831813a0f480c20b7815617e44eb20c8895002cbae31a82ca2fd849613a828a235920a6738002002805a8b999863e49d3a4208dba67847af0f08791046c05e14a811912ac4aa43690e27778f820b9920a6d280020b4c4968b9414776084a9046c05e02981466c299de019811a68b82d23619ca21fc9b5a7d68bf23e48f7e1eb47f302da06e71f82e63df8fbe1fc88071269c651fcde9e71942d30c3840e71f9b5a0b98492192411b01780a605199de83180660219b0a0469b5a0b48622207888a21c9ca271f827278342d3029814667780ae017a0c604e80660b78d862229d268288c4231283f2835a12a1e882d22de9ef26a68dde46542d30b780e5046c0960464147017808601780a60519b066648c6a0b499f612887f23619b022e586d66b887626ada1d23bc9a4d1fcc4a2103888a6ad9cca874890e1df89926b8a12a0fc81110b4c1466c18c6a017a0c60b4811a6ad8bf612587cf6bd8eaa49f82ce33842d3029814666480ae6c18c6a01781568318d86025888a7499ab682883f22fd849684a9ae2264877e243851a33982cf4248fc5051c05e)) (q (ReplayFast.packedGroup 6 0x4a80090a2df7a84d412b1e68f720b3400b1e6805e002812a0c2828a34383ca2bc99b20cd8d9684a8af266c81120cd805e7eaa2460dd8af23428d0e10643cb0f797a10b3c3d60f2428b7ea85f60d58d0a34386460a286560b383aa14a97a22bc9f7689181224fe93f64fc8c9250246571df9de1191cd0a0458d0e0b597160ba92ed17dcd4e90d87820f2430b1e6830917cdd922ec452b14a99fe11f99f914ac48680144cf65e848666a441b7c698c609a9c0d0ddc6ae0df82ce0a2877e38d97050cdcc02106430b01787820aac64651c412b002805e1e681290a3d69e376412b04aa12a0aa86ae04a8af27dda24684a82aa0448cd60cd8d96046897e0a38db60c296f65bf96f25c186ca5be428f84a8af208c859e0a381b617c42ab04a8af2831813a32582aa3438d0a89da3962318e7609d8a067fc42ab04a852a04a83760d58af27dda12a8318336365897e13383fe019a0a2042802e195897e133813a23183360d5a12a2bc8b121a885ee17d8aca09da24634b847a1e094227299b5e2fc82a9195d94264498ea2e6995517dcaf284a8ac617ce24670344cf3258c1286843772bc9f7684a95d20cdcd4e90d412b831813a32592b616a8b1a3438d0a89da3965e888c639d82765a783de04a837637683350f7c3ca14484cd0cdcd9616a95c68318c96343a2768e58d0a0f781020ff85f683e83d60cd43df16a9eae1a843770b78c4a4bb412b7ab8d0e0b7a12e4bb40a701b98d5002c12a029805e00283760f745cb3a29bd214ad04a2988dd90f7dbca3a29dd66f443776f283de3ed837606b43df6f284aa0ddce8a6f48bde14aa479039c0e63bc8ef662e412b04a800a3619abe0f787a104acd86363805e002837626289720458bca0b581290ddc00a36180a601783760f785ca84a86ad172cbca0f7a36201785aa4ad85ca2f283de0b58c3e7d0981a1a745cb86a85f10ddcd862f28d8e6e985ca263a12a19a8c5e0448c0e66b9b2a0dd865519acd860d583e20ec99ae195dbce6ca807a22a9b6e8b88ede191ced651b462313397021338eee5c145cb3618bca0b585aa4ad92ed032cbf68b040a7017800a03285ca029807a0579d89029c0a63ed82110bec19e0be9df917fca1a2ad8ebd17ed40a3bb940117cdece16a45cb032800a3618bca0579db10f4c1420f4447311c9469156c23a1e8451b8ff98510cdd4225879a310c2c76a85f40cb0c280ca002805e361833601e88aa146452384aa04a044451b146a12a084451b04195828cf82ca50143370f687a236183da084a2464e88dda7299c3238d877e61b430b03297c600240e75319861032c0ca002805e039830a0cd99d613fc37266843370e7836e6d4430b017800a032830a03942fb02f819d039c07a22a833613f82ca03996ca0be8d85039c07a22a83360b284fe0398d8650144eb5ed8eee5f040e701e88aa0cd83de0b284fe13a8fb603944eb1e897a1114d6ea8ca97bd0cdc07a22a84ea36184520cd93a9114d9aa67699de67599a211484ae2e58c722faa3d24238ef230a43370cd8fb613a8d8608444ab895a35d0cdc07a13a8d8612a88aa0cd851a812a24676b8521146cd863ba851a076a0e6148433701e813205882ea13a8d8612a88aa0cda0e649d87ee274904a3ba851a800852b8448e0a3af433736183368df852337693a27299b5e72c9c826e58b9631c883e22043373ba8ea6146999e37693a20cd451b84986a113ac4aa01e9ef9133cef23bd972112ac4aa36184024ea44ab1e880e5114d9aa67799a211f851a3f08fba3c9838b7699ad5039c07a0e280e60be438b1df99be70b819a6ce40e701e8bca22a82d651a8d8e3138c4251b80e63718ed60e283376d79cba8b89b95039cb56376a24603940cb032800a0cd805d0f5cef23bd94d10f2d46e3bb94650c2c07a0c2438b6768e8a67843370d5807a7e983361e683890cdc76a0cd438b01e830a36194690dfc37e6758396709437f0e7839a66f430b0d582f9032c00a01780ca0c28d864ea433771a8e8a718430b6af80cb0ec83aa03242cf6829c2a3c79b750b2d99a122848668b428b6e29c9e3c79a25032cd861e880a71e09469002c05e14a80a60a29bc236380ca0199bca6f38c6a6b18bae0b2991e648800a0d582ce6caa26e0d78bf66f19ba689f979608e9bbe88e87a601888d632a90da4388b4e764928e1f18dbe2079e2e6f442cf01780ca019a0c604e828a24f80a664799226b1800a0d582de02d82ce041810e0139d2e6f18a767bc9c5a07e838e23486126e9428b03280a66b1800a0d5828a6caa26e0d79bc66e99d2602b83350a2c0a6032991e6489ac600283560b382fe6f1838e6e940cb02999ae01780a68319ac600283626ca83926f1838a6e98356789992230380ca68082b26ee879a0a8876e4d742135338eee536417b7bca0e9029c05e021815e002835602982126c1817a6ada26e0da9b026b8a27e6be830a0cd82890c2e27e6be9b0602b9d260a2cd8e0f59afd05ec05e02982126c29b0631a98fe) (ReplayFast.packedGroup 6 0x9fc94a2518a0e2a78b31087d48a0369341062d32e4c340e74eb80cf1699349017cba22188f3500cc05e007c032033801e136841a06280e6351828a106801e0398d4606280ce00c84da030854616a9f820d48b523068d6e35184da1b288f68228ccd039c0e6062c0ce106801e00c84da030818a3518d6e153854a5db98f62d48b663068cce37981a6068821609f418b00c80ce00784da06284f263d9f8212a418b00c80ce00784da030841a15084aa39783527e081321db401f00c80ce030801e13c821e062a3161e680e61308d91087c032033801e13c821e1728469087c79a00c80ce00784f221b841a00782f200c80ce1e680c20b690868d08b522db811a3458ee5007c18a00c80ce03082da087801e3d785aa4ad8d0a7e0907a0d4401f08783de062803203380c20b6841a04c87920f1868e07a8eb20d48d922da8b6e24095a2007804e07489e9007c01e01d9acd087c0e600c80ce030818a3d7841a1e4868e0d48c1a3ac88f616641c31ae84f9062c0320b6841a1e680e616a92b63458cba02140cf00c818a03381c20ee9062087828b17285a9087c0ce00c818a07083ba8c6841a2cd80b61e984aa1149176152821e404861e041421f02d83ba8c59062156866a216838e87241c300c80ce062821e8c78c128c6841a7e081c1087c2ce03387ae00c40cf06280ce00c821e1728519070c1c2114421f033818a00c82da1068c12643834a00d821e351846e155421f89a851a08787ee0b3811a2f59cdd087c87a55940cf03383ca087803203383b60ef8356062841a13a84aa03985427e09d16332843e17d866a8728e360f5421f033841a3518211033c18a1069f1203382ca17e40cf062841a7c48032304821234e8d420b385fa133821e1e8868e0d480ce488889a6cb883e5208eee522421f0a29bc5062c21e00c818a1378d1a0b6841a11b853614e85aa0d3a21232da36914dc0e6087c03206284de34682da14f853608780b60d384a9187c6921e5421f062853614b853e20d841a33282f2241890222695661ac86ba221418b20d847a00c841a1d2879a0bc8622046887e22580b6019a02e3948a7603985aa20e818a6a98d9223482fe8a6821e2b186450c7c61e0c74897637991d1d2c2ce00c82da084851a3439fae3468eca8848aa28578a121d2487f65199220e1990121ec2f2046486f7e085a920dc41a21e8d3a35988362ef8032146886e21f487b20d841a7a6803120dc2ce00c83be21e455b6c299f612e9ac10f5c8ca241883671f9a1e12e9b810ddc376258895a612428b68984866e241c37c482c900cc41a07083d60848d0e342855a00c8cba32d971500cc3d607082123428d0e156841a35080325588cfe31f8289156c3d60708212343841a3519f1222544fb72299d220f9c710f5c4aa10685aa0f581c111fc47e1239b7d0f5cd461e641c310681c20f59d1611243d70f584a911ccafe53b43d711a81c21068c8a0f543df3f68419070c41a3f681c10ddd84e2559859070c37607083de11c84e9110c02201181e5070c1c214d80e60f7c1c20f2c54e0b341c31fb81c2025806611082ce106855a13e83ca025a3265e19e9688b889e30283de26b98ea64799522529929227de96318888e88e41c3110841a11b81c27cc8b664bf41c307084a505ec15205e44430b3844202584fa019855a146889e7d19129227c44213e889714a85f9110c41a0b38d6635b853e15284a685984722c9923e114806624f92ee3b28cb62848a2a8da9b1604343df6f08ca26d343cb0f29b2a89b9bc5025c3de0259b2910fc43e11048876228eee621487f14085c90e8d8f664382cb0b29f390dfc37e6f19ba60e899ad216c0b6216a02d046c11a6b199ae0e49bc521ec3c61e844cf13399ad0ecc3b2222806e3944877128997921bde2634682da4bb485b1a4a319131c4c631a80c9213d186026992520ec5aa34397a120dc83e7ff9a7d209d186273a20d206c0528d191851fcd79608ea23914ac52a6cd45ff38d85fd1fbd3a63bb93ad0f7c0960f79ac51f3dd923da47c70d899e51efc9be6a6443f305965a10f47a74189f828c6478300a9eae34b476f7f19f6a3ac441b1068212017476b0cd9e750d7c35e7129b390d7c35e0d8919a6b8435f664835e66f476303096d11b5d6724c646cb0308f5d1aec6ba71d884267346bb20c883667546b37229afe0e499d1165c5961719a7119adca26e284ba68944a712989dd195dd1639c44433af9a82110434f7e0907a0d344a712983660de9991191c2966f8950d17fcba20e4a35a3cd45f766a99de12e9979129db0267583626d4447317d84726d684a66e445f76df9c6612b9b45172c5fe2c69f823b28a1280e44c3906897a8e944b73768be511cc4c212d9b25106c00a01782ce15280850f5c12614f85a9002c3d6002805e1729bc90f7c36266b43d71e682ce01743cb0f2835a0dc9b010f2dab60e19b510ddc79a0b3400b002805e1e684710cdcb1e7e6430b63c82b10adc45a89d412b63c82b5002c05e))) (q (q (ReplayFast.packedGroup 6 0x7ab82fa0068afe1a484aa15bd5d6178834510cc1261a4801a2bf82fa3b4834615b93710d1d5d654080fe56c41270be801a7ec856210c834604987990d1c6423b493722bf8afa0d1959a1d1892a602960e5fe44330068afe0be883610c879920dced23c098ba4dc80fe625446345d8835006c2fa4dc88e6088846200682fa15b84a923cca5e5d044ab057879a15284aa034456f0be8ed2114c15e034c22261c401b46982761828b1a39da13e385825a00699c6185856e1849c0e05794ee2a68ffe5a789369118e4a044893203443475ee84524cd43430d183422da9e3910bc42e42e991a08e912204148e70be84621a4950257588fe178ced23b59eae57644630be8276182815e53b814e55384560558462116879a1a98ed2178883725b95f5178c1aa376824608f85e28d5842e6328a89178c1aa073824608f823609d954e46998d242e85e23c38e5635c8d4a01387425b3a3ce90994d24dc9426535963a0f7474309182367f49cee36b8daa7a88149178e13e3c085e273b42fb1d084221b086d269a8e7a0be9f6a239419f10884f604c9a6a2aa804e06788f22d79dce11d42fb0be874214b84221b4895e1848692186856e185a476190852e10884f669a827605781323359b9e2aa879a7038ed23c3819e34482be6858836295896687e48375b088365a8969a1ad9dd90bec742108852e25786d2184a4761868692190852e10884f604c8cd61b08ab66e78aaa1e68f0e34482fa28ea1fa4d189673719651257c742251c42269a86d21b08e7a239dcee53b419f1089c4213d8d1206747431d088ab7da9fde25147432398742257896622a869287e815e2b68a5646986424df935245893663968df2371803e3ab9dda0488cd6336895225889aa4da93622c58802747a10a1f68a6604c96ce083a21d259c95e1d098a24dd495f0af88e71d086924c387421a4864225793464d088e64c6495f1d08692628933d251c60a1a947430498741242ceee257412709d890a049954d242d72a53b443309d8e761b7812710c81251d0c9463a9860a19086a606a815e1d0951e259890a5b749673b6a06245290464eb8a523fb4743190874250b890b3b68a52371a1424419f0a81993e61d193551d0ceda1908742502890a4de47433808eda2b68122518960e4ca892e39187421cf88d6588495f00495b5251c60a19086a606a89464ec879a3c093a9251c94650c851a4df94e250381224019e1604b49471e68ed23c0942a04894da37e9fa24418fde50190064dd492f37c8e5a3b58dc29109fa124ac1f61d09f527e4492729483dd242c1f64409f91239ca520d2442f8c698cd006c04200a801a00e842d182c60a07a9dd207a860a298869a71391a6150868e901827620b8df6826815e3c2954e10894da2c888e6241d35603f941d239c6422378b220628a5e0f793521cf9741237cb220ef460b86f860a07a88a72be9d025bb9af1182c69a87e868e1a685422378642239860a07a868e1a688de24288e64d58a523fb911642ba09a057814e45791624d988a68b1a4464d8936a29980fa86548e724980fe24188e5249c2be4c78a520f7a365242c8de3c3a1b9182d5025ae964a8818a5e396974237181f23fb8eae1cf9106335962a3f79c42108830218286d1241ca5e53583de05797f1237c8de4dd869a87e8e761b0869a1a38642914890607b8a5e03fa13e158815e5ec97f21cecdfa3fb873a7e349071a688ff03f88e705795b1237c54255a48c76bb96e122fc586167442f469842d22cc02e820465f1979fa122aceee89648a7258a289227d38e4e2982e4eb444711195e5214d90e8d58d850e8d0d60e8453727c85365e341c719e81c513acade21443cb13a83c90bfc3c20bf480b0d98809226c07281b45bb2faa0710d3ced60d3459716e8595225cb968bd489339f88bd1d8c4e61d846cb13686c9029c3ae02948872e28cf907fc35607f487f0de99b521ec6ea7bf486f0d89c1105fc196045817d10ece7e10e401f0079bd5218ced2007485b258945520ecd125f548375a3895e5a847ef0b0937518dcf0218d47af347819677047a302180ed1e4cef203f42a71ce82a51dbc8ae1fe895641f904223746b32b986b11d2c2ba4d946b31f08a423739892270466b2b983c5191c8ae255964518cc97e90d462329683c5187cef20a245fb3b78ef257845f73708ae27e886323f543335938331173c06615a41c72978ae2071446f11b949d02cd14256f80b204241c7071a0ae3d8803d10fc43e56e45ab271812102cc0b202e9d51155c5564c9459b2c88ff5156ca72841455719e946d153ca72836453b63c9cf10ccc33259f97e513ed4720f2c3ca4d743330cc84f914de2b280d44fb173963513ac71e5af44cf0ae937d11bd4da03f937511ad31e0ae935510fc2ba5a5441b0ae93750f7c74219397410f5cd3e24f43cb1cd94350f1ce5a37c88924b843bf52980fe4df434f2918dc22b889c90d2c7465d042f32cc8a2e43b42cb2bc9cf22858b310a2d3420ae9379) (ReplayFast.packedGroup 6 0x49c4f64dc84ea13d834607c8a5e198812603fa13e6e78562057873a5ec4347057834513dc4f60af801a4bd937513dc4ea13d45230069519146c4ea87e44f71d3815e0c98909132c01a13244eb006815e13a84cb06784ca376846611844eb91690727c0a22a888829d132c01a067854a5d8827639d84c9118c59e79c8231114c0fa539442f750828601386da15e95c9089c67662c421f09684f27f341eb47c94d9067c01a1e340b38bb878d020e2160c24013004949d006c0b2152821e006819e10b826a55a8b1e07a8afa47882967da8602089869a114864208b808288a84621bc9bfe6bd85b271a44634a588f24a6445309a8afa0a59f6a08b91d247591de60b91ed10bc21e06781ea2be826a02c854a55a8b1e00691e20a59f6a1e6822e02082de11d8d3e6fd842e49192721cc923910bc4f645e419f067821d089cf0a901421f02c854a114821e08986921a380b20c9842e057846110bcb228b2422702c801a190851a07a869a08984ea1489f7e5ad96ba598964a3b5842d148cb2217da26513acf0287c84e9089c22614681ea1a680b200685227df8125148c64289882be15b422714681ea87c80b23c08afa1a6801a180812689986f22188226499451b08780b200686a62c3851a57e95f657a982e57b451b22796d6569972113ad35a4c393561bc85663f2886270281222be86010c9c54a55a421f0c980b2152801a057821e55a85223b5937a3b4851a5288af28ea914e89194b613a9489148d37e3b4851a5298af28ea914e89194ba52384eb1918121087c4ea19086161a4956a0d5818a1c894d24538f0a14886f208799e51c8ca5e0ef8df25d08a7e1cd8ae64d9461713a83561a98b0e049c12653444eb2c8872219084ea1a4956a17dc56e2c8a1fa0af957e4df456f4d0957e4d144eb19084ea50b937a55a9bb6538429f07687da0a744eb2948ada55aa1fe29f43270c980b2152801a057956a13a944e3b5945113ae25e13a84533c287990c9c0b200684522bca3aa4538b0e3c28a9655d956e0c9958689195721fe8c262119579114c0b2114801a5118eee513445300684521a4a265114c54a006815e13a845250444eb60f966203f9825114d56a513935a2499451089c5661bc9c0902cc0b20899f8a54980b27da966a2be815609a82960538a9a0578b1e73c80822858a2e28c9c4e2f398120cd42270d580b2067df6a7e286a502cd4da08980b21a3856e0678ed289193a22bc8ed22ce8952812a24604893aa05784e9067c56e297822602c868e1a4801a190819e87c944a114934a4ec87365d044534dd8b2203f85f61bc845117dcc26527898252144532978b227fe83be2608112318948e03699d5067c01a15b944a0678121089c01a15b84521c88225114c5f65ac845217dc2be4dd456f02c86924cf419f398856d02cc0b250b80b217d819e00686161cf801a87ca2463b4944e1d08e3a5b047432be801a1808e051cfe2463b4a1f256195066ed95e1185c0b2067a1f9089ceee60e40b350a85f62be819e00686161cf874218081f28918ed287c8a6237e86424c08dc64428fce7ba935a15986f25569ee67f09c0606f82262b9a0d266e80b25a6474387c801a2978fe20f794511cfc5f68918ed287c819e00686421cf94f210b95091cfc5f68918ed287c8b22067801a03f8fe255c958a26083de296956d185c6160068125185c19e006864237e906a89945f7067966913ad49e5218c2603684e9067c19e916999e7c081da88aa2222f6815e055a0c20a7e0ce74b419f00686420678b222bc87d684a8ed21808dda0a785f6185942d180de7218045f717d8dc61bc9c6a6c8935517dcdfa1bc8fe210b85f65ab429f51394124d680fe0488a460f7815e60a419f067829d185c56637686f238194be701429f006983a185980a89396b662986f209987262b88dce218829d185c6161c8c6f22184617190942a37e86f23f885f65a9419f185819e536461b40f8121185c01a512460b3c38031178e22a5f8456f1bc8a4914bc86272a44f71ca872250344ab1bca1cd10bc72a55689f65d0419f60b9429049d4466aa9371006c12610886d269a852e469801a18282760a5815e1b081b60558ab65539f6a1a4861618686120679c0e13d80c67544283291917d049c01a18286420499ed67f7828250691a62889d022858a1e20ba18a2bc84aa0a5904a2d78b6e009916e0208f0a315842e48b923248a960e1cf9429049c01a182815e12a81262bc8c864ec934a2c893ae3b580fe4e644ab2bc827605582961e284561b481b657f41270068af2321815e049879a3b48f0a12a94da2c886424dd8a5e0d2c0fe0d293f512ac8de538443303f95410becdf23b5a1dd049c01a0578b2204986921e68ed206241270068af2321814e09d82960578b1218286a69028b0e29c81ce08d823e23195e6469845a7bc87421b68ab639ea03a42e9e6231840d37dea09d006c8aa0be801a14b81261a4815e15b879a3b480d24dc4127251801b0be93720498432)) (q (ReplayFast.packedGroup 6 0x12804200d92ea3198ad64b441f71c6a06507ad1ba47081620458cd60d18d0a371818305791aa05892b62e08b5e37481161ec9cd60609cda2ae897a8e141831ec81624ad8b822d78dd2735847a46a8ada2359ce67c481826e884823a591c9057c15e00f418305892b62e08b5e37481ea0609bf107acf1635a9561058c16246e416f2129305058c0120098042058811625c8afe24f986a05b8d3e1e641cb004a321071c1c61dd877a70a41c76f287726eb418335b8d4624f417f662916105bc1161ec87b67448d4623d412f009804a2e2817e83840db1dd9bb1021c45a1b4403f00f93e20219f6a04b80da4ee93be60b93dd04bc536021c03e03680864d382c24f093e24f78a5204b93be84f856205b93ba19381f64f6873a89c93b505bc03e036934e4f882c24f0812e4ef827639d86de07a81ca75f825904bc0da4d393de00f93e20b093c207a982e4ee86364f640ef09a882a0459f5d00fc0da00f82be03b81222be80864d3916a09a9f1e6bc816e4ee403f4c580ee04881824f0a1c64ee81824f080ee04881aa871812e8dc81f64ef826602193be7fd914a3f98e0203b8122076a45a2bea11e8908566238803e181418303682c60b0931604bd34e03b93d204840ef03b812e060961103bc1c67b580ee4f089c64ee41c74f781c603b93c28f191467ba89fd071d766060c0ee4f080da054ca3e2b483c504bc0ee4f082c203640ef04b80ee03680860548692081a19229d82564e081be4f78df219da0f5054c15203682be0608df205480da2b489ba02181c654a825e7d993b6684938219c892e0be932a77688d606f847254b425f3968dca28f8ad2451914a30e9eea4119cd27b28e99071cdf228f8e6a09987364bc91464528ff230e90467349fa27b2a175060c1c6054c3be03bc1524279f0a4ee80867e480ee05490a6411909e7c293ba38089ba021a37a5809a124e0865e58440ef03b9fde054909e7c293ba021a37a060952254d853e0979539060d3ba05490a641180da74c93dd04bc12e4f1415303b80da0d282be060815a054916645a9f4a4d3418303680860d282be03b827628f934e4f2a1ae848a2c64f693ce20e8182111434b03b93167f7834a4d340ef4ee93be02180ed0efdf6a4d3425f37c90a6411878e1909fa104bc12e4c580da02193de37c801907ae03203641c788980d904bd3da4f781c64f380860368ad28a390a64118df204b891a4ee825e4ed41c707181ea4ed825e0d2d3ba4f780da28f83dd097c53e5cb41eb071847a1d181ea4ee82061a493de071829a036808623393ca25c825e06f8e41097c8ba095824e283912a25041eb07189ba03680864f7861a2338e2e4ef8aee4f241c7021934e09a9f1e7f793ba4ef80ef7fd914a411812e4f740db03693d62bc8086459916a07a80ed036d3d603693c22a593d9067c6f670d40db03693dd05bce3a4ef40db03681c61a1825e05b976a0ae82764f5819e0368af202196167b58296449975505bc25e07193d606780da2bc82ba27f961644d826a41d816e0a5425f07186864f5819e3fa875658341c74f5819e2b88a460f181c609d874e03693d654f8a7274a9f1616987de075961682ea0e1071d3d60678dc21d380da021825e0718a7274a87de0d294a65da9aca80497fd0d2c19e2b8829f29183c5071c0da4f5953e54a87061bb829d036d3d603693c207187d679b41c71f58af214d826a808829619f81be4f78086067816a60d9eda5cf913227f40db4f587d62bca1f23c18c86048825e021977a37684aa54a9766071867a0369d6a90193810d1de663c5429f62a819f048819e2ba916645a81eb09a87f5067c122298819e1f793d9067cb221e840f71bc879d020c652533403f16585be1649a49006cad200f4013006801291c88ea07a801a020801223a9f6a03d9375049ca5e04940f7004819e549815e03d801a23a80825469f6a91c8b220a794da297868a0d240f70048af20538082006951a23a8b127da819e150815e4cf9d628a7820629c87d6902855a5188dda07388c62c0a22e65a98ee18b971e7bc863a16280f602e8e1a383827626590fe1708b8d0c9c2761b740b30559a6d004c0b200483265364013004801a0ef401302c815e006874e7ee8011049c67a5d04083006812623a942a0d18126506801a23a81ea049801a23a834613294da2bc826a0a581be055815e053801a23a8dfa198a1de11b81228ec8cd266581d2020899511bd41a057801a23a846e297866237e84ea38e944913ad4a673f9451132c1260d1801a23a9f8a4cf446f2bca3de04591a620b43bf3b487950d1c01a04988ea2c8a47205781ea11b429f0ef94e1084dbb651141ff0a79f01049c4ca049821222980b22be826a0a59e72055814e1488b1e26a801a7d1a1221e38a1628b8a325499c4e1da8b724a5924249b856607f42131468127132812602c8156229814e1488b1e26a801a7d1a1221e38a1628b8a321199c4e1daa22a118412704980b300680b1049c4f650981260c98211) (ReplayFast.packedGroup 6 0x25f82de0bc8476383819213982de25f8d12134842a06582f211d815605082de00d820e15d42f320382f111dc4760858c4a36242f33108c1d065c42213484e60648d120b78196181862e25f853613a81ca1ab97ee0bc8639181c97e36282de0558af281182662cc96060a5987e181462f25fa409112ca9e8784197072842218381960cc861a13484e60648d1225f862e1128d8918bc1ca1a7897e112862e18c881e902a02e4a79b3e6b999c205b9c3918cc1ca1a79606375846118bc1ca1a78bc2118461b34492ae7ea461704c80c201346072849f6d17dc55619b9341178cf8248242472f09e5508dc2360919eb10d0c6120d045c329a8dd901ac06a04145bf385863d16cc85a51945970a19f35164c1da800430b07889aa0f5830a0318335162cada37c9ec61d7a02515ecdb691694bd0decb962fc837a30b456f2e7883e21f417b1108d85021c6f605e403f021803d02cc0b200f442f10b803d159d7f600f455b224803d152df8600f447711d803d151dfbe00f4543763803d116c45a00f4467119803d055c15600f4457115803d10ac42a00f4427109803d14fccb200f453b151803d14cc53200f42eb0ba803d14dccba00f4423108803d06bc1ca06b81ca5338f1251a94de5369d2a37c933e1a194da532a2465f487d204845232189b9905ecae2373871e396906d056c15a05e451b12e86d50e2ddde0e244f72189cb507fc292577401300481fd02cc01202c442f004842d061c01206144ef004a215034c012034417b00481790cdc0120cd430b004830904ac01204a44eb004a08d132c0126034477004978111cc01220b446f00498f109ec01209e4447004996d08bc01208b4443004a43d0f5c012911420f004820d0efc012400434b004a04d0d1c0127bc42870049f79099c01274b425f0049d41085c0122e3404f004804d07dc6ba67440bf0048a2628780be0a1903a01341eb004853905fc7163d2416f01483622134023072802246041632b68a520f1402305f917a0088162178816e07681be3989fda048417f0728022058814e09d8b222e182d62d882e205b9f023788f16705416f00882c645541633bd80230b782e20088046058817e48386e605b928a49786c64be417f16992f905bce160b682e2085863d058c0221f5804607282d60b8a22a16786a21f581620ae817d058e022457414f39d86e1008c1ca0089181011c1ca460402305391a205891c600881ca01181ea473a40a05ba12907ac1264864047468814e01182ba07aa12a45541eb35f81e9011c2ba01141eb902817f16991ed011d1a20729d2a455402301180225f495fe05f8cd235f81830728f1105fc04600897d257f826a2bc81ca703a40a05bcd7e3c4416307282de0b886d205892c24a6887a1c092727da921d058c2de0b886d2072816249e872a1cd924e7da9201058c2de0b886d21c787121c191fe7da9245053d1a20b782d604b8af22e18b620538a722988de211097e1053cb7e2d88b327fc89027b0412f11d803d045c14e00f404b1b0803d010db9e00f403700482de86040272189c6d004c026004a3b246a402700980121ec999e2c8817d009c0127138a162be8b7a2e088a67d18e8287d4013004812e0098ef24c140278ef8116012804284a802600d8af22cb810a2d78b6e04b8c522e08dd21ec9ce267b9cd620f918904bc116012897e90d80430128116010812e25f83d504bc04204b8b5e2dea39d010c04a04593fe058816e570897601082ca4b5416f058804a4ff8b5e0459cce4b3804a4ff8162004874e3c492da61180124a486ee2e08b5e37487b24b9816e843416301293fe0048b822d78dd204587b225f893e3568d4a73381628ef8122462918e1f087766fa4163045804a25f893e352a3be2d7804a4ff81167338b8237487b27259ca672088324b288d672c412f8c8804a2de8b5e4ff8182331401304b816201280122de8b5e33193fe8c8416304b804a3c2816104bc12e67a92bd058c04a18c811504bc04a04b91ba05881834ff8cbe00f416307292a504bc04a045812e058860e06081cb004803d060d11e4af41634ae8012232a321010cb5e2de8cc201281161ec80261ee80427ae89767469cce24f84e213b87aa0f8964104bc8ca04b81ca4ae412f0128116183897e24f8cd604b81623c292be4ac92c64a8974e7b49ac9058c12e045804a25f88ca2e08b5e37487b22de9cd673688d67398cce00494a904be046012c1161ee81624ad91aa057804a4af92b24a98dc22b592a204b820a437985e45b8f16335818104bc1624ae804b012916e07a804a45b815e46a8ada05892b62e08b5e37481161ec8b7a3308f1a4c192e605b92da29485a67359ce62358b2a48590a61eb812e411930a5f291e507ad1aa2219a0d012c15e46391ba46a91c22948ada05892b604587ba07a893e61789522ca909e7c281f60128dc605892b646a8ada294893e2548b2a42990464289eea5ff98820978ad64a1825a496425f4a0825a494404b46a81624ad8026)))) (q (q (q (ReplayFast.packedGroup 6 0x62d401b50581b2460801a1f58af21a880ee07497d201d80be50d860203d41d306c87d603b81f251b8a5e37e935e3f894367ad946a515860e0579fca517961e51693ee1fe82a6247401b0789a7a0b381e203b9466505918251b8dfa074801a0ef8121078d46e519941606c9d5e37e982e776943609d9ebe078420b7dc9cd106cc2aa0828b2206c815e3fd420b06c8209089c15e004420b69e815e08941e351a81d207841b37e281b1078d4660a58a9e2bf945a25685b2517a0ce0829e2281d41b346081b209a81e20488afa08b8295078c1e206cc1b251a41e303b946e0aa81e200d9469078c2aa51c94660749f6a20894160789459089c2262c8945a51c946e37c82aa46080120488ade0748dc22b5945629d9f8a4d782ca50582060958642156827e23593290b2ca460f7422751982ca1754013916999e0049d3d06ac1aa69e41b30aa803669e40bf02f81b274041e3380866237082fa4ca88d615641d30b3918208981222be81e207481da1558dc669e84fa50d9ed61a880be3c5830a71440bf39d9d0202fa12113ecdc613e9465089c1be0b38dc205a8c3a442822603b9a7a73e9f6a505422706f816a7b6913230e910a5199f4e51a82ce294987a38b9436505815e516895a16c945e86481364e4822651c44fb1bc982e809941611294710c2d1822759a7a8679ed683481160c241078cf8105022c06e02243fb68a88d6687418706195cd0f2c3ca8c284f900dc4320578b2203b85d600d83fa4df45e79028d7e84a45d70aa8ff5163c58e16845d31a7857710f88bd118cb561a7846115bc8166f645670b18161158c8626bf8d7e6c4455b37c8ad23b88e4514fc3263258c7e04b45371bd961d13ac7666f443fb0fe94a512ac2ba03bc1ca4c993423bc84ea4d184aa4559792808931e03b9cf21968dfa0488a322b88dc25dc8a6e06f93225f4a41112ac4aa4d184eb0729326058933a021933d12ac4aa072932512ac4aa4c6874e1bd85f6808931e1a884d31c29c1912ac1ca5e49325112e02269e416311281624d041530548121112df8a112447702b804d11bcdda12a444b0b081624de443f08c81b616743f72b19f0237643c774091da11b419340c8e26064434f8d39bb90a0c2da0a042273b582250ccc53a15943278a0812d015c05615b42fb2b8892d0bcc2da18542e314f85590a7c2e23698215064cb061db418b0dc8881036c3f21fc40b31f090424198e926a7403700da1a600d80b20ae803605780b238f93664de8df276540b338fa12a0578b22062408700d8e3e84a828a3b780362bc9f7638fa12a0578b2237c818a1a182ba4d993628fba1a500dc29e00d80da10c82762bc80863b4815e2c886f602c871e03f829601d8436069817268640b381186f60218ae60a78036057814a0b7874e3a980da10c82762bc8b120c989aa298a41e5a78e7a0649b1a07884364139baa1a89b4202c863e37a82fa36d9ec61c682f258b42fb1bd84320a282fa1d99df10c9c6f62b9814a09d8af23a98b1252f8dda6558aca71a8e7a064871a7eaa0ee6c385a272085d201d965e62b8436589429f036843209d80863b4815e2c8833203f8df20a7a0467c5a41e06f866e75296822b986210a7c33202183262b7829d0c9c3322c88ed202180fe036843219b8e5a2b986f637192de0f1913228e8a5e0c986d23f494fe39e85626de85e50ccc4320a283321c780da09d80863b4815e8119f1690781be0488ae60d343330218432112881e3b4815e1bd86b25aaa41e0a242f33a98b220fd82f105cd4b64de817250240db10c80da1d383ca0bec0868f88289036c0863a9874e057a40a8118d7225f8d6a35fa41e10c80da0be8332376841351886f671a42fb1a59ba9036e42a907a0ee1d380da1a79ba9036ca725188dda0368dda2c486f67299cb26f49c8265588da1d99b426d783727e793ad036c0da70c408705784123b4843e902a04635f8432376a0ee048808606f9a65021c2fa021969510fc43205784120488ed210f94fa396980510fc15e10481221c7843e19b960d104c7fe0578ed210ca41e11d8aea33484d213a8d5635f87128d29baa58f8276104a47511dcea611d871a13ac43e134812653e44d310f866e2c8871e0ae9a5631b44772c882f20ae9621112e046522434f39686f684042fb390834e1d482f910cd7d2008822d0b2d7d2460822d0a0d8c618541931b39675050dd1e22c95cd00dc2820b2803625fa40a2bc81422b085d63349c0d050c45625f80360a081422bc815e0b2912a7ea83d2858a1e225f8d4a0ff90ba90281910a0c282283897e816428325f89422a782822cc43f729782ba19a96210a0c97e25283f63b48a722988cd675382ca18382810fed6da53842832c8828a06282ba1a182810fdc97e11289410bcd4ea55285fa10c428304882824df42cb25f82c909fd46e24b947100dc97e344803609f41970f59e49064d3120ae934900dc036065861a13484e6072897e90286a20fd83fa31381568284037065842a1348d12) (ReplayFast.packedGroup 6 0xe382d26d540730e483820d881b5016c05601c805a6d5807e05582f101fe1b6083405b016807201580be6f29c621d99e0267682a686d912901cc05a04b9bca02f805611e84e61089b56718876678099da0a9a1b66f2876607285164d794363f087263c98315016c09e01699da01880566c181ca02084563de8f8a6e3908e0e29b560b680c279e86ca0839c9e2e88bea01c83b614e9c2a17f9cb601f8c328709c2a07299da25d854e08a866e563407f04c881e20f9c7a23e807e1fa819626840731579d5601c409f6c1805a6768062015847a1369b568c3827e3e4405b015805a035407325f84f5016db060158f666a5805a0188072207888a7278ba22fa8f2d01cc3e690640630159b06723806267680ae037809e0568f660f982626a59c9e0168ba22fa9fe23e2908e30b881e20c810e01c9c79056ccd6015806267680de0279bca09e8d8a4ea83d6015806267680de335809e6f2812e09e8d8a4ea9b0672780be01980ae125815a828881e202415b0199b0608f86966a581f216b940672c9c020568436890427b0fc81ca09cc3ca4e4409f6c182726f2812e0e1835a727809e6d542730d59b063d9826272783666d582da13698f61848279098cf666a5994a653979601980da1099cb635d9e8e07c9cb106ddbca7279e7a6d540df015806267680d770a9b068dd85c60089a9606d82a5018c0566c180d60189bca09c9e7a0379b5670a835e0988b922ee8bb671e9cb28dd85c63699a9643a9cee276a18509cdc8e7278ba273140df0189bca0159b0679e9b5603784566e340df0d881ca01480de0889ab9037c4ae8c38f9a3d0809a0374063143812e6c18382015819a1438cd613980621279c61018dc8e50193863628c4e05783064fc40576c19a2a0159bca1288062676838209c9c8e24499063f08fba3e0908a2d0a2bd09fcf7e020427368a805601899da6c19bca0e084a20208f7e3ef85160f29bc9020cf360b99c9e0c39c79018c0566f29a2a6c1829a0208062019805668a9bca6c1827e7278bea09c83ba04242730e18ba220788728bd827271e43bb02f9bca6c1838604b813a0d19a960169fe2652994e3de9dde8539b5617182d30bf9c2909fdd2635c840e0d583f272d9b5670a877e8744083018805604b9bca02f9a2a6c18cd6362827e0b4815a02042d368a80566f2829a6c1427f04ea27e09f829b02d85b66d5427f71e80660138266020999e0d181226a59c5a26f9d5a72c4083019810a313a02d018c06668a8cd60189c8e24494b2747894a76f8082204a40a04240630159a2a6f284a26c180620d5827e02d815e2269c7a19282e509fc0620d5805668a9b562fda2aa6f240630159bca68a9b060189b56028835a0b48f923df82e671e88725d28111018c0566f29b061039c9e0e193a9015da2a6c1994a6538056676806607284566e39e7e3ea8f823c9827e723829a0ee83ee6d5840e91f82fe727887270a8ba271e838e0189ce90eec3560ee83dd0fbe2f20d9a22e727429b35f853a13d898e00f811109fda2a1159b8e79f8fb242484ba31d805667689127ca9c9e0a68532339827e2fd9b550a6c05667684566e39a2a79f8fb24249f2a72783ee0728066652994e157829a303a33a91f886a223831e7a39ae90a6ccd6142405703581ca6769a2a02480560a684560579b8e64c890e2449c8e35f89990a6ced20248b2200f80ee115815e6e3811e12e9e7e3eb8f5a05d829a0ae8ff5015da2a015853213d8092115815e6e3993224389125b19c8d015c4f62bc803e015855e1159f761469b8d015c4f600f80ee13da436812a24608a8a8e70a9c7a0fa83b672780566d544273b48b3e21843df8bc9b550f5c3c26d543cb1d99c61066c19a6d5419f1d386a206743bf0728f190d4c2c67e280ed0c2d3f250e86fe51542fb3bc817100dced23bf80350b7c57259a42cb14c91190aac95a1ad8e450a9c06604c847509fc0b6510425f12e9e7e244975e33a425712682a21d99619094d3ea00642370728f1508bcd72267420f0309e2107cc5da1779b05078c3d61098351077c44e34b980100ec58215f8e6e36a802e00e91523b341db4d5982e4d641d708189aa0768afa6679fb629a9496077869609480ba21741d31d883fd05fc2863b341173b3a0a67fb40ff0b194cd03dc20e16f403f74a85e684aa40a35a80be00f87d66ea81b102fc2d60b7812d00fdd2a057872e907a40a25fa12a35585e610c8dda02f80fe09d9f1607581ce5e280f6069803e678853666040f710da476579403f03da40a84a9d2a35c815e1cba41e37680be1f5843205f897e83b822e20f85e66fb8766069984235a80fe09d9f16073978a0748af22c481160d181e239e81f20978be600f82ea16186126da836e57c422f0699a3e14d9c8107cc23615b41e38258ac9074cab665d98e665c804a20f817d03fc0f610c87d60f240f774a815e1cba41e17987d637680be6f99c6a1dd81b102fdd2a057872e907843284a8ed21f58b2250894be02194a637380fe)) (q (ReplayFast.packedGroup 6 0xa4840619082de83380f2070948251e947652294620aa40a733c80de3528c4a034405b00b853a04b80a60378d8a016800e04e80be0d58ea60018156057899220780c2035887203680e26c099f62798895038c0e268983a667540e32eb8c6a2fa889643190ca4228f7e338a2be21d40db6b19bc601799ad035c81e00180d66b19bbe6f182e62738895035cc6a3a980da12880d66c08bea80a8895036c0da67d40df8e981d1036da1e68c8dce1f240d73a984a20cf82e67209c7637185b9030c81e0d59ca26f39b0a030a3a603e887268b804e71f843e0b983c23de9b5a7779e3d030db0a0d583fe6778282461805268b8f863d08af5029c05a003853a04b80be00b83562c680063138442029815e052a38a03099527249b0a72e9c7e07f88d61ef8855030cc4e003853a057a38a00b812e05280be11081ca0d58b1a00180c20359c726f78375035cc4e057a38a03588d6725993e07f85de6a340d76bf88d66be40c331a80c26c398fe6be8ba607fa33269487ce43840c32eb8caa4388f8248282e66a2993a07f40a7218822e0c389926c49cbe72188ca0514073165844d016c02e14e812e057814a04e8b1a2d5844e39d82760a3402f14e805a711a15a34280be04b813a01c80a604d8e767cd9d162848a2a3848e0a25291b68c4821635c8a9e5b383fe73ba0be005802e2789e5a83c40a734280a501cc12e04e8d0a0198072029c44e8c48a2a077407307280be34281360b880720fc8d860308b5a0299cee7cd94ee28a8a9e46d40a709d813685680a5030ce76342817d029c09e01380f21a8409f00b810a0d19c5901cc2e239d8136342833205f405b342813214e80be016807227c8b0101cc136027853a01c83fd027ce768a140730b88e763428c4a05f405b14e812e04c8d0a690805a44a820e8f383fe35c8655016c53a04ba27a6908c9a342a0a62dd853a02f8b1a055826a13b969e26d8dde07f8582168405712580c9003c4321f580560a280563bf800e658995a2bc99b21f5843218380ee1a1805a4da93621fe807202782ca6a98c223939355027d35a4d486fe71b40731f58efe01bdd66067405b1f584a9015c00e10c81ca0578599003c1ca1838af266c800e0018efe057945a3a2945e51589561fe80564159d063359f8200640577b69a9e869400f1f5843218740070019cae003805610c80720168efe1838d0e72d81a601b405b015800e01c80861d3805901cc072026c1ca06c4073003805610c800672b81ca1838d0e01c405753680820729c623bc8055020c1ca51a407f2c881ad015c05672d4073069961e68a406f0be9a29018c1b2021805b00f843213380ed003c1ca13d800e71880570019cae1d9875e6f29c2a356805615783560fa83e60ed83ce72799da6d59b062fc809a0149fe22e88f7a3dd9dde1c28319015c7666f2800672b847a13884de1359a2a6d59b8e0a880a204781763d58f523c98fa642f845e2d286fa0c8400f13d800672b994a6539c620039f8a4d782a268a81b27e28eb600682061f88eba069893a342924a28d400f06c844a006400701584666f2845a6e3848a018805a3358006676800e36293aa0eb9b560e29dc5003d7c6015400701584666f2845a6e3848a0189c8e016a19a14780060038fc23ee8f3e0e280e26d588420599c9d018c1ca0189bca01682720168952018806e072807e02099da01c9bc9020c8626769c2a071822a51980ee093981606f812222d946d01fc06e67681ca01f9c2a08a803e03b407f072805a01f939200f80ee0ae84324d2407f01b99da0189bca016807301583aa066406f072805601b80626f2805a01c9b8e122807e0209b562fd80a60f883da7279c2a027a0a25d29c7a2e7838a3ee90c67c8866e30a409f018805602983e272780826d59bca01c9b8e31d881e21c809d029c0826d5807e02b80626f280726e38c76015806e0c49d262078872727809f71e8b9e062408301582d6018807201f82a602b806e6f2805a652994e0eb80a639482fe29d81fa2199c2a2348a3618a9c621b486be1d696e501fc06201c9b8e015806e6f2805a68a811e01f9b560eb8e520ec881e21c9c9e71e8b9e8bd90c67699f0d01fda2a6e38c760168bf678440731168055016c05a018c466015405b0d580566f2805a676839e727845a152405b015807a6f2805a68a83560b58cd601880a60449b560dc9c9e116888a0419c8e0509929018c0560d582ee0189c2a0928356015807a08e9bca0168cd6652994e6e3807272783726d585025c740730189c2a08f9a960928356015807a08e9fa672c805a68a994a6538bca0369e7e5ea9e563ea9c7a20785f1018c0566f2805a0d58cd60e683960da9c9e6769b561168c0e140a31d016c05601699da01884666f240630d5839e6af9c9d016c0560d584666f281320b582a6018805a72740630d5806e56081fa02b810e29d994a653839a0dc9c2a6d588d286d831e200a2cd016dabe015db060158062016807267680ae0d5994a6539d267278366) (ReplayFast.packedGroup 6 0x14806602880a6017800201695466f3400368b9a0231a8bf6015849600040a70038012072812e04e80be005802e342853e355827604a815e0299a026889a1a1d9a2dd029d61e0338171028c00e0148012005802e218801e5519a35014c302005800e2188ea600180520299a360289caa2fc813e48d8521029c052005801200b800e3a980063568f0287080722fc80a668b845648d9b91029c05a11599fe12b9385017d9f60169b0900ec00e218803a014805e356800e218805201780163a981ca87080720d9807715899f66c2825e03c40736899ca2722825e1159b89017c2ae6c44053005800e2188ea635d8d7a3549cbe68d9c9a09780d500ec00e014805e3528052003805e35c80120c080163a9800601280726b19fea6f39bc22eb803a23288d689f9bbd01cc35a67d9b0a64a9afd017c8628be801d012c00e00481ca04b813a01980be005802e2188b1a0509fd6044810e08080ba8c4894e1138ab204d8d7240d97960918049014e26e6f1835a6c04017004802e0038016017830201d805204b813201c8095014c00e0048016017807600b886207280a601483026c4936e0d98f6672a9aa21779cc278d9a59029c3021298d761f19b1101dc3022188d0a01d8d5a3549b120d9852d017c016004802e00388620178d0a13c9b6235680778e98095017c016004802e017812e04c80720259e26046405f005801200b800e21880ae07280537558d7601d80c21294017004802e0038862005805207280a602b9d5635d80760309ab66d69b4e6d499a2210805d030d8f65db86ca8a48abe82940af1729b61029c052005800e2188ea600180a6030895235f8d7a1589cbe679852e31a91861498f7a3e288ca422908e02b84160de40c30298052005800e2188ea600180de35d80c20348c6a02380ca12b80e203cc4566b040e331a80ca12b80e203ac45666a40e331a80ca12b91861498f7a42280ae03884566e140e3255816d037dcbe679a2e2035c4566e640d3029805200580123a980063d7845624380c202b90f643c8f263e99ad66e19ac26e2882666a40c36c29c92728882667740af31a80ad029c01200b807744a9f8a0634053005801200b800e21880063428d5a3548d5e13c9b1214b9c9a6d888268e999e5005c0120058052342853e7af81a5014c01204b8052005822204c802e3a9800601c807602981a6788890e02380c220699dd030cc6a2fd805633799ae46490f5029c9f204c812e004844e029a0a600b81ca11840af2fd8cdd029ce763264053005822204c800e004812e00b8006014807202b80a501cc0be130a3a69068d8a4178c4601c40a721880526d68c6a6ad9b623a999a246185263de8f864228f4220693a603a808e25881a26d3890e35c8786337405334284f28e98f5e6ad99a20238819005c00e004812e00b800606380a6005805202bd8f60f4821e326a0a5014db2a6ad805266840a700b818e0038012072812e102800601d8bae00580a66f399ae21b85ee1aa929e15140a701499de1259385014cbae01480ee805809f0b193a5005c01204b80be342853e0698f5e00583c501ddac66bd848e4e1405731a8055013c5a21848231004c53204b80122b1800e00b80be80f8ac610881ca04e807602784e604a8e6e69e83460ce804d027c07639b81ca15a987e03d9a7a013c3f6174403b31a8bf632a90963384013343a0a614c812e10881ca04e80be00b800e2c6815e055809e36280ae15a9a7a004803a05281fe029804e833977e581858d029cd0e8299a7a004826e7169d5a029403b343818609b81ce0a58a9e82da10a00e40af26c8a0a174409f343809e2868ecd027c53205580be15a85320578d0e829812e07280be00b800e2c69a7a0048dda027897a05281fe029c69e08c409f343a0a600381ca00b9a7a14c8156057812e10a80be7f9804a2f9817d012d606174403b906969100bc02e012853204b84e602f8d0e10a842202783fe1738039027cc4a110817d00ec53204b84e604e80be3438d8a0ff80660a980ae8b3897a0429d36099803a0274003338800217890f5028dcbe68d9b62016c0a2131404b00b853202f8d0e012817a3b1404b00b8d0e14c85060ca832e608812e02f8f020128a9e2af8ac23278ece0a18e0a3128d8a23b814a0a588c20788059012cf0200b8d0e14c85060ca832e608812e04e80be2c680a63b38a1a07f804a00b8d0e14c80be04b813a60885060cb832a3c080a600b8d0e3b38a3214c812e04e80be055804e099811606e40a72a88ac639b82960788346016cdda1a8857500bc00e2c6802e14e80be04b813a072805a14f8e7602981560578276052969e04a80c277d87ea31280d23559a7a29d81021148349034c86203440c314e80be04b813a016853e00b80a600381ca055827604a886203080d30079c6e0959a35030c53a016853e39d800e00b80be04b8b1a057814a09d969e055813a35284b63528d5639da13e2c682765a7815e33f8cf23358862882844610b829e36c8ace))) (q (q (ReplayFast.packedGroup 6 0x509400f02180ee007800e46c847203f401f021805a023800e019801e11a93761c39c19019c03e00394ce00387ee021405b0169f6a0038079016c00e182806621883be01683f6730408f1a0865a4e2408b0239359003c086022800e14c9ba9022c0060229f6a002408b0219f6a022809200085a64d640937da808600180924dc858a4df40931698085022df6a021866e001886202285a6023d3724df8a52555408b14c89162a88e6e1648dda13a9c69021c09a0208006218803a2b6801a00089160128aa22b18fd601991360759076082812101fc00601ec05201d85a60204047014812201d97d206f816a7b6913201e8472053804627f917901ec00601f4077001937501bc15e4d9405301b91be01484724de405301b803e03b82ba01440037ab800209640730b180ed01bd4d2014835229e406b072825100fc1ca00f40670728449006c1ca006406307285b1017c1ca0b3405b07287e1015c1ca9044053072946d013c1ca505404b072943500ec1ca5194037072945900cc1ca4d7402f072945d00ac1ca4fb401f07286a9005c1ca06a400334f8d5a0004013072a19e27c8f1a35686a26ea400f072869d002c1ca69e4007072803e00d803e03b8432002800e00f800689180ee10c828a1a18ef201b815e2bc9f7610c828a0488dc23bc87e62c8801283f8da23678af279a40137309cd61bb80125954007183800e3298af27dd803e03b84320578b22516946e517935e3fd945629781ee001400f2bc9f7600f80ee10c815e2c88062183800e005945a51b945e4d78ff65158a5e07b8e8e001c00686940178918015004c01250f401700f80ee10c815e1d281222698062003860e2bc9f7600f80ee10c815e2c88ade005937a4da93623bc8b0622b87fa25580b21bb915a4d69d66241401700f84a9004c7920a2400b06c8086133400725588ae1fe89a62b787c206440030008d0e0ad800a3558d4a3c08d0a3438002001807a0049bc66f0801e0a0a3a60059b2a10799ad007db6e6ee9a0212c940a4fb97ea4fa85a68109351004c01e0028d563528f0200483563438002001802a0ea80323c79a1a682848200b403367f9b7e6dd849a00bc75a4fb402b00a9b8a67f97ce6c9402b14a807a0d5800600a8f1e67e402b00a9a266b49dc500ac00631c8b962fc818a02a9e1220788ca68885420fe401f000807a0028d5635280120d58d0a343800e21880060a0a3a600799a200b99aa2e58bf231c818a02a881e78781f5007cd0a3438f5e031800a352800201e8282004a3a6100813263181a63ae8d563c0808e5e3807a0d58d0e0b582ea88289b20cd801e17b8696086802a29980326d49b4e6d188420c2403311f979d00ac0ee048946207989ed007c57e1a885c213240130728d0a343800e218801200784f28e9802a00c839e13f403300b836e6d88d4a6d4402f6798d4a675402b6f59b2a66b8d4a7e5401f0048d0a33f8d0e000801e3528d563ad802e6809bc66ee802a6ca84be00c402b3438cfe342802e6ee9bc66809f3e8c1837e00a80320d084b26db9db634b402f00b839e0dc8032144801a00ea042587403b67e9f3e65e40330b5940a4fb8c2616993f24d4808a0aca0e209a812a2858a2e8fe88a100bda26717849a1d993ed007c0123428cfe343800200388620079a3600b803214b8d4e72694024fe895a05793f500cc39e0dc99e67cf9b6100bcd0e12484866d89b9a21487828c140133428d0e00082d600481a601e813207a40170d39b29004d3924eb9386169934a838a0424a786aa1349389000c00e3a9800600b801600e80323c0804e0008d4a0468156029400300380063a9802e005803a00c8f020138012014804a680997a0e0800267e938601580e64e4405781fa3ca0e8404b003802e004801600e80323c080063a9804e01480566779bce02483820124057001800e00b8012005803a00c8f023a9804e0148bae04b8c6a0158d8a046805a8af85263de8f7e232908a3ef99060369bc62078bea1548991016c2f666b40573c08ea6013805235c805666b99d2128992a4e1894a02588128c5405704e809201280968d58e1609681dd014dac667d9b0a128938650293ee0468096169a3568f29351013cdee356a1c201d807201399de65e99d209780e9013c3923cd8f8a423804e68b9a222108895013c0920e4804b206809e4e44033003803100ec01200b803a02d804e8c1805500ec05200e8016004800e2188ea66d89ab667e8f020169b2a0e19b523528d720129b5a64a9b4d016c8626d88d5a8708059014c03a005801200b800e3a980520178d5a3c0a1c201399fa016db5a6d3825e1159b25013cb1a8c6a31e3858b522da8c1a3b08aa22ad804e5c7831e52586261678e9e374404f02d805a019a07a013406729a9edd017c8621e99b61016c24201a405300e801200b800e21880526d8a31a7a99eae0c94053004806600e801600b80a601599fa0149b29015e31a7a9825a0c940534e184a2201403b005801200b8ea6001803a) (ReplayFast.packedGroup 4 0x4835200780221c485aa4f480ee0498051008d1c611c94d5007c26a0088026808809a0078b220b18ef615980ee5149f02048823611b401f808801e02640270139172009806603b4027013803e509856650c801201340237b5804e00882c615980ee7af9431008ded645c8059007c00e01440130028051003c00e1699f6a4dc400f001803e03b82ba00381828918045003e02201d400b008801e002a022004800d002c0220078002892807200882260028dda01a8411004c0020b180ee0b0866e002802200786f6218a022075935a15e9352376987a1bf9c3244e869640386664d2400300080ee0b1814e007800216993727b58011007c47201f400f1699371000c2767c0812200f805e7af9462376866e16986f64dc9cc20ef80022a08dfa17a9dda4ca88d601b400b2c880260079f6a1bd800e74d8009009cefa2c882c60b0807a00980ee19b9f6a15e8089009cb22007823601ea2ae1bd802501ec2c603b82c209d9fde7c081524df401f19b80223be8a522c883522a082c2002801e37e857a7768ada00381da2548ea209d843a0158ca60a1937631285323438d89010c2be03b401f0b182c203b86ea7e280424d6400f371801e7e2800d019c2c6016c472)) (q (ReplayFast.packedGroup 3 0x803e002801a004942653589c60058121003c0ee000800e00f800a00480224dc942608494d5008c0ee000801a004801f05882c24df4003014801e006801216980220009359008c00a004801a16991124d5401f014801200f93721698019003c03e017400b0068052003800a00685a600485664df4007001801a0048419006c15e0048032007803602680222c8895a020806200b801a20090de2ac91fa010401f00d801e008c03a0018081007c0522b9801200c809a2c88eee294808288c801a42790a238590527ba9fc20128056096813600a8cd6248802d004c01e17b801a) (ReplayFast.packedGroup 1 0x1a00082ba000801a00482c60019371000c01a00480ee000801e00380ee)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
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
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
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
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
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
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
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
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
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
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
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
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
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
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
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
  have Z1595:=zl 30 0 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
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
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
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
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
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
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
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
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  intro h8 h16 h22 h26 h56 h62 h70 h72 h78 h90 h94 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29656 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 30 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1040,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),Z1040,Z1040⟩,⟨bk107.1.1.2.1.2.2,(zp true [26,41,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z187,(m.conC 2 (by decide)),Z187,Z187⟩,⟨(R Z1198 u95 95),(zp true [11,14,47] [] 0 0 (by decide)),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u70 Z1985 70),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [14,31] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1381,(R (zp true [14,21,22] [] 0 0 (by decide)) u22 22),Z1381,Z1381⟩,⟨(R u43 Z2225 43),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z936,(zp true [47,62] [32] 0 1 (by decide)),Z936,Z936⟩,⟨Z1575,(zp true [19,31,47] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zu 63 1 [62,55,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 37 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1090,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),Z1090,Z1090⟩,⟨Z1856,(zp true [28,47,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2661,(R (zp false [27,30,63] [] 0 0 (by decide)) u95 95),Z2661,Z2661⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 6 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1238,(zp true [11,22,37] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z2044,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2044,Z2044⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨Z606,(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),Z606,Z606⟩,⟨Z1413,(zp true [14,26,38] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,51,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨Z983,(R (R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z983,Z983⟩,⟨Z1591,(R (zp true [21,26,35] [] 0 0 (by decide)) u22 22),Z1591,Z1591⟩,⟨bk49.1.1.1.1.2.2,(zp false [18,27,63] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 42 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1150,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),Z1150,Z1150⟩,⟨Z1880,(R (zp true [35,41,55] [] 0 0 (by decide)) u56 56),Z1880,Z1880⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z341,(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72),Z341,Z341⟩,⟨(R Z1302 u90 90),(R (zp true [11,28,55] [] 0 0 (by decide)) u56 56),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2086,(zp false [3,6,57] [] 0 0 (by decide)),Z2086,Z2086⟩,(zl 55 1 [54,53,51,63,39] (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(zp true [28,35] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1431,(zp true [14,35,41] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk45.1.2.2.1.2.2,(zp false [9,27,57] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨Z1001,(R (R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1001,Z1001⟩,⟨(R u16 Z1645 16),(R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u124 124),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 48 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1166,(R (R (R (zp true [7,41,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z1166,Z1166⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2781 u126 126),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u26 Z469 26),(R (R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u72 72) u124 124),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1320 26),(zp true [11,41,47] [] 0 0 (by decide)),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2176,(R (zp false [3,27,30] [] 0 0 (by decide)) u95 95),Z2176,Z2176⟩,(R u62 (zu 57 0 [59,61,41] (by decide)) 62)⟩,⟨⟨(R u16 Z787 16),(zp true [31,62] [16] 1 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1477,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1477,Z1477⟩,⟨bk109.1.2.1.1.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u95 95)⟩,⟨⟨Z1023,(R (R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1023,Z1023⟩,⟨Z1742,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1742,Z1742⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 23 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 11 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1064 u22 22),(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [26,55,62] [] 0 0 (by decide)) u56 56),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.2,(zp false [24,39,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z192 u72 72),(m.conC 8 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1206,(zp true [11,19,31] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2006,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z2006,Z2006⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [14,47] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1388,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u22 22) u124 124),Z1388,Z1388⟩,⟨bk107.2.1.1.1.1,(zp false [6,27,57] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z957,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72),Z957,Z957⟩,⟨Z1579,(R (zp true [19,37,55] [] 0 0 (by decide)) u56 56),Z1579,Z1579⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u124 124) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 38 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1122,(R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72),Z1122,Z1122⟩,⟨Z1863,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1863,Z1863⟩,⟨(R Z2675 u124 124),(zp false [27,57,63] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 62 5 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1248 u72 72),(zp true [11,26,37] [] 0 0 (by decide)),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2049,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2049,Z2049⟩,(zu 55 1 [54,51,23] (by decide))⟩,⟨⟨(R Z613 u80 80),(zp true [26,35] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1418,(zp true [14,28,31] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨⟨Z988,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),Z988,Z988⟩,⟨Z1626,(R (R (zp true [21,26,59] [] 0 0 (by decide)) u22 22) u124 124),Z1626,Z1626⟩,⟨bk113.1.1.1.2.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 44 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1154,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Z1154,Z1154⟩,⟨Z1884,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1884,Z1884⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z345,(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),Z345,Z345⟩,⟨(R u26 Z1308 26),(zp true [11,31,37] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2097 u72 72),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(zl 55 1 [54,51,63,39,23] (by decide))⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (zp true [28,55] [32] 0 1 (by decide)) u56 56),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1445,(zp true [14,37,41] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨(R u45 Z2312 45),(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u62 (zu 61 0 [57,53,29] (by decide)) 62)⟩,⟨⟨Z1005,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72),Z1005,Z1005⟩,⟨(R (R Z1673 u94 94) u95 95),(R (R (zp true [21,59,62] [] 0 0 (by decide)) u22 22) u124 124),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨Z2522,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 51 4 (by decide)),Z139,Z139⟩,⟨Z1177,(R (R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1177,Z1177⟩,⟨Z1949,(zp false [3,18] [46] 0 1 (by decide)),Z1949,Z1949⟩,⟨(R Z2786 u126 126),(zp false [33,54,57] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [11,26] [16] 1 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1324 26),(R (zp true [11,47,55] [] 0 0 (by decide)) u56 56),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2195,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2195,Z2195⟩,(R (R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124) u126 126)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [35,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1513 u94 94) u95 95),(zp true [19,26,31] [] 0 0 (by decide)),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨bk45.2.2.1.1.2.1,(zp false [17,24,27] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(m.sepC 63 (by decide))⟩,⟨⟨Z1027,(R (R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1027,Z1027⟩,⟨Z1768,(zp true [26,28,41] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.2.2.1,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 25 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 33 4 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1070,(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),Z1070,Z1070⟩,⟨Z1838,(zp true [28,31,62] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨Z2628,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩⟩,⟨⟨bk1.2.2.2.1.1,(m.conC 1 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (zp true [11,21,22] [] 0 0 (by decide)) u22 22),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨Z2020,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2020,Z2020⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨Z565,(zp true [14,62] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1395,(zp true [14,22,37] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zu 59 0 [58,57,51] (by decide))⟩,⟨⟨Z962,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),Z962,Z962⟩,⟨Z1583,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1583,Z1583⟩,⟨Z2435,(zp false [17,57,63] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 39 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u70 Z1131 70),(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1869,(R (zp true [31,47,55] [] 0 0 (by decide)) u56 56),Z1869,Z1869⟩,⟨(R Z2679 u124 124),(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u95 95),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1254,(R (zp true [11,26,55] [] 0 0 (by decide)) u56 56),Z1254,Z1254⟩,⟨Z2060,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),Z2060,Z2060⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨(R Z617 u80 80),(zp true [26,47] [32] 0 1 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1423,(zp true [14,28,47] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R u62 bk45.2.2.2.1.1 62)⟩,⟨⟨Z992,(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),Z992,Z992⟩,⟨Z1632,(R (R (zp true [21,28,55] [] 0 0 (by decide)) u22 22) u56 56),Z1632,Z1632⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 47 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1158,(R (R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1158,Z1158⟩,⟨Z1888,(R (zp true [41,47,55] [] 0 0 (by decide)) u56 56),Z1888,Z1888⟩,⟨Z2731,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R Z349 u72 72),(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1312 26),(zp true [11,35,41] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2101 u72 72),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R u16 Z732 16),(zp true [31,35] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1462 u90 90) u124 124),(zp true [14,38,62] [] 0 0 (by decide)),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk109.2.1.1.1.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R u62 (zl 61 0 [63,57,53,45,29] (by decide)) 62)⟩,⟨⟨Z1009,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72),Z1009,Z1009⟩,⟨(R (R Z1677 u80 80) u94 94),(zp true [22,31,47] [] 0 0 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk49.1.2.1.2.1,(zp false [20,57,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 53 2 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1184,(R (R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1184,Z1184⟩,⟨(R Z1965 u6 6),(zp false [3,51] [46] 0 1 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2809 u56 56),(zp false [51,57,63] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [11,47] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1329 26),(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2203,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2203,Z2203⟩,(R (R (zl 57 1 [56,61,49,41,25] (by decide)) u90 90) u126 126)⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [41,47] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1517 u94 94),(zp true [19,26,62] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,(zu 63 0 [62,59,47] (by decide))⟩,⟨⟨Z1031,(R (R (R (zp true [7,21,62] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1031,Z1031⟩,⟨Z1775,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1775,Z1775⟩,⟨bk113.1.2.1.2.1,(R (zp false [23,30,53] [] 0 0 (by decide)) u95 95),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 35 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1077,(R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72),Z1077,Z1077⟩,⟨Z1849,(R (zp true [28,41,55] [] 0 0 (by decide)) u56 56),Z1849,Z1849⟩,⟨Z2652,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 61 2 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1231,(R (zp true [11,21,47] [] 0 0 (by decide)) u22 22),Z1231,Z1231⟩,⟨Z2034,(zp false [27,57] [40] 0 0 (by decide)),Z2034,Z2034⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨Z593,(zp true [19,62] [32] 0 1 (by decide)),Z593,Z593⟩,⟨(R Z1408 u95 95),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z970,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),Z970,Z970⟩,⟨Z1587,(R (zp true [21,22,35] [] 0 0 (by decide)) u22 22),Z1587,Z1587⟩,⟨(R Z2483 u80 80),(zp false [18,23,63] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 41 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u70 Z1140 70),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1876,(R (zp true [31,55,62] [] 0 0 (by decide)) u56 56),Z1876,Z1876⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z320,(R (R (zp true [7,26] [16] 1 0 (by decide)) u8 8) u72 72),Z320,Z320⟩,⟨Z1293,(zp true [11,28,37] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2078,(zp false [33,57] [40] 1 0 (by decide)),Z2078,Z2078⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [26,62] [16] 1 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1427 26),(zp true [14,31,37] [] 0 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z996,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),Z996,Z996⟩,⟨(R u16 Z1637 16),(R (zp true [21,41,47] [] 0 0 (by decide)) u22 22),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.2.1.1,(zp false [20,24,53] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 10 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1162,(R (R (R (zp true [7,38,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z1162,Z1162⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [41,55,62] [] 0 0 (by decide)) u56 56),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2764,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z2764,Z2764⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (R (zp true [7,55] [16] 1 0 (by decide)) u8 8) u56 56) u72 72),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u26 Z1316 26),(zp true [11,37,47] [] 0 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,23,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R (R Z775 u80 80) u95 95),(zp true [31,41] [32] 0 1 (by decide)),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1466,(R (zp true [14,47,55] [] 0 0 (by decide)) u56 56),Z1466,Z1466⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨Z1019,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72),Z1019,Z1019⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [22,37,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.2.2.2,(zp false [23,27,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨Z175,(zb 54 1 (by decide)),Z175,Z175⟩,⟨Z1193,(zp true [11,14,28] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨(R u70 Z1976 70),(zp false [9,57] [46] 0 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,59] [32] 0 0 (by decide)) u124 124),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1365,(zp true [14,19,31] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk43.2.1.1.1.1,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R Z931 u90 90),(R (zp true [47,55] [16] 1 0 (by decide)) u56 56),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u62 (R u26 Z1526 26) 62),(zp true [19,31,35] [] 0 0 (by decide)),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [17,27,63] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u62 (zu 63 0 [61,59,31] (by decide)) 62)⟩,⟨⟨Z1035,(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),Z1035,Z1035⟩,⟨Z1782,(zp true [26,37,47] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.2.1.1.2.2.2,(zp false [23,57,63] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1041,(R (R (R (zp true [7,22,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z1041,Z1041⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [26,47,55] [] 0 0 (by decide)) u56 56),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.2.1,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z188 u72 72),(zb 59 0 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1199 u95 95),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u70 Z1988 70),(zp false [17,51] [40] 1 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [14,37] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1383,(R (zp true [14,21,38] [] 0 0 (by decide)) u22 22),Z1383,Z1383⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [6,23,30] [] 0 0 (by decide)) u95 95),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk43.2.2.1.2.2.1⟩,⟨⟨Z941,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u124 124),Z941,Z941⟩,⟨Z1576,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1576,Z1576⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zu 63 1 [62,47,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 37 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1091,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),Z1091,Z1091⟩,⟨Z1858,(R (zp true [28,55,62] [] 0 0 (by decide)) u56 56),Z1858,Z1858⟩,⟨Z2666,(zp false [27,33,57] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 62 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1240,(R (zp true [11,22,55] [] 0 0 (by decide)) u56 56),Z1240,Z1240⟩,⟨Z2046,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2046,Z2046⟩,(zu 55 1 [54,53,23] (by decide))⟩,⟨⟨Z607,(zp true [26,28] [16] 1 0 (by decide)),Z607,Z607⟩,⟨(R u26 Z1414 26),(zp true [14,26,41] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,57,63] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨Z984,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72),Z984,Z984⟩,⟨Z1592,(R (zp true [21,26,37] [] 0 0 (by decide)) u22 22),Z1592,Z1592⟩,⟨bk49.1.1.1.2.1,(R (R (zp false [18,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 42 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1151,(R (R (R (zp true [7,35,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z1151,Z1151⟩,⟨Z1881,(R (zp true [35,47,55] [] 0 0 (by decide)) u56 56),Z1881,Z1881⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z342,(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),Z342,Z342⟩,⟨(R Z1304 u90 90),(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2087,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z2087,Z2087⟩,(zl 55 1 [54,53,51,63,23] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [28,41] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1432,(zp true [14,35,47] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [9,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(R u62 (zu 61 0 [60,57,53] (by decide)) 62)⟩,⟨⟨Z1002,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72),Z1002,Z1002⟩,⟨Z1647,(R (zp true [21,47,62] [] 0 0 (by decide)) u22 22),Z1647,Z1647⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 51 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1167,(R (R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1167,Z1167⟩,⟨Z1939,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u124 124),Z1939,Z1939⟩,⟨(R Z2782 u126 126),(R (zp false [30,39,51] [] 0 0 (by decide)) u95 95),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u26 Z475 26),(R (R (zp true [7,62] [16] 1 0 (by decide)) u8 8) u72 72),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1321 26),(R (zp true [11,41,55] [] 0 0 (by decide)) u56 56),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2177,(zp false [3,27,63] [] 0 0 (by decide)),Z2177,Z2177⟩,(R u62 (R u26 (zu 57 0 [59,61,25] (by decide)) 26) 62)⟩,⟨⟨(R u16 Z796 16),(zp true [31,62] [32] 0 1 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1489,(zp true [19,22,26] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk109.2.1.2.1.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u95 95)⟩,⟨⟨Z1024,(R (R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1024,Z1024⟩,⟨Z1754,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1754,Z1754⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 33 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z1065 u22 22),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨bk107.1.2.1.1.1,(zp true [28,31,35] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.2.2.2,(zp false [24,57,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z193 u72 72),(zb 59 4 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1222 u8 8) u22 22),(zp true [11,19,47] [] 0 0 (by decide)),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2015,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2015,Z2015⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [14,55] [32] 0 1 (by decide)) u56 56),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1389,(R (zp true [14,21,62] [] 0 0 (by decide)) u22 22),Z1389,Z1389⟩,⟨bk107.1.2.2.2.1.1,(zp false [6,27,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z958,(R (R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z958,Z958⟩,⟨Z1580,(zp true [19,41,47] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [17,30,57] [] 0 0 (by decide)) u95 95),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u124 124) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 38 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u70 Z1124 70),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1864,(zp true [31,35,62] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨(R Z2676 u124 124),(R (R (zp false [29,30,33] [] 0 0 (by decide)) u94 94) u95 95),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R (zp true [7,11] [16] 1 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1250 u72 72),(zp true [11,26,38] [] 0 0 (by decide)),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2050,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z2050,Z2050⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨(R Z614 u80 80),(zp true [26,37] [32] 0 1 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1419,(zp true [14,28,35] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk43.2.1.2.2.1.2,(zp false [9,17,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z989,(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),Z989,Z989⟩,⟨(R u16 Z1628 16),(R (zp true [21,26,62] [] 0 0 (by decide)) u22 22),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zb 44 4 (by decide)),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨Z1155,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72),Z1155,Z1155⟩,⟨Z1885,(R (zp true [37,47,55] [] 0 0 (by decide)) u56 56),Z1885,Z1885⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z346,(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72),Z346,Z346⟩,⟨(R u26 Z1309 26),(zp true [11,31,47] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2098 u72 72),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(zl 55 1 [53,51,63,39,23] (by decide))⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1447,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1447,Z1447⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R u62 (zl 61 0 [60,63,57,53,45] (by decide)) 62)⟩,⟨⟨Z1006,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72),Z1006,Z1006⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),(zp true [22,26,47] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 51 5 (by decide)),Z141,Z141⟩,⟨Z1178,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72),Z1178,Z1178⟩,⟨Z1955,(zp false [3,23] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨Z2787,(zp false [33,57,63] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z496 78),(zp true [11,28] [16] 1 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1325 26),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2197,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2197,Z2197⟩,(R (R (R (zl 57 1 [56,59,61,49,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [37,41] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R Z1514 u94 94) u95 95),(zp true [19,26,47] [] 0 0 (by decide)),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨bk45.2.2.1.1.1,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(R u62 (zu 63 0 [62,61,59] (by decide)) 62)⟩,⟨⟨Z1028,(R (R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1028,Z1028⟩,⟨Z1771,(zp true [26,28,47] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 33 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1071,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),Z1071,Z1071⟩,⟨Z1840,(zp true [28,37,47] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨Z2648,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z2648,Z2648⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 61 0 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R (R Z1226 u8 8) u56 56),(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2025,(zp false [23,51] [46] 0 1 (by decide)),Z2025,Z2025⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨(R u16 Z576 16),(zp true [19,31] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1400,(zp true [14,22,41] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zu 59 0 [58,63,51] (by decide))⟩,⟨⟨Z967,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),Z967,Z967⟩,⟨Z1584,(zp true [19,47,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R u16 Z2455 16),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 41 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R u70 Z1133 70),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1870,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z1870,Z1870⟩,⟨(R Z2680 u124 124),(R (R (zp false [29,30,54] [] 0 0 (by decide)) u94 94) u95 95),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z300,(R (R (R (zp true [7,21] [16] 1 0 (by decide)) u8 8) u22 22) u72 72),Z300,Z300⟩,⟨(R u26 Z1255 26),(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R (R Z2072 u8 8) u56 56),(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,(zu 55 1 [53,51,23] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [26,55] [16] 1 0 (by decide)) u56 56),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u26 Z1424 26),(R (zp true [14,28,55] [] 0 0 (by decide)) u56 56),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [9,23,30] [] 0 0 (by decide)) u95 95),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk45.2.2.2.2.2.2⟩,⟨⟨Z993,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),Z993,Z993⟩,⟨(R u16 Z1633 16),(R (R (zp true [21,28,59] [] 0 0 (by decide)) u22 22) u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [18,30,57] [] 0 0 (by decide)) u95 95),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 47 2 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1159,(R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72),Z1159,Z1159⟩,⟨Z1889,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1889,Z1889⟩,⟨Z2734,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R Z350 u72 72),(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u26 Z1313 26),(R (zp true [11,35,55] [] 0 0 (by decide)) u56 56),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,18,51] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z750,(zp true [31,37] [32] 0 1 (by decide)),Z750,Z750⟩,⟨(R (R Z1463 u90 90) u124 124),(zp true [14,41,47] [] 0 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk109.1.2.2.1.2,(R (zp false [9,30,57] [] 0 0 (by decide)) u95 95),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z1016,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72),Z1016,Z1016⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [22,31,55] [] 0 0 (by decide)) u56 56),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.2.1,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 53 4 (by decide)),Z165,Z165⟩,⟨Z1186,(R (zp true [11,14,21] [] 0 0 (by decide)) u22 22),Z1186,Z1186⟩,⟨(R Z1967 u6 6),(zp false [3,57] [40] 1 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2810 u56 56),(zp false [53,57,63] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [11,55] [32] 0 1 (by decide)) u56 56),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1330 26),(zp true [14,19,22] [] 0 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2204,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z2204,Z2204⟩,(R (R (R (zl 57 1 [59,61,49,41,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨(R Z906 u22 22),(R (zp true [41,55] [32] 0 1 (by decide)) u56 56),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1518 u95 95),(zp true [19,28,31] [] 0 0 (by decide)),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp false [17,27,30] [] 0 0 (by decide)) u95 95),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,(zu 63 0 [62,59,31] (by decide))⟩,⟨⟨Z1032,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),Z1032,Z1032⟩,⟨Z1778,(zp true [26,31,62] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨Z2574,(R (zp false [23,30,57] [] 0 0 (by decide)) u95 95),Z2574,Z2574⟩,(zb 26 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 35 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1082,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),Z1082,Z1082⟩,⟨Z1850,(zp true [28,41,62] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R Z2653 u56 56),(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 61 4 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1232,(R (R (zp true [11,21,55] [] 0 0 (by decide)) u22 22) u56 56),Z1232,Z1232⟩,⟨Z2038,(zp false [27,57] [46] 0 0 (by decide)),Z2038,Z2038⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z594,(R (R (zp true [21,59] [32] 0 1 (by decide)) u22 22) u124 124),Z594,Z594⟩,⟨(R Z1409 u95 95),(zp true [14,26,31] [] 0 0 (by decide)),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u107 Z2241 107),(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 59 0 [63,51,27] (by decide))⟩,⟨⟨Z971,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),Z971,Z971⟩,⟨Z1588,(R (zp true [21,22,37] [] 0 0 (by decide)) u22 22),Z1588,Z1588⟩,⟨(R Z2484 u80 80),(R (zp false [18,24,30] [] 0 0 (by decide)) u95 95),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 41 4 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R Z1143 u94 94),(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1877,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),Z1877,Z1877⟩,⟨bk49.2.2.1.2.1,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z321 u8 8),(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1296,(zp true [11,28,38] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2080,(zp false [51,57] [40] 1 0 (by decide)),Z2080,Z2080⟩,(zu 55 1 [51,63,23] (by decide))⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [26,62] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1428 26),(zp true [14,31,41] [] 0 0 (by decide)),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk107.2.1.1.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,bk109.2.2.2.2.1⟩,⟨⟨Z997,(R (R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z997,Z997⟩,⟨(R u16 Z1639 16),(R (R (zp true [21,41,55] [] 0 0 (by decide)) u22 22) u56 56),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.1.1.1,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 48 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1163,(R (R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1163,Z1163⟩,⟨Z1913,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z1913,Z1913⟩,⟨Z2772,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z2772,Z2772⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (R (zp true [7,55] [32] 0 0 (by decide)) u8 8) u56 56) u72 72),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1317 26),(R (zp true [11,37,55] [] 0 0 (by decide)) u56 56),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,23,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R Z776 u95 95),(zp true [31,47] [32] 0 1 (by decide)),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1467,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1467,Z1467⟩,⟨bk109.1.2.2.1.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z1020,(R (R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1020,Z1020⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [22,47,55] [] 0 0 (by decide)) u56 56),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.2.2.1,(zp false [23,27,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 22 0 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 54 2 (by decide)),Z176,Z176⟩,⟨(R Z1195 u95 95),(zp true [11,14,35] [] 0 0 (by decide)),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u70 Z1979 70),(zp false [17,18] [46] 0 1 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,62] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1368,(zp true [14,19,47] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk43.2.2.2.1.2.2⟩,⟨⟨Z932,(R (zp true [47,55] [32] 0 1 (by decide)) u56 56),Z932,Z932⟩,⟨(R u62 (R u26 Z1532 26) 62),(zp true [19,31,37] [] 0 0 (by decide)),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨bk109.2.1.2.2.1,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(R u62 (zu 63 0 [61,47,31] (by decide)) 62)⟩,⟨⟨Z1036,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72),Z1036,Z1036⟩,⟨Z1784,(zp true [26,38,47] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 31 0 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z1042,(R (R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1042,Z1042⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R Z189 u72 72),(zb 59 1 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1200 u95 95),(zp true [11,14,62] [] 0 0 (by decide)),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z1990,(zp false [17,51] [46] 0 1 (by decide)),Z1990,Z1990⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [14,41] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1384,(R (zp true [14,21,41] [] 0 0 (by decide)) u22 22),Z1384,Z1384⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk107.2.2.2.1.1⟩,⟨⟨Z944,(R (zp true [55,62] [32] 0 1 (by decide)) u56 56),Z944,Z944⟩,⟨Z1577,(zp true [19,31,62] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zu 63 1 [55,47,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 37 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1093,(R (R (R (zp true [7,28,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z1093,Z1093⟩,⟨Z1859,(zp true [31,35,38] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2667,(zp false [27,51,57] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 62 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1242,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z1242,Z1242⟩,⟨Z2047,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2047,Z2047⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨Z611,(zp true [26,28] [32] 0 1 (by decide)),Z611,Z611⟩,⟨(R u26 Z1416 26),(zp true [14,26,47] [] 0 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk43.2.1.2.1.1,(zp false [9,17,24] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨Z985,(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72),Z985,Z985⟩,⟨Z1595,(R (zp true [21,26,38] [] 0 0 (by decide)) u22 22),Z1595,Z1595⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 4 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 44 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1152,(R (R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1152,Z1152⟩,⟨Z1882,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1882,Z1882⟩,⟨bk113.2.2.1.1.1,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z343,(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),Z343,Z343⟩,⟨(R Z1305 u90 90),(zp true [11,28,62] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2089,(zp false [3,17,18] [] 0 0 (by decide)),Z2089,Z2089⟩,(zl 55 1 [54,53,51,39,23] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [28,47] [16] 1 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1433,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1433,Z1433⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R u62 (zu 61 0 [63,57,53] (by decide)) 62)⟩,⟨⟨Z1003,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72),Z1003,Z1003⟩,⟨Z1669,(R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u22 22) u56 56) u124 124),Z1669,Z1669⟩,⟨bk113.1.1.1.1.1,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 51 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1173,(R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72),Z1173,Z1173⟩,⟨Z1943,(zp false [3,17] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨(R Z2784 u126 126),(R (zp false [30,51,57] [] 0 0 (by decide)) u95 95),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u26 Z479 26),(R (R (zp true [7,62] [32] 0 1 (by decide)) u8 8) u72 72),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u26 Z1322 26),(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2178,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z2178,Z2178⟩,(R u26 (zu 57 0 [59,41,25] (by decide)) 26)⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [35,37] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1490,(R (zp true [19,22,55] [] 0 0 (by decide)) u56 56),Z1490,Z1490⟩,⟨(R u109 Z2328 109),(zp false [17,23,51] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u95 95)⟩,⟨⟨Z1025,(R (R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1025,Z1025⟩,⟨Z1755,(zp true [26,28,31] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 25 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 33 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z1067 u22 22),(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1833,(zp true [28,31,41] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z194,(zb 59 5 (by decide)),Z194,Z194⟩,⟨(R (R Z1223 u22 22) u56 56),(R (zp true [11,19,55] [] 0 0 (by decide)) u56 56),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z2017,(zp false [18,51] [46] 0 1 (by decide)),Z2017,Z2017⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1390,(zp true [14,22,31] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [6,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z959,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),Z959,Z959⟩,⟨Z1581,(R (zp true [19,41,55] [] 0 0 (by decide)) u56 56),Z1581,Z1581⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,39,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u124 124) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 38 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u70 Z1127 70),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1866,(zp true [31,38,47] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2677,(R (R (zp false [29,30,39] [] 0 0 (by decide)) u94 94) u95 95),Z2677,Z2677⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1251 u72 72),(zp true [11,26,41] [] 0 0 (by decide)),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2051,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),Z2051,Z2051⟩,(zu 55 1 [54,63,23] (by decide))⟩,⟨⟨Z615,(zp true [26,41] [32] 0 1 (by decide)),Z615,Z615⟩,⟨Z1420,(zp true [14,28,37] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk43.2.1.1.2.2.2,(zp false [9,17,63] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R u62 bk45.2.2.2.2.1.1 62)⟩,⟨⟨Z990,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),Z990,Z990⟩,⟨Z1630,(R (zp true [21,28,37] [] 0 0 (by decide)) u22 22),Z1630,Z1630⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1156,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),Z1156,Z1156⟩,⟨Z1886,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z1886,Z1886⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z347 u72 72),(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u26 Z1310 26),(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2099 u72 72),(zp false [3,17,63] [] 0 0 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z724,(zp true [28,62] [16] 1 0 (by decide)),Z724,Z724⟩,⟨Z1456,(zp true [14,37,62] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R u62 (zl 61 0 [60,63,57,45,29] (by decide)) 62)⟩,⟨⟨Z1007,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72),Z1007,Z1007⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(zp true [22,28,47] [] 0 0 (by decide)),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨bk49.1.2.2.1.1,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 53 0 (by decide)),Z161,Z161⟩,⟨Z1180,(R (R (R (R (zp true [7,55,59] [] 0 0 (by decide)) u8 8) u56 56) u72 72) u124 124),Z1180,Z1180⟩,⟨Z1960,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1960,Z1960⟩,⟨Z2807,(zp false [39,57,63] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u78 Z498 78),(zp true [11,28] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1326 26),(zp true [11,47,62] [] 0 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2201,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2201,Z2201⟩,(R (R (R (zl 57 1 [56,59,61,41,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [37,55] [32] 0 1 (by decide)) u56 56),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (zp true [19,26,55] [] 0 0 (by decide)) u56 56),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(zp false [17,24,57] [] 0 0 (by decide)),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,(R u62 (zu 63 0 [62,61,47] (by decide)) 62)⟩,⟨⟨Z1029,(R (R (R (R (zp true [7,21,55] [] 0 0 (by decide)) u8 8) u22 22) u56 56) u72 72),Z1029,Z1029⟩,⟨Z1772,(zp true [26,28,62] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.1.1.1,(R (zp false [23,30,33] [] 0 0 (by decide)) u95 95),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 34 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1072,(R (R (R (zp true [7,26,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z1072,Z1072⟩,⟨Z1841,(zp true [28,37,62] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R Z2650 u56 56),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 61 1 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R (zp true [11,21,28] [] 0 0 (by decide)) u22 22),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨Z2029,(zp false [23,53] [40] 1 0 (by decide)),Z2029,Z2029⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨(R u16 Z582 16),(zp true [19,41] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1401,(zp true [14,22,47] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨Z968,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),Z968,Z968⟩,⟨Z1585,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1585,Z1585⟩,⟨Z2456,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2456,Z2456⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 41 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1134,(R (R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z1134,Z1134⟩,⟨Z1873,(zp true [31,47,62] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [29,30,57] [] 0 0 (by decide)) u94 94) u95 95),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z315,(R (R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u22 22) u72 72),Z315,Z315⟩,⟨(R u26 Z1258 26),(zp true [11,26,62] [] 0 0 (by decide)),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2076,(R (zp false [30,57] [40] 1 0 (by decide)) u95 95),Z2076,Z2076⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [26,55] [32] 0 1 (by decide)) u56 56),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1425 26),(zp true [14,28,62] [] 0 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk107.2.1.2.1.1,(zp false [9,23,57] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z994,(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),Z994,Z994⟩,⟨Z1634,(R (zp true [21,28,62] [] 0 0 (by decide)) u22 22),Z1634,Z1634⟩,⟨bk113.1.1.2.2.1,(zp false [18,51,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 47 3 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1160,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),Z1160,Z1160⟩,⟨Z1890,(zp true [41,47,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R (R Z2757 u22 22) u56 56),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R Z351 u72 72),(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u26 Z1314 26),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R (R Z773 u80 80) u95 95),(zp true [31,38] [16] 1 0 (by decide)),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R Z1464 u124 124),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk109.2.1.1.2.2.2,(zp false [9,39,63] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨Z1017,(R (R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z1017,Z1017⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [23,27,30] [] 0 0 (by decide)) u95 95),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 53 5 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1187,(zp true [11,14,22] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨(R Z1969 u6 6),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,(R (zl 54 0 [55,52,62,38,22] (by decide)) u56 56)⟩,⟨⟨Z512,(R (zp true [11,59] [16] 0 0 (by decide)) u124 124),Z512,Z512⟩,⟨(R u26 Z1333 26),(zp true [14,19,26] [] 0 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2206,(R (zp false [3,30,57] [] 0 0 (by decide)) u95 95),Z2206,Z2206⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z922,(zp true [41,62] [16] 1 0 (by decide)),Z922,Z922⟩,⟨(R u26 Z1520 26),(zp true [19,28,47] [] 0 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk109.2.2.1.1.1,(zp false [17,27,53] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zu 63 0 [62,47,31] (by decide))⟩,⟨⟨Z1033,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72),Z1033,Z1033⟩,⟨Z1779,(zp true [26,35,47] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk49.2.1.2.1.2.1,(zp false [23,33,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 35 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1083,(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),Z1083,Z1083⟩,⟨Z1851,(R (zp true [28,47,55] [] 0 0 (by decide)) u56 56),Z1851,Z1851⟩,⟨(R Z2654 u56 56),(R (zp false [27,30,53] [] 0 0 (by decide)) u95 95),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 61 5 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1234,(R (R (zp true [11,21,59] [] 0 0 (by decide)) u22 22) u124 124),Z1234,Z1234⟩,⟨Z2041,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2041,Z2041⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨Z599,(zp true [22,26] [16] 1 0 (by decide)),Z599,Z599⟩,⟨(R Z1411 u95 95),(zp true [14,26,35] [] 0 0 (by decide)),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨Z2242,(R (zp false [6,30,57] [] 0 0 (by decide)) u95 95),Z2242,Z2242⟩,(zu 59 0 [63,43,27] (by decide))⟩,⟨⟨Z979,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),Z979,Z979⟩,⟨Z1589,(R (zp true [21,22,41] [] 0 0 (by decide)) u22 22),Z1589,Z1589⟩,⟨(R Z2485 u80 80),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 41 5 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1148,(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),Z1148,Z1148⟩,⟨Z1878,(R (zp true [35,37,55] [] 0 0 (by decide)) u56 56),Z1878,Z1878⟩,⟨bk49.2.1.2.2.1,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R Z323 u8 8),(R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1299,(zp true [11,28,41] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨Z2081,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2081,Z2081⟩,(zu 55 1 [51,39,23] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(zp true [28,31] [16] 1 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u26 Z1429 26),(R (zp true [14,31,55] [] 0 0 (by decide)) u56 56),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk45.1.2.2.2.2.2,(zp false [9,24,63] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z999,(R (R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z999,Z999⟩,⟨(R u16 Z1642 16),(R (R (zp true [21,41,59] [] 0 0 (by decide)) u22 22) u124 124),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.2.2.2.2,(zp false [20,27,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 48 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1164,(R (R (zp true [7,38,62] [] 0 0 (by decide)) u8 8) u72 72),Z1164,Z1164⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u124 124),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2773,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z2773,Z2773⟩⟩,⟨⟨Z455,(R (R (R (zp true [7,55] [32] 0 1 (by decide)) u8 8) u56 56) u72 72),Z455,Z455⟩,⟨(R u26 Z1318 26),(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2155,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2155,Z2155⟩,(R u62 (R u26 (zu 57 0 [56,61,25] (by decide)) 26) 62)⟩,⟨⟨(R u16 Z783 16),(R (zp true [31,55] [32] 0 1 (by decide)) u56 56),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1468,(zp true [14,47,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨Z1021,(R (R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1021,Z1021⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨Z177,(zb 54 5 (by decide)),Z177,Z177⟩,⟨(R Z1196 u95 95),(zp true [11,14,37] [] 0 0 (by decide)),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u70 Z1982 70),(zp false [17,23] [46] 0 1 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,(zu 54 1 [55,52,22] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [14,21] [32] 0 1 (by decide)) u22 22),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1369,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1369,Z1369⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R Z933 u90 90),(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1573,(zp true [19,31,38] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zu 63 0 [59,47,31] (by decide))⟩,⟨⟨Z1037,(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),Z1037,Z1037⟩,⟨bk43.1.1.2.1.2.2,(zp true [26,41,47] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.1,(zp false [24,27,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 31 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z1063 u22 22),(R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨bk107.1.1.2.2.2.2,(zp true [26,47,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.1,(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z190 u72 72),(zb 59 2 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1201,(zp true [11,19,26] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1996,(zp false [18,23] [46] 0 1 (by decide)),Z1996,Z1996⟩,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [14,47] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1385,(R (R (zp true [14,21,55] [] 0 0 (by decide)) u22 22) u56 56),Z1385,Z1385⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,27,33] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z945,(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),Z945,Z945⟩,⟨Z1578,(zp true [19,37,47] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 37 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1094,(R (R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1094,Z1094⟩,⟨Z1862,(zp true [31,35,47] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2673,(zp false [27,53,57] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 62 3 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1245,(zp true [11,26,28] [] 0 0 (by decide)),Z1245,Z1245⟩,⟨Z2048,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2048,Z2048⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨(R Z612 u80 80),(zp true [26,31] [16] 1 0 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u26 Z1417 26),(zp true [14,26,62] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk43.2.1.2.2.2.1,(zp false [9,17,27] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨Z986,(R (R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z986,Z986⟩,⟨Z1625,(R (zp true [21,26,41] [] 0 0 (by decide)) u22 22),Z1625,Z1625⟩,⟨(R u49 Z2505 49),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 44 1 (by decide)),Z88,Z88⟩,⟨Z1153,(R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72),Z1153,Z1153⟩,⟨Z1883,(R (zp true [35,55,62] [] 0 0 (by decide)) u56 56),Z1883,Z1883⟩,⟨bk113.2.2.2.1.1,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z344,(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72),Z344,Z344⟩,⟨Z1306,(zp true [11,31,35] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2092,(zp false [3,17,23] [] 0 0 (by decide)),Z2092,Z2092⟩,(zl 55 1 [54,53,63,39,23] (by decide))⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [28,47] [32] 0 1 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1444,(zp true [14,35,62] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R u62 (zu 61 0 [63,53,29] (by decide)) 62)⟩,⟨⟨Z1004,(R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72),Z1004,Z1004⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (zp true [21,55,62] [] 0 0 (by decide)) u22 22) u56 56),(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2521 113),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 51 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1175,(R (R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z1175,Z1175⟩,⟨Z1944,(zp false [3,17] [46] 0 1 (by decide)),Z1944,Z1944⟩,⟨(R Z2785 u126 126),(R (zp false [30,57,63] [] 0 0 (by decide)) u95 95),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [11,14] [16] 1 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1323 26),(zp true [11,41,62] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2179,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z2179,Z2179⟩,(R u62 (R u26 (zu 57 0 [61,41,25] (by decide)) 26) 62)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [35,55] [32] 0 1 (by decide)) u56 56),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1510,(zp true [19,22,62] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨Z2329,(zp false [17,23,63] [] 0 0 (by decide)),Z2329,Z2329⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u95 95)⟩,⟨⟨Z1026,(R (R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1026,Z1026⟩,⟨Z1756,(zp true [26,28,35] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 25 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 33 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1068,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),Z1068,Z1068⟩,⟨Z1837,(R (zp true [28,31,55] [] 0 0 (by decide)) u56 56),Z1837,Z1837⟩,⟨Z2626,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨Z2018,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2018,Z2018⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z559,(zp true [14,62] [16] 1 0 (by decide)),Z559,Z559⟩,⟨Z1394,(zp true [14,22,35] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.1.2.2.1.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨Z960,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),Z960,Z960⟩,⟨Z1582,(R (zp true [19,47,55] [] 0 0 (by decide)) u56 56),Z1582,Z1582⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,53,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 38 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1128,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),Z1128,Z1128⟩,⟨Z1867,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1867,Z1867⟩,⟨(R Z2678 u124 124),(R (R (zp false [29,30,51] [] 0 0 (by decide)) u94 94) u95 95),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1252 u72 72),(zp true [11,26,47] [] 0 0 (by decide)),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2054,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),Z2054,Z2054⟩,(zu 55 1 [54,39,23] (by decide))⟩,⟨⟨(R Z616 u80 80),(zp true [26,47] [16] 1 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1422,(zp true [14,28,41] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk43.2.2.1.1.1,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R u62 bk45.2.2.2.1.2.1 62)⟩,⟨⟨Z991,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),Z991,Z991⟩,⟨(R u16 Z1631 16),(R (zp true [21,28,47] [] 0 0 (by decide)) u22 22),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 47 0 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1157,(R (R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z1157,Z1157⟩,⟨Z1887,(zp true [37,47,62] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z348 u72 72),(R (R (zp true [7,47] [16] 0 0 (by decide)) u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1311 26),(zp true [11,35,37] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2100 u72 72),(zp false [3,18,23] [] 0 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R u16 Z727 16),(zp true [31,35] [16] 1 0 (by decide)),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R (R Z1461 u90 90) u124 124),(zp true [14,38,47] [] 0 0 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk109.1.2.2.2.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u62 (zl 61 0 [60,57,53,45,29] (by decide)) 62)⟩,⟨⟨Z1008,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72),Z1008,Z1008⟩,⟨(R (R Z1676 u80 80) u95 95),(zp true [22,31,35] [] 0 0 (by decide)),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 53 1 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1181,(R (R (R (zp true [7,55,62] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z1181,Z1181⟩,⟨Z1964,(zp false [3,51] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨(R Z2808 u56 56),(zp false [51,53,63] [] 0 0 (by decide)),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z500,(zp true [11,47] [16] 1 0 (by decide)),Z500,Z500⟩,⟨(R u26 Z1327 26),(R (zp true [11,55,62] [] 0 0 (by decide)) u56 56),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2202,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2202,Z2202⟩,(R (R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90) u124 124)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [37,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R Z1516 u94 94) u95 95),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨bk45.2.1.2.2.1,(zp false [17,24,63] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R u62 (zu 63 0 [62,61,31] (by decide)) 62)⟩,⟨⟨Z1030,(R (R (R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u22 22) u72 72) u124 124),Z1030,Z1030⟩,⟨Z1774,(zp true [26,31,47] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [23,30,39] [] 0 0 (by decide)) u95 95),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 35 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1076,(R (R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1076,Z1076⟩,⟨Z1847,(zp true [28,41,47] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨(R Z2651 u56 56),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z218 u6 6),(m.conC 7 (by decide)),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1229,(R (zp true [11,21,37] [] 0 0 (by decide)) u22 22),Z1229,Z1229⟩,⟨Z2032,(zp false [23,57] [40] 1 0 (by decide)),Z2032,Z2032⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨Z589,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),Z589,Z589⟩,⟨(R Z1407 u95 95),(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 59 0 [57,63,27] (by decide))⟩,⟨⟨Z969,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),Z969,Z969⟩,⟨Z1586,(R (zp true [19,55,62] [] 0 0 (by decide)) u56 56),Z1586,Z1586⟩,⟨Z2482,(zp false [18,23,51] [] 0 0 (by decide)),Z2482,Z2482⟩,(zb 0 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 41 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u70 Z1137 70),(R (R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1875,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1875,Z1875⟩,⟨bk49.2.2.1.1.1,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u95 95),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨Z318,(R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u72 72),Z318,Z318⟩,⟨Z1292,(zp true [11,28,35] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z2077,(R (zp false [30,57] [46] 0 1 (by decide)) u95 95),Z2077,Z2077⟩,(zu 55 1 [53,39,23] (by decide))⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1426 26),(zp true [14,31,35] [] 0 0 (by decide)),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk107.2.1.2.2.2.1,(zp false [9,24,27] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z995,(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),Z995,Z995⟩,⟨(R u16 Z1635 16),(R (R (zp true [21,35,55] [] 0 0 (by decide)) u22 22) u56 56),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 47 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1161,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),Z1161,Z1161⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u124 124),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2763,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z2763,Z2763⟩⟩,⟨⟨Z406,(R (R (R (zp true [7,55] [16] 0 0 (by decide)) u8 8) u56 56) u72 72),Z406,Z406⟩,⟨(R u26 Z1315 26),(zp true [11,37,41] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R (R Z774 u80 80) u95 95),(zp true [31,38] [32] 0 1 (by decide)),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R (R Z1465 u90 90) u124 124),(zp true [14,41,62] [] 0 0 (by decide)),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk109.2.1.1.1.2,(zp false [9,57,63] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨Z1018,(R (R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z1018,Z1018⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [22,35,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.2.2.1.2.1,(zp false [23,27,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 54 0 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1190,(zp true [11,14,26] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨(R u70 Z1973 70),(zp false [6,57] [40] 1 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,(R (zl 54 0 [55,50,62,38,22] (by decide)) u56 56)⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1360,(zp true [14,19,28] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.1.2.2.2.2.2,(zp false [3,57,63] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,bk43.2.2.2.2.1.1⟩,⟨⟨(R Z930 u90 90),(zp true [41,62] [32] 0 1 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u62 Z1523 62),(R (zp true [19,28,55] [] 0 0 (by decide)) u56 56),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨bk109.2.1.2.2.2.2,(zp false [17,27,57] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(R u62 (zu 63 0 [61,59,47] (by decide)) 62)⟩,⟨⟨Z1034,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),Z1034,Z1034⟩,⟨Z1780,(R (zp true [26,35,55] [] 0 0 (by decide)) u56 56),Z1780,Z1780⟩,⟨bk49.2.1.2.1.2.2,(zp false [23,51,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,(zb 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 36 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1089,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72),Z1089,Z1089⟩,⟨Z1853,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1853,Z1853⟩,⟨Z2660,(R (zp false [27,30,57] [] 0 0 (by decide)) u95 95),Z2660,Z2660⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 62 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1236,(R (zp true [11,21,62] [] 0 0 (by decide)) u22 22),Z1236,Z1236⟩,⟨Z2043,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z2043,Z2043⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨Z605,(zp true [22,47] [16] 1 0 (by decide)),Z605,Z605⟩,⟨(R Z1412 u95 95),(zp true [14,26,37] [] 0 0 (by decide)),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,33,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨Z980,(R (R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u56 56) u72 72),Z980,Z980⟩,⟨Z1590,(R (zp true [21,26,28] [] 0 0 (by decide)) u22 22),Z1590,Z1590⟩,⟨(R Z2486 u80 80),(R (zp false [18,27,30] [] 0 0 (by decide)) u95 95),(R Z2486 u80 80),(R Z2486 u80 80)⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 42 0 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1149,(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),Z1149,Z1149⟩,⟨Z1879,(zp true [35,41,47] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.2.1.2.1,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z340,(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),Z340,Z340⟩,⟨(R Z1301 u90 90),(zp true [11,28,47] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2083,(R (zp false [3,6,30] [] 0 0 (by decide)) u95 95),Z2083,Z2083⟩,(zu 55 1 [63,39,23] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [28,31] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1430,(zp true [14,31,62] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk45.2.1.1.1.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,bk109.2.2.1.2.1⟩,⟨⟨Z1000,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72),Z1000,Z1000⟩,⟨Z1643,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u22 22) u56 56),Z1643,Z1643⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 48 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1165,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),Z1165,Z1165⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [47,55,62] [] 0 0 (by decide)) u56 56),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2776,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z2776,Z2776⟩⟩,⟨⟨Z459,(R (R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u72 72) u124 124),Z459,Z459⟩,⟨(R u26 Z1319 26),(zp true [11,38,41] [] 0 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2175,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,(R u26 (zu 57 0 [56,41,25] (by decide)) 26)⟩,⟨⟨(R u16 Z784 16),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1471,(R (zp true [14,55,62] [] 0 0 (by decide)) u56 56),Z1471,Z1471⟩,⟨bk109.1.2.1.2.1,(zp false [17,18,63] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z1022,(R (R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1022,Z1022⟩,⟨Z1731,(zp true [22,47,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.2.1.1,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨Z182,(m.conC 9 (by decide)),Z182,Z182⟩,⟨Z1197,(zp true [11,14,41] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨(R u70 Z1984 70),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u70 Z1984 70),(R u70 Z1984 70)⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [14,28] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1377,(zp true [14,19,62] [] 0 0 (by decide)),Z1377,Z1377⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk43.2.2.1.2.2.2⟩,⟨⟨(R Z934 u90 90),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1574,(zp true [19,31,41] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zu 63 1 [62,55,47] (by decide))⟩,⟨⟨Z1038,(R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72),Z1038,Z1038⟩,⟨Z1807,(R (zp true [26,41,55] [] 0 0 (by decide)) u56 56),Z1807,Z1807⟩,⟨bk49.2.1.1.1.1,(R (R (zp false [24,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 28 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
