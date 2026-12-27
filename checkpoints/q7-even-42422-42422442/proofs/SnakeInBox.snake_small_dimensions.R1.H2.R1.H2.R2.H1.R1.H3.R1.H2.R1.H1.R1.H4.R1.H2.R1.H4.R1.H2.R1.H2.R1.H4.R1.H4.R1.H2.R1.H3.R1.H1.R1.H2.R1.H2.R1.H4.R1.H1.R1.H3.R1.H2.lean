import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s31813 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 855777391849996330) (lf 57349)) (node (lf 97318121808009) (lf 837761899331797032) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893181639) (lf 7527136365566029725736) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 738665108095467528) (lf 15503777959) (lf 15503777959))) (node (node (lf 110510650499205) (lf 107212988088350) (lf 140753058463804) (lf 110510650499205)) (node (lf 62125695688749) (lf 1008918476381487180) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405666967751) (lf 1008919572671741998) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438324303) (lf 765702099425329164) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268876947) (lf 774711505823563816) (lf 10268876947) (lf 10268876947)) (node (lf 100617327796375) (lf 7527091320773662916632) (lf 100617327796375) (lf 100617327796375)) (node (lf 974937) (lf 9371873836529263165504) (lf 974937) (lf 974937)) (node (lf 8523800631) (lf 765690006005432334) (lf 8523800631) (lf 8523800631))) (node (node (lf 1581209) (lf 1116998271643877440) (lf 1581209) (lf 1581209)) (node (lf 69823350956063) (lf 819741997224280094) (lf 69823350956063) (lf 69823350956063)) (node (lf 794719) (lf 950352990869733412) (lf 794719) (lf 794719)) (node (lf 141304358969569) (lf 792723698397610020) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7010564485504485965872) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 1008900884195442732) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455614661) (lf 9372026945722454507560) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803303) (lf 6493992579054663139336) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885787659) (lf 131954482741360) (lf 9003056057440805912656) (lf 2885787659)) (node (lf 132504104607917) (lf 1117024658647875696) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434569) (lf 8265006136212335362102) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 93462515236876) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282175639) (lf 864785697394393132) (lf 12282175639) (lf 12282175639)) (node (lf 8120705079) (lf 7600923333064909127704) (lf 8120705079) (lf 8120705079)) (node (lf 2023647) (lf 8855446071655795523656) (lf 2023647) (lf 2023647)) (node (lf 141303956300009) (lf 1153025967741452302) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1351717) (lf 1144026468625399884) (lf 1351717) (lf 1351717)) (node (lf 140200551866527) (lf 9371783745845017919518) (lf 140200551866527) (lf 140200551866527)) (node (lf 17248821457) (lf 140752454991910) (lf 17248821457) (lf 17248821457)) (node (lf 3514795) (lf 1071946878650122276) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3195235) (lf 8560172052492199690288) (lf 1105927)) (node (lf 33538393350181) (lf 864791193677463606) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443769480) (lf 8855337969871575646252) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855486620552901755048) (lf 8560081958509419560968) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43432789794827) (lf 900827138058944536) (lf 43432789794827) (lf 43432789794827)) (node (lf 133603213598867) (lf 756688303369289752) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178579145) (lf 9371810782835944980538) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363505) (lf 140749299908620) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2080595987) (lf 139651063988270) (lf 2080595987) (lf 2080595987)) (node (lf 33539064487979) (lf 8855355973274968883224) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 9372026976508780085344) (lf 8120901657) (lf 8120901657)) (node (lf 2056379) (lf 6567806583544469602324) (lf 2056379) (lf 2056379))) (node (node (lf 127005875298439) (lf 1144050657881211000) (lf 127005875298439) (lf 127005875298439)) (node (lf 17248559295) (lf 8855355976573503766558) (lf 17248559295) (lf 17248559295)) (node (lf 1925315) (lf 936845485086998576) (lf 1925315) (lf 1925315)) (node (lf 3522841) (lf 765703200144965670) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133852209157) (lf 3424633) (lf 1153035865762168882) (lf 40133852209157)) (node (lf 34637904994319) (lf 918839886764146752) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432139) (lf 1144016568389681198) (lf 14027432139) (lf 14027432139)) (node (lf 1925325) (lf 1153035862943596552) (lf 1925325) (lf 1925325))) (node (node (lf 11879456911) (lf 107212987285534) (lf 11879456911) (lf 11879456911)) (node (lf 499733) (lf 7822194189957278826520) (lf 499733) (lf 499733)) (node (lf 1990867) (lf 7600959383852160712768) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 1071971067906097164) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572064459407374) (lf 1008913531397734458) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1126004372998013082) (lf 9372062965723380514840) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 614427) (lf 122606955347980) (lf 614427) (lf 614427)) (node (lf 115457101795695841518534718) (lf 1153035863748902932) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3288670245) (lf 756691608480841758) (lf 3288670245) (lf 3288670245)) (node (lf 97926681079912863791333380) (lf 7822194198753371848744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876133) (lf 17180549180) (lf 1876133) (lf 1876133)) (node (lf 3162411) (lf 8781587019075087368230) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1071950177185005610) (lf 1138821)) (node (lf 792726454291169416) (lf 954855489643642920) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893165191) (lf 8855301938875533361192) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642341) (lf 855758700151930888) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 92919001391241) (lf 107214598701110) (lf 8560172060188781084734) (lf 92919001391241)) (node (lf 35737416605737) (lf 954876380364570702) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405532717199) (lf 1117009263874179118) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735783) (lf 855774093314916364) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295441557) (lf 837761900606865448) (lf 14295441557) (lf 14295441557)) (node (lf 855784546461073558) (lf 9150404799263056248856) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 581655) (lf 9371900858127027437632) (lf 581655) (lf 581655)) (node (lf 16712130791) (lf 7231916388498450808846) (lf 16712130791) (lf 16712130791))) (node (node (lf 1843393) (lf 918844288233209928) (lf 1843393) (lf 1843393)) (node (lf 34638576082975) (lf 954849988058660894) (lf 34638576082975) (lf 34638576082975)) (node (lf 1843423) (lf 122606552842276) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 8781442902787499622436) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 1153019372953288752) (lf 4630585349)) (node (lf 837764100167843978) (lf 100065222246446) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912455614601) (lf 9150422824656682041388) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915945) (lf 8560027915313891016712) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624270987) (lf 139651064135806) (lf 13624270987) (lf 13624270987)) (node (lf 132503030800529) (lf 711652307095502872) (lf 132503030800529) (lf 132503030800529)) (node (lf 62128917192781) (lf 7527172402059630149686) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662138960) (lf 1044928579017981964) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12282224791) (lf 102265520603182) (lf 12282224791) (lf 12282224791)) (node (lf 532505) (lf 9150449835259330035736) (lf 532505) (lf 532505)) (node (lf 2023575) (lf 8855365009061525962828) (lf 2023575) (lf 2023575)) (node (lf 9445854497302812360920) (lf 9002947934765865107470) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 774711505958748292) (lf 1117005970372755534) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 9371810785588751548574) (lf 7822284265248361283614) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 876647) (lf 116009885728810) (lf 876647) (lf 876647)) (node (lf 3227913) (lf 7674701308757696561188) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 8560226095687728234544) (lf 9597689991)) (node (lf 97318390292645) (lf 1008906381753581622) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 8265096202707324796972) (lf 13893214411) (lf 13893214411)) (node (lf 8255266859) (lf 936823494652952584) (lf 8255266859) (lf 8255266859))) (node (node (lf 9961593105864873598986) (lf 927848735823216664) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1089973376418857106) (lf 7822176175558769311768) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132506252353737) (lf 8855337977568157040698) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175145137) (lf 107756703416332) (lf 16175145137) (lf 16175145137))) (node (node (lf 1269899) (lf 918841538581725238) (lf 1269899) (lf 1269899)) (node (lf 94905178124558541550665770) (lf 8855364980474223640600) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368537) (lf 1004399483054063624) (lf 14564368537) (lf 14564368537)) (node (lf 16846315707) (lf 6567833605142233874452) (lf 16846315707) (lf 16846315707))) (node (node (lf 1035927981061849222) (lf 83572547764248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 565315) (lf 8855446048566051340318) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 140751649767472) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 7674638259462424887334) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205152082650513412) (lf 3219847) (lf 1071961172301299772) (lf 9740205152082650513412)) (node (lf 25841409253391) (lf 1080969473349779520) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 954868679756480558) (lf 1695823) (lf 1695823)) (node (lf 1974477) (lf 747675606019325964) (lf 1974477) (lf 1974477))) (node (node (lf 14026940553) (lf 878304192522305566) (lf 14026940553) (lf 14026940553)) (node (lf 958485) (lf 9371720692151699734552) (lf 958485) (lf 958485)) (node (lf 102762974726248130400632900) (lf 9150485886046581620800) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641320661) (lf 1099009158747635724) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12819095703) (lf 1116999922454822970) (lf 12819095703) (lf 12819095703)) (node (lf 4094124077) (lf 7822176178857304195102) (lf 4094124077) (lf 4094124077)) (node (lf 2056415) (lf 14965768204) (lf 2056415) (lf 2056415)) (node (lf 140204578889919) (lf 7231871364596804927524) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 7046766629) (lf 837756401773658142) (lf 7046766629) (lf 7046766629)) (node (lf 112713432342661) (lf 9371720700947792756776) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 1071972722542493758) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 792726996932493354) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3539273) (lf 8781505956480817807402) (lf 1138823)) (node (lf 1044931881915957384) (lf 94567664042028) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535120453641) (lf 8855337967672552390696) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129453998121) (lf 140746615259144) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 6198790635083801870468) (lf 107215269789760) (lf 1153049060707205182) (lf 6198790635083801870468)) (node (lf 11215908654132681343016) (lf 1144027564714475598) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8781650092566125297806) (lf 1144037459110920238) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452495) (lf 1071946878649925644) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 1008898686447255592) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 7600896311467144855576) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827033) (lf 9150666030031676768320) (lf 1827033) (lf 1827033)) (node (lf 17114783975) (lf 1153018271159943182) (lf 17114783975) (lf 17114783975))) (node (node (lf 303139) (lf 1080973874818842696) (lf 303139) (lf 303139)) (node (lf 69823216672815) (lf 7084369466302363254814) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 1071979317867429924) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 7010564478907416199204) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 1044931877553012784) (lf 4630814725)) (node (lf 1053944578863022218) (lf 112159850332206) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595131529) (lf 7822284272944942678060) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899561) (lf 8560036922513145774088) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1206988890263601156) (lf 89620398587928) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1080961228892078224) (lf 7526983234382605828120) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595533) (lf 9371954895824997842998) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792259289136) (lf 801737494051029004) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1677893641) (lf 109964249595950) (lf 1677893641) (lf 1677893641)) (node (lf 991257) (lf 7822320290746845429784) (lf 991257) (lf 991257)) (node (lf 5973385289) (lf 8855392031758801862734) (lf 5973385289) (lf 5973385289)) (node (lf 1153058410315186392) (lf 6493992585651732906004) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1026915284114751620) (lf 1117009268907638868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581121) (lf 9371810767442782191646) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1071972721200316458) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 1153029267752779812) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3342697) (lf 1153049059767681072) (lf 10134610055)) (node (lf 96768634470564) (lf 864793392700719162) (lf 96768634470564) (lf 96768634470564)) (node (lf 13893197963) (lf 900819985864507438) (lf 13893197963) (lf 13893197963)) (node (lf 1925323) (lf 7231979435594699227144) (lf 1925323) (lf 1925323))) (node (node (lf 113810124972175) (lf 1080953530968047640) (lf 113810124972175) (lf 113810124972175)) (node (lf 417813) (lf 9371702677753190219800) (lf 417813) (lf 417813)) (node (lf 8265082710607389065360) (lf 8265069188806141919290) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132506789224625) (lf 134148203708428) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12550627467) (lf 1116999922186387510) (lf 12550627467) (lf 12550627467)) (node (lf 138001528610995) (lf 8855392002071987912728) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885001) (lf 1044957718224109576) (lf 16711885001) (lf 16711885001)) (node (lf 2056437) (lf 1153018271562596372) (lf 2056437) (lf 2056437))) (node (node (lf 22542605918217) (lf 900803498022076440) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 9372026940224896368670) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 122608700391484) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 7010564480006927826982) (lf 3227941) (lf 3227941)))) (node (node (node (lf 84122371432583) (lf 3408255) (lf 1044942872669356092) (lf 84122371432583)) (node (lf 61026049810447) (lf 927851484065415240) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465414) (lf 1144019866924613678) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1679533) (lf 1071934784021839884) (lf 1679533) (lf 1679533))) (node (node (lf 10134659219) (lf 918841536971112478) (lf 10134659219) (lf 10134659219)) (node (lf 7852040213) (lf 918817891967942680) (lf 7852040213) (lf 7852040213)) (node (lf 102762974726246480931749908) (lf 8265060184905422045248) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641205973) (lf 6493992582353198022670) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1302681) (lf 918841539252813888) (lf 1302681) (lf 1302681)) (node (lf 35738356244527) (lf 7084324430306089467934) (lf 35738356244527) (lf 35738356244527)) (node (lf 1728667) (lf 17181597708) (lf 1728667) (lf 1728667)) (node (lf 9445881521099733975230) (lf 6494019616045590200356) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727649128457) (lf 954849992085504030) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111747289221) (lf 1080956277062221864) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 1099000918584492112) (lf 16040927463) (lf 16040927463)) (node (lf 3244337) (lf 8560081977201117233194) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 8781587021274110623786) (lf 1204363)) (node (lf 58827831894059) (lf 900814493138354220) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729796874249) (lf 8855392010868080934952) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 8781289765007005958152) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379454317793767399558) (lf 116559172468820) (lf 1153035866970128452) (lf 7379454317793767399558)) (node (lf 106114751766697) (lf 1144030863249358932) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535523156041) (lf 7379562420672666271798) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144046262788374734) (lf 855775192826560524) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3691241495) (lf 107213926809644) (lf 3691241495) (lf 3691241495)) (node (lf 450585) (lf 9150422813661565763608) (lf 450585) (lf 450585)) (node (lf 1728711) (lf 8855355999663247949896) (lf 1728711) (lf 1728711)) (node (lf 2039929) (lf 1071934784022216718) (lf 2039929) (lf 2039929))) (node (node (lf 1351843) (lf 954875284275494988) (lf 1351843) (lf 1351843)) (node (lf 140200686117051) (lf 7084387480700872769566) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457348688) (lf 1004399485067329574) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162371) (lf 855774093315112996) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 7231979457584931782704) (lf 11074183301)) (node (lf 26941055131661) (lf 131951059927086) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769540) (lf 9371810775139363586092) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 7674611221371986198536) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9887797121270128132100) (lf 864774695634100248) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 8855148807692109463576) (lf 1466419) (lf 1466419)) (node (lf 114912858284177) (lf 7822284280641524072506) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175194289) (lf 936845484885409804) (lf 16175194289) (lf 16175194289))) (node (node (lf 14563877013) (lf 123158389325870) (lf 14563877013) (lf 14563877013)) (node (lf 8120508441) (lf 9371846792941266337816) (lf 8120508441) (lf 8120508441)) (node (lf 8120967257) (lf 9150593983432754987092) (lf 8120967257) (lf 8120967257)) (node (lf 8255332411) (lf 7674584206371291693076) (lf 8255332411) (lf 8255332411))) (node (node (lf 88859811084653856798556166) (lf 1117015865977405536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575921) (lf 8855337962174994251806) (lf 4362575921) (lf 4362575921)) (node (lf 1990887) (lf 116010288382000) (lf 1990887) (lf 1990887)) (node (lf 3211535) (lf 1153035864822644772) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 140749434224690) (lf 13356032135)) (node (lf 61026184060971) (lf 1080966174814896186) (lf 61026184060971) (lf 61026184060971)) (node (lf 42336231399437) (lf 900822184887795758) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 1153029265873731592) (lf 16040943787) (lf 16040943787))) (node (node (lf 927828394321764486) (lf 1144021517937393688) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7852236851) (lf 7084324427007554584600) (lf 7852236851) (lf 7852236851)) (node (lf 8855446076609772716176) (lf 9150593969139103825978) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16577896691) (lf 936856480001851404) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960965571011592206) (lf 900822190994817082) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001260109995) (lf 9150593950447406153752) (lf 138001260109995) (lf 138001260109995)) (node (lf 761931) (lf 116009482878988) (lf 761931) (lf 761931)) (node (lf 14093884496544902529118) (lf 1153019371074240532) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57727649128487) (lf 1008889889079164952) (lf 57727649128487) (lf 57727649128487)) (node (lf 55531042054213) (lf 7084324435803647606824) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241477) (lf 127558314950716) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 7231979452087373643814) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110511187370119) (lf 107213658325027) (lf 1071971067906097212) (lf 110511187370119)) (node (lf 91277957943850287122169870) (lf 1117002668415320136) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644899552838074382) (lf 1117002666804314158) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856897103) (lf 81367887151116) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1220629) (lf 1008913529518686238) (lf 1220629) (lf 1220629)) (node (lf 7986470967) (lf 1080947480969199640) (lf 7986470967) (lf 7986470967)) (node (lf 972894631594852500) (lf 7822347334334842257472) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523817079) (lf 8781388847497343172622) (lf 8523817079) (lf 8523817079))) (node (node (lf 12953313433) (lf 1008911880586788928) (lf 12953313433) (lf 12953313433)) (node (lf 35738356211743) (lf 8264916051025648255006) (lf 35738356211743) (lf 35738356211743)) (node (lf 1126021966727823514) (lf 122605076447246) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 17249067249) (lf 7674611236765148987428) (lf 17249067249) (lf 17249067249))) (node (node (lf 128104447402149) (lf 1144001176435408926) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 8264961092519480180776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 140753059340392) (lf 16577847527) (lf 16577847527)) (node (lf 3506491) (lf 801734196187250730) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 882798990016872490) (lf 90119)) (node (lf 128104984289445) (lf 864783497096069160) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503794375) (lf 7600923341861002149928) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 765686706262343688) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92919001325701) (lf 94568939913260) (lf 140753461166140) (lf 92919001325701)) (node (lf 35737416622121) (lf 1080976070419546188) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912858267791) (lf 1144027563506122798) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438291535) (lf 792723697592205324) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108257235091) (lf 878296496611885096) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968418983) (lf 7822239225953552613400) (lf 135801968418983) (lf 135801968418983)) (node (lf 729111) (lf 8265096213702441074752) (lf 729111) (lf 729111)) (node (lf 113039213253971786519593014) (lf 8781415869095107444750) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1843353) (lf 1116999922857476160) (lf 1843353) (lf 1843353)) (node (lf 34638576148527) (lf 837756396002197534) (lf 34638576148527) (lf 34638576148527)) (node (lf 778319) (lf 950356289404665892) (lf 778319) (lf 778319)) (node (lf 141304358969537) (lf 7231916400593078714404) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 872488965) (lf 3391829) (lf 7674647272159237783600) (lf 872488965)) (node (lf 102815948431499) (lf 1080958478233501740) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147973) (lf 864785690750468140) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 738665109706276872) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2885804043) (lf 136350381768824) (lf 1153049061915164752) (lf 2885804043)) (node (lf 132503030833297) (lf 1144046256412147824) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192783) (lf 8855301946572114755638) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 855777391849848844) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546515) (lf 864785690951942188) (lf 10671546515) (lf 10671546515)) (node (lf 3691323417) (lf 7822284261949826400280) (lf 3691323417) (lf 3691323417)) (node (lf 1826967) (lf 9371954905720602493000) (lf 1826967) (lf 1826967)) (node (lf 141303956283625) (lf 8781532962685419290638) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3020234789) (lf 954876383787122766) (lf 3020234789) (lf 3020234789)) (node (lf 140200551833759) (lf 7379562407478526738462) (lf 140200551833759) (lf 140200551833759)) (node (lf 1153045214564909264) (lf 950356289807319082) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3547567) (lf 1098968476816998436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 8781532981377116962864) (lf 1006706695)) (node (lf 26941055082509) (lf 900819990696493110) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443753096) (lf 7600977387255553949740) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579047833768) (lf 8781442887394336833544) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 43432789794823) (lf 918823944382414872) (lf 43432789794823) (lf 43432789794823)) (node (lf 837769598262853778) (lf 6715371531134182948888) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912724066449) (lf 7600959380553625829434) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507191877809) (lf 97860561813516) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3959676955) (lf 837769597188259894) (lf 3959676955) (lf 3959676955)) (node (lf 67624059232299) (lf 9150503878454858579992) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101272277) (lf 9372063005305799114848) (lf 15101272277) (lf 15101272277)) (node (lf 17114816755) (lf 765693304540315668) (lf 17114816755) (lf 17114816755))) (node (node (lf 819747502366670982) (lf 711652313672171544) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 17248559281) (lf 9371864810638310735902) (lf 17248559281) (lf 17248559281)) (node (lf 1925283) (lf 1044957720908464176) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 6567833615037838524454) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 1153055656971763762) (lf 40134926082057)) (node (lf 61027123601455) (lf 927847086018904128) (lf 61027123601455) (lf 61027123601455)) (node (lf 13758980293) (lf 900825483422728238) (lf 13758980293) (lf 13758980293)) (node (lf 1925293) (lf 1153049057083326472) (lf 1925293) (lf 1925293))) (node (node (lf 14026940559) (lf 819744752982736926) (lf 14026940559) (lf 14026940559)) (node (lf 958525) (lf 8264916047727113371672) (lf 958525) (lf 958525)) (node (lf 1728659) (lf 7822320312737077985344) (lf 1728659) (lf 1728659)) (node (lf 7852679253) (lf 1098992666072973324) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671579287) (lf 1080966176089964602) (lf 10671579287) (lf 10671579287)) (node (lf 1126002723126591642) (lf 6346436652957855711262) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007643) (lf 116010288283660) (lf 1007643) (lf 1007643)) (node (lf 141304358985919) (lf 6494001601647080685604) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 26940786647049) (lf 774706006990356510) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115941660810297348) (lf 8264916056523206393896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 17181597756) (lf 16443547845) (lf 16443547845)) (node (lf 3195179) (lf 1153035864956862502) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1098971775351881770) (lf 1204357)) (node (lf 1044931881915957412) (lf 1008898685172187176) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15503777927) (lf 9150449844055423057960) (lf 15503777927) (lf 15503777927)) (node (lf 62129454227529) (lf 882780298318807048) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 110511187435657) (lf 102265521307706) (lf 8560226103384309628990) (lf 110511187435657)) (node (lf 62125695672361) (lf 1008919575893114958) (lf 62125695672361) (lf 62125695672361)) (node (lf 131405532684431) (lf 1144030862041055278) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192058063) (lf 882795691481792524) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108257235077) (lf 878307491728326696) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220161190) (lf 7084387477402337886232) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 974871) (lf 8855446067257749012544) (lf 974871) (lf 974871)) (node (lf 16712130743) (lf 7674638246268285353998) (lf 16712130743) (lf 16712130743))) (node (node (lf 12953264273) (lf 927851487487967304) (lf 12953264273) (lf 12953264273)) (node (lf 69823216705583) (lf 1008893184392413214) (lf 69823216705583) (lf 69823216705583)) (node (lf 1827023) (lf 950373881590972452) (lf 1827023) (lf 1827023)) (node (lf 17249018049) (lf 9002803831672416895012) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 855780690384879664) (lf 2483134469)) (node (lf 1053944578930204834) (lf 102264245534766) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128107132035269) (lf 7379562415175108132908) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 8781388844198808289288) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476885643) (lf 878288798956634136) (lf 11476885643) (lf 11476885643)) (node (lf 132504104607889) (lf 6862900447727854010392) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192777) (lf 9150485880549023481910) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662138928) (lf 1071950177184858124) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12282159239) (lf 107214866432046) (lf 12282159239) (lf 12282159239)) (node (lf 991297) (lf 9371810764144247308312) (lf 991297) (lf 991297)) (node (lf 9076798002143725928598) (lf 8855446073854818779212) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1153058410315284712) (lf 1153035863346249742) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1026915284316102818) (lf 1144027568137027662) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1144019871287689374) (lf 8265006123018195828766) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 106994141370981130044981282) (lf 122606955495466) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 9002866882067200196644) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 8781587024572645507120) (lf 10134560903)) (node (lf 11879686315) (lf 1080963975791640630) (lf 11879686315) (lf 11879686315)) (node (lf 15772262603) (lf 9150593961442522431532) (lf 15772262603) (lf 15772262603)) (node (lf 7181262891) (lf 1044909887320457224) (lf 7181262891) (lf 7181262891))) (node (node (lf 9961593105864873598982) (lf 954870333587488792) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8929061901273685835922) (lf 8264898033328603856920) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085524113) (lf 9150485882748046737466) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248952529) (lf 114354578489356) (lf 17248952529) (lf 17248952529))) (node (node (lf 1532059) (lf 927848737836482614) (lf 1532059) (lf 1532059)) (node (lf 94905178124558541550665754) (lf 9150512885654113337368) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272265) (lf 116007604027400) (lf 15101272265) (lf 15101272265)) (node (lf 16846250171) (lf 792714902304587796) (lf 16846250171) (lf 16846250171))) (node (node (lf 1384489) (lf 819738704729260056) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 9150593953745941037086) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 140752455073840) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 8560081975002093977638) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605869319544422404) (lf 3416479) (lf 1098982770468175932) (lf 79791760605869319544422404)) (node (lf 61026049810471) (lf 1116998270368809024) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806735) (lf 1008911876090232878) (lf 61028331806735) (lf 61028331806735)) (node (lf 1974445) (lf 765690004797243404) (lf 1974445) (lf 1974445))) (node (node (lf 114910844559497) (lf 864780749256523806) (lf 114910844559497) (lf 114910844559497)) (node (lf 4093943829) (lf 837753097467314200) (lf 4093943829) (lf 4093943829)) (node (lf 102762089264516544363790356) (lf 9371846814931498893376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662549) (lf 140753461166092) (lf 16443662549) (lf 16443662549))) (node (node (lf 12819095695) (lf 1144016570873266234) (lf 12819095695) (lf 12819095695)) (node (lf 4362575917) (lf 8264898036627138740254) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 116012436029452) (lf 1826971) (lf 1826971)) (node (lf 140204578824383) (lf 7674593222366639472676) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727112224777) (lf 864777999537930270) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 864783491727212584) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 140751649882174) (lf 7449944167) (lf 7449944167)) (node (lf 3457327) (lf 7010555475006696325162) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 7674728333653995716650) (lf 1204359)) (node (lf 1044931881915941000) (lf 819749699845537836) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729796874309) (lf 8265060171711282511912) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 6051171642093026263048) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7379382255801213173892) (lf 109964250185800) (lf 8560226106682844512324) (lf 7379382255801213173892)) (node (lf 11216124826914795126824) (lf 1008922874427998292) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8781650092566125265038) (lf 1117024657037197358) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017742) (lf 1098968476816801804) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080579607) (lf 1008913530189774888) (lf 2080579607) (lf 2080579607)) (node (lf 9076653868811560468630) (lf 7822257240352062128152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777863) (lf 9372026958916594040896) (lf 1777863) (lf 1777863)) (node (lf 17114783927) (lf 8781451897892126474254) (lf 17114783927) (lf 17114783927))) (node (node (lf 319523) (lf 1117002671837872200) (lf 319523) (lf 319523)) (node (lf 69823216672799) (lf 7379517371482252951582) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738600517712) (lf 140751649669156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956250849) (lf 7674647265562168016932) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 1071953475719888944) (lf 10000343173)) (node (lf 1417261) (lf 113259361976366) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 8265006130714777223212) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108474212521) (lf 1153012773199069192) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1207006482449645572) (lf 107212584632344) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1080969475564863632) (lf 7600770210677578252312) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 114912858316945) (lf 7379562422871689527354) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194345) (lf 96761050169356) (lf 16175194345) (lf 16175194345))) (node (node (lf 10330573011789929414664) (lf 112163272884270) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362412057) (lf 8265042148516679974936) (lf 4362412057) (lf 4362412057)) (node (lf 8120901717) (lf 8855446074954330406990) (lf 8120901717) (lf 8120901717)) (node (lf 1153058410180968664) (lf 6567779561946705330196) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 30239724216359) (lf 1144030866671910996) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592317) (lf 7527172388865490616350) (lf 4362592317) (lf 4362592317)) (node (lf 1876163) (lf 1098994318964588586) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 8560226089090658467876) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 882803388063383602) (lf 11208351879)) (node (lf 26941189349415) (lf 900822189719748666) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772246155) (lf 1008906378532012078) (lf 15772246155) (lf 15772246155)) (node (lf 1925291) (lf 7674701293364533772296) (lf 1925291) (lf 1925291))) (node (node (lf 711647915559436422) (lf 1080971123154092056) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 958515) (lf 774702701878804504) (lf 958515) (lf 958515)) (node (lf 8855378520966094717072) (lf 8855364999165921312826) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303419117745) (lf 17180360716) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269909) (lf 1144021519950659638) (lf 1269909) (lf 1269909)) (node (lf 105015911211163) (lf 9150539907251877609496) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 1071979315988381704) (lf 14564270233) (lf 14564270233)) (node (lf 2105589) (lf 801722101559345172) (lf 2105589) (lf 2105589))) (node (node (lf 57727112241189) (lf 918817896531591192) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 774711497971826728) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 116012436029500) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 8560090982201348735014) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92918464454791) (lf 3473791) (lf 1071964470836232252) (lf 92918464454791)) (node (lf 34637770711055) (lf 954873081829687368) (lf 34637770711055) (lf 34637770711055)) (node (lf 100948774286038799349235726) (lf 918844280247222318) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080992568731861164) (lf 765693303332175884) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 10403094675) (lf 927848736225869854) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 927825091356901400) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 8855355995265201438784) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443547861) (lf 738668408241160206) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302673) (lf 927848738507571264) (lf 1302673) (lf 1302673)) (node (lf 35738356244511) (lf 7379472335485979164702) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056395) (lf 17181696012) (lf 2056395) (lf 2056395)) (node (lf 9445881521099197104318) (lf 6567806592340562624548) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7046766601) (lf 1008893187614048286) (lf 7046766601) (lf 7046766601)) (node (lf 8412670172896167502018) (lf 1116985074618056744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 140751650029648) (lf 16577798375) (lf 16577798375)) (node (lf 3309873) (lf 8781442906086034505770) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 1153035865225297962) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 918828891647868972) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99135754527527676485877828) (lf 8855446054063609479208) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751456828358694338600) (lf 9002650693891923230728) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7379454317793767399556) (lf 116561319952468) (lf 8781695121958818873412) (lf 7379454317793767399556)) (node (lf 97318390276241) (lf 1080987065535823968) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750412365) (lf 7527136373262611120182) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788341966) (lf 140748628738060) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10268893331) (lf 819749701120606252) (lf 10268893331) (lf 10268893331)) (node (lf 991287) (lf 9371783742546483036184) (lf 991287) (lf 991287)) (node (lf 2023635) (lf 9150503904843137646664) (lf 2023635) (lf 2023635)) (node (lf 8121131113) (lf 140747018305550) (lf 8121131113) (lf 8121131113))) (node (node (lf 1368227) (lf 1008918479804039244) (lf 1368227) (lf 1368227)) (node (lf 140200686117047) (lf 7379535385880762466334) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457315920) (lf 116009617293350) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195139) (lf 882795691481989156) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 7674701315354766327856) (lf 13221666949)) (node (lf 33538124898341) (lf 136349106503726) (lf 33538124898341) (lf 33538124898341)) (node (lf 7969930299079227113608) (lf 7527172396562072010796) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835670185) (lf 792708305234821128) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1207006484530044932) (lf 864780748853870616) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 3959873587) (lf 9150296712871999160344) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353743) (lf 8265006138411358617658) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363561) (lf 1044931877552914444) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14563877001) (lf 131954482479150) (lf 14563877001) (lf 14563877001)) (node (lf 1531963) (lf 7600977376260437671960) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 9371954912317672259668) (lf 6510288921) (lf 6510288921)) (node (lf 2089211) (lf 9002749779680795328532) (lf 2089211) (lf 2089211))) (node (node (lf 88859811120682653817520134) (lf 1144037463741677664) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702576) (lf 9150485867354883948574) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892547) (lf 122607358148656) (lf 1892547) (lf 1892547)) (node (lf 3293455) (lf 1153049058962374692) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 7674701316454277955634) (lf 7305658333200028598407)) (node (lf 34637904994343) (lf 1116994971833925690) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388872717) (lf 954865381221548078) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 8560226073697495678984) (lf 16846250155) (lf 16846250155))) (node (node (lf 927828394254614662) (lf 756694358199435294) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3422855189) (lf 7379472332187444281368) (lf 3422855189) (lf 3422855189)) (node (lf 696403) (lf 9371954898024021098554) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 1098986069003108364) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960982613777399830) (lf 900827140340645946) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 855786745484361882) (lf 9371954879332323426328) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007709) (lf 122606552645644) (lf 1007709) (lf 1007709)) (node (lf 14093884496544902398014) (lf 1098959680723976212) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2751782921) (lf 1080947483117223960) (lf 2751782921) (lf 2751782921)) (node (lf 55531042086981) (lf 7379472340983537303592) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 130856849883196) (lf 15638241445) (lf 15638241445)) (node (lf 3227943) (lf 8560145025396877279270) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110512261111943) (lf 13086605347) (lf 1098992666072973372) (lf 110512261111943)) (node (lf 1450033) (lf 1144024266179592264) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 1144024264971190318) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574799) (lf 1071938082556772364) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46730922074131) (lf 1080971123556745246) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015642841255) (lf 1116976278525034520) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098997070630109332) (lf 8265069192104676802624) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147447) (lf 1153011674090078222) (lf 8121147447) (lf 8121147447))) (node (node (lf 15100797081) (lf 1008913531800387648) (lf 15100797081) (lf 15100797081)) (node (lf 69823350956087) (lf 8855211861385427648542) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321749) (lf 1071979316391034894) (lf 6510321749) (lf 6510321749)) (node (lf 17249067233) (lf 8560054952304818077732) (lf 17249067233) (lf 17249067233))) (node (node (lf 97318121824393) (lf 774711504548495400) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172895966150788) (lf 7084387486198430908456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 1099009165928333422) (lf 16040911047) (lf 16040911047)) (node (lf 3522875) (lf 7010564482205951082538) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 936842186350624810) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 900812294115098664) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 7822284270745919422504) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 792708304429219848) (lf 1908841) (lf 1908841))) (node (node (lf 110511187370117) (lf 13087408174) (lf 140753863868476) (lf 110511187370117)) (node (lf 62125695688745) (lf 1117004867438575692) (lf 62125695688745) (lf 62125695688745)) (node (lf 131405666967695) (lf 1008922871206674478) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438094895) (lf 801730896981164044) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295408787) (lf 92369915854888) (lf 14295408787) (lf 14295408787)) (node (lf 105015642742935) (lf 8264961083723387158552) (lf 105015642742935) (lf 105015642742935)) (node (lf 778263) (lf 8855392024062220468288) (lf 778263) (lf 778263)) (node (lf 16712130803) (lf 6567833601843698991118) (lf 16712130803) (lf 16712130803))) (node (node (lf 1581201) (lf 1144019869408149568) (lf 1581201) (lf 1581201)) (node (lf 34638576148511) (lf 864777994169073694) (lf 34638576148511) (lf 34638576148511)) (node (lf 1040479) (lf 1004399484933111844) (lf 1040479) (lf 1040479)) (node (lf 141304358904033) (lf 7674638258362913259556) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 8781451916583824146480) (lf 1409359877)) (node (lf 129205167038635) (lf 1116987275252531244) (lf 129205167038635) (lf 129205167038635)) (node (lf 110514274869385) (lf 1008900880973807660) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404841) (lf 7010501413119470108680) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403045515) (lf 136352529252472) (lf 1153052360450097232) (lf 10403045515)) (node (lf 106114751733905) (lf 1144050654458658936) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750395977) (lf 9150449851752004452406) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 882798990016725004) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282159251) (lf 878307491996762156) (lf 12282159251) (lf 12282159251)) (node (lf 8120623129) (lf 8265006119719660945432) (lf 8120623129) (lf 8120623129)) (node (lf 2023623) (lf 9150666034429723279432) (lf 2023623) (lf 2023623)) (node (lf 136905641238745) (lf 9002893891570336563214) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88255274378863047984037892) (lf 1008919579315667022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 864796144299327646) (lf 7527136360068471586846) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 843877) (lf 1004399485335765034) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 140748494700580) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 9002893910262034235440) (lf 2617319431)) (node (lf 33538393350157) (lf 918834389206007862) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 8265060173910305767468) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 1153018270757289992) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 43433863667727) (lf 918841536568459288) (lf 43433863667727) (lf 43433863667727)) (node (lf 1089973376620322978) (lf 7084306412609045069848) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709085556881) (lf 7822320309438543102010) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248952553) (lf 1098976173398310924) (lf 17248952553) (lf 17248952553))) (node (node (lf 1302683) (lf 864791194952532022) (lf 1302683) (lf 1302683)) (node (lf 34638576115755) (lf 9371864807339775852568) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 1004392885984198664) (lf 14564368585) (lf 14564368585)) (node (lf 17114816747) (lf 7010528441314304147476) (lf 17114816747) (lf 17114816747))) (node (node (lf 1035927981128999074) (lf 756688309945958424) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 140750441922736) (lf 8265069173412979130398) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990851) (lf 1071979318672736304) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 792724797909237798) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740061028098481635332) (lf 3506553) (lf 882809985133166652) (lf 9740061028098481635332)) (node (lf 61026184060943) (lf 954868683783176256) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027432133) (lf 918839882200645678) (lf 14027432133) (lf 14027432133)) (node (lf 15772262573) (lf 666610811518697484) (lf 15772262573) (lf 15772262573))) (node (node (lf 114910844559503) (lf 878301993499017246) (lf 114910844559503) (lf 114910844559503)) (node (lf 303125) (lf 8855211858086892765208) (lf 303125) (lf 303125)) (node (lf 1744981) (lf 8265042170506912530496) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 140751447654412) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671579279) (lf 1080971125435793466) (lf 10671579279) (lf 10671579279)) (node (lf 4362575931) (lf 756691601904173086) (lf 4362575931) (lf 4362575931)) (node (lf 104576584825608356753915930) (lf 122607358050316) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358953151) (lf 6567788577942053109796) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 57727649128485) (lf 86871082647582) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747322053) (lf 8855211866882985787432) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 17180647484) (lf 16443547813) (lf 16443547813)) (node (lf 3244331) (lf 1153049059096592422) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 140748897353770) (lf 1335429)) (node (lf 8560081976655523119240) (lf 1080956279210246184) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1646665) (lf 9371810772940340330536) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 936823494652559368) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 110512261177481) (lf 107214867136570) (lf 8781587032269226901566) (lf 110512261177481)) (node (lf 62126769446957) (lf 1080977169931173966) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125297862) (lf 1080987063388209198) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 936838887815544844) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295408773) (lf 900827139132686376) (lf 14295408773) (lf 14295408773)) (node (lf 1107989974220161174) (lf 7379535382582227583000) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103367511432038938879508502) (lf 9150593972437638709312) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783987) (lf 8560081961807954444302) (lf 17114783987) (lf 17114783987))) (node (node (lf 15101075609) (lf 954873085252239432) (lf 15101075609) (lf 15101075609)) (node (lf 69823216705567) (lf 1144001175226794014) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 1004417077119418404) (lf 2089183) (lf 2089183)) (node (lf 17248952545) (lf 1153018272636338212) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 882802288551755824) (lf 4630618117)) (node (lf 1053936882281627786) (lf 105562780467246) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455598217) (lf 7527136367765052981292) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803301) (lf 1153011673687425032) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624500363) (lf 774708756306296856) (lf 13624500363) (lf 13624500363)) (node (lf 864788446778294416) (lf 7084261376612771282968) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912858317001) (lf 9371846809433940754486) (lf 114912858317001) (lf 114912858317001)) (node (lf 1657386792661942320) (lf 1098971775351734284) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 6715326495144419672198) (lf 105564055535662) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 335897) (lf 7527172385566955733016) (lf 335897) (lf 335897)) (node (lf 1777753) (lf 9371954907919625748556) (lf 1777753) (lf 1777753)) (node (lf 1153058410315284696) (lf 8781695092272004923406) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 8412490009117514285188) (lf 1008922877850550356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1144019871287656606) (lf 8855301933377975222302) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892581) (lf 950367284923760682) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 1153025969217847332) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3228009) (lf 9002947953457562779696) (lf 11208302727)) (node (lf 11611234469) (lf 1116992772810670134) (lf 11611234469) (lf 11611234469)) (node (lf 13758980235) (lf 837769590141796398) (lf 13758980235) (lf 13758980235)) (node (lf 1958123) (lf 1071931485487333384) (lf 1958123) (lf 1958123))) (node (node (lf 113809185431691) (lf 1008895936929988632) (lf 113809185431691) (lf 113809185431691)) (node (lf 499763) (lf 8855193843688383250456) (lf 499763) (lf 499763)) (node (lf 132505178546321) (lf 8265060181606887161914) (lf 132505178546321) (lf 132505178546321)) (node (lf 17248952497) (lf 127550328635404) (lf 17248952497) (lf 17248952497))) (node (node (lf 12550660251) (lf 1008906383028650038) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550600218) (lf 9371873814539030609944) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711950553) (lf 122604673794056) (lf 16711950553) (lf 16711950553)) (node (lf 17249034485) (lf 7674638249566820237332) (lf 17249034485) (lf 17249034485))) (node (node (lf 26940786663461) (lf 837753103238774808) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630403) (lf 9371954882630858309662) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 116010422599730) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 8781442903887011250214) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205152083657170950) (lf 3359103) (lf 140750239547452) (lf 9740205152083657170950)) (node (lf 34637770743823) (lf 1144019868133081152) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028197556239) (lf 1080969471201902638) (lf 61028197556239) (lf 61028197556239)) (node (lf 1876173) (lf 792711602964119564) (lf 1876173) (lf 1876173))) (node (node (lf 14027202705) (lf 878307491057238046) (lf 14027202705) (lf 14027202705)) (node (lf 7852236837) (lf 864774695634190360) (lf 7852236837) (lf 7852236837)) (node (lf 102762974726248130400632852) (lf 7600977398250670227520) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114405) (lf 6493920524759159963662) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014032031887) (lf 900825489529700416) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 9371702681051725103134) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 122609505796108) (lf 1728715) (lf 1728715)) (node (lf 140204310388927) (lf 8560036937906308562980) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3288670217) (lf 900806796556959774) (lf 3288670217) (lf 3288670217)) (node (lf 117111478853765) (lf 927833887449923624) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 140752455188542) (lf 7047274535) (lf 7047274535)) (node (lf 3178801) (lf 7231916403891613597738) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 1153029268155433002) (lf 1335431)) (node (lf 1400875) (lf 837764098355052588) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 8855364989270316662824) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820872) (lf 6493893499862860808200) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7379454313395251101828) (lf 112163273441356) (lf 8781587035567761784900) (lf 7379454313395251101828)) (node (lf 11216124835161333678120) (lf 1080980468466057300) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8781650092016033906830) (lf 1144050653250650158) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374758) (lf 140748494503948) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 2080563219) (lf 1144021519011135528) (lf 2080563219) (lf 2080563219)) (node (lf 532535) (lf 8264979098121896673304) (lf 532535) (lf 532535)) (node (lf 2023641) (lf 9372062987713613070400) (lf 2023641) (lf 2023641)) (node (lf 16577781943) (lf 882783596854083598) (lf 16577781943) (lf 16577781943))) (node (node (lf 352291) (lf 1144024269602144328) (lf 352291) (lf 352291)) (node (lf 69823216607263) (lf 8264961087021922041886) (lf 69823216607263) (lf 69823216607263)) (node (lf 12986944728738600517712) (lf 140752454975524) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956250817) (lf 9002812838871671652388) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 1098975073886765104) (lf 11074084997)) (node (lf 26941055131685) (lf 116557896908846) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013001) (lf 8855301941074556616748) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905372803273) (lf 6494019600652427411464) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9887797121270128132100) (lf 837759151089598488) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1080969475564830864) (lf 7822131139562495524888) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 123709085573321) (lf 7527136375461634375738) (lf 123709085573321) (lf 123709085573321)) (node (lf 17248952559) (lf 855780690384781324) (lf 17248952559) (lf 17248952559))) (node (node (lf 10268893333) (lf 113262784528430) (lf 10268893333) (lf 10268893333)) (node (lf 8120705065) (lf 8855337958876459368472) (lf 8120705065) (lf 8120705065)) (node (lf 5973385241) (lf 9371954909019137376334) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 738671706776043540) (lf 2056315) (lf 2056315))) (node (node (lf 88858040197222780681601030) (lf 1080987068958376032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356260913) (lf 7822320294045380313118) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876131) (lf 140751649718314) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 8781587017975575740452) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 1044932977064640562) (lf 13355835527)) (node (lf 34637904994347) (lf 954865385248292922) (lf 34637904994347) (lf 34637904994347)) (node (lf 8634004080183119200394) (lf 1144014369366392878) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 8560145008904202862600) (lf 16846282987) (lf 16846282987))) (node (node (lf 927820697673220230) (lf 1116982327987077144) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4094058533) (lf 6715389545532692463640) (lf 4094058533) (lf 4094058533)) (node (lf 8855446076609906966672) (lf 8265096210403906191418) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9445818464106941382832) (lf 936853181466918924) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1261716) (lf 864793393975787578) (lf 1261716) (lf 1261716)) (node (lf 138001528610987) (lf 9371900836136794882072) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711884953) (lf 140751649439752) (lf 16711884953) (lf 16711884953)) (node (lf 17181917428) (lf 7010564470111323176980) (lf 17181917428) (lf 17181917428))) (node (node (lf 3288670247) (lf 927825095786348568) (lf 3288670247) (lf 3288670247)) (node (lf 55530505183301) (lf 6715389554328785485864) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908965) (lf 122609505796156) (lf 1908965) (lf 1908965)) (node (lf 3326245) (lf 1071947978161750054) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110510650499207) (lf 3506559) (lf 140750642249788) (lf 110510650499207)) (node (lf 61026049777679) (lf 1008916277358231624) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 1008916274136809518) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 792714901499052044) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 954870333990141982) (lf 12013707411) (lf 12013707411)) (node (lf 3691405351) (lf 954846689523777560) (lf 3691405351) (lf 3691405351)) (node (lf 134704470204565) (lf 9150503900445091135552) (lf 134704470204565) (lf 134704470204565)) (node (lf 1117027414004498644) (lf 7010501416418004992014) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1581215) (lf 954868685058244672) (lf 1581215) (lf 1581215)) (node (lf 69823350956091) (lf 7527046288075924013086) (lf 69823350956091) (lf 69823350956091)) (node (lf 1663131) (lf 1004392886386851854) (lf 1663131) (lf 1663131)) (node (lf 9408965512754617893054) (lf 765702100633337892) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 97318121824421) (lf 1080950781652107294) (lf 97318121824421) (lf 97318121824421)) (node (lf 7822338331541218279556) (lf 1144006672784932904) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 140752455336016) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 9002803834970951778346) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597579) (lf 3490127) (lf 1153052357899960362) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 927836090902626348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135164195684672269221896) (lf 9150593959243499175976) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487591464) (lf 1152999579059339272) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1138699) (lf 123156242235488) (lf 1153049061109858372) (lf 1138699)) (node (lf 132503030833321) (lf 1117015862554853472) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843434573) (lf 7600923349557583544374) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144045712696983758) (lf 792726996127137804) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671562903) (lf 837764099630121004) (lf 10671562903) (lf 10671562903)) (node (lf 4362526761) (lf 7379562404179991855128) (lf 4362526761) (lf 4362526761)) (node (lf 1728663) (lf 8855365006862502707272) (lf 1728663) (lf 1728663)) (node (lf 13872496543863466164312) (lf 7674701296663068655630) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1400995) (lf 1080976073842098252) (lf 1400995) (lf 1400995)) (node (lf 105015911309471) (lf 8264979101420431556638) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101272273) (lf 1071979318001647654) (lf 15101272273) (lf 15101272273)) (node (lf 3252619) (lf 936838887815741476) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 8781505959779352690736) (lf 13221798021)) (node (lf 24741897609229) (lf 139647641436206) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 7600959372857044434988) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579048063176) (lf 7231916385199915925512) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1171471) (lf 864774695835664408) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 9371657641756916432920) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573265) (lf 8855301948771138011194) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192074449) (lf 1071953475719790604) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 972861642219094152) (lf 136350381572142) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638710399027) (lf 7822338305145354944536) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901705) (lf 9150666041026793046100) (lf 8120901705) (lf 8120901705)) (node (lf 2056435) (lf 1153011674492731412) (lf 2056435) (lf 2056435))) (node (node (lf 100616656707719) (lf 1117024662070427760) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575601) (lf 9371846796239801221150) (lf 12953575601) (lf 12953575601)) (node (lf 1892515) (lf 950363986791481392) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 1153055656032239652) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3252619) (lf 8560145031993947045938) (lf 1122313)) (node (lf 26941189316623) (lf 1144016569598197818) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 1008908577555300398) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 8781587002582412951560) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956873) (lf 878294296917508126) (lf 9731956873) (lf 9731956873)) (node (lf 7852154917) (lf 7527046284777389129752) (lf 7852154917) (lf 7852154917)) (node (lf 1745107) (lf 9372026955618059157562) (lf 1745107) (lf 1745107)) (node (lf 16846315699) (lf 140750642249740) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960982613777399822) (lf 918841538850160698) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126004372998078634) (lf 9150666008041444212760) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 761883) (lf 116009617113100) (lf 761883) (lf 761883)) (node (lf 14093884496544365527102) (lf 140747420958740) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7046766631) (lf 1116976280136253464) (lf 7046766631) (lf 7046766631)) (node (lf 46734412128261) (lf 7527046293573482151976) (lf 46734412128261) (lf 46734412128261)) (node (lf 2007269) (lf 134154579509308) (lf 2007269) (lf 2007269)) (node (lf 3309863) (lf 8781505954281794551846) (lf 3309863) (lf 3309863)))) (node (node (node (lf 84122371432581) (lf 89620399390744) (lf 140751447654460) (lf 84122371432581)) (node (lf 26941189365801) (lf 927853683088670796) (lf 26941189365801) (lf 26941189365801)) (node (lf 131405666967755) (lf 1008918473160097838) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574767) (lf 1098959680723648524) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5704458261) (lf 1116999920575774750) (lf 5704458261) (lf 5704458261)) (node (lf 105015642841239) (lf 1143997876691910680) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098995421161226388) (lf 8855365002464456196160) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800691) (lf 747675607495917582) (lf 8523800691) (lf 8523800691))) (node (node (lf 12953313425) (lf 1080969474624847936) (lf 12953313425) (lf 12953313425)) (node (lf 35738356146207) (lf 9150359766565317345310) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510321741) (lf 950352989795991572) (lf 6510321741) (lf 6510321741)) (node (lf 17249067201) (lf 8781415881189735350308) (lf 17249067201) (lf 17249067201))) (node (node (lf 128104984289447) (lf 92368640786472) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630279) (lf 8264979106917989695528) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 140753461993582) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 8560090984400371990570) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1106053) (lf 3195205) (lf 1044928579018129450) (lf 1106053)) (node (lf 128104984289417) (lf 927833891879370792) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503843527) (lf 8265006128515753967656) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642343) (lf 74770817318920) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 110512261111941) (lf 100066498052150) (lf 7674728344649111994430) (lf 110512261111941)) (node (lf 62126769446959) (lf 1144026465202847820) (lf 62126769446959) (lf 62126769446959)) (node (lf 113813078204559) (lf 1080980466318344238) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735787) (lf 90163980304396) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268876933) (lf 819747502097350696) (lf 10268876933) (lf 10268876933)) (node (lf 135802505322663) (lf 8855256894083166552088) (lf 135802505322663) (lf 135802505322663)) (node (lf 974919) (lf 9150539929242110165056) (lf 974919) (lf 974919)) (node (lf 17114800375) (lf 792711603769704462) (lf 17114800375) (lf 17114800375))) (node (node (lf 1843345) (lf 1144021520621748288) (lf 1843345) (lf 1843345)) (node (lf 69823216705591) (lf 900806791724908574) (lf 69823216705591) (lf 69823216705591)) (node (lf 778271) (lf 116009483075620) (lf 778271) (lf 778271)) (node (lf 17249018097) (lf 8560081973902582349860) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 9002812845468741419056) (lf 2483101701)) (node (lf 129204227498123) (lf 1144008873016803372) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107132035271) (lf 7084369473998944649260) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915977) (lf 7231862342004387381256) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476787339) (lf 139648916652158) (lf 1153052362060709992) (lf 11476787339)) (node (lf 132504104607913) (lf 6346391613663047041048) (lf 132504104607913) (lf 132504104607913)) (node (lf 62127843418185) (lf 9371810780636921724982) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 936842186350477324) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671546503) (lf 100066497314862) (lf 10671546503) (lf 10671546503)) (node (lf 532521) (lf 8855301930079440338968) (lf 532521) (lf 532521)) (node (lf 1630359) (lf 9372026963314640552008) (lf 1630359) (lf 1630359)) (node (lf 141303956185305) (lf 1153029266276384782) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 95119098552453) (lf 1080977173353726030) (lf 95119098552453) (lf 95119098552453)) (node (lf 1144019871287689398) (lf 7600923336363444011038) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 876645) (lf 950357389318963242) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 7231979450987862016036) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 1153029268558086192) (lf 2617368583)) (node (lf 33538124849165) (lf 954863186225037366) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 8265069181109560524844) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 882780298319200264) (lf 7449960491) (lf 7449960491))) (node (node (lf 9961593105863866925062) (lf 927831143637172248) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1089971177395601554) (lf 7527028270378879615000) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178579089) (lf 8265042167208377647162) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175145169) (lf 104457765879820) (lf 16175145169) (lf 16175145169))) (node (node (lf 1269907) (lf 878307492667850806) (lf 1269907) (lf 1269907)) (node (lf 94902964506261946789871642) (lf 8265069170114444247064) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16711885013) (lf 950352988990685192) (lf 16711885013) (lf 16711885013)) (node (lf 17114816699) (lf 9002776801278559600660) (lf 17114816699) (lf 17114816699))) (node (node (lf 1035920284480454790) (lf 774702708455473176) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1597507) (lf 8265096195010743402526) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 1099000916437008432) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 7010555472807673069606) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205143286557491204) (lf 3187075) (lf 936853181466918972) (lf 9740205143286557491204)) (node (lf 34637770743847) (lf 1008911879311720512) (lf 34637770743847) (lf 34637770743847)) (node (lf 114362968260804) (lf 927847081589604398) (lf 114362968260804) (lf 114362968260804)) (node (lf 1974501) (lf 738668406630367244) (lf 1974501) (lf 1974501))) (node (node (lf 11879456905) (lf 837759151492251678) (lf 11879456905) (lf 11879456905)) (node (lf 958501) (lf 9150359763266782461976) (lf 958501) (lf 958501)) (node (lf 64327135043605) (lf 8855337980866691924032) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114419) (lf 140753058463756) (lf 16712114419) (lf 16712114419))) (node (node (lf 10671546511) (lf 1116994973108994106) (lf 10671546511) (lf 10671546511)) (node (lf 35738222026797) (lf 7084306415907579953182) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827019) (lf 14160461836) (lf 1827019) (lf 1827019)) (node (lf 141304358887615) (lf 747687702123823140) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2751766537) (lf 819742003264143390) (lf 2751766537) (lf 2751766537)) (node (lf 125907840344261) (lf 9150359772062875484200) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 17181696060) (lf 15369543845) (lf 15369543845)) (node (lf 3309867) (lf 6567833617236861780010) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 7674701312056231444522) (lf 1597573)) (node (lf 1044928033423917192) (lf 1144006673993547816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 40136939708425) (lf 7527172394363048755240) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 1071931485486940168) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 110512261243017) (lf 105564056191040) (lf 1153035866567475262) (lf 110512261243017)) (node (lf 62126769446953) (lf 1117005966950203470) (lf 62126769446953) (lf 62126769446953)) (node (lf 8191291231262545068174) (lf 1117015860944044078) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 1044925280483049484) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954846693886673028) (lf 918841537642201128) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107986125593821334) (lf 7527109335172172431384) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777875) (lf 9371954901322555981888) (lf 1777875) (lf 1777875)) (node (lf 16577880247) (lf 8781442890692871716878) (lf 16577880247) (lf 16577880247))) (node (node (lf 1008911880251703440) (lf 1008916280780783688) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 34638307647519) (lf 6863008537417445982238) (lf 34638307647519) (lf 34638307647519)) (node (lf 1826975) (lf 1044957720103157796) (lf 1826975) (lf 1826975)) (node (lf 17248952513) (lf 801730897652367396) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 936845484885508144) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 109960827043886) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668906181) (lf 7600923344060025405484) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899593) (lf 6494001586253917896712) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 909820593553129611) (lf 878296495538143256) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1080969475564863656) (lf 7379409281792660979736) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709085573325) (lf 9150593966940080570422) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488242360368) (lf 140748897206284) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1253401) (lf 107215269134382) (lf 1253401) (lf 1253401)) (node (lf 991273) (lf 7600959361861928157208) (lf 991273) (lf 991273)) (node (lf 6510288981) (lf 9150666036628746534988) (lf 6510288981) (lf 6510288981)) (node (lf 1121531563521933528) (lf 1153049057485979662) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1026913085091496068) (lf 1080980471888609364) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1144019321196298398) (lf 9150449838557864919070) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925349) (lf 1044951123436044330) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 8781532974780047196196) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 1153035865627951152) (lf 13355786375)) (node (lf 11879686309) (lf 1144014370574942262) (lf 11879686309) (lf 11879686309)) (node (lf 15772278987) (lf 864791188308672558) (lf 15772278987) (lf 15772278987)) (node (lf 2056427) (lf 140746615652360) (lf 2056427) (lf 2056427))) (node (node (lf 113809185431687) (lf 1008913529116033048) (lf 113809185431687) (lf 113809185431687)) (node (lf 417829) (lf 9150341748868272947224) (lf 417829) (lf 417829)) (node (lf 8855446076609906966728) (lf 8855355991966666555450) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16174948529) (lf 130849266171916) (lf 16174948529) (lf 16174948529))) (node (node (lf 12550627475) (lf 1008913531129298998) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276715) (lf 8265096191712208519192) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272217) (lf 950373879711924232) (lf 15101272217) (lf 15101272217)) (node (lf 2105595) (lf 9002803822876323872788) (lf 2105595) (lf 2105595))) (node (node (lf 2751782949) (lf 864774701003046936) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 9150666011339979096094) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 116011630624828) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 1153018272770555942) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205152083657170948) (lf 3383707) (lf 936856480001851452) (lf 9740205152083657170948)) (node (lf 61027123585067) (lf 918844284810657864) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028197523471) (lf 1116998268757737518) (lf 61028197523471) (lf 61028197523471)) (node (lf 1876141) (lf 78069352218636) (lf 1876141) (lf 1876141))) (node (node (lf 936845489248256136) (lf 900827138461597726) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7852236821) (lf 900803493190025240) (lf 7852236821) (lf 7852236821)) (node (lf 102762974708232082422267924) (lf 7822338327135587500096) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712114389) (lf 6125057700878335901710) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140077751713934) (lf 900827140743299136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356244535) (lf 774706000413687838) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056403) (lf 130856849883148) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106334) (lf 1153012775078117412) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7046832169) (lf 918821195066474526) (lf 7046832169) (lf 7046832169)) (node (lf 125908377247941) (lf 1008898681950552104) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 140751649931332) (lf 7449927719) (lf 7449927719)) (node (lf 3211569) (lf 7674638261661448142890) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 8560226092389193351210) (lf 1597575)) (node (lf 32438747504683) (lf 864785696119324716) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259970569) (lf 9371873823335123632168) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820840) (lf 639585917903945736) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7379454317793297612932) (lf 113262785069134) (lf 9002947964452679057476) (lf 7379454317793297612932)) (node (lf 11216124835161333661736) (lf 1117009265485086804) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1712209) (lf 7084387493895012302902) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796814) (lf 91263491948556) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080563207) (lf 94568939110444) (lf 2080563207) (lf 2080563207)) (node (lf 450601) (lf 8855274908481676066840) (lf 450601) (lf 450601)) (node (lf 1777815) (lf 7600977402648716738632) (lf 1777815) (lf 1777815)) (node (lf 9372063017957968363702) (lf 936826793187835918) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 417827) (lf 927853686511222860) (lf 417827) (lf 417827)) (node (lf 106115691405495) (lf 9371765731446508404766) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457348696) (lf 950352991003951142) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9482770504547611443392) (lf 1153019372147982372) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 140749300006960) (lf 13221568645)) (node (lf 33538393350187) (lf 123154966773806) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035209) (lf 9150449846254446313516) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803241) (lf 765686707470549000) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1207006484530044938) (lf 878304192119652376) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 8855301943827363070096) (lf 8264852997332330070040) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 132505178595529) (lf 7600923351756606799930) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194321) (lf 882802288551657484) (lf 16175194321) (lf 16175194321))) (node (node (lf 10268876937) (lf 116561319460910) (lf 10268876937) (lf 10268876937)) (node (lf 8120705049) (lf 9150485864056349065240) (lf 8120705049) (lf 8120705049)) (node (lf 6510288969) (lf 9150666037728258162766) (lf 6510288969) (lf 6510288969)) (node (lf 8523833403) (lf 7010501419716539875348) (lf 8523833403) (lf 8523833403))) (node (node (lf 88859811120685952419553314) (lf 1117015863829921888) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592305) (lf 8265042151815214858270) (lf 4362592305) (lf 4362592305)) (node (lf 1925351) (lf 140752455024682) (lf 1925351) (lf 1925351)) (node (lf 3162383) (lf 9002947946860493013028) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 1098976173398392882) (lf 11208417415)) (node (lf 26941189349391) (lf 1008908580776837178) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 864793387331960878) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 1153025967338799112) (lf 16040943819) (lf 16040943819))) (node (node (lf 927828394321764490) (lf 1116999920173121560) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4094058517) (lf 6862963498122637312024) (lf 4094058517) (lf 4094058517)) (node (lf 8855446076609906933904) (lf 8855392020763685584954) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7986913395) (lf 140750239547404) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302559) (lf 878307492936286266) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 8855446045267516456984) (lf 102816351084699) (lf 102816351084699)) (node (lf 9150593986187708924056) (lf 122605076070412) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2089087) (lf 7674647256766074994708) (lf 2089087) (lf 2089087))) (node (node (lf 26940786663433) (lf 954846693550620696) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336097181701) (lf 6862963506918730334248) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443580645) (lf 127557509644348) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 140748628918310) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92919001325703) (lf 3539327) (lf 1044949469739221052) (lf 92919001325703)) (node (lf 61027123585039) (lf 1080973871396290632) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644900102929432590) (lf 1080973869248479278) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856929871) (lf 801722100888010764) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7748434236364146507923) (lf 1008895937332641822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309031) (lf 1008889885857529880) (lf 4228309031) (lf 4228309031)) (node (lf 1098997070630109380) (lf 9371864829330008408128) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023543) (lf 7231862345302922264590) (lf 2023543) (lf 2023543))) (node (node (lf 1843359) (lf 954870336271843392) (lf 1843359) (lf 1843359)) (node (lf 35738356211759) (lf 7600833264370896437278) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056347) (lf 116008006680590) (lf 2056347) (lf 2056347)) (node (lf 17249067257) (lf 7010528450110397169700) (lf 17249067257) (lf 17249067257))) (node (node (lf 92919941079177) (lf 1116979578671136798) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 7084369471799921393704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 1099005867393450088) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 1153018273038991402) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597587) (lf 3539279) (lf 801737494722134064) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 954857688666898476) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485877768) (lf 9371954888128416448552) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205353373736) (lf 6125057697579801018376) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1006739467) (lf 123158389719136) (lf 8781695128555888640080) (lf 1006739467)) (node (lf 106114751766673) (lf 1144037460319125600) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750412361) (lf 7822284278442500816950) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 801734195516096524) (lf 1974385) (lf 1974385))) (node (node (lf 10268893319) (lf 864785690750451747) (lf 10268893319) (lf 10268893319)) (node (lf 4362526745) (lf 7527136356769936703512) (lf 4362526745) (lf 4362526745)) (node (lf 1827015) (lf 8265096218100487585864) (lf 1827015) (lf 1827015)) (node (lf 136905775554793) (lf 8781505941087655018510) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1466531) (lf 1117004870861127756) (lf 1466531) (lf 1466531)) (node (lf 140200551866551) (lf 8855274911780210950174) (lf 140200551866551) (lf 140200551866551)) (node (lf 17248821465) (lf 140751649685542) (lf 17248821465) (lf 17248821465)) (node (lf 3293443) (lf 1044925280483246116) (lf 3293443) (lf 3293443)))) (node (node (node (lf 882795696851320965) (lf 3539297) (lf 7674728336952530599984) (lf 882795696851320965)) (node (lf 33538124898317) (lf 837769595913191478) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262138234951729288) (lf 8265042159511796252716) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579048063144) (lf 7674638242969750470664) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 25840603750411) (lf 878307490654584856) (lf 25840603750411) (lf 25840603750411)) (node (lf 133603213631667) (lf 6346436649659320827928) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595473) (lf 9150449853951027707962) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074417) (lf 1098975073886666764) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269787) (lf 136352529055790) (lf 1269787) (lf 1269787)) (node (lf 34638710399019) (lf 8265060162915189489688) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973286937) (lf 9150666047623862812768) (lf 5973286937) (lf 5973286937)) (node (lf 2056427) (lf 6494019607249497178132) (lf 2056427) (lf 2056427))) (node (node (lf 127005875314855) (lf 1144046259834699888) (lf 127005875314855) (lf 127005875314855)) (node (lf 141300197744817) (lf 8265060166213724373022) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990891) (lf 1004407182319927344) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 6567806593440074252326) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852209159) (lf 3277175) (lf 1153025970157371442) (lf 40133852209159)) (node (lf 61026184060967) (lf 900825488254632000) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249052440094493458500) (lf 1080966172666970158) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1974507) (lf 9002947931467330224136) (lf 1974507) (lf 1974507))) (node (node (lf 114908697059465) (lf 878296495940796446) (lf 114908697059465) (lf 114908697059465)) (node (lf 499749) (lf 7600833261072361553944) (lf 499749) (lf 499749)) (node (lf 1728707) (lf 7527172407557188288576) (lf 1728707) (lf 1728707)) (node (lf 9224480056519836713138) (lf 1044949469739221004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777367054) (lf 927848738104918074) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1126004372998078618) (lf 9372026936926361485336) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007691) (lf 116009885581324) (lf 1007691) (lf 1007691)) (node (lf 14093884494345342271550) (lf 8781587009179482718228) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 57727112241161) (lf 1143997877900525592) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926090784102505085681668) (lf 7600833269868454576168) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876165) (lf 134155384815676) (lf 1876165) (lf 1876165)) (node (lf 3326247) (lf 8560226090190170095654) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92918464454789) (lf 107212585435160) (lf 1071984262045827132) (lf 92918464454789)) (node (lf 35737416622125) (lf 954875280852942924) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912858300559) (lf 954876376337989678) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856700463) (lf 747687700647411724) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5704425477) (lf 1144021518340046878) (lf 5704425477) (lf 5704425477)) (node (lf 135802505322675) (lf 7084369463003828371480) (lf 135802505322675) (lf 135802505322675)) (node (lf 729159) (lf 9150512907644345892928) (lf 729159) (lf 729159)) (node (lf 8523800679) (lf 8781397854696597929998) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253521) (lf 1080971125838446656) (lf 1253521) (lf 1253521)) (node (lf 69823350956079) (lf 9371720695450234617886) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241820749) (lf 1004393987374891044) (lf 6241820749) (lf 6241820749)) (node (lf 141304358969585) (lf 1153014974101405732) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 128104447402121) (lf 819747500822282280) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302198343) (lf 8855274917277769089064) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 140753462091886) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 9002812842170206535722) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p31813 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ac1f28bdaa3ff138c26e810ea3b347644fdc18513f547ce39e8754a3b346645ec91f317c61534396870b02ee2f548ec8b62a3e72f648cc91ff23e5480625f8492a3ff472c5f491990e6e0dd48e38b630f92050c5ea918d0e1621bc39688330a8e42d45f051fd8e161cb28fdc62d23f3197c2e351c38ffe2004437883d0f8620ec8e1815aa33f467c089883f02b61f2e40287caa3ef0bb47cb51ed906e1efe43187bea3a71c2438285c68f93472c5f48585233247b48d0886d10ea21bc41e88330f92474c2ae90b0a3eb21bc8c651d9a3962fa48cc91f30e6e476485f91a0a3e71d543a08bd6a3e31d043aa51ef8ffe2004437883d0f8620ec0ad855d0b2d47b68e58be90b0a46642b1855b216246cc8e941a5834a21b28d8c58102861654419886f02260e248d851eb895212945f2863517b546ce8d987c2a3d3121434b47458e8a1d0c2e351e789c21d0c36f51af8f9246bc1dd51e584e240ca8f1c58d0e8e0e843ba51e189ba13ea8e5c7772395477e1f284f6a3a7160485a859717c214b429d84dd23a5477625991db8892119a8ecc1192325475e26e84f6a3ab20f441d51d3957e474608484faa39f19343599172a39b03d416151cba332472639d8754a38f05cc4fd51c58226464a04dc4050a55026604c80070135461e3169186a1b317c42ea90d8a387140c2cb51c1850e40da8dfc5f10e6146f607e84eca3731dfc383858d0dce1bb439d91b8a3771cec3b851b98ede46de34386890b8d46d633e875ca35b16148d651b390de20ca8c6c585231946c63e1815aa35b165c419886f231b1f0c436918ca33346648d6832917b146be41e8800a35b060455f86ef17c206245f191ab8dc246528d4c5510c6a1cc28d3c833234b21bc43651a3906642d28d0c5850e020e4c3ad519f8a76165a8cec28717a5466e2008440a3332afc8cbc17f13f5465629a918f89b615ec8c751938b0e0dcc0a1815aa31f03f48c7519189b614bc8c7c4ed104642d28c6c15b0a161d6a8c5c7470e0e16343c183990ee146262f8876ea30f1c1c2c686210b8e1d14343876ea30b1b9c37685c6a30720f43e44865907620f443241a590de1ffa018c031034946062a284f8a2ff0f9427c50c788a2431a3ebc0690fae219c3d2517d8c0217fc295517b8cb21a528bcc74722ef1c4c3b851758baa18fa8b9c5d50ce544ee2fb913aa2e317f434a516f815615e28b6c5510a5545ae329822aa2d31b242ea85f703fa18fa896c19f2259459e3238271014608728b2c5f703fa44d28b1c0a9090e4586069915f80a214aa322c5130a2a19128aec5f10d29456e05182690439456636083bf0569455e38585510c761cba8aac0a704591ed641887b50161454e0cf86db058d45462018440a29f17cc2e3514d880a00828a5c0a1017145261e484e707c5451e0cf8013058d451604f80b0a287151429550d98d661902399c03b21b11cae39585150e65213642e884ca28305440a78020a277014c0e447b190d21ec23ccc79900091aee2f886bb22751e6e3cd8004a15b066485647c188c615e23d1c7a30f8106be0cc85db035d44fe2f0913d833206ba1fdc3cb07f544ee3b38694a27317c432051378be218fa89ac053038d44ce3d888690fdd44c60e181c5002216dc118512f8bca06ae0cc81aaa2070664881512d81ea4422895c8670fad1f6e0cc803d0bce06ba3cec79d0fb5397e72482e31cbd44a632786510af1449e3eb88670fd944961e785788383171c01081c10b8e008438a912382560c420d8c1990bca1b6c0d8800b058d397e72f87531cc144863ec87e390d21f8a88fc653045944760a5835ea23706640d851198fc21eba88bc3cb007a179c1fb5115879600f42f383f8a22706642ed81aa8fc3219c3f05111a19e0552887c8310f6944362a284faa2171ecc404c85d1011442636d82c8835306640d45107833200f42f381ac8fa321743e851058cba02b411751038bca1b6c164800b0361210e3ce88430b55440605390ff8cb208b287ec195008e09a40dc40d990de1f0a06bc0d70022036287dc6db0de943de87d90f7094e126454650fba1ee29dc24e8a70a1f3067c0a3814b059143de53e8a83094229ba87ac0450bda06e2879cce921e30ca459b50ef8baa18f2876c5110a1e43ae0a490e9815a15e2873c5110a1e02940548578a1cb029c32982308c8b16242cf859d0ede15cc24646438c8a16b432150e38da60ad2864c58909ba150c2954e2983b20734714442f8b164322211c42f084614aa870c6590d2d437e32d822ca1bb434c34950db86c6110e3a587490b8d10f62218513087943661e584f50bc60fea86bc1990bce06c286ac7650f2d434e32b86550af143462a9813ca19f051c0a48020904720d430fc86b1045187630f85a50c3943360cc819b041d20762c6852b0ed215e23d0c7a11039141628585050eb5432e2c58401089212b424750c98802124a863c4010b1212d424750c58e8e1dca34dc65904611a6634d85b70d31430e38983aaa1831d6c85fc7c9107a21d21aec229045a052c32d865d0af10d6e1ae857706b542f62eb863ca177198433685c6a173198c33785c6a16f0de485850b58b0214bc2bd8596a16742cc1948319194942ce5948315161142c608c815aa15f170c2d790ad807206c2855c0f5058d42a60c881a49c1742a401580271c1542a674580231c4d) (ReplayFast.packedGroup 6 0x160c92044f789ba13da433d213243116062c091ee90c716048e1435d833a0d72430c143242d217e29d91b090bb1dfc8c348598af64642429c58b240100c62e9803090a3066c8b54847833a44c2422c19d22d521060c9915a907b075c714480583be43d20aec58702b906d60c981b48b3716042cd41b9832606e20dbc193036d08760ca821c8437065410d421f832a087a110c19504410f861e483e087c70f241f143df87920f7a277c4db09dd11ce2c1847289db136c27644e989b613a2278c4db09e116662c085988eb716143ad41618b0e05820acc58702b1057e2c3815e8ebb16143ae47598b0a1d623b0c5850ec111e62c1847888ef160c23b44718b0611c223ac58308e91fee40287fa8a1b20f4286480f907a203a3d4c85d0f5120b6434882c8f3721a43cd480790d2201a3e7c8690f9d205e42c88169063218c430482b90d620aa40ac86b1029159643785648feb21bc3fa47e990de1fa23fec7fd10a1202e3fe880a8f7720c43dd47ab90621eaa381c8530e051e6643387988f6f219c3db470390be1c0a2d5c8450b5520be42385aa905b21042d54565905a1592415c82f0ac91436415850ca4a31be4860c73702864302927c5ed0377064c0dd45938b02164a926c11902b7161c0ad524b8a7616562c08594a493006416451a18a8a46823afc5850ebd42de2c390b6a31316348c4521b8aaa486a8e6c19f2399460626e9180a277066c89d5167832a459a8aac19d22a944d60cd9134a1cb067487250fb8bca43ea884c19f2211491e2fe90e0a1bf067486f50c58b1a431234dc19d0d350fce1e583f287f30f2c1fc46df89c21b7a07bc4e301ed06b60cc81ac8393066c0e44229833a08a22d1c5890b45071e0cd81c6838b066c0e241c38336070a27ec4dd09f913e626e84f888ab0f3c22a43f587960fd21fbc3cb07ed123e2c5848e84630674118422b833a08aa117c19d045d08b60ce822c8923162c248448d8b161232249c58b092512562c584948eeb16343ba476f8b1a1dba3b9c58d0ee50b260cf82c88597067c16542c7833e0b1a161c19f05850b160cf82c4a157067c85547718b1a1dc25ecc39d17b1465e39d9196a3cf1c348f3516583364592882c19d220947ee396872b23321c148fd5245a48a2b620b7c58f02dd4916196830aa487100c295524182b21584239523f880212e42205215894648543cf523d888e117a91dc013021d13ee07c80fd09f548e62a88787246f18d439451bd8a761b843778c3109b615ec8de52358e761ddc3aa5233898610ea8c4c711231148c637986eb236d48be32f8bdea45b162c200852aa457176c3205229887a10ec2eb85f50c7d165e2c08596a44f161c089815aa41f127c907522589561aba911c7ff0775488639f873d0b8d2036431880ca3f3199c8fc4c4589323112436c86f0b0a21b43ad521f8e6e16141c387010eb546b68d6921d8a0614045f3521b8e161cc227dc4fb186148662c6868d0ede1dcc38983a4a42f14e439b838d235948560688c2ea2ef163c1d19176a427163c34680d10ede149490044eb89b613aa27bc4f723420fac33952118c9a2f7a907c3ff083d48362a384faa4171cc42fa852aa4131ddc901c7070e5947ae1e9841a97d316343bb8be88f3f12a425584a3185a30ac8658c2e800b0014418879ea33f161c8cf51df86b6054487fc19d21fd2f5626e8bd4a3b305442268578a163161c1c990b0a39716345f451c7818a308a8ddc587071e42c240cc86f1031447e0ce911ea36b1e3426444fb89ba13ea8d0c4dd23bd45fe26e917e90af216442b519d8a2e14a439651998e12188439451978b1a1ddc383877096c71c4c5b191e289f71bbc27d518d896e10ba8bcc8730fd721643f5510d8b120e7c3bd917896c71d1c1cf814d16c62f62860c38d17cf161486049fb87364432185c9fb06152f662c78129029a05ba55fc4490af11f0e081802086171f0c5f38bd9232e0cdc55f4309861214a418550c1a182056a886c713220316343be91ba97d30e7c8bc4be5890a035a03ec1a5077501c603e807100412f8e26e910c8fef21ac3fb4be189b60f4c274482990de20a42864bdf8e1a1c442e34bdd8c9a17743394bdb8ac646825ebc4dd02122f562a484fa89931624264854b0b45200e402880297a721cc40dc85910352d8e88083608f871f0c5f1878923b1240e07e81328f8747643c587c28f9316141ca91b48b2714dc25585928f8747643e4854717c242d441a886b102a20cc437886d0f8615ec2a88bdb0aaa2afc289851117b216448e58be90b0a1e1c5f284ab238e2d8c0c783810226056c0af85610ac602f43ae86750cf62f7c24984b317ba24061e9845e8f93465c55f853b17b2472c5f491c716c60e048ec878717ca24045eb87c90b162f4c15786990cfa0a1c6e24901a3b21e1c5f291cb17d21cdc0a1918d235a13742bd8be08f9346643e48bd50e161cbc8ce8bdb0c4e47643c38be5232e2afc29d8bd91202240c0a5874117a60a1c90191eb09462f745ef84492176481e2708578a33b47643c38be5232e2afc29d8bd90956467490152058bee19028e8c4dd23a1480e8ec878717ca472c5f491990f922f54385872f0c0a16142cd883b907620f442d86b08f932f648e58be906f61f248e38b62a31b472c5f4858523321cdc0a1918d235a21bc2bd857d10662f845ee859b09ee)) (q (ReplayFast.packedGroup 6 0x4aec45688af15c22b5490890b502ea0e644198aa715a64af456b52bba576463e8c7929ca57b03640a191baa423472439d877d0bba44049088772a5771b848e4c77d23914aae2ee86f4a5434a84955925d14294ae62ee92b78c9a171a95ac78324054ace0049110a5631d1c1af52afa2160f82956c63b0e6149760a1925ca557061451352a9830a271a953c18514494a962258466a54706b400381c6a54306140ba89e298934a84570853b18914a8629a852f15c54a7e0c28a20a53b061450f529b8c6e1caa94cc6910d1e171a94bc5df07ed207e3b787710cea0db440f8476a247046489152958cfe1ab240fc81f0f9605722f1c5e307e54a4e3c09202a52347542cb528f8e8e1dd2946c52508814a2e200848c8f47478427c86e107a21e8a944d1d50b3148be333922ea50f0ffc27d52858aaa4a0e31b8730a50315ec29784a507a6461a93fc0cf0041209641284eca4fb177c1fc51fb8f0e47ea93dc053039149e61cf8774a4ef46cc2ca52758eee1cec939c7070edd49c615f86dea4df144c293813c8c6318c42e3526d8dc247c2935c555027949a62f383faa4cf206c41c5265893613ea50bc3850286493202fc05f142d498e33d847708ea14242b08158a4c3100426a525f8cea1dd202fc17f00bd20be32686728c0f01341054005800a181c417525d871a489a92dc6dd215549660df87150c05495e01b8092a4ab18ec31883f6a42b052c3a09214a247050c89152538092024a922c7470ee146c60a58747236149063b8876f06da19d40af84752433206c3e3409b80a2026a90bd2210af148563aa85790bba194433952138cfa1d72900c5250e6147be40c91a508e246462af8758a163158c3ad4c3981b246945edcbdb216130d62a185a2986705340b74c318066024a617c0a721fd017e02f8a16985b1cdc615c6f90eb5308e869848908a92dc6200848e95b346649108754905b113423346178c2e20b44254925806e0fd2092c12b0249017e0c3805e924315343c985a28f9315343c485a28e6b1d4c8d0405f80be30cc3e48c2d094a30ac24b9245011a1cd431c849b185e2b6429d843d07a248fc2a28c31185a15f42cb88350c3e46423e4c6690e691e7e41184e88e6b30cc02f8c350f3e128c6178c23095230b422484ab18560334067858b242a2dc4490892523ba0fa41f28021219e30c427190b50af220cc39a873b234a1f2461c51c7a34e165a412c61f106a165a40bc3d309d6117c40b88249c5315ec71451b18ede11f42bc518789d6187c41a85948f431e8442d4123824600828b5c53b0b35103e207843ea2b7178c1fb513188921232891c737070a2f9a86bc44708e538a62ca88350c3e131a61bc595104613b2613c5fd0391248e39d8772923f00144174903837a448a3d1c7a30e39017e56c805f066230da414c03d21ad204639d87708f47141c20d470381b21b5e419859a8cf31d041af46778d1a16ae39d876e8b0748c43b744fb888e11c2263c6e509d9103e292872e87df151c39591d723c218c41f5c03b07ed0f76224848e87b319f41c8875e85f311842bc405f95b205cc0c38b711866044c29d83ef01d20be4618805f12050be61f780ed01d2151c17c83d907b71bbc8eb43d9984e491431d83eb07da456a17cc3ef15b2061c619853b02e62dc408984c3096630ac61783ff0b3620cc06c8819230d017e56c853b186215ec9258833106a187c02f8c2d07b20be48d88c2a85f3206406c84db15b2044c2c38719248a072c491891f081a133425c85510c7610fc61a8c2f07fa111c2c1882908e2010c060913109d613b41ed83dd0dae0be21eccc3115b20f448c8405f95b215ec925883910ae20d430f88331032036426d853b0226161c38c8923123e130c25984c7185630bc61a805f00c20ffc2c18829018245ac27584ed07b2105c36b86a905f319e433d86770b561c0c41782f9000a050491343ef95b2061c619853b02e62dc40899245081e471c2a383ef185a15f492588370f7e04cc07c91e109f2397c3788037011a0fda1f7cad9030e30cc0b98b710226151c27d853b248a248449283ef01ba01cc03f808d1c5213e42338105089a008227dc53b10221e8c27d8132a38f2b640c38c330a7605cc5b881131862240e2bd924b106e1efc48151bd8fa6443c05d515ba236084a207c05d15b2061c619853b02e62dc4207854722b6166c41a861f07de309c8de91d6984f151c9228ad90dde4834086831907ee309c31891c38e161cba1f7c18718662b6429d859b1066456c615817316e2044c1f791c323ba30ba1f7c3ef030e30cc8ad8c2b0a8e137456c817316e2044c49089251066470c617858b0dde48340a987c106321d3c9108c270e2a1cb28e1c81901b20ffc8c3515b8a8e491456c863b247e10f461783d107ca30b42be8447249620d440a845e881f2b6429d8c310af6492c419883501b2206430f915b1856103c61691b187a6464607e84ea881f2b648ad8c2b022645ac27583d1081e47746179187a38e160a8b5c0fd15b1456e02e8ad9022649140e58923123e10342a8863b247e110421e8c2f07fa0f442c184eb0182030c898c02501f601a43cdc79b0f4d43d620084389c5330ac1e880370bbe10741fb83fd07fe118c2478c2e90df19d4249486b806600dc27c48698256013e027852a824b0494010481388be11c440c88128b07) (ReplayFast.packedGroup 6 0x417e89381b8a0bb01a4405c80b0f594156050825304393ff6342875c9f270ffc24f84729eaf19fc25184749a5314a43b787710bfa0c140e44d1d9a3a346424f8d289e733ce47ab82e51f253ce616782d11e71345e25484a30956345a68ec49b094a34727e9c0df09b10f6e2a383da881f15442074fc38baa177439440f381e602940104fbf8a6e166a7b9c53707fe127c342859b23de20ca7b2c737242524f627f85090b2a46cc0ad4759894619ec49387590a02141c2ca926708e1249e43988751036475423884ff0b29247601b85d908620fda48dc6530bc209343394917849a4cea483c10909f109568cb92ab0b1a095490883cf2202146c39d85790796145499c433d8a720cf42cd490590ae20e219ed31d1071095619e819f0332067412a8e85120d095619e9197120a095448b893c920b4404388919705320a848ba8904922f0cf44fd82550636249a12ac19d0336067c12a8ffb1f7e096c7f34909881a18f2483c19f067a1df482f819d033e0d6c48e89fb12360e0c48b4905867a06740cf835b0332066c4828fc31ee63e3c7c88f6504ce477c4944905833a067c1ad89fb120e2424482819f067a1df482f4905870624127e1c1e9033a067c1ad819b1fa6415482e8ffd067e099c4944e2f9c5e07940ec81f11c3d38be7e181eb03a638ba74ace95268240da7e1cfc31c414d067c682471d814b667c582471d7d3a5674a8fa504863b4a74ac241048a3a52742ce8525b23fe41238e9ea5b308ec11e8ec29d0b3dcc7c7823f1d093de67bc8f7f1d5e091c8064f799ef208fc11d8e949ef34d147d24e8d9d1a3e7411e8eca9d1b08fc11d8e8c9d4f401475382471ef1477e7c8833f1ee53f6e359917482cb059405280d2986f0604457496582a615e2473c8e712ca2644254898892cb12ac252899c91cf26d44c784a11349221e2978c368c1f14bc96c433da202146c28a873b232e1634955833d033a4d04908433d8b1a27ec8cb873b2202145428d92ab268248440c288870e7627ec19e82b906b616348cb91010a2a146c95593412422477c335819902ea1c4415d896511ce09444b3819b053224a48ba890903660e3c3078fdaa6830f3c1e585792673054c27c51df92360aec48e433d830a44043be873b0ee64d0c11982b923be4ce419e9341201a1df439d87730c9a0674117801d24210cf6119833d06824d1c1238fd11d454d1e1198fd11eed4d16769823d201925964b1896524214d0e11982b923be465c95593450e76440428d858d02a615e41e79342a68b440428a84f907964d0e4459210a68308cc1a28ec7047a4ce47cc533f842e40328efc77d0e761dcc8ef835ea67319342f09339223540860cc819d1efd3f4632c822a9f87077c7b142559fa209541338fc29fa340841298fd0a67b1784856533b8bc206aa99cc00d001e2f7a93dc5fd24f54cde97f90a8a66b276c25489d2a66714e42cb533188ea4cbe2ac8594a65b18e496e532b8afa1652994c57d09521652993c03909f94c9601c803d09f14c8e2dd85c10d2d4c862d786968df7046437d853907264b8498fd2c70b2d4c7642b86aca6371144010517f8a8a45fa98cc65108a94c5e2db863c8b071cec9178582a4b70d8492d835a80ff05240a3807f00e6008298ac53b0b2d4b6e30c87fd0fa94aa639b92daa49b4aa492653138812033c24753118b7e1bd274ec08d1d394c3e8d9924a904b15ec412530d8c3201a4985c7ab109d4c2624284d4a60f126c982c44708e9049e0a782c68247049c09153038b7e19ca980c14708aa15e2965d2cb02c14bfe3e887b29ee343941284e9d8c72133421e4e819d024bfc7b88fe9048e3a7297fc235048609047504f71847608f47594e819d023e04741823f1ee13a0697f8e81048a3dd297fc239046e3a1a096c0f102594bf62dc86f49feb40d475f823f1fe948ee003923aa5f700e497cc5e522354bde97b839507162e3a97bcb81071a31321c3d2f7070e0e4c5c152f7871e0e0c1c88ba0a5eb002400c810ea557472488086d92555150629c8540a5e700ec1fd52f18ab6165a977c75f234e16522a0c5330a822d3a976c57f09d9109e21984270a5547de2fa85f30a55418e2bd84ec9a732d4c29d8d389f7b0aec52442dd847609047fb42d99f7a0b648fb905885b30b6416e8fa49f7b3ef48319084a5b74b6c2ca52eb87a613aa974d1f10e820d7c973c6db21554b96004822ca5c71d041b152e18aba156c5f3506385aa418a96fc2250b8d414e7a984e720a51f8e3f187eea5bb100425b8440a563052c958518187da04348c052bf8e164afa96dc86d10654b668d992bca5af154431a8438a5ab0e5433e92a7244d4b3630692cc902f14c440b52d38cfa1d7a968c0a700414b3e1cb83c4a59b09ec35852cba43211da964c73707161d6a963cc3910654b168558154a58747243be873b0bba16340a58399218a0d84880864d033a146c8928bdea583475485a52bf8f2a46a295ec57b0b294aee346848ca55346cc85a48af80be062445752a7a17e1d7a457c05f115e4a7a950c6050d5d484e1c59212a53b15e41b0918f8cba02b41164c499ee20f0c7bf48af80be22bc624805f231e4aa28d6c143071a1cdc8d6518f80be4a748c74087810e008294ed29d00bd18ce31586330b8d4a763708185253a42d441980d9254247c43c586e5254d22be624929f13f6))) (q (q (ReplayFast.packedGroup 6 0x181c049543fa87e2972616c38d1859510624d8a88a87f4e5c1c48a3ca87b0e64922543b8f1e47c2a1cc49b19f950d6372879ea82f50d4a0b9436a4c310fc930843ca86f05fc5345435a82e50ce1988b26a863177c979479f894a0f4c3cf8594a85f124424a840109b150b62c6874721d20d82a15c4d9091950a602681c8a84f445c27e54178302505aa12c4a514ed508e1b49421842e0d3227bc54509ed507e8cf875aa83b15f498a541b830a2a6aa0cc33106362c1aa0bc185282b0cc44ed54138ac60572a08c287051a2b4a860c11321811e8633f940f0f421ab2a07c67f26095036003800901a5502e2a584b52335502690c8472a80f0a3c146830aa80703648d29402a80b0414086802090db1ffc2b1886ca8070e04a00cc2b0ac6489a9ffc0d9234a05742b18c2a90231dec40853fd879a137c29553018032138c98050518d961b1c82851d1920e15248ad91d0a7f73afc2738e748237046c07b53f98292114405753f7833e066c18753f58a361384164830ea7e740b481a84e71e954ebe202805aa6e3110421d85d907f501be254849d151501b6036800100dd238e47188e500414c462d79310a6db12e45b853538e261c3416352eb8afe4baa9a0c19b26e1449e0ec9126982b194c9d746b5a6a61ad25f6cbed1829370e1ca8dc2a0ab4e0c9b64d1d8472415268bcd171a390f6638083d8910f15ec44352f785d24d0269cc5411a710e1e97b8757070d4f8e2c693e29fb717c47ed4d2980ae34a2949c54d252500c60c8803090a3092c42853f181fa14ec2bd84ed1042036491351878a5e15ec8c353ef8a8613e29f6c73706ea30aa9e8c34b0ff21fdc8c1887127a14fae8d7815ca637124c2488409263520ee2c984ab1075450e26e9142a7d3127c1ff8470a7cf15e4611c0a91845204e2238812a7cb111c7c953e389be0f342aa87070a551d6639b8758a7bf0f2c1e685bb0b6615149ef53d98a86475a25ec3cf0b820f342dd84bd27b14f861e583cd0b7616cc2a584cb27bf10e421d808d0c7d4f76383878326854ee626193b8a56b155495a53db8b164f1a714c5391c514aa637c92a8a7b31a5424653d78986119a9eac69509294f4e10081aca76b19fc33d89409c6313349dc483d9c5e4ed441e8f6d03c638c2753c3cb079a154c21f4e8d9d1a3a9a9e8c143279f0e349e6c75b2797142c0ad435386a615e29e4c58d09be0f349d8c71327614f1e1e784df278b052c9e1c7410af14f0624b92d70cd24efe9df849b094a262a9dfc997093e2622483c549120d4ef639d858d079e137c9ddc1450af14ee61e583cd0116154c21d53b7897e4aee1e783cd25754ed67178e411f0e07447e552d787960f3496b53b38aaa137c1e6870b27630484295505385c60b4c829460f8c1e056a9d7c24b0ce54eb64b883d312ed4eae4d0899507a626ca87ac77f24e512de25b90f486931bbc8f843478692158c1a346318c5218c232ac5f10caa171a9d4ca1d018a28429d3d1a7243d4e96062815ca747162c2c48a21143a127c50c519f8ab6158c8cf53a19b2a379c1208dcaa547119488b4d758bee07d42ed92a29aaf35d41238d569adf35bc1238d90a73f03143428d7aa73b08b41b15101833e06741b14805808e44020c9c19310094e560ce822f0b82008235ac5210b1a162428886b527294e6e290858d0b1214443669394a733038406b4d5b8bee0712489c9111aca35a41208d5a922324446c282451b11244612182471b7501c6489891100e14e5e0a19226a71f176c9c753958f2e4e4e3a9872ea7230bec1d6538f840a4e3601a81aca71701a49c4c7ab0fa54e1e2db8672a42708e49095385805a45129b9d3731bcd36661b98a5c9aff35fc6c281cf1b3135fe0ea81e11afd4e0e2c78d5127060e541c58b98a70716342c78bb1071233029c0c5fd03894d7e02981c29aa34d7c6a85377872a33026e1c3810726313a6a8c58d0b1e35446308381170535462c6858f06e60dd45c64d459a8a07cc0f38d8e9a8b35440f48d449a93370c0f081cf03ce35226e1cdc3039636140ea81ed1afe305c6a24d498396370c6cc8c171a91308602681c6982f01345fac5f7038d2fb62c5858d17da2fd42c5858d26ed2db62c5858d0b1e2db460b80c517e92fb633e867b17d930562c5858d18422fc43428c14a6ef19fc9bb537fa2564d5a891c70122454df620684cea6f714dc671537986760eaa9bbc67d182d4dd63da87d2a6e70ee46e55371838e005c2e3536f8af646b29b6c58d0b1e315c5c2838d18e14dae1d5830ca6d301149aa536783f64d9602693638bfa071a9b0c58d0b1e0eaa9afc58d0b1e0dfc1be837117414d762c5858d0d314d6e323821ca6b31a8c2f58618a6af011c13a9354a0bf000c82f53558bde06e29a9c58b0b1a1acc34c534b8b16163432c934aa6a3029c34d534f90664af629792bca69b46cc0af52778afa49da9a5c5fd0d391f7e0dc86190ffa1f7a9a4c58b0b1a1a7c34c53478bfa44d29a1c5550e614d0617082e51f45370e9a08dc303d236129a0c1e103de363a99cc02d07c2442c059531d804e42a296dc05900a6123a955c65304964552908c5eb2421484e05087e2a423173496d91eea3d319342fe86b723d147be01590a88fc7191c12c82930fc6087287fc5fd0796067487f922121d5449e0239126816b0a4c89980b4a24f17b4880c25d0526) (ReplayFast.packedGroup 6 0x277c37c89d7216a20cc8d289c9072a4b4aab8c653045a55be97a94caaadb277c8d689ccaad7432c31e5569900e212a522d2c303020614522927793f60c6c4e54a45830a55b4ab589fb2ad214e412a836d064a4e5c52284a924ed55b64fd8325149555ae0c2956b13f61df412a83bd0ce20c9451488451426085c1408ff6aad706144fd9569864a28fa002c50b022e0454002871caacf1124256928aa65f1f1c06c881b10664cbc23947eb82ba09e43f587c6aacb1dbc3b8867506da4cc40ae855d0ac216549338474aac7171c2219206aac315742ca555f87ca119a925c83324954cc63e380d9103620cc998555da3e24f1c880866b2ab6199c2dc84e10db6182486d555b8eaa199c37a5559880e214aaabc4e909da0f4407c9555a93e119aaa9c331163954d67148d0499fb12ac67e4fdf9cb63ecc0e88fdea1d3341467c860d21d21aa2438d53510e155462518ce0aa9f101c29554398636326a493c57d124d48c62549438a36f199c91891e7236d553630286a8aa9722ec45f8b1d2a7e54a2a61d4c30ea955265909547818a2bb296acd091a0a1be496a8c68aa8b198411655439a02494465b554195da0e240ad815d022203149168b20aa7f130c04691a107ca1bac21e862b217554f642f8c70aa7733ac9288cb2aa7332cc1c48c62aa6f12ac2548cdeaa6b1fdc1a655338cd225fa67ec49f19f9219e45d88bf0a721de439d84a5286a4cac59188330b0620644338b2106364a1c57f8675294d54c60a59100aa5f0e24576552d96561bec57f552b964e344ca238cbcaa530cc41978ac4aa4f0f4c5a752798e2649e2a92c1bd00b5548e14683ba8f3702fc3cd8064a823504457c827f15c9547e255951eaa4312ac2cd551f90663efa912c60d244913e627c915b23c154761ff8fbf106620649325291a52220020d4c0390351546e1418af6a8f351e45875519817a523a626c3791899545e48286aeaa2b1bac938551383ae4da29d7c1bd275d54460cf819d06b50fee2ef83faaa1f00e4862550d850e2bbaa85caef018a2cbaa84c71d0df25392a83c4b307b95416675839518c5334e24d80c52609184e30686131811330e66184ab093e334a661ccc309463322a81c32f180954062ba90cf07e2119a8afc05522bd53fe0898cb524a233da110c271044149f693e8466a9fb050c9e84c4d86fa3132a7dc37d191553e602980d2a35f46bc0ad528789324a1a9f5c37d018a0a1c9f554f793920a1c4ed54038a720e0437c81132806467ca43c833290e2f9aa7ac3e5120d53ce28c8578a9e30f942a2914d00ea10eaa77c3e522fe20b498154ed90c653ae14383baa9d3052c2bc5303a3024c0ca0254878aba165a86bc49b21ad5126a4381832891539e1978a02a9cb0cbc60654e386362902a70d4bd0af1537e0848154a4871c5492154dd8212532aa6dc54923a25366435813ca9af1c4c1cf928ea9ab152408491d110d6534e090813ca9a31cec3bc94cf874a1dc2a24c32b28915336090808f21a1532e0a58154a8935124533817f290d45e68bc8278a9931dec2d154878656521aa63c0c5139153163ce87b2a9871b8438e51eb894e47aaa43d449290e0cc4a60c187139d52fe2a584b50b4552de1c094b6a97b1d1ca1683612977197422a54b9888615e2a5bc37d15f952d61ca8aeca9671964304822d09ba4bd40aa54b18a8647828a6c3cd229952be1c78c70a95b0e54516548da4425232a55c7b10f4d52a63c2868d097619142d154a78e261dba415c82b0f8952961c48c70a1d319fc63447d7872a315a11ac2351f491826874835c800b18240024193832601143eb4c1b983632341478bee98370a0c1438c1aa9472fbc13f830aa92b0e04a4a54a18e221dd2a4fc57502a9527685583628b071de42c191f0a9370df41bc8c52a9330a34a4bc36b1b7152561be8c90a80303648d29400a9271de48e554919a1e0e54635548f897210baa07c49d018a503aa43d449290d486624e80c502c24864a07548d8eaa1bac85c548b8aee0552a44c38918d54c0e0929302a90f0cac1988b24a90b16cc2dd863ca90747dc31e513b841244ec10953d58b760f342e083cf27a951260c09448a9030f4c663547f8092034aa24c189289151f68d2875ea4d300f4934547b87ea0fcc88b80370bb2084aa3cc3d3162551de2ef83f2a2eb46248ba54758bba3052a39c7150e1e42e22dac5b50b8619ca303c60700f6084aa38d2fb222e4f62a37c1c3038a015c8be546d8a8647848ad93eea8d7071c02b830ca8d346941ec5467815a08c2981c405228516c62d89302a8cb06640ce8250a8c7084c31990bca8c3067c15e81c0a8bf145428b830ea17b084c10485f7217951762f390aca8b7052c3a38360a8b3194c11854578072043aa2ac0490121514e17f82fd0a55347e28885788a6714cc29e8d1e924f111c24d8685124e1d7aa28c4050881218618d8860a89f126c99554458bc2446a430c331288a505ca24833110c20cbca27878f259d2186198818510c149fe066927ea89f0aac15389c4a89b06fc10850c58bca44f266dccdb071a0e5462e4cdba18a336aa13cbe3284d3dfe8068ff704823dfaa25c18513e55126198818513b1511e37c90c0a18b0e24648439987324312303c607042551160c289caa86b14e42be9434a8870e249cb48618afa273443089fb13bd0a8615083c48c0f)) (q (ReplayFast.packedGroup 6 0x1b6c32986f50ce6532c8c0854504461ccc082914d2a52052c3a09101011a10ec21f84b90c5618cc3498973278e4ed46ff442f8fae055c2c88861031e06ac29c84cd06622c7c595857d0df2165c41991a5296a4ffc3af80bd0cea10bcaa447d790c206ac42994e51f2615f425287d7235a54f459547d799822c2c3eb940090a7164443081ab0a721d0442994172a6e166c41b88312aa60cc430694c31655214e0a587412202055c2c88861031e06ac29c9501066222fc58f8b2b2a5a2c74a1a857d0df22c8c2cb8667106646949ff875f017a19d44298b211ee62bb2429c741097e214c2488525080e113ca8a85c6a803467c08985390df25004a43550190c20cc4a5a8b2aa9ff03e483154d381821a0c48f52a58afa165c41980d925491bee29c859710660364a6986fb235a325aa77ccb519ee4dbc67754e5a9fe2c7aa69ccc1142e329a437c0bd10dd52ce1be815ea7bf0e2464b531382425394a668ceb29b64b56a1a8d08a54b290450b8a50a4bf327c37d8d08993733dc37d8c9aa453326437d8ceaa40f05fc0a991258e7616341cf927906c219c4a5950e9889a02ba55fc367157d42f626f912499f308fc7fb4abf84fe0eea522c137042125f6a6591f101f21b848314735a8fa20ca1f3c4c30a8a0f948bf91a12a7e20b49148075280906ae19588610a7206ac85a859b21d242f42c685390356166c24b90b5148a218438c859102ae063c334873512ea25dc682873b2a42128c6718cf923ba1124989928b07d20f9c867920725311cd62c687570b36125c26e873b0e6a2afca908cfd2a6625f48ee844926260fc486785788e6b1cec389858d0e6a0f94aaf93df0ede4a94a7785bd0d2d2afe26e849712de25b467384a319c2540455f50bd8a7206ac2cd90b510c242f4874c17f0cd21e8ca7a8a64a17b06ac4308669217a14e42cb855d216a4b5459150bd90c206ac33487190b221e5c29c859b092e291427990bd2a4254aa279c14b09e542f633485390356166c4308f932abe42f4251952a89e70554086810509ba1d048f891010dd613d42798467105a159c1e78021024a42ec38a840b0a5542f659081132a853e4e58e81132a751e8e7c98a5e8c2717ec34b41aba4be06ac3d1817f106e291443085390cd23e4c30982b710c21e8c0bf94e70a72218452288370f4606ac92f866902fe3e4c30990bd081a20e442b88350c3e16440ab8a650af6418caab80f909ae055422481490ce2211402f82b31d025114003808301a649bc24a867521d229a2309c549120e04241f8957d2792055430686130292051c4be94d30041497e85e87a302fe20cc430925e985b2fec6168c0ca59b04849b550bd835629143d1817f1072215c4308741217a524c93c8f930cea532c07c81092a6a43a630686a8a17b06ac20687a302fe20e442b88371062218429c87190b2219a43cb8f9323e21b8433890e9299603e409b8109267a42f49669534aa0716cc2e286f4a9a701dca6950e98c2654227c9c4ab14d106ae3d1817f106a187c52288611f2643a43348a5f03560ade3728a64835714e4a9c950320c603e429c953902aa052433686610ce208bc02f82b703563a02a9cd4cd01f2418c5325507a99a539aa19cd09185a32e2981c4e10de9497e8d28a51185a29b2874ca450f4604840a58741220243a42c68713073e49e49e392b1057e0c442fe90baa1d3052c3a0910110c21e8c0bf8f930e321644a6581070cd21e5c8f8866d0ce2511437a805f0b7213842e286db21b60acc489860882370af408d4f93920e0f9452f47a39072215c41b88311066036452288610a7216440ab818f28661c4c981873b0f4619a47c9957702860cc45938b230dca1834255871d0a16056c1b6925f0d513e4e334873b0b1a20e442b814b29960e7c9e39101256203e497a923b057a008401d91dd19fa38a487447a3a866218452281570b22063c981873b0b1a20cc40c84dd0cd254e4abb8331164e1e8c0a98579088a112459095471f251e8e255860d028620dc40688311066036429c87a30a262bb41c4815d017a0314a838b20aa7313742c6814b24f215e433a844508924fa4abc530382ae1644430818f26060cc441a861f0a722c7459184c30af61b94aab5303a866218439d8a450e26163426e953902a615e41e7844d2aa64c0c19888baaa7320cc06c917f299654e4aba543390c250cc1988b2aa867055c2c88861031e20dc4188833234a291429c8c2d2a9655dc3a0866929861834a19554b9066469461687190b2219a43cb954b2aee052c3a091f10cda440437a86710b72171415f957121b5552e198954aaaff0cc4591557d901a20c42a487a280f301e486854c38e321d5c37c8797298555ee2248490aa0311249899500aa732c74a9c9396aaf30cc45904abf99d633842c6873b157d55de1988b0aaaeb45fca658cb2948b0c6c52244c78af6131a522c861148a05fc195833115fd29161958a44aae715ec2744c4d86e63132a79c44929e61252522ca4110c316441d881850302291434f88610662274c3348a44a98f531c4ea54158b162afa522c181030a2914a0a555f889212b4aaf4a45830a0604522833113be14e4ab989d12a4212ac41c88570c1a06140c086a90cfa2722ab9c18503022914198957313be1be429c89c9072a19f43af887523aa166c24b84a3266a557c22489d4aae7) (q (ReplayFast.packedGroup 6 0x52c1b587410dde0f6c8d0867108ca1f0499e8adb15ca12ac64c8df08d6b0e045ae88d711aa0f9c59b86710a6e2b9c2c0836b2a4516061c087ff100216048d291d525e21412207c14b000a16440ab840f0d6a063c45f8b2b11762ca43348b270e82532c64d80f9164614bc2bd90b5263e209441a883915fe1b8430f88570e1649c42758671267a0f4402f91dd164219ec25186ad0516327456246b5881e1e6ca65897d0ce21ad497a814b072e1d04aa283609adf184441d46b582961d043c591f10ce24cf437388af21561ad2602d57106c1300e384873092fb3d5c3cdc185000a277235ac35f0f360ef448944f390661662207c14b0a7619a4a6580f912fa061427987412202326c683840f1a1220943708671267a0c641968ca7181a1c2c9388c9c881f052c33494cb12fa06142798741193603e42078671098e052c0c287411936341c07c805f267a35bc8f887410cc21c2c93891010a760cb435a8c05193a209460482e705c6361c2bc844908c2300c2518f9c9adf1d0499e81850296326c683910101f214ec37086e7104a30161968c9d1809341e00f800f021d327633090bb0c6206fc10588bd81ce083a207c53b117a15ec85a88350c3e418c370840e9937137437783db2342119433887c1267a162c3728df11baa32661768d8c8d6b244c2c585210e820cb435a939b1932326c9388631181219ec6014c9b993a19ec6514c999ade376a600c0f528ad13ce0c2853b029600142c88d150f2e131c20f8741194a341c26e84f30ce24cf4076846100be4e842bc497d8a7600142c88157031e25f4552878b1eae107c54c497da99625f43388c00985b18c41094c0182ae16440c787410f1647c4373933d0296326c3cd90ab072e30b23cdc14b0f360d8a4bed4cb193214ec0028c01106a187c4be86711f2622ba4bec97d152d3e4e3a0933d0296055c2c8818f07820f0c1b089130f35326633881570b22063c64c8f578f160d22714c6270e6133f68f6813299331374263814b000a1d0499e8c99193615e423084f31499326e6f382df1b29326699e81570b22063c00283c1078632644898a249933052c3a08c2d8f360d82600d0b5152d056640c80d9018a05642b08f5697cf0afca3048bd993e131c68448b9893e2a5c8bf8a7890e7138c27082c690cf146424748538cfa0314251885310e621d440d918324c5214e3ae875f0ac6142c28392ca9063176c0fc920490470314a594473a4ce11ca3ebc4a3018a19fc998815e8f37182426e92f5223d1ce61e891dc8dcb1b9467e8ce68dcb12acaa8462d872a19f48cf875d10ea160e8ea9183262a157491344c78a76044c1c98701263e467c2ae8be6885f14bc20fd0b5104625f2207c53b02264c5498f8835106e20e464f8ca30c3e1efc42b84eb02660f4402e91dd193a128c33d86a90c0a105c2078c98865f1c045f342b78a8e478210cd28910e906ae1ca8ffc822f005c00e83cd01a6123a08ac62d0e5503fe089815e817f052c39d91010b1a4f1c3bc85832ab9001619581ab10c214e4002817f01fe0454530857d0b2e20d430f8a65056e50d497680bf14bd045609081092a0e0424a6d40ff90c206ac080800502fe03fc29c92a5287103fea6e94e32926505c53084a91f26299471480bf865e03e4a668a02800b06ac43085390b22055c0c784c7022a55dc08b842f0afa165c41a861f06622c8c37284ed2ae603fc1e888b9117a14e42be8597106e20c441987f501b2050ca9482e105a23a74a0b8aed0712056c0ae8347069602fc10c87390009045e2179553286a55fa08ac4c710c204040d5853909ba04542a286fb0e260cc458f8b0b0afa050c2cb883301b2550208ac4c702ae1644430818f020206ac29c842f06620cbc2be88bd11722c744338b0b0b2e1294a0b8143106620dc30680d9101a54bc0ad815d127a045c08a841b083e0f5c3cd8aec898f218408081ab098d1e8e2c6814b0e7613742bc9101278e0e7c389927906c250b4a5e9515253219bc1ae44c78e7614e4a94842f0afa165c41c88570df6524c93c84c7282e19d4a6580f92afe12a4443871b0d511bee198831b15fd131e26e814b0e7644042c693c7073e1c4c481942d280a532a217c331163d041e07c94ca82030cac0d588610a7210bc0808107098e53bc2be85970df620cc41a91a50c3e50cc37292ed01f253343d144c7820e14e408484c70afa165c37d8833299a46943d1c32f1859131e64d94cd065e3002083c10729de214c2be91ad196650d465c4107820e15f4a6a86fa820f535464d4101885e05fc0d588610e3216440ab814b0e824404263879723e217743d1855329ba1bd427086d90db616c41af836304460eb4a658121026e041c08092f3245a453426a843a8f471c642c8879723e21774a6e8a610f4613643eb86f520fa0afc1669060898f2184217817f245206ac53094dd29c614e42be8597106a187c26393131a121b94a7f44c7a9ce1be429c857d0b2e20d430f8553299a023c99680f9098e0e544938a62898f14e42638c68a45310bc0bf81ab10c253745308f9394ca50d452f4853a5aa33aa3ebd229286a497a217c1ab10c210bca72857d06622c2c8d68b2a885f1f5c0ab859110c2063c0d585390e3210bca0b879710a60db41988b1f165615f437c859715da20cc33e947c90a747c43a085dd0296440438c835f06c2) (ReplayFast.packedGroup 6 0x2f7c2d54ff394ca1c347f98a548e1b1cec38694970edd3fce2248a89146a2a5433f844d08960cec11886711fe5525e3bb949386562a5a7f9ca9514ca28d41438a1f0566085c7f947eb818a1faaa3ec18328fa275aa43c32913ad51f60c4832914c951ae1c0879b2445519e1bf8a34a8c317543954903aa221d1c389836112064502a2bc7670d3150e62fb9134a86708cc3395413800e44f2402c5ef039a2012a04c24d271d4e26008800901214606014938900d145fe0dc800304393ef6062811902bd0f96261918122fe0f94416810529e2501249ec0c506fa057449e94089e7b3ef452b42db85b6504c79e82d71f2d504e17582d51eb10b6e7d28f5d05b641629ffce4f082e41d29e7c403087d4f2e2a8854d09b128e651c828f14594e269c4803090cb1f6c89e85db087d202e2be82188e3b528c14182891849086e40583e0836f086c89081b68b2714e4306859310ca1c721a3c7f7068d4ed636d82c482c3050c08c838502c14e8639d877922ed4e76021939b804601a28f1c7470b1a538282bc14d0e8e478c61783608cb7196c1174f95a7363e5416f9056a7370b341678fa2a69b085c1b482bb1ff14d2e99891a727d94cc629c859a88eb20648d28474822b1c2438285c7230a0452996c68d0e7643d2989c54d0b454bc6329864f06c14bae24684910812034a970c5550e5906be01a81aea5ab07948f752d3808e09740dc4097809a07dc04b52cb8e761dec3aa52c587620cac85951918cb608aa238c85510b620648ea85990b36156427f847088ef0dfc969447588ee11d4283919097a7057c0ae85090a1615842b1847917a61d82952c7470edd4a7620b83e0a5130d3c34d527985f649ea938c24d2889086610c83d8a4c71c1c3bf9284a4bf0d84914c65322a948763a0929ca40f01340fd81c685431e3c1505201861216e4387946aa3eb050c1b9815c90db0e0443651ed82421c2c9fb51b1874a465a8a6c1430e6e48742cd513186ca0eea436d1a501b221b2892c7872351140e0af815d0a06558287fc7c72662206c27f8476a0c7005400d80d28e071c0c9cb4c238aea308a0a7c52f20c5046e0a7811aa0c314bcab950558e1e49c2299c5390a65354629892ea9933354482a465d8cba519a641d0f925892bfe2c591b080e302240384a91a69643fa45cc6270e511c462a3871090a70f941ed47118f161bbc8fe45058a2648021f3c143234a036439b93ce82b30f9c28287110cd21d041f3818102fe052c0028a6b15420564a0a8671144a0a341b582b31b7105661f3850502fe0014334874102962a3c0ac8a4d0e26048457f4159a9ba2a5c85a88330cd22a8408c81591475141600283e702fe060445c8c9b0e8219a40a58853282a2a4464186710566377c2bd90b510661414a4c8a268a0b469406c858b07021e6c33a94f3193202f4a0985049bbf28d450f8287292d320e51c867114460acc1b5827f1b712a465368a6914ca28b44bed0b5072a25f2429c00507ce05fc0c088b9193619a46ef906110a62a445448c83146642d44bec67d12f9214e1f3817f000a060445c86691936377c830815701ae1a6442990b50ce220cc1598c9d144e28f414680c50cfe3c3a64ec3810cf61e6a429ca99193a214c51a506195462a3454a8a391f270e0485a868512f937c60a58741220214843848705278e42ea6efcc9b0cd229b45348a6514c619ec85a8833295a1e6a45cc7410296164445c8a8f282a19a4a6e84e10f2e47c433686f491732a945358381117220cc3cd8685147522e685a8a97021253d445c8fbf14f11c462c693c702961d0488087070eee47c437390bb23124d0a386c58d278e052c3a091010e1a1c4485d4c9f8bfa45ea197c119065d32761c094fa99070e041be8c82993704249064c99a82a1464a799131017a125c9a6859898ab031451d48258a5e0b84171882489e730e42794b0983fa0ad2581c5030a024b82572c38123e921b60ae815f0ac614121bcc37906fa3152217cdc3295e329a20fc0c52ac9103e07e888687cf16440ab840f2586063c5848005081e0f9c43685910e8e052ca6592f5083e14bc69c877723e21b9c330867121564e7220fc42f25862b9420f877721652b9618a8b02885f4b0c5948b230eee10ba436c3e7081e0014436818515ca2c2690394ca95cb0ca429d90b30eee107c18c8c9e87cf103c64c8005081e1d1c3348ae52586055c2c8818f029644041f3877706910f9e3a392c31936052c2c684dd0af2112485e83e716ba2d2c5848b3702320de429b87d715f5326e0a58b291936532a572c32915c932660a5912495cb21b40c2840f0e8e052c2c684dd0af211242268669217a0014a65810d22022b94092871315ff0e7c93c8361248e0c42572cc9b216521b6207859102ae4b0c0c746b5857e18c2207c14b000a103c19486690d6a2d845af874110da2d5485a883f100619c4574836b051a52dc1dd486d89ba1bbc1ed91a1167219c423287c109562ba41b58dd48d6b19a4207832907021ad457285030a0214bc5a8867115c20dac14691af10da0eea572c40f065219a41c086b50b02532c57283bb0ce25042572c67106d603e457082e310b125f6419879b81b246943ae875f0ac64f2a35ac005081e055c2c883b1031e0ca433486b509ba052ca65879b0e821bbc1ed86710f824cf446acd8905ce377a3cdd4cb09ba))))) (q (q (q (ReplayFast.packedGroup 6 0x4a761b39420a5230e043cd5183a3a20fd28bfc5510e164ab28bbd405241944968928d50a2eb00f4993516d8e0e482493a87770dce1cc43268630a29b04242a4813c88eb1a1423a92bc8fd715ec3f551259042206494350fd8e0e4912651c6750eb92c1e1ca815c924f0dfc4934a4b99462c1c0bf8a4a994743f41948ca288ab195c22a50fd830a292a80cc57509860fa42335013833e066c1844fe18b964a727efc14d0e8e0e841b045ef8bde191c135917e908344ac3f090fd0b5221027b5d01904d23f820d0c1a11ed6077c7ef41a1834207ac7ef4f2d9e5a3c8c20b8e189c73404c20b8e389c1700a4705510b838a4e04a5051058742465a87ac0052891434e841900d04d63f5a7f9c58b29e51b7643990ab0dba15e26efce8104a2017a626d3e3130d2afe1b88abe984b4414329916f045d301626a91a109ad2fc63b18578971f446410e4a99850e28ea144c28917e12a5e195831514992a5605480d4952731345498b8f06e22e02549c36f06ee2e0a544d10b017129ce2c693b094cb315c5c28385189d184e29590d30c252956090811d074928d651a8c24948f052c1aa8608946b061c5084a1fa39646447e8876e8c7f190431f870b22d928262a385f293e33e940e78fd68e871afc3a149d7a10a1c6c840489b8e7645d23fcc2d305ce3e3a31ac2032225164e2aa92ac8a5b05ac9cc44b7804a172420b84e707c655a430d444b8df2164a042c161152e0214532817513e200146ef4389895216620b0c08514ca14b41c48a4728fa2a4c0428a6502c2462c54c8175098e27c21c4c12f010a29940b0832d14120e5c3c58741259e0a640a58c0485431cdc0a1838d27a105860b082a1096e0e2452a439b8b0621d47b24389810a29944fd8a95146a02145328a991bbe0e2c4eb808514ca3fcc7b242a1810a29942258a35096e29541508635010a29941cd8a990e6e0e240a194230ff2460c9cb852d8302275a150ca3514aa0e240a1808514ca12dc29689fb15321cdc44d89d70542287ca1187f923064e5a44dc7950e1604849709343250a0c441868621038e004c884452d952e14b44f884b714aa226c0b089d69137044c44d92511531226e04289fb14c914b6042817514c912de0b08a470632275a0b7d22f0d7216aa0b0c08503022992042c89b02c205bc0428a9882df05bc54b8161148e453425b416fa7760586a49816f106603642968a990e761ddc8cb8be902c245dc1b68a5513ae4e5c4f8452da8ce226c296416f9512226c54985970a722a5c385853714e6449454a8599095205ba544c89b152615f40b74a7fa5220eea44dc3290306275a0b7c16f14fd217602c81c68e8721743a190f491330a1c1b883ba82c305848a68a64831b138494c416182c227ec523416182f227c49ee92b50bae462c52a87831136226438385ab23721b9c0c6867525322a5451a8a931512128c06290ff02c145360b889f1229a0c54523514da29a2fa452a514d8aaa226c44c836502861cec3bb920924e646e437386ed146a2a5494c93eb151142c68dc91f088eb11d441947eb8a72471c9f6452d82de29fc549857d0652275c0b889f10a5a2a5451a85810fd60dac31a47eb877609fc31ac66b143d16063ff858110c6469428090b08a5b05bc53f857d09521664419879b0cfa28d2042ca93148e1fac54a8085096f0c7c4eb4085948e05bc53f857d02e245344f89441094a0cac98f8a73152e14b431a92dd096e02141fd47eb948e2a4c0b78a7f095215f43f5853b13ae45360b88599258e27c23f5c16f14fe12a4380857d0b2a20cc8d28477146905be3f5816f292629920b7c16f0fd6521c532416f8ce219a43f582b30ce219a43f5816f152a299450f828d06d61d4c81b416f83062a4c2aa8671143e19a454a87eb14ca0a340b78a991136226433685f30e9e453485d87050dbe0ae40b889f10702056452a873706ce53f28a6ca930aaa1c2439786050c4e29cc6f8c53709561ac442d91d52a4117ce3aa872b0e5a17cc91047eb8302275c3f5816f153237c452a838d089537c60ba89f10312056454947eb82de2a643f58a9702ea27c4a008ddf83122a4a3f5c669152a05bc54c8189152614ec6ef8a731be2295439b87eb1066166c2518a892ace19d43ae8ff390ea160c2254df18aa21e2c44d889923e237c433686e70cc238a42e34ddf8cd22a540b78a992a4220cc3f58a5502ea05644f847eb87ce112e0ba89f0858b45341f3883282df19a43388a1f146a1fac52a821708963f441628a6504fe05bc54b877727411fae0b78a970eee0b14532873b0b1a052c33491cb23e22a541598ddf0dce1824a4e815482df0b145328a3508961634a4b8a470ce252640b787eb029619a41cf921d152a0acc6ef47eb93e228d45328a1f04fe19d452a8fd1042e050c7f994a30d1a1fac54454a3946a299450f827f27430acc7fb4ff38ef21d9c1598fea82df28d45329499143e09fc2c6814527420e8c09482b302de1c34617921d1fe63faaa4cc89906e20df452a8b6313e1525e162832114c93fce10b8a548e1b36f43b38dc8858b28d422592c3239227ec5238671143e3f44162831b152d0b165238a550dce0b149a6444b9136226422586612931112e2258a650e1a525c7f953bb8642291a7f9c73b0b1a16ac3b9851b0e264eec1d2444b9136226422594990cd23fcaa4cc77d0cda) (ReplayFast.packedGroup 6 0x47443f81790c1e227c29d87831142128c2cd883301b2510c44247838e0e1e0c29d91a9110a224ca2180c511bb0ffc24f932e919706142acc17d0ab222444c388cb0cd20e6a465c559119625bc08e88bf02f20f2c4b883db24ea25dc33a8c3e919723cc1cd48c987960f3c9eb439ba64649d20bec55902fa22441cd817311d92186419944e873704742ac817d117e1bdc430897a82fb05f41cd817511c11b462bf86d087370e6c0be86f7127221861c681430a76489c06c87cb106621dc0bc889710c10e6e0be811d116505f61cd87570b76170434e833b003a08c40bc86850716005c0be80db1192232c78f8f03077a3c64787834104a63c4c17d8efe9197170419d801d04620314465901107824072465c21704d2095c46f829f207a3f3417d903306824092464c5c1003a08c42dd801703920ebc78f8fdd04d240421cdc39b0c1f05d4440439b8dee227c08e887f0716050c1cd81130c1d1fe67ca82e30ff104760c0811d0ab2224208ec6f70ab205e40c2811c8eb30f2c1ed88f4862f07b40ed8fce823b0f2c4bd83db12ee15ec08e896f01164ee47188ea712e225fc31d844712161d646268121062e251a08ec97b07960f6c4bb857b119603648d2811d119223b208ec555292e04744a3921f1899232e4bd849f269e25da464ca17235a251c0908c4c8def15640c481871121156619485590dee061c43f46f7830615662ac8329119e1bdc19d88c9062a253a464c5550762171426f801f079a29cc4a546f78ab20ca40b88177119d15660bc8953119615541e5800f09be007c1e6801d002e15641ed88f5216a20cc8d286f711f61e4447f8a73062a238a3c8c375112d1bde1d8833b0f0e1e4447f873706ea1d6c37b9285064e23723c8c55509be0f343838a7329a115660bc8953119615541d8833b0796137c1e689350f221c1c9f18a730222464c3e380d9103620cc85a85590b320f6ca6888c88ab30f2c2ac857d120e02144cc9275277219d49f4898c926b0dcc0bc82c5235a128c9e0857b12691e460a183730b220ec419d83cb0b8a007c1ed879112971c2c16492cc91970ca44a988ab06e605e41e5894b07b60b1446588d90a5e1c1c3bb873b083e22ca4a9d3bd12a5257e1e5890692a70ca40bc83cb07b605c446c88cb0e6e0dd44a592bd106646947fe88b2929705e425193c111a524d61e583db135d05a6383816927f9183e1e583db114202149e0860e91e7133496b486187960f6c85a88610b3510761ff849f241e10742e583330c2d232625189ae912f1cdc33d875c90c34f044d74791937626cc92689528da30f2c1ed89ac8a47050c92643858746465a0b4c169232d0a963a082a482f30e144648179065225ca1c2c385030626921c2c385135205c400288f2870b0e140b888f2870b15541e589071346262c95e883301b20e144d591a502f225cc5ed93dd12964ecc29189a70cfa24d2291c78724364dcc3688df4870b05e44b984df079a16349de8a730e7642f4479894b027e42da152c58f029a42f20bcc17913520a9418d886113490c6e2c493c6854b257c15289a3293a252c4fd89ab079652640bc89a90df205d486088f2854b05e44d482a50636252a152c95f13f626ac0bc84e52a0605d415288f30f224dbc4d242a58eaa265ca454179a846268c0bc894b0f1627ec4d5817511e60a94090919d11921b84291895f02860e349f883848a470a9429193c6854b05e44a5878b0e16414c4af8397259e0c441528896a0a71e2c0bc894b20a614448fe86e12846268c38593fd134a05d447989fb1356050c1c693f103022322829d423134605e44a5870b27fa26940ba88f3294227ec4d583cb0b8a007c9d988c9278e257c1648143071a414c9f853fd8b1215349fe42a58b76005c15254a1a846265e0c08d06835f08140d7417982f20e160c489a482f305e418c88c882f3265c4d5918b12be508c4d1817927c623cc0888143070a262c3074997a8460c6446489a30af614bc98f817911e5262e9e089a7095212ac4cb898b2772225a152c2a5038d525e3859496a93b0f2c18c9499920e2322a4bc58f02524ff2430c86102ea23caa49c56f0ad214aa907c537241d521e1378c60a8fb0dcc66e54678e161c4c3cb402f8b92105c01754418a9a1e04394533382d651fa8d3c24f0c6930ae39b8c2b234e4cca56ccad928470f2c1ed4ad98a8e2b62810c199033e3e5c0cc8fa506824082a10c28700f94b069608874a803062402f8183030e0ca44e348698652017a048c86910d602429e9c70b27a54a0e3859282a7d743e40aa53dda522468a9e9c54d0f264a0a911c3e7244501f603e875ca5f34c9497c4a1b833606641054a199436129450c52b983fe305a892c7090c421cc2858c7090e0a4ae436a481fa4321274284881e9fc300a47f040bfa16202fa7e2c38f1f7931167e28f0704d23fa21fac03b07e92b661ed86ef0bbe2b6261fc0fd224930ee61d849f188930ee61f849b187505b632686b90ce502960b680a525d6035a86ec5790e7643728a4c54923ad00be0179148a7a308cc41447df83a617b402387dea77707f490253b18b1216343cb51738d9245ca9d0c03527a54e6601b9296a64f149439452dd8046116c7f052c78c364c2c03552b588b629ba956c5e1215a509a5e1d5690c39040654392ad02022f0a956c173150d040608081871a59)) (q (ReplayFast.packedGroup 6 0x15f406081410b3220cc40c940f128105060bc867b0b2205e424d83cb079a1e2c23890a501d2133c2a8954d087d030608081790b8216ec47488fb0182462c34988ff0cf61e2c061cdff278d030600f800f002e007406088e311e205e4061839b11fd030e24d8734818317042dd88fb02f223c408088e9018223b434b849b29ae23fc33d8759257a20cc40c92650a0e249c47040c18b8216ec47d817909360404474839723161a4c47f867b0f161e0c1e2406182c211d429e810102f223cc9df817d11be018447488e7116e23fa030c179020214f423a816111e64efc0be88df030a242c47388f30d3e0f1c49e853b0226252c06081cb1046156434186810702467c2cd8583106620d441b887510da2b9440a880d283e030c237846d0aba050437e893110f624cc20e883b00c2106c1ea94d290472684a27883301b2208c4a040c181820ccc48a40c18a760f1c34186810702467c2cd8583106620d441b887510da2b9440a880d283e030c060846f08da15740a086fd0666243c486887910761074030891f07aa106a4a5c9870ab224ba49ec8e702fe23642ac88b2921723cc4ae895b0a6e513c419881927ca031449548df91e6242c4a5895f0a6e547446f893c92bf23cc47389950ab224c24a5c8f3129505f647993bf020205e433a890b02fa252e478951d11dd05f6479817d131214dc9df81790b8216ec49e87570d3924f64d087070e8e24cc3bf841e92333efc948883282fb23cc9df817928461a7c48c88191066513c95e853702f9246633a88f3250e334c498490b92ba256c430c537250e206443048e78e0e1dfc95248df8ab224ca45bc68511c122561e9893082c314f423a81609077185c2e5845e8a47154421f4161912a148c0b088a08ab30314342839521fe2f4a0b0c1790202223424d83cb07b61e1c0b091f10dc2041c44345238d3e05e444a849b0b220f2c1ed8161073622a42ac85230f162242291c49b257a20cc40c867b24ca141c493888488eb14f441d888510760f2c1ed816111be220445b8179018a239c448918b0cd222a4291847491cf20ec46f888102f20f2c1ed816111ce3e4c45448e7823a22da46fc2a5116f20ec080888c9077061441d810112ae20ec080817f116e19a4464895b19863efc41988df022605cc47448df81b204040bc817311d2208c495483b854a047441d48d3818a2c1a41dc17907960f3c0c2866908ce056424b88ff11da23ec33d847110761ab239ac70111da23ec3ac837b0cf61cd495e483b850e238229ec10112d214f415288fc8f0703b4852453d8a7a22940808969030e05644dc453d914a05fc4cf8179020225a4452831b1372235c29d818502e6513c4c188fd1066044c06c8823127d04760a5858d0e8e42f2080c53d023a04040c288a48a7b242c3c1853d02020014467811324a226ec4fd8325129d1e462e285b30dea472229ec53d0202061444047838302040229ec175020320ec0804523894622821b7c55314e5040608e878311a626e40bc853d136242d441991a50202270439b83751ffa24fa080c11d0f06234c4dc817902020dbc46b853d136242d441980d9238a148a1b7c53d1362154c1b789bd1c6222921b7c9b909464af441991a50f2227049e4895106de148e9de88fc86df0dbc29148d3823a04048da93e1114914f61e58533920e0ca446b41018f0604740bc8101127a14cc29e883b1372264c29b895f11ae548441980d9234a47143c888fd277a270241dc32b0f0514f64c889bd136a14f424f895f11a64d2c2cd89bf106603648e293bd11f514ce49e81010a661e0c4a5883b132226d44d79435133920ee49e81010a66239c267878312960474a4281791076237c33f893107961834849893307a624da46fc11d11ce133ca4288df0c1a4c8c84f48df91ce133c4c7898d13124af4419881902f24c1419d85c1003a16ec00b823112621a5c1b8940f1ed6423447783a3039120ee47384cf02f20f2c2e085bb0d261e5c85290990cf64eaa299c783020224f44a5811d290a05e42e085bb0a6626344d7860d10761a4c3cb8973136520ee3c1893d0202252c29993bd135a001447a45338f06040449e894b02f214cc4c78991094620ec00288ee90774af441991a527da4ef44ca4533927a1e0c080894b0a6605e44bf857b093e165441991a527da237c41d93bd137d20ee306867110760a1c48c48df8f06040449e894b12fe001447d860d0ce220ec14688de92ff24f43c1889f02fe0cdc46749738cf6429a48cc28d1231252e08e8179137226f44d884a3257a20cc06c91a50f22252c4e0495389464af441a88150af6111c480494ba77a23f48fa80c5127d24f63c181870306047443f833711490406080890b830e047445286d78b225122080c783023a05e40808993131e14e400288ef277a26549f6887523aa513c33489888203242c08081790afa111c24f8783023a1b5c4a5893d02e623f249ec143127a24fa4a5c17302fe43d419b88aa8daf1e0c08e832b114904060bc811d0f06242c24f85370cd2267c49986d706e203648d293ed02024ef44788143274924d61b8929c921704743cf48cb89be0f342a48a728f3f51244dc478391221e0c0c3897a8f0704744c181730def0014476460f8a5e1e7a2acc1790b8216ec34f867b0d261354852417d935e23cc4c6411d8ab205f446588a90dee) (ReplayFast.packedGroup 6 0x4594296816b11c2063413583a507560d542b6857308a2529c069877b24ea01440c78139121d0d562ea859507560e940a9858b06aa063c49785190ade24521aac153027204d429e93c927ee15e48fb874484d723840a983bd01c20ad4159916502d614b42c586dd075a09ac0ce80a706aa0d3c11280d3217a0144187881d097909ae0b583bd0dba0eb40c688e102a6038415a820705664594a06852d0b1617544958931031e04d4485851b0a32137c27093f7091a09ac499863b0c62199426c49338f2e36d40508d7084d7072c119867109b218ec3cb8d551bfa36d41358d9e9263054c0c191ff077a24be2c5890a925705ac1de83ad02a60384a06852d0b1615b41e7857308a2113c243953106c6049425e80f528a604e40c790c9021d1b764708153077a0384296858b02d60e7c3a390bd2a6224bc1b185d525ce1b742b68451089e121c0698bdf23e21dec028892b0a551b760a9858b0db924be1de80e104960aca495c139031d207610185d70ff1191602880550c8a20720c6c8e102a60384296858b02d62f9424485f1022e0634486876b0d1e54c42ea9562921b193434a418d81c205ac5f281170a5a12244708153077a162c1d283ab0b2a24343b593f70af217540c648e191c2247e2b8815491c3247c47083bd01c20ad4103816b031e24ac93548e182d60ef4070891f031e0ad410388e121a224aea658a5491c324ac0aa857511c1247e1de816b0a5a247c2a6854b29960eac322892b8be243ba490d2f705be0b8c79d491f82d60384a06801b01a6014402a83bd0a5a162c29594cb0b2920762c5852b0eca207423f85a28037004400d801d2221245624685a1294d243e389858b245a47dc877490d8a2e149c090848d031e1d9c2d1490b8af21d0439d83aa91c30ef407082b30a5a162c0b5857702ca02940a58051074a0eac38994a7084e1684459c67109b122568f887332995221609c81548e1f103494b4595a1860e92135c64704d61652306c70b0e0e0eb22cad369224208721a9c35506a512f6387914e82d328dc1438a9a82b74fec75b4141a53249d206dc06102b6036c25f888481b705a449c815b01b6050449f92d712621294306414181b612f4497815b0e6a25041e78061079a123c0b489390d3e19a449984a5110a0504068940311c1036e0ad8735128205a449c84bd125e01842c58669126615f444a893f0a72165441991a527da036a44ac15b0cd224cc1e583db0f0e4b5c49b8895213112f60c284bc8c1b19a449944bd82ea045a257c4bb124105a60c3888482b70184459815b126612bc1e583cf08cd056e25e88b300c2162c1e5873b217a04fc30687070f9205a41ed919727fa12d4470893706da0444498857f0a62056c1e987c50c3e13a437092928c1b12f4459877b127616ec2d9893f121a24dc48585a30a961832485c93f121a24dc459893b00c216ec2d984b50c1b24c431e860d07a6242a486c0610b1622cc25e873b217a0f2c0a993ee921712f4459877b0796427225ec8b3097a005c00e87a102ee034a459c93b00c20f3c2e083cd0b7624e4442890b125e22cc34a87a11282123405e80d109722384498886d2a3d22ce49c8885121624bc030858b0796243405e80d111c2243c45991dd278e24cc495941d236647d2487c17f11092436442890d02fe22ca486c93b110a242c4978939277a238403083cf26da24c420e883301b2162c8e280da9217061444248e3a7b6018246fc89111420a1c44246c38d864c222c0c3810b0105be3bc816e91932a4c53248b78742415a162c373058921ee053933290f31e1c56c483b8e26287a411c24325a90f9646483e48c1f15f4307453d89c614f2237c01d08dd1b462be86d0902f1c1ca20480d80ba382a04bc035012d19de3bc8676822f0f3c08b441b8e92106a1e3c12b078d1e869ea8060897b12f403047838ada308a3acc0ad29751cd695d80608d3b4edc0304683985a518a0e0d0130381181e00386068d0312743d0455982a250b229ec51d27e911d62bf881688df006c9594117822e018220ec5372a41106e387951487ab0caca9443c780f64eba1cdc1ff18410a963a4905483bb04c403541cf854a073c0ea81dd1f0d0a9615281e103d23f2a152cf6303de3db20bec49b151905e699a89d882c339f41698e7682bb42a42d292d2823b191c3ae41018e761de43b940c3818a0df40ae406180c25124030800501860a9408081731119030e03080c3065623b2061c10111d2030c0be806128761c641e589072a05030e0b0817911f6170408088e90b76047447f86930cf6030a0b0c16100c20404474817d023a1c6418dc1810f2d05f6030833111550586080831b11d10186030810102c20c6c4464161830e018206dd3c712550186030810112c2036c08e89ba81b71d5c030816111f204044b081790b8200742dd8017278e24e406d869d273d0586030817702020a944b0406182c205cc0304141916624ec71889308183126c2be85010a0e165493384fa80c3058423a853d00c203040a0893302f22674251810112ba19fc2ac93231342031438394d7251e25241b6817c828314f423a816100c20e6c0a0417da1fe3ef20a0c179093603040a089bf0ab224ea0a0c1790182050424d857d0b3220cc40c940f02fa32744a0417d893615f42cc88331032503c49741418b8216ec34981790936))) (q (q (ReplayFast.packedGroup 6 0x744034490b8b5a4e1a459c6e70dbd064e0118192910b176c101864090e707e49a345419a721504297853516b10d168369059068a403240ec3cd00c21a74241868d09291d961728f908ec709d47eb471b85a23d72332c72f035e0d5230dd27b1fad12de13482711fa91226132829285eb44cc14941d983b21d8a163c1d9298a1d8a0e7c20b039e0c2a0eec4dd0a32143c1fd9477006e11020ddc25926b506a607e808482770374a2a40259b5200946d1813b1b0215c42b784e109ba138c0d4836106c60b1c17982fb072e365c1dc8d5f03ba03e409b8039021e351c89f817f0422060c04282e305ea299c6d68887082a06ea09bc4dd09c600d409b41dd9b520b846be41a99b52138427181a8837700946d1802303ba36bc0eb8045027636040cc80690f4a44ac0dd848b0bd212246d842f5827636040cc84e109be1374934911510521f6c332863283bb00946d181d7008a04ec6c084dd249e1f743d58069081a105c88a8dac83530b241668da6804b04ec6c0824f004901aea878154804b04ec6c0806b225e1d946a3813b1b0201ac97d8d7d004a072c0fa82031b2e36bc02285ed035236b420b81dd0f4a44ac0dd82f305ea06c46d341a9827620a46c0406b8eca04ec6c08db3096e06a40e581f50406365c6d785c90e3651746d785ed1a8e01146d68029082e186c424884f22561eac0dd831900d506a609d81a91b011eee0bf8084896f1d946a38d7d004a04ec6c084dd0a3a143c098813d0f76072c0fa82031b2e36bc02285ed0b921c6c25b8dad222a103496347bb8eca351c098813b1b0213748838dad09ce2b240ed81f31b2e35d46d7476582763604100891f2a1e36cc1718da88ec717b49694677806e0fea2cfc5cd03a617b430c452d81da136225ac5d50d8e1902245c25f2a25122627084df0baa4ada243c6b904d7193434b418d808601a20b2c1fb182d04ee16f8da8826f04dc08741398a1e347a052d35700a71f743dd80c6802704e429683bd01c2004c02995670d82006a029c52d0026100409c818d02d603842c583bd00a6063c25a940b0b3e10e4245804909121d9c0b283ab299650c426e890a80a714b40098401027206340b580e1281a162c1de81830aa6014c23f86d321c6121c047843f014a450c1fd40a58c1a4352029c553027645642454013827205ac1de80130ec61d041d54013827205ac1de80a50c1a06340708053002616440c785550a5a09ac2c584870cee14643b2872f07561b84a0691d1299603e442c80848ecb1d9c3bf942a8cef14ac2bc805502c9121e28e812114aa0eb40a58bf084d7162c2b69162814b014c1de80130b2204e405286cd0f2d029609c852d0eca19dc09c87630ece1d940b583bd01c2014c0098591031e14b42c584d9014a15b42ba8451090e034c02888850a55029624680a51229014e09c83bd01c21b3400dc6710565004e09c852d0b160ef4070816b00260eb41d287650ece1d8c0a589150036063c0298a9d0efe155426c848d0ada11448b0405382d60ef400983ad074a052c00d90f5172a0c845d5401b8a5a04e43b189150ece03840b585a1091a15b413540138036014c070816b281a060c09c80132996043c94b875327b116562d685af0d29014e0b580e10272014c3c3876a80a7006c0b583bd01c2063c1cf8139031a519c3cb85552725006e09c816b01c2120c0c6940d077a14b41d585950ece1d8c439801b031e048433b82b3056a136402993f7049e2074107487382721d8c3b3816b01c25034296858b077a13748e8818f28da054c1358744803704e40b583bd07561d9c0708013281a14b42d08183021e006c0aa857525d5014e070805329f20594054891509191dae4f98769a1ea2a723a2c4dd0af1120e00b801d01a504e609c816b01c22f9424185ab090614b409c847f02d6162c1de851b0b2a1da4a7446dd8a622f82241c16b077a0eac0a5852d027211fc2c5848309ba4f0a29ec86d1065120e09c86cf02d60ef41d58483299605ac0708013281a043a241c3bd01c20acc09c818311660ef407082b50a5a120c0b58be5031a5034ab3808f0aa60fec21f448ba516466c228947e827305ac07083bd0e8a004c09c859526a61b7209cc7450b561d140c683bd0a5a03840b5868d0eda0ad4495818f02764d0c09c413b8aa6023c8cd413982d60ef4070892b031e14b43a2848b027213740848549299629cc1d241398e8a04e41cf852d0ed612242c5814b0af221cc36e413982d603842968489281a49f40b583bd01c224ac0c7940d23061d14296848b0d220e9434682b502760acc0c6824f1242083c93c8df314e604e479c413b8276481c29e8a72924324c44998df91dce29cc09d8920926710642098def1cb204ec5394931925e34846928005177124be53784a914e924ae1de80e10a5a1d1434682b505661dac0b5818d0b46439ca3f94f9049e083a3a2c0e102d60ef41d58745031e30d4009940d021e532a490ce63213a428c470c41525691d160b583bd075a04840c6921b075603843a2819f05f60afc1a888e1229a248410790fb23e12486aad82b4922b162c28c84870af1243e2b6848c91c3038408b940d103b012409b91108e8b05ac1de83ab0dbb052c3a092ab06c519161d294a707550636364818c86ab248497b8f3505ce3d6a009c0130032034a135c64508a2034a0c6c3bd01c2) (ReplayFast.packedGroup 6 0x12060c0873b14aa153c2d18de31cfa529c53985fb090139f64648e7c94ab06047ca855524ea465c383873b1bc6379c3aa8fc30dce20bc52a83a527c614ac8f685fb21713e8641d933e9f2b3e540bf87689f2b05fc4f9486b908a403466c886b191d120632684809f27520466a4f8793ee0cdc4e144d3a1ee134c83e4f7fa8ee41d26ccc3811b313db604c8e4f1e1f3c3c4e74f6b83fa3f5a5e8cbd11ed651f46894bd1975a2f441ba8b9e9ed70e041c68cbc9ec70eac8364f5b9c9e3e9404b8fd69eb3050c4154f559f4a27c40f393671c9d3d2688c81ba9e8f51245ac4f1387563c4a7a0c2cf20b13c7e2ef87c11e3d3cee11982b2990319ec6404d499a92217279cc39511a61a149534f379f423b3c11e90089e3f44a4339432f87260cba789c98920d93c3e501806314bd3c0e85592e29c63110c71847958f2a4a0a6d3d1a51eca28b25b7cb6f050e2dea5bfcb6f06fe2dfa695c9e5050e27d25e6d4951b4e2f32668cd2b050e31f230dd0830c363c6a62ecc5d018a3342068c06101a226443d04eff84fe27f2756c29b23813a9e04783d124c13a4e51b82831415120624086969cfb0e948364e598cc642e431993ce9b4b092c1b044779b2e2a8a0d2c477034a369251cc283147138c696f8360817f1de405f4e0b953229aa3efc5750fbd2a4e19594e2925726bc98d465b87622a4a1acc3590cb51b0e07286c29167009c495487b8e0a22ca411c0dd10f51e0e2e6882288df004423745678ace1e0a343c6890d0e1a3403085c69bff49d43438689265a01848c24dfd81ca2f92504c6ef1411240e1cf8902912f052c90e47df8ada52f2226c5cd0fbd068602e81a082a305442269562823742fc44b41038206046a105c53704151cd62c587152a9d05be0b786cf0e69305e1e683cf182d36d61b991ae98970ca45ac486b842e312a341c86b264a1a0a6d2c37f29d52fe603084bf135d2e5e6d2886c86f72e5c1bd83771719024e5fc8092824f0d6c0938360829b0df4a76409189ba024202ac14d0b1e1c2c02a45998936166498349278d0a03044934219895208622ccd2670b312fe618f833317f136ce1948aba9b630f4c83a4daf8702488a6d6c37f06ea2e0a6d4c85d0621369e1bf838117152e061bf8b8080ab01545ec4da584ca4a425c0c3b106f6370c5c04da3889e50ba6cfc49725412176295917d10b9365e1438a3c9b034e9c85a4d7da9260d8a6bac5d5277535961438a7e972f2e5c1bf8b80903f19f41bf94208ee31dc41b6881e8f0b28ec4fb8aa10f0a52a406b8a8f018a3c6a54cca9915410ede1db906c9ac328ec13f8a249abf296c1b88a3a926f1c4c3a3839f126d351e2ef843c9a730b7481b4d1f8e761dd2582c5ab0cc62f7a46ecf0723ca3fa240ecac906150c7618a8b048417031446e80c281270c745824015879e2072006c015033600340cc90cd04160aa4049431d863a2b2a669c5b919a52d96143828f16c933e61478a0a99df18ec63a4cdb893e2cd2669c5bf0d2d330e1bb8dbc8d5f18443574c7b898a168a40fc0c5103d01f639b807c8d070944112868280ab01542954c4d850e1a02623c1bf22f5310e2b9857506bd30fe2b98754987b098413b86ac98771a848184c1f983e40dc1de906c983f0f0460f4c2da2124212611c70b25c1307e1e1902a868f285c10b83470f890a2613f8288982f12540304a95952a2fc60c2808497c30e5433e879a952b2a54677493b8c6e24ea59ec67d050e51aa54ac7bb06522cf248ac75906a5225e1c6889680ab015428c8579122a2a525edce8104a20c2a5dec68b2ab12c1e27e855695b312947df4ac99c9e3e940f5908095270f541948327159d1c5e38b8a930482090c7684a93a5b240d238bcfa31f16091474942ef9e620bbc7c546d98db21c5a38dca93059a1c6a549d05905c23d62546c0450bda4c32532d00904ca3c0250fce75026238124dfc2dd206e33e47604991879e26424dacff11d7608fc81849b3a05a3adc11f8fec933308e4122900685bb266480682451d5d08d67bf82dd046a40da16ec2dd046e3e324d7c3cd079e123403049ab8e8246424d4c513264d269e97281ac8dbb15fc36e49a58e7a1bac3aa49a39876311c62184a5187926461e6899100c126264c48cdb17160e2c5e6499f9fea267c76882392015267e12282371d5926764ce82e105a2407a4cecf4b059a3d224ccc239046e3b4a4cbc9971b76359411f8da4932f265c6d582451ac1265e11c82371ad1264e12e8fc0932312fc24741158aaa44948c2811525c1262e01a94449313336c5ce497f8a922572438c737042e0e2c43892c892bb20a44ae497384723d241698f4e92bf257c7a382d11ffd257e17482d31e81257697c91d692b71934359915c8cb71cf4924865a8c4318848c2494ba49208ba4a4c0fd25011d964a487651ea9252616782d11e6d209e0fc911284f3052c1b04215817a085413c411f97de2dac1ca8c1e80f3047c03c47fb8ff6209a4a0c4a3018a43fa49ed1b912790a261468288845708b48c7822b02a215e2464ca93119225041c1838f173125069ef8b90927f408c169904c927b1544383877f246d24ee3ca929b054e42c439840d5a7b20faca5840a78092121406f80a701a924e649c837f07022e1a49ccc7b06fa2ef249bc7750d821dc2499c7a712631ec4059492b8b9a07ac8544921808a)) (q (ReplayFast.packedGroup 6 0x41f422d831720ea09cc1e585df22fe0fcc1fb854707de1ba43414335a39640dc1248f1b066a097412b82651fae40346239082866b05fc635832915ed09b60499037023a061414f9449049200340ea814b1bc6379c1d6874704da038c83e831704e64f9c9394317991a323c35384a719de420214fccd119e109de24290e084e712041438d3e84db003481b81850492378c78d817f04da097430d82651fae40348418c27248e1db40398aff01dd09b66358c53063e2bda124cc1b180e342c1428c6a812704740068989053e0754009800d023a262414f81d505363b4c119814b1bc6379c78d809f0126472c19a87a108d203b40738e4f0086008c05887af0f6e031c1249083092609d428985270a4a21747eb4249a39616540f98fd703360bec2fe917b21b5076e6788d0307a63392049c989053e075478d829b1bc6379c1d6817f0126076c0f9c26904964032049c98905360a7c0498c6a83b73f5c9c0946f0a2a4a9208ec11d001904ee54d8cf914cd047608e813b206e05a4533413b823a04ec0ead06d03aa076c8e58bcd2921076ea4d8dc3090243f468741d597162eac5e6837723962e5209dc11d056a063c4f98769153618342c984d90f0a41f208ec9890302047481b89f30ed2462c09d83c5072e075478d8a370c364034411824d2275075681b81d504ba186c1328fd7201a327c84141d598a60c6457b413b9f7e15440ea8f1b281a04ec72783c5072e4d7c18b8a0a83ab40dc1e28de31bce0e5ca378fd704ba07545f7411d830204744c48de704f60a6460f8fbf08020924a06813b1c9e0e6408f81db03e63f5c8b2908084930ef413d8c1f13120a640c08f1b04e6047c50d826d04ee403484182491ea9286e1968af684e7472c3a3910b1fae09cc17b8c528733052ca1e83990e8e14546fe85670e8a4dc24c4cde31bce4852006c00d02ee00340b98988938b449c7eb416b82d641b24c4c00d02ea05c4533832913b124ee0b8817514ce292418f89d8925f31f463a83d3190921ae12f8fd68f8b4ffc84047859502129c4974743894e2a0219ac3350d32420c3a1867d19011d0e69a867f1921047608e8a9a866b34cc6a0869921061a14646411d89aa41f40378a80801b0cd4006811d0306061c73e87850e861f1443593d3065227344ef89c5032e36ba435c11d1cfa1e143a187c5075641b41c0837d1077512464a47c58992061c0c18fbd27a63db23a1c187030613243a18eac8f0b39f408e84c9030e060c34f94a901ae3c6c14187430f0a4f4c04c8e4f298e1e540628333140d1e56517806313f91e1687a87848e87270c7c393d30132393c4f6806313c10a0e4f58a2d018a298a08ec11d1e25065e38591a903da07540f08f5a823b1d0c0bf8795023a065c73e8283199a2c543e2833317fa45fc9418cc70a8e51ec6d88cd48f8b0aa407080e717fa3c6c727806318ba331c346948e85070a0c81b87c50c6e4a6c50d8dfe8fef2cfca938b328f8b0ca4a8d8aca850709ec1518db51076044c8068af7042e2b8a0cbccbb1cfa19ac41d8197201904767898bbf173a2eac73e8b8b023a0a8c81b828316d645fc941929b176e151c2f1886a8f2b1d0c0bf8795090243d462547958e8605fc5d58bcb066e2ada3a1c76b1e26063c6f3926314ce39f48f693b324363a4c3a190368dff512460e46fda892350a30bd449195d1206a248d0c832f31ac10b805e823b2e2c7d08b78801b003419a84811276062438c869f131241b41d792bf0302061460f83bd1ec6072c94d87950c6e1b842a3908128f641d45408f930286172c1e48bc905420f9c39b81971042348c92e90c10f8a1f2c37e86ff0fee21dc30b811d0699348e59986dd169d2f2669d83d31a4524ee0c4944a801b062419a8481030a00540c08bc9265a13447df8637001a24ec2a39477010a41d453a83d315013efe04c8e4f13b229d40318a0a9ec7026472781ed14152f2638391a890d736c45e34481831212022a7c3d31711120619a866b289221aa19ac4810a9e0cd47df818717923f047e58d991ec53f2e0c38fcb1f9b0ca44ed4fcba5961b9c19487070a9a1cec7e19275030e274c43f887d139a4a640a189d50ee227227e0cbc91f82061c5368a51071a3d8a7e0cbc90a9a061c38392cb1f861b9ca60811314d2465c1b68a61111e29444488a2d0282050c90c8a6297933f041948bc89f83061c4f54fbf8902153c19a8fbd030e0ca46264db5828636d27dec1871f4751245354ead97622e641d58b85071641b266cd44916513136a2489dc9793061c4e14335866a3c4a5e2cce519e21bbc2f18db11a0523de07e853525d90cd619a873b0eaa1b9c37688f7178a2f241948cba9793044c0a18329232e0db46788d0b12f225ec6358141243233ea5e2c6ed0dce49d459288cf119a2cfc5ab9299168e2bdc0628c4c91ef1cec3aa86ed24ea193433986e71bc6379c5d588f911ee2f245df90b9253217f45e28b8b1e7a3f5c143900d04d21a0219acf13066a3d1c0898cd9028643d46868d3f06e646bc1438c8e99b3512466c43358e761d542ee818f17562f245e58e7d294e20bc19a8b8b1d5a2daa2a7c1890a9e12040c28f95931227cc54d89d9153e295c9cb87cb10ee3d9451b454f8312153a30dc25304ae096430d4f3d8ca6197452ad16f0461153e4fd91c9276a41640c28f3c8903060c24081811e25) (q (ReplayFast.packedGroup 6 0x1ea4049806720ea445c7d28015047a21040708f1a80cf393c1e4841507be1e641f0806900ce03ec2e780151eba421412792fa81272a0c2558a6e80d7116c9cc9074802b393c7d28ac903a217549dd8fd6801b00540c380150306024c006806b09920264727811f02d240dc0f6830b1dfe060c0ed416983120ab208fc01501260034335806b8306052c0b49037023e40340f981d50132393c8f8806b1f4a078c5ed41f3830609b40f994bf02ee035c78d825713f907ce13694f7013207cc727426d876228e208fc169206e060c48d8fa50312047c0ea8f6c823f060ca7b811f0132393c0f181f3941a0a1c3ca41db83123db20eac189297e05dc18e411f8296378c6f394bf02ee2454695906d023e0e0423b416983120ad2049c015001a024c6f18de702d219ac0ea818900be225c81b8de31bce291c16e41d58cd605a426481770306052c6f18de703e6291c1ae906d03b607540aa8e9528e24bd20f9c66b02d240dc80682dd146a186c9e994491ac1076ea54811e82d30a746f18de702d2225a0eaca3506fa2dfa0b4c29d1bc6379c0098a471e36403436786b920fa168c841851308d609c42498a32823f1d1ca70411d865636ca049c015031205a481b800d002a05dc0c18093297e035c78d828329ee04748bf8337153104760bb94bf01ae3c6c141814b1bc6379c08f87470af21d641b181db06562a62049c169206e237c00680150306052c6f18de709a6024c08e81d52a2207cc2a6870b0e5a1cc42eb8629088615e41af844f0d6907568e584d311be05dc0c1814b1bc6379c0f9854d26261c2c39687310bae18a40ea8f1b20c611fca5c41d58bae052c6f18de703aa15e41a9874b0886403434a819b096e24b20eac573089e54c48c2411da06e060c19494f68127134c0b49037001a00540bb81830296378c6f3811d062e1d1c2bc81d5012607ce705833119b10476269800d002a05dc0c1814b1bc6379c08f87470af204740ea4169802a05dc0c481f3066607cc0068015031205a40a58de31bce0c1c13693c2856754145d1426d8312544426981770306052c62182bd02aa09b478d940d08fe30d4087426d89a611441e782f3056608cc05e8a5f04da0ce4a0283f4860f0624159814b1bc6379c52f837906a107ce006801503120acc0b491cb02ee060c0a581f30a9652fc2d1869901ae420c78d830720da0ca4a5b89c2860f08cc0e58de31bce2454806824f22ce3e943f287d10f3a00c49ab90751fae108417d8307060a35f20f9c1890566052c6f18de703e64f0c0a585731b4907ce0c482b30296378c6f381f306a315e41a89059049e0b3c7d241f380263c6c15982f30396060c1bc83350a9a1c2c3988b0904060ddc7eb8fa503e641d21bcc2b30466134c009826d1e360bcc0c18de31bce0ce488b83772102495c727820f08320c1c182907d0b3a11ec29543778bb20fac0aa43398566072c83a83391f4a07cc7eb8b0903f61f1219cc20104061f120f9c23300621f3489581f2866b0cac87941f3808e07cc0da426d85e6072c0038041025606f42048fd700b6081c10090811f4a493c3ec87cf006241d4173915b210905a6006801502d205dc18b826d066752fc18ec0d705063c6a18bc3ad20da10bc5c88b8507222ec2136c4d3001a00540bb81830296378c6f387470af209b40eac74703a909b60498a93216505a60bb81830296378c6f3811f0e8e15e40b494bf0fbe24541b192c503b749cc31d881708aa00648a941699bc6379c0a58177023e1d1c2bc84d302d207563b9924508fa14542d1416989a605dc08f83b10306378c08e411f87620eb48368b8106f20dea08ed2c501274c4c3068afe802b00540b98093002a003408e817514ce047c0ba8168823f05d40b8839d14ce41b48e581d525064a6c8bf85470bc641d4497837f023d075683691cb03a9047600a8175023a299a0b4ce93206e04ee33582ac823b00540b8811c812700540068175027605cc533817502e6024c1ce906d239604a40b4903703b61c2c8bf831109b22c240fd907d2102393c20c87851a41076e0b881d583aa0dfc57b8337191d07561958d42827700540b9893a81270ad409d9036802b0034049826d00290476194831c802b04740ea8015062e1834199917f25064a6c94285470bc641d43fb832903b50cce19a8333206e19ac38e43339bc6379c15191a902fe0ce419983770a8e291c39886bf21a60c1442e437781da41f41bb8ed28667304c1998b3e86ef116c7bf433997de0ccc57b4335980e05fc1968b24862f0474240817f06523d1a14fd2ab1e3509b60068093030a047208fcbc91a59047608e903704da063c0ea89f3023e0eb43b4860d18464a148d48e931789047e4f9811f1e36035c34688e70ed109b608e92cf030209b2139c24d223d09b6524831913b1047613d8de31bce04740c781d500263c6c00a8937024209b41398769153e299c306855528d64a1442e876284e704740c780152892323c364921a84db04740ea80131e36052c6f18de717161d0433586090d7240341389082823f28dc062876915161a34473401583aa0eb400a87472a6202fa08ec27b054e060460f8fbf023a09b449b92bf023e09cc1ca86fc84e72adc19c8bca84db27cc1ca838f1962462c30b411d94362fba049c11d001a26240499465206e3b4c0c28249053e5124136833501c6) (ReplayFast.packedGroup 6 0x49c207dd0371da641f417882331a724e3c48d90810daa03ec617809f1e350bc622d802d03b602ec2d385cb0f5e42043f0940903e6403214fc19100ce09be2f08265849e4e820c8c0671da600b4005840d001a16447d285d3032240dc74a81db20fa10dc840878303ca1f4c3ea910f0ffa45149ac8f1b2106037c102c6b72611076e01681d588b64abc05d41919da63e946f18de701320644119823d201a194c8b9908101f641f436781d483233b4c005806701323e942e9840d001a16446f18de700d6116c83e80eb0d9e10a421b843509aa42040ea900d03b6420c2f5819103d2191c6f18de700621f3489587e10bde08747eb826f03f644d49af906d060a45f20c8d0830c8e174c0c88ed3005a0f2478d849522ce15d43f281551012210c07c83e30dc621620edc6c326ce3c6c7eb81d310821f3401841d58496076a035c02d15120f82033c3d1001610347698e4f00ce40dc03582651a72246c34f81d5040a10f2132ced30016103403390371c9e01ac0168265053e42040f885cb057a1ecc8a280b11e36000c0508069201a1eb41268c2f0ffa4d6484142bd83e221343d4935900d2063484180451e3647a47eb429f9da6002c0339037081a393c0358265092e17840cc802d001a378c6f08de51bce1814363891b201a028405887b30f5e20243f081f30376169c324864b21060f841f185f10afa14bc95e8833106a20e42b2861f10ae04fc354815501f213b437087550ae6488486e84b911410996206802d07a241f421e845b01761ecc3d788090fc20f842d381f3201a246c102c639122d07ce0508d1d043a3f5c12b85f703f244d478d406b9da640dc0168fa51d2a078c01891810fa6000c3da40678016378c6f38067049e178403586cf0ce6485432791290eaa054c881871a80d7093c1e886350879019e7278ed3005a002c2068de31bce3e942e9809900ce41f4367806b046608f480681dba42a2112035c09901621ecc3e881e72639019e22d933880173b4c0339037001601ac83a9117124a00dc48e8fa51d2a4744840802b0f061f4c887914503e63c6c83e80df24a501ae0058067206e3b4c0ed8205006a01ac04ac2332889014e04f81d9008e014a035c0350d3e01ac83e86c70d6e4204841829f0f5e443c3f087f304ca3c6c02482bd01be025215ec1cb03ee21ac14942658bc2459c132900d052609340e581ac853f17ac01a802d228a3c6c02480df012a072c0fb8fd704be02c482f829280d700b403581f30f661ebc40487e1053e42042e5841307c10a7e359940921060a7680680a1037508160ed869f1da600b40058067206e00342c88de31bce3e9474a81e10fa61f3c88787ef228a07cc78d907d01be1b1c35b84d12102420c23f81e50526484c131900d03db43941a9906c83c33e940f0803083b73b4c0058067206e00342c881ed1236403416e820503b641f2102c0a1005a07cc07d87af21021f8407281bb210507b6769802d206e00342c88fa51d2a07b43e9910f228a3c6c0f98fd320f907ce03580ba83db00c43c181cb039a42047eb85d52409076e07484d882d307dc9b240e58be20814915400b8016039483e8e4f00ce40dc76981690d3e075636386b72102065484141699da6019c81b8e4f01ca41f40b48023001a1644267846903aa246c80682dd014202c43d787e10f6e06ec84184851e36010c12b80c683ab3b4c7278023206e3e9474a81e30ba642a43e9910f228a038c78d41979da6008c81b8fa51d2a078c2e99337017503960b48ed31c9e019c006818502e605fc0ea8197001741d488b85df252e0fac005815502963d740728fa4832f1a7c81b841508b6337c5d98b2d000a0c7c68d8ca9032e42040f88bc325b9065e31b8197181d07560b98185206e3b4c6f18de703aa41d488b94770bbe4a5c74a83eb0016522c0aa814b1e7a09446ef85b116de20bc90682c9000a19141a28c2883ab105422d8cdf18e60a1c68c416980ce40dc7698e4f001a16446f18de702d241f426c86c70d6e1a7c840908303e2484c806819520ea177c1f5948b02aa052c79e419583e2484c8068653082e172c9ac884b109e1f3c3d58783273a3e9478d824d22a905a67698de31bce238483a91170bbe3a541f58a192996522c79e825081cb0bc461682da8127024c254942480cf3b4c03380e50d921b3c04c908120fa4e6483a80fb882605a2072c0671da600342c880fb20fa01ac07240fb81d61362072c0e70125019e7698de31bce393c03386c90d9e0264840907d083203ec15182a902d241d488b92971f4a207400480e482d3116c08fc5cb267103ee72786cf20fa1b2484084190d72420c34f8de31bce29bc22d9075222e4a5c7d28ac90012484411980e5847a0d748064067801a1644033852d20f9019e769809900ce4204727800d092e345c20c80e50952116c53b9075222e177c1f58155002a15d460880e109220a6c41740e58832008c68c80b30d421ecc84187d110124b7483a91170bbe3e94417823311650266050809f053e4032033ce4f004600342c885d5182a4eec8068fd701420114033907d09b2133c07284691e3609a406387b90f624514119823d121622147d240678baa3054806800d00ce12a4252845b14ee41d488b8fa5002a08f4608829b1881019e72785d527763f5c0228c15201a02840ca8023001a02cc3d987af1012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40dc005845708ca41d4769802d02fa00d42f0806b04660b749c781ad210207dc7eb80a7210630bc78d809f016a0762053c06502fa178401a806b046606b40fb8fd70396002c769846520ea00b422b80a71e36027c072d357016b531405940a780d608cc0ca903680d705f4032803500163b4c2329075005a40dc22b80b521061adc07290810b96029c80680a1017201ac3d9840d0f3a05a47eb81d91e36037c242925309ae05ec5f240a780ca05f405a908301ca42042f0803500163b4c2329075005a40dc12680a7035a3c6c0fb9145058e3f5a05ac17d0bc2019401a800b1da6119483a802d08c240dc22b8de31bce078480686532812093484081ad0d46072c0fb8fd703c6097c1a9822f013a02d20f0c0a11e9202e20bec00b08ca41d481b8e9502fa1ecc3e881e082fb05f4841800b1d2a3b4c2329075005a019422b914501723c6c05080a7201905f60058e951f4a3b4c2329075005a40dc22b826302fa4202131c00b1d2a3e94769846520ea00b4032903708ae07843e687d32256443c8a280b91e36000c050900d104641b413181ff1fae07349aa41ff83fe50e20fcd10f016d07ce0d7806481cb10dc07241eda102065e769802b02fb46f43c1406da572019681b800b08ae393c0cb806d046605f483e8ed305ba194c032908103e210640dc91551e3506e6011809f12664e72032ce4f001640dc0cb806d046605f483e8ed300460b7422b81b91fae01140eb81ed21061acc6178f1b01de027c12e80b30f661ebc3ce87a90f6e06d49cd8065018e0c94250849f15421f2454d41ed80163b4c011845709161f643d880b3013a447a0dcc6530bc207e44d3417d8466002c22b846520ea3b4c16e80290ca605f484186b7185e3c6c021809f01661ecc3d788090f6e3f8484082bd0be23f5c12e80c708d21a5a0bec00b1da6119483a802908ae05f484088271fae01140eb848b0fb21f743d887ab0166019404e82290e821d5497d81311eb901b60cb8e4f206e002c22b827320fa3b4c01180bb0f66443c42687a90fe606e484081f108321a9c30e8297066e01b20dcc00b032e40dc72782731da6008c22b80bb0f661e743d787e1053a07b480681f30b520af47eb804503ae094c0dc42bd8d6617c4326887303f24364865869683db002c0cb90371c9e09cc769802308ae41f405d87af0fc20a7435987b7049a30bc78d80ef03da010c04f8fd72802075c12e8a21060a127c063429d9da640dc841829d210641f412692291e3603bcabd846b143909de0dc8253201909ce005845708ca41d4769802901761ecc3d7910f0f3a20243d487e10fe63f8484082771fae01140eb848b210609cc80681f304a616a40dc42779da6119483a84570bee07e425a840d07c2169c0f98917201909ce01186bd0be209dc78d804303da3f5c0eb825d036a019418f829083db17c42ed924703f2432c32041e3a06e0edc1e2805e832f393c81b800b08ae378c6f38fa5004e078c7698e95032e41d405d83cb08ca118c2ef87b30f5e443c83e87d10f3a1f843f98783263a42042d285a70ba2421433881ed2106193435985f10ea209cc80680a11a3a08747eb861b0336256c25e91851a52108c87742739bc630bc5488f1b25a63f5a0f6c6a5242640346f18de70d4a12241498f1b04c607b2132c02726ea22ca0cad22905b905f6351819481f710ac88b40e58d7a0392026c6b7105d00360be8a8280173b4c005840d001a41d42ef80fb085a00dc48e907d21020134938900d0142099481b86a7060e34e43f19083040a0a4c3f887ed109a1f8410e85a70b521862102c25704a63c6c7eb81f7268d0136006907501f62474840800b085a41f401b85df079610347698de31bce3e9410282331d2a08f40b6900d21064aac3508f1b009a3f5c13a844c809b06740268851219e1d043044205801a41d407d891d21021734769802b001610b483e80370bbe0f2c2068de7040a40dc0f286a70f0648443e987d52106443c3fe864d228a02c42cf86191e3602740508fd70bd201242b3900d03361a6c8679562840b1734769802b013202c40c8c7b30fa207a485440fb801a41d40c8803d040a40dc93882dd1da6002c0069075032200f4938900d0142393c1029037060e066401183cb081a03ec83e842b210202c43d987a9057a01a42e48041210a1ccc88840fb9c9e06440069075007a49a41029037060e3b4c005854503320f2c206849701f609cc427908108821a9c202861d22221ccc4eb4307839644fa139ce4f1da6003483a8191007a008c005840d04e61ecc3d4939b008a44fc0fc8fd684e702c404e80a104e64032102c00d20ea0644127882883233b4c7278023001a41d4005840d1f4a081481b8e9503c606447d290a90ba2421439982db0db64faa07dc02301f50c16011829fa28a52ac0c642059da6393c2ef840d040a3e947278233047a05b480690830ca64aac60a91731e361a7c8408ac90b9a17ac9ce930b0c31081676980991f4a008c05887b30fa21ea44599081040a3c6c8b289211fad08167d28ed303ce4e720c8c7d301f7443c3d580b100cf000c034400d80ce064401a80950016019c2068191053e3b4c81b80fb086e42042e5800d0b220bc480680a1060a3c6c06f8205210606ec3f2884d03de4d62182c0a1005a45143d987af0f3a1f840ec81bb1fae05a484142f1806a) (ReplayFast.packedGroup 6 0x160406c91a50aba156c9e643338df20e2c438855d18550c761be8d6485170a041458bea862f14bc9bd43078aba156c3fa8934860b08cc6b041018c8a040217bc5ad25f90b961e9857f05c90bd682782f1a08e116c76041d383a638ca172c3ff102501f61ba807c85bb16447d14097812e0c3a167c73706990af61c08dac852b0a544e7429d8632329a13bc277164d0a5e37d90b2852b0cc4535429386622eba13bc3311a2109ce2d79316846308c45364243871a090a136c7f3052108c611889ea84c72ea41c68cb88237046c92e425f86e22e3212cc6851691090e1c58b8484630e34528422d84fe272210ec417212d081e01381eb08324e2c4594205895229820f6c5d502da17c4ab5848681cb03940f641ff8c9a45c2006c00d153507e6780823d1de507860f08e0683e7027c13241ef828e15e20f6d0771c92105c83741e3a4421b7c85c41e19c6e08f471141cd84723b2a05ac653016906ee6c38db90486359a0dad48b0ea9068e73c8ec909ce3b420cbc6e723e5065691785aa83231774a30417d9f3e3b3411e900682f73e64800823d1d8d05a63378b0482cb05540a2818e80b301646ad4151838a070c2d69412802b005446e40598bee2fd402c8150809f08cc116404b8096013a032c0651889054602b863e823f17c434c86950b2a195c5b8913881d70b9c83d40e581ca41c420c8e4681cb104c20a8e4a817702e47c782d11e6902e616782e51ea502de1ea865b065a2ca2059c73d0baa1952053c759122a295204cca0d04da29a2036c5db226d01aea65823080cb019478082531df9019612b89928083146c2b7876e80531f842f7401594ca096412b8f18801710341fb400180020054020826f049e178472786352102002c0e581df035a3f5c00393628017000400a8041049e18d4840826f1c9e002c22b8ed30132008c0148fd7008a0194232907d083202cca55806880cb002c22b80010082093c137863500da4202020c01500023d547d280150002002c22b80411c9e02dc8068ed3005608f403287b30fa242a401885cd20ea4204103843121b101067d280010016115c02e80411fae029c8068ed3047a01943d987af0f3a21040358f1a814f00540008de31bce067412592ab223e463c78d8ed3003a02ac05385d50be2485a05bc0150c9a00046f18de7049602d64228741045501067d2805d002a193400086b9001617f424386950892010496d81c923960b9c17282cf210a3d7489690588083000400a85fd090e1ae400591e9095a3b4c78d8d75014d00a602e85fd03ea071c883804120ea4ffc7f0802920b901ae022801320da099c17b81b4802b00040058457210600541378e4f00d6420405b8fd703be3b4c04c802301723c6c95590d3016a4da205cc02301c902de035908100020054137824f0016115c0fa910700db3b4c83a93ff0132047a035c001234e00560008fa5002a01ac78d92ab268901ae7d2806b210201b47eb81d321060004005845726ae1f643d88ed3013200ac059406d9f4a00549a2806b002a3e94036908300024aac78d918f1da6029c0fd8c210c02125405b907d08d6068c0738a06816f1b3c07582b0814f420400584571c9e2b240dc841927fe119483e406b802a3e949a2800b00023e9400a806b1fae420c22b92ab1e363b4c04c802b01661ecc3ce89f126ad01ae2ea86c92776559c030806b2689027602180c680d745a42fb81fd0336175432988512682356c8c282a4802b3e940058457002a42042e6809d201a01ac7eb81d31da6019497f91ee80d701ac727806d000207ec0f4830a80d7002c22b88b300d61f4a04ecfa5002a01b47d290810b9a002c22b911f1da602740158191017100567d290830002002c22b8015201a191c05390d31da602645c78064814f0004841800b08ae459478d91670fce01ae887806a802b00047d2806d002a059410389f1061500560058fa500da0004364865325563c6c0ce85d52106379c72780271da645143d9879d014e074400a8fd72ace21442fb806102a2447a053c30b26ae3daa036d0830002002c22b823304963b4c80680990c8e01943d987af0fa21f8410e916721a63c6c8b290810b9a07a48f7406b9da60196015914a8003002c22b8de31bce40dc032806b20fa01b405380350bc202ec84086a7016e08cc0d681cb03ee3f5c000907508c60b746178f1b03b2097489587ed052a0edc1a98844800317b435385cb08261864424884b2256201c0ec83e11e3600046178276816f40dc035907d0176420435380a700da019400584571da605a48068205014202dc88787f303de0a4a0b4c5e1006a093461781ad1e3607dc4e240bb83e6029e74a8fa5206e029c840800b08ae065a053cfa51d2a40dc005806500da05a47eb81cd08ae029c8068ed3005602ec3d987af0fa21f8485485a71a39029e0368065206e002c22b8ed3005602ec3d987d10f3a029c78d81691fae07340ae41698be20e6a053c19d1bc6379c024935103fe256c7eb8747039a00c483a83cb006e45043e0406d80ca01b4119898b1d2901b681b90830016115c036900d1da6028405381ba80db01b41788064814f07e43f3406da06e002c22b8fa503da3e94035907d206e420c35280a71e3601b44028fd6814f01ac83e903721061a940058457014e3f5c0e6825f1da600ac17a80ba814f07fc032406b80ca)) (q (ReplayFast.packedGroup 6 0xad40bf817113c60714297857b0b2e20d430f86e1029e03e415a817f235a532c50a430f856a05c40bf81c50a5e15ec509931f13c50ad60e2852f0af60ad418d8ad5263e2a9c0b989c6856b07142bd81cf00be0c3c15a91ad04a50ad60e782b500be0ca456b430f82e60c6c4e342b5856a2f641ce814b0e82497a15ac1c5039e017c15a830f085e4f7418d8adf0d0a2b4a217c1c50a5e15ec2cb883910ae073c02f8aa716ee03f4198885916fa1b84385923922ae2dec251867b280e1ab2187c2b5039e017c12981c50a5e15ec2cb8835102a20cc0e7805f0b224f740ac886d13460c6c56d8adf15ba11b448042b5838a16440e7818f0a5e15ec2cb88350c3e0ad4187815906362b6c56e840ba5020ba4307431b839e21a2187c1c50a5e15ec5b98aa701fa4a04275873916e90ad60e2852f0af6165c41981cf00be0824129c329154d08269ee886d0cea54620e7c4e5076230da0e2d401039e071494f805e839f05fc51041c586522b8a0dbc3cb0f16177c504416b82d63c6a0d5c1ab217e2f4a085c10b115e042c0c0805e82170214194817f15c1040e65d94891755020e389812127ee16342a484dd02060e7c188855910ba06f404140899cc607447f240778216060403b817f011219ac15a410b8112060403b817f055901de085807702424532044c7150b7216dc090854909ba06dc4bf81c506220c3c04491f7039e3a041a7894a8113048426e8549038a1cd42c4858d1afe244c18581cf041218a4312862b01124e8c26b831b1be9071638a917d037e3524489830a80ef01dc2de85bb021244420dbc54909ba048438a85e9021619ac338840b0a4a246c0df81c5061e1d4c0db924323ee291427c41b7839608cc179856b1ae6372c6db8da10142094c0db833b225a0552205c67104a2102c0e2c6710cd6049c38a81210a9213745ea9149038a490c2b48755085e4ec2205c10b0ea2102c2b594de8817152426e81210e6a1d6438a85bd0b76490c295857909f2102c05587c28343068472f410b8242042a276cba5000a33d2269c2371ce6139c75244b5848a08fc79f84e71fd912b6140867d042e3d941c59178890b091c11f8c4888ff08fc7f5410b8a92042a23bc1270561042e08594d887df0fbc419444da82e2d72093c185024d0ffe14286ae87eb2f84a8f43c5968e031457b43af879647740304391812629d43a18a9a864718a4a2640b981720b841668f3285331c248df425984b22be210cc56f0ad247dc91041278312049a0bcc3910959049e093847702f21c444fd80850cd605d40c08f9502ea42d441991a5043227a44f289f51eca27e210cd0b5106603642bd84b509a650fa0bcc1750302049c23b878b043219ac1d783c5053205e419180850dde0f6c3ed839282f327640bc8a48864705d485a8833234a0c8c4f4847f13cd0c8e85a883301b215ec29783ff096a0fd4a1f421982ea049c23b878b04aa19c433591c906da1b8437386ef276a021410c8a57090a292210cc78b10b203e438d41798646282a093c18908ee462c3388f57024e05d4335852d13e627e44f289ef13ea279c2458218824f1d040bc814b220211dc7ab8085231619c43c5852d23e2238c33586e10dce049c85c836d093e11342768c390f36292c33e8a2889db208441990b511ee2a02226c44d153d05e60c4852d02f213b2296c74108ee1e2c9678397029636920bcc4771eae462c338866b0302272c4ec89df02f2122c2794477831211da240d44714b111de0ba8481153a12044fb848108ee27ec2968aa50cd6152a043c6330426181c043454b947618b4550452d83022772240c76b0302001419884808a4b15243ed9325218a452223bc1750a4a11dc4f3452588ee05d44fb832508ee13b60c0848182ea270a23bc48108ee062454e448188ee06240ab848088ef0014526818102ae001427692c30ce219ac23b8a5a89db00144ee84c71549049e1e2824b024d0cbe2ad832e89a70fd48d68a5887eb468c1f383f489a3505c55044b7872e09e225ac1812ad91136543860f14f5110e2c38f59272d0e4e3fc91cd06a90d7e3148c0280f701eca2842c188864504010835f058238c21c8c39313ca0e4422644ad949e27e41c78a3c810713744658549004229cc041810b24dd127e38485511c510e4e1c9844c893340a41a08ff6891715f42bd8a948913198c85c91d3117112163378a9b13e6227c44e8a81146e050c08c816924324a64545447793ba2a1455089f708ee28ea240d0f513e511fe90f89f888ef15f4254885e838b00ec94b41c3838a070c2dc9146889b28a41ca89e6886f120c3d04435857e4802218c53b022633f498a43e38f42038c1f1442f8c4e1cba214d5170b2d0ffe525931f15450fde3fd814e87eb2f8451543ef97c22baa1f1c5bb0b821a544d743e18aaa37fc901413d8dc203e4332813c87bf0f7c2518cda87bf2d242558b2e86ef0f7c254837687bf2d042518b3a832b1de40ca40b7839602da19ac3b106690f2629891ea85cb12641724297a58a0a5a0f7c4e303dd02e616f80b88047008c8a243b78256549205fc8e3017d0e6e39e887a80ab04a402a439983be2a3208ac78702290dee384920a86f315f42cc419383be064a1bbc49b16910d361c0834c82031de439d810086730e0419c435da38e487a1a8cbb1000a3452121c37504850d361dd83398ffe) (ReplayFast.packedGroup 6 0xd6c4b1825512d6170c2de86951252036c33e900881b706740cf835b12c625ac2e1819b0b7a1a54494867d20d2099c7ea40d3824e017c0ce8199033e0da41a280d18ea61fe2038c67100bd01862d69320803f003c0ce92d0803b091c7bd4017801e06442a685f2801f018400b800f0cd20614069400f802e06140078061086d003e2d9800f002e049c88d805f0efa09541de8e94802f018400f801d0dee005a030c01d02ea05cc448401fa892005a00ec32b002f018403883cb002e26e40c485331305005e03080710796241c46b80170652260a00bc07111c625a400785c5003e007400b812700be4e5406889c113f6036c4a882cb2699034603880610796241c46b853b11c625a439b817511fa0e341f38583106621d42cd875d092e19d44d7406181a201840c581c9029a12ec08b414d831603440a684368393072447180d1029a01c40e788fd11da23d447488ff0fd623e20e7c18b029a22a40e488e3039e25dc4ab936f12f5073e0c580d1039e227c4718071058a0cac4b441cf892e045a0e4c18b01a2053412980d3824e17042d980d30ce5062e0c283af11c603440a68071030e05fc12f85410916165c419818b12d20014474418ba34a01c40c588fd11da4fb447f418b80e200141f389c081a305340688071114a05d41958890829b07240c5873b00c2162c1e784df11c64ef42bc813f05921de40e780db04be0ebc2458071029a23f447688fb11d214e41b8828705b505360388005137a25a44c183650299073e16487790e7601842c584df079e15e409f93bd11c6072412f8061079e0f3444080db039e045c2418497092a0c2c33a88331072036442b91bb1112223403884df079a510c45288a110fe48941b78892861701c499892bd13610b2639d80712a061d5212fc0710f3d072603895032595062e038879081a701841e783cd061501c6069807107c6034c471817307960f6c1c780610b16171400f8777232e0b241d293b31a0e1c6a07fc737194501c603084af04be062c0e4807101a6036c4c880bd0d3a03441d7838f12f623b44b883950da2129498780fe871f0614069425f80e2034c34e8185130d062e03880d304be233c0c5897a84bf0724038806101a6036c34e80d1097e162c1e583af04be4ecc483818b075a251c4b893ad094a421c1c788ec84bf034c0388185117d072603880d311e606144b7407181a62fe433a869d01a223cc1e58071131e23bc4ca842f27ba2304483898c80e3034c34e846d00e205fc46c407188da0ec406980db06fe01c412f8bf90cea1a7406883af0391097e1d8846d00c2034c06d837f00e214dc5fc86750d3a03442c586d1094a246497788ab0e024ecc47241c987962314478890727ba2a52038c58500c2034c06d8bf90cea1a7406884bf0b160f2c00f801d0b76005c46788f92766241c1d78525129e097c0e483ad135a266c08c876109b60f4c29888751fb2421c28681b3082201c4728446d81a6036c4c880bd17f219d434e80d10a7e11b41bf84b111f203fc3e588770eba149639b88e312c112c606980db06fe2fe433a869d01a210bc1d788f10da2165c41991a50eba1cdc47188e888db034c06d8991017a1a7406889bb11fe0ebc1be80ff1342036436884a5249510be29d83810b06467c43a875d0cea26bc60b8497017a14f42cd42db86ca29fa069c0d305b621fa1f0c4131ca90b6e16d832911210c2e08b84830d6e125216dc8e30f160f2c1ed812701a6003c2e2801f0b66341c164911b05b5034e0b8818111c601842c593b3079e17041e6801d0b76005c0698117074a12548cb86b70d29097e4a787011375094e03084370962045a0e7c0db11be049c02f8281114107160e28b8318c20e0462b41c5838a0df49bb41c597420dfc5cc410b86e6097a02fc1cf038a094c02f87412a620c2c57489c7017e05cc5538159000a042c573430b80be1d04a9881cf038a05c40bf89e3144e00140ac80bf144a042e3bb927517ba47c202fc253039e07141858883144e271c50a817113c6050c0c0800500be28943bb831b07c2042c1b28a230af60534508430b82fe11b412981cf038a2ba4217810b06360c2a217c1cf04a62ba439d8ad7115a11b40e2857b0a5e42d441980d9142e2b544fd805f000a0dcc57387770eaa10bc6ff941114fd11b6129817f02e62a9a217c36515ad0c6e377923485b318ac92c42c3825e063a129c869030a05d4129812f076222bc0c281cf144a289c37791c884a7071400289e2839f094c18d89e304a607140028a2504a60c6c0e7810b038a16442a3920d19361bbc4ae8105031e1c443c58f5705860b62129c42f0636094c0bf8aa686170014573425384a6073c08581c5000a10bc906817f15cd094e0e2818500be094c002846d02b20ca40e7810b021a0424573805f039e042c18a832715aa0c2c27cc6ef07b6455c94b446d830a017c12981c5000a073c0858109085e2b9c56b854706ca257415082b90dde1fe2217c18510d1094e0c2805f039e042c0848253063705cc18d8171138d0c6e0ba8868861f0f6c0a2858f09ba0d243a087871e3d0ad629c92a8839f073c02f81c50a5e15ec2cb8833056a05fc187831b085e00149ee91ad10da19d451280bd182e05fc38591ed0aaa1cbc8fd8a15017a305c0e2859102b20a9448585d50b8e368c9d4442f856a05c40bf89e28637))) (q (q (ReplayFast.packedGroup 6 0x24c006853309de1e5c0ab8bd106f6326c19c83bb093e335c85a8833172e317a24fcc9b235a01c4245437b9936024c19c83bb04fe321c2bd91ad02fe2962049c17f154500360c1800d01260cac0bf8aa08127505c688400d8aaa02ec0068093093e308c09086e700e20dec1b5836919790dee6f18de706f60d6a24fca4b062a50da049c4ef001a024c24f8c2309b30c54525449f89de0034049849f026a337224fc17109de003464d848b093e2f048d68cce893f00340b886e109de024c64d848b093e335c5cf852f0c1e332498f8a4b22fe0c9c5ff449f801a13bc049813586ca0002049cc9b0916344c65e8171235a2eb2006d437001a0dac000400da3e21b9c27780bb0aaa01c41a5817f001a122404984d91be6041c7b0813506f512268f886e70176127c1a542338f121222020c2330081135611989aa861f08cc187405f89aa017a160c2c100bd17b67b8805e824f049c02f41ed846607b20f1c1e300bd02d611980b48bd708cc9c645e38466473a026c233009912f625e805e82d305a402f45d78466447a2e8c23312150d661198358845708cc11545cf846625722e4c2331849171e11992288b8b08cc99d45c384664ab22e0c23322e516f6119882e82db08cc0b645bb846622da2dbc233232116d6119918e8b6708cc44b45b1846618222d7c233267916a611988448b4f08cc2d845a5846616d21f1c3e300bd167e119938e8b3308cc7e84593846630ba2c2c23325f5160611992148aeb08cc5b1456f846642b22b4c233220d15961199102836308cc0d845598466437a2a4c66300bd093e127805e834f069c02f45438466446a126c24d00bd092e125805e844b089402f4227844e017a0d6c23303590ab611982ac855f08cc15742b184660ac2114c23304510a8e151805e845f08cc11744f78cde017a128c25100bd0a6e14d805e8447088c02f4489986a150c90686ef07b626942a4875500761cfc2329297091213da2a5c12924850d2e1a5805e8a93177c37993d881ab1bbc1ed85df01a9150629e84ef030e1502221c737088511b6236892a8a8329a40c18fcc8a7b0624277453786d24032277d41b09dd13c611988451fd113be685832916ae05fc54d4041a3e21774417804124290e062788b0309dd02660bf877719361e243c585330a6e02142aa91ed193605fc55183810672532c0ac80f910b21b848e182a50132455c31483cf072213641a58653215e3a3402f409981320eec1938825183114de3c594368a6705c40bf89f48a630f3c296c4b10e5d14961b38dae85af137c16b8f3f047e39d2286c2d71ce5139e093805f0a1a091c0d182451b06139a286c12700be068c0dd84e79d02244405a44df89be3ac411b8e9e89bf091411f8fe689a7134c25ac4b5048a08dc70144d389be091411f84d289bf287c11b81311ce5134e0988f3e896b381411f8e348347049c99d415b933e056c9f981a304723d0c273900282b712d4269815a805344ac01442198cb20d12007c00f0431021e007808689ab003ca464489801e1222160c00f0581078e00781e28167003c0594195801e065225ec00f1cb105a600781688977003c3104115801e0452258c00f23a512be007893c8943003c25e4141801e0502243c00f23f1120e007916c88db003c93f4123801e048a21bc00f22ed10be00789028823003c8db407f801e01fa1fbc00f17cd0f8e007947287ab003ca024125801e04921e7c00f0c610f36007921681e7003c07943cb801e4a621dfc00f24410ebe00791848753003c5ef41c1801e07021d1c00f22210e3e00790ce86df003c86d435b801e42ea1a5c00f21710d1600785c68043003c010425984b22d7a177c2ef1f010c4e0938e9500bd0c2e2938517246503ae18580eb1f390c2e16f82e31f6d0b6e20686408597090ca528bb085930b8c16f8faa85671b946728cfb0942342a133c3d50cb6302a12fc5550e5d094e4af82e903fb25cc0b041c98bfa121a0cdc939056500362c584d5001a37d20c9cf7d048e3aaa068c417032501660fe805880df362c6c68578801b003403780d109462a02068c06f14f902ee06881c904a6072406881170336251412f89810176099c4ba8c9b063222ea133c95504ce050c0ab8945057606640cf82cb05b60b244c283a90e6e3e441a582e707ed0b6e4a2895502ae0aec0ce8199033e0b241d482df23bd0b2e07c895504ce055c0cc819f05920ea43b242c982ae46c20cdc0d10392066c08b895483370724068825301760724068825f130247b445d819b033e055c0a1826728be0b2490486e10dde4fc44ba42c9a6f2404a133c36d071a465c4c2425f8392034405d800504a723ac0b9888e839f19ac02f41c983920d940cc819f0ff21d4c7a090208393045c195832912ce22d48f683151285053610b8367201902ee0a680ba83231c4c0cd819f074604a4189414d830e060c0a6832910f9062e3a39530829b034405d8187111d036e1b28dae817703444bc831501b6253205cc0b90175036e1958329136e47b446640d3833a0664a328e8100bd03460698199033e03441df80db05be0b347cb40d1824e017c0ce8199046a06640cf80d0822f1d04a9840db8332067c7a08fa481a7034c3c7812700be06740cf80db06d20d1206dc19d033e0d6c0c2888a81a7034c06d82cd024e017c0ce8199033e3a1206dc19d033e) (ReplayFast.packedGroup 6 0x4c430c805b024e1614a4581b103fa137c0fa850d024e07f4098805b0c321614a4581b1048a0b5a0fec1f50262186402d81270b0a522c0d88ea11ff20b4432b41f58262186402d81270b0a522c0d881f503fa195411b82d11cf107f60fa81310c32016c0938585291606c416b8eb28363049c2b284b7036107d609381310c32016c2c2948b047e08e481b83c104f215944ce405b824e04c402d8131024e18642e1926902b62fc20bccb4f156a00145a9416184a6257c0fe816104720b44813416d82f608fc11d413182da19641de817503020f0c0938255067205e4327864d090a1d54331826f0b0a15940fa83091d5e3b5c1c3833f0cb62c6c70781311cf5198e7bc81268cb70cfca434179878605e409344858cb6049a0b6c127078605b43aa873f02f33de409385e103460a9ca19416d877a0ce432c816d034609ec242416d824e0ef41e18659030a05d40b685651ef105b62ee816d124608fc7bc858503ea0c240bc8f4505a23fea32dc1a31ef119661e180008caf3d0c11c8f4a8c6726cc11c8245200511fe319847e8cab137c761416184a605841688ec48c9726cc11b8ea48c433aa43108ecc8c93082c3198eb4847705ec751823b1d1119166b880b48c7f364c6ca85788483358c1208d588c6f00242eb41cda00a073481741939e6e064c11f823b1d2118d679d82811fee299c53486370c6a294419c8fdf073a29b43cb8a41061e0f6496080848c6f3cec1408ff714d227ac533818f000a29ac3bb8c9b14da25f4042463585023cec1b48fe8850309fc1408a688c67091411b8ea28b2b0f0c30c44e39fe650ba0fcc5950b79012628e851909c601220d6c1f90c6905f62f08039035900760be801d047e18ca31ace6b1cce08ec737463384763a3a318c6cf0c31188611b8eba890b121409345b78b6a16dc8b78228803b0074754404f8ca6013a306c5d7001249c22b7c1cf0cce15ba24dc49b24790ece1d9903a8c0318043aa454b8f0e4a6c2a5860c8b7f15543c38115224a16fc243461d8eb20ce22b7c56f1d2913c613f8367042e13c230dc77f0e7637fc3aa433d8cea0cf227fc44709360df406284ff02be140c2848472871315f41c442a181760a82296c0bb0a59005e3c48016836f06dc1ed4575a27e186212ec6a52425014e12e8052832306442ba4219833a086205fc117017d013e02781268c333a04128419f833e1b6c1a24617871e15e2208c0bb0822199c36d86868c1f1cec3bc8dff24e61c1c359872883db1ae40f641e389ee078a306c6e7090d06ae06286850355152e345854a8c1315343aa91990c031cf424340d58f1a13240c381830cd216441948c4d13a2274c06a9477010a0f4c83a836b039d17ce5478c5513ed17be1d6925a8b071b34740405b8b5e3a02024c05b0041007e024801e8adf15bc0aa454b880e189492c42218c8e028c11042198be2086223ec1210e1615546d44455997e32ec0028b9884cf11f422a40b7816e099a29ec29506562772299c5c701dd13fe06c88330f8e206ca2784ff21ad070e17d81c28a633ebc20b8e2a8a57021452f83d314c113462c7854a87172944536838b145912b664c8dec893f4dd48544481a70636fa23dca6908db299c2518a62889b13bc9188cf2860f050c1b98abf0ffe0c1c4314397817a12b21bdc53b0e0503de07b8020868f023489e43398e8209e215dcd71048a3722150c50f09c214c212cc6c90d9a1caa105d02b1d8e08e480042098416082455c420b84b22d7c1058a4b05422c9c09392c304aa2c5c57c836d06d20aec1a342a186f60ec4105825916be1cec0ab88d106562d7493a8777232e0c6c3838b510a5e0e9457c91f10bba1b9c1e58b49018a55940ac8376841709645af89fb164e0a8458b839716ba0ce42778af90eee49d40a1873b11a20c9c566917f166a082c5a486910d1e0f761d78754872f00141bdc4ef0673061c4ed42a184b22d7c8868be909de00145ae425985422c9c12c84d8857315b423d93cb0a550a8615082b916ba0964a0c42b98f162c5c093836915f216a499f42a1824e23440a582a105721e2c8f881970dda50cc2e8865325e20dbc1cb8c8285730ec422642a182ea2ae40ac853c84b315043ab800d04b2026455c42598eae0034104c17313b5026604c82a1057208241948d050662056407e8d1119e6216494086e1065a339c8ab8c0884130ae41508099001a2c9c4ed8b5102b22d0408390b510662d7c9ee9281166a082412c42b98542026400682b9164e00140ac8b5d241a043427c832715990ae61508099065200140ac8d11241a043427c832d18110a8604c800d0672003404c837b02ae2f4405d82a1065214ec089919f0b06344c5349251235a0f9c43a8d110afa20cc3ae920d0dde33cc2cd8675020a04348d0849708da1b92150c00d01320dec0ab80bb164e2d7c4ed8365235a0b1419582a10afa125c5ae82b9168248343858853021a4dac1ef8527024a03341ee437b86720dec5af936f16a10dee1948d1326de341219cccbd06522c5a04cc09906720614551808526de296219cc099001a1c440c289db154612045504099801a026438883b1030a134204cc185000a276c0428aa101fa21643c5926c801b0604a1b81830019024e382870906950036049800d02fe0d9452c400d801a1e5c04c84ee812700343cb84ef0126026604c84d88127)) (q (ReplayFast.packedGroup 6 0x223c334932d095e2984531886114bd005e15380170502021409d805504090a9e1408085241a04ea140c281002e299c85a883314da223c0b889eb000a29ac2df82aa802f0b744478017010a08cc00b8085111e21e200bc183002d06ae1ca81aa827729ac09d8236852b19341d74281802e0a5211bc33102e908c6535813b82e2060c4f5800514cd005e272888f02ea0a04528813b02ee06043c489eb046229b489183e71482208407e832d046e005c50186e10dce45fc1e783810cc214aa09dc28114a205d40c7813b14d20a9c1c2831914810a9e533857b02ea14d453685971b4e20ca09dc18f028a299c0ba8787232a1b8494d813b0add0a060ba8535050205dc0c087890f9227ac53680fd06320a9c5208821046e1b1c155ca6917c228b2153c741029616243c487c90eaa1b849768a6100e20be423094cb1ae2378c2c282470c7d0a060ba80fd0a6a299c0c7910514da0c645208bd9073a0ce451685c705550156447920d193621e418d80f9031e29a4536858f00aa29445168397054d08165338281010a04240c7805514a20814516428181f2299c29788590dc228b41028a51055647c43bb8a6c840b08140e78a68840b03e4102808510b242d43708833234a3d9491a8a6c840b0c6c5368f6510ea47541c4807114c1015653381750a7603e43a0910514da0a040e78a2d14d20aac04284dd0a8e01540388a4114c2081440542ab839e29a433e84e50af6216485a86e1106620d441c8071234a187c42b820507b213ac3568a410a560a148ab8a02850344145368a6702ea14ec07c830f010a15ec42c90b50dc220d441c91f10c3e215c3c384eb14d20f4451682810cfa1ab424b846d23b60812153ca2d14ce05d429d8a6d111e29441c58737054e165c1ae8833106e29048d287bf25923d943ae8ffd0a1629a433a8a630266152c8c68f0e854f28b4528821714ce15f42bd8a61010a19a426e85b70c6909fe319864a84df0da41b5845480ef01dc37a42538b2203547d1424189da33c211dcfb9048e3b9211bc70b0a9a1cc20efcfbb1ede077c716421586a2343a0fec1af0e61060696580bb0f0215340c092750dce0a641a541818f0215343838fc3259602ec0c092750dce16f414c835a83eb07d40dd8245048e360a0dbc447018a12749204191903611e20c0c54d0176183a0bac17513be06040db877b031e05060ba89df036e1de40c081411e7627244e78209051a1cec2c6814503fa0d9c4e681911fbe0e844e58cc30b6107f60c089cf028a05d44ef81b70ef2050479d89c904120a3439d858d1b7216c47f48fdf042e27320dbc181139e05041b5817513be21f44e4827f036e02fc0b784f1139906de79d9036830305d44ef81410efa4b0c4e489cd042e06044ee92750b3214da0c0c17524ee277a0bac175138621f40c089cf03fa00144ee81b7010a15ec8d689cd02b2013a0fec181139e06244ec418182ea270c0a081fd139a06044ec80d504120a34292418182ea06020fec175138607f44ee8005189907f60a5874102ea05041b5818113b2162406a87890f92378c17c858082eb27240fe89cd042a0ce40ba89cf0476163c0a0837f04fe094c2d985b5041214646f58dbd0d821b4c2468de90d0a275210ac1fd139a05d44e7823b028221f41b6839d1396272413f8253064208244ee88790cd20214245852f06d629fa0fec23b03fa05d44e741fd82820dd41b38215010a15ec29781fc842b21f412089dd10f2082410a8236848305041b383331391050609389cf028208de18a89ca8283073c120870b024e273c0a089df13920dfc10494f7042a19f44e1879b10aa08dc4ec854d0f121f246cf873084a708544e59469046d050609389cf039e53dc12981cf041221f40a0854909ee0ea2129c7770483049c29e41418282276434f80710b56274c99a86750d5a216c8ea9329257a14e4042831b13b9050639d887d0b2205dc965877b138601c42a484f713a60ea4a24881113ba4c4c3738497139205044ea94c7088e1dc49208143023227341cf89ca842b085411dc17713b1085634f89c929ee0dfc33e82370fd246947b289cd073a2f6410a8338846f20cc1d890b50712107404289d313a2214c29e422d82e227a20fec22d14fd06c60b889f6834719a4027413d8e1604842aa857b0a5e42d441a861f20c204f427541818b220ec40c7416d81da3cea024c5710ada02bc02440ad815a04de9e884dd00e249a2056c57102aa066427085190a1e00e409b843f10ca176c2a184bc804b00940568d67046e358a056c23f047236e2043c16d1eee091c11d405b8b2a3de2027c12700b6013c1e1808728ea47c42d44087809e0ef402783c3024e016c2d4814b010e4ba4a654087809e0f0c155805b0312049c2d485d7054e06049c4800102ea1ae40a585b525561b3c24881a30ca617040ce8435010e137443c81550bae16a40ce84d523e2121c05a90ed0e664f3c6ab8d4516da17cc50289fd0df2282c7b98a06810f049c02d85a9030255bc2eb404f80b6067409380871236013c008800907461614a1d85a8810f049c74a812700b6194c0d894330baa177438b85a7122604c40a98181030a06743a783c1015a08bc33c80f503fa084c3038087186107f627382e305ce3a1a0fac241037502b60048019015a1d1408741b18f1e0c4a098d48b299605542b885c880b7) (q (ReplayFast.packedGroup 6 0xc2e38c832b05b10c26002817f066e2aba16cc2d905f705fc53c42d9809243ca158c04919ca0ac40bf8a74857741f4769845b20e90ac61948b32855f00140bf833716650a660248f3a852b0124670829506522cba14ac17f14e1005e0248016850701245354281a41a0f6c01d86ef0e16106c1a884f90c520d6a13cc2872529095636286c704a909be8178e3b082a40b212fc19f06dd095683a8e4f082a41f20c7c049031d03de1c780f684a702ec30d423580920aba107c777032907e602491b0838301244ff8bf702fe0ca456140418eee01020dac36b0699068e0d183d883530aec6f141a38c1a1d4c4df4195a4ea1cec3aa85dd0dce02ec1e5418981761cec3aa92750aaa0a6414a41858176004400492f50745051e26780e3092904ae1df8754824f0e94024c1850091021e6498bcf018a34da024c08700920d641e1812b024d013e02781951bcd01260c48048809f006c05a81951bc501260a38049009e049c0a5815525861d040d191f10cda19841f083bd223a03d497386db033e0c8437a9415021a13d40e0882d23b20ac40fc84d70a3e0b620a3c1470092021c3c58127009e198400d819d23e20d7c28785110169051e0248127028e1e2c8f883e12995051e0d18476825702e41f087f8810f01240a581270b5e0552024c1270b52012433181270092025401c81b50aca1c6a024c127009216a42ca40498786049c02783570b5e19843a9846f045e0582023d01b047e3b9200dc01b02fe04ac00d8753030e012402380710b061e5c30c86610176039c0a387f906aa05cc0d483cf010e052c15f85ee810f0eac04381c50596090c1b98329157906a6095804900e2160c1578618828f051c00d8071003a19840c380490256011c2c18797017619b4258874f0ea605cc12f872f06aa1fe42a380f524764bd4010803b23ba06a49c88278835318640e481930ff20e4c17d808717a21a840cbc0ed1d19051e024812b00e2160c30c820f055d04ae7bc807080371864334801a81470f6c9ec879680b70c2400b401b8036012602d8070808f011c12a83bd008e1df411a8070808f186402381730351011e33480711e76011c0bf8297232e1ddc1d281972996052c78140478352028c140866900e20abc2c680bb01ce03843368047000e06f409583c7041e0124a414047808e051c0a9814b06aa442405c40478352038413780a301da061c0b980711d1a039c14082530cd20abc0e587130b1a02ec22b8155050615b4231844906e21034185843d0c2645a4023437185660ca419583df16b10a0e39d858d03de119c01d802084df052487440a38502094c3348071055e072c0d4873b0176144c0b9818701ce03b407083b704de054c87480a284df061c0aa83a32aaa40641f8855681473a34287858d0176115c0a983d50f82155c206843d22d207b4023d4d7032609bc0d681e1037211ac7508e970146011a140c66900e20abc0d4873b01761ddc24186610eaa1c941d781bf1179094e0bf81a98cd2006a03bc5ad0b7201da0cacf790bae02ac2d485b50e8218fc1238d730c89035e76e823f2029025e0c48253012e035400b4097839e13240bb80bf02021ae404b8a5f145e13c45294097a952065439d92cb017e199c32f81cf0992060c0ba81770cd21ae435b8689082216641f085a328ee035c0cf85150a2e186406994cf0352025c072836b05060dc20cac6690d8e1acc0278c35010a0354140888f03290c36092830c84a71e4c1294275866e05d20d4c38b0351086e0c18208813b11ac04e41d786764422052c41508b6086c9ce4047808e09d4052415d83ae011c01380690f4a1e9c89587cf02b90f9e194820887430e8428e851b0b7630ca1f0c58507b31d4c74a428b9f0a0b54811428981760d1213ec289051631b413e8c0885af0b5c04241f983f2505434c43c1881a0faa1d8c09f073b00ac24f42ab8b52021a119d02f187640ca0fac515251905b60b68789073a1534329823303ea1bb415541f582da194c3e4839d04661bb4a1984610c1a06242c485a9278a3cec0fa423382da1e241ce80bb046616243aa855903064bd4098416d8f920e740c4816d0f1226fa1cec54d01761e4c30486e7224a121a173c1f501690b261648f9905ce41aa1afc35f075d0e5e1228ee6872b32dc5d38b2110be319a065c0cb1ca6421c20b908a8197032c72884192111032e20a83e08193032400180ca87171bac3798344870f18844cc89b486af049c1ac85af070e0d5c0aa438786b2049c2d78753078606149e884fd02b60212105c20b08fe19221b8ceed048a39921acc595024e0d6409386530786244c0fa822a86af15dc2b5857106ae17221aec03501290d462a3872e844f1ba437883d5044e0d1215ccff30572138a19fc05506670ca40ba423182fe08c2197c4f30aba0cba190c4dd26050c6654b805486273d1c5a1800515610c3e5638327163d0c26194853c85bb0ea43ba42d781fa05d2168c14908a61d12155cc7b2865081679e825082f7000c8c0413b838a0b2c1b882431075021e043817a80ab04ec52080170302299c18d80850a5e01545348205232e1ddc39d83a50eaa015400b818114ce49d444786e10dda1b9c1e5847b081e0a9e0b88174840b005c8cb836d0302299c93a8777111e0e848f889eb145a1bb437381190fae0f2c5314055802e49d433a818114ce) (ReplayFast.packedGroup 6 0x2faa1bfc04918d10dd60248c6a86e30124627436f80922bb21b0c049175d0d7e0248baa86b301245d6435780922e4219ec04917510cde0248b98866b01245c2432f80922ec2190c04915590c5e02483ac8617012468a43098092329217dc0491a210ba60248d0c85b3012468242c3809231c2158c0491a250abe0248d0e852b0124660428d80923282138c04906c60d8415f83ac84bb0f541d1422b84563de20d5d3d10c31066e25a8e071c7638dc12e8e4c832b149c42e41918c623a320bbc08b002505ae21e801282bf023c009414d9aa20ba436e40c386fa0314251867f21fe057c06185030a12158423941458356158c06281ab11a63ce42af87c70a0e0642080d28b0025025e3e286cb01c901060248c6e8027004c0a2804104a60cd40cd40418092025c0b880411736066c00981450ef2073c0808599029a2e1a0a2c17704e2025e0bb8097058605dc04b8013062e082416c81891a49025e0a2819b012e0ac40e78307000a0a540094145812e0ac4009804104a600146654097830e025a009c013062e0652020c16b055e0ac40bb82fb177205640bb81451a4a004c693858d00820a3217dc177028a349400991051a4d05160bb80131a4e0a3417d814517710bee15782d88587061c53b428d82d60a3214ac25318f10a360cd82af05620a340bb8013052a349a157c177030e05ac53b429598ee2ee40ac8d1909fe0a54002820f1a490a360b98177039e29da0bbc19b062a05dc1468b9302e605dc52141459fbe1d1c0a2858d074216c2146c1770586290c157817705860014655819b02ee0a341079275052a19d462884a308e209e2161c19b06560c2417d82c306120c2c146819b041e49d414a8675094611c40bf827915dd0c2e161828d041e49d414a8a2f0cea25047e24309863e066a161c2b10306066c18f82b1030e2742157c18705610a360098177195a066c18f8195967205fc53d4177802605dc0ca819b02fe0ca459c4195802629ec0bbc04902ee0a340ca82c3055d0b3e1b9837a855f06540bb828d059e0c2c157419583360cac0ca8be903360ca419b419582ee0a341848195232e05dc146819b05622eec63c8ccb06fa0c820cac177051a066c158836d0612065433a9275065d0c260cd8309056106561b681950eee05dc146819b05620cbe5dd8c7919960c86183817f166e0dec25480711a3506560bb828d03360ac4190832f032a0a1c5c38c7918b206241bd8aee832b05dc15886ad10b611c48ea829522d6065419bc17f166d0cbe0cd84a909460a540ca8bbb18f2332c68d830700e10c860bb828d03360ac40028b8717360a1c19084a9176601c42d4814c82ef061c0c08183033643c40bb833703350c2e0c48a79051a0c2a190c73b067a529a157c2b1155e0014157950a859f0a3438982b10d3e0b3c146817f13da0ac4002818914f10b3e55780050e762cdc157831b0eee0a541ef8b310a5e5592157c20f166d06263bb8188851b066c0b9817113a20cdc1c28a78836b0a340da407d80920e9a009c317002605cc153401380260c5c190807d055e02ec2df8aae855f0abc0b8817f13d90abe0cd8aaf02e653da138cbb902e629da009c19b065201f40cd8013050e09c40bf8a2e84e3066c03e950d0027066c05d832101aa0ac40098271161a08249b78879166109c605d8757064208862df800c828312a4197407d828201f4110831715dd08860cd81830441004e009819a828301f40cd831702820354009c221002608220a0c3170282085e0c38177830605d20a0c19b062e01f41588221034a0dac0a0838900e22cb20a0c07d0336088418b867d06fe20cc3cd8aaf02e605020b5c013033501f60cd807d06ca0abc1ab407d83360d5c0bb82b102e20c8403e8959161a14ec62c837f034a29fc664857b10f2331203ec19b06ae05dc15881730e6e0dd403e83bb0ffe20043fa91a523aa1d6c2808a7f0b3615741678a2f03360dd40bb81730642085c138816b0f0e01c41c8435786420d5c64d835706b205fc04283210eae02ec2df800d0336060c158936f27ba19f462c435986ae060c1588b9b06be2ed485a835910662ee48d28f65170d0d7e64d832086b30c8405d85be86af0d5c18b8aae86af0d5c06d819a86af066c1948b0c86430c5c19040d581aa086a190c19b06560bee17d8b36834b0dfc0d2881f050e14042ad8a7e862f0ca40cdc049033605cc52f419b8092297c0248ba3062e33ac1ab8c63033632cc0248321056225b48d6857b02fe338c58e88790c5a339a0cdc04917460c5c0cd8c6300920d5c675804906b205fc58e435980920c84158815919be15f44b6862d02264c548cf8ce7106606ac06c879b052a057c33a84bf017a12445de844f0f0e0ebc8f8435780920c84158800519d10c5e0248ba306420ac40028ce904a6318c024832105620014674870706361cec3bb8195062e0a54159841e864301240c38a5e84430c840b8822119361eea110c013065608845dd432185621d5c009800d02e205fc85a883313da2f84517430b856200144f642d9800a0ac2157c17314a50886110832b1a4908861588221055e056468d838910662f8463c4221865629e2009c74106161a7c19d811705b219a443c8787039e51dc8f8865f09760ebc2f4836b1bce378c83a90810b6608ac2e58615201a26fc42486b90fc2420c11080131e35))))) (q (q (q (ReplayFast.packedGroup 6 0x6d40d58017003218642f08025132e034c74e94330b4e19442bc80010ea6185c01c90f902c106d600c86190bc2001c2a141b181ca06ae00c81aa8307133c093820a8033005c2998019002e060c23284c3002606c405a8dd91ba2105c6a641b19a96373c20b8dd68307060c48d80548307006400b81b1036a13340c1809780263a5488b8096836b03bc2c986d48363005c36585328033194c00b8019002614cc0d2c5d50d8e130ca1940198baa194c00b80d3081a171c07786c72866118400081a3003216341d487770c7a17c468f85a9069e0d4c6e682d31bb9006632986c70baa50cc26281a308c211941d280a3034a08bc00c800908de05fc08741a58ca617540d194cb011e06ec150817c811f4f1404789128307119436386cb09821f1400941219c760484818417182e2004c8408e4f083241f20b8c40d01ca1a7c00b82a3055215a48408fa51c9e05c47eb41758c6e0fea0b8c5cd004e0e620a6c187002d04f60708016826b07446cd4121882e40b204bc255012d039621e80e5002502fe2668012810b41cc22d8ece81071d3c2bc405b882e004a00bc0bf0106016c00b80850e8204843c3836b0cbe023c6f18de704550486041805b002e021414c80bf011e015602a8618811f16bca65405592260b9a00bc0bf002e2fa402a40858106016c05f81cf011e0ccc64d808500e2122c0b88135029a041c00981750242060c09e89f8830720940d241218106016c64d80850a5e05c44f28121147a4c7c51441758eee1222090c5910106016c64d8085216a20cc05f874102961c2c5f48121147a21b464e9291017a28cc33a858b08020ae4249413d817e023c041805b039e16441998c9b010a01c409a81710916053408380130a5e15544128315064e0c7451489fd027a18ec753414d8a5e27bc51888250639041e0839280826b0a9c041805b017e073c0478591031e00345f484d8811f073c2a0808f0652085a047c2a700e22a04041805b017e063c64d8085011e2a7c3bb9275041e122433a8a8b05ca004a047c9f3146e0df4041805b031e326c042807115022cf45f0867d10420514545814d05c60b8419380130702282c200863b011e0f4429140838e32020c09a8171046d04d638c818f065608c205fc0bf026a05d4141823082b346cca0e4135825e0c1405fc0bf0e761ddc18d820f0302094c3aa80850dc204d423d84770312103c0ba4135817e1ddc09a80bf0e7605640ba818300b61ddc18d81810eaa02148d58a56830711e413a81598306295c0ac822d00b505660c480bf869a016c05d81b10442326c04280bf036a295c0ac801702e227a49ee867d145502fe05f833f017e0d3402d8159036a326c0b8808506320c1a05fc0bb069a016c00b80bf04420cca05fc34d00b602fc1fb841d0026455c37086ef010a216407c94cd05ad10761fb8159002e10742558833058a46947b289e5054f0ca415343f782b21cdc0da801706ca207c51b422d800a08b205fc0bf00b60d3619580168633448c6c089f2860f05640da89e7147e4dbc52440bf817e05c40d840bf836a0c1c05f8084860f326c0c740bf836a005c19380be82b3005c0ac8332860b05d4198805a82b305640b889f882b3005c0ac82838656016a0acc1b514ba05640ba80171b322a7c4538c9b0b7e0214551857b0a5e0d946cb8a7e836b060c0d8c17502b30ca400b41418802004a05fca0b1402283c9b789e081071b5c02dc05b0306050202dc05b0106073c550405b85060c14141805b1abe2a7414181b102ea14ec0ac8083154229fc2be86691509016e0d88083154202fc02d41b182b206d452d81b1153a0a0c1838a3a836b020c5508a9d050602fc0b88aa5069a27da0acc36b0505020e041814187ee05d2041c31902e227dc54e8141107e200c141808306fa28ea0a0c41d216a135a041c69f028205c44fb84bf05062a741dd8159036a296c041882501090566141815906ca296a0dac14305060dcc54e8a850afa218c8984141954a0e9454e8aa111460a0c1fb817502e227dc26f8085134a2f5c0da834b00e201dc54281411499137e54e8283154a0fdc0ba8aa102e227dc9ee867d1475135e0428013071253d454243f786520a0a112c22504460fda024c04926c109f6024827c81470124051405b8092016a118c04904610c660248318867f012419f439580920e52187c049061d04ee024813a8483012412040558092015210ac049042902de02480b6895b0124256448180921202226c049089911ee024847a8597012416542b380920aca0e2c0490389040e024810285270124149429d80920a7213bc04904ed0a5e02482968487012412142638092098a0b2c04902c909260248248899f012446444c980924ec225fc0491c1512f60248c068977012447544b780922602258c04912f10ab602482ac895f0124653449f809233da24ac04919d9121e0248ba4890b0124679447f809233c223cc04914a111de0248a6688e7012467f447180923402236c049174d11ae0248cfa88ab0124684444f809232e221ac0491645107e0248d02883701245b34411809230321f5c049163d0f7e0248b2887b3012459243cf80922caa1e3c04915890f0e0248cbe877b01245fd43af8092325a1d6c04919690eae0248b0a874f012465d43a580921e5a1d0c04913090e4e02483aa8723012463243858092) (ReplayFast.packedGroup 6 0x3b400c406f88ca0fea00cc43d0032004a027c5b509aa1834027800705321b34367805b847641f2027c00701da039c000805b009e35b41238d8c80b701dc052891a809f001c09881530af201bc6e9401ba146105c84c40198002006402d823f1c71006683b8edf047e405a003c01701ce000400c8077000e004c0c3801b09de12941b584848037129c255836b08fd006600d874f092e0064027401b80ee001c24b80e101ce00040c3801900364aac09a836b056504d6a0a844910cd03860a480a50269001e0b8800701c105c607084970032006c0bf819d07ca06140708497003204d20b7d3d10879038600b80e701c2005c03b849702e219440b74171a86617046a3416f8002061c9b6816f06d61134251849d08fd05be1b5844d092a12a4235416d9a3e0e920b1c917137d035e06b90470d9e246a02dced91c1a3b7c21e805a82c33a3c73381d91cfd051e306824c822b1e1c0e7814702c2197c0e7878701761bbc03b811502ca06142d785d71ef1058612c8787039e051e74a860d137d04862a9801282170d8442f83de81c7544416040cb8bea17c4249409782960d8a03bc6cd00ed0256065816a80ef025c0718339012a05cc18b80970cce197c36486b923e21d0408b814b0552038c1b1825f03860bfc301850500ee02da071c09705460aa42eb817f01c501be6b5824700dd038ea65811725ea21e405b409782e6025401c82a307260aa42e282aa807300e416581c4812b02ec0b74039857a042c0e2400f814a006403881a3001e00040bf809727a2118404a85af22ea05542b8856b029600e405ac15b09a610d41b38b12814b03b400c4097803203b404b8070813b387479384171e5d025e00c89bf0352118404785a8803300640cd8070809b40fc20b9048803b151c8af83d4803300f404a8070801f066401a800f00fe44fa007c1550b5e01c2000c001009a0064406814702c205b400e8f9b1de6025c7ba80e301ca3a342ea800f1ece09a40b1819308b6027c04e89310f71003e00c8001003a038c07285d51b0e36240a38059001d025e00c801d1b0e362405a401d812e0004007801d014a003c04b85b50ca600042e080ed08cd02960a3800f02420584026816d003206b400b823d0002400c2e9880d001e02940cb416d82da003a0b0c00f02c239bc0b6c14701c20a620b1c01b0b790586007801701da013400c80011d92051c406800f01ca3b2c20a80130baa010c05e8d671ad208d402c81cb0c763a5c03481ed0f4a4dfc76740e3828e038c0074097812e051e0008147001d0066000800f0032051e36786c901c90066000800f012e006400e4121839608d200cc019001d038e0768298809b013407181e10002003c07691a701c9013607181e10002003c15682030099038e6a68d4b0169013607286cf053100e63a78160803b03b40724019840608d2003c6690531000600785df003200e426e814701c601342e885a528660efc9e881e1024244a41688007252e00043a9815317c5001e00383ed086e004c0768273003901360a380390bbe0fc4026401d9d1a106400e4147828e00e20b0d3c50b91051e000875309ba183446a80b48073177c01c911507f20fcc00481358bae006a01cc019001e00e414c80ed001d04866b48dab047a3622071c019012f0a64007404d8a86006a01cc039009a025c0a4814b0452006a04bc0010e9e003c9e884630272115c206801b033a4aac07187c10a3213846a58d871ace35dc220835b012e06e2071c40d1a9a35a46bc8d8903ce06e204bc5f7026901361f485df0a8500e6a18926900021d4c1aa4019801e1b3c36686690d92077400c817524d23de200cc6cf0d921b340b890811bce41f472784190026005c0fa8545055206542204015887e004a007c0190c3200e400a92a3002a004c00c800f070e04840b08417012d005600c80390c3217840128997002e130c26684b909960134a1980010ca21d4c89480e3002a170c047861924d2054c0ad817f02e6051c93a81aa81c700e4032c0e3002d003e01c801701c600e400b800f0002019400c8619085610cc2e78997034a009489487530c9a00540b984cb028d019601c800f0856006430c84330d8e005c2e78997034a009489480010ea6194432684b90c7649d4390817d084e056c071801502c6023c0bf81aa801f00e400b80e300721b1c00c86190bc200944cb8017001e167400087530e9e1c9c139943308ca0be40bf8153160d003e00b801900721b1c30c883100ca05cc2f08025132e003c1399433098a11940d180010b9e1d3c17c814782a6056c6448c85000a2e22007c017003218640b985e101a6051c29487210e3e003c3aa4147803218642e280390d8e006430c88310bc2009400b80d30c52120c0d881b5286619440b681470a4e023c1c98311030506d600c80390d8e186441880170bc218a4069848300ca00944cb84b308ca11841e681a30b9e023c0bf815302b606aa0d8c64d0d2612cc2de41ab990e322c57a8b8918fe046c62d4039803218649e88039003218640cdc5af2aa900e60d880190c32178406981ab0072066c32783bf0026188ca19419b839a09bc0b08415012f381c11c8e36807306c42f18019039a06ac01c801304de025c0e5819b082a058676482392005025e01c81b1003218642f081610d8a025a0b0c5d10c8100e600c86190b8a)) (q (ReplayFast.packedGroup 6 0x3541d540c3829a0eac098813f1622044455580c315d5058e0a0808d092504fe1d5804b161e04c4254813f0282058c58992bd10660444555808d02ca2c6c436886f2521059610790f51631058e0ad83ab02ca2c6c18d816282cb012c587813107de0e2209fc13f02ca04341d5804b015a002c1ed816282cb0eac906816386562c6209fc3ab02222aac098804b161e2b6441a8815106612a42be8b1328f24a0407c8155027e117c2af90f515ca2c641078b1a82b704445554145829a04c209dd4590c3104de20b8014816b02d4006413580f2026a098c037162a0ca41d3412d8282124a094c0710282004a006c1110019023e0a0848e802f023c00b408d811a005a040c081002d02fe05f80168117022c00b407580ea005a092c177002d03b6076801681cf039c00b40df81be005a074c0e9002d048e14d801680e701cc00b40cf819e005a066c0cd002d037606e8016822305cc00b4109869e089207dc28b205d03de3a4827081e7126481b40f18002078a077c70b06a103862be849a81af012425640b98002152205ac001039d02b600084f6815310341f940a5881a190a009c4410025026e21c8012813310ec00940938856004a048c42d0025023e2618012811b12e400940818102004a045c08d002502263138012810f18bc009407580ea004a03fc545002501ee202801280f3100c00940718aa2004a02fc38d088501560008092801b01e402a805f056200342a0807b0411017e00b8187006e082439d805500f213bc00282fb0eee0c6c3aa91ab05b10156038805f006e1ddc02a405f80be1d5439d807080bf017c038407b898e02645254071801a0f9a02fc07900be0014038405f80be01c627783290435017e02f80bb000201c4370807900f649d437386ed0796005c0bf8209232a2a5464384ff1a6101ee00086e11a7a0bdc988885901f213dc0cf871a80bf02ec00080710e7601e437784f700be01dc2fc85fb0d2243d46978c931a6e021c223807b09fe13ba03dcc352192125c088924080f30d6401b83e680ef00040b4401b8036398202bc1df011207ac0e940518c76004a027c6850289012e0008070806f05fc00b402580020d2a008d269004a445c00887db0332000431586eb0695009600880fb006e009401e85e70332001c00087db24aa152400c804b09420a5a025c03d0fb6495488b86390bce49a40cc80010c56017c26483bf284e151409b8423013603c401080a90c2d004688b85e724d20664000801100be15140278037004a001c3ed8211037e0a5a008d269007a445c2a280110e661f6c025807b00a101561f3827680a306641d1404b800e00dc00887db042249a43998199007a445c2a2804f004a108402581990b4201442c6914300ae0e8a028c3a5099a0592025c2110a8a17fc1c585210a521d3402782d100961b640de830301ed012e3898296802306642f39269222e15140278007002207d40cc80010a92073c1d485a107490046934803d284e066488b8545009e00dc0038001039e1d3c264804b0b42001c01e9269222e00dca13874f033215140278001039e1324008804b800215140cc91510882078c20280f5004205243a280a9003303bc00b40118002073c934803d284e066488b8545009e10848a180f10022014400c8020802349a488b84212286000412681cf007a06640128055000e49a488b8545247e509c01b8025033200040a987450fb64c64108801100960c040df81e280ab30140c793f90245013e00086ef01261cba01bc001049d009688b803d0332009403c83a2803303cc0548018804b042493440198eaa13243a24007800e00dc8c1808b002d003e7d982ed2141001e9cc8425085a00dc00086770a92001c48e80bb001e1d4c377838b052e151426e84d1003230d40c7400f801e000427b85450a92009414b404ba3c205cc096400f800213dc2a28549004a003c00cc08d016d003e05d800107c613dc2a28549004a13740e7800f0122012c8a18129024a063c2c894c9186a0e3c00c874f218e43ac30c81fb0d32180c0f1834b05fa09c409d82c8809b0b8c82640258dde14b200cc3a307aa059c054818f0c2e1d3c61a400f8b1e16240c74007a22e00dc2f38347002d000600b800700321754069800f0cbe1b140128625068a180436d83e1009a00044ce8245059a0b8473b404d8b3e02e2012c019001e001c36281631d29003e003805502fe00642ea80070b3e003c00093d1123650cc4cb89bf004a19448948753011e054c2e180b4808f10f40098047009e013471f404f8826106471e4047887a01fc0094019800e01542f0804f0032013c0038047137e01dc26184cd1235011e0278047099a05ba023c7530002013c05685e1000e01dc261891b2866265c328912927a2011c047815302b60da41b5844e80ef013c21e83d100ed01fe8248e41082a4102027c07f06ba003c00383871236000402790510d960e5a03fc00f0026001c0528413082e01fc1ae8e5f096a246c3658e45048a384203fc5e1000e034c00080e90bd637546e9907d039a01fc3a785b0814b0d7403bc00f27a2001c000827f1236013c3658edd048a035a027c0070a65011e2a285ce803302342f54007800e013c00c8e8d01da013c00c800703220a6200cc04f000e006415682990402000436686cf008d0066027800700ee08d4101820127a2) (q (ReplayFast.packedGroup 6 0xbba095c171010e022409540bb935201e437380ba82eb0ecc817407780ee19d411a40b582ea02d2090c121016904fe6f880b481af04fc05a406b81ae02d2025c06b01690036025800c80f7012c03d416d82da02d20dbc1b7016905960b280b4840b081405a4203816a012c101416782ce02d2057c0af016902a602580a88137012c04d4201809608020ffc1ff0169029605280b4800f012c00342c987ea02d213cc2790169016602c80b483f307e405a40a3814602d2160c04b06250afe025830e80c3018405a42418096090215ec3890169079e0f380b48573012c27c41e383c602d2159c3ff01690ac631680b4855b10a405a42ab9ade02d20f0c04b03c202d208dc11b0169077e0ef80b4839f073c05a411f823e02d20e6c1cd016901b603680b4814f012c05342a9879202d2153cbe101690a965b280b4854730f405a41c3838602d2150d349016906fe0df80b483bb012c0ee429b92a602d214cc04b28610a5644c80b4836306c405a428f889602d2145c04b0eb1099e02582668513327405a41ad809606b2143d21901690a16a0780b4835306a405a42838d0202d2140c04b260109fe02593e684fb012c97942779eca02d213ac04b0acd06560ca80b484e71a8c05a4271851e02d2137c67d016909ae33d80b484d3012c24f426380962cfa12fc04b15290966025848684ab012c461425380962c02126c04b08fd092635280b4848f127405a4245894e02d211fc6a7016908f635080b4847712a405a4187830e02d211cc6a9016908de35580b4846b1ab405a42338c2202d2118c60b016908be02583ea845b012c5a2422b80962ac2114c2850169089e14380b482ff05fc05a42258d6202d2111c04b15e1065e025839082e31b9c0afc089004902ce61f87550166040209bc5191aaa37bc09b8df882b7057c0ad4097809605c40c7819725ce025a110c04b0e1d086e236800508e504263898108842f033c1ea4213817e4fe2108caf7168e013c5ad420d829a0d7a00ec4dd0b16033400e420b81f204cc02e8018841351241744177801200440bb415982b2510a0bbc145003105d634f817682431a7c090413f8d3e04fa035c69f00d501ee0ba807a8213042403d417182e201ea0b6c69f02d9059634f8164840b1a7c16d42038d3e4df2100c61d00f507fe34f8908814b1a7c0524097812e01ea01cc33b0071041e083807a83f70a0403d40f781ee01ea024c33b0091016634f805883f31a7c13e40a38d3e028a0fac33b072907ce19d820480c31a7c03041ed867612020f3c69f04d5062e0c5807a83c71a7c6694117822e01ea081c33b0205038e071807a83c31a7c1bb41df8d3e07fa0e9c33b04c5073e34f8c9e823f1a7c08f41cd8d3e0922036c69f00d90716971807a83871a7c89b41bf8d3e24320dec33b26a106ee152807a83730d4c03d41b5a20a01ea0d8c69f28ad06b63d1807a8357532c03d41a98d3e226a0d2c33b0cb9068e1a4807a833f4ac403d419d97d201ea0cdd1f100f5066619d8846832f472c03d41958d3e491a0c9c33b0d3506463a0807a831f1d1c03d41878d3e1a5a0a5c14b00f506161a7807a83070afc03d417f8d3e0e920bec33b072501f619d807c824f0cec0934177a3ee0b6a0aece151e12105c786403f834e00fa092c4171c2104862f8826a8133048409280988293039c0b5413580e204d206bd09b20861a9c84a40bf844601ea049c409019e123a048c34120b501be1768f2880d748341d2401781160062006c5df00d5002e02587328013002c05f800d011a005c0498091002203b403286190eb2177c004874f01ae20f4106806b00de4d740a48bed1b3a37146a9815d1af5035e00580bf011a00440768619248e005c00487530e9e177c3ac800d012601ac03780d702920bb46dd8dd90d46376a0a4cd8f1b0a1a8c6c840d79bee371c3518dfa80df4f1479e406b89ba4bcc48f40098016005c00888950222023407686190eb20194049809128b2035c004814900de1d1439d8393007205da005c0ed0022119430c85df0ca6002c004803b00d505de7d68ed71e4242440f98e5682eb532c2ef83c082e7012c005416782ce08cc35386a520fd0426217822302120e7c18641718b1a1d640a5835323c505be1cf807a8023012c0084169a78a01ea05dc0bb0049059e11990770d4641e20b2c39b23ce0e920add26f0029051619d85ec827f17c416d413b867201ea098d45b00f50456a6b807a818705040468098815f19ec932407b80f60cb4061407b815e04fc025801107b604540b2814d026201ec06183ad1292113a057c16500f604fc061812f009602b40578009030a002c1ed40af80020594091813a80f7051409f805100e201ec0b386e12386056a03dc08b0002048c09f805100e2030c03d815b2386084410985e5037e06f40578329089d02be05d86e902aa0a2427a83d5044e05ac2298065015d056e0ad816f018501ee0458001024602ec09f807102b6030c2b8856b0aee08140d3838f00f605a40b7c329075d05a6385915f076d059e8ca80c2826b022409a416581860ca41de415b82b60594088833682cb030c0a68131062a0bcc0ab813f098e07e414a415b863e030a09fc1150786044487a83368137026c0038012822b0ca406140d587961232061c03701aa030c006813f022a2c6209fc0d5026200140ad40d58186) (ReplayFast.packedGroup 6 0x208409984eb00ba0f440614033806243d4015857d098e0ac48d681ab01f200cc08b837106fe010444380710dc206ec0af91c2806706ac086837100820ae41968384805700c4022853f029a0444033804b0066068c0cd82090dc215f4995828f106600ac1b04033808a019c0258757029a0004088824302fa423c00483db0065012e02280670eae05340bf804b00d30f6c086822080cf04440a6833d083e0b241bf404b8eae0534088804b03560cf420f81d306f5014e0188111029a1d5c02e801b000e05fc1ed833d083e15f421891ad01f206aa022c0fd00620f4c088814d1aa2461c410835f054e0dd2021c0130012005201cc03107fa13ec40c885504720b9430280ba806708240188757007204bc2be837b056a042c19a40318066044412c814d049a010c1348037006208ba021c033008600dc117404380660534126811104820c6c91a91ab04bd00ce08880330652053401b826280670ca401b822b062a010c12f80370002094c12a8591006608b4160870b07b648340038009008a07ec15f4045858a036c0f0827b003a0062019c04304be00dc2c880328087010c02290b5106600dc11682a70445010e18a8591008a010c01b82c1033a094a022c0370455010e02183730af6050c43183650529010e01b822280670c6c16040318562065a017c10b008100ae1538040801f003c83b402780d609cc8494023811a040200fc0c3002a01e40c3401b81ce03a400d80dd1e55006e83e801b05be3ee200dcee5209e00040088147006a426480d938504ae443c3f98291039615d2001c00103aa000c139801f0b9a079400d83b1004e00ac0178ee51dd6002476e80310f9a1f3c89587ef03b2008c74d8ed7032a073c2fe816f011a50a4092402f8056006c00f800300021d4c0198043001200ba021c1d50002000c00f801b00561d4c2e681e507620bb47714033800217340f283b104e60bb4774402f80021d4c0158027017e007c2e6800303ca006c1d88267054200bc01980310f9a1f3c89587ef03b2008c6ae81b91d3100be00087530056007c2e6800303ca006c1d88195039e02343b3802f00670bb476d402f8b9a07941d88031082e1f3c3f7802301d23822015c001003e173400181e500360ec413981d51d9e3b2c0048ec900621f3489581d91d2e0654046841701d2381a013c001003e173400181e500360ec413981d500563b3c7658ed300123b2401887cd0f9e44ac3db87ef03b23a5c01381951d8e11a413080c906e60a42015c2df003d009e3b38193054206940ef80ab1aba020a011c3b504c20a4200dc01b01d2000400d8009003e18140328023013a1d4c01384171e2a0bb479240278036008c00080650012181404e8753003e00ac70b40238002000c139801f03ca006c0048065004602340ca80271c3a385c3a9802b85da386a013c5cd1166009c3e987ab00ce01a40228e688047181470c8f231e5a39c40bd82648037000c00f81e50b9a09cc000824b03aa008c00c802f0f0600ac3e987ab0036019c6a781bd1cb9006e00f81d50c0a00cc072801b0ea6397c176821c8067000c00f82730002092c00c81d50c0a0774110803b037a059c1758f5e805f07546b581bd1dc1008e00f81d501ba3c5c795875300dd007e0a381d5003e3ee40a3875301d5007e074800304e600040a3801f0466008c004853100ca00bc0ca81cf08d200cc20b880d1f623a2c77b91450ece027c02187af1f4e1edc13080c68067384c7118e2d1c4e38043b393851c4a443c1da826104d900be0a6820308d200bc20b8e131c02014c70f402f9ed23a2c0298ef68047000c1398001028e092c0ea8022803f000c1398001028e092c0ea801f004700646c581bd1f69007e0018001028e092c004808d00ca007c0ca8e2f0046384c7138e011c3e00b416391448047181440680231df6399c777802f01a23bda017c25b03623bd2011c18d0f4a1e9c89587b1228a058200fc2731f5e38ac77c8e91005a07c414f40038002051c12581d500063e140048f83003e388420b808d0516019400080091f0638847c687531f163a0c6c18d851de2008c3d98809005e3cc44b2874f1f19007e000824b0006051c0ea80e91f09000e00080030496075475c801f01d2381200fc0010496000c0ea8eb900123adc20b81eb2302010c0328e6c800700040a3824b03aa1814015801f006640bc0238e3f03d2177c45981eb00061f4c3d5806902e600ec0b84033800207a4000824b003e002404f803301be019478440338002092c0f5803281bf027c00186050002092c00f800901be01940ae40df8002092c8c0803380ca385200fc0010496076c3a9903703b61d4c0ea8207013e051c000824b05d60b5407d80df1e163d34019801e81bf037c78840fb81f6037c78280f51dd903ee07d80f51e99081e00081e883b717340008207013e076a103c001049607541038f0701be40ba103c1d50002092c10380e91e15081e000824b01be0bb482641d5847e0754000824b028e081c00390471f0640b417687532089081e0008147049608fc11e84970c0a011c0ee8019037a3af47c48e4304ca000c10341bd84ea06f4150816883d317340edc1e907390756000823f028e092c2e5841303b63a0c75981d50ea60bb475f41d59d823e3401581d480cf019c1ce417182e20bac1768f510ea63d3a0b8cf8d0ea6)))) (q (q (ReplayFast.packedGroup 6 0x8e83e83b9209d005e002801b01a6053401b800d0046058c00c808f002e01d40408451293e008407a8025003e09c41138329158100960698753015a059401283cb026a05fa011c01b001a053430c800101a6162c06e8145018605ac0a5850f0a2a01c40c8827f004602cc0b681850ff1008e01880050ea60aec1dc801f85ea00c2006c00101a6162c006800700320334067801f07aa0a6200dc0110036034c2c5891f2916527c04980330046023c06e80c302d601c40368001034e185a019c0050062053400d949f0126522c48f80d30b16091401981ab0c2e00d472f8019017a47d43e380d910ae20cc15e81cd207e105c11240338002069c00d949f0126034c1d1402d80620014122827104664122015c0cb0409006e002802b0066006c12483b9000a00c40a9803702ae02140a3802d02760dcc832845b1d8d006e018802b003600ac01980430ea60b8c8224043806200ac019845b0ea60b8c75f4033800a00c415d83b905e100ae01880050056413c1dc82ba805700140a38153006e034c0158227008601243a9800521ea054c01b8157006649d41948afa809714644874049800a051c2f080b90e9e1d4c09d82dd06e6028c833900f18020242021c005006e054c0ab802b028e00b409d804306e6419a021c3b9000900b63a98147008500ae0188005028e00040ab903f205e370475c8fef005a117422c80a10ea602c43d787e10056412c0ba80438ece00ca015c64722ce00ac10f403382fa028c60081c4805700142c3814323ea0d0c415401fa91607cc0d5401d86ca001200dd02d08b63aca002c14d003e00ac002801b0002048c0218410803700c40028111003e00740008123070a12f420d8159078d00160188111006608ec01b80010092007c0029275041e1ddc0e4824f0242006c02b4049806208ec2be801d00560b0c197885f079d010e0c480048067001401582af006606241ec403380620dd4088801d02060d7c0a1802b055e013c002401f8062007c000800500660604107831b24ea19d409081e70bf6010c11d8777232e0074088801b0646049a021c031000a11ac20f82e5011601c40214033805600cc018802b0586007c002804900960f3c64d840b08a9012e018823b0afa0074015885f02220cba024c02b000a0144024845519361bbc1e780ef05390126018800500a201c411d857d00560e8429792bd106a187c02486e109d2053c47b83d101f2056c1e74049800a014403880550e5d007e0188005009200dc0fc8053047615f400e804b022205f493a820f0eee19d432681f50242006c4308177003d0126002801d009604440be804906da49d4107873b0eee48d4326870d0502029c0eb80f280bb0af401840538062001400e804b022205f40c0836d06ea0d7c0a1803707b2013e0898287041e11aa025c111006200148cb802b009610440a682af04760074161822903da0b2c1978dbd06f611f41e7404b800a013c00e805300ba007402581990c31012e002919700950176002815100be0174025405f800a013e027805da32e0074029c111024d013e01582c3082206cc257404b803a00ac161841100fa12bc11483831f8d010601880c505050076018801d000a064402081810e0e06d40ce8777041e0a341ba835f08d604640db4041805600ce0a682ae803b00c40d5801d0316063c11d800501721ddc18d820f246a0f748c48299012e143c6f980e9026d00be0768148803b06ac0188005005603e415e88350c3e00746a8806908a90076018802b02220cbc07c857d006e0f3c218805d005e0e840008005011a0072017c031005611c4088832f057a20cc40c82850585007e038801e800b00cc87a802b0616010425b8005005e05bc08a819f0d22060c012402f8062053401982090476055c01b802e808300dc14b4033822200dc1498320800b05340188111041200cc10d82bd10660364002836106123f140204005806e04440028357064a0c82019c03308d6044410d4033841200c4019858d006e000439d804b035a04540b78201029604c433a81e300c208640b481ef02aa04e44308519021e0204021404b8222012c00283310641012e0188111048e00ba022c031048e09440018238805f00c42be802e806700ac0888214805700dc018814d00560dbc1ec82bd10660a9c0888320805700c40a681110056125c122823b048e08241af846b02820dd413782a710aa01c404d860500a2073411b402b80620444019820d0a764cac41991a5005609dc19a402b80620444019820d0a764cac41c8857106646940158045011a11b413580c106f21d7c1518334808b1d5c00081ab022200cc10684bb00560114038804f08da050400e804b035e026a027c0310a764cac41b87bf106620642be826b06f202bc05e83fd0a12082c04d827b0c0a0ab2025c0710002050400e809b01ce037400d80750102022404387210e46186410980e3030a03c200ec0710356052c088812901860224043812b0e4209f4012801d01ee092c00c404582220a4c019c02b0eae05340008033041212c402284e5241a0f6c029800900aa012c235804f06e9012e094801d011206fc0964045806200cc015814d083e136c2bf8045071a046c02f925d08d611143e5808d020221dc07f4045806200cc0a6841f0a6a15fc015820900e2044c0d580f906ea013c153846b0f7a) (ReplayFast.packedGroup 5 0x1c408e8004800f000c0458035227d000e0188017001604441228013000202b40078007003602a400c80230ea6000a011c031005a091400081470046412c75c903f1fde0f5c1e980a116d202c40fb87af00523f22011c0050772059a00cc005006209140058047044e153c013400f80460012003c0050026002c0888001002e034c2c5874f0ea6000c0088007019a033c13a81ef004200d40d382a5008d001e00980ad0ea6000c0a3801927f200d400380730ae9000e0188017048a004c30c8003001d001e01880050c9a002c0888245002600640038017029a034c3a9803302ca0d141e584070146123ca4f80f90056089c49f4033806e0064069803b0c3200d412e803280770014001928920ee41241da908a806700d460083a2802f175400b85f103fe083c4ad40178026000400b801b81a6006c082810d1256033410b401b8096034c2c5948b293e05540d58093091a0e3c289932503e5005e00980010096005c2ea80d30b1602a400d948b293e024c24880dd007e185a00dc0050036089c0a68111001603e4015c03117164a045c4401b8062004c0a682450baa181406981110016413c019817f03fe006c2dc8407019a033c06a949f07aa00aa019c031048a413c30287270e4600ac8eb82b7007605ca015c031048a02a481f83d3027e2f1a00bc00500620914009811100160294152902f209e1c8c0264013802600ac00b85d501ad00ae00b800b002619d4018827b048a04440a6803701ce08d442d91d515b22dac0198ab6802700c412281110016162c025813d092612442048407088a1144000824f0246527c0e3801301ce03e40d0847511b60f545b440178002048a009c5270a26175405a400b802e004c00085d50246002c09e802a8017004c00580170002048c01e813d025900f62ea864d0d76256c8cb81c2801700c400980170016091409e81630002256c091820f0351002e00980170b1637cc772800b21320004127824b0baa3ee480d80590ba602847f1839d03a2039c72f400b807a005c09e808f0ae6527c0058754807b004c2ec801702e600f402d813d024600aa009c01700860504024801302d6014603f813d011e0a64a4f404981ce005a021c14d0062005c87a8037009209ec00081230086083c5ac8acf0afa0aaa021c031000a005c0738033027a43d4122820f0dfe2fcc18f82cf06fa07040b780428093005c0a68001024600dc024804f86520012019c031048a08cc0194049800a0c9c5658ad105922b02021c031000209148458ed5012a3c74118823300220ec47d4403380c6396a00dc0cb03fd005e018801b002e00cc12280ea806700c400282450ea6)) (q (ReplayFast.packedGroup 4 0x8c001808d029a00ac01b805d10660a9c0ab8179041e2d52003c01300ba20fc401800d001e00740034023802600dc02e8833054e0094006883910ae00445a688c700ee1ddc0058b4a802700dc0094019811a000a009c001029a055c7a38af7001e00640168b470006083c0048b5b02fa0f6c5a7800104de000c0048497001a023401180131596048c81c402d829a2bdc00680408033053457b800d0032000c0208b468033053457b800d1e8e019407680190eee083c1e28f10803300040a68f4700120f6c5a7814b02aa03e457b8b5b04220a9c04688210031008e11982b310aa216c8d2880f0ebe141c011402b820e00c2002c279000900a60708030804f00144938030804b00c427f800480470aa40184021853600c200fc2890009006e1628004803335440184017a50200c2009c3d30061004611d8030801f0df4002400d844e0012005c32b0009001e1dd80048007003400380030282002c028809a8017001c09e800a801b001c09e8007000600bc005c0070002048c0018163023e083c7ed4007800a001c0698003029a0444005800d001e022c03a808101ba0e8c0b1808f01f211441ea802101ea009400f8c3f04e21b845b5885916d1003e0028007000600dc00681110016030c038811c800f000c0a081110016004404c80070186) (q (ReplayFast.packedGroup 3 0x2aa413b814b02aa03e400b8018801b044401b8007004e2aa2002c111006e001c0c0820f06362adc5548ab3156a004495e89050009001e01b800700260174419800d15fa007c5798003011a004c0088007001a2bf400d81ab01f243d457d807b002e0f6c57a400d8002003487a800715f6004c02e883910ae20d440a80110636083c93a87770e0e2bd457986750242008401c8029008a01c41e881fd0029003687a800715f622c4009805d1072215c419801104f603b40018af3003e2bf43bb8076800f000401180030012004c01b805d10660a9c0038117035643d400683db021a02b414b8b61021202da006c0070026) (ReplayFast.packedGroup 1 0x4f0222001c01b800100162aea000c14d0002001c0888037000a2af455b8011001a2acc001800907b62ad495e8833234a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31813 : (runProg 6 (evenMask 217) (s31813,get4 s31813 0) p31813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h64 h70 h78 h80 h87 h90 h94 h118 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s31813 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R Z7597 u94 94),(R u1 Z3 1)⟩,⟨Z1027,(R Z4788 u8 8),Z1027,Z1027⟩,⟨(R u107 Z1815 107),Z5374,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),(R Z6716 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z180,(R Z3984 u8 8),(R (R Z7790 u64 64) u94 94),Z180⟩,⟨Z1205,(R Z4878 u8 8),Z1205,Z1205⟩,⟨Z2028,(R Z5567 u87 87),Z2028,Z2028⟩,⟨Z2801,(R Z6933 u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u78 Z486 78),Z4254,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1400,Z4994,Z1400,Z1400⟩,⟨(R u43 Z2213 43),Z5773,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3018 43),(R Z7098 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4578,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1582,(R Z5223 u87 87),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6298,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3296,(R Z7425 u94 94),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,Z7635,(R u65 Z34 65)⟩,⟨Z1068,(R Z4808 u8 8),Z1068,Z1068⟩,⟨Z1864,Z5414,Z1864,Z1864⟩,⟨Z2659,Z6781,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z200 1),(R Z4036 u8 8),Z7835,(R u1 Z200 1)⟩,⟨Z1242,(R Z4898 u8 8),Z1242,Z1242⟩,⟨Z2055,Z5667,Z2055,Z2055⟩,⟨Z2846,(R (R Z6962 u70 70) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z548 107),Z4330,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 Z1420 28),Z5014,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u107 Z2236 107),Z5807,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3083,(R Z7151 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z883,Z4648,Z883,Z883⟩,⟨Z1614,Z5267,Z1614,Z1614⟩,⟨(R u80 Z2481 80),(R Z6400 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3337,(R Z7458 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z7668,Z88⟩,⟨Z1106,(R Z4839 u8 8),Z1106,Z1106⟩,⟨Z1888,Z5477,Z1888,Z1888⟩,⟨Z2677,Z6824,Z2677,Z2677⟩⟩,⟨⟨Z315,Z4088,Z315,Z315⟩,⟨Z1299,(R Z4938 u87 87),Z1299,Z1299⟩,⟨Z2087,Z5716,Z2087,Z2087⟩,⟨Z2875,(R (R Z6981 u64 64) u70 70),Z2875,Z2875⟩⟩,⟨⟨(R u45 Z631 45),(R Z4420 u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1471,Z5032,Z1471,Z1471⟩,⟨(R u43 Z2252 43),Z5865,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7216,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z982,Z4728,Z982,Z982⟩,⟨(R u80 Z1661 80),Z5288,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2516 113),Z6469,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3439,(R Z7492 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z156,Z3860,(R Z7722 u64 64),Z156⟩,⟨Z1156,(R Z4860 u8 8),Z1156,Z1156⟩,⟨(R u118 Z1972 118),(R Z5541 u87 87),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u126 (R u118 Z2768 118) 126),(R Z6873 u64 64),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨(R u80 Z387 80),(R Z4200 u87 87),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u28 (R u26 Z1319 26) 28),Z4960,(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5754,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2946,(R Z7024 u70 70),Z2946,Z2946⟩⟩,⟨⟨Z750,Z4536,Z750,Z750⟩,⟨(R Z1516 u94 94),Z5055,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2310 45),(R Z6052 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3237,(R Z7282 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u28 Z1000 28),(R Z4768 u8 8),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1754,Z5321,Z1754,Z1754⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z6597 u64 64) u94 94),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3517,Z7554,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7602 u94 94),(R u65 Z20 65)⟩,⟨(R Z1036 u92 92),(R Z4793 u8 8),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1828 107),Z5378,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2639,(R Z6723 u70 70),Z2639,Z2639⟩⟩,⟨⟨Z184,(R Z4004 u8 8),Z7798,Z184⟩,⟨Z1212,(R Z4883 u8 8),Z1212,Z1212⟩,⟨Z2038,(R Z5574 u87 87),Z2038,Z2038⟩,⟨Z2818,(R Z6938 u70 70),Z2818,Z2818⟩⟩,⟨⟨(R u78 Z498 78),Z4270,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1407 u92 92),Z4999,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2223 43),Z5778,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3033 107),Z7111,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4592,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1586,(R Z5229 u87 87),Z1586,Z1586⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6316 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u126 Z3302 126),Z7431,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R Z7642 u64 64),(R u1 Z39 1)⟩,⟨(R Z1089 u87 87),(R (R Z4814 u8 8) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1870,Z5461,Z1870,Z1870⟩,⟨Z2663,Z6788,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z233 65),(R Z4048 u8 8),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1246,(R Z4923 u87 87),Z1246,Z1246⟩,⟨Z2063,Z5672,Z2063,Z2063⟩,⟨(R (R Z2861 u54 54) u64 64),(R Z6966 u70 70),(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4378 u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5018,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u107 Z2240 107),Z5819,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3099,Z7161,Z3099,Z3099⟩⟩,⟨⟨(R Z930 u90 90),Z4664,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1621,Z5271,Z1621,Z1621⟩,⟨(R u49 Z2495 49),(R Z6414 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3353,Z7462,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,Z7673,(R u65 Z115 65)⟩,⟨Z1122,(R Z4844 u8 8),Z1122,Z1122⟩,⟨(R u109 Z1918 109),Z5494,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2699 49),(R Z6850 u94 94),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z324 u8 8),Z4096,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1305 u90 90),Z4946,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2092,Z5721,Z2092,Z2092⟩,⟨(R u118 Z2879 118),(R (R Z7002 u70 70) u94 94),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4484,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1488,Z5038,Z1488,Z1488⟩,⟨(R u107 Z2272 107),Z5984,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3150 109),Z7227,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4737 u8 8) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5303,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6490 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,Z7506,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3868,(R Z7773 u94 94),(R Z164 u8 8)⟩,⟨Z1160,(R Z4864 u8 8),Z1160,Z1160⟩,⟨Z1996,(R Z5545 u87 87),Z1996,Z1996⟩,⟨(R u126 (R u118 Z2774 118) 126),(R Z6887 u70 70),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩,⟨⟨(R u80 Z397 80),Z4212,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u28 (R u26 Z1323 26) 28),Z4965,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨Z2176,Z5758,Z2176,Z2176⟩,⟨Z2975,(R Z7034 u70 70),Z2975,Z2975⟩⟩,⟨⟨(R u80 Z756 80),Z4544,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u26 Z1524 26),Z5202,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2320 109),(R (R Z6068 u70 70) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3250,Z7404,Z3250,Z3250⟩⟩,⟨⟨(R u28 Z1004 28),(R Z4773 u8 8),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1770,Z5326,Z1770,Z1770⟩,⟨Z2575,Z6618,Z2575,Z2575⟩,⟨Z3536,(R Z7569 u94 94),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3660,Z7609,(R u65 Z24 65)⟩,⟨(R Z1040 u92 92),(R (R Z4799 u8 8) u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1844,Z5386,Z1844,Z1844⟩,⟨Z2647,(R (R Z6730 u64 64) u70 70),Z2647,Z2647⟩⟩,⟨⟨Z188,(R Z4012 u8 8),(R Z7811 u64 64),Z188⟩,⟨(R Z1222 u8 8),(R Z4888 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2046,(R Z5580 u87 87),Z2046,Z2046⟩,⟨Z2830,(R Z6943 u70 70),Z2830,Z2830⟩⟩,⟨⟨Z512,Z4294,Z512,Z512⟩,⟨(R Z1411 u92 92),Z5005,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2227 107),Z5783,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3042 107),(R Z7117 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4608,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1590,Z5248,Z1590,Z1590⟩,⟨Z2435,Z6340,Z2435,Z2435⟩,⟨(R u126 Z3306 126),Z7436,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z7655 u94 94),(R u1 Z45 1)⟩,⟨(R Z1094 u87 87),(R (R Z4818 u8 8) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1879,Z5467,Z1879,Z1879⟩,⟨Z2669,Z6801,Z2669,Z2669⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4066 u87 87),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1250 u87 87),Z4929,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2078,Z5701,Z2078,Z2078⟩,⟨(R (R Z2866 u54 54) u64 64),(R Z6971 u70 70),(R (R Z2866 u54 54) u64 64),(R (R Z2866 u54 54) u64 64)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4388 u87 87),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u28 (R u26 Z1429 26) 28),Z5023,(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u43 Z2244 43),Z5839,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3103 u92 92),Z7190,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R Z934 u90 90),Z4684,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1625,Z5276,Z1625,Z1625⟩,⟨(R u113 Z2508 113),Z6438,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3373,(R Z7473 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R Z7681 u64 64),(R u65 Z125 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z4849 u8 8),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R u109 Z1931 109),(R Z5523 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6856,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z335,Z4106,Z335,Z335⟩,⟨(R u28 (R u26 Z1310 26) 28),Z4951,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨Z2097,Z5733,Z2097,Z2097⟩,⟨Z2885,(R (R Z7007 u70 70) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u109 Z664 109),Z4504,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1505,Z5043,Z1505,Z1505⟩,⟨(R u107 Z2276 107),Z6012,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 (R u118 Z3189 118) 126),(R Z7237 u64 64),(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩,⟨⟨Z992,(R Z4742 u8 8),Z992,Z992⟩,⟨Z1731,Z5309,Z1731,Z1731⟩,⟨(R u49 Z2531 49),(R Z6576 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3491,Z7514,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z172,Z3882,(R Z7777 u94 94),Z172⟩,⟨Z1164,(R Z4869 u8 8),Z1164,Z1164⟩,⟨Z2017,(R Z5550 u87 87),Z2017,Z2017⟩,⟨(R u126 (R u118 Z2780 118) 126),(R Z6898 u70 70),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4224,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1327 26),(R Z4971 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2180,Z5763,Z2180,Z2180⟩,⟨Z2986,Z7070,Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4560,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1574,Z5212,Z1574,Z1574⟩,⟨(R u109 Z2324 109),(R (R Z6098 u64 64) u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3260,Z7411,Z3260,Z3260⟩⟩,⟨⟨Z1008,(R Z4778 u8 8),Z1008,Z1008⟩,⟨Z1775,(R Z5336 u87 87),Z1775,Z1775⟩,⟨(R u113 Z2602 113),Z6668,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3547,Z7573,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,Z7620,(R u65 Z28 65)⟩,⟨Z1057,(R Z4804 u8 8),Z1057,Z1057⟩,⟨Z1856,Z5404,Z1856,Z1856⟩,⟨Z2651,Z6745,Z2651,Z2651⟩⟩,⟨⟨Z192,(R Z4026 u8 8),(R Z7822 u64 64),Z192⟩,⟨Z1238,(R Z4893 u8 8),Z1238,Z1238⟩,⟨Z2050,Z5663,Z2050,Z2050⟩,⟨(R Z2837 u87 87),(R Z6951 u70 70),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4316 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 (R u26 Z1416 26) 28),Z5009,(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u107 Z2232 107),Z5792,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3052,(R Z7142 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4628,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1602,Z5258,Z1602,Z1602⟩,⟨(R (R Z2459 u16 16) u64 64),Z6356,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3317,(R Z7453 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,Z7660,(R u65 Z69 65)⟩,⟨Z1098,(R (R Z4822 u8 8) u87 87),Z1098,Z1098⟩,⟨Z1884,Z5472,Z1884,Z1884⟩,⟨Z2673,Z6812,Z2673,Z2673⟩⟩,⟨⟨(R Z272 u14 14),Z4081,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1254,Z4933,Z1254,Z1254⟩,⟨Z2082,Z5711,Z2082,Z2082⟩,⟨(R u118 Z2870 118),(R Z6976 u70 70),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u80 Z604 80),(R Z4404 u87 87),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u28 Z1433 28),Z5028,(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u43 Z2248 43),Z5854,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3124 45),Z7196,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z959,Z4700,Z959,Z959⟩,⟨(R u28 Z1636 28),Z5281,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u113 Z2512 113),(R Z6458 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3384,(R Z7478 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R (R Z7704 u64 64) u94 94),(R u65 Z130 65)⟩,⟨Z1152,(R Z4855 u8 8),Z1152,Z1152⟩,⟨Z1950,(R Z5533 u87 87),Z1950,Z1950⟩,⟨(R u113 Z2720 113),(R Z6868 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4120,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u26 Z1314 26),Z4956,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2101,Z5744,Z2101,Z2101⟩,⟨(R u113 Z2921 113),(R Z7016 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4518,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1510,Z5048,Z1510,Z1510⟩,⟨(R u45 Z2299 45),(R Z6042 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3232 u64 64),(R Z7247 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z996,(R Z4746 u8 8),Z996,Z996⟩,⟨Z1745,Z5317,Z1745,Z1745⟩,⟨(R u113 Z2551 113),(R Z6584 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3500,Z7539,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z176,Z3910,(R Z7784 u94 94),Z176⟩,⟨Z1172,(R Z4873 u8 8),Z1172,Z1172⟩,⟨Z2022,(R Z5556 u87 87),Z2022,Z2022⟩,⟨Z2793,(R (R Z6908 u70 70) u94 94),Z2793,Z2793⟩⟩,⟨⟨Z459,Z4236,Z459,Z459⟩,⟨(R u28 Z1367 28),(R Z4975 u87 87),(R u28 Z1367 28),(R u28 Z1367 28)⟩,⟨(R Z2203 u110 110),Z5768,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u43 Z3005 43),Z7079,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u80 Z809 80),Z4570,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1578,Z5217,Z1578,Z1578⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6136 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u126 Z3292 126),Z7417,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z1019,(R Z4783 u8 8),Z1019,Z1019⟩,⟨Z1781,Z5358,Z1781,Z1781⟩,⟨(R u113 Z2612 113),(R Z6686 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3595,(R Z7579 u94 94),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R Z7598 u94 94),(R u1 Z8 1)⟩,⟨Z1028,(R Z4789 u8 8),Z1028,Z1028⟩,⟨(R u107 Z1818 107),Z5375,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,(R Z6718 u70 70),Z2626,Z2626⟩⟩,⟨⟨Z181,(R Z3990 u8 8),(R (R Z7795 u64 64) u94 94),Z181⟩,⟨Z1206,(R Z4879 u8 8),Z1206,Z1206⟩,⟨Z2029,(R Z5571 u87 87),Z2029,Z2029⟩,⟨Z2804,(R Z6934 u70 70),Z2804,Z2804⟩⟩,⟨⟨Z489,Z4256,Z489,Z489⟩,⟨Z1401,Z4996,Z1401,Z1401⟩,⟨(R u43 Z2214 43),Z5774,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3021,Z7104,Z3021,Z3021⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4580,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1583,(R Z5224 u87 87),Z1583,Z1583⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6302,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3297,Z7427,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,Z7637,(R u1 Z36 1)⟩,⟨Z1076,(R Z4809 u8 8),Z1076,Z1076⟩,⟨Z1866,(R Z5421 u87 87),Z1866,Z1866⟩,⟨Z2660,(R Z6784 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z206 1),(R Z4038 u8 8),(R Z7836 u64 64),(R u1 Z206 1)⟩,⟨Z1243,(R Z4900 u8 8),Z1243,Z1243⟩,⟨Z2057,Z5668,Z2057,Z2057⟩,⟨Z2847,(R Z6963 u70 70),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z551 107),Z4331,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u28 Z1421 28),Z5015,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u107 Z2237 107),Z5810,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3089,Z7155,Z3089,Z3089⟩⟩,⟨⟨(R u26 Z894 26),Z4652,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1617,Z5268,Z1617,Z1617⟩,⟨(R Z2482 u110 110),Z6402,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3339,(R Z7459 u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,Z7670,(R u1 Z89 1)⟩,⟨Z1107,(R Z4840 u8 8),Z1107,Z1107⟩,⟨Z1889,Z5481,Z1889,Z1889⟩,⟨Z2679,Z6826,Z2679,Z2679⟩⟩,⟨⟨Z318,Z4090,Z318,Z318⟩,⟨(R Z1301 u90 90),Z4940,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2088,Z5718,Z2088,Z2088⟩,⟨Z2876,(R (R Z6983 u70 70) u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u45 Z634 45),Z4470,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1475,Z5033,Z1475,Z1475⟩,⟨(R u107 Z2269 107),Z5867,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3143 109),(R Z7218 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z983 u87 87),(R Z4734 u8 8),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u80 Z1671 80),Z5291,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2517 113),Z6476,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,Z7501,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z161,Z3861,(R Z7732 u64 64),Z161⟩,⟨Z1157,(R Z4861 u8 8),Z1157,Z1157⟩,⟨(R u118 Z1975 118),(R Z5542 u87 87),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u126 (R u118 Z2769 118) 126),(R Z6877 u64 64),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨(R u80 Z388 80),Z4206,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u28 (R u26 Z1320 26) 28),Z4961,(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5755,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u26 Z2956 26),(R Z7025 u70 70),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u80 Z751 80),Z4538,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1517 u94 94),Z5193,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2311 45),(R Z6054 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3241,Z7399,Z3241,Z3241⟩⟩,⟨⟨Z1001,(R Z4769 u8 8),Z1001,Z1001⟩,⟨Z1755,Z5322,Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3519,(R Z7556 u64 64),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R Z7603 u94 94),(R u65 Z21 65)⟩,⟨(R Z1037 u92 92),(R Z4794 u8 8),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z1830 107),Z5379,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2640,(R Z6724 u70 70),Z2640,Z2640⟩⟩,⟨⟨Z185,(R Z4006 u8 8),Z7803,Z185⟩,⟨Z1214,(R Z4884 u8 8),Z1214,Z1214⟩,⟨Z2041,(R Z5576 u87 87),Z2041,Z2041⟩,⟨Z2819,(R Z6939 u70 70),Z2819,Z2819⟩⟩,⟨⟨Z500,Z4276,Z500,Z500⟩,⟨(R Z1408 u92 92),Z5002,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2224 43),Z5779,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3035 107),Z7112,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u80 Z820 80),Z4596,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1587,(R Z5230 u87 87),Z1587,Z1587⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6326,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u126 Z3303 126),Z7432,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R Z7652 u94 94),(R u1 Z41 1)⟩,⟨(R Z1090 u87 87),(R (R Z4815 u8 8) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1875,Z5464,Z1875,Z1875⟩,⟨Z2664,Z6790,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z237 65),Z4056,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1247,Z4926,Z1247,Z1247⟩,⟨Z2066,Z5677,Z2066,Z2066⟩,⟨(R (R Z2862 u54 54) u64 64),(R Z6968 u70 70),(R (R Z2862 u54 54) u64 64),(R (R Z2862 u54 54) u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4380 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u28 (R u26 Z1426 26) 28),Z5020,(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u107 Z2241 107),Z5828,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3100 u92 92),(R Z7162 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z931 u90 90),Z4672,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1622 u87 87),Z5272,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2505 49),(R Z6416 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,Z7466,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,Z7675,(R u65 Z116 65)⟩,⟨(R u118 Z1125 118),(R Z4845 u8 8),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u109 Z1924 109),Z5500,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2700 49),(R Z6851 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z325 u8 8),Z4100,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1306,Z4947,Z1306,Z1306⟩,⟨Z2093,Z5722,Z2093,Z2093⟩,⟨(R u118 Z2880 118),(R (R Z7003 u70 70) u94 94),(R u118 Z2880 118),(R u118 Z2880 118)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4488,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1489,Z5039,Z1489,Z1489⟩,⟨(R u107 Z2273 107),(R Z5994 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3151 109),(R Z7229 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z989,(R Z4739 u8 8),Z989,Z989⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5304,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6492 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3467,Z7507,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z165,Z3875,(R Z7774 u94 94),Z165⟩,⟨Z1161,(R Z4865 u8 8),Z1161,Z1161⟩,⟨Z2006,(R Z5546 u87 87),Z2006,Z2006⟩,⟨(R u126 (R u118 Z2775 118) 126),(R Z6888 u70 70),(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩,⟨⟨Z398,Z4214,Z398,Z398⟩,⟨(R u26 Z1324 26),(R Z4968 u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2177,Z5760,Z2177,Z2177⟩,⟨(R u126 Z2978 126),(R (R Z7035 u64 64) u70 70),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u80 Z758 80),Z4550,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u26 Z1530 26),Z5203,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2321 109),(R Z6078 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3252,Z7405,Z3252,Z3252⟩⟩,⟨⟨Z1005,(R Z4774 u8 8),Z1005,Z1005⟩,⟨Z1771,(R Z5330 u87 87),Z1771,Z1771⟩,⟨(R u49 Z2576 49),(R Z6626 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3540,Z7570,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,Z7612,(R u65 Z25 65)⟩,⟨(R Z1041 u92 92),(R Z4801 u8 8),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1849,Z5392,Z1849,Z1849⟩,⟨Z2648,Z6733,Z2648,Z2648⟩⟩,⟨⟨Z189,(R Z4016 u8 8),Z7818,Z189⟩,⟨(R Z1224 u8 8),(R Z4889 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2047,(R Z5581 u87 87),Z2047,Z2047⟩,⟨Z2834,(R Z6944 u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u43 Z519 43),Z4296,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1412,Z5006,Z1412,Z1412⟩,⟨(R u107 Z2228 107),Z5785,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3044 107),Z7125,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4612,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1591,Z5249,Z1591,Z1591⟩,⟨(R Z2456 u64 64),(R Z6346 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3307,Z7438,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R Z7657 u94 94),(R u65 Z63 65)⟩,⟨Z1095,(R (R Z4819 u8 8) u87 87),Z1095,Z1095⟩,⟨Z1880,Z5468,Z1880,Z1880⟩,⟨Z2670,(R Z6805 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4068 u87 87),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1251 u87 87),Z4930,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2079,Z5708,Z2079,Z2079⟩,⟨(R u118 Z2867 118),(R (R Z6973 u70 70) u94 94),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4392 u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 Z1430 28),Z5024,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u43 Z2245 43),Z5843,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3104 u92 92),Z7191,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z941,Z4692,Z941,Z941⟩,⟨(R u28 Z1626 28),Z5277,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u113 Z2509 113),Z6442,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3375,Z7474,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R Z7698 u94 94),(R u65 Z126 65)⟩,⟨Z1149,(R Z4850 u8 8),Z1149,Z1149⟩,⟨(R u109 Z1936 109),(R Z5527 u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6857,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R Z347 u87 87),Z4108,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z4952 u87 87),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2098,Z5734,Z2098,Z2098⟩,⟨Z2886,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4512,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1506,Z5044,Z1506,Z1506⟩,⟨(R u107 Z2277 107),Z6020,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R u118 Z3195 118) 126),(R Z7239 u94 94),(R u126 (R u118 Z3195 118) 126),(R u126 (R u118 Z3195 118) 126)⟩⟩,⟨⟨Z993,(R Z4743 u8 8),Z993,Z993⟩,⟨Z1742,(R Z5313 u87 87),Z1742,Z1742⟩,⟨(R u49 Z2532 49),(R Z6578 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3495,Z7517,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z173,Z3884,(R Z7779 u94 94),Z173⟩,⟨Z1165,(R Z4870 u8 8),Z1165,Z1165⟩,⟨Z2018,(R Z5551 u87 87),Z2018,Z2018⟩,⟨(R u118 Z2783 118),(R Z6904 u70 70),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u65 Z437 65),Z4228,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1360,(R Z4972 u87 87),Z1360,Z1360⟩,⟨Z2197,Z5764,Z2197,Z2197⟩,⟨(R u126 Z2989 126),(R Z7073 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4564,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1575,Z5213,Z1575,Z1575⟩,⟨(R u109 Z2325 109),(R (R Z6100 u64 64) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3261,Z7412,Z3261,Z3261⟩⟩,⟨⟨(R u28 Z1009 28),(R Z4779 u8 8),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1778,(R Z5337 u87 87),Z1778,Z1778⟩,⟨(R u113 Z2603 113),(R Z6670 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3550,Z7575,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,(R Z7622 u64 64),(R u65 Z29 65)⟩,⟨Z1063,(R Z4805 u8 8),Z1063,Z1063⟩,⟨Z1858,Z5408,Z1858,Z1858⟩,⟨Z2652,Z6746,Z2652,Z2652⟩⟩,⟨⟨Z193,(R Z4028 u8 8),Z7824,Z193⟩,⟨Z1239,(R Z4894 u8 8),Z1239,Z1239⟩,⟨Z2051,Z5664,Z2051,Z2051⟩,⟨(R Z2838 u87 87),(R (R Z6958 u64 64) u70 70),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u107 Z542 107),Z4322,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 (R u26 Z1417 26) 28),Z5011,(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u107 Z2233 107),Z5793,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u28 Z3067 28),(R (R Z7144 u64 64) u94 94),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4632,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1605,Z5259,Z1605,Z1605⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6366 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3319,(R Z7454 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,Z7661,(R u65 Z70 65)⟩,⟨Z1100,(R (R Z4823 u8 8) u87 87),Z1100,Z1100⟩,⟨Z1885,Z5473,Z1885,Z1885⟩,⟨Z2674,(R Z6820 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4082,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u26 Z1255 26),Z4934,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2083,Z5712,Z2083,Z2083⟩,⟨Z2871,(R Z6977 u70 70),Z2871,Z2871⟩⟩,⟨⟨(R u80 Z609 80),(R Z4408 u87 87),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1466,Z5029,Z1466,Z1466⟩,⟨(R u43 Z2249 43),Z5856,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7200,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z960,Z4708,Z960,Z960⟩,⟨(R (R Z1649 u16 16) u64 64),Z5282,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6460 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3388,(R Z7482 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z139,Z3831,Z7706,Z139⟩,⟨Z1153,(R Z4856 u8 8),Z1153,Z1153⟩,⟨Z1956,(R Z5536 u87 87),Z1956,Z1956⟩,⟨(R u113 Z2725 113),Z6869,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4190,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1315 26),Z4957,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5746,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),(R Z7020 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4520,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1513 u94 94),Z5050,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2300 45),(R Z6044 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3234 u64 64),(R Z7263 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u28 Z997 28),(R Z4747 u8 8),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1748,Z5318,Z1748,Z1748⟩,⟨(R u113 Z2552 113),(R Z6592 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3501,Z7541,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z177,(R Z3918 u87 87),(R Z7785 u94 94),Z177⟩,⟨Z1201,(R Z4875 u8 8),Z1201,Z1201⟩,⟨Z2023,(R Z5558 u87 87),Z2023,Z2023⟩,⟨Z2795,(R Z6914 u70 70),Z2795,Z2795⟩⟩,⟨⟨Z463,Z4240,Z463,Z463⟩,⟨Z1397,(R Z4976 u87 87),Z1397,Z1397⟩,⟨(R Z2204 u110 110),Z5769,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u43 Z3009 43),(R Z7081 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u80 Z810 80),Z4572,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1579,Z5218,Z1579,Z1579⟩,⟨(R u45 Z2330 45),Z6160,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u126 Z3293 126),Z7418,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z1021,(R Z4784 u8 8),Z1021,Z1021⟩,⟨Z1782,Z5363,Z1782,Z1782⟩,⟨(R u113 Z2613 113),Z6704,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3596,Z7580,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R Z7599 u94 94),(R u1 Z18 1)⟩,⟨Z1031,(R Z4790 u8 8),Z1031,Z1031⟩,⟨(R u107 Z1819 107),Z5376,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,(R Z6719 u70 70),Z2628,Z2628⟩⟩,⟨⟨Z182,(R (R Z3996 u8 8) u87 87),(R (R Z7796 u64 64) u94 94),Z182⟩,⟨Z1208,(R Z4880 u8 8),Z1208,Z1208⟩,⟨Z2032,(R Z5572 u87 87),Z2032,Z2032⟩,⟨Z2807,(R Z6935 u70 70),Z2807,Z2807⟩⟩,⟨⟨(R u78 Z492 78),(R Z4258 u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1403,Z4997,Z1403,Z1403⟩,⟨(R u43 Z2221 43),Z5775,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3028 107),Z7107,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4586,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1584,(R Z5225 u87 87),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6304,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3298,Z7428,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,Z7640,(R u1 Z37 1)⟩,⟨Z1077,(R Z4810 u8 8),Z1077,Z1077⟩,⟨Z1867,(R Z5426 u87 87),Z1867,Z1867⟩,⟨Z2661,Z6785,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z231 65),(R Z4040 u8 8),(R Z7841 u64 64),(R u65 Z231 65)⟩,⟨Z1244,(R Z4902 u8 8),Z1244,Z1244⟩,⟨Z2060,Z5669,Z2060,Z2060⟩,⟨Z2850,(R Z6964 u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z554 107),Z4332,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u28 Z1423 28),Z5016,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u107 Z2238 107),Z5811,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3092,Z7156,Z3092,Z3092⟩⟩,⟨⟨Z906,Z4656,Z906,Z906⟩,⟨(R Z1619 u87 87),Z5269,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2490 49),Z6404,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3351,(R (R Z7460 u64 64) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,Z7671,(R u1 Z91 1)⟩,⟨Z1109,(R Z4841 u8 8),Z1109,Z1109⟩,⟨Z1890,Z5483,Z1890,Z1890⟩,⟨Z2680,(R Z6828 u64 64),Z2680,Z2680⟩⟩,⟨⟨Z320,Z4092,Z320,Z320⟩,⟨(R Z1302 u90 90),Z4942,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2090,Z5719,Z2090,Z2090⟩,⟨(R u118 Z2877 118),(R Z6990 u70 70),(R u118 Z2877 118),(R u118 Z2877 118)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4474,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1477,Z5035,Z1477,Z1477⟩,⟨(R u107 Z2270 107),Z5972,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3145 109),Z7219,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4735 u8 8),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1673 u92 92) u94 94),Z5293,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u113 Z2518 113),Z6484,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,(R Z7503 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3863,(R Z7769 u94 94),(R Z162 u8 8)⟩,⟨Z1158,(R Z4862 u8 8),Z1158,Z1158⟩,⟨(R u118 Z1981 118),(R Z5543 u87 87),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u118 Z2770 118),(R Z6884 u70 70),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z389,Z4208,Z389,Z389⟩,⟨(R u28 (R u26 Z1321 26) 28),Z4962,(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨Z2155,Z5756,Z2155,Z2155⟩,⟨(R u26 Z2962 26),(R (R Z7026 u64 64) u70 70),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u80 Z752 80),Z4540,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u26 Z1520 26),(R Z5194 u87 87),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2312 45),(R Z6056 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3244,Z7400,Z3244,Z3244⟩⟩,⟨⟨Z1002,(R (R Z4770 u8 8) u87 87),Z1002,Z1002⟩,⟨Z1768,Z5323,Z1768,Z1768⟩,⟨(R u113 Z2557 113),(R (R Z6599 u64 64) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3521,(R Z7560 u64 64),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,(R (R Z7604 u64 64) u94 94),(R u65 Z22 65)⟩,⟨Z1038,(R Z4795 u8 8),Z1038,Z1038⟩,⟨Z1837,Z5381,Z1837,Z1837⟩,⟨Z2645,(R Z6725 u70 70),Z2645,Z2645⟩⟩,⟨⟨Z186,(R Z4008 u8 8),Z7805,Z186⟩,⟨Z1216,(R Z4885 u8 8),Z1216,Z1216⟩,⟨Z2043,(R Z5577 u87 87),Z2043,Z2043⟩,⟨Z2821,(R Z6940 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u78 Z503 78),Z4280,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1409 u92 92),Z5003,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2225 43),Z5780,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3037 107),Z7113,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u80 Z822 80),Z4600,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1588,(R Z5234 u87 87),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6328,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u126 Z3304 126),(R Z7433 u64 64),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R Z7653 u94 94),(R u1 Z42 1)⟩,⟨(R Z1091 u87 87),(R (R Z4816 u8 8) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1876,Z5465,Z1876,Z1876⟩,⟨Z2665,(R Z6792 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z239 65),Z4062,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1248 u87 87),Z4927,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2076,Z5679,Z2076,Z2076⟩,⟨(R (R Z2864 u54 54) u64 64),(R Z6969 u70 70),(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨Z559,(R Z4382 u87 87),Z559,Z559⟩,⟨(R u28 (R u26 Z1427 26) 28),Z5021,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨Z2242,Z5831,Z2242,Z2242⟩,⟨(R Z3101 u92 92),Z7164,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z932,Z4676,Z932,Z932⟩,⟨(R Z1623 u87 87),Z5273,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2506 113),Z6422,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,(R Z7467 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3795,Z7676,(R u65 Z117 65)⟩,⟨(R u118 Z1128 118),(R Z4846 u8 8),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u109 Z1925 109),(R Z5521 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6853 u94 94),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z330,Z4102,Z330,Z330⟩,⟨(R u28 (R u26 Z1308 26) 28),Z4948,(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2094,Z5727,Z2094,Z2094⟩,⟨(R u118 Z2881 118),(R (R Z7004 u70 70) u94 94),(R u118 Z2881 118),(R u118 Z2881 118)⟩⟩,⟨⟨(R u109 Z660 109),Z4494,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1490,Z5041,Z1490,Z1490⟩,⟨(R u107 Z2274 107),(R Z5996 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3185 126),Z7232,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z990,(R Z4740 u8 8),Z990,Z990⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5306,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6498 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3488,Z7509,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3880,(R (R Z7775 u64 64) u94 94),(R Z166 u8 8)⟩,⟨Z1162,(R Z4867 u8 8),Z1162,Z1162⟩,⟨Z2012,(R Z5547 u87 87),Z2012,Z2012⟩,⟨(R u126 (R u118 Z2777 118) 126),(R Z6889 u70 70),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨(R u80 Z399 80),Z4216,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u26 Z1325 26),(R Z4969 u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2178,Z5761,Z2178,Z2178⟩,⟨(R u126 Z2983 126),Z7041,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z764,Z4554,Z764,Z764⟩,⟨Z1572,Z5207,Z1572,Z1572⟩,⟨(R u109 Z2322 109),(R Z6080 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3255,Z7406,Z3255,Z3255⟩⟩,⟨⟨(R u28 Z1006 28),(R Z4775 u8 8),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1772,(R Z5333 u87 87),Z1772,Z1772⟩,⟨(R u49 Z2579 49),(R Z6628 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3545,Z7571,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R Z7617 u64 64),(R u65 Z26 65)⟩,⟨Z1042,(R Z4802 u8 8),Z1042,Z1042⟩,⟨Z1850,Z5399,Z1850,Z1850⟩,⟨Z2649,Z6736,Z2649,Z2649⟩⟩,⟨⟨Z190,(R Z4020 u8 8),Z7820,Z190⟩,⟨(R Z1226 u8 8),(R Z4890 u8 8),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2048,(R Z5585 u87 87),Z2048,Z2048⟩,⟨(R Z2835 u87 87),(R (R Z6945 u64 64) u70 70),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u43 Z525 43),Z4312,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u28 (R u26 Z1414 26) 28),Z5007,(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u107 Z2229 107),Z5787,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3045 107),(R Z7138 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4620,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1592,Z5253,Z1592,Z1592⟩,⟨(R Z2457 u16 16),(R Z6348 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3308,Z7442,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R Z7658 u94 94),(R u65 Z64 65)⟩,⟨Z1096,(R (R Z4820 u8 8) u87 87),Z1096,Z1096⟩,⟨Z1881,Z5469,Z1881,Z1881⟩,⟨Z2671,Z6806,Z2671,Z2671⟩⟩,⟨⟨(R Z270 u8 8),Z4078,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1252 u87 87),Z4931,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2080,Z5709,Z2080,Z2080⟩,⟨(R u118 Z2868 118),(R Z6974 u70 70),(R u118 Z2868 118),(R u118 Z2868 118)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4396 u87 87),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u28 Z1431 28),Z5025,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u43 Z2246 43),Z5846,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3105,(R Z7193 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z957,Z4696,Z957,Z957⟩,⟨Z1627,Z5279,Z1627,Z1627⟩,⟨(R u113 Z2510 113),(R Z6446 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3378,Z7476,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R Z7700 u94 94),(R u65 Z127 65)⟩,⟨Z1150,(R Z4853 u8 8),Z1150,Z1150⟩,⟨Z1939,(R Z5531 u87 87),Z1939,Z1939⟩,⟨(R u113 Z2718 113),Z6858,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4110,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u26 Z1312 26),Z4954,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2099,Z5738,Z2099,Z2099⟩,⟨Z2891,(R Z7010 u70 70),Z2891,Z2891⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z4514,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨Z1507,Z5046,Z1507,Z1507⟩,⟨(R u107 Z2278 107),(R Z6026 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7240,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u28 Z994 28),(R Z4744 u8 8),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1743,Z5315,Z1743,Z1743⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6580 u94 94),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3496,(R Z7536 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z174,Z3885,(R (R Z7781 u64 64) u94 94),Z174⟩,⟨Z1167,(R Z4871 u8 8),Z1167,Z1167⟩,⟨Z2020,(R Z5554 u87 87),Z2020,Z2020⟩,⟨Z2787,(R Z6905 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z4232,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1362 28),(R Z4973 u87 87),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2201,Z5765,Z2201,Z2201⟩,⟨(R Z2996 u90 90),Z7074,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4566,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1576,Z5214,Z1576,Z1576⟩,⟨(R u109 Z2326 109),Z6112,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3263,(R Z7414 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z1016,(R Z4780 u8 8),Z1016,Z1016⟩,⟨Z1779,(R Z5339 u87 87),Z1779,Z1779⟩,⟨(R u113 Z2604 113),(R Z6672 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3589,Z7576,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3686,(R Z7631 u64 64),(R u65 Z30 65)⟩,⟨Z1065,(R Z4806 u8 8),Z1065,Z1065⟩,⟨Z1859,Z5409,Z1859,Z1859⟩,⟨Z2653,(R Z6747 u64 64),Z2653,Z2653⟩⟩,⟨⟨Z194,(R Z4030 u8 8),(R Z7826 u64 64),Z194⟩,⟨Z1240,(R Z4895 u8 8),Z1240,Z1240⟩,⟨Z2052,Z5665,Z2052,Z2052⟩,⟨(R Z2839 u87 87),(R Z6959 u70 70),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z545 107),Z4326,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u28 Z1418 28),Z5012,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u107 Z2234 107),Z5798,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3073 u64 64),Z7146,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4636,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1610,Z5263,Z1610,Z1610⟩,⟨(R u80 Z2479 80),Z6392,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3322,(R Z7455 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,Z7664,(R u65 Z71 65)⟩,⟨Z1101,(R (R Z4825 u8 8) u87 87),Z1101,Z1101⟩,⟨Z1886,Z5474,Z1886,Z1886⟩,⟨Z2675,Z6822,Z2675,Z2675⟩⟩,⟨⟨Z300,Z4083,Z300,Z300⟩,⟨Z1292,Z4936,Z1292,Z1292⟩,⟨Z2084,Z5713,Z2084,Z2084⟩,⟨Z2872,(R Z6979 u70 70),Z2872,Z2872⟩⟩,⟨⟨(R Z615 u92 92),(R Z4410 u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1467,Z5030,Z1467,Z1467⟩,⟨(R u43 Z2250 43),Z5857,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7201 u64 64),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z970,Z4712,Z970,Z970⟩,⟨(R u80 Z1659 80),Z5284,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2514 113),Z6462,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3432,(R Z7488 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z7707,Z141⟩,⟨Z1154,(R Z4858 u8 8),Z1154,Z1154⟩,⟨Z1961,(R Z5537 u87 87),Z1961,Z1961⟩,⟨(R u113 Z2726 113),Z6871,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u80 Z384 80),Z4192,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u26 Z1316 26),Z4958,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5749,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2937 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4524,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1514 u94 94),Z5051,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2301 45),(R Z6046 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3235 u64 64),(R (R Z7264 u64 64) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u28 Z998 28),(R Z4748 u8 8),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1749,Z5319,Z1749,Z1749⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6594 u94 94),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3505,Z7543,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z178,(R Z3974 u8 8),(R (R Z7786 u64 64) u94 94),Z178⟩,⟨Z1202,(R Z4876 u8 8),Z1202,Z1202⟩,⟨Z2025,(R Z5561 u87 87),Z2025,Z2025⟩,⟨Z2796,(R Z6915 u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u26 Z475 26),Z4244,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1398,(R Z4978 u87 87),Z1398,Z1398⟩,⟨(R Z2206 u110 110),Z5770,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u43 Z3011 43),(R Z7086 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u80 Z811 80),Z4574,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1580,Z5219,Z1580,Z1580⟩,⟨(R u45 Z2331 45),Z6182,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 Z3294 126),Z7420,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z1022,(R (R Z4785 u8 8) u87 87),Z1022,Z1022⟩,⟨Z1784,Z5368,Z1784,Z1784⟩,⟨(R u113 Z2614 113),(R Z6706 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3613,Z7583,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z7600 u94 94),(R u65 Z19 65)⟩,⟨Z1034,(R Z4792 u8 8),Z1034,Z1034⟩,⟨(R u107 Z1827 107),Z5377,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2633,(R (R Z6722 u70 70) u94 94),Z2633,Z2633⟩⟩,⟨⟨Z183,(R Z4002 u8 8),Z7797,Z183⟩,⟨Z1210,(R Z4882 u8 8),Z1210,Z1210⟩,⟨Z2035,(R Z5573 u87 87),Z2035,Z2035⟩,⟨Z2815,(R (R Z6937 u70 70) u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u78 Z496 78),Z4266,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1404,Z4998,Z1404,Z1404⟩,⟨(R u43 Z2222 43),Z5776,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3031 107),(R Z7109 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4588,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1585,(R Z5226 u87 87),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6314 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u126 Z3301 126),Z7429,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,Z7641,(R u1 Z38 1)⟩,⟨Z1078,(R Z4812 u8 8),Z1078,Z1078⟩,⟨Z1869,Z5444,Z1869,Z1869⟩,⟨Z2662,Z6786,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z232 65),(R Z4046 u8 8),(R Z7847 u64 64),(R u65 Z232 65)⟩,⟨Z1245,Z4922,Z1245,Z1245⟩,⟨Z2061,Z5671,Z2061,Z2061⟩,⟨Z2859,(R Z6965 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z556 107),(R Z4374 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u28 (R u26 Z1424 26) 28),Z5017,(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u107 Z2239 107),Z5813,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3095,(R Z7157 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z921,Z4660,Z921,Z921⟩,⟨(R Z1620 u87 87),Z5270,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2491 49),Z6406,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3352,Z7461,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R Z7672 u64 64),(R u1 Z100 1)⟩,⟨Z1112,(R Z4843 u8 8),Z1112,Z1112⟩,⟨(R u45 Z1892 45),Z5489,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),(R Z6849 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z323 u8 8),Z4094,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1304 u90 90),Z4944,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2091,Z5720,Z2091,Z2091⟩,⟨(R u118 Z2878 118),(R (R Z7001 u70 70) u94 94),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4476,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1487,Z5037,Z1487,Z1487⟩,⟨(R u107 Z2271 107),Z5978,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 Z3147 109),Z7225,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4736 u8 8),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1678,Z5298,Z1678,Z1678⟩,⟨(R u113 Z2521 113),Z6488,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3464,Z7504,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3866,(R Z7770 u94 94),(R Z163 u8 8)⟩,⟨Z1159,(R Z4863 u8 8),Z1159,Z1159⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z5544 u87 87),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u126 (R u118 Z2771 118) 126),(R Z6886 u70 70),(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨(R u80 Z396 80),Z4210,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z4963,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨Z2175,Z5757,Z2175,Z2175⟩,⟨(R u126 Z2973 126),(R (R Z7030 u64 64) u70 70),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u80 Z755 80),Z4542,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1521,Z5198,Z1521,Z1521⟩,⟨(R u109 Z2319 109),(R (R Z6066 u70 70) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3246,(R Z7402 u94 94),Z3246,Z3246⟩⟩,⟨⟨(R u28 Z1003 28),(R Z4772 u8 8),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1769,Z5324,Z1769,Z1769⟩,⟨(R u113 Z2558 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3524,Z7567,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,Z7606,(R u65 Z23 65)⟩,⟨(R Z1039 u92 92),(R Z4798 u8 8),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1841,Z5382,Z1841,Z1841⟩,⟨Z2646,(R Z6728 u70 70),Z2646,Z2646⟩⟩,⟨⟨Z187,(R Z4010 u8 8),(R Z7807 u64 64),Z187⟩,⟨Z1219,(R Z4886 u8 8),Z1219,Z1219⟩,⟨Z2044,(R Z5578 u87 87),Z2044,Z2044⟩,⟨Z2827,(R Z6941 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R Z509 u90 90),Z4284,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1410 u92 92),Z5004,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2226 107),Z5782,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3041 107),Z7115,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u80 Z828 80),Z4604,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1589,Z5247,Z1589,Z1589⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6332,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u126 Z3305 126),(R Z7435 u94 94),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R Z7654 u94 94),(R u1 Z44 1)⟩,⟨Z1093,(R (R Z4817 u8 8) u87 87),Z1093,Z1093⟩,⟨Z1877,Z5466,Z1877,Z1877⟩,⟨Z2668,Z6794,Z2668,Z2668⟩⟩,⟨⟨(R Z244 u70 70),Z4064,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1249 u87 87),Z4928,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2077,Z5699,Z2077,Z2077⟩,⟨(R Z2865 u64 64),(R (R Z6970 u64 64) u70 70),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z565,(R Z4384 u87 87),Z565,Z565⟩,⟨(R u28 (R u26 Z1428 26) 28),Z5022,(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u43 Z2243 43),Z5832,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3102 u92 92),(R Z7166 u64 64),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z933 u90 90),Z4680,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1624 u87 87),Z5274,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2507 113),Z6430,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3372,Z7471,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R Z7677 u64 64),(R u65 Z118 65)⟩,⟨(R u118 Z1134 118),(R Z4848 u8 8),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u109 Z1930 109),(R Z5522 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z6855 u64 64) u94 94),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z333,Z4104,Z333,Z333⟩,⟨(R u28 (R u26 Z1309 26) 28),Z4949,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2096,Z5728,Z2096,Z2096⟩,⟨(R u118 Z2882 118),(R (R Z7006 u70 70) u94 94),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R u109 Z663 109),Z4496,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1503,Z5042,Z1503,Z1503⟩,⟨(R u107 Z2275 107),Z6006,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 (R u118 Z3186 118) 126),Z7236,(R u126 (R u118 Z3186 118) 126),(R u126 (R u118 Z3186 118) 126)⟩⟩,⟨⟨(R u28 Z991 28),(R Z4741 u8 8),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5307,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6574 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3489,(R Z7511 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3881,(R Z7776 u94 94),(R Z167 u8 8)⟩,⟨Z1163,(R Z4868 u8 8),Z1163,Z1163⟩,⟨Z2015,(R Z5548 u87 87),Z2015,Z2015⟩,⟨(R u126 (R u118 Z2778 118) 126),(R (R Z6892 u70 70) u94 94),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨(R Z402 u70 70),Z4220,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u26 Z1326 26),(R Z4970 u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2179,Z5762,Z2179,Z2179⟩,⟨(R u126 Z2984 126),Z7068,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z776,Z4556,Z776,Z776⟩,⟨Z1573,(R Z5208 u87 87),Z1573,Z1573⟩,⟨(R u109 Z2323 109),(R Z6092 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3258,(R Z7410 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u28 Z1007 28),(R Z4776 u8 8),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1774,(R Z5335 u87 87),Z1774,Z1774⟩,⟨(R u49 Z2588 49),(R Z6650 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3546,Z7572,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,Z7618,(R u65 Z27 65)⟩,⟨Z1044,(R Z4803 u8 8),Z1044,Z1044⟩,⟨Z1853,Z5402,Z1853,Z1853⟩,⟨Z2650,(R Z6739 u94 94),Z2650,Z2650⟩⟩,⟨⟨Z191,(R Z4024 u8 8),Z7821,Z191⟩,⟨(R Z1227 u8 8),(R Z4891 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2049,Z5653,Z2049,Z2049⟩,⟨(R Z2836 u87 87),(R (R Z6950 u70 70) u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4314 u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u28 (R u26 Z1415 26) 28),Z5008,(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u107 Z2230 107),Z5789,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3047,(R Z7139 u94 94),Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4624,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1599,Z5257,Z1599,Z1599⟩,⟨(R (R Z2458 u16 16) u64 64),Z6350,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3315,(R Z7443 u64 64),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R (R Z7659 u64 64) u94 94),(R u65 Z65 65)⟩,⟨Z1097,(R (R Z4821 u8 8) u87 87),Z1097,Z1097⟩,⟨Z1882,Z5470,Z1882,Z1882⟩,⟨Z2672,(R Z6809 u94 94),Z2672,Z2672⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4080,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1253,Z4932,Z1253,Z1253⟩,⟨Z2081,Z5710,Z2081,Z2081⟩,⟨(R u118 Z2869 118),(R Z6975 u70 70),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4400 u87 87),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u28 Z1432 28),Z5026,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u43 Z2247 43),Z5847,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3121 45),Z7194,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z958,Z4698,Z958,Z958⟩,⟨(R u28 Z1630 28),Z5280,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2511 113),(R Z6448 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3382,Z7477,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R Z7703 u94 94),(R u65 Z128 65)⟩,⟨Z1151,(R Z4854 u8 8),Z1151,Z1151⟩,⟨Z1943,(R Z5532 u87 87),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z6862 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4112,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u26 Z1313 26),Z4955,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2100,Z5739,Z2100,Z2100⟩,⟨(R u49 Z2895 49),(R (R Z7015 u64 64) u70 70),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z724,Z4516,Z724,Z724⟩,⟨Z1509,Z5047,Z1509,Z1509⟩,⟨Z2294,(R Z6032 u70 70),Z2294,Z2294⟩,⟨Z3211,Z7242,Z3211,Z3211⟩⟩,⟨⟨Z995,(R Z4745 u8 8),Z995,Z995⟩,⟨Z1744,Z5316,Z1744,Z1744⟩,⟨(R u113 Z2550 113),(R Z6582 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3498,(R (R Z7538 u64 64) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z175,Z3886,(R Z7782 u94 94),Z175⟩,⟨Z1168,(R Z4872 u8 8),Z1168,Z1168⟩,⟨Z2021,(R Z5555 u87 87),Z2021,Z2021⟩,⟨Z2790,(R Z6906 u70 70),Z2790,Z2790⟩⟩,⟨⟨Z455,Z4234,Z455,Z455⟩,⟨(R u28 Z1365 28),(R Z4974 u87 87),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R Z2202 u110 110),Z5767,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2999,Z7075,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4568,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1577,Z5215,Z1577,Z1577⟩,⟨(R u109 Z2327 109),(R Z6134 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u126 Z3291 126),Z7415,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z1018,(R Z4781 u8 8),Z1018,Z1018⟩,⟨Z1780,Z5353,Z1780,Z1780⟩,⟨(R u113 Z2605 113),Z6684,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3591,(R Z7577 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3688,(R Z7634 u94 94),(R u65 Z32 65)⟩,⟨Z1067,(R Z4807 u8 8),Z1067,Z1067⟩,⟨Z1862,Z5411,Z1862,Z1862⟩,⟨Z2654,Z6779,Z2654,Z2654⟩⟩,⟨⟨(R u1 Z195 1),(R Z4032 u8 8),Z7834,(R u1 Z195 1)⟩,⟨Z1241,(R Z4897 u8 8),Z1241,Z1241⟩,⟨Z2054,Z5666,Z2054,Z2054⟩,⟨Z2840,(R Z6960 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z547 107),Z4329,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 Z1419 28),Z5013,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2235 107),Z5802,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3080,Z7149,Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4640,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1611,Z5264,Z1611,Z1611⟩,⟨(R u80 Z2480 80),(R Z6398 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3325,(R Z7456 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3764,Z7667,(R Z87 u70 70)⟩,⟨Z1103,(R Z4838 u8 8),Z1103,Z1103⟩,⟨Z1887,Z5476,Z1887,Z1887⟩,⟨Z2676,Z6823,Z2676,Z2676⟩⟩,⟨⟨Z314,Z4084,Z314,Z314⟩,⟨Z1293,Z4937,Z1293,Z1293⟩,⟨Z2085,Z5714,Z2085,Z2085⟩,⟨Z2873,(R Z6980 u70 70),Z2873,Z2873⟩⟩,⟨⟨Z618,(R Z4412 u87 87),Z618,Z618⟩,⟨Z1468,Z5031,Z1468,Z1468⟩,⟨(R u43 Z2251 43),Z5863,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7215,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z971,Z4720,Z971,Z971⟩,⟨Z1660,Z5287,Z1660,Z1660⟩,⟨(R u113 Z2515 113),Z6464,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3434,Z7490,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z150,Z3855,(R Z7711 u64 64),Z150⟩,⟨Z1155,(R Z4859 u8 8),Z1155,Z1155⟩,⟨(R Z1964 u54 54),(R Z5538 u87 87),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u126 (R u118 Z2762 118) 126),Z6872,(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩,⟨⟨Z386,Z4196,Z386,Z386⟩,⟨(R u28 (R u26 Z1318 26) 28),Z4959,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5753,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2942,(R Z7022 u70 70),Z2942,Z2942⟩⟩,⟨⟨(R Z749 u16 16),Z4528,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1515 u94 94),Z5053,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2309 45),(R Z6050 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3236 u64 64),Z7280,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z999,(R Z4750 u8 8),Z999,Z999⟩,⟨Z1753,Z5320,Z1753,Z1753⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6596 u94 94),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3506,Z7552,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z179,(R Z3976 u8 8),(R Z7788 u94 94),Z179⟩,⟨Z1203,(R Z4877 u8 8),Z1203,Z1203⟩,⟨Z2026,(R Z5566 u87 87),Z2026,Z2026⟩,⟨Z2797,(R Z6932 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u26 Z479 26),Z4252,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1399,Z4992,Z1399,Z1399⟩,⟨(R u43 Z2212 43),Z5771,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3016 43),Z7092,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4576,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1581,Z5221,Z1581,Z1581⟩,⟨(R u45 Z2334 45),Z6296,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3295,(R Z7422 u64 64),Z3295,Z3295⟩⟩,⟨⟨Z1025,(R Z4787 u8 8),Z1025,Z1025⟩,⟨(R u43 Z1789 43),Z5369,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),(R Z6708 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3614,Z7586,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31813 ok31813)
