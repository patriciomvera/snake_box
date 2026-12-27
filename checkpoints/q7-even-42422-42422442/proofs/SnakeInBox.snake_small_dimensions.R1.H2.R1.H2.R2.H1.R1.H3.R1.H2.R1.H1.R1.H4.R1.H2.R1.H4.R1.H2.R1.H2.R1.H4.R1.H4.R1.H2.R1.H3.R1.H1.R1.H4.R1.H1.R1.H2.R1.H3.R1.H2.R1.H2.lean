import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s29346 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 57349) (lf 57349)) (node (lf 101716168319113) (lf 900799095412162576) (lf 101716168319113) (lf 101716168319113)) (node (lf 5167996939) (lf 105565330604086) (lf 5167996939) (lf 5167996939)) (node (lf 7315742763) (lf 140749836845076) (lf 7315742763) (lf 7315742763))) (node (node (lf 110511187370117) (lf 89619861962768) (lf 110511187370117) (lf 110511187370117)) (node (lf 1369155863667114024) (lf 7084369463003828371480) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 132505178546321) (lf 8855337975369133785142) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363561) (lf 8707908131370195288106) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14026940553) (lf 13423108168) (lf 14026940553) (lf 14026940553)) (node (lf 105565532897432) (lf 10603823134) (lf 105565532897432) (lf 105565532897432)) (node (lf 761931) (lf 8855392028460266979400) (lf 761931) (lf 761931)) (lf 17181917420)) (node (node (lf 1253521) (lf 684626316250775568) (lf 1253521) (lf 1253521)) (node (lf 140750441922744) (lf 7600923341861002149928) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258181) (lf 950363987328352312) (lf 7047258181) (lf 7047258181)) (lf 3473695))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 1008885489422041104) (lf 15772000427) (lf 15772000427)) (node (lf 61028197556295) (lf 12483231802) (lf 61028197556295) (lf 61028197556295)) (node (lf 110016382146554406048989228) (lf 9002776810074652622884) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1663115) (lf 107212584878104) (lf 1663115) (lf 1663115)) (node (lf 8929061901273685835922) (lf 7379562404179991855128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762089264516544363790356) (lf 8855301948771138011194) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 8560226100085774745656) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080563207) (lf 17046683715) (lf 2080563207) (lf 2080563207)) (node (lf 104466155454634) (lf 837756397210255390) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510321749) (lf 1008922872817385556) (lf 6510321749) (lf 6510321749)) (lf 9445881521099197104318)) (node (node (lf 10773348923201055662114) (lf 6862945479326081286160) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1026937276696404162) (lf 9371873823335123632168) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547813) (lf 140751447679056) (lf 16443547813) (lf 16443547813)) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723173) (lf 9371657641756916432920) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092566125265038) (lf 14227767372) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584177088541573198) (lf 8707745998485074772004) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 43431850270727) (lf 1008913529518686238) (lf 43431850270727) (lf 43431850270727)) (node (lf 101717107859607) (lf 1143997876692156440) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038938879508502) (lf 1008908579166224442) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783987) (lf 1071971067906097212) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330428896601853558792) (lf 105564055994432) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638576148511) (lf 1080950779504328734) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457315920) (lf 950352989393338382) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3219847)) (node (node (lf 11342766215) (lf 8264916043329066860560) (lf 11342766215) (lf 11342766215)) (node (lf 1646665) (lf 131952938975276) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 8560036922513145774088) (lf 16040911015) (lf 16040911015)) (lf 3391803))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 104465014505614) (lf 8264916047727113371672) (lf 104465014505614) (lf 104465014505614)) (node (lf 62128917192781) (lf 16107110512) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718415) (lf 7674728331454972461094) (lf 17114718415) (lf 17114718415))) (node (node (lf 13892837519) (lf 954870334929666092) (lf 13892837519) (lf 13892837519)) (node (lf 66524816023607) (lf 7084306415907579953182) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288981) (lf 8855365002464456196160) (lf 6510288981) (lf 6510288981)) (node (lf 8523833403) (lf 8707908145663846449220) (lf 8523833403) (lf 8523833403))) (node (node (lf 3959644179) (lf 1080980471888609364) (lf 3959644179) (lf 3959644179)) (node (lf 17114325179) (lf 116559507521576) (lf 17114325179) (lf 17114325179)) (node (lf 1876163) (lf 1044957720237375526) (lf 1876163) (lf 1876163)) (lf 3293455)) (node (node (lf 57728185999399) (lf 7379517363785671557136) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035269) (lf 1008900880974053420) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 8707718961494147710984) (lf 132506789404873) (lf 132506789404873)) (lf 3293509)))) (node (node (node (node (lf 155659) (lf 3359063) (lf 155659) (lf 155659)) (node (lf 828755251310133384) (lf 8855337954478412857360) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1053955576127045770) (lf 116560447045686) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040960235) (lf 140753326931988) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261177481) (lf 1080971122617221136) (lf 110512261177481) (lf 110512261177481)) (node (lf 11289668611578869858322) (lf 8264961083723387158552) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1080987069898670224) (lf 100063611813942) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057856721) (lf 1062947375842558002) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 115460667523219) (lf 13826023502) (lf 115460667523219) (lf 115460667523219)) (node (lf 1531963) (lf 131951999451166) (lf 1531963) (lf 1531963)) (node (lf 1007699) (lf 1144024264971583560) (lf 1007699) (lf 1007699)) (lf 69826975227967)) (node (node (lf 1843345) (lf 86871082516496) (lf 1843345) (lf 1843345)) (node (lf 1614019) (lf 864783495485456424) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 140752455139384) (lf 7315693605) (lf 7315693605)) (lf 3195173))) (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 15772115115) (lf 1143993478646005776) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929432590) (lf 113262583201856) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726061) (lf 8560118002699601379364) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187979) (lf 1144021517937393688) (lf 1187979) (lf 1187979)) (node (lf 34638441930791) (lf 864774699392434200) (lf 34638441930791) (lf 34638441930791)) (node (lf 118761551708356) (lf 8265042167208377647162) (lf 118761551708356) (lf 118761551708356)) (node (lf 2007157) (lf 8707908139066776682552) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 1008913531129298998) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026797) (lf 837756400163045406) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 1144037459111116896) (lf 778319) (lf 778319)) (lf 17249067233)) (node (node (lf 125905692598437) (lf 7600815242275805528080) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276495052932) (lf 9371954888128416448552) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986815079) (lf 7674485120582419595272) (lf 7986815079) (lf 7986815079)) (lf 3211569))) (node (node (node (lf 4764803079) (lf 3277173) (lf 4764803079) (lf 4764803079)) (node (lf 15906218149) (lf 7084306412609045069848) (lf 15906218149) (lf 15906218149)) (node (lf 53331750412365) (lf 17046683724) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735783) (lf 1153035864822644772) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9961593097067841052682) (lf 900827139132686376) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 100617327796375) (lf 9371873814539030609944) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023641) (lf 1144016568390189114) (lf 2023641) (lf 2023641)) (node (lf 16577781943) (lf 140753058463804) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028832560971784) (lf 1008916274136809539) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11732417495893935570974) (lf 8855446048566051340318) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1153045214564909264) (lf 950352990869733412) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3318163)) (node (node (lf 12282290311) (lf 100065222246416) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 8264961094718503436332) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1153014972222357512) (lf 1908841) (lf 1908841)) (lf 3244349))) (node (node (node (lf 13745036271621) (lf 3441023) (lf 13745036271621) (lf 13745036271621)) (node (lf 130854635749518) (lf 100065759117336) (lf 130854635749518) (lf 130854635749518)) (node (lf 53331750363153) (lf 837769591349788726) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946257) (lf 7674674290458467172394) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5435957263) (lf 107213927415852) (lf 5435957263) (lf 5435957263)) (node (lf 35737953443865) (lf 94568603549726) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288969) (lf 9371954901322555981888) (lf 6510288969) (lf 6510288969)) (node (lf 2056379) (lf 8781695128555888640080) (lf 2056379) (lf 2056379))) (node (node (lf 10551960982613777399830) (lf 123158389522528) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200551833759) (lf 139649252048936) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892547) (lf 116009885728810) (lf 1892547) (lf 1892547)) (lf 3178773)) (node (node (lf 7046766629) (lf 9371765723749927010320) (lf 7046766629) (lf 7046766629)) (node (lf 128107668971721) (lf 8265069181109560524844) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388457) (lf 8560226073697495678984) (lf 132506789388457) (lf 132506789388457)) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 1044936279962452104) (lf 954842291477512208) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939109294114947140) (lf 139650191573046) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846282987) (lf 7231871364596804927524) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379454313395251101828) (lf 878294296514854936) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816619585683) (lf 7084387477402337886232) (lf 102816619585683) (lf 102816619585683)) (node (lf 696403) (lf 8265096208204882935862) (lf 696403) (lf 696403)) (node (lf 1085498367919587536) (lf 936849882932019256) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10182981044251920580612) (lf 16107044931) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33539064487963) (lf 7084369466302363254814) (lf 33539064487963) (lf 33539064487963)) (node (lf 1007643) (lf 1080987063388209228) (lf 1007643) (lf 1007643)) (lf 14093884494345342271550)) (node (node (lf 319523) (lf 7379409277394614468624) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 9371846801737359360040) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 129757338239036) (lf 15906709733) (lf 15906709733)) (lf 3326245))) (node (node (node (lf 2483200005) (lf 3342697) (lf 2483200005) (lf 2483200005)) (node (lf 4094009387) (lf 6715326495137909162008) (lf 4094009387) (lf 4094009387)) (node (lf 131405666967751) (lf 12885884992) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906676909) (lf 936838887815741476) (lf 15906676909) (lf 15906676909))) (node (node (lf 11611021445) (lf 10603749406) (lf 11611021445) (lf 11611021445)) (node (lf 65424633258023) (lf 7822320290746845429784) (lf 65424633258023) (lf 65424633258023)) (node (lf 729159) (lf 1008908577555447866) (lf 729159) (lf 729159)) (node (lf 1675405039932047444) (lf 1062953972912341052) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 10671546503) (lf 1008913531397734458) (lf 10671546503) (lf 10671546503)) (node (lf 173727132655660) (lf 7600923336363444011038) (lf 173727132655660) (lf 173727132655660)) (node (lf 1827023) (lf 950352988990685192) (lf 1827023) (lf 1827023)) (lf 17248952545)) (node (node (lf 1026913085091496068) (lf 756683910288834576) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302181895) (lf 100067101294636) (lf 5302181895) (lf 5302181895)) (node (lf 7986798631) (lf 738665109706276872) (lf 7986798631) (lf 7986798631)) (lf 3195187))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (node (lf 16040419495) (lf 8264898033328603856920) (lf 16040419495) (lf 16040419495)) (node (lf 62127843434569) (lf 139651802185806) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114734831) (lf 1153051257985663012) (lf 17114734831) (lf 17114734831))) (node (node (lf 113809185431691) (lf 11543085091) (lf 113809185431691) (lf 113809185431691)) (node (lf 7010591510958326464662) (lf 9371900836136794882072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728663) (lf 8855337980866691924032) (lf 1728663) (lf 1728663)) (node (lf 13872496543863466164312) (lf 140753461166140) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416393353) (lf 1144024269602144328) (lf 12416393353) (lf 12416393353)) (node (lf 12953575607) (lf 9372026940224896368670) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 122606552842276) (lf 876647) (lf 876647)) (lf 3547567)) (node (node (lf 1384489) (lf 9664299024) (lf 1384489) (lf 1384489)) (node (lf 99135164195684672269221896) (lf 8264979109117012951084) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642313) (lf 8707691939896383438856) (lf 66528037642313) (lf 66528037642313)) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 139651063988259) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362444817) (lf 10201169944) (lf 4362444817) (lf 4362444817)) (node (lf 101553901350691461164236816) (lf 9371783759039157452854) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211025) (lf 1044928579018129450) (lf 7584211025) (lf 7584211025))) (node (node (lf 1187983) (lf 12482723875) (lf 1187983) (lf 1187983)) (node (lf 11511056563710617518104) (lf 7822194193255813709854) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 5973286937) (lf 954873077803089992) (lf 5973286937) (lf 5973286937)) (node (lf 16846315707) (lf 1153052360450097232) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671546511) (lf 139651063988344) (lf 10671546511) (lf 10671546511)) (node (lf 4362592317) (lf 9371765736944066543656) (lf 4362592317) (lf 4362592317)) (node (lf 1925283) (lf 950373881993625642) (lf 1925283) (lf 1925283)) (lf 3375385)) (node (node (lf 7046897705) (lf 837748703581650960) (lf 7046897705) (lf 7046897705)) (node (lf 8560262142083443769540) (lf 954857687056285740) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110461608) (lf 1153035862943596552) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3440973)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 10994736881380184383522) (lf 1143993478645645328) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 12249124504285601153092) (lf 113262180548666) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9224444023324234301610) (lf 765702100633337892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 13087473688) (lf 1138699) (lf 1138699)) (node (lf 837769598262853778) (lf 8264979098121896673304) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728659) (lf 9372026953419035902006) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 7674701319752812838968) (lf 1990771) (lf 1990771))) (node (node (lf 2080579607) (lf 983107) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124558541550600218) (lf 819742001653530654) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728715) (lf 139646433427532) (lf 1728715) (lf 1728715)) (lf 141304358887615)) (node (node (lf 1368227) (lf 8855148803294062952464) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 1080956277062467624) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 950373883738456132) (lf 16443613413) (lf 16443613413)) (lf 3260711))) (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723179) (lf 711652309108768792) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532684431) (lf 131954818023496) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438324303) (lf 140748494700580) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1171471) (lf 878307491057238046) (lf 1171471) (lf 1171471)) (node (lf 105015777091763) (lf 927825091357147160) (lf 105015777091763) (lf 105015777091763)) (node (lf 778263) (lf 8265069188806141919290) (lf 778263) (lf 778263)) (node (lf 2023543) (lf 1062957271447273532) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 954870336271843392) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 9371810767442782191646) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944728738600517712) (lf 936823495659749384) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1157564758318907584)) (node (node (lf 10847144912192706764834) (lf 7379472327789397770256) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13490512007) (lf 11543347244) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 8707601867903835865096) (lf 15638257863) (lf 15638257863)) (lf 3506487))) (node (node (node (lf 10134610055) (lf 3506553) (lf 10134610055) (lf 10134610055)) (node (lf 12819161231) (lf 6715389545532692463640) (lf 12819161231) (lf 12819161231)) (node (lf 62127843434513) (lf 139652204838996) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943823) (lf 1044926379994873894) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706443) (lf 819749701120606252) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 1080947481506611224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1630359) (lf 1080969471202000960) (lf 1630359) (lf 1630359)) (node (lf 13872496543862660726840) (lf 8707800055974254477374) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 972878684850667656) (lf 131954482479180) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819325111) (lf 105564391079976) (lf 12819325111) (lf 12819325111)) (node (lf 106994141370981130044981282) (lf 1062972118612672548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227913)) (node (node (lf 57727112241189) (lf 131951059927056) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 7600959372857044434988) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 1062924286098374664) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522881))) (node (node (node (lf 79791760605869320014209030) (lf 878294295977984016) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7583834153) (lf 131951596797976) (lf 7583834153) (lf 7583834153)) (node (lf 132506252353743) (lf 8265006136212335362102) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584161873) (lf 8707718980185845383210) (lf 7584161873) (lf 7584161873))) (node (node (lf 14026940559) (lf 12885426211) (lf 14026940559) (lf 14026940559)) (node (lf 101717107875993) (lf 100066161770526) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368537) (lf 1144024264971223112) (lf 14564368537) (lf 14564368537)) (lf 16846332141)) (node (node (lf 1302681) (lf 6715299469142098378768) (lf 1302681) (lf 1302681)) (node (lf 12953575609) (lf 837761897721184296) (lf 12953575609) (lf 12953575609)) (node (lf 8929278100447367282850) (lf 1071972721200316458) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522841)) (node (node (lf 128104447402149) (lf 7600923328666862616592) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769480) (lf 9371954890327439704108) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992018976014504) (lf 1062927584633257998) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3440975))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 90117) (lf 90117)) (node (lf 128105521160357) (lf 7600959357463881646096) (lf 128105521160357) (lf 128105521160357)) (node (lf 7181295691) (lf 109963377180726) (lf 7181295691) (lf 7181295691)) (node (lf 8255299691) (lf 129749620326420) (lf 8255299691) (lf 8255299691))) (node (node (lf 110512261111941) (lf 107212048007184) (lf 110512261111941) (lf 110512261111941)) (node (lf 1369155862324903952) (lf 819738700165857304) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 1080987069898670280) (lf 900819989085880374) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192074449) (lf 9003074050948594499626) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422724115) (lf 13423370312) (lf 3422724115) (lf 3422724115)) (node (lf 101717040758936) (lf 113260301500446) (lf 101717040758936) (lf 101717040758936)) (node (lf 1007709) (lf 954873080219074632) (lf 1007709) (lf 1007709)) (lf 16779215084)) (node (node (lf 1581209) (lf 9371630615761105649680) (lf 1581209) (lf 1581209)) (node (lf 1597507) (lf 7822284270745919422504) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 1004407182856798264) (lf 7047258149) (lf 7047258149)) (lf 3490079))) (node (node (node (lf 1597579) (lf 3539297) (lf 1597579) (lf 1597579)) (node (lf 102815948431499) (lf 9371954874934276915216) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465414) (lf 139650460008506) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429734148748914294828) (lf 1153014974101405732) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 11476787339) (lf 1008913529116033048) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 864774696439644184) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 864793391090106426) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 8707800052675719594040) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691241495) (lf 17047249022) (lf 3691241495) (lf 3691241495)) (node (lf 137451705688242) (lf 7822257243650597011486) (lf 137451705688242) (lf 137451705688242)) (node (lf 6510321741) (lf 9371954912317672259668) (lf 6510321741) (lf 6510321741)) (lf 9445881518900173848766)) (node (node (lf 88255274378863047984037892) (lf 7084306408210998558736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 954873085387358340) (lf 8855392010868080934952) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15369543845) (lf 140752455336016) (lf 15369543845) (lf 15369543845)) (lf 3244331))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 11611234469) (lf 92369177608216) (lf 11611234469) (lf 11611234469)) (node (lf 8781650092016033906830) (lf 15033172044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584177088541540430) (lf 1153029267752779812) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 43432789811215) (lf 1080971123556745246) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669479) (lf 7822347312344609701912) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777875) (lf 9371954898024021098554) (lf 1777875) (lf 1777875)) (node (lf 16577880247) (lf 140751447654460) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573011789929414664) (lf 1144021520621748288) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705591) (lf 86869472280606) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272273) (lf 140752454795278) (lf 15101272273) (lf 15101272273)) (lf 3252619)) (node (node (lf 15503532199) (lf 8855211853688846254096) (lf 15503532199) (lf 15503532199)) (node (lf 57729796874311) (lf 11543707692) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 7231889363602151653384) (lf 16577781927) (lf 16577781927)) (lf 3506491))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130854635782310) (lf 8855211858086892765208) (lf 130854635782310) (lf 130854635782310)) (node (lf 53331750395921) (lf 139654083887216) (lf 53331750395921) (lf 53331750395921)) (node (lf 9372026984762366017742) (lf 1153029267886997542) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7600770206283894702214) (lf 1008900885470511148) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339772715033) (lf 7379454321087469649950) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973385289) (lf 927847084408291392) (lf 5973385289) (lf 5973385289)) (node (lf 2089211) (lf 1153049061109858372) (lf 2089211) (lf 2089211))) (node (node (lf 3959644171) (lf 1144030866671910996) (lf 3959644171) (lf 3959644171)) (node (lf 140200551866527) (lf 123156577386536) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876131) (lf 140752454991910) (lf 1876131) (lf 1876131)) (lf 3375377)) (node (node (lf 57727112241161) (lf 819734302119346192) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 1080958476085723180) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404841) (lf 7674728314962298044424) (lf 132506789404841) (lf 132506789404841)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044936279962468516) (lf 900799098364952592) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551710789) (lf 123157516910646) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 6789149506826970382372) (lf 16846266603) (lf 16846266603))) (node (node (lf 110512261243017) (lf 107212048367632) (lf 110512261243017) (lf 110512261243017)) (node (lf 11289920815357227327522) (lf 8855256894083166552088) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8855446076609906933904) (lf 1144014369366573110) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419347153) (lf 8707718984583891894322) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46730922074131) (lf 15033720928) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638710399027) (lf 10604183582) (lf 34638710399027) (lf 34638710399027)) (node (lf 679963) (lf 1008919572671742028) (lf 679963) (lf 679963)) (lf 14093884496544902529118)) (node (node (lf 1843393) (lf 6715326490739862650896) (lf 1843393) (lf 1843393)) (node (lf 1630403) (lf 900812289551695912) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 116012436029500) (lf 7852564549) (lf 7852564549)) (lf 3227941))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 6198817661073102192664) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644899552838074382) (lf 116561118134336) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177957) (lf 1153022670682914852) (lf 16175177957) (lf 16175177957))) (node (node (lf 11611021451) (lf 878296495940796446) (lf 11611021451) (lf 11611021451)) (node (lf 31339772698647) (lf 9371810764144247308312) (lf 31339772698647) (lf 31339772698647)) (node (lf 134154915848402) (lf 900822188109135930) (lf 134154915848402) (lf 134154915848402)) (node (lf 66528306159701) (lf 1153049060304551992) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282175639) (lf 107214598504502) (lf 12282175639) (lf 12282175639)) (node (lf 1423172670715281452) (lf 9371783745845017919518) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1040479) (lf 116009886015530) (lf 1040479) (lf 1040479)) (lf 17249067201)) (node (node (lf 774711505958748292) (lf 7822176171160722800656) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1630279) (lf 1080956277599633448) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 936823494652624904) (lf 7047274567) (lf 7047274567)) (lf 3244337))) (node (node (node (lf 2617368583) (lf 3309941) (lf 2617368583) (lf 2617368583)) (node (lf 129753983303844) (lf 7379454317788934766616) (lf 129753983303844) (lf 129753983303844)) (node (lf 62127843434573) (lf 123159127523406) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192058063) (lf 8707908128071660404772) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9961593097067841052678) (lf 954870334661230632) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 135801968418983) (lf 8265096191712208519192) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777815) (lf 900825483691229248) (lf 1777815) (lf 1777815)) (node (lf 1144050111280365750) (lf 1071986461069115452) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10268893321) (lf 1008916280780783688) (lf 10268893321) (lf 10268893321)) (node (lf 106115691405495) (lf 1008893186003435550) (lf 106115691405495) (lf 106115691405495)) (node (lf 843877) (lf 1004396186398179364) (lf 843877) (lf 843877)) (lf 3326211)) (node (node (lf 15503646887) (lf 102264245534736) (lf 15503646887) (lf 15503646887)) (node (lf 57730333810761) (lf 8855256905078282829868) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642343) (lf 7674647250169005228040) (lf 66528037642343) (lf 66528037642343)) (lf 3277117))) (node (node (node (lf 22541666230281) (lf 3473791) (lf 22541666230281) (lf 22541666230281)) (node (lf 4362444841) (lf 102264782405656) (lf 4362444841) (lf 4362444841)) (node (lf 62127843385361) (lf 8264979114614571089974) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211053) (lf 8707691958588081111082) (lf 7584211053) (lf 7584211053))) (node (node (lf 5435957257) (lf 1144021519279570988) (lf 5435957257) (lf 5435957257)) (node (lf 66524816023593) (lf 6715389548831227346974) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120967257) (lf 9372026958916594040896) (lf 8120967257) (lf 8120967257)) (node (lf 17114816755) (lf 1153049061915164752) (lf 17114816755) (lf 17114816755))) (node (node (lf 10551960982613777399822) (lf 1144037463741677664) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 7084369471799921393704) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 122606955495466) (lf 1892515) (lf 1892515)) (lf 3277077)) (node (node (lf 57728185999397) (lf 7379535378184181071888) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311039013001) (lf 8855364991469339918380) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108474212521) (lf 8707800026287440527368) (lf 128108474212521) (lf 128108474212521)) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1008885487811264528) (lf 1400875) (lf 1400875)) (node (lf 12249052440094493458500) (lf 105565599039546) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040943819) (lf 7674593222366639472676) (lf 16040943819) (lf 16040943819))) (node (node (lf 7379454317793297612932) (lf 774708756306296856) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 133603213631667) (lf 837753098675372056) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745107) (lf 8855446061760190873654) (lf 1745107) (lf 1745107)) (node (lf 1153054011731837136) (lf 1062950674377441336) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1243039678052057092) (lf 16107724912) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 67624059232307) (lf 819741998700740638) (lf 67624059232307) (lf 67624059232307)) (node (lf 104576584825608356753915930) (lf 1144037459110920268) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358985975)) (node (node (lf 352291) (lf 711647911062257680) (lf 352291) (lf 352291)) (node (lf 42336097181701) (lf 927833887450169384) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443580645) (lf 17181597756) (lf 16443580645) (lf 16443580645)) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (node (lf 7315234859) (lf 6862900447727854010392) (lf 7315234859) (lf 7315234859)) (node (lf 131405666967695) (lf 139650862661696) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994218402152620) (lf 1044925280483246116) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1417361) (lf 13087522846) (lf 1417361) (lf 1417361)) (node (lf 93696104730989123407855638) (lf 8265042148516679974936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974937) (lf 1080966172667117626) (lf 974937) (lf 974937)) (node (lf 16443662549) (lf 140750239547452) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282224791) (lf 1080971125435793466) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 8265006123018195828766) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 855758701561626632) (lf 2089183) (lf 2089183)) (lf 17248952513)) (node (node (lf 1026915284114751620) (lf 9371702673355143708688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 102266124582956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 7231862342004387381256) (lf 6912794663) (lf 6912794663)) (lf 3227955))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 12819193999) (lf 756688308335345688) (lf 12819193999) (lf 12819193999)) (node (lf 44535523123217) (lf 123159530176596) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194319) (lf 7010591501604692099110) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 11544059948) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925158) (lf 8855446045267516456984) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827015) (lf 900825486644019264) (lf 1827015) (lf 1827015)) (node (lf 13872496543863466164280) (lf 140753863868476) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563877001) (lf 116559171977292) (lf 14563877001) (lf 14563877001)) (node (lf 140200686117047) (lf 94569274638376) (lf 140200686117047) (lf 140200686117047)) (node (lf 942183) (lf 1004417077119418404) (lf 942183) (lf 942183)) (lf 3383707)) (node (node (lf 2751782949) (lf 113259361976336) (lf 2751782949) (lf 2751782949)) (node (lf 99135754527523827993837576) (lf 837764096744439852) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642281) (lf 882780298319200264) (lf 66528037642281) (lf 66528037642281)) (lf 3375425))) (node (node (node (lf 79790579942186610048679940) (lf 878285499884830736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7583834157) (lf 113259898847256) (lf 7583834157) (lf 7583834157)) (node (lf 123709085573321) (lf 864791189114060854) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 1062942977796046890) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14026940559) (lf 12483584058) (lf 14026940559) (lf 14026940559)) (node (lf 11511308769138242404392) (lf 8264916051025648255006) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120901657) (lf 1008916274136842312) (lf 8120901657) (lf 8120901657)) (node (lf 16846250171) (lf 8781713156148537688168) (lf 16846250171) (lf 16846250171))) (node (node (lf 12819095703) (lf 5829855753602429288464) (lf 12819095703) (lf 12819095703)) (node (lf 4362592313) (lf 7084387486198430908456) (lf 4362592313) (lf 4362592313)) (node (lf 1990851) (lf 1004417077522071594) (lf 1990851) (lf 1990851)) (lf 3424537)) (node (node (lf 7046766601) (lf 9371783738148436525072) (lf 7046766601) (lf 7046766601)) (node (lf 7969930299079227113608) (lf 9371900847131911159852) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8855486620552901755048) (lf 8707908112678497615880) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457357)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 10994736873683535806474) (lf 8265069165716397735952) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12249124504285802504260) (lf 116560715481146) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1941613) (lf 7674611236765148987428) (lf 1941613) (lf 1941613))) (node (node (lf 2885804043) (lf 819744752580083736) (lf 2885804043) (lf 2885804043)) (node (lf 1089973376620322978) (lf 8855274908481676066840) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1744981) (lf 1144014369366933558) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 8707718987882426777656) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677910023) (lf 1597560) (lf 1677910023) (lf 1677910023)) (node (lf 105015911276715) (lf 9371765731446508404766) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056403) (lf 8265096221399022469198) (lf 2056403) (lf 2056403)) (lf 140204310388927)) (node (node (lf 1400995) (lf 711647914015047696) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 92367030419496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 140751649931332) (lf 15906676933) (lf 15906676933)) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3162479) (lf 13221568645) (lf 13221568645)) (node (lf 4094009381) (lf 8264852997332330070040) (lf 4094009381) (lf 4094009381)) (node (lf 8781650092566125297862) (lf 13422755912) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438291535) (lf 8707718976887310499876) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 17043571204107) (lf 900827138461597726) (lf 17043571204107) (lf 17043571204107)) (node (lf 101717107957927) (lf 1008889885857775640) (lf 101717107957927) (lf 101717107957927)) (node (lf 974919) (lf 927843785873408058) (lf 974919) (lf 974919)) (node (lf 8523817079) (lf 140750642249788) (lf 8523817079) (lf 8523817079))) (node (node (lf 13745439023113) (lf 1008911880586788928) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211743) (lf 900806794946347038) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517712) (lf 1004417075240370184) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162371)) (node (node (lf 10847144904496058220550) (lf 774698305845559312) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503843527) (lf 113261241024556) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 1153011673687425032) (lf 15638257831) (lf 15638257831)) (lf 3178809))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (node (lf 16040583335) (lf 6862963498122637312024) (lf 16040583335) (lf 16040583335)) (node (lf 53331750395977) (lf 131956428636256) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452495) (lf 1062940778772791334) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671480967) (lf 878301994438541356) (lf 10671480967) (lf 10671480967)) (node (lf 1515577) (lf 9372026936926361485336) (lf 1515577) (lf 1515577)) (node (lf 2023575) (lf 105561169952832) (lf 2023575) (lf 2023575)) (node (lf 13872496542763149099064) (lf 1153035866567475262) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2080595987) (lf 13087211596) (lf 2080595987) (lf 2080595987)) (node (lf 105015911309471) (lf 109962437656616) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892581) (lf 140752454975524) (lf 1892581) (lf 1892581)) (lf 3293449)) (node (node (lf 3825541159) (lf 9664659472) (lf 3825541159) (lf 3825541159)) (node (lf 128107132035271) (lf 8265042159511796252716) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751456828358694338600) (lf 140746615652360) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3547567))) (node (node (node (lf 79791760605869320014209028) (lf 878296495001272336) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7583637521) (lf 10201530392) (lf 7583637521) (lf 7583637521)) (node (lf 132505178595473) (lf 864791192066850870) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107241) (lf 8560172049193664806954) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187977) (lf 12886237248) (lf 1187977) (lf 1187977)) (node (lf 106115288604825) (lf 102265185058846) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272265) (lf 8855365006862502707272) (lf 15101272265) (lf 15101272265)) (lf 17248985325)) (node (node (lf 1302673) (lf 684626313297985552) (lf 1302673) (lf 1302673)) (node (lf 141300197744825) (lf 9371783751342576058408) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 1098994318964588586) (lf 1876069) (lf 1876069)) (lf 3359007)) (node (node (lf 101716168335497) (lf 8265006115321614434320) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443753096) (lf 1080958476622889004) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925227) (lf 140747018305550) (lf 1925227) (lf 1925227)) (lf 3457359))))) (node (node (node (node (node (lf 90119) (lf 3424597) (lf 90119) (lf 90119)) (node (lf 128104447385737) (lf 7822320286348798918672) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772278987) (lf 12214435894) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 17180360724) (lf 7449960491) (lf 7449960491))) (node (node (lf 92919001391241) (lf 1008913528579162128) (lf 92919001391241) (lf 92919001391241)) (node (lf 1369155863667081232) (lf 7600878297068635340824) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 1008921229322158224) (lf 9371846809433940754486) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419363537) (lf 1153051258388316202) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3422740499) (lf 1335372) (lf 3422740499) (lf 3422740499)) (node (lf 864792845495894168) (lf 116558836432926) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761883) (lf 8855446071655795523656) (lf 761883) (lf 761883)) (lf 17181868268)) (node (node (lf 1843353) (lf 6198817656675055681552) (lf 1843353) (lf 1843353)) (node (lf 565315) (lf 8265006128515753967656) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1004417078461595704) (lf 7852630117) (lf 7852630117)) (lf 3522847))) (node (node (node (lf 1597587) (lf 3162467) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 1080943083460100112) (lf 129205167038635) (lf 129205167038635)) (node (lf 100948774286038799349235726) (lf 109964048269376) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177963) (lf 7010591500505180471332) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624270987) (lf 107212585238552) (lf 13624270987) (lf 13624270987)) (node (lf 34638441930803) (lf 7600923333064909127704) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704738771141) (lf 9371810782835944980538) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315699) (lf 9002947957855609290808) (lf 16846315699) (lf 16846315699))) (node (node (lf 84022336846697872777953286) (lf 878307492667850806) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 137451705688234) (lf 8264979101420431556638) (lf 137451705688234) (lf 137451705688234)) (node (lf 6241820749) (lf 1080987063925211232) (lf 6241820749) (lf 6241820749)) (lf 9408965512754617893054)) (node (node (lf 10773348921001831055364) (lf 7379454313390888255504) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1026930679425286276) (lf 8855446054063609479208) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 140753059438696) (lf 1892455) (lf 1892455)) (lf 3326251))) (node (node (node (lf 1006706695) (lf 3195253) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 6715371531134182948888) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 16107044940) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 8560226089090658467876) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 43432789794827) (lf 107212987891742) (lf 43432789794827) (lf 43432789794827)) (node (lf 105015642841239) (lf 8265069170114444247064) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827033) (lf 1080966173204283450) (lf 1827033) (lf 1827033)) (node (lf 17114783975) (lf 1062977062656868412) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560988180) (lf 109964249628744) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823216705567) (lf 1144001175227039774) (lf 69823216705567) (lf 69823216705567)) (node (lf 17248821465) (lf 116009885581332) (lf 17248821465) (lf 17248821465)) (lf 3260675)) (node (node (lf 100616656707719) (lf 774698308798349328) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874309) (lf 139649520484396) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 7674611221371986198536) (lf 15503777959) (lf 15503777959)) (lf 3178813))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 130853293572238) (lf 774702706844860440) (lf 130853293572238) (lf 130853293572238)) (node (lf 62127843418129) (lf 17046683768) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 8707664936990316838954) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 1008913530458210348) (lf 1187857) (lf 1187857)) (node (lf 66524279136297) (lf 8264898036627138740254) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901717) (lf 9371873836529263165504) (lf 8120901717) (lf 8120901717)) (node (lf 2056435) (lf 1153051260133146692) (lf 2056435) (lf 2056435))) (node (node (lf 1302559) (lf 1080987068958376032) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 131952670539816) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 950357389318963242) (lf 1925351) (lf 1925351)) (lf 3457297)) (node (node (lf 3825541157) (lf 8264961079325340647440) (lf 3825541157) (lf 3825541157)) (node (lf 119310502109321) (lf 94566053675052) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108608430249) (lf 8707745983091911983112) (lf 128108608430249) (lf 128108608430249)) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 1044928033423917192) (lf 9371846788543219826704) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162629) (lf 131953610063926) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 747687702123823140) (lf 15906726091) (lf 15906726091))) (node (node (lf 6198790635083801870468) (lf 1144021517400522768) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11289920813158002606098) (lf 819738703118647320) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1080987069898621072) (lf 8265069186607118663734) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419314385) (lf 1153035865762168882) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 46730922074117) (lf 15033983072) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638710399019) (lf 139648580960286) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007691) (lf 1080977167783411788) (lf 1007691) (lf 1007691)) (lf 14093884496544902398014)) (node (node (lf 1008911880251703440) (lf 6862900443329807499280) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1663171) (lf 7822320299542938452008) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 122609505796156) (lf 7852564517) (lf 7852564517)) (lf 3260709))) (node (node (node (lf 2483101701) (lf 3228009) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 6346391613663047041048) (lf 1417261) (lf 1417261)) (node (lf 131405666967755) (lf 123158187999296) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823917) (lf 855774093315112996) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1417355) (lf 10603487262) (lf 1417355) (lf 1417355)) (node (lf 34638307680295) (lf 900803493458673688) (lf 34638307680295) (lf 34638307680295)) (node (lf 134154714497220) (lf 9371846811632964010042) (lf 134154714497220) (lf 134154714497220)) (node (lf 66528306045013) (lf 1153051259327840312) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671546515) (lf 878307492936286266) (lf 10671546515) (lf 10671546515)) (node (lf 1423172670715281452) (lf 7379562407478526738462) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 778271) (lf 1004392885984198664) (lf 778271) (lf 778271)) (lf 141304358904033)) (node (node (lf 1026915284316102818) (lf 8264898028930557345808) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5302198343) (lf 9372026945722454507560) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 6125057697579801018376) (lf 7047274535) (lf 7047274535)) (lf 3309873))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (node (lf 12819194023) (lf 756688305382555672) (lf 12819194023) (lf 12819194023)) (node (lf 44535523155985) (lf 131955220676686) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194343) (lf 8781713118765142343716) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961593097067773902854) (lf 1008913530189774888) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 105015642742935) (lf 8855392002071987912728) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728711) (lf 7600959383852160712768) (lf 1728711) (lf 1728711)) (node (lf 66528440393833) (lf 1099008059235991612) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416393367) (lf 1080973874818842696) (lf 12416393367) (lf 12416393367)) (node (lf 12953575611) (lf 9371954882630858309662) (lf 12953575611) (lf 12953575611)) (node (lf 876645) (lf 1004403882979688484) (lf 876645) (lf 876645)) (lf 3350935)) (node (node (lf 127005875298439) (lf 105562780467216) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874249) (lf 819749698234925100) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 7010591485112017682440) (lf 66527500755017) (lf 66527500755017)) (lf 3309885))) (node (node (node (lf 40133852274697) (lf 3506559) (lf 40133852274697) (lf 40133852274697)) (node (lf 3020234769) (lf 105563317338136) (lf 3020234769) (lf 3020234769)) (node (lf 62128917192721) (lf 8855274924974350483510) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913489) (lf 1153022671085568042) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023080250851336) (lf 12215148598) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 66524816023577) (lf 7379472335485979164702) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288921) (lf 1144019866925072448) (lf 6510288921) (lf 6510288921)) (node (lf 17114816747) (lf 8781713142954398154832) (lf 17114816747) (lf 17114816747))) (node (node (lf 10551960982613777367054) (lf 131954482544752) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9371810785588751548574) (lf 8264961092519480180776) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1990891) (lf 950363986388828202) (lf 1990891) (lf 1990891)) (lf 3293461)) (node (node (lf 57727112224777) (lf 837748700628860944) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 8265096202707324796972) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789159081) (lf 8781587002582412951560) (lf 132506789159081) (lf 132506789159081)) (lf 3375437)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 58827831861259) (lf 1080943082922934288) (lf 58827831861259) (lf 58827831861259)) (node (lf 12249124497688531386436) (lf 109963645616186) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040943787) (lf 8560036937906308562980) (lf 16040943787) (lf 16040943787))) (node (node (lf 7379454317793767399558) (lf 878296495538143256) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 133602945163411) (lf 7600896311467144855576) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728707) (lf 1008906380142968886) (lf 1728707) (lf 1728707)) (node (lf 1153054011731804368) (lf 140749836877880) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1243039678253408260) (lf 983075) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 34638576115755) (lf 7822239229252087496734) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827019) (lf 131949449314380) (lf 1827019) (lf 1827019)) (lf 141304358985967)) (node (node (lf 417827) (lf 7600770206279531741200) (lf 417827) (lf 417827)) (node (lf 55531042086981) (lf 954855485617045544) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241477) (lf 17181696060) (lf 15638241477) (lf 15638241477)) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3195245) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898341) (lf 7084261376612771282968) (lf 33538124898341) (lf 33538124898341)) (node (lf 113813078204559) (lf 13422395464) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 1062939679261163556) (lf 1957999) (lf 1957999))) (node (node (lf 1417349) (lf 878304192522305566) (lf 1417349) (lf 1417349)) (node (lf 93696104703966975552176150) (lf 900803496411463704) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 729111) (lf 102262635069498) (lf 729111) (lf 729111)) (node (lf 16443547861) (lf 936856480001851452) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282159239) (lf 107214866939962) (lf 12282159239) (lf 12282159239)) (node (lf 35738356244535) (lf 8855301933377975222302) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826975) (lf 936823494854443016) (lf 1826975) (lf 1826975)) (lf 17248821441)) (node (node (lf 1368103) (lf 94567664025616) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 105564659515436) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 7674584199774221926408) (lf 16040927463) (lf 16040927463)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 16040583339) (lf 9371702677753190219800) (lf 16040583339) (lf 16040583339)) (node (lf 62128917192783) (lf 131955623329876) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773485263) (lf 7674674288259443916838) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13892722831) (lf 11543273516) (lf 13892722831) (lf 13892722831)) (node (lf 9076626847213796245654) (lf 1008889887468552216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023647) (lf 927847081589702720) (lf 2023647) (lf 2023647)) (node (lf 13872496543863466033208) (lf 1153029269497610302) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14564139161) (lf 116561319460940) (lf 14564139161) (lf 14564139161)) (node (lf 12953575583) (lf 100066832859176) (lf 12953575583) (lf 12953575583)) (node (lf 942187) (lf 1044957720103157796) (lf 942187) (lf 942187)) (lf 3178761)) (node (node (lf 31338833174565) (lf 116557896908816) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877768) (lf 9371783753541599313964) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 936823494652952584) (lf 66527500509225) (lf 66527500509225)) (lf 3440961))) (node (node (node (lf 79791760605864921497911300) (lf 734173610343907344) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583670289) (lf 116558433779736) (lf 7583670289) (lf 7583670289)) (node (lf 132505178595529) (lf 7600923349557583544374) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584194665) (lf 1098971775351881770) (lf 7584194665) (lf 7584194665))) (node (node (lf 9731956873) (lf 12482797626) (lf 9731956873) (lf 9731956873)) (node (lf 106115288719529) (lf 8855211861385427648542) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272277) (lf 1080973869248512072) (lf 15101272277) (lf 15101272277)) (node (lf 17249034485) (lf 1153052362060709992) (lf 17249034485) (lf 17249034485))) (node (node (lf 12819095695) (lf 6198790635077291409424) (lf 12819095695) (lf 12819095695)) (node (lf 4362575929) (lf 837761894768394280) (lf 4362575929) (lf 4362575929)) (node (lf 1990819) (lf 1044951123436044330) (lf 1990819) (lf 1990819)) (lf 3473689)) (node (node (lf 101716168335525) (lf 7379562399781945344016) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560226109437932765320) (lf 8855446056262632734764) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1049465172316979368) (lf 1153051256106614792) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359055)))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 8855364976076177129488) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 123157785346106) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 8560054952304818077732) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171595) (lf 878301993096364056) (lf 1171595) (lf 1171595)) (node (lf 1089971177395601554) (lf 837753101628162072) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 864793388137316410) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896947) (lf 8781505964177399201848) (lf 7986896947) (lf 7986896947))) (node (node (lf 3691192343) (lf 17046683683) (lf 3691192343) (lf 3691192343)) (node (lf 138001528610987) (lf 7084387480700872769566) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056395) (lf 8855446074954330406990) (lf 2056395) (lf 2056395)) (lf 9445881521099734106334)) (node (node (lf 1466531) (lf 9371657637358869921808) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 1144006672785178664) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 140752455237700) (lf 15906676901) (lf 15906676901)) (lf 3326247))) (node (node (node (lf 1351813) (lf 3211631) (lf 1351813) (lf 1351813)) (node (lf 7315234853) (lf 8855148807692109463576) (lf 7315234853) (lf 7315234853)) (node (lf 8191291231262545068174) (lf 139651399532616) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584177088541573222) (lf 7674728330355460833316) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 43431850270731) (lf 107212987531294) (lf 43431850270731) (lf 43431850270731)) (node (lf 135802102669491) (lf 1080947480969445400) (lf 135802102669491) (lf 135802102669491)) (node (lf 581655) (lf 8265096210403906191418) (lf 581655) (lf 581655)) (node (lf 8121147447) (lf 1044949469739221052) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759285257) (lf 1008913531800387648) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956087) (lf 9371846796239801221150) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457348696) (lf 140751649439752) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3187075)) (node (node (lf 88859811120682653817520134) (lf 7600833256674315042832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893165191) (lf 116559775957036) (lf 13893165191) (lf 13893165191)) (node (lf 16577847527) (lf 6789149491433807593480) (lf 16577847527) (lf 16577847527)) (lf 3211577))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 16040386703) (lf 7600833261072361553944) (lf 16040386703) (lf 16040386703)) (node (lf 62127843418185) (lf 15033368672) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718439) (lf 1098969576328626214) (lf 17114718439) (lf 17114718439))) (node (node (lf 113810124955783) (lf 837764092583575587) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737953558569) (lf 1143997876692516888) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002143725928598) (lf 1144019866924712000) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2056315) (lf 8707800059272789360708) (lf 2056315) (lf 2056315))) (node (node (lf 2080595979) (lf 139651063988300) (lf 2080595979) (lf 2080595979)) (node (lf 140200551866551) (lf 11274911784) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925349) (lf 950352991003951142) (lf 1925349) (lf 1925349)) (lf 3326217)) (node (node (lf 2751782921) (lf 139647641436176) (lf 2751782921) (lf 2751782921)) (node (lf 114912455614601) (lf 8855337969871575646252) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487591464) (lf 7231979435594699227144) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3195205))) (node (node (node (lf 110511187370119) (lf 10939924496) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583834129) (lf 139648178307096) (lf 7583834129) (lf 7583834129)) (node (lf 132506252353737) (lf 9371810780636921724982) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363565) (lf 8707800044979138199594) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14026940553) (lf 12885450816) (lf 14026940553) (lf 14026940553)) (node (lf 864792845495894168) (lf 105563719991326) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14564270233) (lf 927851482454802504) (lf 14564270233) (lf 14564270233)) (lf 140754267570412)) (node (node (lf 1581215) (lf 7822104113566684741648) (lf 1581215) (lf 1581215)) (node (lf 17248559295) (lf 7379562412976084877352) (lf 17248559295) (lf 17248559295)) (node (lf 7315726437) (lf 140751649718314) (lf 7315726437) (lf 7315726437)) (lf 3408159)) (node (node (lf 128105521160359) (lf 8855301925681393827856) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 9372026947921477763116) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 8781695092272004923406) (lf 7449976939) (lf 7449976939)) (lf 3539279))))) (node (node (node (node (node (lf 155655) (lf 3473749) (lf 155655) (lf 155655)) (node (lf 128105521160329) (lf 8265042144118633463824) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893197963) (lf 113261912113206) (lf 13893197963) (lf 13893197963)) (node (lf 7181262891) (lf 140751447654420) (lf 7181262891) (lf 7181262891))) (node (node (lf 110511187435657) (lf 1080953530431176720) (lf 110511187435657) (lf 110511187435657)) (node (lf 1466419) (lf 7822239225953552613400) (lf 1466419) (lf 1466419)) (node (lf 1080978823360086160) (lf 1008906378532192310) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419347177) (lf 1153022671622438962) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013723795) (lf 1597516) (lf 12013723795) (lf 12013723795)) (node (lf 105565532782744) (lf 123155906297886) (lf 105565532782744) (lf 105565532782744)) (node (lf 680011) (lf 9372026963314640552008) (lf 680011) (lf 680011)) (lf 2089087)) (node (node (lf 1581201) (lf 6346391609265000529936) (lf 1581201) (lf 1581201)) (node (lf 581699) (lf 8855301938875533361192) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 140751649833016) (lf 7315693637) (lf 7315693637)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 9372026932528314974224) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 12885524544) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873069) (lf 7674674287159932289060) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624500363) (lf 1144003925751349272) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 8265006119719660945432) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098997070630109380) (lf 7822320309438543102010) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9224480056519836713138) (lf 1153035866164822072) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 1008906378532012067) (lf 10268893331) (lf 10268893331)) (node (lf 137451504287914) (lf 8855274911780210950174) (lf 137451504287914) (lf 137451504287914)) (node (lf 794719) (lf 9372026976508780085344) (lf 794719) (lf 794719)) (lf 17249067249)) (node (node (lf 10773348923200854310916) (lf 756683907336044560) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670170696942895236) (lf 1008898683561574440) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 140753462091886) (lf 7449944167) (lf 7449944167)) (lf 3178801))) (node (node (node (lf 2617319431) (lf 3228021) (lf 2617319431) (lf 2617319431)) (node (lf 15906218155) (lf 6862945483724127797272) (lf 15906218155) (lf 15906218155)) (node (lf 44535523156041) (lf 983116) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194347) (lf 8707800041680603316260) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961376916589078724614) (lf 1144021518340046878) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 135802505322675) (lf 927825094175735832) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777863) (lf 9372026955618059157562) (lf 1777863) (lf 1777863)) (node (lf 17114783927) (lf 1071984262045827132) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330573028832560988168) (lf 1008916274136809507) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823216672799) (lf 954849990474891294) (lf 69823216672799) (lf 69823216672799)) (node (lf 17248821457) (lf 1004393987374891044) (lf 17248821457) (lf 17248821457)) (lf 3293443)) (node (node (lf 127005875314855) (lf 9371720687753653223440) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120437257) (lf 7822239236948668891180) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 8560054936911655288840) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195197))) (node (node (node (lf 13745036271623) (lf 3408255) (lf 13745036271623) (lf 13745036271623)) (node (lf 130854635782286) (lf 9371720692151699734552) (lf 130854635782286) (lf 130854635782286)) (node (lf 62128917192777) (lf 7084387493895012302902) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 828755793951522858) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140973577) (lf 94568939716652) (lf 1140973577) (lf 1140973577)) (node (lf 66524279136281) (lf 9371702681051725103134) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385241) (lf 1008911877701107776) (lf 5973385241) (lf 5973385241)) (node (lf 2056427) (lf 8707908152260916215888) (lf 2056427) (lf 2056427))) (node (node (lf 10551960965571011592206) (lf 123156242038880) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325175) (lf 11275272232) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 950360687853895722) (lf 1990887) (lf 1990887)) (lf 3522833)) (node (node (lf 2751766537) (lf 8855256889685120040976) (lf 2751766537) (lf 2751766537)) (node (lf 128106595131529) (lf 1144008871808434220) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 1153029265873731592) (lf 132506789388489) (lf 132506789388489)) (lf 3375433)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 1044936279962468488) (lf 927820693310636048) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59929625468997) (lf 12214796342) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726059) (lf 7010510435711887654948) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379382255801213173892) (lf 878288798956634136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11289920815357025861650) (lf 9371765728147973521432) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728595) (lf 9371873831031705026614) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 855785088431390776) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1243006692703223812) (lf 16107044899) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 33539064487979) (lf 6863008537417445982238) (lf 33539064487979) (lf 33539064487979)) (node (lf 614427) (lf 1144027563506122828) (lf 614427) (lf 614427)) (lf 14093884496544365527102)) (node (node (lf 303139) (lf 7084261372214724771856) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 900812292504485928) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 129756532932668) (lf 6778560549) (lf 6778560549)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 3020251173) (lf 86871619387416) (lf 3020251173) (lf 3020251173)) (node (lf 114912858300559) (lf 131954281152576) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177901) (lf 882795691481989156) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187973) (lf 10940039198) (lf 1187973) (lf 1187973)) (node (lf 30239992635415) (lf 7600959361861928157208) (lf 30239992635415) (lf 30239992635415)) (node (lf 729171) (lf 954865381221695546) (lf 729171) (lf 729171)) (node (lf 1675403390463279188) (lf 936853181466918972) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 12282159251) (lf 954870335869190202) (lf 12282159251) (lf 12282159251)) (node (lf 173726931304492) (lf 864777994974527518) (lf 173726931304492) (lf 173726931304492)) (node (lf 1843423) (lf 1004393985495842824) (lf 1843423) (lf 1843423)) (lf 141304358904001)) (node (node (lf 8412490009117514285188) (lf 8855193839290336739344) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6912860231) (lf 1144006672785539112) (lf 6912860231) (lf 6912860231)) (node (lf 7449927719) (lf 6789140484234552836104) (lf 7449927719) (lf 7449927719)) (lf 3162419))) (node (node (node (lf 4765048839) (lf 3375481) (lf 4765048839) (lf 4765048839)) (node (lf 11476983951) (lf 7822176175558769311768) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412361) (lf 13825409102) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735759) (lf 9003074047650059616292) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9731956875) (lf 1144021519011135528) (lf 9731956875) (lf 9731956875)) (node (lf 135802505322663) (lf 954846691940007960) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023635) (lf 8265042170506912530496) (lf 2023635) (lf 2023635)) (node (lf 66528306077753) (lf 140753326932028) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715094462601) (lf 109964249989192) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200686117051) (lf 1080950780041494558) (lf 140200686117051) (lf 140200686117051)) (node (lf 942181) (lf 116009483075620) (lf 942181) (lf 942181)) (lf 3449251)) (node (node (lf 8486322021408760414342) (lf 109960827043856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877828) (lf 7822257251347178405932) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500738633) (lf 7674674271766769500168) (lf 66527500738633) (lf 66527500738633)) (lf 3277119))) (node (node (node (lf 40134926016521) (lf 3539327) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583670313) (lf 109961363914776) (lf 7583670313) (lf 7583670313)) (node (lf 101553901350691461298454544) (lf 837769594302578742) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211049) (lf 936842186350624810) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731956873) (lf 13087719478) (lf 9731956873) (lf 9731956873)) (node (lf 66524279021593) (lf 774706002426953758) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120901705) (lf 927851479636213832) (lf 8120901705) (lf 8120901705)) (node (lf 17114816699) (lf 1153051260938453072) (lf 17114816699) (lf 17114816699))) (node (node (lf 86441664369572064459407374) (lf 1144046259834699888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 819747499211669544) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 950367284923760682) (lf 1925315) (lf 1925315)) (lf 3277079)) (node (node (lf 3825541129) (lf 8264979093723850162192) (lf 3825541129) (lf 3825541129)) (node (lf 128107668906121) (lf 8855392013067104190508) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110461640) (lf 9002947931467330224136) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391821)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 10994520700901422022666) (lf 79172890886160) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12249124504285802504266) (lf 12482871354) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15772246187) (lf 8707610890496253411364) (lf 15772246187) (lf 15772246187))) (node (node (lf 7379454317793767399556) (lf 10939990040) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 133603213598867) (lf 7822257240352062128152) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990867) (lf 9371954895824997842998) (lf 1990867) (lf 1990867)) (node (lf 1153054011597586640) (lf 7231979461982978293816) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1237015) (lf 1335416) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 8264961087021922041886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056415) (lf 1144046255204073548) (lf 2056415) (lf 2056415)) (lf 141304358953151)) (node (node (lf 1351843) (lf 8264852992934283558928) (lf 1351843) (lf 1351843)) (node (lf 46734412128261) (lf 1008898681950797864) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241445) (lf 950373883335802942) (lf 15638241445) (lf 15638241445)) (lf 3227943))) (node (node (node (lf 1122437) (lf 3244397) (lf 1122437) (lf 1122437)) (node (lf 59926403964965) (lf 7379409281792660979736) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717199) (lf 123158724870216) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574799) (lf 1071946878650122276) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 94567664795780) (lf 864780749256523806) (lf 94567664795780) (lf 94567664795780)) (node (lf 93696104730989123407757334) (lf 9371846792941266337816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680007) (lf 1144016568389828666) (lf 680007) (lf 680007)) (node (lf 134706416615636) (lf 1044942872669356092) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 6715326495144419672198) (lf 107215269232704) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356244511) (lf 864777997927317534) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 950373879711924232) (lf 1843297) (lf 1843297)) (lf 141303419248833)) (node (node (lf 10846928731713944436742) (lf 6715389541134645952528) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15503794375) (lf 109962706092076) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 8560027915313891016712) (lf 16577798375) (lf 16577798375)) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (node (lf 16040419471) (lf 94568200896536) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412305) (lf 14228062292) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718443) (lf 8560118003799113007142) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480971) (lf 13087637548) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651826838) (lf 9371954879332323426328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023623) (lf 1008911876090331200) (lf 2023623) (lf 2023623)) (node (lf 113643491687329514818043960) (lf 8560226103384309628990) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 119309428007049) (lf 123158389325900) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114341567) (lf 102265856147496) (lf 17114341567) (lf 17114341567)) (node (lf 942147) (lf 1062965521542905892) (lf 942147) (lf 942147)) (lf 3211529)) (node (node (lf 22542605918217) (lf 123154966773776) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 900814488574951468) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487820840) (lf 1044909887320457224) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3506497))) (node (node (node (lf 79791760605869319544422404) (lf 878288798419763216) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4362412049) (lf 123155503644696) (lf 4362412049) (lf 4362412049)) (node (lf 114912858284177) (lf 7822284278442500816950) (lf 114912858284177) (lf 114912858284177)) (node (lf 7584194641) (lf 140748897353770) (lf 7584194641) (lf 7584194641))) (node (node (lf 114908697059465) (lf 13087752250) (lf 114908697059465) (lf 114908697059465)) (node (lf 106115288719513) (lf 774706005379743774) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564368585) (lf 109959216463944) (lf 14564368585) (lf 14564368585)) (lf 17249034477)) (node (node (lf 999903581552427150) (lf 83572547584016) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1441187619047702584) (lf 8264979106917989695528) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1597603) (lf 1062965521945559082) (lf 1597603) (lf 1597603)) (lf 3490073)) (node (node (lf 92919941079177) (lf 864770298393133072) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262138234951729288) (lf 1008900882584829996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992019110232232) (lf 8707691943194918322190) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3408207)))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 8855446040869469945872) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806735) (lf 131953878499386) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429734148749317144620) (lf 8707628904894762926116) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1400971) (lf 864780748853870616) (lf 1400971) (lf 1400971)) (node (lf 1089973376418857106) (lf 9371783742546483036184) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726248130400632900) (lf 8265006138411358617658) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 1153029269094957112) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080563219) (lf 17046986878) (lf 2080563219) (lf 2080563219)) (node (lf 138001260109995) (lf 7379535385880762466334) (lf 138001260109995) (lf 138001260109995)) (node (lf 137453853360330) (lf 9371954909019137376334) (lf 137453853360330) (lf 137453853360330)) (lf 9445881521099733975230)) (node (node (lf 10773096719422698307588) (lf 92368640737296) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 117111478853765) (lf 927833890268758056) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 1062972121565462608) (lf 16443547845) (lf 16443547845)) (lf 3162411))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (node (lf 7315365933) (lf 711652312061558808) (lf 7315365933) (lf 7315365933)) (node (lf 8781650092566125297806) (lf 13825065036) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503521126143666995278) (lf 8560172045895129923620) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 17043571204103) (lf 954870333990141982) (lf 17043571204103) (lf 17043571204103)) (node (lf 105015777091751) (lf 83570937397272) (lf 105015777091751) (lf 105015777091751)) (node (lf 974871) (lf 8855446063959214129210) (lf 974871) (lf 974871)) (node (lf 8523800631) (lf 1062963868517138492) (lf 8523800631) (lf 8523800631))) (node (node (lf 48932092846101) (lf 1080971125838446656) (lf 48932092846101) (lf 48932092846101)) (node (lf 69823350956063) (lf 927828389892030494) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348688) (lf 140752454746120) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195139)) (node (node (lf 12282306727) (lf 7822194185559232315408) (lf 12282306727) (lf 12282306727)) (node (lf 8486430125394151096454) (lf 123156845821996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 7674593206973476683784) (lf 16040911047) (lf 16040911047)) (lf 3277113))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 16040583311) (lf 7822194189957278826520) (lf 16040583311) (lf 16040583311)) (node (lf 44535388905489) (lf 139653010145376) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040911055) (lf 140748628918310) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706439) (lf 954857689941966892) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558553) (lf 92369580261406) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 8265069192104676802624) (lf 1777753) (lf 1777753)) (node (lf 8523833459) (lf 1153035866970128452) (lf 8523833459) (lf 8523833459))) (node (node (lf 3959676955) (lf 1008919579315667022) (lf 3959676955) (lf 3959676955)) (node (lf 12819325087) (lf 113260972589096) (lf 12819325087) (lf 12819325087)) (node (lf 1990885) (lf 1004403883113906214) (lf 1990885) (lf 1990885)) (lf 3162383)) (node (node (lf 7046766631) (lf 6863008529720864587792) (lf 7046766631) (lf 7046766631)) (node (lf 128106595147913) (lf 927836086473424940) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205353373736) (lf 7674701293364533772296) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3227973))) (node (node (node (lf 110512261111943) (lf 13087408144) (lf 110512261111943) (lf 110512261111943)) (node (lf 1369129474045837328) (lf 6863008534118911098904) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 123709085524113) (lf 8265042165009354391606) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192107217) (lf 1153035865225297962) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1712273) (lf 13087801408) (lf 1712273) (lf 1712273)) (node (lf 105565532897448) (lf 109961766567966) (lf 105565532897448) (lf 105565532897448)) (node (lf 761939) (lf 8265096218100487585864) (lf 761939) (lf 761939)) (lf 17181917428)) (node (node (lf 1843359) (lf 8264825971336519286800) (lf 1843359) (lf 1843359)) (node (lf 17248559289) (lf 864783492532666408) (lf 17248559289) (lf 17248559289)) (node (lf 7852597349) (lf 140752455024682) (lf 7852597349) (lf 7852597349)) (lf 3440927)) (node (node (lf 128104447402121) (lf 864770301345923088) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 102266795671606) (lf 5302231115) (lf 5302231115)) (node (lf 8255283307) (lf 140748897206292) (lf 8255283307) (lf 8255283307)) (lf 3293521))))))
set_option maxRecDepth 524288 in
private def p29346 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdcc13f82f305e213cc26088090ea61d8c07641b3807a153a027c21b013620e2007c74305620abc6e5804f003e003c7da8dbf1b8a064c0d581d1032e080c6f481b30b5a157c0dc82a305391d0e027800f0a9f06ac0cb820f0b2e06ca158c04f0132003c7da8dc503261ac40cb82b0855f013c04c800f1f6a37140c986b1032e0abc158c7950e821e8410d86011ed90abe04c82af009e003c7da8dbf1b8a064c35881ab03a2065c0dc81bb1ea60a8c15382ad000e36a46e78ddf01ae080c12f8de91bda19bc302821b0f3e1e843d1873d0e821d0c3d3883d0f660a0431e836f0e0e0db4184828f0d3606cc2d08dee855f3ed46df8dc503261ac40d581d10aa2154c2d6821b1bd21e843d182030e821d0c6e787950f660aba027cfb51b7e37140c981ab03a23efc6e58fc50f421e8c3a087430f2a1ecc02785530b5a37a41018dcf055f0a9c7b581b6809f3ed47df8dcb1f8a1e8c3a187b30f421d0441e87950f3e1cf441487a71b7e37140c986b10356074469c8d35037206ec7a982a3054e0ab415882af000e013c6d48dcf1bbe035c101825f1bd237b433786050c7a0a04383836f06da0c24147854f0d3617642eb84ef09821b544048fc790ca213a7e2cfb51b8a064c7c28fc3861e37527dfc0991f6a36fc6e281930d6206ac0e88fbf049237ac300809d043636a47e0c7a30f2e3d4a7dfc1ab03a23ed46e281930d6202642a8821b0f3e1cf46ea8dbf0b5a37a41018dcf06ea1e843a087950f8a007c0cb809d1b52012c0db82a31f7b0a64184832c9f7718146f6473b8e76002a7dac243032e3ed42cb8f749f731ac4184832d1ba93ed61218fb51b9e1ac40d58de9041e09340df8ddf17620a946e58f871bde1b3c5e14845906e012c6ef884503753ed61218fb90c2a3ed41848197013e08aa39fc73f00153ee60d582031bd237b43378fb506121ac40cb824317821a442ce860f0366003c1154fb583563ed41018de91bda19bc7dc8245043a1a4460f4fb98356080c6f48fb51bda19bc358819717821a447dbc59d1ee93ed60d582031bd207d46df85ad03221ac40e882571b52012c0dd87930e7a1f1412a8ddf1baa0dc41964faf909a1f2278dc36f0601211e0c881b903760ab40258ddf04a636a2358c6b10ef121162d78fb4906f064415481b9036e16bc0258ded04ae36a23efc66f0bad1de61168f788ea3211442f882a835b1a1c6f841ab832e06ac11681ad03561ac62ce8deb047e37520d5c03d0355161642e87ae8aaf051c0d8c7510ef106ae7cd8def1f5e37ac2c28dab032e34dc0d585550aae3e4c0d88de30b2e12740198de90cea187c41b87430fbe211c1cd86b10baa12b45b041ab9f3637bc7d78deb0b0a36ac0cb8f93035606c46f18597093a37a43578675108e1d0c12188371e3637127dac2551bd9212e35781130e92212a1d4c3a90d5d3ece2fe85a71f653ec60cb8fb09f67187c2ac883310ba20927d8c59703613ebe2ce8fad832e06c27d5c5bb0be10ea624d849d0752378a7d4c38907513e9e03084dc9f4b096c6ef4fa38c3e0a0441a8fa190be1ea27cfc5a11f3b065c0d64f9b8b423e660cb803d03613d5e0cb8f569eab065c7aa4f979bda20e612f8da88e9b1d3441c4f9590ba1e4a7c9c1970082168c0d847978e861e5a7c8c6010431182e305860d0a3d3e161168f849f1f0a047c6c79310ba1e9a0e6c579004e07342bc80270d923e2e09a82d69f131e9c1414f87832e168435081b300220a727c2c2191f0718041248dea9f03217c3d04f7f832e00f40d54f7d82060a227bdc19703653de60cb8f749eef065c2d08f75807a06ca7b9c3890082168c1d2476d832206e23a4c7490ed93dc60cb859703593dbe42e879e9edb37ac2ce81b28f631e5442f87b09ed7001c1464f6989ee12aa7b3c84d0fbd3d96350829e9ec7065c0d54f61832e01042d181ae9ebf20dc7aec84d0f153d6e2c48031034d3d6630b80a704553d5e2d086a1053e00440d94f5585320a6c008855f03653d4e0c9804b03753d3e432877a99f71a8435b4cef99de3d4c7a7845d088e2872677ccef1e9e28242258a0299df33bc67a844d19f533be232845919dd291617582e105da29127a9c46b08be114c6864f5193b629ec0368c3a9e9f283c50a845114013d3602385ad03753d2e053851e9e93214c42a87d48a8b14bc2a285430e3a147421d4f4790861faa2fccaff1616174458445f78bf2156c2fb4f4583be074c6db4f438a623cca754c6790cee3aa21fdc6f30de215e21fac3fb098e0fd27a0c1970b4606ca38bc7170e71184630986110a3d3cfe27e81589e7b20642efc861100517762ef854b0bb93cee1ff8412897312fc25c870c9e7308741334f378dd23cd610e83249e670ed42204f318dde1c82797c6e90e053cb629986c70dde1c94795c25706493ca629684f302320bb40b68f27828e3c963bd88650ee13c8e296815f0dc205ac790c70d1e3f1e0c410886c9e3b1b242bc4f1b8c02187a78cc5a70c0a18fa78bc12d02ed3c560d485eb04153c4e2c985ee9e2318a431885789e1f022c1fb4f0d9236245c2bc4f0b89e60b9c36a4f0986763c0a336c66d0cd23b12783c52709c2148429e4f0594f630c416f8c0e9e07048c0b44f019bda19ac6f54eff8a4e11b427685409dfb148c29384630a7313b429c4efb8142147a77cc193061a086277bc18f0345) (ReplayFast.packedGroup 6 0x17c6e7800f1b6a07940c782a9106e06e40db8dc50aa20852196c32d1bbe0ea43a9878710ba1e7c0078db5031e093412d825910663712196c32d0753003c3588db4865b017c6e78373001e36d40f287530f0e1e2442e885f0f3e1ea414083a91b8a0cb46d4825d0e850cb63a9878710ba1e7c1968dd487530ea40ce82511e02153e307809f0a9d1d0e0078db5045e37b43a18dd48753003c6da8dd504761d4c02f8dcf0752377c1b983090b6120e615485af10711d4e02f8dcf001e36d40f2869887530c2402f8dcf001e36d40f2818f0636371411786990f0e21743cf875300be373c0078db503ca371411786990f0e21740c7825b075236fa424cfaf0f1520ce6f68da90f43181441e41a18096063c3d081bb0a9615440d0883310791e860c787930f2a217442f87870f4206842a6883c8a8b131c26485448f9720fc3e5483d8136086a41cc18f03aa06e2419cf6f0f0d20b60ce86a105391f860ce86a505391eee40a87e08f673e543c347539f7608623a0c18f034d0ac633382b08e7b199c7d941ab8772009a030c385093a0e6a02fc00f1b6a06ac0e98dbf03a20aec0ce81e91bd216ec0e7805f00c2006469b8d3b053a157c35184dd060613f42fa41ab83561d0439e474f831e06823a0c1ab001e36d4128824d1bda377c6ea823b0e821994780866f1bd216440fe8faa865b026c196473d9b8a37540078db5045e1cf43c3885d0f3e0cb404d8da904ba09646f68ddf0e87181477c47418e7a0dc43c48fa105010cb60078db50476063c10d832d0c0a0c347d28dec835706ac42e87871baa1cf60078db504761a660078db5031e067c0078db5006236aa14cc18f0b1a06820d5cdbf03560a622fdcded055716bc30282aa856317f430f41ab8f3e1e4c0078db5031e0a8c0d581b70aa216bc002804b1bda36a42fd821b056117ee0078db5045e0ac612b8dc4853336fc0ce800f1b6a0ac414c829d0d4237bc358800f1b6a1634184818f0752371418d8ddf1baa0dc42d881a087531e7c3c98219042e154400281ba85631e7c0ce800f1b6a063c00880251b5600c415885fb0536157c34c86a11bde16340d2878d107e21240078db50b1a0ea22fdc00f1b6a17ec358c23b1ba917ee184800f1b6a36ac018818f0432371418d8ddf1baa0dc42d8819e8563003c6da8dab00621e7c3c98dbf031e15342a881bb000a012c6d482b106120cb46e2831b1bbe375411d8371034a16c63c5884d0f920caa196c18f045e085a158c01f033a0cb46f5800f1b6a063c2fd854f1b8a18141178ded042e097c1588dde8a9f091c115432d8c0217f46e282571bd906ae0078db5031e0a8c15d8dbf03a606e2026c4f709b9003e0d5800f03ea373c6ea8375009a07e46f48fb51b8a1ac40e882491bd6180433a857d1f4501367da8dc5032e153c02641b38cea0a02026c04d1ba904fe3d5804f909a20b2026c1ab001e07d46e783751f6a37143588bb5009a372c1878bb3069a0c82026c1ab001e07d46e783751f6a37140c986b1027e377c18682190f3e1cf43e2832c801f3ed46e281930d6206ac0e88d391b7e013416d82031bd216b40078287009e37540d983711bbe0ae42d88bb11eaa0c241af836104322ba45e287a102461afc3a082b30f2a1edc7a9874f0efe05b22d8c1ab03a21ac47da8dc51b7e01341018de90b5a013c155873d106609246f586750afa187a0d9c1ab03a21ac47da8dc51b7e01341018de90b5a013c155873d0f4e0a0433a8deb049206ac02682031bd207443588fb51b8a36fc2d6804f05561cf43e2800f176a0bd47dc8f54809f3ed46e281970c0237ac2ce8f751f6a3e0c6e2400f9b7e06ac02682031bd216b47da8dc5032607446e5804f0f421d043ca81b91ea60ab46d48ddf0366372c6df81ab03a23ed46e28193009a080c6f485ad009e1e843a0879503720ab46ef8f531b5206ec021883d0f3e1cf43d3800f0d62097c6f6866f050618fc072841d02ea038a027cdbf035601341018de90b5a3ed46e286b103a23f0c027454f8c023edc6f541b384be3eea027c1930432085c2aa8005001206ec3d8828e809b01346e78fb51b7e37140c981ab03a2013c6ef82a903721e543a087a103663e14158c30d1ba904fe358813f1769013e02781b2855f165c7bc42ab83261e4c3cf81bb042b001410d413f86a20d347aa404f809a373c7da8dbf1b8a064c35881ab03a2013c6f68605042a06ec002821b0f3e1cf43d3813f03561ac40e8828104923c0210ac6b1035607443c9873d0f4e09246ea8f0106ea0a02027cfb51b8a064c1558f85055e085402742af9f6a37140c982ab0d623e0c10d42ab835601347da8dbf1b8a07443d087410f2a3d4c41c404d9b9e013409fc3751ba9013e7da8dc503261ac4027404d9b9e36fc02682a91bbe0a9c6e582ab054616bc6f685b10b6615447da8dc503261ac40cb8d391a6a097c6d4809b04361e7c39e8dd50f8a37c438c837d18661c44434874f101613047de84df1b9e041c6d58159027e29b2026c1ab036636fc2d78ded1f6a37140c981d1009a001404d81b71b521e543a08dd50f423e14186825f1bbd01360d58dbf0b5e37b42a88fb51b8a064c35881d104361e843a08795036e012c6d4825f1bbe36fc7da8dc5032606ac0e886b10aa2086c3d087410f2a06dc026804b0f3e1cf43dd87a70b6216cc6e78d391a6a)) (q (ReplayFast.packedGroup 6 0x5da815c3b709b940a61c883d0a04f059c2878424a04b0ffc2085023823a14e62768527028e373c29c502189da3c1c2abc5571045407e7dc86d4a03b072c2e34ff5806e02327f0c1010129215e08e82b6903f124c35a8fe08c8b1ad4359864487a717541e947eb8c4a3eda3c9c0a9004d1dde1ef84dc8ee7165c2f945fb8a661bbc2fd44a78a4e1e4c40f881b1042215442c87731fe90f4e249807109e60bbc42b84bf0976051c3ba8777108620843f5885907a61b6c1c786a9094d3fd627982ef00e217547fa453d8a4e14f242bc49309e60bbc2ea901b0db212f442b88430fd60f4c1c784a8a03713cc17780710baa40660a3832d0db1405e296811902d13f1e2278fde8feb3f1c3fa50158dce1b942bc50138ba61aec36c47e990aa1fa2808c2fd1d29402e315900aa01f13c40a3500d8ee621543ea83769feb3fd40a3500b8c4a15e2799c6531e653f162958fc48c931c9c371864897c3111c5f050098dc60dac7f24fc58dc23f12803c6d9109e218e432852b10c61c327fcc5330ca23fe2324c5330c9140162d886d8a0071b8429583430d7e1c3234cc699200312d42598f209fff13ac37083450d310b961728ffd8d7a1b627fdc5d500de0e441eb41a18a6a0da40d04ff986d61c82799c53501c23cca250c49109413fde253839d0c653fd625f86d89fe718247db4fdf875a0f523bdc77b10ca213c36c4fcb867e1aec175852d023213cc7ef8fca8e8f002c40a87469fdf1ba47f74ddf8a5a377a7f8c119028912ae24984aa9fdf0d847f24fed80d6051a781c52d068e3c0a0d3c533034d3fae1ea87db9e8e1dd23b3c7db0ecd3fa643287f4829309e413b89c28283052425a81409fcf1cc47d74fe58a661c9c32887209bdb147c6f684089fc7174c36c4fe1873a129a7efc865109e1dc436c81f3028d3f7623a8f428aab14b42aa43a9866e04641bb83a90e853f6e1ae8f2d1fad3f661a28f218a563c823c5c52b0f153f5e29a813302ed3f5639983809fa702e40764fd184ba0c1c16b4fcf87fa147a7e6c6b30af13f2e3bd886302d2144438642d3865a1b52168c2d109b60b4a780cf010da13c8679081689f931b1c7d1c5330e563e8a0d3c35d034d3f1635d83390f153f0e2ef88509ed3124c7b447c190c21f027dfc4910722127a7dec037016d1ed643287b49f77195c7db4fb99066213a404c865101213027dbc6c10d8a15e27dac6ff0e0218242cc86328f5f14443d744ab89f212aa7d9c6a90da93ebe297847d09f615227d5c66f0db11f663ed87d89f4b21ac3fdc8430ff53e8e371871e9f4301b40a34f978a4e1af437083430e1a20dc29e4f8589de3e0e2e886d89eeb0fec7ba4f7d892e147a7bac35906460c94149879e9edb16ec2f94f6b88d201b40074f5b8dca1bfa7aac47b08813c0625d83d49df312f40a14def80da050a6f6c6250dce1bf26f4c4e908d214ea6f1c86510c62012422c7d30fae2194410877b103e21140b44ddf8f26046441181690f0b1f6c3c247b790aa1eda6e7c81b1b8b21543b945558aaa05a26dfc6e90dfd36d63e987d710ca20843bd881f02d2141429e4783867a1e0c402437b86f6218a401c8030ef536ae37686eb0af136a629986ef06c61c9269dc493095534e609187429a6f124c2534d359042207a423c1190e85025e299836b0ca21c8a04ac095001a025a422c4b50a79197632b865d0af11926328871c8c8b191432485788d3314ac34c480390ca205a34cc53d102e21943bd88630d311a7634e8802906f205c419c86510c5201629586bf067a1c323dec8171e0d1ebe29586bf068e1c323cfc2290af11e4e276853c8f171c343c1c86310ca1f4c1bb4753876a0fe23a1c52d066e057c0b446b190aa201234ec86110cd1a660b484bf0e1917ee1b0871e8b8720843c145b1903e208442c455586ee0ea63bd837b90ca1f4a0d1c03503450aae27b84a885170bb42798146851301d40dcc79310ba1d520d6c5c50b8613720d3c6ef03431b1c38f400f801e36d435881b900be372c0078db5031e069c6f481e90d321e1c42e87af03420a3c0818daa8343003c6da81a71bd207a434c878910be1ea43c3885d0f3e0aac6df81b90342377c0c78555043237141288ded0cde0a041b88dd4834f003c6da818f051606b42bd8595034e00d46f141ad9b560a2c1558dbf0512373c0fe85bb001e36d40c78f5b1bd606b42f8428b8342377c6ea8371037216c2144c1a11bbe37541b885c90372017c6e5800f1b6a063c15281e50d321e1c3c4885d10be1ebc3de828b1efa0a2417882f30d3a1a6c08284f30da2050c196c859055b20843bb42ab801e36d40e9805f1b9606846ef82ad0372063c34c878710ba1e4c3d781b7000e0a2210ac5910be106e60d08ddf00be372c1858dd4834b063c0d241a1834207440078db503ca074c6e78dbf057e37c41bd82fe8343003c6da818f034236fc126825b04b237146f68da9045e1e843d1884d0f161a620d0cdd5037237140078db5046a06e46e2800f1b6a1a640d087871b52217412f85fa8373017c6e5800f1b6a09546f685af108e1e4c42e87870d621a6202fc00f1b6a063c02f8dcf03ca0ea43a9878710ba1e4c1968dbf0372377c10a8dc504a621146d442158372377c1968dbf07521d4c3c3885d00be373c0078db503ca0aac0d08f9683730cb46df83a90ea61e1c42e879f0f26) (ReplayFast.packedGroup 6 0xe0288bc06b05de14e288ac6ef0645444e035911105de21641568146a2230bbc2e986daa21f198439250c5818643142134af782fa2bda886c17d15d51286032813d0941442e1148324a16f057c85b49c7830e271a884c1871389441e1a88380936f061c4db5105830e05f44c34beda20a297c2768beca20b139c2708a60a2073c1c40d87ef0daa1af45d85101830e27026f4c06b1bd11f8e3f18790937f061c4df465b830e26d232ac65b0caa15e287fc59b074943e638e871f0c6a0ccc87c8428877f0efc26e50fd8246426a87dc0c320c5416e24f905b08353f0e24f8fc30da143e63fe878502d543368668166a1ef1e1442d50f590b243ce69a853ca1e31fbc36a50ef8dde1c92876c3b5087543ae2868416a1d334d429f47eb8c561faa873c03f074543962cf83a6a1c7030c0b550e1875a3d3286fc17721bb035c06d802685cb175417250db875a217286cc35d0e49435e03785d51e0120d63298834a1ab070403150d385261a9a868c4c709b20562864c5a31f51128686484a0a19f1fec40e50cd897a1092865c4491e9943261c783f6a18f0d040af9034a18b143c0b350c38c6a1c92860c6090c6542fe02a820aa17b135c22150bb8dc61c9c83f507180da41c285cc0c3107542de1a29016a16b00fc1d2474b8a56047435f874b10da1c2a859c653087542c62118fa50e1541de6e29076a15f027405b50ad87fa1042833c47520cd42a61d680c3215241da855c5c921531fa41ea50a78fd20f4277cc3d707aa127477c507589e21aa4256838f07ae41d41e850a5897a051a851c1c70d92171a850c03b011d427e36383690e4942763749090a137057c827509980a2023a846c6bb21192176061885ca12f1bbc38f50958e3e1c74199863502da109c849c7fb0f01424638086ff0a3e16643068632a11f12fc36a508d8c6e1c2a845c50d0e154226288870ca10f3bec05b50858ee2420e7a788330f5f1ebc78150818e521b8c83fc6c706ce1c7a83ec4f50a9141ee2fe857d0bb21884409882aa0f31aec38550778efe1fe442e5075897a1b3c0a35073806e02dc00b808ea0e313b42e883d707aa12f425d8143093a1b42837c6e120db1aec386506b8d5234ea834c611086e10227fec2e71ff9419e1da843ca0cb04741738146a0c70eb4212480b901620aa830c03b0745417e2e88f0090bf04d442f4f3d9e7a127a82ec8370a79416e3f988068a27144c42c50598a2621b282ad0550e49415e0968026a0ab18d4214505389da1502828c59f0749413e37083411e4141361ff8424a097143c21250498a763cf42515047825a0422822c3130fa1410e39481a6a08316541d2503f837e09a281ec1bf05ad3e2e0e28f8a9fff1aa47854f918fde3e447ff838f0d5212b2813c1bf041d1da639d87689ff7051c6e28ffaa04716c42a04fff8ba21b6a7fdc81b0a813fde7a78f97902e15027c8c7e90fde17441e784bb0db13d56371871c8c8b191438e4f4d87fe108a7a2c1bf05a13d0631b84229e5b16541d04f238056042c03a873f0ead37a617190229b6b00ec2544865826a218602b84dc90bf04bc013485d8a52409a42ac4931fed214e2938db4908b149c422484d82be3ffa421c4e31ff521062758f96907f00f47a0483d86b23cb241dc3451e4505261358148906b14c47aa48318a4e37a20d1c58f03450ac62be82b0904f064441e482583ba3d12410c1e31e9920560c98f9082d714b40b541b7832206da2a0c5270a810a360ca828c851f065414741bb832206ea10dc1930435085e0c982168433064c10c4399870a0e621cdc38507351096294842489471244251449f8922127a29fc5270a7d1c36295870c82df14b40b741678a5a059a0b6c52d02d91c3e295870e8e1714ac385442b8a5210aa214c5290851108e2948422884f14a4213419f831e067a289c8210a251d2e410874a8eb321343ac480b90be202a39fc85f0e7d1f7642f87dc8f8f217c3e3478990be1e22409c85f10691fce42187f28ecb210c3b244c190aa13023f7c85510a51dbe430876e8fcb21843f747d190ca1f921d9c7d1076520463e88840901f1f4441847e38fa21f8a3ffc8150ffd1d8640a87608eb720543ad4125907e04923e7c83f0f9d1efe41f87be8ed720fc3b5455990ba156239dc85d0e75203642e883a8ebf21743af4559904a1562405c8270ab1144e40985128fcb203c289476f9022144a260c80b09811d2e40684c087671f941d941258ede0492005c74b00151d163a2800aa0771aec81cc6e11fb3057c7ec50378b5a06f60c881bca06b048c0b4c52d02d140ce276853b8a4e14ea818c01f053d1c4629587109e171af47854f098a5a3c22799c4751e653f963718fe48557124c15547a183261e827b2c5a119f53cc60ce8f649b9714cc79843a187120e821d3c389074d1a9e24b86a68213126408441af832e06ba0e7c199039d15262978548895b124c25644a9892612a2204c38d08110e8e1c483a2874b0e241d2443d8a6210f21dfc38b077d08ae0cd822a887f14c421f443b8a6210ea220c5310881110e29884428e4b14cc392471d8a661c72390c5330e41017e02f8dca853f067414f42a1833a0a8214ec19d05390a6e0ce829a8e3f14cc38f47238a661c8a817c35b1fad3f261a98fc88a9f066c2a74f5983363d6278bc5351e2d3fee22f8ffaa05b04cc1b281778a6a))) (q (q (ReplayFast.packedGroup 6 0x2f5480b517d8ada1ada8adc08922b5404e39590128f2702bc3c9517b8fc60e625e5c37906fe1ba45e551798bb201d48bbc75b105d45d62198488a2e711248b8c3ff084d45be3178700a2db0874190516b8dd20c8a8b4c51d0e41444e08e811915f1415e08e9112826304c482b4f4188ba0ffc1d68f40a2cf18d438e5165806e42628b1c62f0e094586279806d20c9457e7a788332006431c586515d8ada18ca46ec4090a3d05be46e816ea0b714941c8905aa2b717b424083f4a2b308bc11e823b1ce5455e53285ef0ace1ada8aac5a11ef5404e7ec86e31f461c0434f9012a09f2c1c0af904ea29713ac8a551538c5e092a8a8c06d0a71453e281853ca29b1c4441b853aa29713942798aca8947149425145b987d20f6c26e45b78b7216dc26e51498cc60992690cacf09da34828a3c5a10d6d45163f2841694cb164c532504f960e317c60e8c5d181629dc08c86bb209d064e0c9822f0345450e3a7884990920cc28a0c62f016d44fe35f886390c614ea89ec59d04923dea89dc11d028944e636a85b18b6214ea89bc6bb0d7a2a3a896c6bb0d7a325a889c1191631443604d8216a20b14142818f20a2070d3479a4ff3843a0c9a7f6c2250af12fde35e8c1097eb3e043d44bf3876a11d41fc48538676048c4298376873f0e7c1554bf18882131c2a44befa25a0fc2431c863102d2f3e4018bec869f1b8c1a78ff31b7d2bce051802695e301fc0134a658b221c12531c0e1088512865da818b0941296e23c8a598ca61a52516c6c7224d23768498428894312845da817d14b23f245168bf514c22bcc5fc8bf70e66046435d8fed11b928b67e4817d15e2297c5318a2d14ce29942908733109a3fb452d4af19f9205f48818af117e62fbc5f881190e663fb481d8bcea20705f45e087331fda2ba47e48bc517aa444a7f6c6e906962f2e8818dbe95eb0d447ea4a59a2022efc0be8af514be28b452c913714cd2bd65de8af50a42441257bc2ef1fd92bd60c3817d17962bdc8868af50e663c1c6df881b0d521fbc7854bcb8dd22f2c3998dbf17fb0d3419186a1225d2f2e5fe8bcb226f3c1c89ad083102d44ce231846917ad44c61a68322a25f0a7400f8011016d44067ec872b0dc61c042cc86b70aea15cc880512d80763ea2895cfd90e561b8c38085990a660d3c6e583251f4618240cd84cf1f6e0e3428f512985ea0e02893c6510e454496407800aa247236429e511d8e5e0d3c88dc6511b9541c62d88f069f6b0d341c04bed8a4214ea5eac8031e0d12865da818b0941271e3548dbe8cb71b8c1bc8fb50e4112865df8a57176a128432d8bbd1dfe206c6e287e90fde2edc4e38bc2978f3d3c86344db89b605da4e3c46d20e1237e78388d98682057c40b8f4f206912865da84a117da23645df48dda0722f4246cca570992271c5e18bbd02fa236432d8ae908da3f2478388230ece206c3f788190bbe205c29084910a4e132c26483c10232445c5a988df0d52128c24f810d02160e145e388dd17892f1e26584c9069640f246fc46d0232445c5a98fc910663d3c5ea837d2079236678388df10361fbc40b8f4f1fb21aa478588d92219271e1bc8fa3138d12862508bbe936f1ee43db85c3112721a43d744a1976a224c5e38bed0942295a46bc15f068a1b8434c44a1976a128446b48db8d761b5246bc8db11ae196a46ec1191e9e42dc35d88dd136d44660df820a91af3bfc40d87ef102e3d3c0be8bc322222d4c46b8bc515d2444e85b8bb291af1ba41a583250646066c14888d7178a027c35d86d1037e1724884c20f00fe020c01344a1976a236c32d8bbd176a2f0c2508bb511a705f457444a18a42124477f881b1b8a20642ef87e5102e20cc7a7846d0d52149c08c911716a62f541be88d711a62f1435d90b710122ecc1d586e9064a0c8c3818229052644240a28143137e1282884c61b093a106c5dc4bd58dfe36fc36e911b17aa057c88c9016937f17942f58578936f202436886d50b9604f407680bb018602fc471c3b30015236e46d8eff11bf05f446f8bb091c3070410448df902e20cc7a78bc50f5e2ba246dc9bf136e1ef2449c89311ca238c880489391b6224c44a910091b7426c46d88e111be440246dcfc91e0e205c40d8f4f0fde23648868f0b15ed23667e491091e16236446d910186ae4402884cfc911d2239c5e6910106660d3c81a815f17a544067ec86e30e563fce38085991f463fcc390509b8d523f663958bc98dc61bfa5e3cbed06f20dfc88e89c714c244045fc817d15e604645e38fd90d52426c5e482f516a6444c5fb509b978e3f6484d8bd10dd2440e19187010d42404e2cc86b69fb336fc37f8bd10dba3f625e3c6bb17ed271e16d89c70d52404c52f89bf17e605f477f8af1102e206c08c8f4f106637140a387af00d62f1c17a8b52a027295c783881b0fde404c17a8b5322222f0a809c2db22062f0a4e3c37f138e297c4df8bf302fa36fc77f8af1179e205c7a790b6938f3c1c40d87ef05b6448c17a8b5304f6271c8099108a24714841bf8dbf220b2f0c5d98bb110822f124dbc8331e9e44144db87af138d44761bf837917da1b8c7d187210d8a1b0488e88e511c61c0437f91218b32447e3048578a23b0de47d186b906fe1b8c7e486ff0d52447452f89bf178e2fc477f85b11e15447616d8f0710361fbc36a8bc2a2371aec38691198666) (ReplayFast.packedGroup 6 0x482e19b89f29abf329459c4c67868a319a6a6c7871ede1e826a3cd4d1a8e07946af4d4d83b6074c6a650198b76358602a81ce9a5f046480c4d2d9a5e074c0ee8d2c9a5f34bc0f38d469aab35546a381e91ac135560ef81d31aa9482628b916ea1fb1afc87e52078cde0a02902c7b323d541161889044a4070cfc19e8339161d480629088d6a3ff0d1c1a18b1ca3fb011c8ef4ca5868232928fdc2a90ed947e63d48282a3ef026c10d51f18a6214d404e91f0a3eb181410d51f381ca0a0a8f8c0ef23ad45fe2c1866f0b4e45fc3a751ef8cde169c2ec51ed81d60a0a8f5c04b23bd47a602581b6a3cf0cfc5bd51e5809606ea8f1c5b50a6214cc304867b0cc547863cb81baa3bf16bc0dd51dd813a038a8edc04b0b5a06ea5f6c4e117d91d6603a87590f554766407879ca3af014407151d5935211244d351d3845e47460168ef6a39f1ccc8db51cd87c63dca8e5c60505062fd410d51c9809616b41418f8d0375471e06184571fee05aa4aac3ad089e10924a9c95512a6009a162c0e1205d041e08382c50539471632583bb0875470e1f3859500760e9a82dc4e320b5470627485408e7b15f439e51bf896212f429d880302d146f6435886d0ff634d421184b10a7546ee01d859507ce0e928dccea30cea3a828dbc60f0b3a091431951938d76464a8dac59b0b3e1c128d9c3c519e946c60f481df03e636b270ece1d1ce208bc7194e1d846208ec70e51af83b21d3a8d6c4eb08c244e28d5c67b042938ee3718700929725a42e8894a9c5b46ac71d823f1c5946ae11d823d1d61257e4af91ab129a11844a251ab88ce116c4ac495f92ca252c228895ea09313848244bcf89c22f3a8d4c72b1f920e040c18e4ea34f148c8d151a590820c0a727c0690605388671082331c9d16c62d886d8a34713ac2e990050a793e762ce8f9c86ab0fc410383f285f713ac29e406985f60d54034817d145d46863228700a33f109c8ccc5010a7546562f68bf2a26b148c29d510588c630121aac06905ea0d540be8af886ab01a41aa903582fa2c2a1aac18b06aa01a4420903502fa444c8828afea22713b4234806d0a82373c832510589ee196c580905790363bf281ac06902fa061c4c45023890a3e8e34b84330d1d202e40585d89b9706640cb820c8ed30104254434f979229f2034c34f0ed2062c1aa80691f4631245e4c1230d7a13ac1a391050f5d1da67d1818b06aa01a427582fb0a461da453e87afa26a14f23b4c18b06aa148c4208fa300d213ac16d87af0a7a062c1aa88411f46048c03486bd06fe13ac293849b05b6205c40d8f4f0f6a1fbc6e290c7123245840a3876900ca0d1c63189231846247c6df86e90d521acc35a87010dae18942e48579038644f410647af8d7a13ac6e5853d102e3d3c41990230f5e30f21a7cfa306fe062c1aa806909d640d4291834f0a7a2f2440d47698056405c0b6850b02ba056c02284c102260e1c3b4434f83160d542918fa306fe01a427582fb112e22641a7912314d540d617d8a710e0e3e8c034837f03160d54275905722262f243bf881b0a7a15042828455206a0ccc8ca5113a18e1dfc5e4c7ef1ffe2f2282bcc4506fe1b8c4208905120e3eee38086450dfd3e8e1bf806903160d5442082f520ae3014601852309ee0b6c40f911318220d5c37188ed11de3eec7d1511389d61aec46b853d17fe206c6df87ef1f65415e17a8c0503160d5417d82f514d2059488982db0a46116c29c806d030e2722811c4eb09ee196c434881b0f5e14f47c1c5231891196e3f7865a9b9713ac23390231f0524660c88195056924568a2881880d30dfc0c3818b06aa0bec53d84ed05ea059482b89151232303c420849b05b6276c8cc919f1b9614140ae815b0a7614e440d806900ce37143a281450ed6044a8cfcf4f102e40cc781c523188d372e8638f03206a059c6108c650666030c6e5519988c6311a6e5cdcb189d1f6e27985d100da051c3ed83d6a32b312460b8c3f1b9719846e5516189e6051232dd06b1e150d561aa82f518160bec53b890d121631748b08c1d06fe196c6df8c5f0d523c2c4278f4f10661ebc8cc5161908246541aa82fb14ee0bd46058c5d121a242c16d865b18be1af4279900310d21fbc6e286d522c21aa47b48c368cb70dfc7f28fa30dc6196c36086c5233b3c44380519b9bb6039c6fd519982fa2c1a8cbc21d049546560c389d6a3271b547dc870a86ab0bd46058c5d0d7a0d541ab834d160e317c87e8c1ca32311048c7c4d902ed46363068408a31713dc1fc51898212009a8c3c03f0951191637187eb0c8946167db8722819f033c0698026a27b00f489e471f8e3e3eee7dd8720a30713b429e517f8bb2203c3c85101a24a1762838c5ed0d29210617d818b10820bd45348a77179629ac0be8a2f11be29d2827c6e110c521060c582fb05ea21045e5817d183a4404827484185ea21046078c57179605f461088df16152f565ea903490830bd44208c0920e21aa40be8b051e16213c7a78bcb218e306a838c17d10822c1442082f5181204745e58fd9183640ec62c484185ea148483886a910822f2c0be8fd917fe2be44268c10908341c43548fd922fe14844208f07102e3d3c41987af179605f457d517f979605f461188df161941c68bf90711e1546065808449160545fe29082f5179605f45ff8af9109a057c60890130666)) (q (ReplayFast.packedGroup 6 0x4a8636a929f85b63f5294ec7331b7d496e23a925aa537118c513405f80be05f46174ce18892338294cd1bf079d43e606190f8a52f10b4244405f80be30ba068c3b501a14a561c88edea51701540484f3d88b60e4479e853aa39f0c8415d8262a26310fc22183b50919326628f861119313de629986ef1e960c9264cc661081131b60e38f12978f090c7bc4ad39ee612b202fc18300bd2a2e22d8a0880bf017c58449e7a36e1c0c373809f048608aa02fc05f13ce2b4c2918ad309d62a2c94a853d2256205c5e38a9a93cf017c08c8c6d0dd244ac8988d2719324a4c40d87ef1b8a3c2c7fe83b30d5217240328dbf0e06061c1be837f13ce0c9457b91cf04222eb2898cc6d0dd2046435d928b19260b9c4db834705660a1c898528b979230325b2d259007a00dc108405f80be4a2c5b2528f827a03b2946c4f3028e1b6403285c9041d4a2e08c8fc925192d9602f8fc92515017e02f8a7918b63f246319293103637143f7852309e61ba41a5832305260a4419286bb16ca3fc436a86a9030e1c0c04f8247016e186c1cf8c5513b2127492a4b6585b60bbc5b289132211215638184f710a944260cd81bf0452089c4df910880bf017c5844c819ad61c3202fc05f190229e4636d28f1fb246a4354833318da316c949c523230531b640b881b1e9e1fbc90e8f0b18d9320602f912b1901341e2af856d0c661c0a640d293252a316c08c84f30a46460c40d8dc5028e061c4f3806d1a0e2f2464049e7944e2f244f3529595a62b6c5e48a8aa52729e41738c0ca523186c354870280bf3f2402f928b251f0464946cc1f2076318a945cad315b62a6c291884c80bf30e4374834b030e017a6efc4c90996377a02fc323050e123453c8c5b13b2116c036805f1e6a41ca901c2ed14dd31c608c903896570cec19b8c709637480c58d8b2aa51313ec2398752a2cf1ae48b350979d1214bc3949096a50f05241388b52a50b0ffc061816721261092941c27904e62d4a93dcf4f106649ea7f9c6e91fe54a0619f85550a221e2a93fc3290751425e1b0909d099e425a875c50321d549f61ac8f3695e326fc27d8473076a0fc41fc803b15e149ee19f9279a0da144480b52779d9e151c75f5275866e046490e8f25051549367a7883302d61444836514989e60bb436c4d2f89e634ba745c3ff075a49326d5c5e30bd236aa744c3610dde3cd273cc6bd0d7631f2732c1bf10be087e10f82608ae315ac0cd857122910c5618a8e791d160c3c7584315862a39cc1858e64862b0c541868e889cd739ac3678e82a4e708ac2ae8f7a91bb007c24c88dc816302ac0588026a4e348fc27c926fa0a234ea069c0d303924992710ce21047a08bc741526d8aba15942fa526b824e0422934c12900c5499e2678497053e0b52932c3b900c5498e19f833915f52c6e19b8b1aa4c30fe41f985951f5145f627c917ca4bf2ecc13889caa4bb014401b80908db72db413b89e480f71194230844b143501e603c800100f51b4e36984b30db5496e32990ec9f4b18dc3888fa522e140f61b386c702560be481e5259844e087405b517da47e34ec35a90b49bdb147c1c684091bda15748be52578ca63d0a926c6bb0dc218dc85851ff8dd23cdc1928227016d430e1d683ff092214941c883cf0fce3fa43e884230dba430a8e4c0d50cc2110258dc33506722c6a8bfc1e922fd46e60ef91c89d533aa48dc4af789e62bda888c4f32221474e19e91fea093148482451af83ce474a832c583235d34868a58d209ffb13cc7fe43b389e641921c3c387076546ae2da91aa8347063c0d14fab89ea12a240fc4f7103d216e370833920d906c63b881b11066216c3e1cfab0e210c5e18b87c30f82170c433924c809b124c02650698926029628f80a520d14956231841b24722fb24aac3ff12a924c61ab91a8925324c44b590fd125117c627a8d3688ff0e241c585690ac213ec23f83f107e602242f852538a62490a928c46111053ba6773866b1dd1493e2b085730ade15a478652378d76413a6fec637018637f28d6c5232359252e4a58964a36314844314dc1890248da412d1b1104a38540f38dc0a49b057c925c3450e1a492625f8168a48f01ac29c52458dd21c02787c4fd07120e2c2f68f0ea2c31b1c8b05243871a1254920c6e90a3d438e1a290e2a47f13e4254523d8dc614cc91dc38d092a147a48ac52308920ffc48a8beca4731fcc40e523787120e2c04384fd07e548d626484a8a2c304ac26e4bcf979e05a24b1c95d12a20e444b1440785da4582068c0d1080e10f26efc1bf06b20b5a4e0c5310a5e27046ef8be908a62f6a6efc45708d22f624e0c5310a5e27044de844f137135ae28185111bbd35460c184a09a9735446b5823b1a9535461188d50a44f0d342a74017801a005c05b4d59a44e08ec11f8d58a46700fc918c59b1f5136366ad823b1b29354e6c68d528c8f1934323857893e706fc16a49e993e60d044f4522f8a6214bc2448da2a45b06740cd83269043027c193419183222082915c5330a5e1ce2914c0550119363611d8d8c9aa308bc6a852279b2208f46a852258a46235a911c1fd0d2148863028218a43f1a6c147521d82be405a0d7c597040a00e40d7501983fe406290dc63f101a20a290cc075242f1d6c3c752158aca18ca909c5bb042b1a1c10a521187da0242907c5bb039d483602a805104c9) (ReplayFast.packedGroup 6 0xd0464b492999860d1c635410786de05940a08187255e01a408344d584c641a413042c79e1643dc86341079262061c08382c6861f12342fb8ea8858f0dbc0b292af0281041e0c38bd114c20dbc0b281410cca124c710824303522b4c35984d5070237d438085172576199418786770cea0a6c08382c71d4e3aac2dc848c89ab0dbc0b2814106fa1acc37a892909aa4a92494c1970cca124c6c184d513be24a42328e2b0af236140fc8ea9091214c4202851e9b0b098413191751b0a41a2715c6650386098413191750b6a3aa226ac1bf04c2098c09784d520d1360e3328e9b1b06147c33b866b1d324a5c74e4e21816a08b40e88e2b1c4212b47b4904111c538ae1b78e2a9c431acc35a824b06fa066c1108e21125215e40e1820b041226fc2da808f00a209a2710c1bf0416082409791bb246929865e8818706de05940a0866514c218746fa8e21007a3dec35a85a3095938862498d591c4200fc01b839f1e2612b2710c0b724aa3bec37a8e2097a307440c392bd17a10c3e74a8e6d1d0e0c3c60e52bd845a0dbc89e80b51b1238ae1c092bb1c03380474a8e2b006221240cf4bd1a54e0dbc0b281410cca48bc3194a6197a229846408bf8a45f183437386650926147c26285311a7601ec37d922ea5770d449524f13842208242dd8f129b131bec9538d8887c30f8482052b98b2244621fec3fd082d3c0627785d108ba3c0295bc6bb0232406a636c20918da084295ac3b900fe0fda4f4c0c30849277e4f48345068e277a959c05101194ac65688391156d4abe4eb827b16c519163228a76a54b4a9453b52ad837e04be16882d7025e0a7a777c59f007e3ea2756c66f1d553826262851e9beb382475689d714ee119409e8eef1bea12341f182aaa55714cc7ac809f0a3e1bb411552a9837e0982953c5990b3612b2952c2e718154a8627284ef19fd4a7e2249134a4ab027c05b511da0762ffa542c64d0b8d25e62d08fac8c8b0bbc5b1414182822c1c542814100be25e43224ad39ed22b4a4bcca77223a317c44987ef12f23c2a8e3ca9921fa2b5a449c77f1125388e73b823b1c4546a63bf8ded9b8a2bda1abc3571d6536267b483a50959191653b8c1d05ce0a8c486890b1c9e1ccc6c38d891902317c7ec86e3254a1c0477d86451bd9435e15b8b63217f06d49464a8582822c1c0a08a8514ed426e1fe925a950b050402f8c0b06a6061c08c909b0696317c3998a850d7644a41ce8b63203630da84dc119183a40ec62f4c818d7631c253fc1c5098e018a4c1c531076a013244ec45f075a4a1242ec21d04c50e761cf91c68283017c0a0839d145e061c08e82e70d7a148c4c484631dfa445c399881710362b7c3da87ef1b8a01a49468381036a0ccc15b439d8282017c42e818709d6148c29e88171e9e431c1ce8a6a90bb13ac949881b0fde3c2c40b8f4f218e148c3d786a921364a7461148218d1e194c242439d92f21af42758523223a0e74231853b10361fbc44e92a8873b2f244c14141904228bc410805f073a061c57c8a7f15fe26247408efd00da3f240a0881b10ba1fa46e2907494ff148c1a58aff0e66129c8948ade9043017c1ce882114d2061c2918a6f08b613ac29d881b0fd21fbc4bb8c810e660d2c94e91290d52435c52148e3a17e0842410c18700be2084949881b1b8a205c4198f4f02320e74275852311c60d2c8d484a724aa29fc4cf5255823201b494f8146a353273c57b873322522d6a86dc9cb20762772740c45b08c6273a410c39d030e3a04949881710663fa47a781190a46300c47788ed1392129c86d8b55180e01a439992a5255630421cec39d145e0e7457c818710423da47e486a9073e471c42ec4eb0a4626245868afb08c63bf435d86e110c6206c19987ef254120860c38141950a3f2439984eb0a462c144c48b0d15f6118c77e86bb0dc2218c40d83330fde37148948adf00d60bbc0a086d50d521274382861b24a90e760c3839c8e5f15840698026873b2084397839f1ed20aac3548389073a471c95386b310ba1aec27585230a7a206c3f791a90da921767e4873309d6148c4c188a70a7a118c40b881b1e9e3fa43f783511faa191c16d86d50da612fc25d85c910ba1a5423a8ac8a54f4a4c40b881b1e9e20cc6e288e38232238a8e3c34b23fd1cbe410872f150a148c64051a986a24a7a809c47524ad32065358fc9109a29f2542c34b0e664a743748701064618ac14986b68e5f4a4c40d8dc5102e20cc7a7811910421cbc471c8e30d7642dc640833313962bdc399912916ad238e4718fc913b9238e08c8af711c648741998fc916d229fe399912891c73f24611472fa526206c6e2811906961cbc35d88e312f31aa494e48e3a526206c3f784eb25411cbe397834b13ba1ccc57b912916d1226e05d88e28e5f1cbc0d3482191362084534489d85b61b52410cf69073e148c275853d102e3d3c4108bff216e487419991a91821208639986b30dd21c043179141225e208244dc4eb0a46469495389791136227439992a914fe057c4268a8f20264a9419991c715094aa63998fb4a54f469429184eb0a7a205c4198f4f25564aa45ff92a724394aae35d92a719014aa68958c108c4f189c2bc50bfa17e023a953c3331fa93a0622d846313c139ae7358e80945b0d14837435386a61cbc5164fb385b63eca952c64f0dc61c74951c7eb0e01)))) (q (q (q (ReplayFast.packedGroup 6 0x6c495386a9109e1fb420387031f0a45240c4861b140a19e424e84149a030cb437482ad05da046496b92d9067e394493d92a70d521dc43f68dbf0e060a2c20387310c3601b40758415093a340296cc2ad25ae0cb43748271178a2fbc63152d7855a0cb48358e510d5236fc0c4873113b141ae0c489dc9d5b0d641924bef8e6245ba578d2bd11251f6e2cd824a855b0cb43ed82ad2592425a2f8c2e718010ab63ed8189065a4b5c15682ef05ce17c461947f18dd20c9479b82290c6517c608c8b5911fe23ec60085f10dd20d6419283230452089c149829115e117c64e6909518510ab696c92d70fb613ec0c4832d02321ba44e6846518661aec84a8c29076a11cc75687f1055a1aa4381861b20d62fbc2e48d2f00ca17c41f942ad823213cc36a8859055a051c0329261007e0fca84ac46521294b663ed839f03120cb43748c33254e0ccc8ff50958186425296bc7db1fce30ba96ad259064d458e30d84148bf7147c3068fb70bf51f6e19687db05ce30048b18c2f0312273413a927d1769458e61286e922c51f6e08c92d5031224044e68c2b0fb6309296ac32d0dd230bc61291638e6206246df8701139a1aa430d890108be416c615490189ea461c5e8432d865a24048b1818925a9457680a915ca5ab09f44e551638312458c6118c1f11ee23cc32451639ca2307c92f86a90e62458a969c6bb25012406196890104fa062408c903b13ba1ca437190810dfe4b164e486a9058d24064808fe7023240ec63187290dc61bfc84086a9058e3032480c32d05da046493a903b24fe062448052898a4a3efa480d28900da30f461c890112061922944c9dd136a48bc4ec50958c6e45c43fe87fb0f0a21ac0b3851120f12fbe23983b509f62fbc944506b8b3616441f84ead89e61fbc6e286d9028e172403292888fb711943ed432d98260cb41738c0121024b12196d2c50dc61ca40af811909e60624196906b139a119496984fb0a9211cc61483ff01864a140b3909509761dfc3c086c70fde1fec18086d922e2172475652d388ca046461287db185541ae6178fe7139a057c08c92d3113a3092196c1890e5241f483592d3065a11cc614432d8e5241f42228119139a0cb461252d3985e1514614506b8e5241f422284f50312057c83589cca5a3174461247db87221f6a967c39108be150c76f506b823213cc061928502ce12ec3bf87ef20d61b52966c6c706ce1c92893c6c706ce449a728c2ed09e61aec19f8e50a59702b442f461d88ca187420b45458e5a193c23c85450a911c76363871ca5931cb47d745f1871e1052196c7db065a0e3c35485f0865b13cc03685d1028e0cb436952c7845e38e2962c119182640ec619410f8e8a1dac08752c38d7a0b8436a455585c2048c2aa52bd85da1fbc6e287b71ffa3c2c203828b05660adc34d810325794afe19f833b192d4af614787b103214a8e05480af10bd19263718727254619223f5ca77020e1fac61692bd1fde3a2495f8c5aa3431ba439391a11b7d4b067448bb4a57f09cc5df52bd8fd61ba40838c2d05da0464279816518be1aec19f8fcb254e49e45b18c53109e1dc43f686d522920a2c0a2818d0d5212746df87030e72186c919915b082a0f3461b52bb8dd236fc38086b50c654abe1ac8268a54f1aec2799279109e4a5e36a86a91b061c0a93ccf4f106649e291ac6bb0dd218d438888690fde1b543548dbf0cfa1c0a87bc727034d435e35a862b0e051fae60e8a7721ee4a940838301023230b4605833724fe1af45df8d89218e48bc3bf8c5b0fde37143db827921ad1bf637186490e4e1fac37e50f7983a43dc083815f185a29dc17684f3023249fc0b48d8924ea2efc3bf87810dc61b1c03287ef0ff648bc62d827916c60d9c0df87250c6a198462583ff0896108c8b884bb01721b6436a82610b921aa44f3820ca45f1b8c393916ea0b31b8482c885aa2bb1c0437f86b31e2143de0838c2d066e3072864c7fb100d4226359865c993f422464f833f1985422619b834519d1410628c8442839f06b40e74571833215c22f7c5610ad217ba083c183020d3f66221868508793eae2868412853f0b5c16886c3053d041e0c5810692fb293c037897c808301048644f1387460e847b9803b0b2a0842743c39100e2379a715d1b5074137d635d86e1068a401a083ca771c564a946fa912b1c5644b437481870232041c1b7816502820d3479b832309420a1c7438c0b1d3b26dc1a382b29d0f09d45114e518daa213c7a788332112405a715cdf5020e0dbc0b281410696061c4eb8f371c4309d42504df592623622083c18b020e1aa46fa8f2f020e1aa46c14e018712490c2628d369beb041c3548fd91b13307462f8c8114ed361636486c31e21360e2568f69254e42d2636c6e70455041e0c5810697a313d469d90511f5519161f18db50749106e2af915c861f08ec72842258c1e08aa083c107030e0dbc0b2814108361ba438187010d6a1acc1bf837d06460c9453082250c8a0c3c4efc39f23fd0c3e332830e844b027c0ce866513be02d4121822517a24a94416801918da023c15589bf07c63aa2636c211137e3c4a5e8c19d05220732530c3892486131425449dfa25e495401e8037073e31b220dc1870cca0dbc953913d0dd248bc319822d016a091c6c4832506f20d2c95292af03a2380220ac4150a02106a494c929068a) (ReplayFast.packedGroup 6 0x5b2357c6af0ea21762147c28f0f6206ea0a4c149250e4a0c4d74cff82be438a65fc44721c132f6275833f0d76046493d8d6b150f205c5438f209953133428f4c7f86c24452633c2ed07512b465ae903d14e11ee635e812305661ee469a85c315a12d86961884f10b23d3c69a8ad19e122a1e282853c929320443c8494789d644e244ec4b5211d214635e82e10676048c15b86d9237205b2403c6530d1d200617087f385da29a23f5c44920990ab627582e110a5041e1568185020d1b6e19b833b17fd1a761758b608c3b0d1c63344e587fe361a251cefb08110e5e2728525093d041e44e87eb020e09c413e8bbf245e316a08fc3ff0c39043e7bc851e820f317c44e87eb0db620041568851055a04e444e87eb0db620040838c9f072e45f495084a321fa043c08f8c9089474a84654811f19790e5e36d82ad0256201c16d8a6718a62274251845f100e0ab436d812b05b6299c1cb86cf25421fac4008391183a1aec42d903910d212f482144a38db630da1cbc7eb10021b6c34e411f88be1aec29283910fe6127a087d2a10d76251c654894919fe216c41d90390a4a219c05f80bb023e177c24f84a3072e043a34ed2a1183a314c61b885b0a4a0e4434e480790021b6c44e87eb055a201c428c6a909564a8435d8c1d18a630dc42d883b20720e4422f90a6900f1aec40086db113a1fac15690f1195209dc2778b770daa29744288cbd0bbe4a22400cc5f0fd62a1c74e8ad08fe7200440388330fe63eac3864ad1950e1fac36d889d020e31fc35486e915a131fe3f5833f0d760ab48be92a10daa213c42887ef1066177c449870d192231fc2818fbe950f1fac19f86db113a041c54382eb186e32fc22f86a90d9e36fc37487390e061a1c34583591dad32fe3f5833f0d760ab45b18c3714ba13bc62983910a4a127c4008833249a1c4465cc0b90c6a2fce1ac903e950f1fac19f86db113a0ab461b827706b22d8c52e82f91e26314c1c88e968db7317c15684fd0db61aa469d8a87113a1fac35d852d183a314c0af883b09221494061827d20b2312c84d8c5a8db7041c5438c9f113a1fac1568bf31d3a317c27e86db21e212d4258827d04ee377c65f8b771972324e045919497e7317c3f582ad113a2a1c5f982eb0fea2d8a5f9d0f104fa09dc65f8d2716ed1b6e95f912d09fa1b6c64986d5011646547c24a87913a1fac08386e9150e1aa4568cdbf0e061ce43178271177d2a5e364902a950f22743f582ad17e612d425884b309ca2b4495f8ddf1d3a2a5c04584fd01ca2a1c13e919518b52a1e3748c8d1a362a1c68f4ddf81860ffc88d4d2781160be42f6902697e71fac44e8bf31bbe3a74649d12d0daa1fbc13e8c931126349a5f9c2ad09fa22743f58ddf225a4afc36d808b0bda2fcc7c28e9d0da93e164278f4f1f0a325c68f8123018605b27c2c7ef109e224c92680c319193a761708c0a8db71b6c17582e116d91b6e89680e50daa1fbc13b86db11262ea26efc89d0fd60ab4568c7f5152d2b361ac91fe9537090c92a4a9784ee2d8a54ac22d210d2a1e1cf8e9d050e4b52533c4f924e236d40ac4a5f8d8e0d748774a5d89f249c46da8a5c8743166c1d04a5d82560be40ac489d93ae060415647f58256022c17c8f3e8fd7041c61642ad820e1fac0d892b1055a1fd452f92e28feb1fd415681b1113a297413e8a9a94bb06c415687f51f0a227613e8a790a8a057c138908114d2048c44e922f14b91fd615681b125c606c43fa8a5f9fce29ba3fac2ad03624b8c533845f1f4a0ab40d887310fea0b6c17082eb150e11e454a86e91b7e2fbc38086a90c36416c52f4a878e620f042a48a6b1c563b7c1c88a871bbe293a3fac73108be13bc5668a950dd236fc38086a90c362a5c35d87f520b62b0a54bc3c115a214948644a95952e4b6c54a4acd8e62117c1e0847914d61ba47158bef1dbe0e4452fc27114bd299e7d282ad0362299c5664adb89de14941c8849f0d9e0f3a566c45f09de09f456d8acd0d76216c81d83911076429e43484bd01ce429a533c2ad03624b84398833702be11e42a484c70ca6110405c816b0d261e14138862f10de216c5334a9ba12e2a6a7d2c2ad03624b7c7d28a6f25924b8a7d2d2e525be0ab40d88a6f14fa29cc7f386bb067e3e9453c52e5a5ba0ab40d892e384fa29e2970ca7d14e642e635d90b8a5bf0f0448052dd8e6211e483e52db8a4a11341ff83910bf61fdc3f284129f8713947e152b1820e4ac43f552d9837e083296bc6a90da14ac60d8818912ed4a9e27d84730a913e9623280c31f493c7e282850302d63c7c83650f18d76216c81c8869096a43c23edcf730fb60e9288dc16d2126361a3fac4ef0bf61fd436a4f798dde3de419286178c2e102287dc44d1e7543265688ac9256217ec864849ea0871fa41e74f858e5a29aa34ec69d093d361e22684248bf7117c1ff90fa865b1aec41d42ad94da06c60d882ad065a1ca46df86ef0e021664916852f2486410c17686ef0a5e0c046c385fa8e5b1cb4680c361223513d627a8d3a83630cb415681b11a024b6413e8f84a0d713ec1da847307e53e1619682ad036241ac680c6e905da046435d833f1ca249ec95386a9109e1dc46df870322920a2c2a385c900ca48cc1fa41ab871606aa20cc50d083106c61568d0104fa340419686e9055a0bb408c84f320d61aec19f8e5124f6)) (q (ReplayFast.packedGroup 6 0x61c4ee410d821a1aec08c84eb191e40ec77f881b1b8a2bdc3f7835116ae305c17a81bf212a296460c85310286305440f839f053e1b442e491191ef63da437a824309a90a7e3548f6882873bfc40d8dc509d63c046f7410d991e046477f881b1b8a2bdc3f487ef102e0d447a7846d09d6247c6118b69124631240af82f525c6059c62880b9037e09a416886590cbe09d45e2810d156e30f440f839f0af2399414a829e821b3bfc40d86a919523c047b48c3c817713ac89c84671f22206a005c00b0176060c1b7927d1c4102fe38186e9064a46dc95c87f08177002c1a58931030e1ba45e5832506460a4c14880bb13aa13ac78389dd10fe206c35d87ef0da244442e8899f2212273a05dc34b0dd22f2c0c386a90e061ba4192927d136a46dc3f88591223209bc4cf400b823224c40c384eb0a5a323c2368eff102e206c4118f4f0fde1fa43b3800b156e02ec35d90b70daa1b442e58c1b11e223d42489049182e2024086810b11364a3a05dc187191e316408c8eff1036371457b88190bbe205c1a88f4f08da0a8c1b784eb0a42412424f8b69124224746118c49021a042c034815f072a059c0df80bf01760b443a3878f0f361f3413a81a5036e0cc47068f651cb9002e0c38931191e046477f881b1b8a2bdc41187670fd21fbc40c87e5102e0d444198f4f08da13ac296873f0d7642dc60d8b570922148403481bf182e202494690950d9e002c6458142801723d447886a9093a0434085928f027a02e405f80bb1df209840058c1513ce0e1c10582090b660fb48dd8e608e7f1aa40c38931191e046477f881b1b8a2bdc40b83511e9e0a8c62c86ad16d2248448e8c2300d2057c0b381bf017202fc05d826119521274086810b13ce1cfc39d820b04121e543c391bb036e06947084ca99dfe206c6e2811909d6039c0a14c8f8232436a44dd095017e226a645c0e702ce143c28884170cd641e2642c9ed207628625f3c4d700c52e860e58268951f2a3c22b90c496e31f1c3ca4ac985de468a55bc06d20bd2a3e25e842894b30d44894495d8f023d3c3fd8817233210921fec6e90e0218bc1fe844508c611a45f38cf90ca641c41368b9c905b14c48e28f7c87fb046437487010c3613ac62485230a76205c40c8f4f0fca0ff429892430dd21c04312862b245a147c7be84cd0926192c5e58443070202e4199816c8a2b1ba428a840911ba029c1938325069620b2453c4570dd21c04312862b0c5e48b46df895d17ce0d347da832317961a8424985790c8e44bc28f81cb0d9244a426985c71f3a1a246a943d594b22dc428e83d501722a3c56488a9114e194c22183bb202a18ac532868e951f057c275811925d2431c80b8333151e148c88b8c8522522e848338fd5156e2e42642cc8f20ce3f546428ab785b64542547cd0f1916419c329912919f2110c5ce806d0baa0eac7f58af687ab2dc428e815f09d632a45608ac90a4614ec40b881b1e9e1fa4863816702d62a3c25e833324b644a455b8a5500de17541ea4ca989d604647c1816696e32dc452cc44508c611a46878ac119f2296405c925694b304640af81670efe371457b8b9d0bda29625b8c7010c5e057c97580b925d2431c5b892ef1592194c1a8853104ce3d646548442a5df1c0408c9017066644a46248523222e2e84329854f04cd2dc66458c8f151e148c2988119202e194c88b833316e23f5413388411eb24bb6249851ea5d7057c9748167023229f2974c4eb1f073d3c40b8f830a754b9e275815f18924b8e22b85230a76205c7a78fe925c53df62bc83fb1ef94b96282853aa5c70ffc866c0c3219940ce0b390c50a0a3fa440b9032a33f1e047a787fb102e467a970c7010dfe18ac35b52df890213dc2f083b701f60fe296dc3b510694b5e1488108a5ab1b8c9665269839249a2964c1b50c6a09928cac3bb09b933862308ce099734b5c37f4aa58a7a205c7f48cb9154a194c06a8bf29973255465c8cbe9e03116c6e287e90fde465409e90751e014afe0df8208a14f304c853921ca56f119c2308ccaa563017c66c4b7f99ba332c5bf92b715452a065558bc91501329630e8ca518f94a8653682ef16b14a2619f8a7ca50f0b841768a88a1b31b1c86c528384e62ec293dc107188949be108913d0e05499694981069fcf3f9c54f51e78e86308a8cac46709de3e4289cc4670a8144b636a8d1b909e346c42c511b997a0d3a408c8110f39443e19b91e6a1eb49bc25450f388b62b6a878c3ad2382205c7f490caa1c7041c5cb50e1a1e61f5a864c6bb200e1b6428190f4a00f1aec80350a78666443a84dc2eb05da290a847d293066e200e401921ca0cb13ac832508982460cec0b650658fa61f5c68dc8331a6a346a595c33f1655416e22a8ff6995b0cdc19f8caca0b308ec8bf504d820e2ab280fc6bb203e216a821c5ed0e7140ae35990d2a04f07748fe434f869e29a27f3c8171066216c53e4f23838a4992069c3b52391031609a80d28093115429084eb0232206c6e281471fe2205c7f490cb22e212ec02480c523463c8a7e1c19d03360c827d5d1b51f513e9640f90891ed120d606a88349f0b0b6c36c4f138da23b5e35d8c329d3b1aec7e142e5984a2d641728c008ffb1ff43c281669b0f05940a08c449a770464693cc9d2076337268fc051004d0b9627782e49a37453c83647b1a0ca1ecc81b47518172) (ReplayFast.packedGroup 6 0x27c7564387873e2b32006c6e9039a060400584eb22fa309c291853d102e206440d8f4f10661f942ef87e918661aec006906d0a2205a425e89cd08c60e1c4a386a90e06186c8754387984a43cc615400d801607348be8181184e30cc35d885109d6148c29e881b0fde1ba4916816506660c8c192829325c20e1c36a86d90d52172438186250c5619f411391ff001a00542bc86c90396171c13483bb01c50e1e00581cd22fa060461384eb0a4614f440d87e9070e309461589cd10862d621c3c00b039a060442882db066647fc0df803d006e08220e6c00b09d6073448e82e58a460e7429e41cd8a6e002c0e6873905ca0ccc1c3835915010e1e0058a6685cb36fc37487010b321fc20e6c00b14da002c53382e502ca14dc005818d09021ba491683330646277c950830714fe0a440e680a9015e03c407d81ab24c213149218a60839b1ba4199832314fe0a441928119245a13ac0e6929310361fbc6e2814700ca0e1c7b485c90d523c4a0e6c6e906660c8c1498291064a48b449b82270452073253fc1190dd213ac73c877b2526206c3f78dc50db21b540a385c90d52019438183f51ed248ca4efc6e906660c8c17281650a6e002c0c6922d22b602241c489df052203c49518f230f250e1e249839f09ee0fe42698f4b03550b9600582e5123a148c60988d718650b9600586e905ca13ac29b92b1256e150440d87ef184a17441c38c3285cb002c1728a6d14cf30cc6b5811909d61aec93c8a8693bf13ac3bd929310361fbc6e28ac085cb059429b800b031a13ac19989df25420c1c5bf85230a7a206c3f78dc514da1ba4191922d0232051c03280f105ca0a4447f8a61a5461e4c0e48be705ad277e0b285370016063427589df15462a0455085231549277e0b285370016063437484eb14ce4a4c40c881b0fca1fbc6e28ac114c213ac61289df18552986374833306460a4c1488119245a435c5ba814700ca298405780f125461e4c53f90f496eb0ccc16d88ff1eea06fc32386c90bc6428c26c82d69583046437483010be239e436a86d9028e1aa42e4806524dd299e0058c268f8f09e408c82ed1fe20a2c0b68377005601141398075065e1f1c3ab447788ee034a516ca2d02d528465088a1904ee2e72508ca110a42235c4f6827716e928465088277172928b68df8f0710361fa423484eb01ce0f421a5c4eb195e2844678834b10b50e5e1cb92910821279e26b8440855b0ccc3f8428f89d60b8419d82ad051e056a44dc5231135034623b80d093bf148c490c45b1e7a0e4435491630e051f262f387c8923b34ec55148a7807a2a6a44dc45b0722104c6cc8fce90a32144600415b869e056a428cbc918651f362558fb314cd1f262f08578851f09dc138828e8f7346fc56d477b99ba2f246394747807e00dc1f983f521a217247c24423902e3d3c7f48743097a29cc53c845508451cfe60f8a6b182a0bb405d46af866e057c40b8f4f02d6172c13c827713b1196660f827916ad172e4cf80c316bd16ce23685408a2b04648f344ff88ae33321fec3fd13ea11b466844d59d9a08cc73a449f8ac215cc35b43fd88d2119c4fe43d5a59a1984614439d902e20cc1ce43c3892e1ada1cecc33145a304a1cac29124d50e1e38386bb0e7232e21a7c2e109d60cec15686bd04f209cc147853d0a82141433c877b1e110a3e35e8123102e206c7a787b50fde431c0b682b70db20cbc02585ad23c21f220adc4eb16c20b8419d87b90d36048c35e852d02b614f478385410a0a13fc784877f0fde1edc26086d9056e0f0c2bf85ab03be1aba0adc2e106761af4091881710363d3c3da87ef218e3c240b68851056e1b640ad804b04d616b414741438232101a0a0c27104ee2d4a005c53702ca0dbc0c1800b0cca05040a1818314e10d2e43684691a6a1502169c4f707e1050e0a18bc90d761c1c29b818306de059400586650282061c275811920761ccc1a782d3190a0d447ea8a5905b62dd40358af71a5e1dc46e285c91066206c29e85410a06111438586350d290b4e0c3800b0a6e060c1b781650cca05044e8800b030e060c0a1873309d614dc1b781650cca050435d8bc9023240ec1a7834b22524a7435482d316b90d3e63486e9253a440c5fe42d385de0b4c57b43318bda0fc20a1c53703060dbc0b2800b0cca05040a189311581050e29b818306de059400586650282061c49881430e660cc41fe86e9253a343c38088a70c4a1452198c733196e4b9c1ea4143830e24c44ee400b8306002c1b785371b0d0436234806d1ff5002e086800b126213ac2368541102e20cc0c18a7d069e28b4535927d04ea295a086c00b0306061c4bb400b9262061c275800b066202fc2368eff102e206c3f787e91b8a050c7a78119021a2f2481d927917fe300c19989de821b046457b8b6900d20432198c1871262002c05f81191dfe206c6e287ef102e3d3c0c191a5021a2f2481d927917fe0ccc79b82751761043608c8af716d230448638f0b1ffa0ecc61186a90b920194374926e817f27745e489c8801713ac00580bf08da3bfc40d87ef0fd237140a18187126204341ce927d04ea2eda0a1c06d20ea2ada05fc9310016061c08681430d760d2c08c84eb10fa21fc374832506460a4c148927d0452089c4e892bb24ca0dfc40d87ef039a273c2e8901b0da2267c35480be839b207c1cf81cc8287))) (q (q (ReplayFast.packedGroup 6 0x4649499021103601943f780ff015202bc1728c0106ba4364951911505220a4c397865c85cb3c2c7fe86a90b921c0c91883f481a70314005800d02ca14dc0c686e30a66309c5368c2b184a4a4c40c87e501fe439c44d40c5801600340b28537031a0204371922d0a66490c27591a125620314291853d1036073406984f714da196c60041cd8a661b8c249851f06ba43643308f7881a7002c00681650a6e0634040853324861b8c91691a1256202ec61240c58a661b8c249851f245a2a8c05d8ccb103e0314639835d0d8e43647bc902b0ca9031605d8ccb09ee13ac32d881b0a82111422a80d319a90206371922d0a66490c16d92a1010202fe2f88a6c81030d7436391151f160b92006c4eb001a020405f80c5030207341758c490a4614f440b8f4f1846057c19b816b13ba02e4061827d18a2404c63142eb98920bac27585230a7a205c7a789dd184630f47408c5902be0cdc1c88a2c85d713ac62485230a7a206c3f788171e9e12ac3548b610da62274608874314ba30f42ea8b7a839b03140c080bf0102003427582eb05c231244ee8c1118462da4291846302be0cdc29e91bf1032206c2ef87e90fea312461e8a5d15b63162062c0bf010200342758c490a4614f440b8fe71e9e145205fc081001a002c27585370d760cfc15681cd017e060406286d50d520e1c291853d11ae205c419906d0dba1bfc38187390c5e497a1c3c00d010202fc35d84eb067e0ab40e68181018a1b5435484ab179230143fa8a10818b2f2417580c50a46235c5ff87f516ad03165e480c48697148462041cd801a0cfc15686bb010213ac0e686d50d5202fc0c084ab0696148c29e8817106641b436e862a817f32f405f8a70839b003419f82ad0d76020427581cd03020e1c3e6834b0a463a0429e88d710c6206440d8c15183614442ef87e90f710d2e60b920106950e1e5e48117025644720e6ccbd07fa02fe9128a6a8103003400585370dd207340408181017e1ce46df87010c3616641c3839d09d648fc1c784130a4614f440c87e5082a118494d44139a2e09f450c438789d614dc39c8dbf0d522d8437487010b32186c35d833f055a1b541ce84eb247e0e3c06285230a7a205c40c88330fca106483640bf801a13ac05f8c490a4614f4147800d0102060405f81cd13ba30443fa827716d102fe0408181039a1ba400684eb0d760cfc5e482ad070e148c29e88171066493438880b90c6a3f7420986d50d521c0c31780bf0fea05042e5826b1369104e275800d010206040e683870a4614f440b8f4f067e20cc836851102d2045c35d87110c6a493405c8fdd05b60bac2e5808b1e7d02fe05f80c3180d0ab62758d1a818b0bac60287f516b90206374800b0a6e0ab4209800d02ca14dc005818d01ca056c0e684eb0902020462485230a7a206c6e286e9245a29f4608892302320a2c0328359018a0c8c172c2910f250206374922d09d632f435d833f0102148c29e88171066493438880b90c6a1894864911b0b9222642628690855b00340b285370016063407281cd07821ba4275881f05ca1ce46df87010d52186c34e8c490a4614f440b881b10463d3c6e287d9061229f463182ad0f8d1a7627586bb067e44b419f86bb197a13ac1fe8a790a46118429e8863103214348a242e5839a207c00681650a6e002c0c680e502b60b9434e8c11103e1ba4916892325be3dd234ec4eb0a4614f440d87ef102e20cc072815b0dd248b435d833f249a1c4405c86350c4a446c36a86a91c02129a312c6250fe50ff61768a70839b00340e6818107f9104e39c8dbf0e0216641ce43fda2fa1ba427583fd0a4614f440c87e508261d1c315c4eb0a4614f440d87ef10321f9440b88330d760cfc83686d50d521c0c30d8e8121d5104e27585230a7a206c3f488190bbe1f9440b883305d60b8474087470d760cfc926906d0e2202e4288850d0c6a46fc209862b15b62fcc5ad462b867e20cc35d87110c6a493405c8bf30d39104e7408523180630241c8841287fb31241c3cbc9180a2744138927d17710736374800b0a6e05940c681cd070e1ce46df87010b321adc059841a870f00340e6838709d60b9429183fd0a7a20643f2862b0e8f148c3748c59124230f2315c4eb0a4614f440d87ef102e1ba49168cbd0d760cfc91a924d0daa02e435488990e06131631584a786b22e847ba438789d60bb4901877b14ea4a24538845b0d76148478383911e7a218c40d86cf0a221fa494c41cd82ca14dc005818d039a1ce424986e9016602bc84884c521e90736006838707fa1d1c37490d70a46059429b800b031a48b453e8923187a129c5b480f1216a12b435981cc8ef70bb453e47478dd213ac291853d10361fbc40b88330d760cfc9268711017218d494b862597e6426a1fec00d02ca14dc005818d01ca056c88d8c10870f0034172c081189107363238bf2810332f4538400d8016003427582e5184d00360e68181001614dc374800d25621ce46df87010c3616640408387073b1adc3508ff308350e1e275923f071e0e1c29184610a7a48e420a4387870e1dea040c5370e7236fc958917d07fa12348ab92d11dd500360e6800b09d6003461385230a7a206c3f7885101023b5c37481810daa1aa46df87030c5e1a2c27e86e90e8e0e7405b408180160734006885105b604ac0c0835909fa056404091fe873b) (ReplayFast.packedGroup 6 0x1302280d1690a01184e3098408980738940e98e5285a306740cc82d08ddf1bbc1b18324945b16bc3028a2c904f3e547b78f530aa2209a5fec1bb23b2175a5fbc33f0232377a5f9c6bb0b612f9e0068106979f0dac07087250a3a463c2214bcb95fe0e445824b879862309c4fec10715f905260a48bb513fa2e1c13a89a293fb09b413789fc972b263c08389f68ce714cc38a8efb0ce6147a5c6c53322c1128e251851e96ff06640cd826496f714cc38a8c988ce7184421684088cdb19cc3368ebd0cce3afa339cec11d8e19cc7654b75a2b238d41198e1882df0eb422980c302dd2d860fe920e96bb3fa44198f4d09761c2a5adc4610a7d0c5e370815f068a0c5a595c35f1e6d2c6e370878295b707fc0484ad18cb2205a566c4eb20ba216a4d5c36513552b0608e82e702891e0e16f87828f171aec176878a87ab0f5426288169563136c3924aa585da3f12502cdb521e925f67e0882686bb25f41ae807100d628124bec97d15612a862ca83a6951f18048fb4399881a0f1c1cc484b845a18ca34dc69b0206212a543c5971f311dde1f7877694130f9c5044a81a40a069253fcccf08a6337a53ac2c3203129a60ab83ef012916362c6803103492156017885500e9299e2c181a494c307540d24a5d8f3a1e94516c1bb000a086a508c2df227528262ca85f493bf13c47d049ab826603840bb495d9bb60f2475d49378046005405b49218042004c05b491d8b3e42d244ec679079a282244dc6370cb1215690b81a290a71aec8d645b189d616c2428cf931f5a165c1fb48438d762fda41ec6710cde3baa3fece810ffa2742401c6a105352006371872703411ff6231846918691fce0a8808c8fe30d8c087c6ef0a66043a3e6c0a509b51f1e3778f2b1b511ee60ed91fa8f5f14d491d477b8e8e20dc42d474789d6150232ccfe91066196239fc4f305da1b52397c0391f610efe71481df1c1506b60d683be8dfb1b8c39486fe8db70dbc4008f048da71afc15b46af8c8e1a3a34ec52308c614fa25bce4f0601108625b84210edd196621484270976422a32ac8171066216c40d86bb023a0cf495e416b902e05aa315c33702be13ac93a90171e9e03ac7cb416d867e05b21eac15f0dc240042a0416d90663d3c1ea416b82da05ac25a92e48c4b1e048cf87fb096210a22f8c33f073f115c0628817073d177e7fb921c8b972cac58d45c38d86434a28ac0ef24b9144623692508a0b00dc0474501a17a1c8a209c4e908d2030c20944c582be20cc7a786e12495059e0918166873f030c22b839f0a82141428084b102d6424c4f4442381861ff4213441988aa274a1cec661073910560618457073e14fc19988170e4a3d3c7f48635151d0e1e841838688270eb44ae43fd88ae03121eac16b02da144425c439f88ae14fc0628816873b0d8487743979e9e20cc38787110a2249221c3c8170a7d0d764d5806d17190d3e0e1820e85d726c40368b8e85cb126424b829c85c713b416f885285931dc40a340d380d6034a147cd350b86460c2829016843f003461841cd89da04641a386bf0f5e35ac2828f2082cf1afc7904143a1d221b2069c2e3028d03167f48f4f018602060b6816b097a412a024c11902d9003600581810102003437180c5009242ec275903d259a198406985230a7a1abc32c40d38272311413c8ad0809313ac06980490a4614f414789c904fa3032069c4eb01a6148c29e828f11de23b432440d3920a241c32440c580160604040800d018a43dc0c08e89207a0522024cc05069e3112005c14301a602040b2853700160634072800d0dc64b3485d86350cc213ac0b385230a7a205c7a7821f02320bb40e68743183e306c47a88f1183211848788048843f13ac291853d14d629cc1ff8422839b04643a188f311ee3e9439f4167982e31145388c3f066e416c90e414381a60034371835d064a436412886c70a66198430a82270812147c26882d705b6133441e8e89222a0a4431a81cd21ee48b492181650a6e002c0c6808109d6059c291853d103637140a1821f04e6295a10fc119051601940318792828713ac291853d1036371440c85df0fca205c7f48a7918aa31340a1844907fe3d341cb84bb093a251a0b3cc4504e62ee2069c08102ca14dc005818d01ca056c0698bff180a29a436d88032525034e04081650a6e002c0c680e502b600347448fef25063032040c00d0dc6002c27580810302034c0b38c13184e27340af92e307a9059e005800d0102060406984eb1826309c60085232245034e29b89cd018a43dc9588275258103163718e8906c23fbc88a912f0d42341a040c00d001614dc0b2818d0102031406983c11826057c07286e30a6614dc61388fd11f229b461581192526205c7a7921d218e059c1998c01017211dc9668fe5185218d432b92b10092237416d92a1011206fc954820905a246dc798870281a7304c0af86e309d614dc2968c2711f623fc5368c2b184a148c94981191e7a116c40b86a9179e3d3c19983410dfa300495886c70ba2429c8618c28818b0204005800d0dc614cc6098c2711f623fc536815f02324a4c40b8f4f1fd2431c90e816718020ccc05c92cd0cc21b1c85d86350cae338461490f11e9a30941d5881f073e013432e885f0d661a9c42a82c9043d020606980c5001600340b28537031a0204371922d0a66490c6138a6d1856)) (q (ReplayFast.packedGroup 6 0x242447f80bb249e04940b78195062204cc17684eb0cca0f04294838310021ebc16986dd111a21c4624845707fe148c94f88171032206c7f487ef1b8a0d940bb80b9084e109425e84bb075e0ec4210840705162bdc36c873f02c2058c015857f22010c4647f924f02de242405d8125032a0c44176862b197a49fc446922f10f50c460b788ff249e242405d8125032a21dc22b877b2176231a0cacdc105a642ec275819518924a7c40b8f4f108e05ec46342d38ef611244834195914222a4224877a82df02ec0b780bb032a23fa092c0bb11fe04940b78195830a3c3c6e088cd04ee22120b7c90d031205ba092d24f017623fc484833111de19941e082d3024a07440ca84570892220a0cac33505c21af42758529070615043bd88171036208c3da87ef1b8a1f6496186d906ee15fc331811d0766284448c82b7056600ac2d6831306221a6c35684910a42100c3e8412585a60e2400a838b003a023409284f707e60fdc22286890ef6065449142d385c21af42758389002a00941c58023003a12041c987d50fae1fbc69a86d91e0e4a7c2e482d312a50e4e24084eb07264a7c4834393866a0b841bb83290d7a0e2440b881b10661fbc6e2885b0db217241fa80650766225491788a88663493c05d88ff071248fc7878dc1024b0494465827713a904962908acd024a09dc0a0922f119d05be1c480150716007427d833108fa3baa082c33517a902ee47f8909020a05bc2b780bb12d2253c2748393227102ee2418e8111fe04140b78483017604142f7816f129648f4257472191821c760838956817724242b784eb08aa1504484856f102e20cc42d80bb0cc748f445440bb85da02ec38e456f929a25b44b2844f0ef61742241c105122605bc082923d12be120c48483890ade15a433187391de23b7c31b89628e3b48f44a845d1a47a25ba257c56f0ad22594484896b0cc61ce431b8ef48727205c4198ec70e3905be0bf8537020a05bc461896d020e25620b7c39311fe24240b7894f12e23b1c43587fb1e82256a0b7c393121205bc45d88c708a23a2c45e416f91fe15bc08285690726198c2f78909095e13bc2e881890e420bb40b78df511191c862e88909004600740718185115237f443944af8a6e041c4a2416f8232057c19b845300da05bc93a90a90cde25b21c9c52f071a1254371851e820b23fc082890303120e4c0c2853711422294083817f111d0e4e484817f07260bb43908447095d1c864418e01117912be29b84af020e21da257c3ad119222ca1c9c3ad12b6222c462844711910416481890d120e2424274929f102e20cc29188ff020a0e4c257892b20061c7691e8970895f12bc0bd88c4895f235c85d8970872705ec274929f102e20cc42d8fe9197e18d441187d903022f9c463888f05da1b8c393922f0e4222ac199832906ed065637187270e0104164868907121223fc242810482d712bc448410589d24a7c40b8fe912aa20cc08280b9111605ac91e8971200640b4495410589d24a7c40b883310b60414092d23d11190416274929f102e20cc42d8fe9197e18d440d87e907fe113c1d68389070615cc01289e9020a231c3d781250dee1a442e48e79079e01b44b1923f1151049634982710c5e23aa082c4e9253e205c7f48955018202f422783ad07fe27a465f863510461f6440d8523061214a437187271b423b7c390871d180e0e4c19982a11d1a0654822810506ee1d1417082ed02493be673b82331d9d23ae474877b11d505ae4b488c5129e115c19b816a9dd702341f94ed786d23f5a198c389071613ec23e83309193057c08c9284895f01b403588c88287050c80140818a460ffc22b852902be030c04092e3095e1dba763c3390dc218dc3874bd582be2f52756c52f24753a2637487ae8e5f08143974e81871248fa73cc4e91f8d190e2fe85890c3e3d7c8e846418c8215443214cc7866e331a313c62d0c4d399636387389cc315fc1e48060825f1a844018f31025e009478e48378dc241b441b82fa9cbb18dc5ae4e5793be2efa72ac4550c6e2b42710c6e10f152bc635e833b024643f457849b78232420c16f89b693bf277c29b8bc3020e2ee270cc27d1781277e0bf8ae88f7b0e5c3de49b78ee2277a3e3c7c702ed202e09189b70da51ab635686ab1015384e1d68bf69c03030c22983ad023241dc4ef4def8ed24552010c01b0042038c5bf41ad9f4e06b26f4d1331376116c4dc4dbd87da1232209c32707fb1a84970416b8186104c1fe816a9b5f36bc72a81d31c4d36be0f281db1c2536a634b91210d2936666de81d31b5d1e7e3cf82669b0f07a472b4d5380e2403a69dc4ed01a704740694d2f88ea43b268dc5670be9343e2318de897c31b8c7dd4bdb97b6113c5f04bdb97b611245eb4d078b2a42d2161c4dd0586073a67cc5ad0bb247647a94cf1807e421a157c22d055d3386406863e99ab13e469b4cd185460a72666c22d1ec501860198060999708b441f4cb9845a3dfa65bc22d00723d8a0a7c053029e0232657c3e30e86023a654c103243d32661168f7697fb16b45fe4c8f807643fa433c3c1011d1f8e3179244872f0cfc1cb4743a4e20e8a25cc8670efa1b8425c874281031fdc3be80808737163c1cd87e30345322e399916e990b01b422980ec98d304c426e4c35875a114c2144ad195a22fb2604c5211599301e29390cb22ce) (ReplayFast.packedGroup 6 0x357407381fd0b76350410a83cb0cd635da185cd3103ce00b414c878f0eb60a9c6a087871f2a046c0d98d6701e60c2c6ba832b079610ae3419174879735d42228d31005a079c14c87871f2a046c0d98d670a36124c6bc90271aba35f40fe805b16c21a345d182bf259a2e945d68bab0a4235b438485b0865719948ba8d79204e19ac6ae8d7d1aee07f4909430b83ce00b414c878f0eb60a9c6a08791101e1e1c7ca858323de35e412e81911ab9046e69882a102350bc634181b31ace07f42fb42b1805a079c14c87890f521e1c7ca818f045a06cc6b390271aba07f42dd82151aee19ac14142158b221a242f9411b805a079c14c8791101e1e3c3ff875b0a6e34ac2478493098635c42a4811b1aea08541e083c71e5a35ba10ac1b31ace03ac01681e705321e243d4878f0eb6063c11682a700ea35040238d5d03fa16ec12e82151af235dc3348282823703ac0f3802d0b0619e41e682a70bb21774237807500f211c42d385ab0b5213cc1ff811b09821fe421542a18a8e35f214cc18f045a154c77b41d589261f2a0dec49709261c720c7cd690476124c0d98d67037a35d40f48b5310822ed41b88d6d1afa146c0c78d790e32075438189df0cfa1ce20eacd69047635f424981b31ace06f46ba81e916a621045da83711ada063c6bc87190b061d3c3c8880f0e9a1aa46bc84931ace2d4c4208d7d0df6277c6bb87390cea187c31186850aa217fc6b885d90bae0f2c22d919317f1063e0de8d7503d2160c6b4823b092606cc6b38b5310822ed41b8874f0f22203c3a68787031e19bc2d390590bae13bc2d38d7d09262ef446a8bc103aa35ec35586cd13be15643938bbf0c062f145dc845b2361075637d82b11aed06f66b4823b1afa06cc6b38497092606f46ae81d316a6081c4208d31176a00b41b88d6d03aa35e481387950f123bdc14c857b0d6e35ea0eac6810e32277c39c41bd9ad208ec0d98d670a3607f45a981e71a62406415f82bb1ada0c946b2830b176506ce0de8d5d1ad20dd411d81e5036607543c687890f7e1ea4150827e854b125c24a8591223d0a8615282a11a810a9607280e701d234c46b8803700aa07fc90842a184b216ec6b483750332146c24b84991ada0c94195888502720bc415182a505423592442cd6906ea125c24a84931e221282195cd6906ea0a046bb866b051907560f28d690476067c3a7832b0b1235da0d9c1e51ad208ec1ba8d750b061d3c3c487a903aa06cc6bb432b892600d444241d5892648cc1958d311aea35bc0de8d5d0332220c07d8d4511160f041e28d7103aa35f2445c1e51ad208ec2c1874f0f1e1eec0de8d5d0332125c24a905900c235e46bd85c122410cae6ba8d690476124c19583c9110b48cc6b74093806e13342618093011a03f41f847cb87820f248738d6e865700b40f2819f0f1e1d6c0de8d5d22fe0a9c6bc825d1a810a9e02280e700e90a3612e8d7883ab14642668547090a3f6424641bd851a06f41538d65092e0a8c24c82a11ad20c243c687cb06ea08ec19541bd851a1e1c7ca81bd03aa1db40db85af009635e412f8d40851b0a342a9c4930aa506f624981bd0aa7163c2c48d6f246635da0dec1bd0f2a1e24146ca61006235120decd6d05520754249828d0b0a1e1c2a99037037a35d42a58a61006a00b46b791c31a61154e0ea84930002011c5308a671a62163c6ba91c31add0a366b682a903aa1db46b682a903aa154c4428d65051a001c0db4885899e0b6c26881b505ae0b92441c037092a126404e8d1e90f7130c70448798b5e47ac43bc8110c7d21ce1748b6690e311a42368cf490c7138c7df484997ce335a3ebcccf19a6003459647d589fa022c3a947d18fa211942308a068fa328042368cf2886b14c426684350a3d1ebe5838be718b91d166ff8dc9027a39b238ec5930d6d1c4e79f848c863b0c7428f470b879237aa34dc8490e81198e075889c87ab0cdc1ea462589d64322086c4f10219109601a84248c3b13cc56046178a46343a1cdc03507350e662c383988a77126429d45ef84662a3a2c5c20714d101862c580608a031bc42804483826a120a2e8c2491f39029e0538616894f2dfc25345c389de2ada2b7c359239d14ee26892668a531cb484b45018d8640aa257d09b2541120e03f8f2288ff0cfc30e447d8de2170a212c58f22f6068a210c03f2466462c87f43bf8842074c0ed83be884310840f28d868843382c0f88e14880f112450e43b18b1247421c9c4d10a3d0e0e1408f8d0ed90cc61b5866101c214045e7871315610c463749102817702ec3748ead06210c4e3748bee86230c44927871d06220034927431191663a2405d42d380ca03b20b5c16b10f106562248523096612ec29d90cf1e9905be29183ff237a2d743858817096614ea05dc0bb11ed058e08c80c308ae189481940bb8176493a0b0c6e1211904961a18862817702ec092800d0e3902ee0c580ba824b22cc0be80bb824a244c47f80bb024a058413e8163111211fc4b2416384e621fc23f80b311c905860b0924f11fe2424092816f0ef6058a0b7c45708aa22220b1c1250ba223fc91e827d11190586927800d02f622ca092d24f017623fc4848495071604940b7819502c213f45c68389247e058c4ea8c091119058e78784570ef609dc4674161921223fc05d924f024a05bc0ca816110e6115c3bd866282c3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x292e2c781a494933fb41924a47a1023032522c3771e921cfa502c06d00de29524f4c06d00de291a0b7c44902dd25ae01f874290170d1c405469f8b5e18fa2dec5bd0d3d258e1b787e08ff303843fc42dd86de0b722b0c38b0ac107b601681ec873300bc1cc43e1807e0f822e1c46b0b8506c609c81b09193113446444b9868a12e21aac5a706a9257e1768a2e87f306ac1fc479f8c8e2e843cf495b953e0cdc520495985c22be24abc36b0549069e0d38b7b14bd254e29886c92329240e1ff89528ac315842b9890292ab1c9c5f0471f84fa2882221c38b071a110a152c2a50e3d04d609a81c505a91e7e323879e92a7111c831495186da172c759494f812a376a4a6c44922e6433c29f494b88aa30fa4a2c43d017524ae0cc819b04c124a61298eb0923313f4649491396aa400c5ab4909867a0ce463549038c8e0e3453180ba80f317748bb807891df1b746f148eb939243f44c448e5963e0e4459048cf97962c02281c2df0a05233604e826491970d7c79a48bd87222cea45dcc95066a3302455ceb306e63a52454c08304190a7678b829c91431b8c84f47258dc61c92391cf550c523eda26dc4db0e452276543824a912b3e6c12548918c5a17a434b43138626277a447c44b22e122362fd909319fd222e8988488910b147419148838a3a1bfa1abc34106ad21ce39a910690c7131440b85b3096a12cc81c484d8d762b22221c4430175210657b84bf1591196622a86588fff1af4173928c8a070cf427683770a061e0a3a5c4ed100a0b7c08e886910da371469a814701d615022a3cf270091140e28190e0863b151c52542cd814e0c720d6c2cd059e06b2283d0b10a0e1d2a352c0a71ef90b9629a829d05ca1a9428f445b88b647023fcc35f0ca646423f9c4af1e091f862578a7b10e630c238dc6bd0b611b2e27c8a048d3f1c6c34f86ca8fbf157c68d47cd808e16b48bc43278dd20c9a3e5c64704c5152e2a5854d0c7d1d267118231258d1d061c5838d087602ea38ecb7522b208c411f8e1e8e33080c7b8447b87160e3405d847b21651c2604f854f18da1c02376c929162e2c941a18b4c8dd7027c11546cd8a4a218a355c0350b1e2a02353c6930b6a1a5a334c6e50d661bfa333cbdb17d22f7c22d8bd88beb306c2fa8c568c8f194c05d86468cbb18bc8cb45ff8a3a471480a45758aea1b0c2ff80268c070a5416c45ff852a1a9a2fbc4f90bad17d65828c59109a314a2ebc83f0bad17ce01c81f71ec5175e6f78d368b5716dc2fa45a9a06208aa2b1c06d15c5156619087e10649154e2a989af08c2269a2a9c46d08c62e622a3ca4d0722293a24ac1ef03ce38a2247c6bb09d6251c281919288e311143a3432b867a44fa16ec32b148a0ba416e8a8c88df133c3e643d1814a05da1e5c6b9097641521dfc13306ca437a1d3c4f10fd2371485283d086ab199c83d432b865629245228a5286570cac5b582e717110cae16f8a4516dd06e603981b923f907b62c181ed1ded0c2e2ad921485eb011c0c883cd00560a22178c23301ce17bc5fa8282856334848a584e109ce2b52152c6eb0dda19748c242a18332066c13141c7838e0b5a14cc2f525590a360088090842b097472f41d5a4a602ea0dec3e320c106de0ef91da8367082c1df8b52831f124c26684c324620e8401d83f88237169c2bf81f10d9e1f7a08ac1f1240d044e01c82010fe5024e26884c302b1001e24b80071a9244f428d8493228e1c0a009c2031f61001e6a281b31ace004c0a880071a8200c408d8d7503d200dc07d82990f0e3e548ed8d5d03f648a2003c031023635d42c180130366359c26684c300a203bc003815103d20a643c8880f006e220c049909903320f041aa8d5d23de040c6bc8665054245d2003c013000e35ec0188493007643941e0811b1aea160c0f482990f2204544078d5d23de0a32058c03b2461001e003818f045a00c408d8d750b061d043c787bb002602c46b78061078a04046b840b18026063c24a8499022a35740cc80550161001e0c7822d0062046c6ba85830e82001c6b781131aba045608d8d750b5a0764009803b0f22203c3c38f95092647946a08115074e0f041f181030cf235c208ac5631105044e009803b0366359c0fd80550fe5040e2c181d90b5a1762003c18f045a00c408d8d750b061d043c787bb0f1a1dac3c38f95002606cc6b384970932127403083c1022a07440fd8d5d0226001c081903719a2359208dc013031e08b40d98d670926081c8e18d6f006a163c08d8d45037a35ec24e87410f1e1eec3a480610782045604a81390229046e07d801281f30f0424640139a6200b40c7822d03ce0a643c487a901f235c407580131af219c414140139a6203e46b8802d03ce0a643c8880f0f1e1d6c0098d750b0619e41e685d9054e16b46a0825d1ab9004e69880f91ae203ac01681e705321e3c3ad84930b6a046c152819900263574023807507820f1c5508d6e823734c407c8d71005a079c14c878f0f76124c26684c31aee0e646b78595007e49841d340f99a6200b40f382990f121ea43c7875b0f0e3e5418583c103aa35d410a80f91a820114073807302360bc46ae411b8272063c11681b31ace06dc13f82a31e3503e6698830b03aa35d410a86830782046c21980f909150856698830b03aa35d41e0802d03ce0a643c38f950366359c6bc90270562) (ReplayFast.packedGroup 6 0x5d41d480bd13de27945118b1b12fd02f66fd83a90cca09dc07480e71d86376c01b8447017a023c24281c1083a194c72f8ed104ca21e42a785fd1d9d02f670280e71bb600dc1d4816701d23b0c13b86651b2636541e08f3307c60fb475d82ab1d920e140198a77062e02f436e916f210d02f63c1878b124e324464685dd0216030405e9124862f325c691811d05be139c18b444797522db45bb8b1b14a10ea60be8c2c86f705e40104357845a02da18cc03725650b768398dda812f04d48938096854306a41254097804204d404b865102f20dac7fc83310992135c75984db017605f406b8c2d05ba22ec94382a11d2a255c6d5868f0d2a18b42cd848518da0fdc0fd8262862f40340a342c79426286c2238a06826b00840bf8135005205ec0104135826a0082109c45d1425059e48482c7198504d60be8331185a05e44d5813502ce084a163c335192d084e6608c95163634a20b3d287158104d654c8ad515ae4a1c7e2402989123b0c0148d11143e113468e402989123b0c03d850680430b1c0b3855506f600840148357031206142e689e912f62c844f88a29243a057c1d484b90dc20c5c638878505b60ba43e08319050e1ae443789b1042604d44f9870f037e132c31a854904ca11e48ee45cd9f5e06240c287d30fee17344468c470bf633247098cba8bf7211c3c087fb0bf6313a446cd0919ee32ac67e8c7109762fda3fbc119020e0bb49698c488fa73ebc0c481850fee17342e787d3158e2afc4468adc8fa7041c62490b91571173e8268ab48b9b3ebc23c86531d861524263844101d645946ed43579f5e06240c28aa3023228f466d8ca313fe334c1ab845f08f23b0a014cfaf0312061401487d28ac7158c51b806f145500a60c48185119206140c482a31f5e28bc4a8806d1bb602540df8e5f04e22c2c0e882ed1d2a081c1008ec91c7217342e7876d0f2a1e240d18ef71d7600a45e89060919325cc464899a92a32cf459d8aa5163d23264c68aa513391f4e1518665167228d44c78b2f163a2cb437087d308be01b40e881bf1d86376c59b8e5f08f21aec59883ff075a42c42d78383109308b4839456380d6158a1bdc02112a20dec52240218aaa151405d86510312008432447f7953a041c549435799b627fc669835719c51f4e04a8a491bb50b7616e90108aab15540c08b0715422a443fb884915c60ea44b3896905b60ba455491271a520c5c63882870d724a8c4f94555831a1554464812b160e327c5508a471522057c54784b90dc20c5c26282770f820a1c3e9831906ee084c16d8aa9037e27cc35c883b017203a407382651d86376c329808b09092aa68718ba6951f344c0838d288aab2c1c550815f224e2a4419b8a8f0aaa3172547cc87020e3252464c95106f62cca1abc3ad11910d060f48e3882cf062c1a08b071542057c0c18d891a520d14370816715610d4e4bf806f15650d060c582c703062a3c3fb8aa106a60d041ab8c948683041c1a04a8f830628ec5a58353162e0b9c7278e94948f288438fc10714250dee1b68ca51d650b1e38f8ab715920b1c1bd8a4703122a3c630827d13b52a3e0838c490d762a3c08c82ed25012a3e4bd827d1579291e5518119186228f60838d2686f72bf40c4837b14d22d4451e8b271c422d3a1bdc37b04fa266a1bdc37b05da2c347e2827d13190dee5198a410672216c1bd8a8e917b2d0c45e8b4691cb23945914a4596720db458891d31d650b1e38f8ab71592291455482c70312291c4ed8b2198ce2f9c4f64a4784fa2c8466283a905be291a590cc6717ce32ca163c71f156e2aa45648a450dfa1aa484082c71e0a2b02163cbe7193a0b1c6394aa9959229140c4897b154609f455e810715b12a8e5518107155125ee4c0810712f5291637e86a91642062459a908116d62d745938c0d148a2d3a5b5c99b131a262c522c2ed066a1af45224b5d84fa2cd659b908116220b9c5604b21946a28f40c4827d12e52b265648b211b123172590ca3b16662c945a68aa516952b2656487f71542212462e4ae39092339c64a82df0751212663388488fef1fdc55d4ac98dc641fc5998a3b16960bb4560c3011d292ade0c58ab69433041c50c4ab792621c7c5838d891a52330487e834515611c7e0c2818303022adc38f8be719ae344413e8a12956f2ccc5a4827d132d1c7e673871f1a492ac6759835119292a86658810719810d061a08c868a0f284c2448d0b08b23b0a1a0c34105ce141a548ccd7020e339a547c37704fa266c1768972890f33bc2438ec293d30cfc905476f87fe1dba4adca8f152227a419c8ae7133a01ac4ad49e9963e27a44c64a91949228d2547ca8f221e32b419f807112b52a3e5248aab068a2a42534ca8f14d2331c6754a8f966a2d4419c8b2694d30cfc1a28ca094cf285c1c88a0a8f5f1ebc6214a63957628ec3fbc10715a91df62be8bfc8edf14b43b7877d0fee4332530c22d1e5e1c0c636871c91c700dc471450794c20de42834a619d2a0df47474347868e059a447c637111d292652489a300e227d2524c06d00d62df2283c37f1d65120e1fd8a4888a3114427886bf0c6e0eb428340dd81ba120a0e3c6c9038d1f1e26884cf0f8d260e42f898287a314d41e84a5f8d7a0b8436c4a4f81fe472239ec62f1e5d1b7e36f873c8c7b181402385af0376204431e46598c6e19620e1c1c30f95)) (q (ReplayFast.packedGroup 6 0xbc472f8e7704a23b448f7813f07090f6e7678ec90afa19d401e809d01e602dc1218e770c020ea472f825d1da21a3c8f785a7091220a420e8ce0875316b42ec880f14b90e667678ec90cea376c7b9895d075237ec07391b907320bc472f80b31cee09443478bdc875303cc811848c8277376c767859702763b0c33b80eb06f60ea46fd82f1178e39da1d4c0f11d9e3b0c33b89d91d861a4c2f689a70892194c4d4437b9ee6064475d840d17ae02cc500413b807a376c29b83e11d7600bc07f813b07820ea46fd82a70eaa3dbc2f7837a875314dc6ed813b07d20f6c1f08ebb0b0e00f42158ed10752397c0fc8850875317f433590270f2a204c30f413b827637ec1ccc03d091a1994178837b953639da09dc597007a03cc24684850856199420e8ed10bfa04ec72f81f91f5904ee81388110d3d00266ed8ecf004238e4016858903ce08f41d8878f0f221d6c407800907820a9c6fd837b1d9219d48f7810302750dee11e81e707621e243d4837b1d8619dc8f6437b805a08f40f383b10f1e1d6c1e082a71bf614dc079842b1da219ac32142a1a04e04461278e5e8013376c7678e39004208f40f383b10f1e1d6c3dd802d0a6e0dec0048ecf1c7208f40f383b10f121ea47678ec90cea47cc410848c8013008471c802d03ce3b3c11e83b10f1e1eec3ad837b0a6e00241538dfb01e6123433286830c863b42004cd071d76008471c802d03ce3b3c11e83b10f1e1eec3ad87890f520dec3c8874d0f1a1dac3c38f6f0b1214dc1508e770c0217bc6fd80f3091a19943418e050c423b441c891f500120a0c0368110854303fc11e81e707621e243d487871f2a008429b848d0cca1a0c76890271cbe0a841c2c0e705050dee7678ec303220e641538ebb1bf6341c764869701e2198a1aec67f22e90d0640791ef1da10c7612b8ed085fb47d473b40f781ee024216ec03900a23e8c1028090859b16d410287728543093c6fd427f84fe1184545427f942a119c500416b9d863b3c34b840d02d5085e2cd90b483230f341e38ec902d7341c75d409781e237ea02ec6330c1e1d22014c2bb05f90086014818900520614010809702d619947d780951bb6017413f8b53042e17443a48185012a376c13f9259007e240475d818b06ba0c745248141032109fe0f381ef03e638e474a87191d91085e767830916a60d0413f4215881a3aea02ec72d030a3ebc04a8ddb0612087473b805d042a079c2e88e38842b08b433282150f0e1e9c14180eb1d8609243448e3903da3b2210acf951ede443410b82191bf600142a88605037604ee10a8ed080bb39dc11681851f5e02546ed866506123b3c12588150c0202b47b987a30f4a3dbc75d8f670e9a1e9c2c383990c423b0c23c82cd030a02546ed8d931b2a0bc414082831bf605fc2a1856301c63814480805d00b20d7418e84dd072204ec09e86b925022e420c8c9a7072226920b5c16b031605220b5cd931b2a49140b592a70c161ba4251416ba48a061404a8ddb02d6079c0ee81f31c72397c764859d1ed905ae0c280951bb6121c922821d1cee08b4184816b0dd236fc7f9922d0d42174478882a10b4a06443c342cd83e6227476442a19c72068c48e8eba8323364c6ca851f083a3dbc406910d1bf602942178ed11d861814338863e812f00a401080970316064416e8bb505421d24166803d23fd0a860c58bb506823b3c6ca8d930542066c49b86e91b7e147c19186a1014e402c2f18a5a868308f471c803d24b10b760108029012e064416682dd062f1ba419242dd859a3ebc4ef827124b23814480803f13aa3aec24e8ed30dd20ff419142cd9b2636541ac82a1059a36fc7c38326859b1d244ef42a184a60954166847917e109fe7678e771df220543d18f6f1eba1e9c141827f1c7241cc01e8ddb016e039c04e8dfa84ff0ec416e41918cca0744184822d043a39dc0c882810f561e9c7ae8f6f102a085c10c8ecf000615341248ef71c71064610e817f061209fc7e188ab1e6a06443788ecf0c5a1f2c32381c103fa3ce452d91dc84ff06141ac80c0812f00a401082a1012e3cdc10e830904fe3b3c6c98d950c161ba46df8ff30c62147c35080ad08124a9c48086b684ff39dc11681d10c3620541258f6f0f4e09fc14086750cd63b24768820504be466a150cd931b2a0a841ac8f372139064673b822d0c36205412587a303ea080c10087971cbe3b240c88dda858f3b4472f85fd10f10b164af8b0a8543061406041678b9e28da060c36f06021b6c74a40298f5e05ec01487af0042059c0bc902f02fa0b1406d80d701820c5c162835b054619940e881bf1cbe0a8416383c10bda3b242d6876d0f3a203c08185d91c72160441f8eba858f1214761866704e20b1a150cfc30ac2232c10e885d0de21934323862705410c5e4b183071d29059e01487af004205f4616835f1d663404605833d18bd04d6127874880531ebc010813502f60b14014413580421ebc0bd809700520d7c070821d1e2e156204bcd931b2a4272010c02102fe025a05ecf951f11025e010817b004204d404b80bd06ca3acc0bc817d135604cc0bb80d701b6030462f833918390306151866519ae27ec66f844d1d86121406081d1037e17b472f8ec90b5a0e0c11680b7007a22a2060caa713f62e140358ddb07da02347648039068102f604b8021026a0dec1d481671d66) (ReplayFast.packedGroup 6 0x1740608ec31c7208b41238e7701223b2433c81e9026a18240c883c102223aec1c492330b36000472f81990b823f347b4400183d2160c2d68103105220ac7ca87890376000477b419183d219e46478ebb078a04420b5c64f141904d6764858303d23b0c768869504fe0f048f7882910563dbc3c491f500063bda048c2471cee08b48dd8ebb01223b4433d813503a246aa09ac27f078246ec75d842508c20442048c0371b263654338809107820f7c1f7811103a207940e98e951cbe29d40a784dc8223064c212878908c647e2048c037022207440e9809100aa397a088c1930f0e3e547b78a2d0f42397c6fd81ff0a29030671c80370c3614dc22280fd01823b240f4816b24aa02dc73b874901320444768867f218212348da83c1026905ae29b80fd01823b240f484450c3608b41238e7702223b4433f9175091a37ec1e083e3013604d675d8193073610943c3852117da3dbc40c821b0fca181c20b411181823b242c181e902220f041f191ef1d7620ac3c4819282230304764866f03d21214647841d1d763c644a4819281831a246de405da27a017204bc02f0b020a9c8bb91ee80bb376c6c98d951c7200b40f3805d01ca02bc05480b302223b0c0608ec90cf20f342c187cd1cbe066404b83f5071248cc2cd842109b20edc0d58f690c1604243508578812f0304764805d01ca376c71c802d015e02cc0888ec3079a079c2c186790f9a397c10b8ebb0502025c09a8dfa8183017405780b3022202a40728e391bb636542c880c102d61d240cd860f044a18cc2f0847b25b61a920b5c5911d8605ac31990c10c1a3b448768671073103062c8805d015e02cc0888ec3015238e46ed85371b26365468381911d76025c3a4860f044a18cc33d847b0dd2061c28f80a702f60354253818101821f5a04bcec3032203940f38855008a025a088c0e51bb638e40f3802d01e637ec0888ec90b060a042cd90ff0782120415390c106821d72140ce390b06376c02281e7005a3aec4ae82a710aa1d543ae87491f2a203c0db91ef1cbe094476841119c72164434483e10c66430475d860f1da2163c73b87491a9a46ba02ecddb1c72079c0168d931b2a017476180eb02223b2433c83cd0b061f3472f819905020fd41c492330b3610841db860b0cd215e2140cec91bb63b0c07583cd04fe280434a84490ca6280a088cec301d638e40f3859102220a0411687490c1e18cc2f6899e85030f042c88ec301d6079c0b585530bca0a0486080b505423aec1c48fa90cd23c444408461110d0a866c98d95084a21542308045110e22246fd901501490a0676181e701d605ac2a983c10b22172476887410ce2221c1788a15138628948768523048e14742028e77137e472c39186ff0cd2001451386a913aa215474e416b8782079c01686650cf617b47688b53048e39dc8e58283000a1d62088cec301d638e413f8d07032219ec75d8a011da211245058a03022208b43a4809f044a1fe400689908223163c0f391d110aa26e43c38005048e3dbc17e405d9bb638e40f3802d0a6e0174764858302220f040d2858303ce00b43c787910eb6203c15391ef1bf60d7476841119c72160c6ed81e7005a123433f8ed1042e3aec4ae91ef105220ac4178f950f121d6c0d182a70e920a846fd405d9c7216443448111045a0172088c3e11d76163c29b8689091a0f0422281e7005a186c8e8839b084a1e1c3c7852117da3e547b7875b10320a9c3f28dfb082e0d742008ed123ea409c0888e7682771e243a74009801200dc010813b02d607443978ec903be07c472f8e9500aa044c0598f62842b053c04883dd07d60b0a0b5cecf0a6e0a04761867702d602cc0d78ec90d2e0b040448f61042a2e62160cf731d7610348d9416b9d9e14dc1408ec30cee00dc54d8e771df218040b583c105823b2434b857d0752154c0fb8e5e85833b0c76791bb040a3aec2a9840d0d26269c22b8653172505ae29b82811d8609fc34b816b040a2e2c23489a6850300dc76780fd239a3aec2c38a9b1cee3be416083c107da0f6c7648dfb0cea17bc67c87a31ede397c02787a700aa47bc14081131da2096c45542c181fa3b3c2468485083a0b746fd88070cca081409f868300aa0b1a09dc0091d9e364c6ca8e39047a04ec0e881e503d2074c74a8ec91cbe46ec02a901914ea3aec160813f1d8610343bb8037012202cc5dc413f806e03f4908413b801203ec7678e39047a0024010813b078204fc761867707d23aec8dd8697063a2f8c23189c2863b3b3c71c823d02760f0476183e91d7646ec34b8ec90cee092c18e8dfb01d246e41788e5f04a23d0a18ec23d1d860fa475d91bb1d9219dc1aa8a1508920c742c485fd0b4e486c8f7435588c60d5418e43e9881a109209fc3c1047a16241f183ed1d763b240d186750f221d3440785d90aa2187a09dcecf1c7208f409d8ec30cee04fc34b827f84fe0dee2318870827f16248dd8ebb034610343c8874d0c4504ee7678e39006e14dc2468485083a201c332823d23761a0c75d8ed1034617f43c3880d0d3e397c02a8ada8013002401e8ddb004204ec0e881f31f623b2209dc13b045a3be492287088277376c767853702763b2433a813f1d861a5c075837b07ea010427b875305e202cc1cccbe308922faa178c407142904fe7678ec90afa19d46ed839907820f6c6fd80e72372))) (q (q (ReplayFast.packedGroup 6 0xd0657f846b16110b260838a82852f170c5144135826a33020d5c00d145d04d625c8b4a803f007c1fd802706460a5c241406b816601aa08bca8f169901ae0be806900d502061648cc880d7062c0408b07030601ac0c5808119161ccc31787050dca482491782db0ba222540cd81ab0d6a2c2c354813509da1b7408b86bb0daa464c42c86351a6a11c434941178d5204d42768601133a231c5a290151dfa173c364881b022e12fc3f786d70b9217543478b3d0b7e01320d5c7050d52127c35b855b14ca36a434784450c6a2c342478b0a826b28fc51c8a4112e61aec2318523128d02060358c8b0e6648bc0c1831106f2020409a8a47183a317462f861f16c504d63178705112a066c29686a90dca1b9c36e922f05b62b5c54c8ad512fe2aec451834502be06ac35a90150d4e1abc55d8a510b9204d41a08d0715660d4c2778de11a663774311840f0816144a0d5ca9902be228c31787050d6e2b2c2ad8a65092214946d4868f088a194c3b78ac4810301ac399862f0e0a22540cd8c8b245e060c18882db03561ad40068081023210bc23a84e9216e3d3c40b8efd188d13a62e6860088eb32d42e78b78885f19fc4f840818dba193404088a514a610bc4c08abf02be17fc23a901508c6148c55a806f0c9646fc27488310d1e42ac40d41ab80d61ccc3178705112a066c64586e50dba48bc0c1831105b6451c24f86b70ab629946d4868f088a18d43298251001a06ac41280650102046429c834b8a460d2a040c64d085e2b1c4c08081157d17460c183028aaf23ac4ee406b80d201aa092ca390a460492164cadd1a32198c64d406b831601ac49882db0592155c5a4827b15c9155e16d893100d60b240c18adf05b60dbc2ab827b169d155e2ab855980be2d022abc46d0ba618cc51c8a410a462fca164c997133a26144cd899913261aec8d3406b831618fc4988183062201ac2ab8607030624c431f831100d6155c16d85591a520b2456a4559830624c431f831100d6193c2abc2db06de155c2a98559175e218c5d5455985b60dbc2ab85d10e8e218c40d8b9d14aa371429185588aaf155c2e6886315b217bc68a45cd95ba17bc68c455784f6173402f8c811a2d01ae16d836f0c8a2d5c0358cc50aae2a72035c62d0c4212fc35d806b153d18fe0c5863e8cd3041c4f6463f9262060c18882db06de19ec4e5867f0cd218fc4d98c8112e919fe5149225142d18fe27585d30c7d19ee3338a208cd3017c50a46678e3e265a331c8d91df906ae00681ab136105a608c8af71e4a05a225cc4b91a5104962758a41147228c489b84630249193e531861f151d11ee23d89da8c9b2a740068a3281a727bc6358cc3210a034a322ccc10c8a2c922abc11900d713b403585571dfd19160838cb08c87017c622463f9bea2772319ceff0c42206c25f8dec8c5b017c65946238d761b5a310c4eb0ba640142d9461fa16e04648d442239dfe373c420401f803e088a303caa915c91806573800d175d17ee2b189848bdf04642e745e180d603b22e8c05f1731173e2918463248d173602f8abc8b97262c08389e28b8728644ce40199e6200640ac428d8a7a205c14684c5210631ba146cb2909922c6200cc0190519162e2f683f68b133b6c1868e7e8b0f0dfc108442b8afa06d4215455998c631944208b688447088c2ac436386c61f1a2bec11d0ffd15de2258e5c8223077408840f783f603da2bac03b195d06f632281bc88570b9c21540bf8db602fa163c0e5058d0c6624c851e812f07cc04b40e383ee038a077c0ef063115862bb85608ae724ac3cf41e383c61f32237c53508dd0a661a882988aab148c4a645518ae615d217ac1e305e9153607080bb21b9141e379910a89b70b8438d44c9a0ba400a25cd0fd192912ce7a78750894f191c34844879672003467642ef85de3f8a235c46b00da1fbc3f48dc520ea170a14ed02f05390e8679683a10d2d120635486cc888f172c223447f98922c340838c6488f727440838988817f02fc7824467820e3102164c11918e201ac26284b305910ff61fe8cec88bb2e544ff4447888e357c63e444788fe111a217c42f147d03460688982888f474c588442f95ba0d1454e442b8d7a215a212cbe713a110368018afa880f2c3c42d8b18880b216c7dc873e88031aa439f43fd9672041c66e43ef954628d2037c3ef00d601bc55a43ef941601c44c042eb85d6294a1c6ca0517210b06160838c87d7352c30543db815a46221d8c2f1143d0e3675e8dd507923ad21c5c38b071a25121ccc42f014d0d7604f8fbc86ab18c4391434187da3f8218ec1f907da00e494542fd8762011c90c405380a6218216ec58b029e16da166c99f00da290a163c46b0fa10b0e4d38b8b00da2932160c2c11d6e0f346e942c1878a0f1c6eb412f833a04ba11bcebf1cde08dc71842a18c22128a0a9c15302961372140c53518d1085609881768357294c0b18b9e80c33d9c030419391c60842071c0392451016602c80e2832305d40c6413588ea02ec3e441119f1e409a081c23d1d8903de02a803701fa085204bc3c9012d03061e083c71a0e3ae205bc5af10ee47f2050c19b07f631b2048c05101ed00861f6802080bb01540ff813e80431a0c16640098042002489e805d01f601740608ec3006e024492a80b70e9202740508de91bf603a44dd844908c226f483389c28123) (ReplayFast.packedGroup 6 0xd2c29e8817035624d400688b4835720cc0d588c51172216c46341ab801a13144b8410b82f621fc0bf893700d6075491e80bb0ac203841c58445021609f44b6893312ca1dec4b7415d8e4225a20a0c0b90885042e05d8939125a24f44a1852111ae22e40a189ab124904161a5853e805700ac146817914ad00ae0a08bc500563f24085802b027204140728e570a6e3f6c0c6410b8056042c5da8fc9044d042e0a08bc5020a2ecc085802b04fa2f044008ae88217395c3158bc2820b0414574817b136904160e58e56805700ac72b8537035604e40c6822703562ed401590091c3226d2015cbb103560a8c0bd8ae91cae13b45da8f0710363714508810b05be0474810802b102e3d3c17181051e124224197815d008a0ae43e242a382f62ba41518bbc8573234446a873a8547395c0d58bb505be0cec00682270272239c4748be512aa4a4c5fd881708c23d3c69c8bd306c203fc1808e98835706ac1b78139030e05f425082a311a62f340c389c51cae2f9477e88171e9e431c5e942a39cae00344c38aeb22262bb427b865b20ae2bba113c141178906ae0a0912b17890506146817b02fa2f0c5da81411766395c566852317710506374853502822ef4249835f0a0e0c941138cf10952132c0bb80e103550a66276874b0caa453a0d9c4eb246d05060a081790519050652b81411cae06cc5da8bb109c2148429e881b1b8a205c41987b5067a1afc0ac87108283050472b84e10a4214f440b883303662ed45d9885b17850506146817b1356050452b902f0172395c27085210a7a208c3b38bbb176e32144da414194ae2eec1e0902f0172395c0a08457136905060d98bb51cae395427085210a7a206c3f78ad10c7218ec46a88d1178626d435d91490e7e05040e886ac851b395c57481cb801a2f0a0d9c49b06de35420d5c6e90a6a1024976415989da047416f85030da6400c0a3832f16e2409a09dc13b0435042611f82331ce239d43678e66819f3be4118823f1d0902161ec83e509b901de19282b9064d006641e8ef50cf23bc2001c6c90ace159409584f90926000c2fb801903960b5c16a8077152e16dc0d98085063616a2042c4f90e3a085c25440778d9204ac24984f903960b5416b89530a5e14cc6a3807716a606cc10485e30bca02144e0848b1b460d4439c40779ab2352c18d854e8033072c17c80030bee13e403b80190212033c6968d5507ce12a2067c5670ad215ac00185f705ee0be403b80190a6614bc2ad828d16a6352c6c6854f013e1ce41ca83590ae6033c8a041098bee04245a98d8d042e06aa084c6cb1a5900666ac8b5302a234b2001c4ab000601ac364856b0ace156c146807709a6145c380922b0032042415d829900d648ac27c856b0ad2159c2b2828d0f9243d2084c2f9112a04ac36481cb05b204242b5809f0ad2009c269825324d201f4269856b0ad2009c365926880331b24095801903960b5200cc1cb00ee01ac00185170e0248ac364856b0ad2159c2b2812b09f20b5c15185e30f92227418d801901f60562151c6c900ee01ac00185170e0248ac2698a848533191c2e3407789f2124c095828d00ed086e77486710cee3bca09dc66f0cf23bb2001c2490c5e01ac146812b09f2124c123800319aa0a643ed4003851a04ac27c813909261bec0018077952e49c2001c247045a16941518d5b1afe04ec6d3860505a216ec6b181d30eda25f43ca879b1a861e247c0875b23e2068c10d8d3f1b3a000c00287db078201da168c4d3058f1b2480e413b9ab616948f185c11b4a35546b185830eda04ec3ca4299952e145c91586fe851b13e48c3427f965e003466d41cd98ca2c2c60781cd14f5084e45788b3004d06ae37d8cd480d702cc0354135858e09fc5038213143d045e4018f5b053502062ab89ca80d701ac040887302fa045a097d0152339045e08b8c5d022e2c2c035808106222bd408b8fc9025e10bc61088d710c6148c68a412f81023f246324117825e2c1c0408183062204bc53181171902307208bcfc9022d04be006808100d62bd458481ab010204d40df812509d600341a8831100d62bd42d9846d102e206c41987e9051a2bec45986e102c241e45818635207e098c06c80df160204bc2fc8aff00da0d045e583d6825f08840df835100d63d141688f15025e0bbc3818d85048a0a6495f80830aa10bbe37290150d920a62146cfc9161904d60928183001a01ac0408af506de28bc09a85590d7613ac2d9881b0fde0bbc56f413581023f240068b0c824b00344c440d389f23e4c3b4897919a902060be80d301022be2069c18b010240d40be812501a60c444988081161a2c1c035836f026a15647ea87330c5e0ccc38282ad1ffd04d677f881710661032092c08102fa2622069c183062224c404080d302fa28ec5198a410dc20492069c17d12e502060c1808101a60c44498818b02ca31ac64b813519022a22069c08102ca060c498831101a6062c09a416995ba43f454e40d383160594376828d238e13cc1bc816902be034a1bcc2e70d7a048c0358c5f112643f440587ef1b8a42fc5bb428d93de43f4511408182ca060c0068081151a13b4644852312620c441468c9a8103060c0b2800d12620de4188808121fa073432643799302073451442ef89e60bba1a9c52316010b1e1bd82c71a0a117c6884345816a4b2a0d5c1830355)) (q (ReplayFast.packedGroup 6 0x88611d8e3e835708ec6d940df847638f200ac0df002a14fc12780d500d606141808209041617b405a909881bf0054110865308f2066c0d582cd0d86037c129824f033611e43298221002a06ac16680b50146066c011828d0c0506ae1dd81aa859b0bbc0ea85e90d2106ae2f190a2802b06cc110853f01c2093c12980d501be194c0d5854f030a11e4348806b0172151429b819b1fea02d400a802306360a5416c847f059a2d9c5ab832d15bd0b363f083071b320c1c4ad8f51095e300a0d5c06b0366151407084470a7e093c12980d501be194c23c81ab0a9e1a420d5c06b05fe11e42a783e9059a0f040c28ff50fe6394c7128dcd1d363a6407581aa859b11e428a80b5074a0b321f4c54f08f2179c2ca8515059b061403582ff0fe638946018dcd1d363a6474b82cd07d114fe06a88a68513011c1449026869f178c1a7432f8b6a0cba29cc42d0c2514b64ea89f5072227da1edc53507b504060a8810103190afe15f8266892b07cc24a452788ca009228bc51719be11644fd451788da11544fc42bf857e0992289c4ed0bbd144605c85548a070eac3f5421ba01230ca09dc13b0cea086a27cc2550429078e2c083c903c50c2e32a8f0682b309c40ac422d845a0c2a015c22d0dd5005600a802a864f0c9c015401f803e00aa274d16d005501ae035802a89c308b4857431b863600aa00bc22d002d0d76116835c814308b40504311862200aa265c73d005513163f1802a85fb0bf401544bf912200aa25cc65d005512b61168708894308b42f9449f845a175a0a4c22d02910896116822485df0bbc0154491845a4302247c22d19e1122e1168f9e890708b46364475845a4552238cbef005511ae1169254889b08b495542a3854600aa221cff3005510be1169272835f08b40d74429845a3dc2213c22d225d106e1168f60881f08b47ac440d845a3d5a205cf370055100e314802a849309240154243848600aa123c247005502d605a802a848b09140154221844200aa115c22d04550fee318802a835306a401540ab815600aa1edc133152d04be097802a87af49f4015430b8e1249146df830b0836183c2cc81d48797125c2b686e509450efe595802a845f001c118822f1a9d0ec6530809f02090e560bf84468717290c2e98a7a87132d8c5b3800d15bd0dee4d8827517550de6006898486ab01bc17543519d261b3c7624345893a3b321a0cebf047a38c2197c61503a9005600a8344864f00548ae412f802a04ba00fc015003d034600a80d0863700541ed40a1802a0282140c0150501085600a82148623005424142fd802a0d5217bc0150bfd0bc600a83be854b005415242ef802a189a171c015201504c600a813085b300543e442d5802a1e4a168c0151ef90ae600a882c856f005432442b5802a4a8a151c0151b090a3600a885e849700544df4227802a405210ec0151ee9084e00a8fb683af00541fd41d5802a15e2013c015004d072e1188e6a8207072c0818e32839708ec11f8e4a837701ac7bf41b3843a00aa0d5c02d03ae0bf20aec5310912368c03dc07b02ba06ac22684571a2106ae1d8807b80f606ac22a8459142506ae03d8a0f02c711b4685415d9a3a0bc42318d0c8283411c2a6410b8c5e00aa033c06711f6050408581ab115d042e0ae8179021505760a080bb11e6057448f833902c606cc83289168367066c0cb8377065206668a9802a82bb02ec4798163033206cc457815d02f223b444b833505be0ddc9178329005506ce0a081ab801a245a0ccc0bb11e606ac4578337033106ae80481628333050405d88f302be2114291890482c7245c0128163115e09f40bd887c82c700340a0415d8d8e06640ce836902660b620a0c90b02fe245c45781071209042e48b82ed112d0416125871d005502ee374922c80cf061c0358920804b0094584806702fe316a056c0ad00550096033802481673cd4015406781662c24033817b13b1019e630806718c602cc58480bb185e042c53c84ed0a6e0bb414c8739181a26ac62684570ef6150460f881b0fde271c46d4067820a05744ec80bb185e042c53c8c6105da13b42938331189a115c2a0881710361ed43f78dc50282303408e861d1e160ecc35e91131ffa34ec3548067187215fc7b48c55092220241d785d910523e542c281bb056a0adc19a8ca882830cc4626836b02ba276408586e302810576630800d02f62c220a0c0bb0d8e1c9431a8c610a6630bc53c84ed1222243c0b18457161215040998817103605dc7f487ef01723f4461a8429084e0f2c0e88c3907560ebc20191490e7e01343568c54821705e4082c0b3161102ee630836f0a6e190a059c00d18c1009693d8c60804700540cd8af2803b02cc0154015802a061c0e5801591fe005448d8023003a22ca011c01502fe243200ac1d511ee246c01186a9002a0bb4275901f247a248a00ac015071248fc44c4023802a0e242564015802a02ec29b891b003b041c4834015821600540128023003a084a05dc2270356042c91e80bb02ba041428884450e8218d4329893f118625bc3de8960820b042c0ae923d0366248c1a5822703aa235c496892f020a1ef440b8635028205b20d9c22703aa042c91e88b9116a231c19c81b2844f06ac0e541b3821648f446288bf116a231c46085210365072e03589368357061c0ea810b247a06240c0815d0562) (ReplayFast.packedGroup 6 0x78c033850100ee031439f86d90d5217242ea8dbf1e5e2b7c33e90a305c503160bd800d10b234d43a38835089e2c0a03bc17b001a08cc58281e30a021ba486b8493030228bc0ce8b0d09d6019c26384d909a60f4c9208adf00ee3cbc35488db10b234d43a380c5088a16dc253407789a6136426385010926019c08582e3093e16dc1dd85c50416029c03b4233830205ec0068a2f033a2c3435d84eb03c6019c24d85211e0e0c2c40c881b15f21f943f7873f0db21aa42e48dbf1e5e11f433e861b05c62c0416384cd09a60edc1dd9241119e460485641e3830205ec0ce81e308fe078c0ce817b044b2c340068c6483c705ec00a81e3044a29dc5838c8118b908960f1817b24c60894517817b0dc22c2c3c58329003908960f1800d1e06235a0f1c17b15f606746118015183a003461041d789da13ac53d41c5845e44f411941ad8c1e212a0cec067056d066625b842a82d3148c5ad40778dd201da0b3c02f03c5051e03382268243066c19740c586b23f0c0eb83230a0e0a4c0ea40c3833a1a840ea405783be0ea2024c0b50635010e10382dc80373f0c188401581861cc47d7817f15fe030c0c2817f145e030c03887311f5e06240bf81850a5e01b41128e2b003611c437f86a9008621246ed8d3d05de490400a80a68087051c4248de680371cc47d7804900e201b409082251c56030c062818902fe0614374801b0216010c6ed8de706522392021c8490215006e37386e90dca147428d8e2b00da061429787050d52051c75d8de71dca141400d8043038a015c731805102ce150c43286c903aa29942d08ee31c86090416141679dbe10f4229845f167d051e45e88e50d761012090c731044a01c4398817f01860314589845f00922c64176806d1f5e38ac58a8391074e3aec6f38e9f10d208042038e4304760c4a062c06d09e2047416f814704e21dc447784708187048406280c300e21cc47d78271098a042c38286a91ca232ec65a8e13195504860618071067e012439886e1190242dc3c2827110de11c4085870f0dca1b9c31a868f14ca178c78640c580e20124398801504e211e423884bf0332065c17b40c380e21cc47d7817f030a14dc06280c308f2005496e8e2b02422afc35d8167152620ec05c82cc82cf1ba42098dbe8243041c22f9295159d031629b816681871cc411287311f5e061429b8e2b0186119c56740c38e62061403880c3259e29c2061c5370e620614061826b009201c419f816903a229c42a484451f5e0614332852f0a6e041c2928391158e366c76a83ad018a0ffc6ef81ad0fce1fb420881211cc61df41e7426b85922a320b4cfaf030a137c25a84b10a9211e40b4826b09de138c0c28225159d05a67d784f309e2139c1128d0281871cc406184df0a9211e40388faf030a08942588123067e05a413584e31882377c561426b955a377c5574169a1fa26dc2738271098a329a061c12300e2030c44986b10fde1cc47d7817f030a1c1c29b826b02ce0eb40b4810714be2ae42e48a5a82d33ebc29b818502fe059c5638169157e4b746df8481159d09ae87e89b704e22bc42628caa8187030c2858509068d08967d7890080e30624038842513b5030e29586bf0982224a024c189030a01244bb8049030a09dc521404982fe012456f804904ee01c60c4806f82fe2622024c06f05d60624061899f0e6206247d7833f1f96089402482e9023209ac50584f100e2354c3b88775072e3d1c31a841f1fbe1724085868e844b0ba408c877f1b8a354c4e740c384ee01bc17587311f5e06240bf81850a6e030c19f82251e522e3c7098b9a80df1cc40c28faf031202540bf853708f241f42a484df05b20cfc08c806f04ee08946ed8df106ea03a42a3406f812a275417f89b114ce38ac0378de685ff3f2c5f389a685b31cc423c907d030a3ebc0c4809502fe0b644c9899113aa26147158e8685b31cc423c8549098e130c00a81851f5e062404a817f0ac60b64329843b0a3a11c4177cdc90a5e08d454a803d1b750bae0c489d304ee2d7a16cc563129d070e0df81c30f960bbc0d48104859b11e43298bf08467001c11882331b1d070e2b3855b0385018e0318026858707643d842b98572355c11f8d4e857308ec11e8d8e843b103c28f40a18142123a00ac4790ca600543988bf081ab4b64180821080eb01d411e823f1b6101d66dc823b1bb1005623c824f0a7e061403a818b002a07441838dae802b194c06a853f002a0b341ae82d900ea11e4007818501c2093c12980a303360ae42f185e90412028421a843b081e087418042b9830a14dc16182b9130a041c4d842d98a5e34bc83585190a3a123a15cc479030a151429b926d0ac60e3411582b91c5a0cfc0838b8885731f7c343907d0dd24b82112c5630586041c1754075859a0b6400a825301aa028c329835d057208ec11e81d3044a376476580eb008e409c016879b0eb6030403a42b98ca6035429f801506ba0b6407082530146107433282b91b6238dc0ee80b70bfa38d43438e38857308fc23c8537044a1a4c7168db90e6e0dc4075845c844b11e40cd860f044a1a1c2c8907d057214744428cfb0dfd0b6600a853f049e094c06a847905b20bfc1968e0d1c1e08fc1b88e170d0e41f495383a106ba38440c58dad01d614b2196c23b047a396c3438e5e85ff385411d8e5885b31724166c73114b5)))) (q (q (q (ReplayFast.packedGroup 6 0x2c00a806b0e6629641368388802b0054613801500ee30c44fe801502fe30b203bc00b002a1a7440b883301aa2bf40768c0100ee304c801821a80ef05e408680bf00ed04361af85070a6a1ba418b916b11ba029c17240ed802a035457e817914da002c34e88230ece20643f288171fd2148c23189ab06ca40b461480b901ae240c3f58c2507560434283840901da3cec2f086e900ca0e3c5ac887b0b15043600a80d515fa40b405c800b02f226ac61485550c6a1a7440b8fe90fd60ebc25d84bd0756240c61280d701b60d940998a6d0a6a206c6e28067021a2d642f681bf1862098c0538123099e1b0c28f86e70906071c15e80488247005461284ed00161a7440d8dc50fde20643f2852308c623f447c8665009a0b5c61582db128e1b640a286ad093a17f4091410d8016005457b8c3081ab005410f4077802a29b400589ab1e6630040868c248017035403b8015031205ec0c08c2d15fa002c618412388924092067d13d019d03560c3807780ee262400a817d139901de03b815913ad01de00a818b1399005600a807701aa048c0bc898902b300344ed412380ee03544e880d500ee25dc0b689db05da06744ee86bb02b20054276812300ce148c17d8acd102e206c4e58fe90fde0d6c817831722d61cfc36c80b905261aa42e48f2f0d1619f412782e30ff21b242e3850313a505b606a807712ee00540ce89dd13b61aec4e8852305f62b3440d89cb0fde10046df415981aa01dc4bb8015033a27744c48cbd13b503560ce80d502b2319206ac0d5067e00540cc80b902da205c0d48f1f05f506a600a80d5033202e40b688170d3a311a0ccc01501aa17c40ac82710246005403b83d7189e308480987fd07a9056600a800d01ab09c406a819d161a048c00a83d71616498c57d8353106d035606a82db02f2048c00a806704e20dcc1ba89ab06ca3acc4b18159016a3d1422b82f11d5e0a5434681c3048644620accc4f05da29ca06ac1231356048c81680b906ca05e41b78015033a075c0ac8c6514fa314422b8541102e206c7f487ef1b8a09c4624855509ca18d425e84bb0b9e0a2c36c8b6900ca172406a81bf0327090c131415982f200540eb8123205a02e433282710332056434e881710363fa441987ef0326308460c88f514d623c435d86d90daa240c2aa84e50b4e1aa460a8639097a3da42e786ad1835064e29184630672216c8278c4f097613920acc12304e206640bc801503ae056440b8833182e216c62341598a82115c61f4123824609c4091819d002a01dc4ee89c913b60cf4156815b09d60b8483292c313120ddc354817904760ca425b897713960c2c1af89d515a63892091c19d002a01dc0c981e304d60a440ac81a918920734586869d20260cec09184b3102d06a60ac826b033a01dc00a81e30522082c580820d053d0566085819d002a01dc135817903ae150440d87ef03c60a4440b87b5106637140ac8a5f0b9212dc13b80670466312453e861707660a3c5b48065066a02d42be8211069e308c0e081a9003d08ce25b836f017e0cf41198e9a82b3319453d86bf067a0564388427782f20ccc1af8277053230848018c6485330a3c801829914d50a3e5b4842b14f909ae0f18193002a01dc13589db02b6262479989d308922742135c015033a118c22b8c49188e30fc5e48f331601078e00a8077139244140f1419384d6064c0f1426b802a01dc3fe4193833a01dc00a810b0522064c1b78537090a0a3c75f8d9f06e20dd476c8ea3096e45f40bc836d0796132c8a384b88327005403b819d0ffa064c14889c88327005403b87fd03c600540ce80770326172413585230ffa042c147829f09b6319214fc0150d3a20643f28817106643ac402426b9892311c602833d05c218920c9c6530326111408586908327042c0ce80150a6e01dc0f1829104d6067400a80770ca6078c148828f067a082c0c98b0b09d61dec17082ad11b62bec35484ca83270dbc0bc83bf01c202fc0eb84b71bee1504073881704ee374441989130a0a064c453920c852327744ed815b0e8e19544c4817912ed0a3e29b823304d7312461e8c650a46210c1709113128e29f435481791e5e12ac5868c2311be17d2119c6bf067a082c1068179077e075c2a0881710361ed44198dc520061c440ac8a6a841b0cf435f8b0b12b22c0445888ad09d61894291832b0dbe4532105cbc91e060e1a0f1c015033a3044607877b17fe0efc0068af8821b047408641cd98222c34628833b073d0726128810483330d9403384e9052202d41784015802a31740e4817914ee13cc176819d18be1aec03b89d700ce07341df810b183a0ce4370885b04ee401c434886b16c617243f78dc50f6e1d9439f86a90e061b940cc8365205a070c0df80b904ae1a44222824305a608320e3c1c7223206a40ea419994ee31740cc8c0a839b005403b827113ad07263d78015833a00540bf847e818b029c8c6810480ef06040f1817b033a01dc53d8b0b18ca005419f8c5d051e35ac0e6886d188e1c3c9498635102e05b405c8067056a4b5c16a81c9255d01de0bd807703121eba03bc18102f60674275800d161a28bc16286bb04662c1403b8aff1602148c29e881b0fde0a7c39f407782f600340c082c5145e067458680c50caa01dc57c40c588b62c0203bc17b001a08cc582819d161a1aec0c08a2f09d6) (ReplayFast.packedGroup 6 0x376401681e700ba3afc20f8671000a0e143d587a71eba20342a591d0800b3afc6fc80e7000a07b474980451cb60a241e680c11d89011675f86711bf2107c07386350372363c6c88045088210fc1de851d049a087424782bb1d722d8404b8ec4808b287491189a8800b3afc338841f01ce0114002405d9bf200446ec80e71c6a079c0168045020a06e402e813900e61d5c3c48095019207265258eb880bb37e40088dd901ce38d40f3802d020a06e44bb805d01923ae42c781ed1d26074c0e441ed827a380a0e9cdf9002237640dc810501923ae404b8ec501ce38d40f381fd03a60a144d741d3837219940a4837f1d9d017622281e7005a06e404a878f0f121d6c3d482a7070a0f04332805c812b07b40d18ec507c23ae2008c00b002100d607b8e92802300dc6fc86350372004475f80e9083e19c450e8f43088204d41de8185011d004601b8e350372111400881d1012a07fc02a8ec50b0600d42ba8eb903461e4440791ef0782017204ac01103a204146fc8e350372396c02591df0f2a1e2404a80c90d563ae204ac4450372068c75c83e300bb49dc2464011806e37e471a81b90022396c02581d323be1e543c4803503463ae41f1896b012900d6082809f03720d5a008c0371c6a06e402e928b1d8a0f041f1858303d247bc75c882b006a1e240088ef683932a0472d41b983723b2c0d3867103910a0e2148242839303fc75f41b98372396c0e4828303f22a1a141cec501fe09a475f41c98372072472d41b9803a06e40eec00b002106e615781b882cf059c14141b99d8a06e407d8dd88373039407f8ebf05ea380a023c1dd008e06e20fdc1fb1cb50a163468ece82cf3b140b38ccb1d71001603987550eb63e543af880d0f5a47ac0028641050a396c19f824d1d6102f672d80bd204d03d602880f50a090a2e005827f909609de201855d0ef2183c11783ea84df00f42178c991e5d09ae33a81a684d319e40d3424b889206544a340ab806e027405542418a6a0e4c0bb42378a6e05fc11a818908f508d613e81a68197069c20c89d6819300fc23540058192001406542318d661ad40ea42299616218c610421b820a00f423a82af0211072e33b86751d790486762866f1d950426090810903960d42090c4d5047e08c474140c384361bec03582b9030e35641168233063e123c28f822903160df410d86a1046a164c06181210b7609a41cc81cd046e0aac3998134846f086c2c98cfa846b086c0c5818700d60ae46ac822d04660c7c247835d00ea060c0be837f0d422d9424a8235055601ac03a817d03160dfc35b8593092a0e2211ac3550c0e00342fd422d802e041210dc017076201aa108c5170049082612b84f883c7124c1e141a78016009209dc691026f04ec0124011804a069c008837f043d00460d3818702fa09d413781e3045a0ae40828d5904660d34920851d110a0d740be81830316061c15c81051ab208cc11481e111c24afc104821104a2086c0e68a950022123409b824b0d4616e2116c37906f5078e13a81a702fa062c0c3867a834f069c0c481e2841b09d401241a7857204146ac809f046608b410681a706c2043c1ce84d70d82293c213422d83c2041439c822c8467027c06ac40f01a9086e33b86710435078e0f18024843b0c8c10e421f801208fc187421b9d9608ec726420d98fe1132105c25304ae1c92001c6b50d66000c0ea41e384ea09cc4e641e1832e066c08241d783ee35820e6c341047e08ec72341c78e5238ea0e2d20d0119070601e84e08377182c25141a984fe335a0ccca7f08d213fa094c48719d104660948127119a009a07ec977023204744c540f38c2a182408240ab80a2009a049c4930081004e24980410025018e056802680271334261801300d632e43bc859707ee02240cc4013a27a00f40cb851b0a32125c26684c301fa0fdc1f988510bda165c009824b0bca07e43bc82430c32024c07980ab00c5024e04984970932133c0d4809d22ea009c32b825f00363e2c1ca80bf1b0106a6056806281fb1334261872f07e203f40cc8197227a00f424c80ad004e4ad47cd851b0e05066645381c480d301a40dd40778896310a00bc01700d601dc0cd837f001608b203bd13d00d6005c1bf8748802f44f403b9227002e05140be8198828b1d24035407780d6002c00b817d0702061c03b81990b3a00f424881a880ef01ac005818b030e183c2a7884b004a16445b2826f0711005e03585990df61be40c3818b02fa0e04913800b002e12444258077028a47742708531007a08bc28f414580ee222c0a28ec30382182c1188d72838308c400341a989c2099a0cec1050df606660c1806b020a061c0058735033238741178d4b1b060094035872b0dee2a543d78037044a0d2c2c3838b0712213413689da833308bc6a5816d8b22182c42540cf8912033a0accdf31bae08e46e34145888a01ec7a181348247154c0128b9708ca26b2086c053011903b674981e11cb50356241851e80c71344266849900c5033e03d8237019e08e41208e1a819f39f411a8e4680ef18344418599109500560678748801701dc005801500d61ccc3a44077a27a01dc005801500d6041465c80691fa901de0058015020a0df400a800b019e01aa005c01503060054005806900d61ccc7da84ac80170054005806b0e6612b41818fb4801700540be80150316)) (q (ReplayFast.packedGroup 6 0x3644244848d239a107421883c11d7216040228e5b009606dc3cd8761019a059408080ed02ca16b44138cf9105209f42ed8be7035101162e080e303ae39940a94043802200bc6fc80e71bb20004765803100423b140118ecf0d0a00140dc826d04ea09c40a481f71cb606dc3ce880f091a33641e0805f0bb900c600880011d96363c6c8810501e6027c29c8031248200aa018c0011d9600bc6fc8011020a027c29c8e3501ce37640118ecf0d0a06e46c78d91091a0f041f683e30a3e3b1475c8e0303d20e6c37a8344805f06e40008ecb0046004476780298d0a45d2011c023002300140f080011d9606e46c78d911d7e03a40758df91bb2027401b825f1d6200440c2817f213203bc30891d709f6095c32f84370872194c3308105040a3b141f886790b460b4453440119d7e0014008827d08da119466b401180023b2c75f80e91bf203ac6ec825f00a206e4008811304ae0412008ce931d7e3b3c0748df903c203ac6ec80ab00a200140008ecb0372363c6c88eb106e600443408ec503e2194c8ee819902ca411c12b825d0782041472d82a90b5a0e0c3b687990f3a1f3c40783490bba0c2420681088023084421b851f0e2a1ce2002c0011d9606e4035800504ae0704082400580d609d40008ecb1bf203a475f8ecf0d0a0092000c00100e63afa000c0010022376401780e71bf200a40028e5b03ea07e412c8e931d8a3ac41b980310486045473987ab0f4e18140278f6f023608647668309062a06fc4014031800200446ec802f01ce37e40dc81c0800b00446ec802f01ce37e400081b9038200446ec81b500520004017803d01ce37e40188445032e18d40dc82430086001408886650242080c93b819102321c4a002c0111bb200bc0738df9008605d481387951f0200041218e7324420c2430280290062111400281b904fa18f405b8707083a0db493b809d02ea01640c882f91e7e1212021c1b50c6a064c0004029802237640148e5b204e1e543ee80011c0600f47d88f931f363b1475c8e611d9900a6000803d12f23b340148031000a2b4c7018f931706127475c40298022376401780e71bf206e412c8eb1000200f402d809d006211140cb8d8f1b2209c41b98e9324ee010c0c6813100520122021c14d02aa073c15d8048805f00446ec8445000a06e40228e93005e49dc4d68e03027a010c4bb402f806206e44e680010c6a011c0178120808f000402a802f83f2396c0228e93002237641f08eb91c0600bc09e804680ab011474983731d6200446ec8005000206e4762820f04b237e404b8eb9114e39cc04d8ccb239501160088dd9000a000431a8045040607d40908e5b204e3e543d38166808b111493b8005037200c44d182db088a000431a89ad008a06344bb84ed0a82208c3ec837706660c14816805504c6015c4d081b309163cba02bc339114226ca02ac2bb049e15bc18a89a0808b00140dc804382f200d64c2800d136100c6035800103720704767837f1d26060c0088dd9037237e407381ed12ed004600081b90072004403581af1d8a00d46fc818301c6396c767837f00623a4a01ac001002206e40e0806a8023000431a8011040a04840d340118086396c01a8051002239cc3028001007218d40dc8091027e0f041f18ec502423ae42c081c100ad010e0008197002200d40558051007200140dc8d8f1b2207dc071928b01ee13f409383dd1d26073c26e825905963ac4190831506e62dca01ac0111ce6000401c8005037237e404d92c91cb607dc945831d07820f8c7628eb90b0247bc4148f6f094247d2008c0010486000401c81af1d8a169c008820103ee3a4c72d80311bf200d4766811b10523e543dc8928806b000401c8474806300040db879d101e046c23a8ecc802332dc000400583a2000400280111bb10016000803d03a218d40dc800501c6396c0ef8ec505060712002c00103a2001465c8242800b00c4749815703a206e4000803d029e001431a8d8f1b2239cc01a8ec503be396c02a82bf039d00d60188e931c06055c0e881b9000200f40a789791d9a00146fc8d8f1b22165c21480430f4228242d587a31d720f040304031800200f400281d10c6a06e46c78d9103e207bc0ed8ec51bb2396c14180e320324a2c13384fd02560f7c16784dc800b00040028dd903a200460f98a871d89001600081d10022001476240118372074401c92b303e200b2002ca87000338d400280010022079c6ec805103a2363c6c8813f1d8a07640f580351cb500b60a88e92802306e40028001020a00446ec835d00a2094c75880451cb616bc71a85751d72163c0d187870f223e5440787b91d26054407a83c107da47bc7624011808a396c0028e35037200b481380310f2a00443c481c8808b001412781048063000471a90270f660252011c44524ed004601f84e0800300140088dd9004600c40fd80051d7e00446ec80230ce2011471a8ec5006e02740dc815121320f041ab8000808b081c018c15101dd008e71a8e9303ca00140088dd91d26014471a81b91b1e36447018031020a028c05e805d0b1a01140d28ecd0af6163c75c83e7238600ec85084a50046049c2db80a080bb00141278e5b1c6a1e1c7ca805c817b18d433681a680e719c40d3405d907224a2022c19f1c6900460ee81051c6a079c75f867101d6001412780bc800b38d46fc81050022) (ReplayFast.packedGroup 6 0x1be0828d4b045e1a1c0b640638cee19ac7604045839a08f41e38e2e806309fc00e402f87ea0b0401640298a6e08d407a400593b600bc014818512ee001405d803100c60bb42798537001600940bf86e9052e1aec05983d708860ccc07e85cb050e0acc3da87b7109e21a43e1402f801600941398062805304440bc89770052018c176802f0d52275c4e889dd10a6069a017c029000a04246df4029800a0cc41b187f0800b00144bb8179023204444ed4005814e0464002806f0e4e0114014833100f500a60028045023201bc393802906621222014c02913b604e403182ed005e12dc748402f805201144ed8139000a018c17689cb096e39a4186836b1d3100a60178045000a0464037872713961b8c1b481331dae427c1e882570052004c09a8006805f001429986e3008a272c053836b023201bc393833100f61224003851f005e06ec0674007800e365c1868d8a814f011400286e30a660cc41b580a70482147c267820a808b276c08c800500de1c9c03189cb0cce01144cc908f142901164e8811913b6199c03189cb08c201144c4411993b6001429b817f006221d4083888080df276c09c806305da001437186ff0d5238ec4e5806700de0ca44eb81a705fa274431a852308c2092c02289d306622622037ce95096e0684061400593b6272c00289dd00c62b3429189d0800b275c4ee806f139606140028976822b01fc0164113876a00b2088c12513ad0426005805c806300c41b0817f1312276c08883670211044629b8668821306144bb92c50df9040622a8659102e414a07bc4fb07e10046008904281eb00445c340f3802206a2077c011025103b600887e0817f004405f40eb80220ff2074c01107dd03760088e6481b3004491540d5802206c2066c0110e2d032e0088b848193004445b40c780222502062c0111275030e008818c8183004444f40bd802231f205bc011184d02ae0088cd68147004467140a1802230a204fc01119c902760088b80813700445984099802231d204bc01119bd02560088c76812300445ac408180222b8203cc011154d01ce0088aaa80d70044609406980220c1a031c011139901860088a6c80bf0044618405d80221ce202dc011166d01660088b3280af0044588405580222bf2027c01119d9012e0088c32808f004463d40438022339a01ec01119d100d60088c7880631bf40e387290b320a92016c1a7005a00d2017c0ad018900b6017802d007a00c44f08043031230da021c02d006200346414031807a00c4021815b1875010e61d8c37007a06240838a00805b010c0168c3c808b0cdc28940439876420461b800d15fe00f40bd89ce807b09f40184035806208d44e7402d834e00c461d802d031200c413e89ce80630044612402d805a30dc0068afe805b05e40088031031a00c401681a7006a09f44f5403584e60efa018cc37001a00be0bd8afe805b29bc61b885b0ef621a43f786bb04d24522011c0b500c5005e008818d06ca00440c680170b42078c27b83db028e008c1218f9b032e0044359832703861ce2011c535213e41a476b40179f3604cc29a85a1032e3d9435b804901ba0f2a00acc2d0023005400b80c306fa062c8b58010802f00b400b8022805b00540a24017802e4912015c4df09520ac200ac0150316004200ac06b193244f47974011802208b42a7802100d50046008806b00d244f43bc855d0056086c62e4011802201ac00a8011004712b4035401180d605f4011817d030e060c395837d06fe01ac65c81a7044a0044016800d0e8e2bec40b86e11066457c0b0907915f22c0c31a903f037e14c406c853b01aa098a016c2250452276a011c19d0a9e008608282b91ab208ca008c1a7044a11b44bb89891396001664089da8003000400281b91d9e1cd411b89cc80030044767837d06fe3a4c0dc8005030625dc0358001020a00f4701813d1bb2038c2708260800306e400280111d9e0df4758837f1d2601ac1b780011d96185412b82511bf2396c02581db055247a43cc879b0f9e1d844eb8021018e0d2404c8309045500860008ecb0022095c6fc8ecf06fa3ac41b7837f1d26094472d81db055247a43cc87bf001a0bca008c0050372273400880011d9609cc010865100490086767800b0e71004601080231d9e000476581b9031a00b434080111d8900b60dc8023000a273413c802480473b3c00280011d9606e401080231d7e1a14244802d134626b44c289a7135e05a440b83970cc226ca016c1b900023b2c76780231d7e1a14244842d0042063424680051b1e3644339851f0fea1ba40404023837200840c68ecf00023b2c2228023026a048c03d87d50cc2410a011c1b900420634767800500023b2c3408ec5004602d43a192711d72275429683c51322280450389150f7a05ac501402380023b2c76786811d8a19940dc818d027200141e08023005a26b4333808b00f23762016c3c1027200140dc91d50116376403c800d132a11244c94023831a246401a89ac80433b3c0568021004600047658d8f16f5008e6fc80011d9602b405a80051d9e078410a87390cca1a0476291b904b6396a010cd8f03723b3c0008ecb1b22029438a80291d7e001439c80cb0002194c765401183e607c40168dd8800b00bc6fc80310086090c739809b0022039c6ec80011d96008476280231d9e1a1400281b91b1e))) (q (q (ReplayFast.packedGroup 6 0x4e401c808d017205c40ba80cd0ec61d94057881d20a6022a001c0270006000400f80b7027200e40468707205a00a44d5836501ae04240058ec31dbe381c2c48033017e00bc0348e48819b009c0468fd302ed02de0bf853701e9009e01380b6818726ac19880472006013a05fcec30b1e1a6a037c039000f1b8c09992d51dae0da41e88257000e01bc0d3403f807e069a026c04d034d003e00781a6817705a40d340b38446069a058c577034d02be44d81a68157223c0d340a988a2069a053c161034d01fe03f81a6814b19bc0d3409b8c6e069a049c66b034d024622581a6811f11840d3408d88ca069a045c0e1012d016604380588113026c00680a2810f021c0554079800a01e2043c1070085016e02d804302ca03cc91280ee80df1994037403f8cca00fa007c665001d017614e805c810b0c2408b4083a48a017203fc6650ae1006e00d805c80fb02cc02e407b8a52017203bc6f100b901d6184829a80a70d7c02e401d8a9a007201dc0530081002e005803a805b00b402e406f886600ea012c5350a5e00e2007c0250076003a035c06b00b90096012852708b2058a035c35f09d100a6014805c80d30914102813a80c709ec0d3405d804e01aa028c101034d01161d590290225009e0058044803b04c4013801d21a90116022801980020062026c523023d011613e802480830394433403f81ca03e201dc0e5091100e607280c2800b0604002403182f60012017c19b041100b6000840a805300041df402180020fea00fc083005900761dc802c803700041eb4019803a001200bc00105fa38ea009c4cd2081000e009800300823dcc04580d28007004c01d8067030a00640018fab1dde0042001c001002600ec3a1807d00ce008c24c814b00920f641f2808b010e0614255881f0d66000c2b2812f0016017406c8b8d00f60a6c066801a8007004c25586b300761d0c40f80670032000403e80230932052c024818500060a6c92284b9002d0066000801300761d0c03e80230932052c02483d907ca0f8c0458087030a46ec201810b0162360c12380030d661bec14d815d062e01ec2de8018802f0364042805c8027005c01d80131f52167c381851b0042001479783a307b20f942af8fab00ce0004056801f00fe009c01480c3208e0a0414d800b01b9007e01080910009004e00b8013237600ec010802f0b3e414425281bd07b2007c03480ed00163aa4012401f800202b4002807f003e00a60bf8028803f00fc033802709260004061812d208e0a0400f9245064e2a5c08b401f80ce000437a803100ba037406686c5003e200a018c691020a0954237402f802e1c1427a80108043000400e4017991e0f641f1803b000202c420180132376019c00b86fb0462008401780bf1d4e09a4755402fa0fa019c27b849300020a8c1ed802f0112034407680391d4d00be83e80c280431bec83e80010806019c11884f7092601a425b808907b6030a00bc021002e0224034401780ce000400b84b6804300840178005034e02fc13e800100be02dc2328ea11c4e3a44752857f0ba6450a010c021005f000408583fb006100860338001002f0a8c01f804d015a0a32009c00104923dcc2d1803b00423dcc1ec803b0b4647340208093032e46ec000802f1f2601fc00986e90dea41f406180170046200c8234013807e1acc07180010486065c3808efb004601140bf801304ca1844150865f03a9011612184f7032e030c00b8281208e200c19286ef00ba16f4348403f8a6a14bc061402f95a60102010c0891f5900060058001041a0012008c00b019d000600080110b220112000c01101fe03ec0008217246600fc2cd8421031e134c1da83b700ce13dc1138efb07f2463418c400181f603fc008913d07ea00b4000802100a208841e3823b1b6d00861fa802d0002008401783cd01bd00be0d5800080430f141e4800e80230084008802d01fe03ec054800100de332c017823f00c500be016806f199609bc017406f839a01d41e681028043004401680ff01f6000468382af039a01bc03a401180ee0abc05480f101fe062415c81050042087c053801101f901de0c480ff01f603c405483f519960ae401080bb043d014611d8e44808b002c018402f800200bc0ac8045078e08e473d40398072069c0578076807302bc625401380a200e40468205011e475c9538473076a03dc0208f690dea014401c808d040a475c0478473227a002c009852f014a04da042c213010902be0d38461129501be1e3823f04763902031cee70e163b72022cdf3078e3b82017c3cd078a379411c8dc2803300640124001800200bc2cd828a805f0004017800b006216440574001800200be08680048003000407f80451ee60abc01740018016009407f800b000200240f0806f0312018c0e585b50bd6004406c822708ee0abc15c82a0808b00b403a81cd008a0f346838102808b01d40228000821b09d40d34091834e09ec13e8090819f0174371870280f7054c086406f81f601bc00e807b021e04146a5822f0c16019c067410f883602be07f802e80f701bc00e80af021e333403d410f8336183c067c0ff005e108410b9233076e08c46c1407b803a02a401082b9019d01be00e842900de01ec01080fd803a10a403d82b90152033e0c480f101fe02ee08480a786c2043c1ce8b7b13cd01ee34385910359) (ReplayFast.packedGroup 5 0xc00380c500b200f429a800100520dac1e580b5015a085403a8140800f009c004800b011a00140018179000e013c0398109017a0b9c25b8ea6800f009c004836b014202ec40c87e5009a05e41ff8523011a02d405690fb082e0e3c30d802b1c76004400380c7042a024c2884007804e1aa405d88190fca148c1ff808d082e206c3f7826b012606543684005804e000c002809f012e023c0038088800b009c048800d000a0164003c031000e006a002c00d000a006c013809100de00c4004c00900bd0036001804a800b00340018179000a03bc81e80630101003601380870a460594001800501de022436386e30829000e001818502f2003c383800c8007000c030400f800600a40078537030a03a2007c0270e0e006c01683330052000c02c800f0212148c05d80130106206430d91448027009c05d88171066148c287850d0d321c3435f8056801f009c046808f00f1000e0018018801b016c02c8009801a0152001c0270e0e02dc0468003007e004c004800f01360282004c027016e04e401c8009000600fc046870706ca40b412b81091d86162400a4013816e04e401c89ab0011003e0848ef08013009c05b8003007e01b42788139004a00e404680090dc2007c00e800f0a4644d4264881b0fd23dac07080230c6a004c22084c709ae011401d8db50129008e013800309e20024370800f0a4613240469135102e20cc83c8046803f009c05b809b02de02a401a401d804e02dc04b80990a461322004c0b70272002200ac027016e0234001803f000201b409c80391be2014c03e806b00ee017401b80db0081002601480388007009c05b8139007202340018009001e148c00a8b55028600a200ac027001e148c00486170166011a007c0b70029002600180b7027200e481689ab0172002403180ca8013018c028809c8007009c38380b70212000c09c80390052007c0048023005e21ac3fd801d001e025c07380aa803b02dc09c80390052007c00187070212002400085c91b96008c01788690f6e1aec4d580ad006a4a9405a811d06860acc00e8287208d00be80180a7006a26ac04b4023804e13cc370808d226a205c41980a520f1007e01386e1016e04e401c808d0086148c27691350992205c02380b11356028a004c027016e04e401c80290012023400a80270d7613cc0008523226a413c2d8881b061a0b6c3f786d10e8a1aa412387048007045403280b7027200e43838003003e008c1998053005e009c05b813900720234019906f018500ce434886d1b8a34d482980350766010a017c00100720454011805302e601fc08480850091008e0008f1700ce008a00fc027016e)) (q (ReplayFast.packedGroup 1 0x61403880a10006032406080d5018d000e29b800301d6071c13b802100f61b8c3948017042618d402a802707fe02340af8423097a43e2000c019000a) (ReplayFast.packedGroup 0 0x19046a009c02f8be700aa0004198800c800300040bf80270002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29346 : (runProg 6 (evenMask 217) (s29346,get4 s29346 0) p29346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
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
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h26 h64 h70 h78 h80 h87 h90 h94 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u24 Z1201 24)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s29346 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1029,(R Z4868 u102 102),Z1029,Z1029⟩,⟨(R u45 Z1899 45),(R (R Z5588 u26 26) u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2688 49),(R (R Z7256 u64 64) u74 74),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z182,(R Z4018 u102 102),Z182,Z182⟩,⟨(R u24 (R Z1223 u23 23) 24),Z4992,(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨Z2094,Z5676,Z2094,Z2094⟩,⟨Z2871,Z7623,Z2871,Z2871⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4434 u26 26) u90 90),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R (R Z5239 u26 26) u90 90) u102 102),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2299 45),Z5803,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z4748 u124 124),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5375,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u49 Z2525 49),Z6538,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1072 87),(R Z4895 u124 124),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2008,(R (R (R Z5605 u26 26) u90 90) u124 124),Z2008,Z2008⟩,⟨Z2757,Z7421,Z2757,Z2757⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4092 u102 102),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1306,Z5012,Z1306,Z1306⟩,⟨Z2177,Z5713,Z2177,Z2177⟩,⟨(R u113 Z2928 113),Z7754,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4467 u26 26) u90 90),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1513 u77 77) u94 94),(R Z5260 u102 102),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u45 Z2330 45),(R Z5854 u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3261⟩,⟨⟨(R Z905 u26 26),Z4788,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R Z1778 u102 102),Z5402,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2557 113),(R Z6669 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1113,Z4936,Z1113,Z1113⟩,⟨Z2047,(R (R (R Z5626 u26 26) u90 90) u102 102),Z2047,Z2047⟩,⟨(R Z2811 u23 23),Z7470,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z307,Z4236,Z307,Z307⟩,⟨Z1394,(R Z5035 u102 102),Z1394,Z1394⟩,⟨(R u43 Z2225 43),(R Z5744 u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3037 107),(R Z7784 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4578 u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1584,(R Z5288 u102 102),Z1584,Z1584⟩,⟨(R (R Z2460 u16 16) u64 64),Z6118,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3320⟩,⟨⟨(R u87 Z968 87),Z4808,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1837,(R (R Z5439 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z6801,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4961,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2063,(R (R (R Z5647 u26 26) u90 90) u124 124),Z2063,Z2063⟩,⟨(R u87 Z2833 87),Z7546,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z346 87),Z4348,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1420,Z5198,Z1420,Z1420⟩,⟨(R u43 Z2243 43),Z5770,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3121 45),Z7823,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z637 45),Z4680,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u87 Z1613 87),(R (R Z5346 u26 26) u90 90),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2509 113),Z6384,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3388⟩,⟨⟨Z998,Z4840,Z998,Z998⟩,⟨Z1875,(R Z5483 u102 102),Z1875,Z1875⟩,⟨Z2660,Z6859,Z2660,Z2660⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1036 u88 88),Z4872,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1939 u102 102),(R (R Z5592 u26 26) u90 90),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2708 113),(R (R Z7289 u64 64) u74 74),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z186,Z4036,Z186,Z186⟩,⟨(R Z1275 u26 26),Z4997,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2099 u102 102),(R (R Z5684 u102 102) u124 124),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2878,(R Z7701 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (R Z4444 u26 26) u90 90),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1466,(R (R Z5243 u26 26) u90 90),Z1466,Z1466⟩,⟨(R u45 Z2307 45),(R Z5815 u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3229⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R Z4771 u26 26) u90 90),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5379 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6568 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨(R u87 Z1083 87),(R Z4902 u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2021,(R (R Z5610 u26 26) u90 90),Z2021,Z2021⟩,⟨(R u126 Z2769 126),Z7448,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4120,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1365,(R Z5018 u124 124),Z1365,Z1365⟩,⟨(R (R Z2203 u74 74) u110 110),Z5720,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨Z2946,Z7759,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z547 107),Z4496,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1521,(R Z5265 u124 124),Z1521,Z1521⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5867 u124 124),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u126 Z3293 126)⟩,⟨⟨Z922,Z4792,Z922,Z922⟩,⟨(R Z1782 u102 102),Z5411,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2577 49),Z6742,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u70 Z1140 70),Z4942,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2051,(R (R (R Z5631 u26 26) u90 90) u102 102),Z2051,Z2051⟩,⟨Z2818,(R Z7478 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R Z324 u23 23),Z4280,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1400,Z5041,Z1400,Z1400⟩,⟨(R u107 Z2229 107),(R Z5751 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3045 107),(R (R Z7790 u64 64) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z591 u16 16),Z4603,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1593 u23 23),Z5303,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R Z2482 u110 110),Z6298,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3326⟩,⟨⟨(R u87 Z979 87),(R (R Z4826 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1853,Z5449,Z1853,Z1853⟩,⟨Z2628,(R Z6817 u64 64),Z2628,Z2628⟩,Z3601⟩⟩,⟨⟨⟨Z152,Z3883,Z152,Z152⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z4979 u26 26) u90 90),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2067,(R Z5655 u102 102),Z2067,Z2067⟩,⟨Z2843,Z7591,Z2843,Z2843⟩⟩,⟨⟨(R u24 Z363 24),(R Z4360 u124 124),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1430,(R (R Z5209 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u43 Z2247 43),Z5782,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7834,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4700 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1617,(R (R Z5351 u26 26) u90 90),Z1617,Z1617⟩,⟨(R u113 Z2513 113),(R Z6414 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3412⟩,⟨⟨(R u24 Z1002 24),Z4848,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1880,Z5489,Z1880,Z1880⟩,⟨Z2667,Z6869,Z2667,Z2667⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1041 u88 88),(R Z4877 u102 102),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1964,(R (R Z5597 u26 26) u90 90),Z1964,Z1964⟩,⟨(R u113 Z2718 113),Z7404,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z190,Z4060,Z190,Z190⟩,⟨Z1292,Z5002,Z1292,Z1292⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5693,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2889 u88 88),(R Z7735 u94 94),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4455 u26 26) u90 90),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1472,Z5248,Z1472,Z1472⟩,⟨(R u45 Z2311 45),(R Z5828 u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4775,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1742,Z5389,Z1742,Z1742⟩,⟨(R u113 Z2549 113),(R Z6588 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1097 24),Z4925,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z2028,(R (R (R Z5614 u26 26) u90 90) u124 124),Z2028,Z2028⟩,⟨(R u126 Z2778 126),(R Z7455 u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u70 Z285 70),(R (R Z4203 u26 26) u90 90),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1375,Z5023,Z1375,Z1375⟩,⟨(R u43 Z2212 43),(R Z5727 u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7772 u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u107 Z556 107),Z4536,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z5270,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5978,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z933 u90 90),(R Z4796 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u43 Z1802 43),(R (R Z5431 u26 26) u90 90),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2590 49),(R Z6784 u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1187 87),Z4947,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2055,(R (R Z5637 u26 26) u90 90),Z2055,Z2055⟩,⟨(R u87 Z2822 87),(R Z7485 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z330,(R (R Z4317 u26 26) u90 90),Z330,Z330⟩,⟨Z1407,Z5046,Z1407,Z1407⟩,⟨(R u107 Z2234 107),Z5757,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3073 u64 64),(R (R Z7795 u64 64) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u80 Z608 80),Z4620,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u87 Z1603 87),Z5309,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2495 49),(R Z6316 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3339⟩,⟨⟨Z989,(R (R (R Z4830 u26 26) u90 90) u102 102),Z989,Z989⟩,⟨Z1859,Z5459,Z1859,Z1859⟩,⟨Z2645,Z6844,Z2645,Z2645⟩,Z3613⟩⟩,⟨⟨⟨Z161,Z3970,Z161,Z161⟩,⟨(R u24 Z1215 24),(R (R (R Z4983 u26 26) u90 90) u102 102),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2075,Z5662,Z2075,Z2075⟩,⟨(R u24 Z2850 24),(R Z7600 u94 94),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u80 (R u70 Z381 70) 80),(R (R Z4425 u26 26) u90 90),(R u80 (R u70 Z381 70) 80),(R u80 (R u70 Z381 70) 80)⟩,⟨(R Z1434 u26 26),Z5216,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2251 43),(R Z5790 u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3150 109),(R Z7841 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4728 u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u24 Z1627 24),Z5362,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u113 Z2517 113),Z6426,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3432⟩,⟨⟨(R u24 Z1007 24),(R Z4856 u124 124),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1884,(R Z5496 u124 124),Z1884,Z1884⟩,⟨(R Z2676 u124 124),(R Z6873 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1064 u23 23),(R Z4882 u102 102),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z1968 u6 6),(R (R Z5601 u26 26) u90 90),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2731,(R Z7414 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z194,(R (R Z4072 u26 26) u90 90),Z194,Z194⟩,⟨(R Z1301 u90 90),Z5007,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5704,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,Z7742,Z2893,Z2893⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4459 u26 26) u90 90) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1490,(R Z5255 u124 124),Z1490,Z1490⟩,⟨(R u109 Z2322 109),(R (R Z5836 u102 102) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3246⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4780,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,(R Z5393 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2553 113),Z6630,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1104,(R Z4929 u102 102),Z1104,Z1104⟩,⟨Z2041,(R (R Z5621 u26 26) u90 90),Z2041,Z2041⟩,⟨Z2801,(R (R Z7460 u64 64) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z300,Z4216,Z300,Z300⟩,⟨Z1387,(R Z5029 u102 102),Z1387,Z1387⟩,⟨(R u43 Z2221 43),Z5733,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2999,(R Z7778 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z565,Z4568,Z565,Z565⟩,⟨Z1576,Z5276,Z1576,Z1576⟩,⟨(R Z2456 u64 64),Z6007,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3315 u124 124)⟩,⟨⟨(R Z958 u23 23),Z4804,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1819 107),(R (R (R Z5435 u26 26) u90 90) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),Z6789,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3863,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1191 87),Z4954,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2059,(R (R Z5642 u26 26) u90 90),Z2059,Z2059⟩,⟨(R u87 Z2829 87),(R Z7534 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u87 Z342 87),Z4322,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1412,(R Z5051 u124 124),Z1412,Z1412⟩,⟨(R u107 Z2239 107),(R Z5764 u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3077 u64 64),Z7804,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z615 u74 74),(R Z4636 u102 102),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u87 Z1609 87),(R (R Z5342 u26 26) u90 90),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2505 49),Z6336,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3353⟩,⟨⟨Z993,(R (R Z4834 u26 26) u90 90),Z993,Z993⟩,⟨Z1867,Z5474,Z1867,Z1867⟩,⟨Z2651,(R Z6852 u94 94),Z2651,Z2651⟩,Z3619⟩⟩,⟨⟨⟨Z166,Z3988,Z166,Z166⟩,⟨(R u24 Z1219 24),(R (R Z4987 u26 26) u90 90),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2083,Z5667,Z2083,Z2083⟩,⟨(R u24 Z2859 24),Z7608,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4429 u26 26) u90 90),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1447,(R (R Z5235 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u107 Z2272 107),(R Z5795 u102 102),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u126 Z3189 126)⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4739,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u80 Z1657 80),(R Z5370 u124 124),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2521 113),Z6438,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3439⟩,⟨⟨Z1019,Z4861,Z1019,Z1019⟩,⟨Z1888,Z5502,Z1888,Z1888⟩,⟨(R Z2680 u124 124),(R Z7141 u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1030,Z4869,Z1030,Z1030⟩,⟨(R u45 Z1904 45),(R (R Z5589 u26 26) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2692 49),(R (R Z7261 u74 74) u94 94),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z183,(R Z4020 u102 102),Z183,Z183⟩,⟨(R u24 (R Z1224 u23 23) 24),(R Z4994 u102 102),(R u24 (R Z1224 u23 23) 24),(R u24 (R Z1224 u23 23) 24)⟩,⟨(R Z2096 u102 102),(R Z5677 u124 124),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2872,Z7628,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4436 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5240 u26 26) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2300 45),(R Z5804 u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4750,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1678,Z5376,Z1678,Z1678⟩,⟨(R u49 Z2526 49),Z6540,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z4897,Z1076,Z1076⟩,⟨Z2017,(R (R Z5607 u26 26) u90 90),Z2017,Z2017⟩,⟨(R Z2760 u62 62),(R Z7422 u64 64),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u65 Z232 65),Z4104,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1360,(R Z5013 u102 102),Z1360,Z1360⟩,⟨Z2178,(R Z5714 u124 124),Z2178,Z2178⟩,⟨(R u113 Z2934 113),Z7755,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4468 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1515 u77 77) u94 94),Z5262,(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u45 Z2331 45),Z5856,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3262⟩,⟨⟨Z906,Z4789,Z906,Z906⟩,⟨(R Z1779 u102 102),Z5404,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2558 113),(R Z6672 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3521⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R u70 Z1127 70),(R (R Z4939 u26 26) u90 90),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2048,(R (R (R Z5627 u26 26) u90 90) u102 102),Z2048,Z2048⟩,⟨(R Z2812 u23 23),(R Z7473 u64 64),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z309,Z4240,Z309,Z309⟩,⟨Z1395,Z5036,Z1395,Z1395⟩,⟨(R u107 Z2226 107),Z5746,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3041 107),(R (R Z7786 u64 64) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4588,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1585,(R (R Z5289 u102 102) u124 124),Z1585,Z1585⟩,⟨(R u80 Z2479 80),(R Z6168 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3322⟩,⟨⟨(R u87 Z969 87),Z4809,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1843,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1843,Z1843⟩,⟨(R u113 Z2616 113),Z6811,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3595⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨(R (R u87 Z1196 87) u88 88),Z4962,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2064,(R (R Z5649 u26 26) u90 90),Z2064,Z2064⟩,⟨Z2834,(R Z7551 u64 64),Z2834,Z2834⟩⟩,⟨⟨Z348,Z4350,Z348,Z348⟩,⟨Z1421,Z5199,Z1421,Z1421⟩,⟨(R u43 Z2244 43),(R Z5771 u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7826 u64 64),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u45 Z638 45),Z4692,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1614,(R (R Z5347 u26 26) u90 90),Z1614,Z1614⟩,⟨(R u113 Z2510 113),(R Z6400 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3392⟩,⟨⟨Z999,(R Z4841 u102 102),Z999,Z999⟩,⟨Z1876,(R Z5484 u102 102),Z1876,Z1876⟩,⟨Z2661,Z6863,Z2661,Z2661⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1037 u88 88),(R Z4873 u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1949,(R (R Z5593 u26 26) u90 90),Z1949,Z1949⟩,⟨(R u113 Z2712 113),Z7401,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z187,(R Z4040 u124 124),Z187,Z187⟩,⟨(R Z1276 u26 26),Z4998,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2100,(R Z5686 u102 102),Z2100,Z2100⟩,⟨Z2880,Z7708,Z2880,Z2880⟩⟩,⟨⟨Z463,(R (R Z4450 u26 26) u90 90),Z463,Z463⟩,⟨Z1467,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1467,Z1467⟩,⟨(R u45 Z2308 45),(R Z5818 u102 102),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4772,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5382 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6578 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1093,Z4921,Z1093,Z1093⟩,⟨Z2022,(R (R Z5611 u26 26) u90 90),Z2022,Z2022⟩,⟨(R u126 Z2771 126),(R Z7452 u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u70 Z276 70),Z4196,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1368,Z5020,Z1368,Z1368⟩,⟨(R (R Z2204 u74 74) u110 110),(R Z5722 u124 124),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z2949,(R Z7762 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z548 107),(R Z4504 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5267,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5903,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z930 u90 90),Z4793,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1784,(R Z5412 u124 124),Z1784,Z1784⟩,⟨(R u49 Z2578 49),(R Z6758 u74 74),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3848,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4943,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2052,(R (R Z5633 u26 26) u90 90),Z2052,Z2052⟩,⟨Z2819,Z7479,Z2819,Z2819⟩⟩,⟨⟨(R Z325 u23 23),Z4292,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1401,Z5042,Z1401,Z1401⟩,⟨(R u107 Z2230 107),(R Z5753 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3047 u124 124),(R Z7791 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 Z596 80),Z4604,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1599,(R Z5304 u124 124),Z1599,Z1599⟩,⟨(R u49 Z2490 49),Z6300,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3327⟩,⟨⟨(R u87 Z980 87),(R (R Z4827 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1854,Z5450,Z1854,Z1854⟩,⟨Z2633,Z6833,Z2633,Z2633⟩,Z3602⟩⟩,⟨⟨⟨Z158,Z3884,Z158,Z158⟩,⟨(R u24 Z1212 24),(R (R Z4980 u26 26) u90 90),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2068,Z5658,Z2068,Z2068⟩,⟨(R u24 Z2844 24),Z7593,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u24 Z372 24),Z4368,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1431,Z5210,Z1431,Z1431⟩,⟨(R u43 Z2248 43),Z5785,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3143 109),(R Z7836 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4708,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1618 87),Z5353,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2514 113),(R Z6416 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3417⟩,⟨⟨Z1004,Z4850,Z1004,Z1004⟩,⟨Z1881,Z5490,Z1881,Z1881⟩,⟨Z2670,Z6870,Z2670,Z2670⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,(R Z4878 u102 102),Z1042,Z1042⟩,⟨(R Z1965 u6 6),(R (R Z5598 u26 26) u90 90),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2719 113),Z7405,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z191,Z4062,Z191,Z191⟩,⟨Z1293,(R Z5004 u102 102),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5698,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2890 u88 88),(R Z7737 u94 94),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4456 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1473,(R Z5250 u102 102),Z1473,Z1473⟩,⟨(R u45 Z2312 45),(R Z5831 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3238⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4776 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1744,(R Z5390 u102 102),Z1744,Z1744⟩,⟨(R u113 Z2550 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1099 24),Z4926,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2032,(R (R Z5616 u26 26) u90 90),Z2032,Z2032⟩,⟨(R Z2783 u102 102),(R Z7456 u94 94),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R (R Z4204 u26 26) u90 90),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1383,Z5024,Z1383,Z1383⟩,⟨(R u43 Z2213 43),(R Z5728 u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z2978 126),(R (R Z7775 u64 64) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u107 Z557 107),Z4540,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1572,Z5272,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5997,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z934 u90 90),Z4798,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1807,(R (R Z5432 u26 26) u90 90),Z1807,Z1807⟩,⟨(R u49 Z2591 49),Z6786,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1188 87),(R Z4949 u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2056,(R (R Z5638 u26 26) u90 90),Z2056,Z2056⟩,⟨(R u87 Z2823 87),Z7523,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4318 u26 26) u90 90),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1408,Z5047,Z1408,Z1408⟩,⟨(R u107 Z2235 107),(R Z5758 u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3074 u64 64),(R (R Z7796 u64 64) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 Z609 80),(R Z4626 u102 102),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1605,(R (R Z5314 u26 26) u90 90),Z1605,Z1605⟩,⟨(R u49 Z2496 49),Z6328,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3341⟩,⟨⟨(R u24 Z990 24),(R (R Z4831 u26 26) u90 90),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1861,(R Z5461 u124 124),Z1861,Z1861⟩,⟨Z2646,(R Z6849 u94 94),Z2646,Z2646⟩,Z3614⟩⟩,⟨⟨⟨Z162,Z3976,Z162,Z162⟩,⟨(R u24 Z1216 24),(R (R Z4984 u26 26) u90 90),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2080,(R Z5664 u102 102),Z2080,Z2080⟩,⟨Z2852,(R Z7601 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z4426 u26 26) u90 90),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R Z1435 u26 26),Z5217,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2252 43),(R Z5791 u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3151 109),Z7843,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u80 Z756 80),Z4734,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u24 Z1630 24),Z5363,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u113 Z2518 113),Z6428,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3434⟩,⟨⟨(R u24 Z1008 24),Z4858,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1885,Z5498,Z1885,Z1885⟩,⟨Z2677,Z6874,Z2677,Z2677⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1065 u23 23),Z4884,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1969 u6 6),(R (R Z5602 u26 26) u90 90),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2734,Z7417,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z206 1),Z4074,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1302 u90 90),Z5008,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2155,(R Z5706 u124 124),Z2155,Z2155⟩,⟨(R u49 Z2902 49),Z7744,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4460 u26 26) u90 90) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1503,Z5257,Z1503,Z1503⟩,⟨(R u109 Z2323 109),Z5838,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3255⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4781 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R (R Z5394 u102 102) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R Z6650 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1106 24),Z4932,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2043,(R (R (R Z5622 u26 26) u90 90) u124 124),Z2043,Z2043⟩,⟨Z2804,Z7464,Z2804,Z2804⟩⟩,⟨⟨Z302,Z4220,Z302,Z302⟩,⟨Z1388,(R Z5031 u102 102),Z1388,Z1388⟩,⟨(R u43 Z2222 43),(R Z5735 u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3005 43),(R (R Z7781 u64 64) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z567,Z4570,Z567,Z567⟩,⟨Z1578,(R Z5282 u124 124),Z1578,Z1578⟩,⟨(R Z2457 u16 16),Z6008,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3317⟩,⟨⟨(R Z959 u23 23),(R Z4805 u102 102),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1827 107),(R (R Z5436 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),(R Z6792 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1192 87),Z4955,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2060,(R (R Z5643 u26 26) u90 90),Z2060,Z2060⟩,⟨Z2830,(R Z7535 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u87 Z343 87),Z4324,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1413,Z5053,Z1413,Z1413⟩,⟨(R u107 Z2240 107),(R (R Z5765 u102 102) u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3078 u64 64),(R Z7807 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4640 u102 102) u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1610,(R (R Z5343 u26 26) u90 90),Z1610,Z1610⟩,⟨(R u113 Z2506 113),(R Z6348 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3357⟩,⟨⟨(R u24 Z994 24),(R (R (R Z4835 u26 26) u90 90) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1869,Z5476,Z1869,Z1869⟩,⟨Z2652,(R (R Z6855 u64 64) u94 94),Z2652,Z2652⟩,Z3620⟩⟩,⟨⟨⟨Z167,Z3992,Z167,Z167⟩,⟨(R u24 Z1220 24),(R (R (R Z4988 u26 26) u90 90) u124 124),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2085,(R Z5669 u124 124),Z2085,Z2085⟩,⟨Z2867,Z7613,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u70 Z390 70) 80),(R (R Z4430 u26 26) u90 90),(R u80 (R u70 Z390 70) 80),(R u80 (R u70 Z390 70) 80)⟩,⟨Z1456,(R (R Z5236 u26 26) u90 90),Z1456,Z1456⟩,⟨(R u107 Z2273 107),Z5798,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4743 u102 102),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1658,Z5372,Z1658,Z1658⟩,⟨Z2522,Z6442,Z2522,Z2522⟩,Z3460⟩,⟨⟨Z1023,Z4863,Z1023,Z1023⟩,⟨Z1889,(R Z5503 u124 124),Z1889,Z1889⟩,⟨Z2681,(R (R Z7144 u64 64) u94 94),Z2681,Z2681⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1031,Z4870,Z1031,Z1031⟩,⟨(R u109 Z1930 109),(R (R (R Z5590 u26 26) u90 90) u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),(R (R (R Z7264 u64 64) u74 74) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z184,Z4032,Z184,Z184⟩,⟨(R u24 (R Z1226 u23 23) 24),Z4995,(R u24 (R Z1226 u23 23) 24),(R u24 (R Z1226 u23 23) 24)⟩,⟨(R Z2097 u102 102),Z5679,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2874,(R Z7629 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4438 u26 26) u90 90) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1464 u124 124),(R (R Z5241 u26 26) u90 90),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2301 45),Z5807,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4768,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5377,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),Z6548,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R Z4898 u124 124),Z1077,Z1077⟩,⟨Z2018,(R (R Z5608 u26 26) u90 90),Z2018,Z2018⟩,⟨(R u126 Z2762 126),Z7445,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4112 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1361,Z5014,Z1361,Z1361⟩,⟨Z2195,Z5716,Z2195,Z2195⟩,⟨(R u113 Z2937 113),Z7757,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z533,Z4476,Z533,Z533⟩,⟨(R (R Z1516 u77 77) u94 94),Z5263,(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u45 Z2334 45),(R Z5863 u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3263⟩,⟨⟨(R Z907 u26 26),Z4790,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z1780 u102 102),Z5408,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2575,(R Z6688 u64 64),Z2575,Z2575⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3843,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,Z4940,Z1128,Z1128⟩,⟨Z2049,(R (R (R Z5628 u26 26) u90 90) u102 102),Z2049,Z2049⟩,⟨Z2815,Z7474,Z2815,Z2815⟩⟩,⟨⟨Z315,(R Z4244 u124 124),Z315,Z315⟩,⟨Z1398,Z5037,Z1398,Z1398⟩,⟨(R u107 Z2227 107),(R Z5747 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3042 107),(R Z7787 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4592 u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1588,(R Z5291 u102 102),Z1588,Z1588⟩,⟨(R u80 Z2480 80),(R Z6182 u74 74),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3323⟩,⟨⟨Z970,(R Z4810 u124 124),Z970,Z970⟩,⟨Z1849,(R (R Z5442 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u113 Z2617 113),Z6812,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3598⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z4963 u124 124),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2065,(R (R (R Z5651 u26 26) u90 90) u124 124),Z2065,Z2065⟩,⟨Z2840,Z7584,Z2840,Z2840⟩⟩,⟨⟨Z353,Z4352,Z353,Z353⟩,⟨Z1422,Z5203,Z1422,Z1422⟩,⟨(R u43 Z2245 43),Z5773,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7829 u64 64),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z724,Z4696,Z724,Z724⟩,⟨(R u87 Z1615 87),(R (R Z5348 u26 26) u90 90),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2511 113),Z6406,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3395⟩,⟨⟨(R u24 Z1000 24),Z4844,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1878,(R (R Z5485 u102 102) u124 124),Z1878,Z1878⟩,⟨Z2664,Z6865,Z2664,Z2664⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1038 u88 88),Z4875,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1955,(R (R Z5594 u26 26) u90 90),Z1955,Z1955⟩,⟨(R u113 Z2713 113),(R Z7402 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z188,Z4048,Z188,Z188⟩,⟨(R Z1278 u26 26),(R Z4999 u124 124),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2101 u102 102),Z5688,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2883,(R Z7722 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z474,(R (R Z4452 u26 26) u90 90),Z474,Z474⟩,⟨Z1468,(R (R Z5246 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u45 Z2309 45),(R Z5819 u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z828 80),Z4773,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5384,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6580 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z4922,Z1095,Z1095⟩,⟨Z2025,(R (R Z5612 u26 26) u90 90),Z2025,Z2025⟩,⟨Z2773,(R Z7453 u94 94),Z2773,Z2773⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z4201 u26 26) u90 90),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1371,(R Z5021 u102 102),Z1371,Z1371⟩,⟨(R (R Z2206 u74 74) u110 110),Z5724,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z2960,(R Z7765 u64 64),Z2960,Z2960⟩⟩,⟨⟨(R u107 Z551 107),Z4516,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1541 u26 26) u62 62),Z5268,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5972,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3298⟩,⟨⟨(R Z931 u90 90),Z4794,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u43 Z1789 43),Z5414,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),Z6779,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u87 Z1185 87),(R Z4944 u102 102),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2053,(R (R Z5634 u26 26) u90 90),Z2053,Z2053⟩,⟨(R u87 Z2820 87),Z7483,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z326 u23 23),Z4296,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1403,Z5043,Z1403,Z1403⟩,⟨(R u107 Z2232 107),Z5754,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3054,(R Z7792 u94 94),Z3054,Z3054⟩⟩,⟨⟨(R u80 Z597 80),Z4608,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u87 Z1600 87),Z5306,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2491 49),Z6312,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3328⟩,⟨⟨Z982,(R (R Z4828 u26 26) u90 90),Z982,Z982⟩,⟨Z1856,(R Z5451 u124 124),Z1856,Z1856⟩,⟨Z2636,Z6840,Z2636,Z2636⟩,Z3603⟩⟩,⟨⟨⟨Z159,Z3885,Z159,Z159⟩,⟨(R u24 Z1213 24),(R (R Z4981 u26 26) u90 90),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2069,Z5659,Z2069,Z2069⟩,⟨Z2846,(R Z7596 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R (R Z4422 u26 26) u90 90),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1432,Z5213,Z1432,Z1432⟩,⟨(R u43 Z2249 43),(R Z5787 u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3145 109),Z7837,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4712 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1621,Z5358,Z1621,Z1621⟩,⟨(R u113 Z2515 113),Z6418,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3418⟩,⟨⟨Z1005,(R Z4851 u102 102),Z1005,Z1005⟩,⟨Z1882,Z5494,Z1882,Z1882⟩,⟨Z2673,Z6871,Z2673,Z2673⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1062,(R Z4879 u102 102),Z1062,Z1062⟩,⟨(R Z1966 u6 6),(R (R Z5599 u26 26) u90 90),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2720 113),Z7406,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z192,Z4064,Z192,Z192⟩,⟨Z1296,Z5005,Z1296,Z1296⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5699 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2891 u88 88),(R (R Z7740 u64 64) u94 94),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R (R Z4457 u26 26) u90 90) u124 124),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1477,Z5252,Z1477,Z1477⟩,⟨(R u109 Z2319 109),(R (R Z5832 u102 102) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3239⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4777,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1748,(R Z5391 u102 102),Z1748,Z1748⟩,⟨(R u113 Z2551 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1100,Z4927,Z1100,Z1100⟩,⟨Z2035,(R (R (R Z5617 u26 26) u90 90) u102 102),Z2035,Z2035⟩,⟨Z2787,(R Z7457 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4212,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1384,(R Z5026 u124 124),Z1384,Z1384⟩,⟨(R u43 Z2214 43),(R (R Z5729 u102 102) u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z2989 126),(R Z7776 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4544 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1573,Z5273,Z1573,Z1573⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6005,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u126 Z3306 126)⟩,⟨⟨Z936,(R (R Z4800 u26 26) u90 90),Z936,Z936⟩,⟨(R u107 Z1815 107),(R (R Z5433 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),Z6787,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1189 87),Z4951,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2057,(R (R Z5639 u26 26) u90 90),Z2057,Z2057⟩,⟨Z2827,Z7525,Z2827,Z2827⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4319 u26 26) u90 90),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1410,(R Z5048 u124 124),Z1410,Z1410⟩,⟨(R u107 Z2236 107),(R Z5761 u102 102),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3075 u64 64),(R Z7802 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u80 Z610 80),(R Z4628 u102 102),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u87 Z1606 87),(R (R Z5340 u26 26) u90 90),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2499 49),Z6332,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3351⟩,⟨⟨Z991,(R (R Z4832 u26 26) u90 90),Z991,Z991⟩,⟨Z1862,Z5463,Z1862,Z1862⟩,⟨Z2648,(R Z6850 u94 94),Z2648,Z2648⟩,Z3616⟩⟩,⟨⟨⟨Z164,Z3982,Z164,Z164⟩,⟨(R u24 Z1217 24),(R (R Z4985 u26 26) u90 90),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2081,Z5665,Z2081,Z2081⟩,⟨(R u24 Z2853 24),(R Z7603 u94 94),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4427 u26 26) u90 90),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1444,Z5218,Z1444,Z1444⟩,⟨(R u107 Z2269 107),(R Z5792 u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3185 126),(R Z7847 u64 64),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u80 Z758 80),Z4735,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u24 Z1636 24),(R Z5365 u102 102),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u113 Z2519 113),Z6430,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3436⟩,⟨⟨Z1017,Z4859,Z1017,Z1017⟩,⟨Z1886,Z5499,Z1886,Z1886⟩,⟨(R Z2678 u124 124),(R Z6880 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1070 87),Z4885,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1996,(R (R Z5603 u26 26) u90 90),Z1996,Z1996⟩,⟨Z2750,Z7418,Z2750,Z2750⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4076,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1304 u90 90),(R Z5009 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2175,(R Z5709 u102 102),Z2175,Z2175⟩,⟨(R u49 Z2908 49),Z7745,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4465 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1507,Z5258,Z1507,Z1507⟩,⟨(R u109 Z2325 109),Z5843,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3258⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4783,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,(R Z5396 u102 102),Z1771,Z1771⟩,⟨(R u113 Z2555 113),(R Z6652 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3820,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u24 Z1108 24),Z4933,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2044,(R (R Z5624 u26 26) u90 90),Z2044,Z2044⟩,⟨(R Z2809 u23 23),Z7468,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z304,(R Z4224 u102 102),Z304,Z304⟩,⟨Z1390,(R Z5032 u102 102),Z1390,Z1390⟩,⟨(R u43 Z2223 43),Z5738,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3009 43),(R Z7782 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z579,Z4572,Z579,Z579⟩,⟨Z1579,Z5284,Z1579,Z1579⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6026 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3318⟩,⟨⟨Z960,Z4806,Z960,Z960⟩,⟨(R u107 Z1828 107),(R (R Z5437 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2612 113),Z6796,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1193 87),Z4959,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2061,(R (R (R Z5644 u26 26) u90 90) u124 124),Z2061,Z2061⟩,⟨(R u87 Z2831 87),(R Z7537 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z344,Z4325,Z344,Z344⟩,⟨Z1418,(R Z5055 u124 124),Z1418,Z1418⟩,⟨(R u107 Z2241 107),(R Z5767 u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3105,Z7819,Z3105,Z3105⟩⟩,⟨⟨(R u45 Z633 45),(R Z4648 u102 102),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1611,(R (R (R Z5344 u26 26) u90 90) u102 102),Z1611,Z1611⟩,⟨(R u113 Z2507 113),Z6350,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3359⟩,⟨⟨(R u24 Z995 24),(R (R Z4837 u26 26) u90 90),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1870,Z5477,Z1870,Z1870⟩,⟨Z2653,Z6856,Z2653,Z2653⟩,Z3633⟩⟩,⟨⟨⟨Z176,(R (R Z3998 u26 26) u90 90),Z176,Z176⟩,⟨(R u24 Z1221 24),(R (R Z4990 u26 26) u90 90),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2092,Z5671,Z2092,Z2092⟩,⟨Z2868,Z7619,Z2868,Z2868⟩⟩,⟨⟨(R u70 Z392 70),(R (R Z4431 u26 26) u90 90),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1460 u90 90),(R (R Z5237 u26 26) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2277 107),(R Z5799 u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4745,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u80 Z1661 80),Z5373,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u49 Z2523 49),(R Z6446 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3462⟩,⟨⟨Z1024,Z4864,Z1024,Z1024⟩,⟨Z1890,Z5505,Z1890,Z1890⟩,⟨(R u49 Z2682 49),Z7164,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3712,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1035,Z4871,Z1035,Z1035⟩,⟨(R u109 Z1931 109),(R (R Z5591 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2700 49),(R (R Z7282 u64 64) u74 74),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z185,Z4034,Z185,Z185⟩,⟨Z1254,Z4996,Z1254,Z1254⟩,⟨(R Z2098 u102 102),(R Z5682 u102 102),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2877,(R Z7696 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4440 u26 26) u90 90) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5242 u26 26) u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2306 45),Z5813,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3211⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4769,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5378,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6566 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1082 87),Z4900,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2020,(R (R (R Z5609 u26 26) u90 90) u102 102),Z2020,Z2020⟩,⟨Z2764,Z7447,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z239 65),Z4118,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1362,Z5016,Z1362,Z1362⟩,⟨(R Z2202 u110 110),Z5719,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2942,(R Z7758 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z542 107),Z4493,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1517 u77 77) u94 94),Z5264,(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5865,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u126 Z3292 126)⟩,⟨⟨(R Z908 u26 26),(R Z4791 u102 102),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1781,(R Z5409 u124 124),Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R Z6708 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3845,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u70 Z1131 70),Z4941,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2050,(R (R (R (R Z5629 u26 26) u90 90) u102 102) u124 124),Z2050,Z2050⟩,⟨(R u87 Z2817 87),Z7475,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z321 u23 23),Z4252,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1399,(R Z5039 u124 124),Z1399,Z1399⟩,⟨(R u107 Z2228 107),Z5749,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3044 107),(R Z7788 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z590 u16 16),Z4601,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1591,(R Z5300 u124 124),Z1591,Z1591⟩,⟨(R u80 Z2481 80),Z6296,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3325⟩,⟨⟨Z971,Z4812,Z971,Z971⟩,⟨Z1850,Z5448,Z1850,Z1850⟩,⟨Z2626,Z6813,Z2626,Z2626⟩,Z3599⟩⟩,⟨⟨⟨Z146,Z3882,Z146,Z146⟩,⟨(R (R u87 Z1198 87) u88 88),Z4965,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2066,Z5653,Z2066,Z2066⟩,⟨Z2841,(R Z7588 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u24 Z359 24),(R Z4358 u124 124),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1423,Z5207,Z1423,Z1423⟩,⟨(R u43 Z2246 43),(R Z5780 u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7833,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4698 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1616 87),(R (R (R Z5349 u26 26) u90 90) u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2512 113),Z6410,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3399⟩,⟨⟨(R u24 Z1001 24),Z4845,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1879,(R Z5487 u102 102),Z1879,Z1879⟩,⟨Z2666,(R Z6868 u64 64),Z2666,Z2666⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1040 u88 88),(R Z4876 u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1960,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1960,Z1960⟩,⟨(R u113 Z2714 113),Z7403,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z189,Z4056,Z189,Z189⟩,⟨(R Z1279 u26 26),Z5001,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2102,Z5692,Z2102,Z2102⟩,⟨(R Z2888 u88 88),(R Z7733 u94 94),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4453 u26 26) u90 90),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1471,Z5247,Z1471,Z1471⟩,⟨(R u45 Z2310 45),(R Z5822 u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4774,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,(R Z5387 u124 124),Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R Z6586 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1096 24),(R (R Z4924 u26 26) u90 90),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2026,(R (R Z5613 u26 26) u90 90),Z2026,Z2026⟩,⟨(R u126 Z2775 126),(R Z7454 u94 94),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R (R Z4202 u26 26) u90 90),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1374,Z5022,Z1374,Z1374⟩,⟨(R u43 Z2210 43),(R Z5726 u102 102),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7770 u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u107 Z554 107),Z4532,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),(R Z5269 u102 102),(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5976,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3299⟩,⟨⟨Z932,Z4795,Z932,Z932⟩,⟨(R u43 Z1801 43),(R Z5416 u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2588 49),Z6783,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1186 87),Z4946,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2054,(R (R (R Z5635 u26 26) u90 90) u124 124),Z2054,Z2054⟩,⟨Z2821,Z7484,Z2821,Z2821⟩⟩,⟨⟨(R u87 Z329 87),Z4312,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1404,(R Z5044 u124 124),Z1404,Z1404⟩,⟨(R u107 Z2233 107),Z5756,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3067,(R (R Z7793 u64 64) u94 94),Z3067,Z3067⟩⟩,⟨⟨Z599,(R Z4612 u124 124),Z599,Z599⟩,⟨Z1602,(R Z5307 u124 124),Z1602,Z1602⟩,⟨(R u49 Z2492 49),(R Z6314 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3333⟩,⟨⟨Z986,(R (R Z4829 u26 26) u90 90),Z986,Z986⟩,⟨Z1858,Z5458,Z1858,Z1858⟩,⟨Z2642,Z6842,Z2642,Z2642⟩,Z3610⟩⟩,⟨⟨⟨Z160,Z3886,Z160,Z160⟩,⟨(R u24 Z1214 24),(R (R Z4982 u26 26) u90 90),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2074,(R Z5660 u124 124),Z2074,Z2074⟩,⟨(R u24 Z2847 24),(R Z7599 u94 94),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4424 u26 26) u90 90),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1433,(R Z5214 u102 102),Z1433,Z1433⟩,⟨(R u43 Z2250 43),(R Z5789 u102 102),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3147 109),(R Z7839 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z750,Z4720,Z750,Z750⟩,⟨Z1625,(R Z5360 u124 124),Z1625,Z1625⟩,⟨(R u113 Z2516 113),Z6422,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3427⟩,⟨⟨(R u24 Z1006 24),Z4854,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1883,Z5495,Z1883,Z1883⟩,⟨(R Z2675 u124 124),Z6872,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1063 u23 23),(R (R Z4880 u102 102) u124 124),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1967 u6 6),(R (R (R Z5600 u26 26) u90 90) u102 102),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2726 113),Z7407,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z193,(R (R Z4070 u26 26) u90 90),Z193,Z193⟩,⟨Z1299,Z5006,Z1299,Z1299⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5701,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2892 u88 88),Z7741,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z512,(R (R (R Z4458 u26 26) u90 90) u124 124),Z512,Z512⟩,⟨Z1489,Z5253,Z1489,Z1489⟩,⟨(R u109 Z2320 109),(R Z5834 u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3244⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4779,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,(R Z5392 u102 102),Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z6606,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3813,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1102,Z4928,Z1102,Z1102⟩,⟨Z2038,(R (R Z5620 u26 26) u90 90),Z2038,Z2038⟩,⟨Z2795,(R Z7458 u94 94),Z2795,Z2795⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z4214,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1385,Z5028,Z1385,Z1385⟩,⟨(R u43 Z2216 43),(R Z5731 u102 102),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7777 u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z559,(R Z4560 u102 102),Z559,Z559⟩,⟨Z1575,(R Z5274 u124 124),Z1575,Z1575⟩,⟨Z2435,Z6006,Z2435,Z2435⟩,Z3310⟩,⟨⟨(R Z957 u23 23),Z4801,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1818 107),(R (R Z5434 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),Z6788,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1190 87),(R (R Z4953 u26 26) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2058,(R (R (R Z5640 u26 26) u90 90) u124 124),Z2058,Z2058⟩,⟨(R u87 Z2828 87),Z7526,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4320 u26 26) u90 90),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1411,Z5050,Z1411,Z1411⟩,⟨(R u107 Z2238 107),(R Z5763 u102 102),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3076,Z7803,Z3076,Z3076⟩⟩,⟨⟨Z611,(R Z4632 u102 102),Z611,Z611⟩,⟨(R u87 Z1607 87),(R (R Z5341 u26 26) u90 90),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2502 49),Z6334,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3352⟩,⟨⟨Z992,(R (R Z4833 u26 26) u90 90),Z992,Z992⟩,⟨Z1863,(R Z5473 u102 102),Z1863,Z1863⟩,⟨Z2650,(R Z6851 u94 94),Z2650,Z2650⟩,Z3618⟩⟩,⟨⟨⟨Z165,Z3984,Z165,Z165⟩,⟨(R u24 Z1218 24),(R (R Z4986 u26 26) u90 90),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2082,Z5666,Z2082,Z2082⟩,⟨(R u24 Z2856 24),(R (R Z7604 u64 64) u94 94),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z386,(R (R Z4428 u26 26) u90 90),Z386,Z386⟩,⟨Z1445,(R Z5219 u124 124),Z1445,Z1445⟩,⟨(R u107 Z2270 107),(R (R Z5793 u102 102) u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 Z3186 126)⟩,⟨⟨(R Z776 u77 77),(R (R Z4738 u26 26) u90 90),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5368,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),Z6434,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3437⟩,⟨⟨Z1018,(R Z4860 u102 102),Z1018,Z1018⟩,⟨Z1887,(R Z5500 u124 124),Z1887,Z1887⟩,⟨(R Z2679 u124 124),Z7133,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1071 87),Z4894,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2006,(R (R Z5604 u26 26) u90 90),Z2006,Z2006⟩,⟨(R Z2756 u62 62),Z7419,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4082,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1305 u90 90),Z5011,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2176,Z5712,Z2176,Z2176⟩,⟨(R u113 Z2921 113),(R Z7753 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4466 u26 26) u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1510,Z5259,Z1510,Z1510⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z5846,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3260⟩,⟨⟨(R Z904 u26 26),(R (R Z4786 u26 26) u90 90),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1772,(R Z5400 u124 124),Z1772,Z1772⟩,⟨(R u113 Z2556 113),Z6660,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3823,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u24 Z1110 24),(R Z4934 u124 124),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2046,(R (R (R Z5625 u26 26) u90 90) u102 102),Z2046,Z2046⟩,⟨(R Z2810 u23 23),Z7469,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z305,Z4232,Z305,Z305⟩,⟨Z1391,(R (R Z5033 u102 102) u124 124),Z1391,Z1391⟩,⟨(R u43 Z2224 43),Z5743,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3018 43),(R Z7783 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z581,Z4576,Z581,Z581⟩,⟨Z1582,(R Z5285 u102 102),Z1582,Z1582⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6028 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3319⟩,⟨⟨(R u87 Z967 87),Z4807,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1833,(R (R Z5438 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z6800,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1194 87),Z4960,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2062,(R (R Z5646 u26 26) u90 90),Z2062,Z2062⟩,⟨(R u87 Z2832 87),(R (R Z7538 u64 64) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u87 Z345 87),Z4346,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1419,(R (R Z5195 u26 26) u90 90),Z1419,Z1419⟩,⟨Z2242,Z5769,Z2242,Z2242⟩,⟨(R u45 Z3117 45),(R Z7822 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u45 Z634 45),Z4656,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1612 87),(R (R Z5345 u26 26) u90 90),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2508 113),Z6364,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3382⟩,⟨⟨(R u24 Z996 24),Z4838,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1873,(R Z5481 u102 102),Z1873,Z1873⟩,⟨Z2654,Z6857,Z2654,Z2654⟩,Z3635⟩⟩,⟨⟨⟨Z177,(R (R Z4000 u26 26) u90 90),Z177,Z177⟩,⟨(R u24 (R Z1222 u23 23) 24),Z4991,(R u24 (R Z1222 u23 23) 24),(R u24 (R Z1222 u23 23) 24)⟩,⟨Z2093,Z5675,Z2093,Z2093⟩,⟨Z2869,(R Z7622 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u80 (R u70 Z394 70) 80),(R (R Z4432 u26 26) u90 90),(R u80 (R u70 Z394 70) 80),(R u80 (R u70 Z394 70) 80)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5238 u26 26) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2298 45),Z5802,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4746,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u80 Z1670 80),(R Z5374 u102 102),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u49 Z2524 49),(R Z6448 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3463⟩,⟨⟨Z1025,(R Z4865 u124 124),Z1025,Z1025⟩,⟨(R u45 Z1892 45),(R (R Z5587 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2686 49),(R (R Z7226 u64 64) u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3694⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29346 ok29346)
