import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s28336 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021517937393688) (lf 57349) (lf 57349)) (node (lf 12953460909) (lf 123158187999296) (lf 12953460909) (lf 12953460909)) (node (lf 100948774286038799349235726) (lf 792727002838024212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735787) (lf 1062963873080770640) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13624500363) (lf 13691805772) (lf 13624500363) (lf 13624500363)) (node (lf 3825655849) (lf 14161510460) (lf 3825655849) (lf 3825655849)) (node (lf 729171) (lf 15973351534) (lf 729171) (lf 729171)) (node (lf 2023607) (lf 1153052359242137662) (lf 2023607) (lf 2023607))) (node (node (lf 119309428007049) (lf 6863008537417445982238) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691405471) (lf 140752455172156) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956932425629850) (lf 801737501701455908) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162371)) (node (node (lf 22542605918217) (lf 13825065000) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 1153035862943596552) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 8560226090190170095654) (lf 16443547845) (lf 16443547845)) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 102265520603176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094107699) (lf 8265069198701746569292) (lf 4094107699) (lf 4094107699)) (node (lf 53331750412365) (lf 7010609506107596963860) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946281) (lf 8560136024794692288562) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5435940873) (lf 16107724912) (lf 5435940873) (lf 5435940873)) (node (lf 34638710399019) (lf 1004400584444756004) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728663) (lf 129754720993336) (lf 1728663) (lf 1728663)) (lf 16443449529)) (node (node (lf 12550660251) (lf 9371810767442782191646) (lf 12550660251) (lf 12550660251)) (node (lf 140200551833759) (lf 11812274184) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827023) (lf 6936804524210208047140) (lf 1827023) (lf 1827023)) (lf 3375385)) (node (node (lf 12550758539) (lf 131952938975276) (lf 12550758539) (lf 12550758539)) (node (lf 110514274869385) (lf 17181032462) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 1153019372550635562) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375457))) (node (node (node (lf 2617319431) (lf 878307492667850806) (lf 2617319431) (lf 2617319431)) (node (lf 4093943829) (lf 131955623329876) (lf 4093943829) (lf 4093943829)) (node (lf 7584096337) (lf 127554355527716) (lf 7584096337) (lf 7584096337)) (node (lf 141303419347153) (lf 7674701319752812838968) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14295408787) (lf 7600878297068635340824) (lf 14295408787) (lf 14295408787)) (node (lf 138001528610987) (lf 950373881725190182) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 129755526299716) (lf 14564368585) (lf 14564368585)) (lf 17114816699)) (node (node (lf 86441664369572064459407374) (lf 864791188308672552) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197744817) (lf 8707601867903835865096) (lf 141300197744817) (lf 141300197744817)) (node (lf 106994141370981130044981282) (lf 9002866882067200196644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227943)) (node (node (lf 130304007577765) (lf 9371900852629469298742) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769480) (lf 8707691943194918322190) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 8560226092389193351210) (lf 16040960235) (lf 16040960235)) (lf 3162479))) (node (node (node (lf 40134926082057) (lf 954870336271843392) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015777091751) (lf 1004406080929234964) (lf 105015777091751) (lf 105015777091751)) (node (lf 696403) (lf 103365502009386) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 8781587031169715273788) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546503) (lf 116558433779736) (lf 10671546503) (lf 10671546503)) (node (lf 12685107373) (lf 129757338796140) (lf 12685107373) (lf 12685107373)) (node (lf 1007643) (lf 6272640672762163413028) (lf 1007643) (lf 1007643)) (lf 140204310388927)) (node (node (lf 6778363941) (lf 1008911876090232872) (lf 6778363941) (lf 6778363941)) (node (lf 97926681079912863791333380) (lf 1044931879700856840) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 846773498109460518) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506491)) (node (node (lf 16040468623) (lf 123157785346106) (lf 16040468623) (lf 16040468623)) (node (lf 12249124504285802504260) (lf 97866467393556) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132507057873101) (lf 1044936280431722552) (lf 132507057873101) (lf 132507057873101)) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 837759151492251678) (lf 1204357) (lf 1204357)) (node (lf 131954281685164) (lf 7600977402648716738632) (lf 131954281685164) (lf 131954281685164)) (node (lf 131405666967755) (lf 846773496901500948) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192058063) (lf 1062977067220303976) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1679493) (lf 1080980471888609364) (lf 1679493) (lf 1679493)) (node (lf 31339772715033) (lf 14161674320) (lf 31339772715033) (lf 31339772715033)) (node (lf 778263) (lf 103366038880306) (lf 778263) (lf 778263)) (node (lf 17114783927) (lf 1153049061915164752) (lf 17114783927) (lf 17114783927))) (node (node (lf 7969822186296669536392) (lf 9371765731446508404766) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140200686117047) (lf 1098994320306765886) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820749) (lf 882802294994272292) (lf 6241820749) (lf 6241820749)) (lf 3260675)) (node (node (lf 57727112241161) (lf 15033172008) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 90169483231246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 801737502104109098) (lf 7449944167) (lf 7449944167)) (lf 3408207))) (node (node (node (lf 4630814725) (lf 112163272884264) (lf 4630814725) (lf 4630814725)) (node (lf 4094058533) (lf 116561923440716) (lf 4094058533) (lf 4094058533)) (node (lf 62128917192783) (lf 1153051256911921172) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792662171728) (lf 8707718984583891894322) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 18254266376) (lf 7084261376612771282968) (lf 18254266376) (lf 18254266376)) (node (lf 94902964506261946789871642) (lf 1004407181514620964) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023623) (lf 107764756545596) (lf 2023623) (lf 2023623)) (lf 15638143161)) (node (node (lf 12684845205) (lf 112160789856286) (lf 12684845205) (lf 12684845205)) (node (lf 35738356260921) (lf 107761266884616) (lf 35738356260921) (lf 35738356260921)) (node (lf 53332555800657) (lf 9002839860469435924516) (lf 53332555800657) (lf 53332555800657)) (lf 3490073)) (node (node (lf 33538124898341) (lf 8264979114614571089974) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035269) (lf 8707601871202370748430) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960349040680) (lf 8560118005998136262698) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490145))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 11208302727) (lf 11208302727)) (node (lf 11363716799950966112292) (lf 139654083887216) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 123709085573321) (lf 17181212708) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419314353) (lf 8707908139066776682552) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295408773) (lf 7822257240352062128152) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150620029098) (lf 116010423550002) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843417) (lf 129756331606096) (lf 1843417) (lf 1843417)) (lf 2089087)) (node (node (lf 999903581552427150) (lf 954863182198259752) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197695665) (lf 792724803009429512) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876163) (lf 8707800041680603316260) (lf 1876163) (lf 1876163)) (lf 3244331)) (node (node (lf 12684992677) (lf 139650191573046) (lf 12684992677) (lf 12684992677)) (node (lf 13893214411) (lf 8707709957593427836942) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 8707908131370195288106) (lf 16846282987) (lf 16846282987)) (lf 3457393))) (node (node (node (lf 900803497552822404) (lf 13087801408) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015642841255) (lf 140751649538068) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728659) (lf 129753781469226) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 1153049060572987452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 139648178307096) (lf 1253401) (lf 1253401)) (node (lf 35738356244535) (lf 17181696176) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810635) (lf 7010510435711887654948) (lf 1810635) (lf 1810635)) (lf 9445881518900173848766)) (node (node (lf 125355399856260) (lf 927851479636181032) (lf 125355399856260) (lf 125355399856260)) (node (lf 125908377215173) (lf 6936804508817045258248) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 6936804525309719674918) (lf 7047258181) (lf 7047258181)) (lf 3440961)) (node (node (lf 12819193999) (lf 7600959383852160712768) (lf 12819193999) (lf 12819193999)) (node (lf 15906480331) (lf 114359142055956) (lf 15906480331) (lf 15906480331)) (node (lf 132507057823917) (lf 936852088397889596) (lf 132507057823917) (lf 132507057823917)) (lf 878288798956634136)))) (node (node (node (node (lf 1204359) (lf 954870333990141982) (lf 1204359) (lf 1204359)) (node (lf 102816619585683) (lf 9371864833728054919240) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532717199) (lf 6789203541226405904404) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 1099008063262589036) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723147) (lf 15033172003) (lf 5301723147) (lf 5301723147)) (node (lf 35737953443865) (lf 15839518828) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038938879508502) (lf 130853829984306) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896633) (lf 1153051262549065832) (lf 16577896633) (lf 16577896633))) (node (node (lf 2080595979) (lf 8855274911780210950174) (lf 2080595979) (lf 2080595979)) (node (lf 12819325111) (lf 1099000918584492112) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 1071953479344177188) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 57728185999369) (lf 100067101294636) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 101164599672846) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 936845490925469738) (lf 16577798375) (lf 16577798375)) (lf 3375445))) (node (node (node (lf 13221568645) (lf 1597480) (lf 13221568645) (lf 13221568645)) (node (lf 7852154917) (lf 131955086458956) (lf 7852154917) (lf 7852154917)) (node (lf 62127843418185) (lf 93469494558756) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107217) (lf 1153055656971763762) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013707411) (lf 837753097467265048) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559979) (lf 1062965521542905892) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777753) (lf 130854501072956) (lf 1777753) (lf 1777753)) (lf 1108019664322756792)) (node (node (lf 14832607381) (lf 8855392005370522796062) (lf 14832607381) (lf 14832607381)) (node (lf 175926223028284) (lf 130851011411976) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348688) (lf 8560136017098110894116) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440927)) (node (node (lf 11879686315) (lf 8265006136212335362102) (lf 11879686315) (lf 11879686315)) (node (lf 128107668971721) (lf 6936741461720796839950) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145189) (lf 7010609518202224869418) (lf 16175145189) (lf 16175145189)) (lf 3309923))) (node (node (node (lf 13355835527) (lf 864793393975787578) (lf 13355835527) (lf 13355835527)) (node (lf 34638441930791) (lf 9530138638) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178579145) (lf 103365233573926) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818464107210014896) (lf 9002866895261339729980) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3691192343) (lf 105563317338136) (lf 3691192343) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 122608164405308) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777817) (lf 129757942218856) (lf 1777817) (lf 1777817)) (lf 14093884496544365527102)) (node (node (lf 352291) (lf 900822184887795752) (lf 352291) (lf 352291)) (node (lf 1153027620231151792) (lf 8781397851398063046664) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892547) (lf 1153049058962374692) (lf 1892547) (lf 1892547)) (lf 3506485)) (node (node (lf 12819243179) (lf 9371810782835944980538) (lf 12819243179) (lf 12819243179)) (node (lf 8634004080183119200394) (lf 1153025967741452302) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 828760199782662194) (lf 15772246187) (lf 15772246187)) (lf 3252619))) (node (node (node (lf 2885804043) (lf 954873085252239432) (lf 2885804043) (lf 2885804043)) (node (lf 7010591510958326464662) (lf 11006631972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762089264516544363790356) (lf 11946819634) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615636) (lf 1153055657642852412) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10330573028832560988180) (lf 900806791724859422) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823350956087) (lf 950363987328352312) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056415) (lf 1153012775078117412) (lf 2056415) (lf 2056415)) (lf 17249067201)) (node (node (lf 10847144904496058220550) (lf 1144024264971190312) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7822338331541218279556) (lf 7674692286165279014920) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 7674692302657953431590) (lf 6778560549) (lf 6778560549)) (lf 3547567)) (node (node (lf 16040386703) (lf 8265060184905422045248) (lf 16040386703) (lf 16040386703)) (node (lf 15906513101) (lf 134150351650836) (lf 15906513101) (lf 15906513101)) (node (lf 1080994218402152620) (lf 140750106263612) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 878304192119652376)))) (node (node (node (node (lf 1335435) (lf 13087522846) (lf 1335435) (lf 1335435)) (node (lf 1089973376620322978) (lf 8855446071655795523656) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8781650092566125265038) (lf 6936804515414115024916) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 7010591508201761865778) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671480967) (lf 1144037463741677664) (lf 10671480967) (lf 10671480967)) (node (lf 12953526425) (lf 950352990869733412) (lf 12953526425) (lf 12953526425)) (node (lf 2023641) (lf 104465953177656) (lf 2023641) (lf 2023641)) (lf 17248985321)) (node (node (lf 1269899) (lf 7822284265248361283614) (lf 1269899) (lf 1269899)) (node (lf 17114325179) (lf 792714907404632072) (lf 17114325179) (lf 17114325179)) (node (lf 778319) (lf 6936777502612443775012) (lf 778319) (lf 778319)) (lf 3440913)) (node (node (lf 12550774955) (lf 112161729380396) (lf 12550774955) (lf 12550774955)) (node (lf 99135164195684672269221896) (lf 114358739402766) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 1098975077511102506) (lf 16040911047) (lf 16040911047)) (lf 3473751))) (node (node (node (lf 11074183301) (lf 13087637548) (lf 11074183301) (lf 11074183301)) (node (lf 7852236857) (lf 123159127523406) (lf 7852236857) (lf 7852236857)) (node (lf 7583965261) (lf 103365099356196) (lf 7583965261) (lf 7583965261)) (node (lf 141303419363505) (lf 8707709980683172020280) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1220629) (lf 1143997876691861528) (lf 1220629) (lf 1220629)) (node (lf 138001394393259) (lf 140752454975524) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288969) (lf 129755123646526) (lf 6510288969) (lf 6510288969)) (lf 8523833459)) (node (node (lf 10551960965571011592206) (lf 131951999451166) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691421873) (lf 792723703497785352) (lf 106115691421873) (lf 106115691421873)) (node (lf 1013431976714764496) (lf 1153024869706203172) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178789)) (node (node (lf 12684992683) (lf 7600977392753112088630) (lf 12684992683) (lf 12684992683)) (node (lf 8560262142083443769540) (lf 846773496498847758) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 8781496949281563050026) (lf 1925227) (lf 1925227)) (lf 3309929))) (node (node (node (lf 1122313) (lf 13087752250) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855638) (lf 950349691261059092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080978823360118984) (lf 17181229094) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9445818463007429755056) (lf 8781532987974186729532) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10268893319) (lf 112160387203096) (lf 10268893319) (lf 10268893319)) (node (lf 4094124077) (lf 122609506582608) (lf 4094124077) (lf 4094124077)) (node (lf 1007699) (lf 17181802604) (lf 1007699) (lf 1007699)) (lf 141304358985967)) (node (node (lf 1400995) (lf 900825483422728232) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 828759097586679816) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1153055656032239652) (lf 1925283) (lf 1925283)) (lf 3506487)) (node (node (lf 11879637135) (lf 113262180548666) (lf 11879637135) (lf 11879637135)) (node (lf 59929625468997) (lf 90169885884436) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429734148749317144652) (lf 1098976177425383474) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3416479))) (node (node (node (lf 1663115) (lf 1144024269602144328) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651826838) (lf 1728688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 13154779204) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800631) (lf 1153035866567475262) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715094462601) (lf 1008893184392364062) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216705567) (lf 950363987596787772) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 7010528450110397169700) (lf 1728667) (lf 1728667)) (lf 17248952513)) (node (node (lf 15503646887) (lf 13690830888) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 8560145008904202862600) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 1153024869840420902) (lf 15638241445) (lf 15638241445)) (lf 3375433)) (node (node (lf 1071953479747289230) (lf 113262583201856) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8707854109071898132676) (lf 6789140490831622602772) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 936856486444400708) (lf 1957999) (lf 1957999)) (lf 1080971123154092056))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212987236382) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174686381) (lf 9371954901322555981888) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644900102929465358) (lf 1153014973027663892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090831) (lf 1071971072335528016) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1417355) (lf 13825761358) (lf 1417355) (lf 1417355)) (node (lf 3825655833) (lf 14966816828) (lf 3825655833) (lf 3825655833)) (node (lf 729159) (lf 16376004724) (lf 729159) (lf 729159)) (node (lf 17114783987) (lf 1153035866970128452) (lf 17114783987) (lf 17114783987))) (node (node (lf 828746454143238280) (lf 7084369466302363254814) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140200686117051) (lf 1044951124778221630) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810525) (lf 828759099465728036) (lf 1810525) (lf 1810525)) (lf 3187075)) (node (node (lf 57727112241189) (lf 1144027563506122792) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 8781695088973470040072) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 1153035864956862502) (lf 16443547813) (lf 16443547813)) (lf 3490125))) (node (node (node (lf 2483101701) (lf 107214866432040) (lf 2483101701) (lf 2483101701)) (node (lf 3825623077) (lf 8855365009061525962828) (lf 3825623077) (lf 3825623077)) (node (lf 5436465229) (lf 9002857866071852417044) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946257) (lf 8707709977384637136946) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 149538950201352) (lf 17046986878) (lf 149538950201352) (lf 149538950201352)) (node (lf 33539064487979) (lf 1004403882979688484) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827015) (lf 134152767569976) (lf 1827015) (lf 1827015)) (lf 17248887001)) (node (node (lf 12550627475) (lf 109961766567966) (lf 12550627475) (lf 12550627475)) (node (lf 17114325151) (lf 101164197019656) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 7674674287159932289060) (lf 2089183) (lf 2089183)) (lf 3408153)) (node (node (lf 15772115115) (lf 139649520484396) (lf 15772115115) (lf 15772115115)) (node (lf 114912455614601) (lf 6272631653468280750094) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 6936804527508742930474) (lf 1908841) (lf 1908841)) (lf 3408225))) (node (node (node (lf 2617368583) (lf 900827140072210486) (lf 2617368583) (lf 2617368583)) (node (lf 7852236837) (lf 139652204838996) (lf 7852236837) (lf 7852236837)) (node (lf 114912858317001) (lf 129753378816036) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419347121) (lf 8560226100085774745656) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268876933) (lf 100065759117336) (lf 10268876933) (lf 10268876933)) (node (lf 102816351084699) (lf 1044957720237375526) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777877) (lf 134153572876356) (lf 1777877) (lf 1777877)) (lf 16846315707)) (node (node (lf 999886538786652302) (lf 900819985864507432) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557171377) (lf 8781388844198808289288) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892581) (lf 1153025969217847332) (lf 1892581) (lf 1892581)) (lf 3326247)) (node (node (lf 12685025453) (lf 123157516910646) (lf 12685025453) (lf 12685025453)) (node (lf 8560262142083443753096) (lf 7231970431693979353102) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 8707800044979138199594) (lf 16846266603) (lf 16846266603)) (lf 3211631))) (node (node (node (lf 110511187370119) (lf 1008913531800387648) (lf 110511187370119) (lf 110511187370119)) (node (lf 135802505339063) (lf 950363984912433172) (lf 135802505339063) (lf 135802505339063)) (node (lf 1745107) (lf 104465013653546) (lf 1745107) (lf 1745107)) (node (lf 16846348531) (lf 1153035866433257532) (lf 16846348531) (lf 16846348531))) (node (node (lf 12282224791) (lf 8855446045267516456984) (lf 12282224791) (lf 12282224791)) (node (lf 12953559213) (lf 130856045117550) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608356753915930) (lf 792724804888477732) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445881521099734106334)) (node (node (lf 88255274378863047984037892) (lf 12885426216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 1062946278210371592) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1044931881714122790) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 12819194023) (lf 9371954898024021098554) (lf 12819194023) (lf 12819194023)) (node (lf 14027432139) (lf 101165002326036) (lf 14027432139) (lf 14027432139)) (node (lf 132507057873069) (lf 1062950678941237304) (lf 132507057873069) (lf 132507057873069)) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 864780749256523806) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 8265060189303468556360) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 1044931880506163220) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194343) (lf 1071984266475061352) (lf 16175194343) (lf 16175194343))) (node (node (lf 1679533) (lf 14228414548) (lf 1679533) (lf 1679533)) (node (lf 4362543145) (lf 14966980688) (lf 4362543145) (lf 4362543145)) (node (lf 974919) (lf 104465550524466) (lf 974919) (lf 974919)) (node (lf 16577781943) (lf 1153051260938453072) (lf 16577781943) (lf 16577781943))) (node (node (lf 972878684850667656) (lf 7084387480700872769566) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575583) (lf 1099000917376532542) (lf 12953575583) (lf 12953575583)) (node (lf 15101305045) (lf 936845490522816548) (lf 15101305045) (lf 15101305045)) (lf 3285391)) (node (node (lf 31338833158153) (lf 1144037459110920232) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 91268994875406) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 828759099868381226) (lf 7047274535) (lf 7047274535)) (lf 3440975))) (node (node (node (lf 1122437) (lf 123158389325864) (lf 1122437) (lf 1122437)) (node (lf 4094058517) (lf 8855446073854818779212) (lf 4094058517) (lf 4094058517)) (node (lf 6510223439) (lf 1153052356423565332) (lf 6510223439) (lf 6510223439)) (node (lf 1657386792662138960) (lf 9002866889763781591090) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1204243) (lf 7600770210677578252312) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665770) (lf 950373881590972452) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1630359) (lf 114361826410556) (lf 1630359) (lf 1630359)) (lf 1153056760913527000)) (node (node (lf 1548443) (lf 7822347315643144585246) (lf 1548443) (lf 1548443)) (node (lf 1441187619047702584) (lf 114358336749576) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 1153022670682914852) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522841)) (node (node (lf 59926403964965) (lf 102266795671606) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 6936723447322287325198) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 8707691958588081111082) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 13087719478) (lf 13355786375) (lf 13355786375)) (node (lf 11363716799950966112276) (lf 116010289004552) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 132505178595529) (lf 11812519974) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506789224625) (lf 8781713129760258621496) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 954846693886673028) (lf 102264782405656) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029082) (lf 116010826203192) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272217) (lf 130855843250256) (lf 15101272217) (lf 15101272217)) (lf 69826975227967)) (node (node (lf 8191210140077751713934) (lf 12214255656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 869299194305118384) (lf 6936723444023752441864) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 1153035864822644772) (lf 1876131) (lf 1876131)) (lf 3326251)) (node (node (lf 15906349229) (lf 7600923351756606799930) (lf 15906349229) (lf 15906349229)) (node (lf 15772262603) (lf 8781496933888400261134) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1153049059365027882) (lf 16040943819) (lf 16040943819)) (lf 3482023))) (node (node (node (lf 109960357789828) (lf 1144019869408149568) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802505322675) (lf 140752454844436) (lf 135802505322675) (lf 135802505322675)) (node (lf 1744981) (lf 130853293113386) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 8781713131959281877052) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 819741997224230942) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356244511) (lf 950363986925699122) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056413) (lf 7674593222366639472676) (lf 2056413) (lf 2056413)) (lf 9408965512754617893054)) (node (node (lf 1026915284114751620) (lf 1008916274136809512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111478853765) (lf 8560117987306438590472) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 7674674288259443916838) (lf 7047258149) (lf 7047258149)) (lf 3473729)) (node (node (lf 16040583339) (lf 8265042170506912530496) (lf 16040583339) (lf 16040583339)) (node (lf 130306155323589) (lf 127553281785876) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 1044938479454978108) (lf 132507057627309) (lf 132507057627309)) (lf 819744752580083736)))) (node (node (node (node (lf 1335431) (lf 1008913529518686238) (lf 1335431) (lf 1335431)) (node (lf 133603213631667) (lf 8855365006862502707272) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125297862) (lf 6936777493816350752788) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718443) (lf 140753327489132) (lf 17114718443) (lf 17114718443))) (node (node (lf 5301854223) (lf 15033720928) (lf 5301854223) (lf 5301854223)) (node (lf 106115288719513) (lf 2097363) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777875) (lf 134152364916786) (lf 1777875) (lf 1777875)) (lf 17249001705)) (node (node (lf 3959676955) (lf 102265185058846) (lf 3959676955) (lf 3959676955)) (node (lf 105015911309471) (lf 140753059340392) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810645) (lf 1098975077108449316) (lf 1810645) (lf 1810645)) (lf 3547567)) (node (node (lf 10994736881380184383522) (lf 102266124582956) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 44535120437257) (lf 103363622961166) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 1044931881982558250) (lf 15638257863) (lf 15638257863)) (lf 3391829))) (node (node (node (lf 1220741) (lf 927848737165393964) (lf 1220741) (lf 1220741)) (node (lf 7852154901) (lf 139651667968076) (lf 7852154901) (lf 7852154901)) (node (lf 5436448841) (lf 11812503588) (lf 5436448841) (lf 5436448841)) (node (lf 132507192107185) (lf 7010609525898806263864) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013723795) (lf 864774695634141208) (lf 12013723795) (lf 12013723795)) (node (lf 138001528627387) (lf 1098994318561935396) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510288981) (lf 134153036005436) (lf 6510288981) (lf 6510288981)) (lf 1153056760108089528)) (node (node (lf 1810621) (lf 116558836432926) (lf 1810621) (lf 1810621)) (node (lf 175926223028280) (lf 134149546344456) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457315920) (lf 8707709969688055742500) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473695)) (node (node (lf 103915460059301) (lf 105565330604086) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311039013001) (lf 8560054940210190172174) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241481) (lf 7674692304856976687146) (lf 15638241481) (lf 15638241481)) (lf 3342691))) (node (node (node (lf 11208417415) (lf 900822190994817082) (lf 11208417415) (lf 11208417415)) (node (lf 34638307680295) (lf 14966439950) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353741) (lf 104464745218086) (lf 132506252353741) (lf 132506252353741)) (node (lf 8892402629997261095088) (lf 1153025970828460092) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3691241495) (lf 109961363914776) (lf 3691241495) (lf 3691241495)) (node (lf 1548349) (lf 116011228856382) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 134155988795496) (lf 761931) (lf 761931)) (lf 14093884494345342271550)) (node (node (lf 417827) (lf 1008908577555300392) (lf 417827) (lf 417827)) (node (lf 1153027620231119024) (lf 1153012773199069192) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892515) (lf 8781713118765142343716) (lf 1892515) (lf 1892515)) (lf 3359031)) (node (node (lf 11879669903) (lf 109963645616186) (lf 11879669903) (lf 11879669903)) (node (lf 1679437) (lf 8707800029585975410702) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 846774598292176946) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3449251))) (node (node (node (lf 1171595) (lf 1008916280780783688) (lf 1171595) (lf 1171595)) (node (lf 9076653869361651925158) (lf 14966620196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632852) (lf 12349472824) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 8560226103384309628990) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988168) (lf 918821190502776862) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823350956063) (lf 1004417078461595704) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826971) (lf 792727003911766052) (lf 1826971) (lf 1826971)) (lf 141304358904033)) (node (node (lf 88859811120682653817520134) (lf 927853678659469352) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 8560136001704948105224) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 8560136018197622521894) (lf 15906709733) (lf 15906709733)) (lf 3178821)) (node (node (lf 16040583311) (lf 112163071557696) (lf 16040583311) (lf 16040583311)) (node (lf 130306960629957) (lf 17181081620) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218401956012) (lf 1044939578966605886) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 900827138058944536)))) (node (node (node (node (lf 1597579) (lf 1144003926154002462) (lf 1597579) (lf 1597579)) (node (lf 1089971177395601554) (lf 123158724870216) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092016033906830) (lf 7010591491709087449108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718415) (lf 9002839868166017318962) (lf 17114718415) (lf 17114718415))) (node (node (lf 13892706439) (lf 16107044899) (lf 13892706439) (lf 13892706439)) (node (lf 105565532897432) (lf 116010289233956) (lf 105565532897432) (lf 105565532897432)) (node (lf 1777815) (lf 107764488110136) (lf 1777815) (lf 1777815)) (lf 17248985305)) (node (node (lf 1532059) (lf 8265006123018195828766) (lf 1532059) (lf 1532059)) (node (lf 140200551866527) (lf 90169080578056) (lf 140200551866527) (lf 140200551866527)) (node (lf 1040479) (lf 7010564478907416199204) (lf 1040479) (lf 1040479)) (lf 3457297)) (node (node (lf 11611234443) (lf 113261241024556) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485877768) (lf 127552879132686) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 140749300908074) (lf 16040911015) (lf 16040911015)) (lf 3391835))) (node (node (node (lf 13221666949) (lf 1144021519279570988) (lf 13221666949) (lf 13221666949)) (node (lf 3825508373) (lf 131955220676686) (lf 3825508373) (lf 3825508373)) (node (lf 62128917192777) (lf 104464611000356) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 8781496956978144444472) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677893637) (lf 94568200896536) (lf 1677893637) (lf 1677893637)) (node (lf 105015911276715) (lf 116010289250342) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288921) (lf 130854635290686) (lf 6510288921) (lf 6510288921)) (lf 8523833403)) (node (node (lf 10551960982613777399830) (lf 9372026940224896368670) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197744829) (lf 6789140484234552836104) (lf 141300197744829) (lf 141300197744829)) (node (lf 1153045214564942040) (lf 7674701308757696561188) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227941)) (node (node (lf 15906218155) (lf 112162400469046) (lf 15906218155) (lf 15906218155)) (node (lf 7969930299079227113608) (lf 936845489046421518) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 1153024870108856362) (lf 7449976939) (lf 7449976939)) (lf 3342697))) (node (node (node (lf 2751668233) (lf 1144016570873266234) (lf 2751668233) (lf 2751668233)) (node (lf 105015777091763) (lf 1004392886789505044) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080987069898670284) (lf 11812552746) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1990771) (lf 1153029269363392572) (lf 1990771) (lf 1990771))) (node (node (lf 12282175639) (lf 9371864807339775852568) (lf 12282175639) (lf 12282175639)) (node (lf 4362575917) (lf 127557510234216) (lf 4362575917) (lf 4362575917)) (node (lf 679963) (lf 134156391448686) (lf 679963) (lf 679963)) (lf 141304358985919)) (node (node (lf 1466531) (lf 918839882200645672) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 846773496096194568) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 6936741474914936373286) (lf 1990851) (lf 1990851)) (lf 3522871)) (node (node (lf 16040468647) (lf 9371873833230728282170) (lf 16040468647) (lf 16040468647)) (node (lf 12249052440094493458500) (lf 91269397528596) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13429734148749317144620) (lf 140749435174962) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3359103))) (node (node (node (lf 11476787339) (lf 1008918477656555596) (lf 11476787339) (lf 11476787339)) (node (lf 9076653868811560468630) (lf 1826992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 13960085584) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023667) (lf 1153049060707205182) (lf 2023667) (lf 2023667))) (node (node (lf 101715094446217) (lf 10603528222) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216672799) (lf 1004407183125233724) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 7674611236765148987428) (lf 2056395) (lf 2056395)) (lf 17248821441)) (node (node (lf 15503515783) (lf 954876376337989672) (lf 15503515783) (lf 15503515783)) (node (lf 5302198343) (lf 8707718961494147710984) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 8560145025396877279270) (lf 16443613413) (lf 16443613413)) (lf 3408201)) (node (node (lf 1071961176731369614) (lf 9371873836529263165504) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1695823) (lf 6936714443421567451156) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 1044942877501489220) (lf 69826572574799) (lf 69826572574799)) (lf 10939990040))))) (node (node (node (node (node (lf 1106053) (lf 819744752982736926) (lf 1106053) (lf 1106053)) (node (lf 16174817457) (lf 131954281152576) (lf 16174817457) (lf 16174817457)) (node (lf 100949364644900102929432590) (lf 801737500627714068) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 1098992670099800144) (lf 16175194347) (lf 16175194347))) (node (node (lf 1679499) (lf 13826023502) (lf 1679499) (lf 1679499)) (node (lf 35737953558569) (lf 14161526846) (lf 35737953558569) (lf 35737953558569)) (node (lf 974937) (lf 2097328) (lf 974937) (lf 974937)) (node (lf 16577880247) (lf 1153051260133146692) (lf 16577880247) (lf 16577880247))) (node (node (lf 972861642219094152) (lf 8264961087021922041886) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575607) (lf 1062965523287736382) (lf 12953575607) (lf 12953575607)) (node (lf 6510321749) (lf 846773497975242788) (lf 6510321749) (lf 6510321749)) (lf 3195139)) (node (node (lf 31338833174537) (lf 1008922871206674472) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165191) (lf 1153051256106614792) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 8781695105466144456742) (lf 15369543845) (lf 15369543845)) (lf 3539277))) (node (node (node (lf 4630585349) (lf 105564055535656) (lf 4630585349) (lf 4630585349)) (node (lf 3825623061) (lf 113263388508236) (lf 3825623061) (lf 3825623061)) (node (lf 53331750412361) (lf 1153024868632461332) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913489) (lf 9002857882564526833714) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18254266382) (lf 17047249022) (lf 18254266382) (lf 18254266382)) (node (lf 34638576115755) (lf 950362886474530852) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023647) (lf 17181376568) (lf 2023647) (lf 2023647)) (lf 17248886969)) (node (node (lf 12550627467) (lf 7600977379558972555294) (lf 12550627467) (lf 12550627467)) (node (lf 9371810785588751548574) (lf 103363220307976) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1826975) (lf 8560118002699601379364) (lf 1826975) (lf 1826975)) (lf 3424537)) (node (node (lf 8633913990596238000266) (lf 7084387493895012302902) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147913) (lf 792723703900438542) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 7231952432688632627242) (lf 62129453998121) (lf 62129453998121)) (lf 3440993))) (node (node (node (lf 9597689991) (lf 918841538581725238) (lf 9597689991) (lf 9597689991)) (node (lf 7852236821) (lf 131956428636256) (lf 7852236821) (lf 7852236821)) (node (lf 123709085573325) (lf 130852890460196) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057660081) (lf 8707800052675719594040) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14295441557) (lf 7379535382582227583000) (lf 14295441557) (lf 14295441557)) (node (lf 138001260109995) (lf 122607359049770) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368537) (lf 17181474884) (lf 14564368537) (lf 14564368537)) (lf 16846250171)) (node (node (lf 999903581552459926) (lf 918834384642424872) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197728441) (lf 1153011673687425032) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925349) (lf 1153029267752779812) (lf 1925349) (lf 1925349)) (lf 3162411)) (node (node (lf 130304812916909) (lf 9371954895824997842998) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663051) (lf 7674692289463813898254) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 8781587021274110623786) (lf 15906726091) (lf 15906726091)) (lf 3342703))) (node (node (node (lf 110511187370117) (lf 1080969474624847936) (lf 110511187370117) (lf 110511187370117)) (node (lf 101717107859607) (lf 1004417076045676564) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728707) (lf 114360618450986) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 8707908141265799938108) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 123155503644696) (lf 12282159239) (lf 12282159239)) (node (lf 105565801365676) (lf 134154580000884) (lf 105565801365676) (lf 105565801365676)) (node (lf 1827037) (lf 6789149506826970382372) (lf 1827037) (lf 1827037)) (lf 9445881521099733975230)) (node (node (lf 94569074278532) (lf 1144019866924613672) (lf 94569074278532) (lf 94569074278532)) (node (lf 117111747322053) (lf 140749300629512) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 140749300875302) (lf 7315726437) (lf 7315726437)) (lf 3375425)) (node (node (lf 11476983951) (lf 131953878499386) (lf 11476983951) (lf 11476983951)) (node (lf 130305886871749) (lf 103364025614356) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 855787295105073212) (lf 130307900154029) (lf 130307900154029)) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 878307491057238046) (lf 1597573) (lf 1597573)) (node (lf 3959873587) (lf 8855355999663247949896) (lf 3959873587) (lf 3959873587)) (node (lf 114912858267791) (lf 1062946279015677972) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735759) (lf 140753059053672) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112161729888388) (lf 14228676692) (lf 112161729888388) (lf 112161729888388)) (node (lf 4362543129) (lf 15570985064) (lf 4362543129) (lf 4362543129)) (node (lf 581655) (lf 114361155321906) (lf 581655) (lf 581655)) (node (lf 17249001717) (lf 1153052360450097232) (lf 17249001717) (lf 17249001717))) (node (node (lf 972878684850651272) (lf 7379535385880762466334) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114341567) (lf 140751649931332) (lf 17114341567) (lf 17114341567)) (node (lf 15101305037) (lf 1044931881579905060) (lf 15101305037) (lf 15101305037)) (lf 3293443)) (node (node (lf 57728185999397) (lf 16107044904) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453701) (lf 11812323342) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 846773498377895978) (lf 7449927719) (lf 7449927719)) (lf 3457359))) (node (node (node (lf 10000343173) (lf 131954482479144) (lf 10000343173) (lf 10000343173)) (node (lf 7852236851) (lf 123158993305676) (lf 7852236851) (lf 7852236851)) (node (lf 7583965263) (lf 1153055654958497812) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107241) (lf 1153025970157371442) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422724115) (lf 86871619387416) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 1004417077119418404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023575) (lf 127555966140476) (lf 2023575) (lf 2023575)) (lf 1153056760913526968)) (node (node (lf 1548437) (lf 113260301500446) (lf 1548437) (lf 1548437)) (node (lf 1441187619047702584) (lf 127552476479496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 7010609514903689986084) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359007)) (node (node (lf 59927477723179) (lf 9371783759039157452854) (lf 59927477723179) (lf 59927477723179)) (node (lf 119310502109321) (lf 7010510423617259749390) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175145191) (lf 8781478934883053535274) (lf 16175145191) (lf 16175145191)) (lf 3539297))) (node (node (node (lf 10134610055) (lf 1144014371850010678) (lf 10134610055) (lf 10134610055)) (node (lf 1499191) (lf 122607358771208) (lf 1499191) (lf 1499191)) (node (lf 132506252353743) (lf 97867675353126) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419117745) (lf 1153055657374416952) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1237015) (lf 7379562404179991855128) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 122607895969848) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777865) (lf 134154378182736) (lf 1777865) (lf 1777865)) (lf 14093884496544902529118)) (node (node (lf 303139) (lf 1144014369366392872) (lf 303139) (lf 303139)) (node (lf 9445602264933595545776) (lf 7010510420318724866056) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925351) (lf 8707908128071660404772) (lf 1925351) (lf 1925351)) (lf 3277107)) (node (node (lf 8707709976289488486564) (lf 8855301948771138011194) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772278987) (lf 1153024868229808142) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 8781713122063677227050) (lf 16040943787) (lf 16040943787)) (lf 3506545))) (node (node (node (lf 109961364447366) (lf 1144021520621748288) (lf 109961364447366) (lf 109961364447366)) (node (lf 100617327796375) (lf 11006533668) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 134151828045866) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 1153051259596275772) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330428896601853558792) (lf 837756396002148382) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823350956091) (lf 1004407182454145074) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810587) (lf 8707610890496253411364) (lf 1810587) (lf 1810587)) (lf 17249067249)) (node (node (lf 1368103) (lf 1080973869248479272) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 8707691939896383438856) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 8707691956389057855526) (lf 7315693637) (lf 7315693637)) (lf 3506497)) (node (node (lf 16040419471) (lf 109964048269376) (lf 16040419471) (lf 16040419471)) (node (lf 14027432133) (lf 129752305074196) (lf 14027432133) (lf 14027432133)) (node (lf 130307497500845) (lf 1062952877964492860) (lf 130307497500845) (lf 130307497500845)) (lf 878301993096364056)))) (node (node (node (node (lf 1597575) (lf 1080971123556745246) (lf 1597575) (lf 1597575)) (node (lf 133603213598867) (lf 113263120072776) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191291231262545068174) (lf 9002812830075578630164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943823) (lf 140753461706862) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671480971) (lf 15033172035) (lf 10671480971) (lf 10671480971)) (node (lf 12953526455) (lf 2097375) (lf 12953526455) (lf 12953526455)) (node (lf 1827033) (lf 17181327410) (lf 1827033) (lf 1827033)) (lf 17249001657)) (node (node (lf 1302683) (lf 9371783745845017919518) (lf 1302683) (lf 1302683)) (node (lf 140200551866551) (lf 78074452492296) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810637) (lf 140749300858916) (lf 1810637) (lf 1810637)) (lf 3375377)) (node (node (lf 10994736873683535806474) (lf 105564659515436) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729259970569) (lf 104463134605326) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1062946280492073002) (lf 15638257831) (lf 15638257831)) (lf 3359063))) (node (node (node (lf 1351813) (lf 1080971124496269356) (lf 1351813) (lf 1351813)) (node (lf 4094107685) (lf 116562057658446) (lf 4094107685) (lf 4094107685)) (node (lf 62128917192781) (lf 97867541135396) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074449) (lf 7674692312553558081592) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013756563) (lf 927825091356852248) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 1099000915631702052) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385289) (lf 17181409340) (lf 5973385289) (lf 5973385289)) (lf 1153055660596461752)) (node (node (lf 120958896783508) (lf 123155906297886) (lf 120958896783508) (lf 120958896783508)) (node (lf 175926223011896) (lf 17180983304) (lf 175926223011896) (lf 175926223011896)) (node (lf 141302345474257) (lf 8781496945983028166692) (lf 141302345474257) (lf 141302345474257)) (lf 3490079)) (node (node (lf 11611234469) (lf 9371810780636921724982) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035209) (lf 8707628892800135020558) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145161) (lf 8560136020396645777450) (lf 16175145161) (lf 16175145161)) (lf 3178857))) (node (node (node (lf 13356032135) (lf 1080971125435793466) (lf 13356032135) (lf 13356032135)) (node (lf 93694038668630720082395158) (lf 14161182740) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132506252353737) (lf 127554489745446) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107209818288) (lf 7674728343549600366652) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10268893331) (lf 8265060162915189489688) (lf 10268893331) (lf 10268893331)) (node (lf 4362575931) (lf 116011631509572) (lf 4362575931) (lf 4362575931)) (node (lf 1007709) (lf 17181769832) (lf 1007709) (lf 1007709)) (lf 115457101795695841518534718)) (node (node (lf 1351843) (lf 12482723880) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 8560054936911655288840) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1153051257985663012) (lf 1990891) (lf 1990891)) (lf 3408183)) (node (node (lf 16040468651) (lf 9371846811632964010042) (lf 16040468651) (lf 16040468651)) (node (lf 59928551710789) (lf 8707908115977032499214) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 936846590839750706) (lf 1941613) (lf 1941613)) (lf 3187075))) (node (node (node (lf 1269899) (lf 13423108168) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925142) (lf 14161330214) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307415701) (lf 12617908284) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800691) (lf 8707800055974254477374) (lf 8523800691) (lf 8523800691))) (node (node (lf 10330573028832560971784) (lf 927828389891735582) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638576148511) (lf 1044957721445335096) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 6789167521225479897124) (lf 1728715) (lf 1728715)) (lf 141304358904001)) (node (node (lf 10847144912192639614982) (lf 1008918473160097832) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670170696942895236) (lf 8781496930589865377800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 8707709970787567370278) (lf 16443580645) (lf 16443580645)) (lf 3195205)) (node (node (lf 855780697633505422) (lf 7822347334334842257472) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 15906480325) (lf 792723704303091732) (lf 15906480325) (lf 15906480325)) (node (lf 1067481769849749676) (lf 1062953977476120638) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 918841536568459288)))) (node (node (node (node (lf 1335443) (lf 1144021518340046878) (lf 1335443) (lf 1335443)) (node (lf 1089973376418857106) (lf 131954818023496) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1712209) (lf 9002839851673342902292) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017742) (lf 1153022671622438962) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13892837519) (lf 16107462768) (lf 13892837519) (lf 13892837519)) (node (lf 1531963) (lf 122607359000612) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 114361557975096) (lf 1728711) (lf 1728711)) (lf 17248985273)) (node (node (lf 10671579283) (lf 8855301933377975222302) (lf 10671579283) (lf 10671579283)) (node (lf 12819292319) (lf 91268592222216) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 9002812838871671652388) (lf 778271) (lf 778271)) (lf 3490065)) (node (node (lf 15772000427) (lf 116559775957036) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485861384) (lf 129751902421006) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 6936777505910978658346) (lf 16577781927) (lf 16577781927)) (lf 3440987))) (node (node (node (lf 13221798021) (lf 837769597188259894) (lf 13221798021) (lf 13221798021)) (node (lf 7852204069) (lf 139651802185806) (lf 7852204069) (lf 7852204069)) (node (lf 6510223433) (lf 107763145932836) (lf 6510223433) (lf 6510223433)) (node (lf 141303419347177) (lf 9002857885863061717048) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5704458261) (lf 6863008534118911098904) (lf 5704458261) (lf 5704458261)) (node (lf 105015911276699) (lf 122607359016998) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973286937) (lf 17181425726) (lf 5973286937) (lf 5973286937)) (lf 17114816755)) (node (node (lf 10551960982613777399822) (lf 139648580960286) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691389105) (lf 6936714436824497684488) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564942032) (lf 8560145024297365651492) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162407)) (node (node (lf 103915728511141) (lf 113261912113206) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560226109437932765320) (lf 6936804512115580141582) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 8707718980185845383210) (lf 7315742763) (lf 7315742763)) (lf 3195245))) (node (node (node (lf 4899151881) (lf 1144021520219095098) (lf 4899151881) (lf 4899151881)) (node (lf 101717107957927) (lf 116010289102868) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080987069898670280) (lf 97867943788586) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 111830139851395719213236274) (lf 8560226102284798001212) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671546515) (lf 113259898847256) (lf 10671546515) (lf 10671546515)) (node (lf 106115557187757) (lf 127558315540584) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007691) (lf 17181818990) (lf 1007691) (lf 1007691)) (lf 140204578889967)) (node (node (lf 1351717) (lf 927847081589604392) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 882802293115224072) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 8560054953404329705510) (lf 1990819) (lf 1990819)) (lf 3359035)) (node (node (lf 12819243151) (lf 116560715481146) (lf 12819243151) (lf 12819243151)) (node (lf 12249124497688531386436) (lf 93468420816916) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 110016382146554406048989228) (lf 846777896827060280) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3383707))) (node (node (node (lf 13624270987) (lf 1008918479804039244) (lf 13624270987) (lf 13624270987)) (node (lf 1515577) (lf 14161428530) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 15570698344) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089207) (lf 8781713133058793504830) (lf 2089207) (lf 2089207))) (node (node (lf 119307280490633) (lf 1144001175226744862) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115691405495) (lf 1062965523153518652) (lf 106115691405495) (lf 106115691405495)) (node (lf 1663131) (lf 8560054952304818077732) (lf 1663131) (lf 1663131)) (lf 141303419248833)) (node (node (lf 1035927981061849222) (lf 1008919572671741992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893181639) (lf 1153025967338799112) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 8707718977986822127654) (lf 15906676933) (lf 15906676933)) (lf 3424585)) (node (node (lf 1071961176731336846) (lf 8265096213702441074752) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 61028331806735) (lf 9002749779680795328532) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503584177088541573222) (lf 1062957276011003972) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 13087473688))))) (node (node (node (node (node (lf 1138821) (lf 878301993499017246) (lf 1138821) (lf 1138821)) (node (lf 132504104607917) (lf 139650862661696) (lf 132504104607917) (lf 132504104607917)) (node (lf 100949364644899552838074382) (lf 828759098391986196) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735783) (lf 140751448440912) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1417349) (lf 1008922877850550356) (lf 1417349) (lf 1417349)) (node (lf 35737953558553) (lf 14966833214) (lf 35737953558553) (lf 35737953558553)) (node (lf 729111) (lf 101167015591986) (lf 729111) (lf 729111)) (node (lf 17114783975) (lf 8707908152260916215888) (lf 17114783975) (lf 17114783975))) (node (node (lf 972878684850667668) (lf 100066161770526) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115691372703) (lf 1071972722542493758) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321741) (lf 855780697230000164) (lf 6510321741) (lf 6510321741)) (lf 3252619)) (node (node (lf 57728185999399) (lf 14227767336) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503777927) (lf 81373390077966) (lf 15503777927) (lf 15503777927)) (node (lf 9003074085041038983332) (lf 1153051258119880742) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359055))) (node (node (node (lf 4630683653) (lf 107215269134376) (lf 4630683653) (lf 4630683653)) (node (lf 7852204083) (lf 9371873843126332932172) (lf 7852204083) (lf 7852204083)) (node (lf 5436465225) (lf 1153049057888632852) (lf 5436465225) (lf 5436465225)) (node (lf 62129722695761) (lf 1153024870645727282) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 149538950201352) (lf 711652306692849688) (lf 149538950201352) (lf 149538950201352)) (node (lf 34638576050203) (lf 950363985986175012) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826967) (lf 104466221613116) (lf 1826967) (lf 1826967)) (lf 17248755897)) (node (node (lf 1269909) (lf 8265060166213724373022) (lf 1269909) (lf 1269909)) (node (lf 1581121) (lf 104462731952136) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 8707691955289546227748) (lf 1843297) (lf 1843297)) (lf 3473689)) (node (node (lf 1417261) (lf 7822257256844736544822) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 6936714440123032567822) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282160193960349040712) (lf 7674674290458467172394) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3473761))) (node (node (node (lf 10134560903) (lf 1008913531129298998) (lf 10134560903) (lf 10134560903)) (node (lf 7852040213) (lf 139653010145376) (lf 7852040213) (lf 7852040213)) (node (lf 132505178595533) (lf 134151425392676) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419314385) (lf 1153035866164822072) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 117108257235077) (lf 7600896311467144855576) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010609527555859234970) (lf 1062965521945559082) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272265) (lf 127557308317776) (lf 15101272265) (lf 15101272265)) (lf 1144052310303654074)) (node (node (lf 999903581552459918) (lf 927841584031383592) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197728433) (lf 6272640657369000624136) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990885) (lf 8560226089090658467876) (lf 1990885) (lf 1990885)) (lf 3195179)) (node (node (lf 15906250925) (lf 131953610063926) (lf 15906250925) (lf 15906250925)) (node (lf 5302231115) (lf 8560136005003482988558) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 1153035865225297962) (lf 15906726059) (lf 15906726059)) (lf 3375473))) (node (node (node (lf 83572078723204) (lf 12886237248) (lf 83572078723204) (lf 83572078723204)) (node (lf 135802102669479) (lf 1099000914557960212) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990867) (lf 127554758180906) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 8781695117560772362300) (lf 16846315699) (lf 16846315699))) (node (node (lf 6715326495144419672198) (lf 131951596797976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564735) (lf 17181597872) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 6936723459416915230756) (lf 1810643) (lf 1810643)) (lf 9445881521099197104318)) (node (node (lf 125355869642914) (lf 918844280247222312) (lf 125355869642914) (lf 125355869642914)) (node (lf 125907840344261) (lf 1153019370268934152) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 6936777503711955402790) (lf 7852597349) (lf 7852597349)) (lf 3408193)) (node (node (lf 16040419495) (lf 139650460008506) (lf 16040419495) (lf 16040419495)) (node (lf 13758980293) (lf 107762072190996) (lf 13758980293) (lf 13758980293)) (node (lf 132507057823949) (lf 882808892869345340) (lf 132507057823949) (lf 132507057823949)) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 900827138461597726) (lf 1138823) (lf 1138823)) (node (lf 92487031319406406267060242) (lf 112163608428616) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 131405666967695) (lf 1098975076034707476) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114734831) (lf 1071986465498316908) (lf 17114734831) (lf 17114734831))) (node (node (lf 1171471) (lf 1080987068958376032) (lf 1171471) (lf 1171471)) (node (lf 3825541145) (lf 15839420524) (lf 3825541145) (lf 3825541145)) (node (lf 974871) (lf 127555295051826) (lf 974871) (lf 974871)) (node (lf 16577896681) (lf 1153055658985029712) (lf 16577896681) (lf 16577896681))) (node (node (lf 2080595987) (lf 7822257243650597011486) (lf 2080595987) (lf 2080595987)) (node (lf 140200686117023) (lf 1044951125986181200) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843421) (lf 1062946280089419812) (lf 1843421) (lf 1843421)) (lf 3326211)) (node (node (lf 57727112224777) (lf 17046683688) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 97866064740366) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 882802295396925482) (lf 16040927463) (lf 16040927463)) (lf 3539279))) (node (node (node (lf 11074084997) (lf 1335336) (lf 11074084997) (lf 11074084997)) (node (lf 3422855189) (lf 9371954907919625748556) (lf 3422855189) (lf 3422855189)) (node (lf 53331750395977) (lf 91270471270436) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363565) (lf 1153035865762168882) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10134659219) (lf 819738698689347608) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559987) (lf 1044957720103157796) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076798002143725928598) (lf 129754989428796) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1153056760913395896)) (node (node (lf 1810581) (lf 9371873817837565493278) (lf 1810581) (lf 1810581)) (node (lf 1441187619047702584) (lf 129751499767816) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 7674692301558441803812) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408159)) (node (node (lf 59927477723173) (lf 7600923349557583544374) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595131529) (lf 6789167509130851991566) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 1153022671085568042) (lf 15638257865) (lf 15638257865)) (lf 3162467))) (node (node (node (lf 11208351879) (lf 1144021519950659638) (lf 11208351879) (lf 11208351879)) (node (lf 31339772796967) (lf 140751649439752) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556937) (lf 101166210285606) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445818464107210014928) (lf 8707718990081450033212) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2080579607) (lf 7600923333064909127704) (lf 2080579607) (lf 2080579607)) (node (lf 9224218816401005428890) (lf 116011094638652) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564270233) (lf 17181573200) (lf 14564270233) (lf 14564270233)) (lf 14093884496544902398014)) (node (node (lf 319523) (lf 864793387331960872) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 8707610875103090622472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 8781695104366632828964) (lf 1990887) (lf 1990887)) (lf 3391797)) (node (node (lf 11879669927) (lf 105565599039546) (lf 11879669927) (lf 11879669927)) (node (lf 13893197963) (lf 8707718964792682594318) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 1153051258388316202) (lf 16846250155) (lf 16846250155)) (lf 3424627))) (node (node (node (lf 109961364447364) (lf 918844288233209928) (lf 109961364447364) (lf 109961364447364)) (node (lf 135801968418983) (lf 14161313828) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632900) (lf 17181261866) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 1153052359107919932) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330573011789929414664) (lf 864777994169024542) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356211743) (lf 140752455090226) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827019) (lf 8781397866791225835556) (lf 1827019) (lf 1827019)) (lf 17249067233)) (node (node (lf 10847144912192706764834) (lf 13422362664) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8412670172896167502018) (lf 7231970428395444469768) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 7231970444888118886438) (lf 7315693605) (lf 7315693605)) (lf 3522881)) (node (node (lf 12819161231) (lf 7600977398250670227520) (lf 12819161231) (lf 12819161231)) (node (lf 14832771277) (lf 130851816718356) (lf 14832771277) (lf 14832771277)) (node (lf 1080994218402152652) (lf 1071960077219250236) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 837759151089598488)))) (node (node (node (node (lf 1204363) (lf 10940039198) (lf 1204363) (lf 1204363)) (node (lf 837769598262853778) (lf 116561655005256) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8781650092566125297806) (lf 1153019371074240532) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718439) (lf 6936804531906789441586) (lf 17114718439) (lf 17114718439))) (node (node (lf 13892706443) (lf 15033983072) (lf 13892706443) (lf 13892706443)) (node (lf 12416639129) (lf 1004393987374891044) (lf 12416639129) (lf 12416639129)) (node (lf 1777863) (lf 103366441533496) (lf 1777863) (lf 1777863)) (lf 16577798329)) (node (node (lf 1269907) (lf 7600923336363444011038) (lf 1269907) (lf 1269907)) (node (lf 12819325087) (lf 81372987424776) (lf 12819325087) (lf 12819325087)) (node (lf 794719) (lf 6789203550022498926628) (lf 794719) (lf 794719)) (lf 3408145)) (node (node (lf 10994736881380117200906) (lf 109962706092076) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729796874249) (lf 107761669537806) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 1071953479746830378) (lf 16577847527) (lf 16577847527)) (lf 3424599))) (node (node (node (lf 1613957) (lf 11544059948) (lf 1613957) (lf 1613957)) (node (lf 4094107669) (lf 8855446074954330406990) (lf 4094107669) (lf 4094107669)) (node (lf 6510223437) (lf 101166076067876) (lf 6510223437) (lf 6510223437)) (node (lf 141303419363537) (lf 8560136028093227171896) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7748434236364146507923) (lf 10200875032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393267) (lf 140751649669156) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385241) (lf 127556100358206) (lf 5973385241) (lf 5973385241)) (lf 2056315)) (node (node (lf 1302559) (lf 9371954882630858309662) (lf 1302559) (lf 1302559)) (node (lf 106115691421881) (lf 6272631650169745866760) (lf 106115691421881) (lf 106115691421881)) (node (lf 9445746397716005191888) (lf 9002857874867945439268) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522847)) (node (node (lf 130303739125925) (lf 109963377180726) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 1153014972625010702) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110461640) (lf 8707709972986590625834) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 12483584058) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407855654) (lf 14966489108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008921229322191048) (lf 129753513033766) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9445818464106941382832) (lf 8560172059089269456956) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10671562903) (lf 8855355973274968883224) (lf 10671562903) (lf 10671562903)) (node (lf 35738222026797) (lf 116012436815952) (lf 35738222026797) (lf 35738222026797)) (node (lf 761883) (lf 134156257230956) (lf 761883) (lf 761883)) (lf 141304358985975)) (node (node (lf 1368227) (lf 1144016568389681192) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 1153014972222357512) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1153052357497307172) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 12819243175) (lf 112162668904506) (lf 12819243175) (lf 12819243175)) (node (lf 59928820162629) (lf 1153051256509267982) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 1062947380406353970) (lf 62129722466349) (lf 62129722466349)) (lf 3219847))) (node (node (node (lf 1400971) (lf 13423370312) (lf 1400971) (lf 1400971)) (node (lf 9076626847213796245654) (lf 14161362986) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 12752126014) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800679) (lf 8781587032269226901566) (lf 8523800679) (lf 8523800679))) (node (node (lf 101715094462613) (lf 954849988058611742) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823216705591) (lf 1099000916973879352) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 6936741473815424745508) (lf 2056403) (lf 2056403)) (lf 17248952545)) (node (node (lf 12282290311) (lf 1080976068271767592) (lf 12282290311) (lf 12282290311)) (node (lf 8412670172895966150788) (lf 1153024867827154952) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 8781496947082539794470) (lf 15638241477) (lf 15638241477)) (lf 3293509)) (node (node (lf 1071961176731369638) (lf 8265069192104676802624) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 15906611405) (lf 6567779561946705330196) (lf 15906611405) (lf 15906611405)) (node (lf 1080994217999302828) (lf 1071961176730878014) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1008913529116033048)))) (node (node (node (node (lf 1597587) (lf 107214597963816) (lf 1597587) (lf 1597587)) (node (lf 8929061901273685835922) (lf 139651399532616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523156041) (lf 1153022669609173012) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 7010609522600271380530) (lf 1974385) (lf 1974385))) (node (node (lf 927828394254614662) (lf 16107044931) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638710399027) (lf 950357388916310052) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023635) (lf 127555697705016) (lf 2023635) (lf 2023635)) (lf 16443580601)) (node (node (lf 10671579275) (lf 105563719991326) (lf 10671579275) (lf 10671579275)) (node (lf 17114325175) (lf 93467615510536) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 1153019372147982372) (lf 1843423) (lf 1843423)) (lf 3522833)) (node (node (lf 129205167038635) (lf 123156845821996) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 130851414065166) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 8707664936990316838954) (lf 15503777959) (lf 15503777959)) (lf 3318163))) (node (node (node (lf 1006706695) (lf 864791194952532022) (lf 1006706695) (lf 1006706695)) (node (lf 7852204053) (lf 123159530176596) (lf 7852204053) (lf 7852204053)) (node (lf 7583965257) (lf 114360215797796) (lf 7583965257) (lf 7583965257)) (node (lf 132507057856689) (lf 1153024871048380472) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268876947) (lf 7084369463003828371480) (lf 10268876947) (lf 10268876947)) (node (lf 138001528610995) (lf 1004403883113906214) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101272277) (lf 114362363281476) (lf 15101272277) (lf 15101272277)) (lf 17114816747)) (node (node (lf 10551960982613777367054) (lf 11543085096) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 141300197744825) (lf 7010501413119470108680) (lf 141300197744825) (lf 141300197744825)) (node (lf 876647) (lf 8707718976887310499876) (lf 876647) (lf 876647)) (lf 3211559)) (node (node (lf 11879686309) (lf 116560447045686) (lf 11879686309) (lf 11879686309)) (node (lf 8560262138234951729288) (lf 7010591488410552565774) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 1153025969620500522) (lf 7449960491) (lf 7449960491)) (lf 3342701))) (node (node (node (lf 4899282953) (lf 900827140743299136) (lf 4899282953) (lf 4899282953)) (node (lf 101717107957911) (lf 1004403881905946644) (lf 101717107957911) (lf 101717107957911)) (node (lf 1080987069898653896) (lf 101166478721066) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16846332147) (lf 8707800054874742849596) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159251) (lf 9371873814539030609944) (lf 12282159251) (lf 12282159251)) (node (lf 12953559227) (lf 129756533489772) (lf 12953559227) (lf 12953559227)) (node (lf 614427) (lf 17181868148) (lf 614427) (lf 614427)) (lf 140204578889919)) (node (node (lf 3020234789) (lf 954868679756480552) (lf 3020234789) (lf 3020234789)) (node (lf 46734412161093) (lf 936845488643768328) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 1153014974235623462) (lf 1597603) (lf 1597603)) (lf 3391803)) (node (node (lf 16040583345) (lf 9371900854828492554298) (lf 16040583345) (lf 16040583345)) (node (lf 12249124504285802504266) (lf 11812372500) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13429720636300764741676) (lf 855785096081817656) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3408255))) (node (node (node (lf 11476885643) (lf 13691543628) (lf 11476885643) (lf 11476885643)) (node (lf 4362543159) (lf 14966734898) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 15839133804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023655) (lf 1153051259730493502) (lf 2023655) (lf 2023655))) (node (node (lf 119309428007061) (lf 94568603549726) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575611) (lf 140751649865788) (lf 12953575611) (lf 12953575611)) (node (lf 2056347) (lf 1153014974101405732) (lf 2056347) (lf 2056347)) (lf 1157564758318907584)) (node (node (lf 31338833174565) (lf 1080977167783411752) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 8560226073697495678984) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 1153025969352065062) (lf 15906676901) (lf 15906676901)) (lf 3391821)) (node (node (lf 1071961176328683662) (lf 116561118134336) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100949364644900102929465414) (lf 1153011674492731412) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503521126143666995278) (lf 1044949474571255888) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1144003925751349272))))))
set_option maxRecDepth 524288 in
private def p28336 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7a3a9c7dd0ea53de62898f788f2b1f743ca84909fe31a0c34385609fdf3e141994ef388c63bca7f6c4e11ee93fae1148c368edf1dc43b74fe98fc61e363e5878c9fcf01740794fe58a4a0c6c7554fdb8a3e3f6a7f1c0bd01dd3dce1e18f729fc30bf416f834a860f04541834fdf88ce14027b9c31105960b341098f729fbb3a5c0104fdb81c60c747504fd980ba2c827ebc09500413f5628684530a6d3f4e02e80ee8f5314943d44fd1897210f42964f9b894a12b43d4c3011d551cb63b2876d0fba1eac39687a91f3604ea7b6cf6d019e1eb409d87378ee21cda7e7c681062209d27e6cc97196608f461c4fcb8486347a7e4c7311f8f09643abc7d30ead3f160788fc38f4a1c963e987249f8319fc33d85609f7f1324287847c9f7b3d2c09d4fbb8eca1db43ee87ab0e5a1ea409d84d70a5d3da61788f691ef93d1e7a387da9f7314947a1c3171e853ed606882f51f693ede291830f1d413e367c6872c9f6b12ec28b81131d6604ea7d9c6bf0d7a15827d8c4670d7a19a27c1c5730b6d1cd639a8f8306613ebe29186c106361baa23ec46308f93eb62b985f088f3118c23c4fab8f561ea27d4c0b1042d3ace75980f09f4f033c7b14fa5811e02927d1c52306463e8630786e880df0e04257406d80da00140374f9f8d820b927abc5b11ead3e762fc862a9f37121c2974f9984fa1aca7cbc66d0cde184e30986170ac13e5630786e29f27083470f46018c02181c2b04f9189a2041a7c7c28304b13d7e28d8f5e9f1b1f743d043078a4a0c1c07181449ebf14bc3d087dd0e5a1f6c7af4f5589a23d527c5c50f02691d6e3b8875a9f133a8c7c3c32f1f0b1ea47c1c7ab0ed93e0626685b50d651e4e28f84c90f253dfe3ee87da9efb146c33c82f10d9d3dee1a8869d06953de606281349eef03cc11b80ee9eeb146c33c82fb0d9d3dce0d185609ee30c4c0718eaa9edf05e413d4f6d897614ba7b5c6cf1ed31f6c3ee8765065d3d9e06180bf00413d9628f850f0a753d8e28e82eb022604ea3c9c50f0df614ea3bdc39d0f261f643bd4f6188c212cc2398ecb1d453d7e09d848f0d9d3d7618c86e49eb71b0433e85230de20c0c3724f5981ae041a7abc67d0a4616b42b086bf0c021b8a7aac0db020d3d4e04980a69ea3118c33785c90ac13d3e13f832e9e9b1eac39a4f4b865e3d263968f478fba1d927a2c0db0d1209d27a1c0d71d553bae28f8eea9e83130c3574f3f8982144c23d4f3d8a220d9423d4f3b8b3e16742574f398d821a2437246b582ae167c35a40b58aaa156405a821c8e531eac3944f3782b201dc0dc81a49e6b171c03b81bb03490536128858d02993cce2bd85f480ff01fc2804f31899a12ba78cc15b0cca09bc78c817c9e5f15542f847bf82b61efa796c04d095d05be0388194829b05340bf816e9e57056c330821a9e53056c333821a8eef1e7c3bb4f278e7a1ce2792c15b0a8e086a791c3e907ee1402790c3e70a013c7e2c885609e3b06c40d24f1b870200821b1c35508da0d8a78cc011043d3a562df8e949e2f187c2f74f158aea16da35ac05502f911de01d84768d5b1ab424c86b4824b17042f84123824a048c0104f1385fe0b1a788c62f0be11cae3a487071dd11c0638080028e0b1c1400143f38afe17c21bbc35707ea0dda1f2c3f307ca1402389c0f30e261caa0b4c1550af205a2787c57f1e1b05540b44f0b80a212ba784c35706ed05960aa8035039205923dfc0b11de11c4638887be8e7b1f5439e4eff82aa069c77f4f0782aa00f42c281689e0b05542c1803502d11d063178b808e071c0c39e47078e0e1d023d9c5410e221eca781c5ef1e03170c2e28500826304c428047038e061ed42d447478e7e1f5c3a34eef837e3bba77fc03502c91d3632185f08e171c2c3a64efd82360b2a77dc5831df3055477c416b82aa05aa77cc03502d53bde1ab803d0b0a0dca0b3c1550af2059a3a2c7d50e893bd62608ef38a2611f2778c66104393bbe01a8ed382aa05923e8c155007a3b4a39dc7d10e753bb62e8808103493bae28584bf0a7117de0e585f38be615142fb4ee982a2010c0b84ee78e2a3b8e3ee872c9427124439887d30f2d28267718a09141a108c5094a09887210b45044ee582b6045c08d821c9dc710fc219842714453b86020858b02e13b7e28f8463097e12ba76ec51f09921bdc29d4edb822a050a76cc5211d753b5e2e4861c9dab0b3c1e1c6c50d86158208fc11f00410ef61e18497077911de1ab84770b020dda769c58502d517262e585c90a013b461e685010b92106a767c11702320082766c4cf02153b2e3d18ec98fb21e4a763c3c707b53b161e7841a9d87148c25786d70a011b7e29184af0dbe14024eac31706462752760c3170646255a244c48f09121b3a75fc52106fa0f2422184149d7b147c2248ebb86fa106275cc6c10dcd3ade1e483f89d6b148c34486c10dd607b41664eb38e5a1f743904eb1852e0b26268810a821b1b3c39a87ab0fc9040e086849b02050b1e16484ff058d3abe2c485bf0bfd3ab606e811d02953aae09081449d5309fc174820d04b1092e10682d504953a9e1778e9e9d4b18943118e649d47145c25985050a5d3a8608a81449d3f034c09d4e9d8a0e10dc1ed4e9b8a2e110425d85329d33141c28b84370a5712ec2954e9780ea01e42804e9582a20a840c94e938162086a0b1c14d02c5) (ReplayFast.packedGroup 6 0x43061be8412a17f00dc1b850bd895a041a85dc09302792a361bd8f5694eb29bc53a81831519417e28284b3085e0d7c82f5061a0c211ca85cc09501320082831c4470792418a85bc5151d9e04d275bc4471d6d42d6376867d0d6542ce33e86e28cd3084c3344f9d811e3e7420d50b18b0a3c22857c4ad021542b63c687a6a157035c08550a9891a1002853c2f50226413a852c0d92091428e2fd90a1880a100c246909f89be04e284ec37d08b5426e231850108f600dc1f390748ef70d7c284877b08e1426617c9022a12f00dc1b950958cce3a4a849c50f1db94246067809301de1e2e392878aa11f01cc046508d88aa143c2638538a1170454844c0e3063a0512843c0371e114216260866f06d211e2841c08f029540fe089903ea1030c8c83fc6c10dc941f63c6873280df013403743db89be0f6a83dc4dd0d9941e627086cea0ef068416650759d2e0232839c7211fdb3b8c7bf8b519fda2d423ebc4bf0fad180e1e68603082517762ee87af0f6d1f2e090814a8f171cc43c587ca9fc712dc7f150718056023400780688823172420883d0a0df0214010506d81a20a0c079506b80620dc2834c57b0be1419e1e585008fab03943ea506589921bdc29b50638c22105a765cecb08dd418676487a30a5d417e2388ec90f4614b282ec0dd0041416e25d820ea0b3126c76d50578b020dca82ac3c90825414e26490518a1e14e281fc6bb05ea043281dc3c7080140d626f8400a06715ac0b14fd18aee0dca7ddc0f30e4a1e941074f619dc61e841074f57878e0ffa7a8c6810d613c761be83b89dc30a2481d4ed1805a00c423d4eb581ca1f7602584ae8fb30db423c47d78a1614da3eac0df00411f4e26890348f9f19b47a847cb8a3240fa28bc5171f751cb628b872c8f8b1bb47ab47c18a0a3d823dec5211da11eee1888eb4849709fc12547b1848a40ca3d5c5171fa114ce0ac8f1c82df053c0b7451d83123b8209ec51d0279083e28b853282a7054c1074171829e05c20bac14f02e906560a88194832705440c9419782a2065a1b0c35506c1100628c840088e71184239446f88c211ba298c5170a611b3e28d86ce828314740a041398a3a04e209fc51d027d1b4628d86d08d9b146c36646d58a361b52203c519080d101628c840487ff14641ff44038a32100a38ec7ab0e391c163eb87048eeb1f5c3ba47af8fae1ef23c0c7cb0f011c6e3e5871a8cbb1f4c32e470f8fa61c3a3cbc7d90f2d1dfe3ec877e8e9f1f643a7475d8fba1d723b1c7630f891e763b187ba8a831f542a047018faa1c023cdc7d50f8119763e7865c8a831ebc2a047998f621502271c79d09c51e5e3cd84e289231e64248470f8f2e1242001c70f00051c2638480029fef1aec0898ff682e7053c0b9504f81a604ee28e813aa09b12ec296c5170a59412e00b821ca02b045406b81448da7146c3694ea78a3a3a9a807c4d1201d3ea622590149eab0a5c7aa4f3f82b63ea278cc4631e7d16762ce8f189db7149476d4ef182b63bc275cc5231d713b162908ec486df0d5c1b7437586ae0dd2334c4670cd102de23480b682fb055c0be453d8a3e14f229dc51f0a7514e628f85388a6f147c29b447f88c611fa23dc46308f50f461ad83d086e30d5c1b8437386ae0dca20ac52108290e261ac8388834b05640d244178a42105a209c5210825106629084188837148420d46eb8a461baa371c5230dc51b9e29186e6843b056c10e421f82b6087a10dc15b0435085e0ad82168433056c10c4e9382b63a4a758c0db1d61052629281489d43149475041438a4a050a755c5251d5505162928144828f14940a346e58a461b92374c5230dd140b6263902c84e70c4c1394f3582b23cd2776c1591dd93ab62928eaca09300847b380d50209411e08a904581c60c740a5c52502953e8629182e71f41410e06780bd01e141061bf84ae87330d7c1cc503f8272137c200503d8022032a81dc0d10a5712ec28b80f31f8614aa389c7130f5940e60158066a06f14841be84aea06b041c08184ad00b21ac42d1839ca06708fc1238d209ebb148c33e8f5ca0631d7c397502f874a12ba816c51f0a1a113c29c47838f561e0a7eac51f1fa940ae33e86ed2053148c7aec6c11eb9409e06b8fe48a5f145c29750258a1a11141fc50238a3a033c09d5021817203b280fc72501e540767a38332a0371d94198477d8fa61df280ccfc301d9405e25e80f2a02b184475d47db8fba146c3ed86ce9f2b148c7ca50138d76146c17b86790d9d3d7e7af9011890e1214086500f8d020a5c359500d88d212ba75dc525013a3aea238c46108e1402e80483349fe7017c0544f6d8a3a3fca3cfc67d0d5d1c36001879f0e193ce628e8f6c9d3f033c0784b518a3a0bec74f47718a463ce238fc7710e3d2d0e39287188f0f2e0c5a1818316a103d63ee878681db03d424380ec9e87147c7a14fb18d563ec47ab500981e2401e39287689e7b118c79e50058f5a1dbc19a47c98f961f22801c49b095a1aba800c67f0b5a1aaa7ffc76506653ff62258ed89f7b14747de4ffb85d6033c7a4c32f1e923d8a7fcc31502423ad41394ff785f2043628d810c9ed7146c7b542738a4a038c090814a84e309c42568272821b043409d4ff589d613b41654f718a4a3dc279cc3151e713fce09d8f4906651d5608987549deb118c77a475584b20ab43aa875f8fb2)) (q (ReplayFast.packedGroup 6 0x2a465418a91035e29ca57ac15b02b20b3a28ec14f0a392b0e27984f10596078c1674abf82b206942ab8020955f141c7af4a97957e2a5c557817f15852a5e0c3818d152d2afe55f8af503062a8a901d0051d4548060f482cea3ff044c81151fd8af247ee017816aa3f31e6c3da51f789e613c4899459b83ea166c30e51f5876a01aa8f9c55102f600828f8ca9d149a063c56e51ef809201140fc50ed833643b28f6c09314a54796291852523ca47b448589d193a224828f6d1e50a46149448189b5134b0be44d251eb8b2a47a6024817c9d5f0ff475751e7805a01aa55eca9d15ba060c55e503f8cf240fa8f2c52523ca240617982f105da24028f2c5230a4a47944d682eb12114796291852505d20bbc48a513189e613c4291852522620c928f0c5051ebd4776291852523ba148c29291e111de478e17c8964a3c3148c29282eb23b70bb447e490b85f60bdc48540418082476a4e8c2f513a105ce0208172a38f14842928073238d477e02191da8cbb012401044e38cba138a8eec94f11da255e1798956a3b716340b851d98c3e46fa2f2c5e50ac1475e039809e92ff10ac220897ea3a714c410784d323a547563d090f4a3a7120c20050f5896643d28e8c171239f16ac3ce8742a38f011404f4acda38e2b328e6c4cb0a75472e26886b2a39308dc11d8d36a38f2b740c68a9c84af095c0c6818b16f1095e69e8191167d095612b848f04a92d660c78b58a38b008c0b14c11a38a30441208d16a38b08ac1148bf8a3870dec2128400a38308ec1128d00a37f17042f751bd97e6312411d8ca48c1318241c1841286db14441e484470bce0db41fc51bb875e15dc0188374a37315cc2bd86aaa36f12e41074f8d890612342968f8d027546d621485fb236a1b34242848b0a5a42b41ff51b58fc61f943c68fab07fe120c29651b3818a11ea671c7c90f4d2d26671818f03062d22671cce31671364e6f58d0d0352364a596cb2d18aa06046204c8f986a31340c18c8ea36302c410f4de587e2116a683cd071bea06bc6f24dbf854636fa8d7c71f0f5946b62e68f36a35708c461651a9854a31ba8d3c223189146960d58bec99c706246714d899b12375c0d58d00a347468c8d28d1d047e2fda8d2c23d047630528d1ce1b1822091c68b51a18a1612fc29d48d7886e110446b519f82420b1c0e98146a33b100c8cdc4d30a59466637386e90d0e3eca8cbc5070a59465628384350a59464e01c803d08f546462898478a217442c297518f8a2645328c1c4dd07fd199610c86670cca1b927ebd16b23063a8408a8147019203847eb518d89d613b4166518b879e008279ec4c11e7946262e283d0a30f13041e05185806600dc23d5095859a4254163411fa2d605240a380e1023d460e2898ea122d6045424d80e1028e11ec03980370041460601a8f0ea2ff12ec297517d8a8e08628bdc1150a2a04d28bcc6bb224145de6388c750546316a8bac611083545ce27d83f8a2e304840a3516f8ad6058c7938170a29745bc8a5822f045630e28b7cbe11912090461a5031a0620ab2830c50520c145b606e87a8a2d703747505169822a04d28b3c8c3041a232a7cdc6c11f361b928b2c40f08b5458e0cc82c6a2c317ec369505d81c241728afc05d01d9457617f8350a2b70c3c37251598c1e1942229c50d08a5455e04e8146a2ab01641dd5153822e0f442805113a22605028a8c5f9061a1ba28a7c1170269453608d82df0269452e5f2822917b142461bd9090a29306940f686bf0dd537b60d481ab1bd9451e05780e6a07b001481e5145807244ee2c1816aa23b44740784eb3819e3acc811513580763c22848c05d2121164e26a852e8b23164c2c884ae88e714142394fcb8352366a738ce71226a3f2c7135135845a08c469c4e719ab244d47385137a26e44ea89cc679224344842965137a26e08b489c51439f8a3a628a0c0d101e144ee659913b192511c61af8470a27f1994749513d8cc23a4a89dc229188d44e61218c34a26f32241188c38a26b08a4718513383320b32898c199059d1d6e01980ca8a7b1d6c3f3445388a614f2394c72901e144be263853aa25b1104298512b85de034c894c517065d449e08d90d8a24b0dac0648f18a2470a5434090f6a2431f6c3d0511f80b603b288ec7250f4a3a8a88dc4cd0b6a0ee288cc00700d1445e04e841a87e7171c1f951158d1243fa889d07d0809444684c811305f21aec39787310ebe1c947bbc0ef1eee03cc11282aca21f0a0c078510d9d46442e7f687a0a213111c20b5107809240e2882c21b2207005c004808ca2030d6c28050ff8c1e1ba287ec7ad21f71c7c05350f985be0d3287bc6f91f010d3610282ff069943d6282852ca1e70c3430d86e8a1e3163c7d950ef84220082876c177004143ae37286e921ba1acc35f86bd0b1e15d42b050e980ba265a873cfb30dc5439675182f516a3044c3d08ee3209d1d663ac87571e9a1f845a84f5f82260be435d8f5ea1c715fc77c50e18af617042b050df80b624fa86ec6f10f3d436e30d899a8f331e643bb8360a1b31b0416541f181c6052c0f88278a13f024c84f8402a1af068c16650d5812604e2869c5150a01426608990989dc3016c77050d18afa0dca867c389095d40fe069903ea19b3b8c07a90cba15204e2864cfab0a5d431e06c806a9733024c5cc50c58d821baa861c0db0215) (ReplayFast.packedGroup 6 0x56c0ac82c6a65b00e4941532b89d61b92994c3191d714c9e0fd804f02f91e3e3c7873702714c960c78c48a64715342f853218ab217c2796c0511e594c7e32185f2a63b0114010531b819e034c461531985de034c7b64ee79dce029a967d2cf02794c5e2a48020a62b1b0498053138ede0cc2988d00706691a0e04982eb0d054c3e74b83d08e6b1cd409d4a8d883e2a32986c61325a94c2e1b28b82a6130b544f05231893a1402893c319224d4156286844524624152983c4450a714c162b085e10ba70f2c0d185d2a607022c17253018c1e4b52205c40b095d4bfe30d92d4a077108481d52fd9c460822950c689062a4a824d2c2fb13494b8e1e392e2a5f70b8409a52f9878e0f7a977c093078e4bba97bc1b525094bd67688108a5e71a2418a90c486df15f41b752f1878e024c97152ef827e41f497152ed85a6034c93152eb859a17462e883d09d8f108c76352e987861402973c5f921894b9604980a4a5c7108c200425f84be12ba970c4c706fa11241dd4f1b86b23c6a96fc72505ce4b5a96ec43301514b6e38a80a6a49f493c01b83baa5b31c5405252d78ed20cca96ac689063e1baa87fc689063e43fa969c71b014d4b4604187d487bf10e42eb83dea59f3b9c0525245878e4912966c2f305de2712965c2db06591d461c385a08e531ca43a852c99c7a09046944c119822348470b822f18314b1e27a841aa58b3cec0be50dd8ab6155c1ad90dca1630d6c1e78f668233046427c80db24aa497c75a8f6695df492c035804903e92ae606d827894d72ae4535822f15dd00f601e90b0a58718c437152c180ba2cd295fc0391e191d663ac82fb04b14af60758b32a57700e494352b98a8a151c36352b7816208726d7cd2b1b5e06a471f52b587563b441b952b3824e1402958c2291a554abe1148d2887c30b8c2f943dd87ba134c1f052ada55a0be417a89c4a55b278c17d89a8a55737741158dd0a54b4a942be85010d8a17ba7e8c3a91fa14aa67499136a54f046c36082cca54b15f42e285eea547086c73852a18c36431294fc2e30be6335a94ec65f0d8d4a6e0498400a53301140335295a52a328294bc583037e3be294acbed01d62cba949c1c10be54a46138827901be0872947c17704f14a360d89284a10f1604843528b838e17ca24ac4950a014a262918eed00ee140435f81a4a50f15fc0b5528580ee0232941c5831e194a061c2841aa4ff144c280527d833207ea93dc19903ed49e604d8020a4ef287c84c89d2a4eb01744db5237889648da208c41121fd49ce2f18560a4e30c3487f526f860a0d2a876c1fd21da07ea88ac3090dea4452762c44b1d89450e0689142a2930454750814700e6452284ec3bf213a0ef2936c04900d53b2e217835f1d9614b2935c2c704ba07da934c41708360df422f523b8a02172430d83d09f87131491d49ad958a1b3a48acfc322fd242617782eb1359240648089091229499e16a8ffaa4cb0b6c19a526385e63ef42708f6aa4c3044c1758f6c9c53030406480208f071e0c3e6475b8eb604d26cacd0f1bda3652711c3190d822ed608d82e122652ea65e48ba903522ed26cfcd9f1b7a38a41518e4e9b3f388c6db829f1b3d388e15282a11c45497e1ac8465095d454e00b846922a549762eb8628a4b7076c0eb86eaa4b32e0c26290572475429624d90a49c2307440e782789b33344c70881ab1b31495e06a80b6a17b126485e525582b6055c13b5253893e119c10e8276a4a30e0402b490985d62422927c3c1077649362bb8f08a47f144c262923ea4970114924c02b00d538be6e38e2f0546398a923c7df0ebe0ab2922c4610a121e5a762c6112181201e04b8ec4900b20144038020a487205c40c8020a48303640318104a47f2e0c91d8581230a0dca91ec1a10332023291dc0c51de548e618b9170a46f184476c5235898e112429c5231892e14e2238c50908e1452607080af0041242617482ed121101ee03d914880fb13a403e477b896a1dea8f9c15723e5242e178890a96b306345ac51c9847e47227cdc31b1f3548962919230a31700bc76947a981ae1ea2155c4bf0555460e2fd91830da11d8615687610ebe3d343ef92248d071cd409e46018832105c1c2918a88231a1c3418fb30c021b9a03ec07d082148ce1e391c2a46311941ac84d1245f19f425751b58d7646d2916cc77065231ca915c4bb096e221a812c8391102175c4504d63841a468a677c4c323212e0e2898d6290770d5c1ad9024906b12fc2858478906720cc41d85fb10691e1e5c187870312063c67750dd8d8e14026c2c29909a243726a7d1a3183a088c5fe4b83970636140c08d4ea4531414890522788ca0d643508691095d4896089922385f24886367921f891e04ea90ac05b0a55378e0d58de2a3671a2490a50bb85f242ea6b1c4c523651e063c087a696932d245b08d0d0302358a88dc35706b2446a90ec4c32437144c23d5219898611ea90bc4d108ca0d64340921581b612ba909c2991f2148460498b8ea41f038c13c4a6194b6298411a8a5ea41b2f841188bd88a6701dc29951cd8dda42ca79cc44b1e390aae285847a85530aac27082a895a3143c8e64ac589aa138479c4a9d95a22a740d48ac4a4170bfc79a5209800a003c0464ae195a22a740d78ae0a40f259447782fb12810dde01b857d06ed481630586050ac13796290851f1bc9))) (q (q (ReplayFast.packedGroup 6 0x27a19cccb5197a0ce46425141850e45029f3c4c70a6d3f9e25e8fe6a2af133c78d802100c60eea0a1c30b22ad047608e8142a7cb038c04e8148a7c70f4c235835f217e2ca2863c107218e040a9f0c1130e694ad67e18b830b02031428984c502064ad477553df863a40528c7c0c5231d1d6633c8758a35332f48d48c94982f305c11d822f1c39305e60f8223182d35960c08d64a7bb2fcc1178c94a7ab4f5484e845ea7b74f6c9ee8bff0456347a9eec2410452305a9edcd39184a08bc71353d98036003404640198032002c04653d78b02425a9eac4cd0992117a9e9c3cd08353c7617f8f1ca7a317ec9dc53cf9e0e3c342bc83bea79b10dc9d3878e9fd33fa46194fb781ae3eda98bc155262e3c329e5c30b06a54f2670686251c0d4f1e3308218a78b15942c583970c4e16aa9e1c5690a3a0d843ba873ea78313048c252af8b9e069270dd2af1a3a389411a8e1aa55f4abc69b82231c794abe11092aea77f2a245458500a77b149408a9100a6b31e843d6875d0ede0ab4197820b26b14eee24787daa77303d47bf8402a76f40548b483371eb14e86264850f0a6d4ba626886aea2db48643384bf997f208cc694507b822a051a7f4cc7d031a31ca7a6c203240a194278ec20105ba0d2a616c65f257219c2509c4431e391e3e28384370a610ffe3e387cd01ea3eac298820f09a6120c1ff470f985a393411d8d588dab118c233867089b710f497444d9822a0c048b682df229a1d6c064914888071014201848b20f5050626c86cf0fc21f943878f4d09b6050226cc4e109b2284c0a0440788564e8c3d093a10f1d04f609f813d091a123c26f84e1080e3fa436a534b8f424d2a371c6c10dc54ed60048007056a06cc0d28c1d8aaa087260ccc19183a090c5fc53b389921bbc29d53b1a00a44b29d7c5fb173d4eb608982eb0279276e17989daa753036c34093a8a7571bc433e90f2a7530a5c92a530d9f664c329c9c5b30b5e3eca808c1130d76404410749db9efe3b8c9c949cb93960be417589fa9397272c17989daa69704fc09e848726954e9e3d6871f01494e9680786af0aea488a9d1c0f51dc64d428cec733233a4e563c6848308091e3e298820f09a61e3a850c0931dc603d49b182e70dd217e4850526785e647fe215907da6c61e8483e47d98cde130c3ec4f619ec247fa484c28d24cd2406484890080fb13f403e4473896611ca334c6850cd111c625a8470a483133c9204f9d81423e7284dc513213549c633e86f124e1466e1479214a1770e0c20d4f8d85f2044c049842b21763e348cd538b89724e2a8aac365224a3cf426080850172030478d915501dd4e2e21e80932729488e330867092a3016c4a84e7782263dfc77186bb244539ce73b8e750c4239ca9b2c0d326c94756215938f23a9270617782f3138141f6049842b2716083c26b84d3090604f483e929aa4034804165478f890e1e3a9d0c4d70a611e3e049878f08054e7e145893ea73b186c9bf509f812610ac9c5853105ce1e843758ee301ea17e484f539b9fda4e663b2827f066541862598237047241829cbd3130f594dde7f69376a72b0dec8cd4375a37600c41ba85810d614e4e09e813f09c212229c8c43d236d4e3e2159362a71b0a2c19a538b885614c49b187a0a7130c4413c817700d54e1e13f9262a70b0a3414189b2a70709fc8955381898612ba7e2cfc5041d4dfe18c90c4a6fb183c8e647db8fb61d9290fcee31efe1b4436984e1243d4dee33085830ce1145e17987650eda145c7bf8fab0b2612229bcc27f1ed14dde3d08530a6eb007c00680caa6e702f452153718af619c29b7c08901163b4a877c2df05fe4cbc14a868121dd4db6234846704354dae1428332a3071b4c24591828f3f1bb414d879ea6d312ec143912aa2ff1c843928ee30f4a45fa75fcebf03c24d32144c05b05114d9e7d58f4d22ff45fc26b9022821b12ec06782fb0cf2442c56284d702194d9633c810ca1df021404487d504f209d40bb90ee85130a24079434d8df20a541a6536381ea3b8c0499035827e04f42469034a6c3033c09f535f88824d6a9aec42926b73e1410752f7806a4bda9acc27d04e944062329100a6af11041075355885627a2961c64125854d4e16c89cea4630f2420b5109879248c420d4609879244221b6c4630a420f24223860906d93b161e48ec49f7710f402e8fbaa147024c851527987e20fa42094097812e49e29a7c1af1a55427e9a7909e8f6f16ac1b087750f6d427e215909ea6a3024c850534f891a10121cdc05f07354d361e4844321814ba602e80a6a3371ccc771878d0f42466c20046038a4218247ef452d8856141c29687a11dc603d4865436d86da4ba21b3c44707921824290837d0c063f7c2f383671d6d3f7e2b083c31fbd4d2e26b852ca6931a2418486e8a1970f1c04990caa68f04e484f84d701ea1e84826519d8e663b8c3c687a1233942be10880b696ff2dfc6a381811b013f7625080d91fb941de0628102893312648574123824641dc0104f6f86223dba9a2c57d1e112bd608d8af4a68706ac630443b8876083a9a0c7630e85255e1758956a0af11ec82b847ca4fb0c4493e533fa1921db299ec0391da54cee59a8c490302316299cc0d305de04fa99bcf851d454cd60ad815704f52426179890899c7338c3154329865231d2999ce291de94cc69168ca6a65f) (ReplayFast.packedGroup 6 0xd540a8836309c61dd43da879b0a820a9c35c85fc8eeb2c6c62285890b56064461b86cb868608243268c4889c704cc2c48a6d14e229cc537802b20ea1adc15387b50b4d0a9e0a887450f3615040cb85fd054a0a9c36584e286c315b43ba83608eef0574a3c80ab185e15b41e981db188a1dd4a3d83608eeb1624310877728e51c061a38c48815705740558b1b02db06248e740aba8fe162c0ae8c310b4651e40d38775186e0d0c9f48b89041200aca32816d14e629bc2b685bd026604ac0968edb17b202ac1e983d7011a41d461f80791a3a18ec1d983a303fe12bc13186df0cb70acc19240ab808601c40b6835502a21e641b0865b0ee61cf43808ee902ea02ac0568c8f049a086a9f4c02b00e6492c0f093e9269a02323bac02b0b16168c1ae81a704fa061c3ba8ee9171201cc925804525320234267812d1eb2284c04f547f82ba51e4a3dc02728f551f60ec8c2ea8f704b45ec47758ada1cfc3ba8742a39f162c1ca80250ada4f0c28e85d7239d51e62ea815d1dfe4692a3bc1a71da551d63268208a8e71ee42d34363804e0d8aa38c1a70fa130c60ae8eff186151b60d3918aa8cb011c07c8066a7d307749f451d18306162c02191d098db162c5eec0430e0505760d585d526862f740ae946497bb06ac5ee946d18d951be1c583ed212d51b634e8c6e97bb17549a1812d048e2f72a35c2b705c905760ae823b18bf30dc0d58c5e8f3b069c77d47758eea1e741b085d70b5546966188c43035a30e25eed1a517b951a62368cc49deb00dc1b98ef51e114d0ea3481af268551a663481a9195d519e2c58702a8cb04b45ee54638aaa15ec17286710a26046c78054618cf6086aa2fc73d0a39510e2aa85f4a847508c0d3944314f629e4a1a81330256517c78085f4a8bf04b45ef857b1906091c619545d871601a2a21d1812847069c62d8c7f14f629e40d581ad186631d401a8133011a41d400b812d17be00d4a218ef92276151c641821d2845516e11f8c72a88704b45ef8035056e44ec638823319050cae803832aa4b30bac0899442a06b0bcc90f4737a4b20dc2201c7370fce1ccc3c680930bf6100a3c4c7890e5e40d2a2cc2f3243e3ffaa2bc48501e551560158068a88f511c238545398ee0d1c6535451a0ba12ba78ac68109a2403c78a86aea89f03142628108880b0dec21384049f6319f47d8544d89a24ede33e86ed281a1aaa565d30322f52b2628980c5098a4eda127cacb1592093c55d544b822a149423293bd05664372a24c0d7013a3b6aa23c79101ea2a3283fc6ef0cfa41faa22c1210a0116462c885b6a1d70c3414c84d121d5504606b8edb03ba405299bd33705aa5042a21c28d0b9702f475943d18b960f4296fd2df01d94b5e39292d6a8833f0c34e92b48e3b1c743b640a380b6028a2c7c5430b1e19c4355543f899a40daa1ec0d51f2150ee852810aa87312bc1d2810aa65719f499593b2a86f056c0ab82708a7f0484360831b059905be39e87451dd214fc0b74b7fa86e33ac0c48b7ea86f05740c78b7e8e071c0c0b852ef85e6033c977543598b631d40d48c32a86715cc2f75431a81a193a884c5210a2a4422a17c323013a1bac27d84ff083612ac0a553a58d020a5c26893a4a85b42e40f4916aa8574894436477ba17a126405c80590ef5406680c852e80ff3bb42e3807f034950a665c86211975509e16a89128e57162c2de872aa5f7119c10e4f3182364bea6fbcc8318e208c46194df58a461b6474b8f310a0137ce6f98df70c4237d28d9c5232365509606c87dca84708cc638530fa61e1402a10c17d01f23cea991c54326454b260ab815903f117de1f885f69fbb03547ee523b8a461b6491d4f318b9210241e84ea58b6e1a047984e619cc23a9472e86211cbd39867308e670c4e39aa6f6cd051bda363260cc18b030a339a3d8cc190f624b2268bc2431a2d507e1168e1aa83b5074113823d1a31507669082311c2d38f68e487b11c79444e1bd84270126444a31ac635281905ce01181731e4e058a0dec1bd2315506e15a821c8d9b03d47bf8f5709161b328a4c0332291506606d8274a60f1434983541785263f8237ec301069d114e37e84528ec31aec08982f90ec143ae37890eaa82b01ac08452478d760bdc10692472025504e99f8330a1931214864541185da0cba832c28d066911362269064a81f19f4814c6ef2051419e8338560a7c3033c9f0540d8f8a1af48e6540b8dde2b42a04c2d51e91501e1919014a80b132c82845178eca145c3968f7f20f3121483c540386264052a00c0e31d414f9618e93e4a7ff0c2c80a4ecd81b2018c76653fd850e3da27a3cf4720254fee7368d39035636ea808d0111cee1e829adc28d09764d6c197504f85e6487c80d4f4b84fe3d2c82753318bce1582916c5730d591e661aa879886534cc49168329192d4fe617f81a48e571cac0b753f78cfa1ba29fad3f517ca32cc11f8c96a7eb4fd45f1823917e14fd611b824519454fce24d82651a6d4fc61178233188d2a165438a85095d31869f68ca7053e0a9463053efa7ba31229f6c29f0546318a712c5951a6f1ad40be8053095d3476007800700d5305668e8e2527da090c1148c149a3b4fbc68e8d370466346268ec22b048a34729f7cbf717f608b45fe53ed9c4a304c1188c229c4b091c120822f1c494fae007800700cd4fa694c8045202a)) (q (ReplayFast.packedGroup 6 0x267486f8997098a118c0898f5f214e432c4d1899113360df48d94ac9933a437c98589968567267429284c5018a144c5649015022a45a484d82b305c9437e09f899f27221eb409f899f0e3e10f47f9893e9f530bc49b54fa1827e267c1468fa90cfa1bb47d092591f4623fa83fc6ed21fd3ea64d1813f133e0a3480d8991021a23fc178867920a210ac4cd8fa90c2202744cb8609085e2662828c0d10976083c9ad87a10f4a1d4c39282590456450280dc9a3027e267c25d901b11fe038c08a831d02964f94047899b0856083c3d6871f21be029a80dc13f133e0bcc92c479185e23fb41438ffe8ef31c54054446f9cee406a0aec42d227504fe3c98995027e424c4d0413f9e4e0c9c264861f087e4144287815d276623fc4d1907f2276266c09f84450eca1de438a8791066609f423788bb0fa70174054446f93323c9c95a899d0a1212d41af847108de02e433587d282bb143c76e89a12766268c0ae907fa0fe0bb44c9415d8c3e1324845850f1eca26449d989a327321bec4d08f7f2306266c09f815d11fd04fe4ca813f273e4b5a0aec09d2472411c878413f932a3fb473b899113264e7c96288bb019e04fc0ae52c586220a5c1048ddea3073dfc07a85fb085a460a83fc2e720fe268c92586fb132a0bcc17888ff1ee22642925c4c91ec90d4e14a835281e3033c25d8839106e19f49bf860f0c3626844cd8429041e1e9439280f1243f02f49258f97133940a64ca867d2052267c25d937f0c1e268430d899b08523fbc107413f9dc6487c09f85f9011e024c75e899aa4b312ec067917f21be03ca925c0b9017a26748e7c4c31de544be3d08ee3214e3d6c4c950db895a036c06b899111fe429c4c986c126fe427c86d50f19326404c4c84f279e4e502c4d18f27132e1e4c4ca912f0a1e48d484691cf0a1e40b487888fea39f501420e89a12276266a897d08d134244bc3c98994a25f44bca02850f246a10744cd8fb911fe44ee179813ca25f502c4d150f181ae3b6c17291690186423a201c0d71db504f62fd8403012604f2793cf27132d438604e92389e4f22ec87087931e4d43ae0f081df20f53c9e263850f246a3c9c4ca850f0a7210744cd90eb1322422c47f80cf012604fc9d98403134543ae287828706661d947bf93b3134617ec33c86d29e4f143c89789951e4e1bbc4d14f2785e20bcc4c8908b11fd1476793851ca1c342344d05043851a410a7e9c4bd1fa541c61bd92ee8f17024c213837b019e1e2c7f35017a32644ea7f5c67b25d1315662a818d185d3e4e049938b271e4d2a790c67f0b5a1aca32cc67f0cf6196487086569dd308149e54cd3990e3fac64b4cc3843a09d2647c57517cd317e00a801f01ce497a195c32b1fcd30c633e84cd27261aca5f5cc1916952f9e33e93f721e21b925eec67d281a472a58bc67d21d50186030901694e311a423184f90eb529b618f830d05351e6601680ca8eef00ec1b8477581ae3b6c92581048ee730cc3aac22918e11cf625d828981a20a22380c99105ee264a1b6c51106d91b7e1858fd6828f05240a384ad09fe456a365c20522b91ae622590c08cb710dc77045fd81264e8c96d45d585d23e4a2d5c4b724b115b6106875484c702f4a23415d9fce265a080c5730c5a17c2055c5d502ba098c8d281a70ada0b940558c3d025604cc5398a6f02020adc1b1410182ba098c2ea91a50202317c0968bd9044a30d22b6c15d04c617548d28701186515061f68fd089c715dc84b43d58b16061c5ee4263820202ac131947107a90f660758b2887ab326c0d380352276330c096823f17cd098e0558c31035a069c1314101815630c40d6815d0baa069c08091a504c71f44654410182ca098c6198c3d02021b2c61f4101806e29cc53783d9163651941ea8c2f0092441c0358101074212bc13392c487ab0d0c9f48209006e5194313841d14e629bc2b285a30b7a175427187b50a820e2c036806b020250941ea86950c9d15062c585a689c72e24021858b00e21cf43a2879b02ea065c2718eaf1889138e14e860f03be30ec0a4890b05ea0ba449043d98c4e15941cb80a117120f640ec8c2f07de078462243ef8b1216aca2f87b487b30624a3e43d58c7231221b1c0371e4241d2055c15d034e51e4055836304c705946198c410686098c1044363815651e40ae836318be31041ea835d17b2089461a82a70aea1984099916c87ab04b4a3c4363815651e41b0812d034e00d489d8cd3193e08fc5f54361834e059a131c6491891054614e821e815751e40ae81a701560e2c1ca8391025a05440b28a6f14e630cc58d8c3f068600ac104806d1a3a01ac92594650c760404046804900963b6c0ff942507c60fbc09586df04c6196c28041bd898a11e20a8c0ab072a51e40ae815117b22c5c0de8bde82a305740a880ab072a2c6c1c88c5f187e29cc537838b28f2069c1538225186a1984015813302560d841f18501056e087410c80111eaa01a21b0c02b011a41c400b8f551e550a9e11f8c4682a302ac1ca94790f3a0544a2d8151037a08fc5914151990606f459940aba8f205740558165186502aea3c816528f230c40ae81a7015630bc3bb947b03b22e24038856d0b7a075c0ed8c3b188a18842c4836107ae0f641ea8c3f20f605443b987450f36065c2fe8c4905da0be41a3864d123905460968bd9188a162461d8a6d14e2) (ReplayFast.packedGroup 6 0x40fc4004425884a225a3f6c425049622143f689930a4a32f414e8f8f08ca04547ea887d0a2a43727eaccbd01ae3b6c29292171f1e211c04788990d76134492f8673078e108c36787e10fc61d5c3c690a91d5132f614e8fa293270a747ea47ed85da0ba44c9867d1f1e1fdc65e87ec9fab1fdc7d1c4c90a4a119428781151eca1bbc86e4cbb850a0cb23f4c885084a204c12587e91f36205400a801b001a007c28f9217100a0ba4193829d0aae1544a05881d0c3a0c942fd8cba9f371bdc56844259f36109440c4fa184fe3e22214c2ed134510967d08425114a48940668f631dc61e84751835717062232212c2eb110a4044214842511413e8612587fc9f37092c7cd8f8f0ff93e6e292824b053a155c2ad88a50ffa1b1c90b884b20261f947d58f9b0a064ef27cdc885085614c27c7c0d7244910964428425083a446c43b4f7788aa446a200c4c90dee3f52125c88504960a742ab855b12123ddc35d82ed10321b1c08a93bd0a06143c28985152456225c44688811d4610841e387a12272448407a884b09160c7420080e321053dde12588a493471aec2fd86d09327226442780e31345092e12589091031092e33e80e9110a003400a8d4f0496225c4258993099a01a470c8877085601747adc45d16553ad61ab835b0a2a0fe270cc67d0dda3e8a125c2e9050e353c125889705aa3e226a7c4c90dde3d92125c24b111934a614883348497092c14e801f0ab619f42618993043e148c1ab832706b6119408a8cef0a26140434e86db270a212c394c20d05d23862125c5230cfa130c92f80cd132634a405c84c306ae0c9c7b28cef0cd64e1444b884b049612ec3944d2986ae486a68ec51f0a1e046c88049a38d02268a65ec4c9132530c61469336962f046c1924ac9a346353c112822f1a51268e28f84c924bd268625980bd01a20a0c88e499fa68646924cec301233e3dea4cdc681132526662898997825a48624c9c52501c6497a4c8c4f709e212ba49fc2df058d1436286853691ff17a493948bb8ec61d2a41ccf011f5920de1f687368ebf0344887472fa2fa3c32244c4d509111c0680987e10eae1bd617b867905651b7e04e845886cf03441b3453d851a136619990071fcd0d9e02e84bd050e0c2696b80f2827f0bc48c18ffe82473ad4768806681e314041f1907480f70d9c09f8995024622ec49f829100f6264480d830911fe033c93080f113250c2609f8995024622ec7d089a100f6264449f8291203612ec071811508820c84107814b0f5a016c04790fa827f01ec4c88123117620e418388ff019e04fc4c982df069a268422090ef1332141c8cd893e827f01ec4c88839106e04fc4d184d9132e0c2434482950de230c437244d980f6264409f89a30d120c1c47f8113024622ec06784bb222a268421d87a11dc643544cd86f121e504fe03d8991060e23fc08981231176033c25d88371ebe39dc84c86bb05f2141c28287210f421cbc4cc899d041e1d7c20e915521d23dda03dc4d9027e267c03d88ff024622ec141925889b301ec47f8123117604fc4cf810d13460bd417789931eb6265203dc07b06cf04fc4cf407b824622ec141824d107220dc25d8ac9132a0d9c03d89a30e02136436f8515133a266405e914280f70454564899506ce0b9c0a284ad20f609343788f9b0cca264c03d91a886cf2b244ca83670cf2268c18786f119790d9e09188bb050603445648995097620e441b83671342110410787a10ea60acc12c899304160c0416f8ff509b10d9e09188bb050603445648995022a12ec29e89a306ce083c3d087531efe0acc12c86cf1326082c35b830105be0b2a29ec30f0dea32f21b3c12311760a0c0688115097620e441b8fbb086e10ac4cb8999133614549a683670bf2264c369853d05652b2609188bb05062b244d1867905e241442208fa113412b26564812311760ba44c984bb107220dc7d0867d13423ebc74d87a50e4a487c8a04ac9824622ec7d089a11592264c16a844126b52b2609188bb064e0a0c81442b381a208347c7412395922644159813f133e3a8c58b89a30f423dfc809899302463ee447f4b178246501c47f4ac9824623fc80a8123063a23fa091c2b3027e267c75187a11dc6048c4c88fed214e268c4c98319225e265499c80931336186c239c67d2189048e159813f133e3a8c3d18ec9107220dc06d8ac90a422c5c4c9909b05260b7c17e84d124261a0475880b9018602fc13c804908e60084091866b1a3a13dca1c86b0a1370acc09f899f1d461eb43b789952542268c179939f06652c5e56480db056604fc4cf8ea30a0a044c7af89a3063e1a2430d86eb0d6e2c5c4ca82eb05aa4d6258bc13f133e0acc2828f5f134620e441b8b1695930acc09f899f1d461e842828839106e266c9c78ac913263d7c17589a3162e2652564c13f133e266c20385f905663a8c3d0938f085603d477192f31346428c17989a1132a0814a0b42b3827e267c4ce8463098a0acc47f8ac9133210dc3c787a11dc603d484d89932196266c9c78093078e4a6c1bc918f132a4ce417989912366268a865c13f133e0acc47f8ac913321e3c3d0899d21be265c26284632196268c7f6899101b61a0481b50cb827e267c56489990f1e1e847718507133a437c4cb84c508c6436c33e9036a13704fc4cf82b311fe2b244cc878f0f4203d477184370a0e)))) (q (q (q (ReplayFast.packedGroup 6 0x2eea125c301049622044c987a90ffa22142158507209a1e8407a84611096196c418424b90d20c041258993110a10ac45288810a0e14c43d087ad01ea1dbc230884b05e24dac41843ff914a1bfc28188a08497264c442842b0a4e0d5c1ac867d10c63e3c7d7845b114222043fe85f90976092c1ff862b10ee168c26683b8892313341df44618a4a22142158527001a00544cd8273242e1334047845700d22cac35787f524661fca1a6c1fd0aa2005416f834d02f90c061808461110a1244269c0931031124600a801b08c2027c442899314a6485c24887e909a6213c5299217085641f45d0840705e617ec42086f9138d134e24880150036118404f8a53242e2214215855102fa2e2c83e82fb05de094443682991721124600a801b08c2027c5298357172e13440068491244a497c39988990a5a203c5cd839500d62c52248c0150036118404f8a53242e007c0068805132603343f480150036027c52888850a32207433c87331132203c1bd84b909221e543c687a12386134c3d54733903a22142ab8551102a18749d744619f72264a180c7fd110a10ac4c98357003e12ec39983010a2a1fa49de86b708c2130c23c888f13363cac05c8861041e1e844198f7f10f2210c7be885e90c30b7c4ce48338f4a1c947e980d110951186399899309762214215887708c209cc047820f0f5a1c7c26d4461910a0dec4c987330a324e443f485150976007c419884b0f4a1c943d080d11fce2b24143846110c12b2606882870f2a19e4436483382420b7c3ad43018e6613344cd889913260d5c00685570ab6007c2a885490a2a1fa49de808b0c3a17c4564812d16a611e40b5821b16ce20cc576899f06023dec0e9917096cf1524006816b196231141148c9096a7264c9ba8ac895db15242ab85f10a4e1bfc66c80ab05820b148cf8c84959314549de87e90a4e0d5c2ad8549229a223c8bd86ff056e19c45f98c950466337a399c0150036027c442842b0a4e00343998069159211745cc8818959310ac56480930d5e2c52564c80f00ba2cac59a864d16411cce2ab89930fd2226428a811b002a006c04f8885001a0d6c232854901162064049873323da20cc28085f1173a02ac15c8b93035e05ac5c44a8d851a03b24c9c13110b12266228911a911f144490c48638cfa1bb484048138c86333a3f4c6c10a460d6c232811b21a51cce0678093085646749a346e986160d42202c75305650c1e24286ce849746548568a8c83e3023c76d413981c60522098c24b10d204c40f88139060e1fa4006801500d2221421586f5080907c618386f10cfa148c09884cd24be07c400f801526921ba418780e683e30c1c33e8523099a497c399835906ae04c400a800d00ce0efc2d18885027217e421588a107fe18aa09cc3070cfa04c43f4824b053a2214006855b003e005443187f70de204e4187915b27ee13fc0f8821f00ce211c2a88015105605f402d8b5316fa094c5b34733899a0d5c006835921ee16d4a3283be880b49c47ad41f1852a07c209cc6f10cfa148c8a888130fee033c089809302721ccc3e4878d11320a542028873099a448c359888f0b4610b431548998fee204c0678113108e317c17a84cd222621ca3cbc4b31d951bd63fe86af80ba21da281c8850aae154430f85fb0c3a116c7464481994e4fb464543078fd2225c00f829d0ab60874442824b026222941ab85570036005443486c70ffa12ec183850309ae14149de888d013e200490c82f9012647b490880b902523acc1108b92860f12ec215800d003e006c00a904d1f1a1e849218753060e1bd442542c99592468c113823117f104c62408299053a007c2ad82c9049a087c2688357001a155c2a48b830f2e0b8c0b586711b0a1b1c9ff81310d5e04a46b146af853a007c2ad824d043e1294357833b041a2bb23cbc48105921e5c14c829d003e156c126821f041a2264422ce1b108a345ca0e4899801a152478648459c3608e4a0e479786ae2e0c2ad85490ce104c617a82f7103904a61ad8465025204c23c4c6710d59120616487e9049622141ab88630856120440680d728561aec33c82f71706218425992288a5b134400680150d2e16d4035810a8903218c21582f520f90b26268824b110a006c00a82c91082485c4cd880d013e47b2164c299053a156c00f88990df20b247748cc30aa2005440f817d0fd2211c442800d003e006c00a809f100a120417c9271109d1206049842b177e2eb49c7818525b50b2644c86f905321fa4442800d003e006c00a82e7060a211c21582c9095a035c7c088051f26210a164c899060a1fa442382e7110a003400f801b002a489442786bb059201ac88d8451108a264c28383c70856146408980930f1214b4240879685930a64164489989a21fa414e888508ca0d6465e888f108e10b48d9899b1faa226440982e7027932f614c84d1053a2214006801f0036005465e8fd5138e10b47ff88051f6e035c8558149109e016404785fb27724b6a7ffd07d080e0be42fc884f1feb1bc49fb4fd58532156c00f8cc381b61a046614cbd85ce2214006801f0036005418289c7085a41f44c9c30b100921f611d8c869003003400f801b002a490a3f6c1df0dc91fa612584258f2621a2125c24b0ffa1fa4212851f242e212a3f4c4250fda1fa41258801281640fc4524801849a132428f8c5f0cfa) (ReplayFast.packedGroup 6 0x37664a082831165347e25d90189917364468581a91bd12ace6458e1d1a3e08f47184a9f848e376252cca59153e08cc5594aa19542296c1198ab49edf03149ed4e4d99be091c5f94c8b991634ac1188e4c9b1f06a46c740e78166039a7adcc0903ed3d160d48c5a9bdb37c47e58d149b2b0d641ad8413026133ce6f68d951a1e06b46794d959bda06bc6ca4f2980ee06926e9c07727f1302630881312409146628c9244980f374c6048c069ba74aac604cc09046e08946e94c09981208846024353860a0d4a78fc077157d3ba60558ca09bc342e408f4cc19982340a1eec35f07b9305e6f093b502d511e680b847897ff1a0480182789777305c5dd8bfe9d97036c759c68104f13a2e33092909c471aec08982f92062426270dd2af0a01378e6f18e1b180e08bc6e84e1b8476088c6024de39a0647045fa4c1f848e301a387c70f183e08f411f8bfe983f307c1238d2a9bc315142a3904b0349362e10c82170aaa005c0d24c0d83563032660cde31b15327e6688cc107223322343c11b0599185e30b868726fd315664f8c55189d327e6f08c9f02fe31026f0c183030e30da58ecb1b03062c726ebc44121fa3a6a6ddc441274e3a6a669d1a115a2032a62ecc8918ba34943df8d5898bb3174644ccd31bae32246dd8235047230d49968c929baf088c1138221044a32cc61c932d17c9334e64b8c8719a608ac1168be3265a328a6ddcc87191208dc5f04d858a9615743384d63858e3ca41664d599ab2325c61c823b17c935666ac8c3704822f8a6acc235046e2f62692cfcd1a4a090c11c8c369a4b328c11a8c4692ef110421b897698c330fc64e8223191931765fc93f51de200249414bf980724adc2a38f0c890312046308bf9054231723abce331a5a1d5c11e823b1ca21efc61047579c6634b41118e1e856719e439887570565347628884c308f134366f0818b1a19345e264853899cb035c0824cdba1fa43d2661c6c105a11ca613f8728997b188c63f4c8b8446089c6ac4c23985e30ec1298c348e5b044c175872d065d1dd6268877497fb0d146424899863622625c6cb2101422e32372c6eb0c721b920b1c56b031e058a5fccc6119112efe7298bbf1c4d2f4e0ab815903ed2efe1528dba977734ac1128d1e8e07162c2b5870296cf2d9c5a54a1386ca284a5d6d3a910912e6e004806a96cf2d9c6b94b998cde3efa5cbc28b1bb92e463ae876497170a5c7a24b67831e339a5a9c46925f52ce635d82ed065e3dac864876c962b0eac835436f88c61274249934506de00c41e04aed8c6246fa564c585006a07240b54ac78b061ac2558c6410bdd2a66018934494a70e2c0364a5183be106a3ccc0fb0f3100961ca8024941b00ac232846900e64c72505ca0b156206b454c4a0b835e06a45634495892612524d2c58d23be26769a085fe932715ec36a48e3887a110450648d788c649fa46ac9db0f411ec621c844114151b8625486e108251d1e3d8874723922fec11e8c22908b2114a0e8e1a908b507c42247478f62472411a823917f905ce2c68172832b16fc020874703291a163428f1e9133048486c488f811e052231dc63b22c9145e1798516910b12b49f94025804a4f0a43ec2eb2021217625e8fba884b12f4212465b8a0e196a0a3c30f028d1bf616f86fc8f2f141c3cb43f388d221720dbc1b707e504062e08100838b071498f407d89ea01f22e8c02f2505059e0df8166810302042e847d98a221f6241dc83b026121e696490ec823313cc08c486d885a428a431c4bb22852186188926a90bf10e492e475981a61d6242ec4a124a510ee25c843a90b312ec74f48558d163dba427c2f31349210e33f859523952106149834a90671cd4198848726bd208e98c833309ae1db47d5912c903b05e413c46698d8619a240cc5150a263c2240ac03706ee0fd48c390d0901f057c59d8d2503123392402c22f046635620a2c5250a0212840a247f58a8a1b5428047f38aaa151433847f191ae238c21c88d4800f3be47698545000e06922b7c56f23891ea66eb8d0f045e30323cacc8118fe188463e478d845e21f2399ccdd199e188c66c46cb9fca12b47d746af8c3650ba269ce891d1618847464425884e4242125c46521b904c61258819084a134c09888850d5e1ccc365885d0f1a41fc42a478d8dde147c90b87f10d02024c21690a10e2a029c02d88228d971ccc36588a48e67134c35788850e66228428f92171eee10043fe888120e221da399c15d11091abe357884a827b10b409e46cba81e134a357c13110b2134ca0784d3110a229435784d3114a19e417780d3110a0d5c2ab855b0aa2152468e8ad117061adc37b86711eea1874450827f0fc217ec3ab825924c608b466d46af8ffa0a1c09f878b11423ddc43b452d815631fa125c24b112e109429688a50dde0c8c995452d9f4613244cd88851f7214b442587fd027f0a1c09f452d8a1e3b744504425884a134e125889687ff388c03d434d85be1b2a180c18d1671092e1808131110a006c00a824b013e0ffc1a685f9110a101c40c434d8856206442c8503114a134c1a6886905e641f21a6c2050699140e33e86ed0dc5134e21582e720f91186101927c87ff1184442813110b20ffc33e842b103241f420382e725cd0ffe293888508560ffa230c52708b6005400d809f110a134c2a485570bde10ac5e990250402)) (q (ReplayFast.packedGroup 6 0x17d2217c04909a2508220fc41f085e10844f44e55892e12a48dc49b1847638d248dc9b112352dc672e8b71072a3952786c02f1e1904760369039099a012c1dc40dd81ba047258bc115162d43161ac835b21891c0e0218702a1cf12ac2d049f7801e44624f5c009042d1b8620986e10706439a20fc9eb083e27da8bdcff122f543ee005801d019525fe2bd922c92db25fc21e8ebf12d9395e0428f67216d256e21b895a9a0b22ec2ff4bb99a0a2d6c0c78dea8e731ce45ad47ed91763aba0b7c1ab02dd17762b290fb0b7a177239ccbb91bd115be1c5845e82df05bc39c856e8fbb011c3ee46dd8d2e1aa4a32902f22e1172633e87ed2165165e2e485970dba1872727c02b24d930666d18e39035634823d8c43f0f612fae60c8beb1ad13066727818118323482727cb3d02fe2da26dcd1b31c9e38dc0bf8d3096e734d40d58db896df2dcc72b839716dd2dce1c8839316e54706219843712d5397e8e18e6497f7304c68c822517f5304e111823b1825393e8e091b29b6736cc72f4db19b6234b40d58e4ea383061c0c18d2096cf47045b351c591ae19c28e1cd31035636d28e0d1c10306062459e4ba7974e06ac5d851c19a622dcc0c08d72a37f118c9c051b39ae6339c0c68d68a35306043344db39b6606ac69751a58356356a8d1c3950ad52ee60508bb8a33f19b47a0458f8a9e165c2c7519d9396245a8cac52528a13b6e82e8edaa30f41740a5421f858a199c10f517d8faa09da785c6810535013604f804d1e1515b6069856ca2f71684873517180d601b42689424809b013404f51338b2a1aa4899515b871611624cec5890b1a35ca1b9c38b06e501062c6899d00811f0e0ac83c3255d1ebe01594648bb317fc3e187af0bb105c600081708203069c08051438092450a8a8c267095d450e01591f491c710dc47141c18afe07048fd513b834e4a1a89cc1a70be544ce34b8d36a25f0e2c22b5043896e410a891c0d30cf24e1a890c60d0a0526c69668a0305f626c288fc1a70119437e0159298a14347e42d3420184020d424f1d0a113c60ba44e248cd919a017c45940b5816a14024e6c9cd1246017445649cda23a281c49dd0df11d124760d38208922324444e68a489223247449d82ed1221273617982f91399447617c82f3139d3cbe2b29466981b151c7974c018b9e1b1a4d1cbf5181a30023efc0ab17d9146635d85190fbe268a78ac0ab195d00e68c58ed30072040a5d2c15f1749210e4218f14903b151ca21468b8d16207288dc8e70bae236288bca050bae27ca88ac2fb26c9444e02e805b12b1443e1a48cb4867f0cfc1a08ddc9f9b080c7e64c4f989e060461b5101811e48e287fc05d00be22c241bc037106d3f763768fdc81fb03ec07e46019b2a18022e9c6c50ba538463408e1097fb0d0c5fe4eaf8c4a3aba538c4e714e122162508884a1f706249e2509b86b2426a168c6c105a1058e01181628a8300dc2a0407d89de01f22b6c2f50ad943ce04185f28a370e2c9f141418a3605021f7c18907dd2f763768bdc9fbb3654a1845cb896e172a7d8c6ed1f6104662538fdc81fb03f408c456b8ad647425bfc05916fd43c60ac942ca1df3c6c1e050ed878648149824f5b9e763d6a874d0df127919a61fe89a48c2719a430946af8d121aba84dc5490ab6426a7eac35906b63f5286fc90913cd2c8e02d8b22a1bb0a1c411c2ef1045436e261866f0b621aaa83ec19920f9436613f89069f6f033c7db50d5938640fc4f050d385de2722309c61326fd048e2318122a1a303d497150cf80b60a4407950cb9e7a28ca864c60d23993e1e7c3878ea0cf0f0c83350099ed60cbc24784852011431620a8130a15b16b432b50a99e0217c20cfc29727521a0426890030cd21ac42d885ad0c9218f42b0819f20953f3e14b80db1f9d11be179846e84eb0c4413a50a38cfe19ec47f490585e20bcc48250a185e20bb44d4509b98120d6c88b81309e7316d42668f38a1231a04a0c508385e23d3a7ddc2871f753d1e21e8a1c8243048418b913299773d1c65d42758d02036c14b93a504e942068b088dc873b16941ce45eda5a61daa2f2c5ed0bc941f6993927aa0e30a1c98891408dcb1a2436083150dc941ae3448321241d3786191905122d604c46f0505186461abc04e84ad02910b4618d812105a141366258c7d03122c82818c29702621344376867d0a4616d434f87c51f62119c8188216a09705a40e6503180220354867502984fe230a309c61b0262184a5c8c27f17213d2e1778f4a991f148c80793a9242e0c7c6479002884f017421380a6a04b033c931501f85e20d9a3c1c85f0f060f7a80ec1c719b1406e2198b2aa0330a3c88f5017a4d2116a808c4fb09fa0b2a803c6ad0cf619c22fec5fb0bf92e4617482d5041a2e441964ff79cee1e849ab8487090a3fda5c8cb910559400e14b868125d13ffe9cb912c8fc710ac33c82f1230645842fd87a10fc64e549ab4fe58bc24cc2563c579158d3f5620d81309f9b17ac3284fcb8cfa1baa7ddc2f109760cbc9fe84d5267d384606d82971c213ede1468fbc9f5f3df4143901c9f470a4402d8f9386623dac3b4848f090a407a4d1c2f913453e3e2658ce49e2705640ad8f129e2315642a58f109f1b149410d821726da199ca224f77843630520b4c03502d13dd60ad8155182938c60c18d689bb33764146827f115d) (ReplayFast.packedGroup 6 0x1b2c179871d11b10aa628780030f72131c29c83ab055204b490d42a98a1e3dc416982a9051a40a2154c9f705520cb24fbc2e705e23aac4df88c3019a227e25b91c89137011c0258ede8f731ee400a94548f7351544fb80050026011476d471d88720cc42fbc71d015114662168f52896b281c4e7891f207e26ca0a0c1130a31000e37780030f2612d42fb8141211609f444f82e116c512d63c980030dee281437781410f26143c001889b246a1e4c17085f704fa000c16987b9140e273c4f6891f096a234265dc113248d226e170889a97330a044d941418f261bdc00185f7028209f43dc85f3132a445c13e88d1025a4a520a0c08b0281226e44d8b98896b39dc71180cf00ba12f4390822501dd05063c980030dee28143c980030bee0b9413e8141113e3dc41bdd38511a1050600187930dde1324983850f1a2e10742fb827d028223448168a0713da247c4fc805d0bf90506983902d021603348619077140e27b44ff891f13f226cc48184b506f6024c33c81409733281c48f813d13f1227e26590aa8bef1e4c2fb889f025a3e3c7ed829a96c7281c48588d09647078c0f2907a958f4fc4649824718692896a148cb68bef227c3c986a5000617dc0e181c912c6283e5908c7d031e30ca4a7c8ef23c6253a2fbc89f0f261bdc352850f0006265468b85f7144a0a5c5074a258536143c68b85f7025a26542648105041205945129117107602240428867214928964b18e0916c6063c6874a0f8fce445c48f878b11a127465638ef88f1740b4222878a9217273c38089b2909f213c4e889b49137226c503489f913e31cc3c986f705c20822481c91f05f626ca44fc79318e6070c172489ba23a247a427c84f1216240a3e9c29116451ee609681028f67143c2228d168f0b0a3480545a9885a4d8a213c3191985000e001850f28161bdc2138f8f202a100c06180bf289616a439ac8a3217116a6a05850f202a512c7c780bf0186100c26590ab280a10742d4808f05ce09f4169832d0eca4f4433bd0b9013a220a2d4cf8f017e030c201889d2171109e00186f71d625014a0582d3038a109c49e89c905de09fc2d482e100f60cb43b287670efe0bbc20e93631e9628f426b84df088a0f7c51945a9a8163ac4237c9c904fe24f406982ef1e92279a213ceb105a6109c170807b09ba0f7623790d907ba0cc47f6876487bb0f74989878489bb0bc4179890688df5014237890705e20cb43b287671efe460c3bf8f7d125a135426e844507be24a2237c2f3065a1d943b3877f1fda0f76a02841d02ba26f42248445136e48fc4dd89bf0bae0f72213ceb1281624042d4842704fe11bc4d545a99226241c65d88fa884f0cbc3b28e771fda26aa0e2d40b1272292489189c680074154001842703890aa668b841d0551109e170807b0a1e0a3468b841d24ca0aa638e91010149071600190550b521bbc2878d17083a132433b8195147a48d49838a1f1466017459081c5165e175c12ac1c300f506560ca828704a9065616983350ed21dac392871b032a40b450f842703e23f9a0cac2d3066a1da4392876501ea1d743a989e7064e143c68b841d14661c340ca82559fb627220cac0d105d20834754825505521214245906d05124b8c7ab809103291c360d382e48cef143c16984290c5248d433b82870522454417683310ed61c6c3e9896e8cef143c2148629246a0cd43b4876b0e4a1c6c33b89d300ba3f9c05381f1819a07c233bc3350ed21c943b28f7f05da1aec8098f6b091e12140798fdb24e918a64ec86bb27fa3f6c4de4429827e10a43b2833105ce0bb431444299efe460c21482e70c5350044d545a98006415437b82d313ca1bbc524853d8d764ff47ed89c680071bbc82a80030b5214f449e828d05c201ec932876b0e361da439280cf0a1e3f9c50f8d17246a10749728a3c8a7b0b8403d86f70a1e0b4c68b841d0a7a0a34932876b0f9218a44968445246a17cc49489230bae017459746298bf649743148929015640b4491805d1fb20754598453d80f6033c179815d0e6a0cc426b84df0ece1dfc1ef853d0cee111491a8a0e8cef28948168a148b53415487490550006143c169828d066a13643b28ffb05da1aec8c18f6b125a123c91a85a889b30cd43b28ee31226033c179815d209e4d8426c89d90bf2023c75e92768b53136449140038a1e1bdc28f82d31136227c49c80cf0dde2924179890913ca046c170807b051a3edc8d9832f24c61384087811114821d943b38769090a19d433c86772012118c77190350e9e1c9407980b901764d847df8b99007e19ac34c869d21521c2438680030e161ee40a9824902c2057c3d985a90b76392282ac6f705a6239c37788e9028a0b8482a8f71118619e413f82f1065a1d9491c8f7f013a420282ac07b0d9617cc88d83270fcf082463f46cb915a239c169815d209e23742fc9054828b23a446582d3028a1b2c3f3876f05da0cb48efc28b116d1b2e809908b1185051623788ac80fb0454360831b0d96051403e907aa3a302e4805468382261a0a8e4c0bd20151e2e4fc878b13d9470e5908c79072a31f28d9c2f3051a02f47db84e1201145467ed89aa9d43143c750849b0a71416628790590a713dde00480331eed2dc65b78b7093d3150c4f4511984ca4542800c049201e13440be85431e42400436a842e883f107c4f849e98a9a))) (q (q (ReplayFast.packedGroup 6 0xb8c14a82990f260c34045878b0cca1c0432d830f0401199646188d90fe2459c283814711d219e480982f70cc91e2e4d5878b119507c60f889f68ccb45e43f084871f8d051e18786f1028e19947fa835103da18ec717430d8f260a6414a82dd061a271c49c8a4513ca239c17a917f0e790c3614c8793052a0b7413e8b65061a2e6a5b2c79305320a5416e827d16ca2e6e5cd808b182626ec4e189ab13922abc4834c13982624d44f0903f148d304e06887129737239446588ad1fee23a25b2c2e304031bc410047138976016c3898e9a93d7490476742179e7e453c10b472f93d61cba2b6c6bb0cf215b2159c2b3214d2c566df8e2c880b1c8417b867908092bbe9b6809f009a0044a30493f96ca359468a42dd852a0bfc16e8199231a24fc5da86c31d264532531c7b9138d196e4e4865b146527de28389f6922b245442c49f7886e48524cac21b108924463df8ef111520422480cc35044a30da463c5c10c3922a60088b9a910b338c297487993221baa19fc33f1c7d21b611e8bd8873b017c1ce4865887a4d5242fc693205d1e0e5fe8782909f469c64a48438c42380a3f3c67f20811ee602d8dd68f671a749ed47a9885626023c5c65b13ad1e0e8878c748e6b0bc47d7416f830205ba391c23518250cfe19d833e8e3b0a5c84846df8cf6467a366c4a711091b2e0018f8a8d8b157c84d468f8b5a40c232cc68f0cb11a0e7ea88788ce708f460f465d810a43ca314c99328c517f60018c748bab0b542ea4173830205ca2f6c09d026242e229ec6c521ad145e64b945304a23142214c2f308511096179842489b3134479092e90d5a19ec2d890ec88e31454125906e88df07740f9865288530cc4212c7650a2e3b8c7bf84d709aa48821f9c8c71d7623121eec321202904e61908138873302ac66c40038006492a1bdc6731ed50cb635d900886572fcca348cde8553017496e4277897a01742198398828b1a0406d829704ed050634080db052e0c444218278820f240442740ef850e0344174832a80071bbc0a280ef288203bca0284cb028a041c37d80030a3e0b4c15486f702820f741f98a07139e26cc65d891e82831bdc15480ef280a132c0a281070a1e1bec001851f00ca48d41da83a3065a281c4f989cf140a27fc4fc8141123d0cb60988403202a14f40f981dd2172152c2ac88650bde1e52154c00301de50140a28b15020e1bec17086f7055211244ca91170be627fc4f689f306be08246fe42a9820e1bec1708995028a1bdc88b85f301de501428780030a3e1164032820923162b7c0969075056e1ea20a2c6ef0df6041c37b814501de28140018a07280a111420e805906f503be37d80ef020e23420a2c6fb26061bec083800301de05147a1891e828b0aa445440ef8df6041c0a289f30dee2814074850f0006016421c86ef0992281c68b80ef13fe3b44196891f019e109491a905713da01a405c8fd311361c843408fed1365109648f8a0706f717f44fc432d8df6041c3778a070872143c001851f0f720cb491a83ab074613544fc88350bf61a3436691bf0f8e038c42f8b6305c22652077c1070df603a437b81450dde281c4f98a050a1e000c02c84b70a1202f4196891f019e03bc39087231dc603d4764886d08e227e491a89ec865b1bec0838a070a1e000c3dc923513f20cb44ca82e121162d8a196c3c70bf61e0a0a2c00301d20aa437b81070a1e1bec02c891f019e40b44f686ef0992281c68b9307065a1e2c4fc872106f610947f18681017205144ff432d820e1bec5028ee301ea21b43d989f8855340b43dc4195a4aa19748be41078dde041a0a2ced11e7a226c0344107832a0aa40a294050996041c001851f05a60cb422483f308dd0cb6169893d13ce1a0c51e42a98552000c0a28195280a1bdc083832d07bb1b7c201432d822a143c28f824b080650142658065074614f439a42a98116065437d82e4832b1bdc17081950df6041c15485f300f628cc2eb87e685531bdc0838a48838b04b47aa419585a6000c0838145280a10740ca87b3205a016449e8a3d012610a417783dd139106567a18145820e07140ca90e9028906560e281070a1e000c3dc9235028a065451e41c5820e143c001805905c223a4196807a820f0aa426c81c50a3e000c37d850f0d92132c083923507e60c9417281c3037200ac57743f38d023d5414b83f323cd071615486f709b20b4c17085ed038a01ea2f6c2a9020e000c287923507b9041e09686290552501400186f70bda11641d58b8307460ed403281310df61b2426c84cb0a3e3d5448083250d96041c85e86b1185a361428781188d9703e434a869d095e2c245a98a6304662baa314c12d0dee0aa4a0285ed08b20b841c58f2709b20b4c7aa81c48bdb17b437d930287e701241f994248b37166c0fd45ed85c20aa481686f709b2000c169807b038a0f7634080db1eaa0a5c0169388838b13741ee81c48a7b035c23480bf095e1a547ac44d98552100c047901505ce501420e800300b20b4c214c5ed06610aa637d86c90dee10a4154800300b20b4c0a2853d0d9218a414684d88c531aec17686ca8a7b244449c93e113c910a628780030f721b24846923505520b4c0a2853d085218a229ec53d13c91b2e1468f9285530b84287800300b201ec154832d9a2e107414685f724c90aa637b82a90006016416988e7115a) (ReplayFast.packedGroup 6 0x41920a1c505096e0a34802852e80370234006854902d6006a00fc08d06ae00342a4921d02d604b400dc5570a9217c403d93d9133e155c2a485f1107601ec006801f0036005455f87230fd21bfc7098df1025306bc68a408d828e006c0068143026215442a481290412192c2db84430119082686281e11b2904a600a801f028e006c0068209157e050c098852106ae155c2ad854905ca1b1c2af812906860d1c90e87888abf051c03d800d0aae15240b5899f040a17c2104c147001a15240b58143028e4f6428a82090e4615242ab85f105be103e4cf807a841304c41ab83591d6e18cc93c4143828e003400d808d0412051c03d800d003e006c00a8143157e14b20a1ca19023604c40a182df0236103c1ab851501f2007c2af8d1d0eb5157e09885210d361a3462f440f881e0b7c8ae440f841214540a3807b02621484006801f0036152400a8abf05ca092c095816b19e50b969d581308413051c2ab85490bea32ec2f840f98262148490b855b003e086c07c8cbb02621344983808b00f614542af8357170600342ab855b0a920b9408d87e902d619c42f885cb041204d420781d503be0b1a207ccf303ce103a104c13101f2022c2ab85491976148417285f11d6a110c2ad8357170619c4006816b0fd21344983855f242e154400a82df025a1bfc164827d0dba08240be806b127d172e07c808b0aae152465d835b08ca04c429082e50be2145408d85010fd21344983807b1faa172c16f82b90dfe0e622e5c5490ab60d5c5c186710236157c09a85cb03a6077416345cb8aae15242f8800d02d601ec67981e5081f21140988521242e09f414c80fb0dba1bfc49f42e5801a005400f80f901163c7c03d85570a9217c4207829902d608241728cf2881f04c407c808b0aae15242f88eb5088613440068015003e3c7c28a8521081e092c09390c6881f01ec2ab85490be204c400693ab05ca05ac4cf41f39a02344c1198bf4838737c46cd81ad1c2503e61ab8b830ab61524338855b0262148490b801f0436157c0f9801b001a02340a3835b0aae11942a885cb05a6000c0e482e1025604b40998f370386103c1648501244a09f436680f903ee0b9c36d86968dbb20ac4168803103e208c413469790d224fc4158f871051172e2ad81310a42485c00f821b09a211941ac85490b96343c07b92bf095e1a5473845cb8ab604c42909217003e086c00d800d002a4c5c60a455f801a007c2af85ed080507ce00d800d011a04c430d840f0c22148490b855b003e005410d81f3218a172c98b8697182a04c429083570d3a489c34f8ad101f24f52207c2e1081d1a5e26881310a420d5c232835901ee03ec25786950d2e2b449ea45cb8ab604c42909217003e086c308801b001a02342ab8549002a172c170819922c617bc0ef93170399172e098861b18ba103e0988521025604cc12541f38ab604c42909217003e086c30d861100360034046814706ae2e0c2ab854903c2103c0f981ed280a1bfc33885ef0b962acc0e48d0e8b9750140a384d10262148490b800d003e006c00a93170b96073418682e1020e39e22e5c1310a420d5c006846506b2172c36e83ba9a1f156c0988521242e007c10d800d0036005498b884499c70b742984cdf864a041c63b4cbb8262111c3088d948ebb0f2c78083f8855b0ba4106832f0eca1db43ae8fab055a14ba64ac4c3025a3bca60fc27f1045304e21282f3065d0a0e14188628f031e0474e4bf786221a2c7b94ba38966141429787ad0ede3ffc5cdd06106652d9614680bd22bd298e25985050a5e1e94392904294330a547f049f785d627ae069827f2811238e35d82d526f121b606d82931d65219616e8f5e855b135c26a82ac90bf3bac1f682aa875b1d943b680f51f56474a1d0c3a1075a12ba421d3fb108635540d68cfe908706a40d78dce8fe303148b447e78c42188c74447e1a7923852313c6271bfe38243118e0a8c4f1f8431386251c1d1f864218e00883f219420f47d1835a2e8a3d8c86d17c51e2e1188c368f070d243c1873d986606bc63f40c7898a031a23cc7d108f11c8e0ea81d31fa9031e06392f484433044391823704422fda398c43f1c0d06f62628f0723264a0c0de470189aa4452186c8e306191ba677393608867033c888430d8f6228642198a2a85c7021c968428985123de20a3c30d05c6051c62e46b38c4e37aa332c8451e7e1d1a32dd0070d65172e1ac83570771164626687e6880b291c86a8934861f217c2c8430d828e3c7216ec5070a0a28a2103c0bd1a3d08061208c32828f0b8c0a3820704021be437442b393c2270c523870111c9080610082dd04fa0a5414c8793061a0c3c15988ad126a241c49e84050e790ace2e588e51386291c95682b28b974c6c2e5805b097603cc3908ee32132429c4e445cba63623a446182f90cf2429c8b38fc8861f2784045878a861b49c40a34289818a44944f541f1a0e60a220a3c2e305ba0a5414c879303e20c340458989116e252c4aa870112ee051c4c7430d83e2080616e879305320a5413e8989116e252c4aa88fb01a2044c17a8fb5214e172c05c87311dc6261c39287a11fce3a644b78f3d12f107c6186808b0f260a6414a82e305ba07c44f088e5148a270c51687010872051c52341f1861a022c3c98299052a0b8c16e827d0f16199410089bb03e2298a100c27d05ba)) (q (ReplayFast.packedGroup 6 0x35c2928463098a3f0c5c18f59020a1dd434883a084a70bac19f420d81160b4c009855d02aa152c0ad867111160d5c164408b8aba05542a5815b0116094c42b820d102e24243fd80c50ce244da106c08b10ae094c05c82d5041a21245d6868105ee038c3fd933511460a34173832c841b0b540aa815702b609fc1068e271ace346470b86a51c42060c417425382aa056c19e82528117004c172832b15ea1adc9978817011601ec16d937906f5022e045887f0a0e10dc9bb837b86222122195c32b11450d5e13e8f88866f022c03d416b86ae004c42b811b02d6205c1bd83d911461094179832f051a09fc19b43d982b2056c213437b913a0b4c9978311183e21220b5c89d02b2056c18b82c7202a0b4c0b587fa86af0034009801d00160d5c44e835b0ff6100ca0393df011e19dc45187e310910d6e16a84bb051a0ab442482f701c60c7445193350d760bb41bd435985ce0ba41768359202a1ffa1acc2f7280e1faa1abc81712120bac3fd833f93d62eb219bcbad0ff50c86802935685a305640ad82d11145004e009889285ef1a240ab815b0642038c13d401380261bbc17b432b8d822bd217bc0130006502c8d082f684a705540ad832a8027004c129886686570cac60842f98026219a17bc55d0a960cda172c317265d094e172889304a6205c45182f71126000c17c828d02aa056c19980f9017230543d98c1085f30b9444982f704a6000c009815502b61fec56893a9067e215c08d82f8867f0a7416a83251c3e34b43ab82310d3a3942129c2531fb62122129c01d001604c4669833f0006143c3f883570d3a094c18b8c5c86af004c126800302aa056c14d8844867f007408a850f000650443ad42f99ef2361489b42f79126000c009815902b60b9c16382f710d6216c2ea82eb109a500440d42f782b2056c449800305ce0b1c009833f10a20bdc17c883f1fb6202a19fc15902b6000c17382c705e60bc417688091fb620f2172c2e511250cf69ed869d18290b960ac81550006073428780030aba152c17284cb097e0cde33890fb1ee90b962ac854b0a720b9429d432b82aa056c110c22117f50c0e09682c885cb0fc455841cd839a33cc03d425382b2056c163872910ad004e009825306760d1c0a3815902ae0b9478881f685cb004c1298345068e051c03d815902aa056c152ccc11b1204b411289a284a7004c1528253105e055c0a3807b02be056c0aa8c2284a7004c12982a5866e05540ad8293825a2eea129c849052a50da009c14700f605640ad8253058e0bf42ac81550a960a4c00982e5054a2efc68c81ab0e9a367a149c14700f605640aa82931bd90bf616c8856852705640aa814700f633cc2a585590df217c2129c14700f615640ac81550a960a4c67985f10df2051c03d825305b23c4c42b42938526051c03d855d02aa152c0ad8341067a094c42282d90ce2224c42b918f0dfa0c0c17e87fb102e228c0868848852715740aa854b02b60a4c19e88450ce20d048d04293828e01ec2ac815902aa152c67985f108a617d2129c14700f605640aa815b1a72389c6f68223067a0cfa009c32b02b2056c163814700f605540058157002620840af8d2d19ce094c41e943705261fbc033805b16790cae0ac815b058e051c03d81551a32057c41042a585ca051c03d82d902b2056c1638155054a1d5c1a48e5285cb051c03d82d902b205540ad8d9d19ee088c6d18349177d0b86041807a85070364346869d284a042a125cbb500f504c6287800322d103e63b487250eca3dfc771902320f23a7a075c08f01450236275917280d30b8403d401b888a501200ac2f11f41003600688970036050c098400d811a03e4006801500360b9403480eb114a21dc37692c0811b03e4006801500360b940348131011a111c43b86f51b2a3ad421e8740811b092c0758357011a130c40088811336487442580b90505023604680eb09760b7429787a50e4a006c172832b10de2d94514432b8496006c19586c510210cae07580f9001a005400d82e500d20d5c195805d06be2ca2195c01b10ee0b9609883571e710236125801b011a1b14406424b81d6023443484bb05e64d9c56287e50da217e46ca8fd5083a023c46a820e8287143c226401b803603ae07c87fc8037006c28793b30036143c098852101d60454870824a81d70234434801b01d603e428784c90a720d5c09892e1083a200437a814305e622920a1c13106b60d6459086e9164e023c52840eb81f2003400a8066803f02f4546401b9142006c045889701d612dc9ab87ad0e3e11040548897088203ac25b8505028617e444285a3003e0d5c02c805d213a21da0a1c8971faa023c3dc883081d7225c00d808b110212ec9ab87a50e4a007c046835710d2223490e828d0172216443188011336212a00fc08d10d2228407c800d002a133403484c30036007c438805d087e2cac045845e803f03e40068015099a01a400f866b0d361a849608b35194a21cc07587c0803f03e4261937501f2003400a84cd00d20d5c19586a7003e0a345f1401f803e11b41ec8c9a803f4af4651401b811a21a400d800305a6007c07c81310a4211941ac81430fee221c91580bd051a41c419a900b108e1da406686810e4a12bc07684cd00ba21ca0a1c01f01f2006c16982e50ff2050c44442e581f21ff400d820985a605ae74d87ad0ede) (ReplayFast.packedGroup 6 0x69c41c47758eea01ea42cc1a7267903c60d380f090af069ca354851834e3cca426c1a727d10d8e0d3836290973cc403d4847834e3e7a41fc1a7255d1b6e36d807a8033069c00c483d834e41a241dd27d00f520c60d392ba905b069c942482b834e4a22341c68300f520a60d391fc904f44c403d481fa3ee01ea40dc1a721c51fd60d391448de3069c882467b834e3bb20e5c1cb00f507260e4807a836b06d403d41b9837201ea0dfc1bf00f5071e0e3807a837706ec03d4087810e01ea0d9c1b300f506c60d8807a833b067403d419b833601ea2fac1a71df1178e2f1807a8407080c03d45eb8bd601ea2f9c1a70be906960d381a48bd317a403d45f1834e17c2041c08315a10e3e18b86c4871b0e3c1c680a888e319dc779433b8bda1f12182c2db1e9d0bfe188928e85330a6450240838532004c1858a050006147c26882ff138e0a5c3408eb11eaa0c1454094250ac21f8c041807700f617cc78a4305805a036c16a82db13ca01ec04185611d9a4e2217fd40b05de29247f6876526d6263214cc2990de2051c17f9213217a040c06c8013060a0b7c8c7811b229a1f8c275802b0be64a14167840f23fa4dec1ad43058026484c06c80d5094e0a64081802b0aa20c1423884eb052604d2182c2990206484c01590bd09a20464099814713a2356217fc2990de2051c06180c50cf60cec1a082ff060a3b4c0a38665185a1fd460693708feb051c03d840f15c2049c09784471dda1fd233dc67b025a0a6462e481185b2279233dc0130532051c03d82df069600e433d886d02ee38443f185f3133d19ee08d82df018602fc0a3829900720d2c00984d1212a4a340d087e30e820364766804b0b6e0b2c422868d132116de795821b0a8e153c33d85b706b50c2e49c90150616201649c8805101b501c37f480b805615423f1c0890fc5202606180bf0bd9201649c8803880604c404a809900261582144c0031f862e0c062828910be4f5a400c7890d611ffe53b8acf03522a6a3fec131020d1fe639e8c7518663cd47a247f79162017c46247f1825e4aca39ec73d18e91fbe0af8d268fd71a043398278801b00345fb4289801a0a22171c00d05c5025e00680968fd3003498644d9801a13620cac00d03291f96006917a8dc3003437047e3801a395a3eac00d23311f0e00687c28f9f00348ca47c5801a3b6a3e0c00d230d1ece00690668f63003485145e5801a17920cfc00d033d1e360068fe48f1300347e04411801a1042342c00d0d09196600686588eeb003447f4757801a2f9a3a6c00d17b91d06006943a8e5300347cb4723801a4172387c00d21e11bf600693328deb0034a2646ef801a4eda374c00d1f61046600681188dbb0034a064635801a18d236dc00d1e991b4600691568d8f00347ef4603801a180a1b6c00d06d91b1600691488d2f00348524677801a38a2339c00d0fa9047e006811e8c5300347eb45d5801a42da2e5c00d209115860068f668abf00343e7455d801a1f122adc00d1fe1155e0068fb28aa3003476743c3801a0f0a2a4c00d1da914ee00685608043003401045119912349489e8d58898b29ec780446d8a964c82232cb3719c2061467a445f835e117c5b6817f169d117e0c581811ad9114e2298d4d03523722229c1af035a33f2226c44d031a38c2226cce7030e3482223c1471ba511168f88d368887000c37f4199833201ea213cdd905020a2c14788be881f051c207442185b6258a1eccead04e63caa153c3d9084208ec15344219946091c61b43e187c21e3448043e197c22f8c1118bd887b31ec45f8437b8af6488a1adc4d10d6102d68c0835b028e02d4834812d186631cc339823b181d02d62e1854523020a4c1fa83e907ee0d6c0a38c0d05be04b48b68a7b052602d4164435b828e438c0a38c0d06b64dc41a38ab30e1e0b7c95b435b85260fd42888996816b14545a980b486b30d1414d433985ce051c03d8339067f31240d48c6e85270cfc0a3807b01560a4c0a383590a8a3be21acc2df1e6d08ce1198ca2800f051c003433f87c233640a382931df60cfa1abc555243a19c219fc34507c2328409683e1253e08fc5f642a5828e0b7c195429385be0a940968293028e440c1a383431de21c3a152c14700f60a941f0852c865b08fc6cc42a58526051c79b855528360024942429387c20cb419f82a5068e0a4a152c147054a01ea19fc14700f60d0c296432d867e0cb41a18a7b1e6e15140a386d506550cb60a3835703aa074c776800306590d5e0968de2867f051c19f812d15422964195433f867e0c0c1a2812d1bb620148d5433f86860d1c559432da4d2405c1688c6086573bb403b812b0266386a168c2f705a2108c2158a2a85ef10b421c844114410b4651b84371445094e3148f32841b02ac664401380260be20b5c11b07b1022e289846306c5004e04582d302d6004c129885705a21fec17b832b102e0cb41068bad04fe034c9c1832f1f7a12e43b6842509ae21d47d588a3261614c4360887f21921084441432d823605640ad82e705e6330c451432b85ee0b443fd901505ca0b9c10642f7825a022a168c28d0026094c42b808b05a605ac168881726d2212498a8c1311450b46129885701160b4c009815702b60b447dd88490626038c13dc68104f5094e00982530ff624241ad881684a7022c0748253102e0d64096820d05cb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x328c3c58c868887030c2b094250e81102e290840a887712bc23485ec87bf19848b6435584ba096c0fb432f955a29941238b10864f141448a430f91f6022c4b143059c9a31220d3cc3f191a08c466641758bd23d6c3ba414f8026022479e808501820cea088c55b26fd02b600188f901162582048cb891636028461f402784aa02ac0888343039e074c48e861f03a207540b2813302560c3c15c82b5060a0c9c1b181a7185e2f646228c35187a308c5c4814f015a16ec2c68355004e010c0ba873f0e861c143b180910bfd069e0b28255015607440888343061e0ad4182813302560ae41938501039e074c48e861f03aa057c0d3822f17b62fbc5c385bb0cd226945f483fb07c602020d3c15f0156073c0e9891d0c3e2e3c6488c4d0b7619a464681a727b90c3e0b2830f06562d4c193ca6f14aa08bc53e430f94e62a1c0af91dc82230954055816502210c165398a57045e29fa10ec0030dfe4fba104c2b510bd04460e7825501560a9c1f08661056a217c5a981d125221294195408b843a0824045811305d60c14169830f060a087410482d302220cbc045829d064e0c1410e890911863f0c336866f00263024386820905a61574376874d10da09f44dd85070e590cbe10e820901160bac18282d3137e3e2410e83050412022c4df85051ebe27242d588c302260bac00982d304fa1d34187c833138d087604581c512120872124c23f0fbd0876045829d064e1c34104811305d60b4c41988e720fe0cdc49d8aaf11b108260458909000623940e2847882a718f422140bb96a61344778821d01764ba2087c6430c7e403a045c10f038a022a087c3050876054c33e810f060a08249ce89bc8413101c8ff85f905ce11ca0a9c30505a6044621489c8821f0c144d5808b02221a24291907f063e323c0878b8a8223279c169860718260a2c4aa410f96a60a5c26880db1d623d543df92b701770d6c2a3830e81170c14104808b021e26fc16980bb02220a3460984bb021e01a452187710d121bb49ce8a41146a4d74932411191c2043e05d8ea30f5a1dbc3d58a63116d02ee0018a3f0006239416980cf051a227a045c20901760bcc30983df0116000c98a8a468177082430983df011602ec001808b11c902ee169828d065e1d9477193610ed21c943b3874f1f6e043c08880cf060a000c2619315112a224452380690a26409407c84850cea02e405d80f308fa00fc33587090e16054c15b82488c27022c23cc3050877000c4e143df81160c1400189c301160c9c0348513098611e40018013192a0f7c37f872925e50f7e0018c49056f057c4c4408b87be1b6c17382d3051a304c06784bb0876022c1908a4881170b4c1ef828d18260c1406786db05ce10ec4e486810986144c0098613117a487423e808b0b020adc1e1817910aa16b487348bd85a60a3406784bb23a1022e16983df051a304c06786db05ce10ec08d8069243a22f451e8521011522f6146806924ca10ac04983ac8c27130c2898013025a487423e85810cda302221dc523051a12ec00982d308e6046c289861723a223fa1efc513117a23a418288c3064e004c1ef88e711921db47d5843b11a6421434492f30e52184a464c7ab116d22f616991df18251eae169938c8adb3c042be85f287bf144c08d80690dda4c541ef42099196181c2b6820913c91e7e25d83208adb181c2b6879f05e6279a3cfc6db119515b683f856c8db70b4c25d80cf051a44a22b6c6ed060a0c9c00189a9117a266c53189a6860b0c9c169824d05de09fc18280690ada1eac4fb879f132e4da47c486db1191266e009867d1f2a1af42ae84c3053642d24cbc9f705a61eac182806904fe0bbc9c18f890972277417780d31f7a135c197876d1f5614c44e9930b086e275a3cfc9f70f560c14034827f01a60bbc1698fbd09ae0b4c7ff89e48db7130c33e80130dda1e7c86d866d0aba072c36d47ab84fe034c1779409060a01a4303c00313c115b6182806904fe000c16986070ada304c4f04607860a01a413f80d305de50244f343df8986004c291884721661e7c303855e860b0c9c3d5870d20560c9c16983df05de0c143b287ab1e96135c7ff938f0e1a19f449fd39d14751eae1ef82ef060a1d947719339011e1db47d582d31e96135c2128fff271e1eac51e8a49246e418c3c78a1091ff130c2af8ef287bf000c49f8a45064e23fc52388470e1a046c17782d3060a3d2c3b2876709ae137c77185a90efe0f7c99c8a39145a023c30d9108927f0c9c47f8003148e2406423937c91ff19e413f92ec86eb16041ba86d5074123567c0802b22e122fe25d8f608e9b183c3a648b1816e0082452c5cd034922862bf85f0913b084401048978afe04923dbd47107f115a62b483910b121eda1c7c38f0261223604188e6911729044738889818a3d520d3c1a728e9221e0d38f288657069c195481d834e305a092c1a7024911b60d3881c85c7069c2364253834e094a045c1a7011501ee171807a88f3069c23c4885a2c601ea01cc1a70071051e0a3807a9107069c4f44881834e423a43bc1a713a121ce0d3932290e3069c904486f834e30323e1c1a70f8521b67e6807a88c3118403d486ba0fa01ea3d8c7b100f517962f2807a90d3069c8544121824201ea0cfc19f00f5219e80e807a90c7412c03d485f834e362a03fc1a700fd216e0d38fac9073) (ReplayFast.packedGroup 6 0x171c1499181028e11b42f9857b182a051c14a86f0869f10dc4c44339828e0ce48c09435025604cc4c984c510a10ce6149833923020d141824339828e4604a1a4293828e44e4149833901420d3c905834a869f0d1c19cc33921f23cd219cd18105260ce41a74293852604ac09681330f6e264c428857b06ae3c0484b84a521ed1ede8c086fb825a0a9a312d13b0f6d145e0bd85a08603064418045118c4a365c6f781a91a210d1e0508347081e051a15ec2bf057a3c8a207c99b18e90d1e1a3834506931be405a4347814214b40a3434193ee32b2186c643133d09465478a6f035e2a02050c147040a103c37d893b03aa074c0818eff0141040e20e82d11db20c32050c205014209444e3810306920d0449d807701121faa128c147068e0d244b68a0b0206081420786fb014214444bb83410a2e06bc61d8251185d25b649d8205081e1bec050851102060d240a385c710b625b249dc205081e1bec050851102060d041a48347028e02ac4bb896d14b224ec426810103fd24ee5f588cd189e062c49d496d94aa051a288ca4512da1972050c6fb081e10740a38a230c4602ac288815903aa074c050842d08822cc451c802b0ee1288e37d840f020608141a48147144610b4220843f145625ac75f897c9457051c1a48103081e10741a38977149a28ac34c8d2514b3206c0a34a4d82060d240a38a4d14ab206c62a4a2b98aa51c40e083bc9447197489c89779942315c5118a2b02fe20a4621465d92ee291421c8974881f051c207881b081e0d241a3865d081e08140a38a5514af171c2f84a55881e08141a38147146e29461f89138949b08140a388731f0528de6328cab035230fa207c827081d288e5118ca09457328462b8185165d288e62b818719a114460ea81d3173d103e081834106920d1c20780770a22356401987ea943330fc66481af1955284641f85009123128424e84691121282e61b8ca1035e325a49dcc2f030a2c6a3ecc91525191f4649d8db088cb2ea45d381af0fa1117e3ef8beb08be1f642328185035a33b2418cdb3106206b40d78cfa9063370c0d48d48881f0d1c20747d9966e06b45a047d18fa22ea2081c3470206073c0a38827133d040e1a49181068e35640a381cf020608141a08349068e00cc0938873227231741639095042602c43ec80ca82070d240818ecd02ae08141a387e3251519762bd8d2482070d241a381471c9e040c4188157040a19742b081770a2127de63381a9230231024f4c2cb0a6527466e68e6b0352354a4d4d139133d269e3628130934b0744421445388a6397a00bc0170012447a4cdc52d18b606a48c08c32932f51dc2fa80091e4924ee49d81ad035234fa49dccf9035e36f2498c3f722992456015803302050f7e2bd83f507bd1fe64cf87f90c860cfe19f8cb4919b2c7c0d48b1a919319cc806802090bf0bc419987650eda3dfc7d585931ef91f2e65a8cd9035e3122370c66f1f851b4e1798fed0eca4daa367c08123120732285c2871fdd12c60e987ca891f04d4019882c890f432427d86ed0c1a3f742098e550dc1048e0cc885e80c303a402c829106661d943b4876d1efe1c947d580ed00c2121c24780d10d9e135429784b1017a28fc28989351386130c3408525024512c614883330ed21c9402c80ed017203a425884c70da602f428546d385220ccc3b28f7f0ed2016439280ed0172018424786d301d2458405e88c8896303a4036406180b20a4407680b901d203cc03084b1090a12dc36786bb119a2454036850b8a16424c09889308a17142c1558ed107561f5c37b929920b224e248ac4bb096e03a450d8a3f224a2784449893502360c5c9f592990f8123fe4389038919b121436984bb096e03a48b088c9147212ec25b80e900da23341d58f19147d233603685f921be3b62464c5f900da2324287813100da24cc49693c125323b62464c3ab08920aac51a44e1819e0bcc1998f6d0eca1da42708f7f0e4a515c36745698c4a15a23f5d4370fd52006009880086570cac0dc43578a8a0d5a1cec43f073922f601a8f76885f0a5c21742ff81ca0bfa129c2530395209e77f8146903b051c41347bf8cce1efa39fc1570e7d06ce40e81b290a321440e5421386224cbc1e182cb0a7a084c29d47d582b6198429d468f80261a3a370c6e10fa9196634686588c9f15fc2bc864e91530bb435d828d017a0b54804489f819e0bcc14883331eda1d943b484e11efe1c943678485219d03e6179829101f20cca387c70f0f89123624690d0913b02e4098489583062d32448c057004121b608d8d6290bf0c44a1b82ff113a0b1a42ac2db109f444c46647df98321f7c67a81af1b551f7e0d481ad1a4d1efe1628c008f572a6c56781af15bd06ae5058a7715fa06ac552478b971a31ea3b8ced9115218023b3cc7b18fe0f5c63c476380be406a3a7ce01035e342a3a1c5730be51d060a389628b7f16fc03881968e7f01cc02780208e53293452585008e172b6c56e8500855b0b5415647098d020d6a1e8c40907a10ae615c883e8447088c3848c47044708f41118c928e13089c61a47059c8207446d346e395d62bc41118aa68db74cb42e881088ceb3cac89e943c8cd7213c65246138ab61b8a303c5570dd508be26880ca83e707cc1178c050462303a117c22f153d16ae563920d17e116362688f588abb34340c78d0288f3)) (q (ReplayFast.packedGroup 6 0x2d9c5b784c48fb330ec0d78e7d1afa2f3c5bd91a91ce906260c48ce08ee31dc40b681af170a2f5c6c38e9123463a120b6ce6d1cd2396c6bc816d16ed1dc66a88d4519e22d140b68d548e9b055c8f986c68e070b6c9a94671979a39a43818d788cd319a46ae818116a919a60c78183168d19963328d7b03022de2332c18f1129180e47f83f50239174e0c78183169d0cc6013884304050c1e16b884e856f174c69e428183a2074c0a441a3831230ba084c281040a068c14d82030bea0424013830705b60adc0af8f9b282223ec10182db066a1d943b68fab12963fb4771820305b63d2c17790a709ae4d8c298897d131644844a94307840a080c1988203004e17d4140820503460a6c15b9411060e191432693531366247c8158a0705f6269461d45d399d2062459f4307850208140d1829b040617d41018027056e504410293531366247c8158a0705f634ec0e88a36856f34bc3268d38850308140d1829b040617d4013861f083a0a0415b94111f361994183815f1a72182431c86430c9234d46998d310b76159448d8589085610f485085fe860f08144b0842b087a0c1c4ae8ec512b10ade1408027196a081410180270bea068c14d8281083a042415b941100261994334811b066a1db47d58ea3085610dc31c86430d3a3f0c51485d30a2a19c44e0892b0792180a338c2030c12057c4c34669820e0c9465346658026199215bc203004e17d420e82810346004c102829b28223e6c15b86658c1e4df428186f51fba1af437693c71ede4dc215bc203056e24dc4c589c505de057c30442b78406241415b8609804e080c1028d391a5a18e4321864903a207741928d351a6233dc232829d08bf3abc45d85be850308140d1829b0353080c16d82051f36280421b843d085627cc4f68ec513f1068e10185f50212009c10281a302c20b6c210815f1a561bdc3218a010fbe10dc21581d313e6418c4fc4161804e080c690815f02c206a43ef86431c7d06a6013861f03aa074c0e78e3b177a35a4021866928ce16ec71b863f1c71068e10185f5004e08140d5864d1c7e081410180270bea06ac32d86d50c9a192c0d481cf00260b6c9a9842103462a5c407878911a906ae71a8d2302be10820d4c7df0c8a38d469181a91b4d04260138203040a09f425285f5021207440eb81dd03be06ac418864d108506ae2fa880b09b21194213801304fa10741fe82810356182420b8ffd10e242c491f874724460882140c27d0516117c140802b0ee226ba26ccb7313a106ae4ae827f128d04261028203084e13442fa80270fb2042426c842704fa02240d58127018a19c226cc10903aa1f64102842709a2080c2fa801304fa129401386650ba6136432488008ce344f433885550cbe27a20d5c7470442488c7958f3d002202cca0a410984fa12941028203004e1f642fa88430c9218e43e88013084e1d342689411020e174c08d82c70d0e1e244008d63212a1f5427880b3035604223ecc01304fa0814213874d040617d425280270fb21f4400b941110da041a3ecc27d040a1f64213480b85b62e6421041ab83561f742c892488cb7192c32686ac894b004c31f864304060814213897f09a2472c457865b095a12942e185e10b8a235ca278871101522be21387892395211e17882ef11f9136e20f84da8ed70c5c8c64529886e02a438d87a70f1d136e036884f1655081e282820681df000c500402782ca08140778203004e258a244c1c513650fce3558f0b0d590cc60af8962860f256c4b040ef82ca080c077802782be04b40138c430c8631220a7c0bd203103be001898901de07741839015040a03bc0ec81dd060e0cc404e808f04064f349328f85029d0cc613e842701c63aca0a7d3911d46053c10784bb116d053e215897312d2053c4bd430781de07740ec808f01160b4c1018489279a23cc18388a7097641943b5876d0e363eac26d820f11e210ac75f88f4860f022c16983f30f5a1dbc841926511d609f476540ef81160b4c077830720f60cc445383f30f5a1dbc84181c511d50fce3c78ea3272223cc47b930b11e10cc6077907b01160b4c25d90650eda3eac3c7820f11e610ac83188f4860f022c24480ef040a080c08a814b095a263c30788470dd503be16981df066214a4191831d1d820fcc183894d01de10ac4b88ffd130514a604584898406081448088fc87e70c8c20188b88663077c102808b05a61b24183841d087a10ac21b88fb08060c7418b8427066212ec2948b3907e50cc617382d306621db47d58ea30ed21c943b28f7f0026217ca09848908060c744578949128a45544a1430785ce0b4c4b683310eca1db47bf8fab0a62083c26a830692db0b9c04582d311fa100c9ad88b892a346946ba46e780ee07443738eb9107d1fde5ea8bc7035a2eca110c22118211ede3db87f68b9b1734468493b93da1fae16a89d28b9b0b5446545c18b9a17040e647b7a1fe2542378c05b12dd017e02f88b6898b23c40498968892713e43ee855088db11b4231803d28e20cda23cc2e1004111b624e849308f211b40b381bf28da0efa23cc46308d200d40658155093a124c77f93cf05c2018c2b0446da6de11b40e48f0514ba2b3c1228ae488db4bdca114339814232d214ac74701622112111c22308f10a4e1498147040a44e2149c293025a00cc0a3882d081d0a4e19c8f3505be) (ReplayFast.packedGroup 6 0x65627a84f708360b3c0ef81070dc5043e48a8161017e004c28780030fc600841708edd227201dc2658003021e267a0bcc91502c2004c2878edd0996000c28f84a1095a036422187e305c201dc43b89a882c3004c2878003026a3e4406c85508247132c28780030a3e03ec0158493026903f600883851e36116205dc695093102467aa80bf052e1a0475880db0122143c76e80030a3e03f417081230176065207eceb11eaa1a0407e850f00063b74247913928da044648e81cc821f21dca36849882131d3c6f440e18a26001406480748123036c14b80c31f21023604b9281004101f6099808700fa1c3203ac135230a1542004d1ef00cd00060048000804b025c300401986324a9a000c0750c92006426886ed00021a0414b86b10406190c01380250fbe4ea406d84530c9a20c431c82050c3e06a426c8589011a07640eb817902ee11943e8871d07fa1984a088ee501220a74343800d09f626442b1841707120e2c2d387b50e8a1e6c2df85ff0b7636da048c9111ffa46744e5828b11e90236101802700ea18e432180250032193441881a909b2192426886ed00021a0414b86b101b6051413c8db903ba0c44232891107fa3ff44c04075811a01d40878018811b01d43198019021200042a5857b0de901d619880258032384410181d500021bb43734019804e080c03a87cb004e01d41029093196a080c31f86330c8a00640e98f35011a0094416811b006e123c1de84e9082e0b6c26d4025803202340e7863f00ea0f4c1fa8cc519aa2cd40128c58811b191431f860304050066319808d004e080c00c9107109a07fc18887f8803300641fa86450c7e009c03a8cb5040623341de80e08033080c013909300ea18fc3228091196a006443888ff119a03841de836f102a00dc2518551103215b2070c203040a2152048ca37068232d42f3857d11fe23341de8397264a057a046c02700ea081465a82030212000430793290dce267c31f86450bce15f447f88cd077a0c1c3db407582c2024401b8203004e190c046807500b205640e881d3039e01dc94688910a2a0444548800106c619cc41f82c504f5024603a808d00b21924321864d004e080c30f80e102c205640e881d3039e01dc94690630f8202420b0c203004e0c32070c03301c1057e4b5843712cd038610180270c8601d409a84e9133e074c0e78203004e18e432686430c92023402c861f082e0244845907b06460002048c3bd1432024407084c51725038607081af193d01d603a84ff011a016432486430c9a18e40138203040a187c08d8115024e267c0ac81d103a6073c44385450b720424980815f139a1f64653415f877a00dc88f85d50ce64942046c203004e190c376800104a22a44046903900da011c0af86810741057e324864d0239044632180270406267c12881d10a4619243218639004e080c09a882b0d820b2c08886e506c644f42c340e1835e2e7462b856b19a1023658d8b25035e2cba000c00104060814004808d02be05843248197039e0a04070829b084e108481c880e832f190c0138203040a0a6c21387de82c30234084820502c20a6c4bf416182c2057c04680090002009c10182050536109c16d87df26a607442584161811a00240008161094214940848543093612b469b80e10a96009c101861f108640e403b81d30e4600dc2d8877082c312b424d91b90211057e0468009004e080c102829b084e38fc326816103550236a08800080e3134442c946d0209000600080099dfe080a000c0010212151c2a1802704060024319857b0bce21c40be88bd105a22040ff4009821201c42c08575001200040138203040a187c14d869d032e057c210808d160240044268670832f34e416d8a07123e26cc17d8c3a82db240c503408d8842210c0e7816c80e3009c101899f02121514101853300e200dc4168515023604242a38027255204d2038c5b10b0d00260848547004e002400bc29513290026013820300121934421864d039e074c0848575004e080c102861f002e202c210934f0fdd005e6dc86711a71002608485810002152c2a280270406081400b808d00e214cc0cb8043002200242ea4197a27a049c16540718fa21a1c0834017802e010c0198127105a425408387d080873cac110400185ce074442784a5040a0c9414e81df03ba04242b180270406187c2bf864d0c921134a38800100e2010c71b8e3b1b4638d422f8bbc80e336ac7258e491782117c7224043835a36a43828baf1b5a36942c485bb07fa0f5c2ec4001840a080c013810903a207740ef884f094a15fc22694710c921934192829d03ae158c30f880b0b0600046ad8db51762010c0c38f2e8003160c2de80011cba1fdc733899d0b7e0ff468240018b7a01c45d58bc517962f0c0c383d728ce00042b4407187aa01c46b88d770fda065a2c1cd7517920f54732444d840a080c01381d1109e12943ef880b05ce074442784a50406009c08481dd03be15fc32688310c92114c23281d70ac6187c304844d10d915fe2bf864b0d5a160c421457f8c9e210a252c109004e080c321857f094a36ba427c205053604242a380270406213c321857b0afe179c00b92a2909f080c77f81dd03ae074417381090ac6009c101861f08ca213c22988430c9a20c40d4860902be21b66368950909f192442141118632046c29e8110898b))) (q (q (ReplayFast.packedGroup 6 0x5400186ff021602d404381c9141e002431b811c811723ec04588b312be031c07740c3825a04cc77f82a707c2030c53d83df04a503be05e808b064e03ba088cb2d0f0e18842e98c428217025c12a407189763f12032c065002a0454844835880cb422c0388065140e005403288d102160714485410b800628044d989a113fd0196085807100ca005405a811111d2000c52389c902c2268452141618006291c0d989e700d2034425d82d324ca21743b69071143e3eac05c8e99219504460b08110838b004c18b862882c3000c0b082b313860bc400083171bbd05861698fbb02c2480c4df416185a63eec00984c302c20b9c3144161a6b63e1c215843d137626f450989b682230454009800305a6239446182f102c23da44718f890eda135446588e11f5614c4215843711ba0db446c410b802a422c21341058f1e2362063c8d1051e258a03ec3e50ad901c6376806580061bfc0098de1011201f200ac10b0116000c0388065002a201449a84b30116000c49a82d3018e0c8200ac07100ca1bb40e2808b127a022c00182d3126a00544834065820a3ee4032410580062032038c00300e21bfca03808b00e2201400182d3126624d45c180c706424ec425c850712460d9449440c781160882038c4d101161bb40388933127a118c7e1851317061a743468105120e036c75880c70222088614588fa8223022c0018935022240dc1d083ab125a10ac57941118116000c49a873712464e443d6876f24ca0cda082c08b000624d4169827f05e205847c3876d12523eac9859391124501c680a80d7021e4f7c4df806504fe01a415782b1015601c4650864318e501c634e8071012e37da032c40301ae405429284d1002602d4001870d039602542378099013a15842c6810515961a5422b811100ca10ea102ca29086e054a085c0031402042c48f8205140e08844f68489221a054c4ff8437261627ca110ca070006280421e8153091108160018a01021619f4096891f1eaa26cc10289ff1f862e0c34e867515920f82102c50521ca273c360939d213e27e2085c1c5021e27fc2018003140226cca038a070cf20274085842b13f1080e5b58b59167506ce25d82ac835f0a5c38441ab8d2e04120d4cc8704662f8a0d2c2b5036506861248cd6832f253c0458179a3b623b20b0c2d31e9d054e9bb84d70e0102d634c86a502a602d40e4830282a71a641b0812d016a1a941644101823614543d940b58d3204041a282df16a602d40d9812d032e0caa05ac101016a02841a281470d320d840b041018d4a04040968699054d04060e481530d4a1a4c35186990e1a0ad41578473020205e443b816082f3054c37692fd0e19054e001817902a61a6400181a1056a01a437f86a50b6217d40b041a18d321a9437d870d0391065e0cb8af7156a08ec5334197832e08f41238a5e832f296c11f8aa2832b003c0088c1d034905e632486fe82c304b4660832d134502d61a2863d0169048e045935b114d044620683a308ad043e06282e482174054173850509663ee48bc89ce81fb0b6c50240f180260084795868105fd030e38682b50a59025e000891c812302446a0822d1a35024612182291c55020e5818b070c422c1202ac15502b2073201cd2eb0a0100d633282b68037006c14b88032816015419281070026143c76e94050006020c04880d90072154401a808714a21f42048c00315a2006c34e80550a1e0a5c10b88032816041c19280830122004c34a81231dba5014265851f020a042c25780c305c20cdc07e85ca81232be4575822d1611020e00d82971006502c02a8325020e004c56886950246143c76e94050996000c28f8f3500ee020c043833703621a5c2e580fd15a612ba041ceff123a341a02ac8030036004c568869502460a5ca0284cb0a1e147c08d80550d96030c05f8083012206640d081e30582224407840918036046c36580f701860154287800315a21a5414b80131dba5014265851f02160b8419b85610122025a085c07114a2044202ad40b0996006c14b8ad10d2a200c08d86cb017e143c00180c3010603dc0098edd0a3e015204bc0fd059e4db425740918036502c14b8b170d9603dc568869d0d2a1a942878edd280a132c001899105820244170808500e2247489c81cc812302fc06180130ac23c6c1c380fd106e0f0c9b783f10b0d020e00980030a3e01cc04b8aef009a13dc9004055a12a06842b0805509ee4db477e4055895e0e1402a83871dae07fc0fe891d036100e636580f7017e030c009850f1dba000c3f1802105c201dc03891390fa1006e0cb89630026065c0ca84cb02f2042c087804900c624540b080bf0a1e3b740418289280a107428f801b066e02442db89b3049e1f744f989ed13fe16943bd401b8026065c0ca891502c202fc087800f0676132c0bc810b008a21c401c801b123e27e40498ba4832f065408794050006065c438803907e21cf20cbc003032a0ca448a8161017e004c087800f0676132c0bc810b00c60164093940b0a1e3b745689405083a147c19b80910b6e0c9491e82cf23de13dc2fc8283032e0a2c47d898f206a1de20cbcca31ba208b46ee4195a80a004c087800f099605e40858063106e24540b080bf0676011402581270a1e3b74568940b0006147c48e81c7036206fc19b809108b216dc0ca87dd05061ef434985870f11) (ReplayFast.packedGroup 6 0xace00182c68563000c6c642af80062da2152c0031c650a3e0018e628513000c7344285800638fa141c0031be10a060018e5284ab000c0a3825504f60a040048df08503000c12a8147067209ee16c89e084ab00240018cb50502000c149814704aa3cd4207425585b23cd413d842b088210f41f489d913a609544084281904e000c3e5814684f7000c8c083f1146d09e647d805b115909c60018ddc84bf11047a342558c661ae2129c003067d094614882851181093e001868682f3253c4ab81788493000c655423fa56e08f600191368477000c2074237800632d2119c0030fc5047e8b581570e7e047a116c387095e014c2d04171800605c469182371a5d05c600182411361051638e81d70289037606e81dd22d5022e2c5873b0e0e05c4819407f800637b42e38743000617ac6f68ae915ce01fc00ac015011501fe001881b1ce201fc9ed42298f52262209ac0030269089e2b092568393183c0e441638a3a058a112c1170041088634084ae843b0d840da42198aea1f52104c003195d080e001844706a102d60018dec80ff000c03f87f5016a44e441e8a9d0ffe0fa42e187f083eb000c23387ff02b2171c29d407f800601fc3fa80b51bd901fe00187f5016a2a743ff820300fe07d2101c5c30b8a1fc20fac0030fea02d43ff8a9d0af617cc1f487f10cbe004c29d407f8c82154c4418659010a01fa05ac1590b8e15ec0b085f307e20fa41fb80b500ee221c093865900fe29ec363407f8a9e01fc33b9370816b02d430590ac816b01dc3e180b480ff05ec03f41cb8c6242ec22b415fa382057c21e89748387000c37f8dec8373000c6564195800650d20b2c6f90dda12d437b86ed080a1be4376810702ca24f44f389eb139105960b2891311c6241a0b2c6f90dda06e40ca8164837312cc2828f5f221626aa0cac003064a041c0ca8c13051a09fc46189ab018a1d841128c20832b0c9408382d5135609fc08687590b9a08ac7e180c50d3a306a0b2c9bf207e2772096c003038504ae00187ca8247000408ec0030e79042e001801306c21d1c14a810b0d261a8c3248ae1039a1eac08e800300ee049c09784430eb5047600185ad0b6201dc3e183610e8e00cc0098295004216d442281950586235c67783e709c5042e001836102163d0436f8681002d042e00183610e8e00cc14a810b2006032a085c00306c21d1c0198003052a1d1c00b8feb019501f626180ca80d31574101400780024562001c003025a0472001c00304aa042a001c70d025a000c5f9812300d21e7403e81230fe602e408d8003000e0dec9b8899310a229ac32f8f22824702e4001800723020c1203ec0b900d2000c289807d08fe51c4182407d8172048c16f806910ae487428984630236000c0038a9500f9001e00380688247000c034879d27dd001e0018007073104760a3800700060e648c08bfd2379042e0018c84804f072c70640078372001c0b2812d023a009c0858003000e0ac40ea8eb902460ad410e4123a52e0472085c007023a0d0c15a879d0215001e386811d000e0d0c091820902150476095811d02ca1c3208ec12d0f3a04ac08e870c83e70f8c1e8411d856a0472095c00300ee0ae416f812d025619ec79b85450aaa0d4c2fa820903e629ac8e241f39e6e15142fa812d03e505960b282b5025a16aa0e8c4a30b32157a0e5ce130c4238520e4c0010ca907166148c2b0c42309a0d6c54b0ab217bc02a41a986124eec19941a58f26006a0d0c68104bd065e170867700e905862bd8a568267434c49e41238d02000c0e781d104e23a2c5ff411d80064fba085c0030cd503be468891f136628040868a06818f22cc477896512c204344a040c38cf6284205aca7b14f21fc2056cadf15b6188457140ab9b2206b46f440a18d6637a2036c22d190500260508003028e0d1c00480ab104e1cf2004c3470142051c00180090fea01b439e40098142000c0568009230244da056c14710b21cf2055cf3512620a4a004d181001101fe31e862f0ea21e32004c0a10006051c00483470e7a0284001806da4163dea004c34700da051c00480150526145400180b1026901b60a38009002a01fc149851500da000c3ad407f80120a4c03f8d1c81173cd41628f2280ff0fd4149406d801201b414980a1068e482c79a82c500fe29ec791407f8142000c420936c80db051c1a3801589fe13cc27c84ed058601fa004c1470f06028400181cd00120aec1a540098142000c0e68147110e15549378218800704b400183450692000c1a280a1028e002415383e10a5a29ec330941b08d20a92004c79d00120694055801480cb19b48e7401583423ba2004c1a900122fc41128c928013089c11f8be0800704b40b28065061e0054001810b016a3fa4507869d06b229b486f85ab04ba07d40fe82b52359000e0858009018604b400a83590d3a002400186ff021601b40b2852d0c5e0d542d5406d80121a7438682b502ca16aa004c10b00ca005405a80091e0e02b406383590d2a022c507806d0062019ca328177157a29e41d0408b992a022a063cf0700d20a9c7f48223011611d47a88f3e815b00247838015000601940e586ff0216004c05a82d30d3a16047f480ad00d2065c045866d1812194c20e812312c5002600a80650216002434e8c73018e266404540c785160a3c46840098372005467780650116)) (q (ReplayFast.packedGroup 6 0x72460f8095812a26da086c01b143d025600d8095143d03e617588be812b353c08681c9143603e449180cf08823a6c3d08ee301ea3d8c04a410d91a6502c08680f90d1207244918093142a0c7c9ce896f13a60a5c175812a821b234c07c89230392286c30f825f021a3a8c3d08ee301ea4eb404ac9d30d820252086c889142d03e609c808f0392187c1ee814114361abc50a83ad08ba04541a580f904520b540e440f9866a0b1c13e81d920d5025696a92ff0bf24d4450a401b8526072400d90930129006e0e48293021a00240e482930236143c09a80b90036234c14d892301f225ba14dc29310ea0e3a149c0090392274c17686bb0536006c46982930fd62424804889d12450a6e004893b00120a6c36486ff046d0a6e000829a856b0b8403b823a853707243f582c0845b016c2704095943602541164293851a0722114c8c514364f948228a15011e1edc21580a7235e416a0a0ca1b08564f9450a410d80121b2450d86ff143a04344db81411246500c13988d3011e1ee44b74141821a26dc09b82290282234a116c9b7021b04344918fb911a63eec16d87350d6e0482086c27f026e3fb4609810d0f420b6c7518337247e285a04aca1b012a500c4918253051625ba04aca1b11a60254114c28d04a6248a04aca1b012a0a3450b86f1040d025613980e30a4a1a0400991bf00a208a404a8676845309cc07185250d0246fc028811b239e42bc039921d004202249eb410d9246043446942159c0a090c68541ab810e11e20b8c5a5087e0e6a0afc6670cbe16aa078c887039901f60048337068a1bdc00080130332073404382e10c8218f431787b100fa1a7435383d505363f0c7dc837701e205c42b08021067a11a405981ab0b3e3cec1dc832f00d647c40af41ab82e207e42d0838323ad05c61c3851681e300241a281990002073403e869d0c5e0f5414d8fc306ee1a9c00987b10bd218f432082e1010e046c19b86f703961dd41e182150042009436891ef09320a4c0af81ab025e4efa03ec001033207342f180130f620d1431785e90c7a19041708087066e1bdc078835b052a0a9c03e880081e3073408d80130d361b541a8854f26e2144c11680f1016602c482b8591287e2b341d0822902e108b608d83e1056a19dc278822c86a31f541a8434d8012258a1a2c00119090ca61228bde860b00241f942bb822a1f02142c5511161098e0f381cc800f0024142800720fe0a6a003c2850002001c376867d00260aec37a86ab0dd218342d8862d04c61d5a15dc28500021bb434f860f239a194427f86bd06a64dc2142c013000e42d430786dc84c71a3c15d81cd1dfe11320e5c11b06a102f6004842705360a12003c007017a0d340e540bd88220ca426684d10986353c05e85f9145a286c4728a3f04c628e205ec329000e133426884c30dda353c2819309145a286c4728a3f06be02f41a287770609104619480070dda353c86486c1261208da194c007099a130c376937d0d820ca411b834d85b60cda194c23705aa2774004893b05aa00a44eb40078dda3d7400341ef80122802003c009000e4d4c0e5c6ed046d072600489ec800f1bb400381cb0bd607220e5c0090026001c24384cd1a9e107c1944007802618d426684970dda19f46a780070bd217ac96186310bc610442ab87e509f607bc0e540078dda001a194c009099a130c85f86ed051e3a0c49d82a506be27ca152c00913fd0a4e233854f088a2d220d5c01309a206aa12ac009084d094e17984250665080e170809d010e1f120a3c009053504ae16a828b054900a63cb824520bd0026004879304aa0d3441381470256094c41381470526171c52b83d310b6080c2be8a5103aa073c0144253904e094c0a34129850604a47094029999e335462c8cc519ba31240c180290ad10a2610482890c420ca2001c00316e1028600180a08157000c05541ad800606b20cbc003032d038600180e080ab000c02a44c58006144200bc003002d12d60018b66852b000c14a44b180061daa01cc0030071010e0018042895b000c2e04075800601d200cc003003112960018a188427000c109449980061b3a247c0030e71122600187fe8213000c084412180060482240c003224d11fe0019176867b000c19e400d8006003223ac003254d085e001821688df000c4424465800614f222fc0031771067e001819e88a7000c808444d8006218a223c003172d110e0018c068877000c692442180063222207c003113110360018c8a880b000c24043fd800629c21f3c0030a7d0f960018e6087c7000c71e43df80062bd21ebc003265d0f56001886087a3000c54e43a1800629821ccc00310390e260018ac286df000c40f436d8006364a1b1c00323190d66001914a86ab000c7fc435380063de21a8c0030a910d2e00187ba8693000c6b94347800639421a2c0031cb50d0e0018de68683000c654433f800635ba19cc0031cb10cc60018dee865b000c5ba432b8006399a194c0031cdd0c9e0018cb0861f000c696430d800630e20e6c00303990c1e0018be4860b000c61243038006387a17fc003194d0bee0018a8085cb000c57f42df80062a0a166c00305990b2e00182ca85b3000c57d42d3800637aa167c00319650b260018d60858f000c6f442c580063142161c00316950b060018c748573000c59242b780062d6a15ac003059d) (ReplayFast.packedGroup 6 0xe0c169833701fa1572169ca31148a141c3c782c90f5a1dbc93283ff13c90b2616a872c856f44640a340a18142082215ac82908da006c27c84f715aa2b5c1c8870a85370ef400d829b056a0adc5af42b587220e5c5ae429b877a006c6ff8b61072637ea142c40d06da0e4419c8d8f1a1109a61f5934484633a241ca8e82830b0fb47844181830233ac6a581850d4a348a0c0c18b0302360c3528d6a845f0ef429f40ab815638020fac449003502460488347061e08c41814195833a00220b9c0b102e61ac47a8913e82e7130c117416ba19e2d0c051410382d60bf2065c4cf003501462c086d48013156425680cb02e607342e1819523de06ac23485c5001201442a685550eea179415a85250a3e148c6f284d9238e040c192854e819706542ac854d0aaa07342f287750a8a07d4093812f01960a1423482690a4a3c0a142c28503ea04bc2ac854d0aaa07340ca85e5024e021c17087750b861714256808d05a2116c9df4285839a17142e181f50a3e06941fe87f081971554028800903ea46c42ac854d039a06542f28127010e1dd42e185c5095a07ec1cc87f111ae11a406590170f1507d60fa829b039909a6008846923ae148478141f5832a021c17085590a9a15540e685e50eea17142568135022e045404681f505a2116c63d41f5832a021c0288009095a09a439f81f503ed09a60288009095a07ec0facd4f064905ce015806fa3de1542028c195039a0a6c2a685590aaa15140e580091d26212a012c1cd0b8617142a6854503ea0f4428040098aaa15342a285590fd201bc0b980250a2a0cdc68b8008804b07340b984ad0ab244e4170808700f609a42ac8173039a44e404384ad004a47bc50691c70aa20a6c780402582e6073489c808700de15642e185c5095a422c14281ab004a01441648a8b1512092461f87f104822fa2164ca0905a2131c1a44285802211a408b91d70a420ad20b9c1cd032a178a037c1cd00de178c32080b480df07341f884ad1bca05cc14281f90592026c22d8459098e1a0403742c99bca156452885c30b8a021c2a882b4850b15640e68a51010e0b846f284ad05920a120b9c559039a294412685c30b8a12b4234846303560ddc0bb91ef09f2139c55d8a9b15c62b54394857102e50b262ac85c30b8a05dc39f855108d20ad614d8500850b01ec043826983f207ec0bb8269056a0a12034c069060234345b042c58922006a161c2e905ea0e8201ec03d04110ae616a89e4856f37e41ca8dfe83e7130c796867681970694065407980f207ca158c4f709e213fc4344163877e006a05bc4ef0c490106228801a807b0cb4198400380061904326803d023a0c3416282b902c606e201ec003007a100422a801b1dee0ae40dc8395068100f6001864d007a0fb4228801b056e0d0c169403d8006190410486370c9a187c01e838b056e0b2416983310aca0fba01ec01b1dee115c161832b07f616ec02082b680070004001848f006e01cc2b5918102aa161432982b11dee00f426083c121de12ac1c08117018202dc37e866118110ac600191810412187c1e98123036a0adc16982c9058e1774158456b8002123c2ab865303da07322b4c00713cd0ad600982b5006600840588569265a01b6160806d18e115a63b982c08ac73f2c1c145618b16060c8b7455f8d4a1a6416081670875157604b82c08aaf0cfc160449b893619cc7124553858e188c1984349a05a3bac9274343872a0d0a19fc097038d0ce616382d307220d0a196c62105a50cae1968339072a0caa161c2c3067e0e541a4454f870639e22a4c4eb09fe04d2001c3bd0006006a29fc395003514f61c182368a671a748e741978a26130c0cb45319fde416a00cd2f303ce00621bec37d003514b6a1f801a8a3b131c00d4517a7ce006a288c2db0f09096606887a10f4a1d4c392825904561d7a0d9c28703650ab613f82ac8387390c0bf8d80801300240e1416d801205b207ec00901f9142e004870281df002407745038012481a063c009018d13b600487fc89c7002466f41078012041a0bcc00902f1136e004911689b300248f244d58012209204bc009012d132e00489b4893300244d94487801227ba23cc00913e1119e00489f488bb00244fd44458012233a213c00912b9107e0048916882300244d743f3801227f21f0c00913f10f560048a04875b00244f943a1801223ba1cdc00912c90e1e00488d08707002437f437b8012281a1afc00912310d4e004891e86970024490432580120c9219ec00914050cbe00489ce83472cb40c781a2863751c40e6407f8c7a01fa091d47107ea048a183c13506b2045c08d8ef0859f144c0cb429b8a2604bc8c0835906f60a6c167830d048e0c1a14dc29b188e09145ec429b848609045f8425f80122d8a114c3bd0035072634686950f12161414a41419e7a006a095c3c9021b430400d40958c2e0c64979886a8037006c04a8a1c8037006c0038a1e812b043404a83ff021a050412f8229118a04ac48681c9012a006c4ea829385c2021c6dd808f057508a6095825f121a501c08641c984be04340b58852812b0254114810d04be405418d89d2812b072404a827f11a607240868d4f14360b6c3cf81c884bf043412f814084fb142c82d425f83920254174825f05aa3ffa12fc1c9012a135c26a8b908453248c095c10d025605066a78a1a8257)))) (q (q (q (ReplayFast.packedGroup 6 0x7948a1802b0d0600bc32a8699052a09742d580fb28ba0d241bf826481ff00bc08e85c700fe216a075c199000e0a7c638402f83220b0463e8a7b14f203ac8268c4b030630cc2e8802f1906159c100946d1e0e3c34787854718fe08ac62d80ff0b7a0a740c9874b0e22177c2ed87670b4a09141cc832b17be0684749422b99060b040cc8bf90651080663e80eb209a312c0c18c330ba201b207fc2c1000e1cbc150825b18ed03ae53c8a7b032203fc075825d0d6a3c1c0a3842f09a2470c0b140eb81d62f7c160822b18e103fe0758bdf04020b02075c19101d6283c07d8147032203ac61982c104ba1d52075c2c110b203fc12e826118e231dc23780ea81ff4afc2a18f070d6a47a40a391c301fe058a0c8cc7d18e606445908fe9005e0b0463992830472320a159c6270ca6002a157c40504cf0acc003426584ce0974130826513222a14157911909f20bec53e82cb01d50abe1c482df14fe03ae14f800681b30e4c005400781b2001c02d8954803f3f6c4a5400792aa0cbc06c801f05220abc27089e1000e081c340891313ba1494075838f01c646fc215837d13b10abe4f082af0ad2002a157c0d909760cbc148844106421c4c1c780cf284d007e06c832f05220abc19987690e4a007c19a80b900260ea42648d4f0a1e0e541c583071f7d0abe19a80b901b20cbc1488013075213246a7850f01d20b9c2768681075e0eac69487690e4a007c1ca847b1f7e019434e9291055e05dc0188066875f353c06c832f0522004c1d493a1083a0eac2fb8d28866b0364197829100260ea46a780ed0e4a1da419a83ab81b2509c27089e6875304c44d380b925bd0e5606c89df09c2243a1c7c4bb0522416c29887a50f5a0b9c392871f219e028c066888e81d70a4421e939110ba14c43d680cd05ce1c7c0758148800f26ac197838f2126001a1c7c32f000e353c00580d913ce414c09f901f03ea27621c5cf0724364cb48c8435585a6145a184c6890a462322086c3c902190bf61bf84ae81b3232c06c81a513c10a66200800a81b3036402c8299012e0bf214cc05905320bf619b852913ad0a6677f850b0aae047206cc8cb1d62149c14c832e81ab035406c81aa83e7002c1c981f2837b3f0c0628513037a0c1a14cc00713550936308800a82cb0e540b140d18bd6002a003c0d1049a2784003810f02ca244a003c00701a2405417389e113ba3a8c3d6876f26d62552003c007284e09344f0816584fe208c0058165068903464f088cb01a209642b4400785320bf408788cb13c2034400389e11f76279a17fc33706e50bf64f082b912250ba6003800a85730bbc15c800700163ffc26b88328573093419282fe853309fc4f0829913ba12cc8958912853327744f084b31f120c84178800b1c32279a149c001001506a60d48333090a1f6a0f9c3a306fa0e9a09cc37d0831034625d82870016110486e8e9b0642217c13e87a30f5a0b9c174877f0e3e279c06881031226045482889d90272275c04480851f4a1f0209cc50725f10346068800b050e1c4c220827d05d24374476800b088209f417482e701a20a1c3898821052503f623181f281a709d41be801a8017002c07e8299138e034c15c89e504e60c4c009809908de08440d5400b8272002c29e42b987aa0ae4473813914920b5435d82ed1f46263215cc299138e002c09c838307aa034ca0182b9046d0a6609c83d5001629140698a4911c6279412c8fb911cd0966178867904fe12ec7dd873504b2164a09cc0d30646002c5228139085628ec82880d28273034c80a88e7053204e4047800b148a416c3d6871f0146263214cc29913ca0f54069901511ce271c00581b314890ac614380d100b60c22153c01b249a0e9214cc00b148a034c80a88e709760f5420783e7033211cc1aa81ed138e034428882db07b2051c4cb83e28017002c446426b871e0c5c1eb400b81a6002c0098d4f071e29041ea8a4911522792129c26b28c1002e00980d3097e04c41ea822d05c20304005833a845b0b6c2ae40d381a60f52086c37d0829034e49c82a713ca04344e380d305fa4982086c2531272291415389e505d647fc51d822d0c364bfc14c84fb11ce22fc20e843d02190a9e11686c104a6291449c82a7138e4bcc2fc840725fe28ea153c22d0cfa094c522893905de47fc49f429984a608b414c8c8e830306045bf422789e6124a0d1c0590345072608b8226803b00740e44015802a06ea099c13306f5010e02182a680eb144c03a40b789ca02da0c2c4eb0561022e0c1808a81c300dc0c2400b80160382035c38b00d50dc61c5837080370f0400d43a78772006a1d2c3bb00350dae1b5801a8747112c00d43a18752006a1cfc3ab00350d961b2801a87330e8c00d4397873e006a1c9c5b500350da61b4801a870316bc00d437f874a006a1a4c3b700350d1e2d9801a86870ec400d4341875e006a198c3b500350cb61d3801a86570ecc00d406380c6006a187c4c100350c361c0801a86170dfc00d4275899a006a129cd4f045b0f5449c8a4904a60694473828d045a2632129c383148a24e4524825311ce0c2c23585050966478488589e504ea271a185c253148a0f5421282f31116271c13f815325961b4c19b865c84a70f54522828d04a508c61188b8086071274963430188aa006a169c44f00350a6614c82d305fb0a2c4c642d38616) (ReplayFast.packedGroup 6 0x23e44c292cf0a120f6a05dc3ed009e000422d808d013601e41968013059d02360098079072e3c1c1f6804f0002116c20d84fd09d2201c1cf832d011a02ec070805780ae11dc09a405788fa3f0c33b805701ca051c21d40bb80f20e5c1f6804f0002116c20d83c5007610741ae8369131225e43c08ce2811b01e41cb83ed009e000422d841b09f6002c01f83a103ae02342be85631cf63a043108e7e811b01e41cb83ed009e000422d841b09f613f40eb82cd09d20cb407082af059e05dc10b404f9e0e07342be819507da2ac41a2825a807f3c1c1f6803f009e06540e6857d156208da027c03b05ce013c01f83ed00f20e5c196800108b608dc29085630a7a13ac27b84fb09fe1b5c1ff9051083608a479680070586252c06f82af02b606aa027c03f1e0e0fb4027800108b6023411b404f87da02ca01fcf0707da013c01f80b3817e073201fc04f01663c1c1f6807907420e7c00081e103b6116c30d8383004733fc5ab8dcb176e357c011803f0ac1013e05982e7009e000400580790742071c6338c690c4231aa027cf0707da06540e681fb03ee2f4c170857d06ee013c33b8ab119fe090460140b381760b9c150800707ae0d8c1b7846f1e0e0fb403c832d0316046c12784f70d86063c0e681fb03ee4a9401b873f016605d20c7c2e7049e13ec1eb846f07da00ec03c83970002116c20d809d013606ac1088189929603de423850281770a84003818b05ce3c1c1f680bf039a00041c18079073e078412784fb023611941b1836f08de3c1c42582e1010e02c405d8c59166a31245d0816f10cd02fe2be8aec8177076c3a6857d0399023630d8382809319a459b818919f900ee03c83a1073e3c1c01d81a0808302741f6845a8077010403c839703b60764000803b066e116c20d84e909fa04d2020cf0700f20e7c1d091f100d2055c1cb832d0082023468a80490d2a0354257408d9e0e01e41cf83a108be00ec0468241163102367838079073e0e8401d818f08be09046054049a3e20adc034403b809200ec046807907420e5c19680bb03b2076c0eb833708ee116c20d84fb0ac60c1205dc03b011a01e41d08397073e0cb4783806923e20ff415b4049811a3c1c000804880832b6c54d818f149500ee03c83a1073e3c1c01d804108ee000422f8c330486320a01dc33700f20e841cf8f07007633549928b348077031422d852108ee02fc03c83a1073e02ec1ad80f70075023603c83a11e0e0e7c0d0403b807601e41cb832d095e13d417083370706116c89a861b0a9602320d0cb2d03462c720b9cb0b1552090c16c41279d5a3e3203ccf07034206d40938079028617a411a407980f20fb489781a11e0e05cc17081430a8e152c01b8611047a144c11f8134847b13f408b808c836b00040d0c079066e15ba03cc0790afa050a03cc07902e716040a1c03705fd01e603c8127866e00dc1b84079866e004c25f8ef300760dcc2a38079024e456c7e880c108c6147c78381ab070a08f40d08172824f12fc0d2864d0c960c1203cc50f0a3e3c1c1f681cd006e0dcc1b885450b02118c25f8ef3024e468403c81430de64c3c3df823c80f30fb401b8371097e0dcc2c08ef32342049c23185410a1e002c0da8f0707da00dc1b884bf06e6160477981270a82147c0058547039a066460088d700f21e5212ec621064d072e3f0800a836b37d43ca412f8746002a075c4b1000d030e18a8006815f072c00340919b220b1c6ea81cb01d500ce12e80af094e12840ac8249024e00cc09780770fe2030c33980210b9e00040da805303fa183c94e81070121097612e808108a619ec19b425d815e056412e84530cf6000430881fd00a606aa12ec4ab22e9096e2f883370bdd092612486c502b60aba124c1590d8908ee11d826684471a34111424587260e8c0694229870609d476141e783ce08a211dcb1505420a7c6d0422b8456001a111c6950445086e21681c08343068410d42398aa6082211ac199039908c61ff8006845f1174809841084570c5c237421f8332001a10ec53902ce10fc28e41eb83d60732106c37d03810806015945d001e447a0f3c43f0461070616d83e0804f009c328800a83270cdc07f8192834f09d41d3419382ce00bc0b4417f990a0a4c04b93a102ce11042168439032621ec23c8a21067e1ccc2fc81bf05c2021c62481e103b61f1462c8975124e05fc30d9459145d064e04b833682cf333c0b38c3f0492090c11a8ccd0d3a32720c8cd170705062e17382a108ea001a0b3c18b18f6064c10681c102ce06441fa88132525064e0df8c7a8323331c595822f197d062e63d81d5199606c45448a8b0316171c00091391142058400a81a6831733242528167198e1884149417d85aa0d320b4c34f12f103fe287851d0a7103ae1518006805f00bc07f823b089a460407540ff81fe03ae0178c850d4a31cc0758c4b02fe30ca07fc21d005d03ae0178169009300bc0ab8a7b14f230cc0758c7303162c848f5804901fe0734004857300561a140be806b06920bf20bec02b01b6019a07fc02f186603ac639818b1642450c63d91eb01fe079c64081bb032232f400540eb858200bc2ca86cd0326079407f81e318ee0524075825d03ce05f443580110b3a138c10f86ea832729e453d802f032609748994193805e29e453d82af04c244ca0c8c17701fe079c0f181bb005e)) (q (ReplayFast.packedGroup 6 0x2401a81d303ba00ec1ff80070002002c0e38038808f00ec004803503a60774000800b000615f42bb8039046100ee00480010706002401a81d303ba00ec0018f071a960a3c6c18e8d1cf2371c74a87490e0e022c0a68e891c8e1a7c1218e8e807f011c06b8066806b00d401f80090002002c001843f087210b42208139066e288201fc037000600fc20c8417027248c424b8385079e0dc41b9854b0b0211c201fc00320b200ec004803f036207fa01fc0491e0e000c0048037007600fc28f8001001613240c08b2b009e014c0d2806700aa01940e18b0f00ad01960c68183158235ac02bc6950fb901566a38aab19d6061c3ee86951a45014e1a091bb0d26226c035404f8fae352c6c18e8d0a1a46ec0c187e715323a1a024c98100120b9c01f8001001623ec2d4809325b100fe01d80090002002c001843f087210b409c81a5007e07fc17390590092001c18c8311009e014c47a88b513061e444a5405384a20ccc3b280531156237c7f688c080a70cdc4dc89250f22289a027c41f084e121c222845d08220d940f884b708cd0126005842d07c210b44c088dd00b60a4419987651dc63e9c6a7892f00831aec0d4403f8362002201dc00903b2000c000800b006a10fc09c803b001610fc00180fe80770cdc168403987ca39cc1508dc31b8218846e240358006059a019c1fd03f2066c0cc86730649009e32b81ca803b3c1c1ac4009800600240a18192802f156c30340098afa15dc159400380f20e8400183010016002401c8795007200d40018009002e01e4180800b0a3e0e841cb832d003a055c0eb81cf134e00cc51282af004e12bc137859d12960ffc07b401d8072000c01a800900f20c0400583a10076001c0be801c807700e4001803505c201e418081f50a3e0e5c19683ff04d600ec005898f11f604f44c0403b87fe066417381ff0496027c27b8023031100e6001803b0a6a00d4170800900f207d418082d30a3e0e841cb839f065a3c1c024803f008207840ea90eb055e00dc0ad889100a6013c003811b109600e42cb86c3132201ec749405398c632e465b8c530e562e52027c29d0a3e05e4161923b1296008c2a840419e0e002401f8049000600d417080790a3e0e5c1cf832d00aa073401b89a7033207b4003889118ee0b0c0bc894b00460c2201fc1df03d500d6004807907420e7c783803f0082001c0248b4903be00d2024c1db04c500d65a484b5006a07541508048808300fc03c800907420e7c7838199039a076c0d0403f80f2000c180800b00120e841cf8f070222000c00480790602002c28f83a1072e0e7c1968f07007e073405680690332078c59191191be6353c083403f8006002403c830100160e840eb81cf007e13dc27c808314ee0b3400382a105f500fe00181d71e0e005c03c851f07420e5c1cf832d007e095c15b8c98807f000c0eb81cf006e047c03c80170a3e0e5c19682af004e12bc137859d08ea00f60b684dd026500ee03c832d1eca000a019c4f7093e496c0eb81cf03b6020c1278178801301e400182d30afa3c1c1bb81bb038e46840048ab0804f014c13680e680470394110401d837209741044017834a000e01181bb007e01e41cf83a1004600f40f281e903da0664003803b004e005c0018562802f00cc783803f01c2151c1f69087006e01e41d08023007a07b401381e90332066c0ce815900760e5c19684f7002e1f3c00e85ec802f13c427b801700f6088200bc4f109ee009c003894b058637cc00583a3002e027c34a8f2c807b00fc1f6803d08b60104011803f07da00f422d803300f200ec0cc803704d2001c1d0839f004e02ec03c832d004600fc01d819900660fb401b8f090b0200f422d804f0336056415d817918ed013e0ac86ee807b00fc01980790076008c0cc803704d2001c1d083a30016013c0be803c809f01e41d1803f0c360e0c642403f8362008a019c023036201e41d083650066116c005832d0076008c0cd819906d600fc0038159072e06ec02781e9013a026c6f9817905860c244a5404f80f23c1c196839f0076008c0cd819906d60d9401f81590066116c027823d0a260e5c02b404f80f20d94019845b0076008c0cc803f072e07940f1841b09f6158c642403380f20d941b58369004600ec1d08397073e0cb478383a3033200fc04084630332066c0ce81590066013c0f281e9011a14ec3c487cf00c9013e01981bb010206640cd819d02b202cc29d804f0f121682027c159009d02ce0008027000e056400181e30576019623187890dd605e4032866d02e61fc2019c0010376009c0cc8007016600cc05dc1e3000705f400140b389e2066c0ce815903ca02cc0af866301f902ce29d808d8cfe1682019c001033206740ac81fd006614ec027c17b059d00ce278815f0cc6199c01991be807f075401f80418c6e321201fc00708b6186c0be853c8047010478383ed009e00fc03c802306d202340ef80b2809f0004027408d88c6116c00985210812185430c861b0a760e0c140823b0cce19843f88ef480473c1c1f68041011a00fc03c83a1073e02ec00081db03be116c30d80bf0706008a06fc07b0d02102a011cd7f004639fc5e88b7d02de350a05fc3ed017d02ee1bb81cc811b459431d804f8c620732020c03f07da00ec20e835d009e0004046808f008202ec05287170e361dfc3d38ce312ea) (ReplayFast.packedGroup 6 0x84009842914661e3c3d087a31dc61dfc0238e9d1392137c75340478dc2022c06d82970019007601082eb23fe02345c180c503be011c3b0820b0039011e00a82e9147a28cc4e480470a0e12e4a09408d802a008417482dd10ca0b24145898e811300940448021011a024616a82db0109023614b800b00420a4c223898881130ba40058021126a291c00589c300161b4c4c44021801600840f7407d9e0e01f2023c4d1025e011a010c02106a502160ad8f0500f90086010806985d20dea010c29300ee10dc3c781530f5a1c7c24c834d1fe614a414b80d900b200840344077802a0eb201cc0150a0e0eb2012c387001600e447240018002009201cc03905d20a4c017807680ff0054082403980fe059c174812f236e1e84149824d007202144564039990a00e405f80bb238604742c2946e810b23a443e815313b6023c0af88c280ff005421b88d88003002c126800080ef22d44539267117101be809818a808f036c1be852101b200940698681052e3d448df8374807300541004027805e0d32012c27503e5008626880db052e1b6c0d7401994a6019c18683a6802b0cdc04b8015053200640f782db058100660238015003210f4010824d0255008600c843d0856008402380150246009414d805907c223741469265040e1da451a872520420502010c015024600640098047004a0a6c1198c7d18f20e440314019808e059a00ac047002a006421f8eff02110066023801500320084a3881088043011c0128015056600840f6810d04360282010c015063600660238025002a028400c80ab085a08340374019802a011c012829b056602840f6810d038210b4a368108802b009402383f50536005402581a7008e00941fa803902c2053421f821506710056023802507ea0a6c015803900ee061c0108469003210fca2e8ad9002a072200cc3f5004a011c0d38025008e11a401c80e70b8e0fdc0bb84a306fa00540c1809f0032009a01cc047004a0fd414d802b07ee061c0bb8039016a0a141e88489081a0db4262806f061a0df40f186d91d2e0894791406f804a011c0d34039808e00941fa829b00560fa41fb8187033a067c05b82b500de1d72012c337007200941b080970d4a04a201cc07f066e02142b98177030e05cc01c8079012e2ba40448ae7020100e601280470071021601286a5010a15cc0468125066d0236042857321661afc0f040858ae602cc068808d01ae1574081809b0341009619b8097010a02b401283370a2a011c044873106a9022602382831c0e11040e94085815a021419b81b701120d842444089815a022428a80470439022604280ad0a2a022419b813d022e06dc2b9818502ee05cc0c38125004a011c03c8191015e024418f8150815f02b419b80250882074c2af40898a3e148c03c4085866e02b40128047010a02240cc803b047102b601280470a2a0a4c04d808d066e048c1fc83cb06c203c204dc293008e01fc04d80ad066e064c096407f8526460403f4025866e02bc0128c85011a1a6408540af804a0a4a03fc07f01a1009619b8155087e10b4012855d008e02bc0f6810d038102be023812b03810096012809701130d840e64025812e15cc0c3817701ca05641f483f707ea10fc023808b011202bc0cd8025092a02dc0dd8829093a0e920aac047066e025c56c8ad703d2103405581550af205cc0bb810083d30cdc0f481b78ae606da0f4c337008e025c1b08108808f011c19b41e5a20e019c53a87dc83c7187c46341e18c3e096a0efc29d0571076e30f856e83b3187c8ad400ba126002a0ebc2450015075630f845a8323187c2b140198c3e0642003c019000d074e14e827a830b187c0c241cfa04e001a0e5c26b000d04060808006838f0d4400340f1853a03c2091c1230015025604a800683870a7412f407d800e01f400541bb857a001a085c10b001501fe03f800a82c3187c0b041b99f9e001a0dbc61f14ad06b630f81ac836b196c00541a38426001a0d0c613000d067e30f8896833b187c45041218242001a0cdc24f000d066614e88a483270a74443418f8c3e44e20c6c84b000d062e8708006824b187c09241898c3e166a0c3c61f05c5060e240800683030a74271400d801a001a0bed39d000d05ee237800682f3119400341778c3e21ca0bacf71000d05ce30f886e82df0a744f1416d8c3e136a0afc00708c2002a0adc00b033e001a0acc61f10b5055e14e8b52829b187c0db41439c32002a09ec61f107104e67dc80068267187ca19411f8c3e3a9208dc3df000d044641d8006820f0a7495c40fd8496001a07bc273000d039e14e8f3481cb0f0c00340e18d82001a06bc5e1001502fe323800a8177190400540b38c5a002a056c6050015027e30f861c81371954005408d8c7a002a045c11b000d020e15f80068103084400340798c3e0e0a032c311000d015e18b800680ab0c4c00340538a4648ba027c4af00930d1c3c4404787e2025c77f811c80770a7428540398d521a942864035853a509c1a94017866e002600080370006002477583708013000428f8009006a077401b80030a3a005c28781a51d4214dc94c803900360a9c23191d70d263cb201cc30d23ad005e001837d0826000428e84e90a71000600480010016005c21c8441066e28b200bc009006a077401d804700723f2c35f8013002e050c1c040398006))) (q (q (ReplayFast.packedGroup 6 0x143c25e81350866022a00ac1f501fd001e0038076801f464441a8109061d000634f869d0d42000400a8051001d005601e8015019215ec0488079002e0d5a00ac69d0d3e00fc01e8001002a1fcc3509297013e025c02180f1034a353c015802901c500ae009858f008a037c0a3402981ae09046a88d5700fa355200ac0130d3e1a74350866f243a144c01b801500ea04d411b830d011600ec001801a800300f400986910d42000490e85130062089c09a40018d3a00fc01e80670fe600a400986910d3e1a74350924b0a9200ac3d785c9044e04d427287dd095e01ac185839906fa0114080800080cf174455b82e5048229a201ec69f0d3a1a840428a95007a11a42318799001d00f601f80970079010e00480f0807b1a8434e86910d3e00f401687dd01f6019a01ec085007a03c201fc69d190900f6925800982120022014c57b00f100960d2851f0fba021c03340218522016c0d4401da0a200d2008c67d02f90026081800306fa0b12003c009000e009400e8011007a06cc14380e709760384068802105b60482008c009000e00a4038810f00220082014c0090966009400e8009000e09fc15680b3039e0082012c009000e002c0a982f1004209f401e810f00e5004613f80b2801300246a7801d0022001c47181cb004100460d28d4f000e00446a780070f220072008c2ef273600fa006c10302cd001e0088025007a069406d8043052e00a40458007006a403c80185750019001e14b86810186001c55c4073818a01c2014c1a500120b54014802107ba00d411b402982260bac05740118032004401280090976002c10787ad0ede1e94392868100860424081837d0a420a34932802900e201ec8df4029829e01ca008c02500520042000c4d30001005600a8372821300540ed8000820b000400a81d88207000400a81d48203005417b800081e3079c00040e7a1ba0002071c289000103660b8800081af071400040d3800200540d640d186420002064c015031e0002062cba3000102fe0c48000817b0e7400040bb8a32000205bc001002a05b205acff7000102ce4118000815f20cc00040ad827e0002055c15d0001029e00a81330001028608f8000813f0054843409b802a454a04cd1b500010246000801523b10236896800081133e740004085802a11da040c5fb000101fe2eb800080fb18840004079802a3c5c0004073802a25e2038c015145101a6218800080ab10d4000404788720002022c09f0001010e00a887e807f005446d403d802a236201cc62b000100d603c8000805300547ed89091251004600a8d4f003a00440ba8928802300540084025802a26ea010c0151251006600581668023227c4bc400b800210fc20e80ff000210e42208009802a28b2000c001002a0082000c001001200940058507086e0d4c067919b0699002600a8001004a002c01c83ad069a10dc02d8ee109320054012800b075a10dc17c831d208e00240478cdb0549002e00c800b0022144c16a82db03190066005801100020a3414982830a6609c2005c22d0022004c06080c905c20cec000828d01720a4c01780150002002c47d81691312033c038401180020ba40088019148624cc44f8986803300040088029052600bc53188fa80230054000802909760b7429787a50e4a0044514814f12f100460008029086e0e3c4c38015000200a421b838f00220ba425d82dd0a5e1eb43b78013131e0a34618926500aa03dc0bd8099010206aa008c01505d2000401484bb05ba14bc3d2877d0f423dfc00c89bf002200544dd84371392000401e890702ce47544d689bd091609dc097402985d200040058a3f096e00644e18a47002a002c51680011312016c44f8935022a4f948228a39011e108c053816b091a1c5200cc0010016006451f84b705d2291c17882b11311006600a800109760b7429787a50e4a0ba48a0825926e5004600a8001129626ec21b838e801f12745278b0d02ca2c4a002c4690355000601480352072004c0148001000a003c02282bb063a004c0078005000200a402282bb002200d401f8a5301b209d40a380431e0e174400c86b1036a094c221403f94a609d42928249005a019c01f8011009640f41c591bf0d02094c12a81470446387495880bc806b00540008403011e0094087802900b200d421b8021804225e201ac01521fa338a014c0010052100c268801310123392014c025005210f49c887ad0e3e3fcc45b4029802a23641c3802503ae01fc3d6876f0f461dfc3d080f501b209d40148001022a141c46e88b7006a058c1bc903b011e3ea482288c2806b0d74763402980d200940148035003a1e3c3d6876f0002100c0098809202a0b9c7aa89c926d6263a01ad407000100a6000814311d1002600a86810a4a038c8df8513022a09240a59219239e01cc01b81d1223e0022012c02100162622010c293005d007600a8a32800300940448015003a000401089290f1e1eb43b7938d11f5007600a82e90002008401a82db12521e3c3d6876f010a00f4483936b11f5000601082e9003a0b5416d8029000201f45c14029802a1db42128fab0f1e28ca000c021003a0ba4048803d23fe00045cd89be8003005416d8047148628cc51e80290001011e00a910d040900761748021003a011c5218ea30f5a1dbc9c6898e808f10a4010401d802a2e0c00e835d05d2) (ReplayFast.packedGroup 6 0x19dc0608001070a008c7958420801f001c0d2800514a600aa006c00b000e24cc6a78a43007a261a005c007034a143c0028fdb026209241738d17020a080c3fd80331091001e01480058016003400c80050262072c00a82e1005a034c19d870f016211fa002c00d1a9e001c49e8007001a0014496801d006e241c005851d00321a0447d803b05ce003c07e84f70049001e00e80050036001c51e803d003d001e00e80cf0016016401a80bb002e1c5407a80070906004407940178032001439087271dc61c6c01880bb046228f2005c017002a0074005801f801a00144c088fb006a353c4c7401d801a069400288ad11ba00d46a788e88017007c005805b0072007458d80a900021c645998725048e03b200ac019001a069409881cb01ba0b84124808706760b9c19188a3105e1fec35d8014802f006400f8195001a14740138017014e0734010821e804f006400f82e1032a003428e851f000a12a424e830b005e01140208fdb009a17f401381108083006400f8195000a0c2c017830d093a12a417080d3001a1474287851f0356026c020821f039603940e6804d0af602fc041806c80830014006851f0a1e00640ca80d30356026c04382e1020e01e40e6870f030100be00c800d004208c200fc00d1dde353c00681a5000a00bc5908981116e263c01a8037003e09e2010c0270bf9006e6a7800d800a040400640198036032400c8208802b008400a403fa7360052003d2f1000d00f644f80148077018400a40398fa6005201bc0ad002900d6055801480670d9c00a40319f4e0052015c51b000d00761488014803701fc003401985b60052008c28d0029003e176801480130bcc00a4005801e00640fa841d000a004400d8c85006a002402c802b01521c54771801504ea00641be841d0462186c1758113259e023c09d8303019a014a00dc01900220b84043800501a6003c0fa8723013a41449f2801b080605241738031000e005429488e51386291c14380408023001c00a8005003207d4064807f0022384a002c09700090046104803505ae0042002c007002a006400e800f03ea0df429080330196004c06a801700b2018c0158529000a262425780530d02291c36989c28067001c00a801903ea003c00e81bf010e1484019802b0a5223944c482750012079444f867d148d00ce00c81f5001e00c602c8008803b003c00c81f5012e0024003801500b204dc00c81f520a24f94a08801b0a522394523816f00c22622007c031003a08dc0078097004e006a018c00f003207d4828803519090076007801903ea0072007c015045a005401981bf05c2021c018801906860cc42d181f506fa148400789351126262401b830308364f4c27484fb009212bc08c849b11ca4cec35287d2801f001c00c83430b460df42908507011a4f3429487a70f92022427a83cd0076003c0098038801f001c00a80190b464f341be85290a0e02343d387c901120f3427e84fb09ea13a43d08ee3006606c420e8135001e046c07c87fa801f00541a3838100320d0c1d0837d0a42012425780cd00f63d8c8a381c7001e40f201dc0070a52205c01d4033800e00641a185a303ea0df429080d3006624d40158507011a4f343d387c9011213d41e6803b84f200e606a804e8067168c0198037800e005400c81f5083a17e401c87c70f9a40d47d5878f0c36291a019c007002a034c1708087006200641a181f506fa148418193d3006e141c04687a11dc6012425780cd09363d8c04a8032806f00bc4c44031802a001c00c81f5083a023c05293cd0e2a24d47719339275a0e041a389c30116068a015c0070a5224d2013c2d50029006e090809d09f603dc10f8057045603ac0934015804e006ca088015003606940f7835307c2001c04983c70062044c023878f219a1e8200ac0150c36006c0d2802b021200ec01b803d007e012c043806a807f001c00d81a502121d8c3a0403d8036134420984f500a500ae01d802b006f006c00980d480570df430d867d00361344013852d10f207741814015803606940138031002a0cf41a5802b09961a0406d8145006e055c2964037800e006c0d28015067a1e3c3d6871f0f4a1df425c839b01b20e3405e401b800e00dc0f7838700360d3201bc015006d00ee01880c9016e00ec10440379a9e0dea018c0370062353c0f74037806e00440184037800e149c02a800c806300541bd402b800e0bd45a8878e802b00541c381bd006e06940f78007008e00ac05a803121ea1e847bf83530d9200ac08a8403211202741174037834a00ac1f980b500620d7ca2484668063001c28383c7013100ae01b813906a600dc0d2808b0d9200d40158007006e06940f78055006100de00a83868063054c24c402b81b6019414b81b92006403c0bc868b0431006e02d8528802f006c0018162802b005400b81cb002a1b2484580e90385005e00386c9006a005402381ef0976465c00b87a102fe12647bf806f0205005e8458015802a001c023835307c2020404993a30e2a028c1a6401586a6148436480cf002e00541be803502fe107413a802b00b20cc4003803501d207bc07785070a561a047cc402b806a2cd402d817f00562a4c074800907020d1c26a80c700f6028200bc017005100ae06480b719b100a600380690212059a00bc007019e005c05c8fd30e4e1c6c154401780ba)) (q (ReplayFast.packedGroup 1 0xc4708463032e0e1401f80231185000e0008007034a001402f800e8003001402e80070a1e147c1708d17020a000c009800f001a118c25f82ab2322) (ReplayFast.packedGroup 0 0x19000e069428f800b00021fec45684c91a9e23a401a800911ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28336 : (runProg 6 (evenMask 217) (s28336,get4 s28336 0) p28336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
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
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h62 h64 h70 h78 h80 h84 h87 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28336 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4120,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1229 87),(R (R Z5781 u62 62) u126 126),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2018,(R Z7215 u24 24),Z2018,Z2018⟩,⟨Z2815,(R Z7674 u24 24),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4644 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1415 26),(R (R Z6258 u16 16) u80 80),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2210 43),(R (R (R Z7340 u16 16) u24 24) u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7816 u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z611,Z5247,Z611,Z611⟩,⟨Z1601,(R Z6600 u64 64),Z1601,Z1601⟩,⟨(R u109 Z2328 109),(R Z7423 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3317⟩,⟨⟨Z992,(R (R (R Z5401 u62 62) u84 84) u126 126),Z992,Z992⟩,⟨(R u107 Z1819 107),(R Z6873 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),Z7552,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4270 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1308 26),Z5818,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2051,Z7257,Z2051,Z2051⟩,⟨Z2841,Z7700,Z2841,Z2841⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4716 u62 62) u126 126),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1468,Z6308,Z1468,Z1468⟩,⟨(R u107 Z2234 107),(R (R Z7358 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u109 Z660 109),Z5276,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1617,(R (R (R Z6767 u16 16) u24 24) u80 80),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7444,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3432⟩,⟨⟨(R u87 Z1082 87),(R (R Z5504 u62 62) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1867,(R (R (R Z7067 u16 16) u64 64) u80 80),Z1867,Z1867⟩,⟨Z2626,(R Z7587 u64 64),Z2626,Z2626⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4476,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1324 26),(R (R Z5858 u62 62) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u8 Z2069 8),(R (R Z7302 u16 16) u80 80),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2880,Z7742,Z2880,Z2880⟩⟩,⟨⟨(R u78 Z492 78),Z4995,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1507,Z6378,Z1507,Z1507⟩,⟨(R u107 Z2270 107),(R (R Z7379 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z750,(R Z5353 u84 84),Z750,Z750⟩,⟨Z1660,Z6789,Z1660,Z1660⟩,⟨(R u49 Z2505 49),Z7466,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3501⟩,⟨⟨Z1134,Z5697,Z1134,Z1134⟩,⟨Z1888,Z7133,Z1888,Z1888⟩,⟨(R u113 Z2708 113),Z7618,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3818⟩⟩,⟨⟨⟨Z161,Z4568,Z161,Z161⟩,⟨Z1391,Z6200,Z1391,Z1391⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7323 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),Z7784,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z5045 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u78 Z1553 78),(R Z6480 u24 24),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2311 45),Z7398,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3255⟩,⟨⟨(R u26 Z901 26),(R Z5377 u84 84),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1754,(R Z6824 u24 24),Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R Z7503 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3595⟩,⟨⟨(R u87 Z1184 87),(R (R Z5745 u62 62) u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z1969 u6 6),(R (R Z7177 u16 16) u80 80),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2763,(R Z7647 u24 24),Z2763,Z2763⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4210,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5789,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2025,(R Z7229 u24 24),Z2025,Z2025⟩,⟨Z2819,(R Z7678 u24 24),Z2819,Z2819⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4680,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1421,(R (R Z6270 u16 16) u80 80),Z1421,Z1421⟩,⟨(R u43 Z2221 43),(R (R Z7344 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3044 107),(R Z7836 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z615,Z5257,Z615,Z615⟩,⟨Z1605,Z6622,Z1605,Z1605⟩,⟨(R u45 Z2334 45),(R Z7427 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3323⟩,⟨⟨Z999,(R (R (R Z5410 u62 62) u84 84) u126 126),Z999,Z999⟩,⟨Z1833,(R (R Z7053 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u49 Z2576 49),(R Z7567 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4284 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1312 26),(R (R Z5826 u62 62) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2057,(R Z7289 u64 64),Z2057,Z2057⟩,⟨(R (R Z2864 u24 24) u64 64),Z7708,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24),Z4927,(R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24)⟩,⟨Z1487,Z6320,Z1487,Z1487⟩,⟨(R u107 Z2238 107),(R (R Z7363 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u78 Z703 78),(R (R Z5290 u62 62) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1626,(R (R Z6772 u16 16) u80 80),Z1626,Z1626⟩,⟨Z2446,Z7451,Z2446,Z2446⟩,Z3437⟩,⟨⟨Z1100,Z5658,Z1100,Z1100⟩,⟨Z1875,Z7078,Z1875,Z1875⟩,⟨(R Z2650 u60 60),Z7592,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4506 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1329 26),(R (R Z5871 u62 62) u126 126),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2080,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2080,Z2080⟩,⟨Z2884,Z7759,Z2884,Z2884⟩⟩,⟨⟨(R u78 Z503 78),Z5006,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1514,(R Z6450 u24 24),Z1514,Z1514⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7384 u16 16) u80 80),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3211⟩,⟨⟨(R Z775 u80 80),(R Z5357 u84 84),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1669,(R Z6794 u24 24),Z1669,Z1669⟩,⟨(R u113 Z2509 113),Z7475,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3521⟩,⟨⟨(R u70 Z1138 70),(R (R Z5707 u62 62) u126 126),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u109 Z1918 109),Z7141,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),Z7623,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3829⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4584 u62 62) u126 126),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1397,(R Z6230 u64 64),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7328 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R Z7790 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z565,(R (R Z5056 u62 62) u126 126),Z565,Z565⟩,⟨Z1573,(R (R Z6492 u24 24) u64 64),Z1573,Z1573⟩,⟨(R u109 Z2315 109),Z7403,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3262⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R Z5383 u84 84),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1771,Z6839,Z1771,Z1771⟩,⟨(R u49 Z2525 49),Z7522,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3616⟩,⟨⟨(R u87 Z1188 87),Z5754,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u70 Z1979 70),(R (R Z7182 u16 16) u80 80),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2773,(R Z7654 u24 24),Z2773,Z2773⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4232,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1292,Z5795,Z1292,Z1292⟩,⟨Z2038,Z7238,Z2038,Z2038⟩,⟨(R u87 Z2823 87),(R Z7683 u24 24),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u8 Z304 8),(R (R Z4701 u62 62) u126 126),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1430,(R (R Z6280 u16 16) u80 80),Z1430,Z1430⟩,⟨(R u43 Z2225 43),(R (R Z7350 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3082 124),(R Z7845 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u45 Z633 45),Z5264,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1609 87),Z6668,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2360 109),(R Z7431 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3328⟩,⟨⟨Z1009,(R (R Z5452 u62 62) u126 126),Z1009,Z1009⟩,⟨Z1849,(R (R Z7058 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u113 Z2603 113),(R Z7572 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4308 u62 62) u84 84) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1316 26),(R (R Z5833 u62 62) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2061,(R (R Z7294 u16 16) u80 80),Z2061,Z2061⟩,⟨Z2869,(R Z7732 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z440 65),(R Z4941 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1494,Z6334,Z1494,Z1494⟩,⟨Z2242,(R (R Z7367 u16 16) u80 80),Z2242,Z2242⟩,(R u124 Z3102 124)⟩,⟨⟨(R u78 Z716 78),Z5299,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z6776 u16 16) u80 80),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7456,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3463⟩,⟨⟨(R u70 Z1124 70),Z5667,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1880,Z7098,Z1880,Z1880⟩,⟨(R u124 Z2665 124),Z7597,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4514,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1365,(R (R Z6105 u16 16) u80 80),Z1365,Z1365⟩,⟨Z2087,(R (R Z7311 u16 16) u80 80),Z2087,Z2087⟩,⟨Z2888,Z7774,Z2888,Z2888⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z5019 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1518,(R Z6460 u24 24),Z1518,Z1518⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z7388 u16 16) u80 80),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5364 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1675 u80 80),Z6803,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2513 113),(R Z7482 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3569⟩,⟨⟨(R u87 Z1176 87),Z5716,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1939,(R Z7151 u64 64),Z1939,Z1939⟩,⟨(R u113 Z2726 113),(R Z7633 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4600,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1407,(R (R Z6235 u16 16) u80 80),Z1407,Z1407⟩,⟨Z2177,(R (R (R Z7332 u16 16) u24 24) u80 80),Z2177,Z2177⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7796 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z588 u16 16),(R Z5199 u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1579,Z6538,Z1579,Z1579⟩,⟨(R u109 Z2320 109),(R Z7410 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z959 u23 23),(R Z5389 u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1779,Z6850,Z1779,Z1779⟩,⟨(R u49 Z2532 49),Z7533,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3620⟩,⟨⟨(R u87 Z1193 87),Z5763,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u70 Z1985 70),(R (R Z7186 u16 16) u80 80),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2782 u126 126),(R (R Z7659 u24 24) u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4248 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1302 u90 90),Z5807,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2047,Z7248,Z2047,Z2047⟩,⟨(R u87 Z2832 87),Z7689,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u87 Z343 87),Z4708,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u124 Z1458 124),Z6298,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2229 107),(R (R Z7354 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5271,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1613 87),(R Z6752 u24 24),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7435,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3394⟩,⟨⟨(R u87 Z1070 87),(R (R Z5486 u62 62) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1859,(R (R Z7062 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2613 113),(R Z7576 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4364 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z1320 26),(R (R Z5845 u62 62) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u8 Z2065 8),(R (R Z7298 u16 16) u80 80),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2875,Z7737,Z2875,Z2875⟩⟩,⟨⟨Z459,(R Z4951 u84 84),Z459,Z459⟩,⟨Z1501,(R Z6348 u64 64),Z1501,Z1501⟩,⟨(R u43 Z2247 43),(R (R Z7373 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z746 u16 16),(R (R Z5308 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1653,(R Z6781 u24 24),Z1653,Z1653⟩,⟨(R Z2483 u80 80),(R Z7460 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3488⟩,⟨⟨(R u70 Z1129 70),Z5680,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1884,(R Z7109 u24 24),Z1884,Z1884⟩,⟨Z2681,Z7602,Z2681,Z2681⟩,Z3799⟩⟩,⟨⟨⟨Z141,(R (R Z4548 u62 62) u126 126),Z141,Z141⟩,⟨Z1383,Z6174,Z1383,Z1383⟩,⟨(R Z2098 u72 72),(R (R (R Z7319 u16 16) u64 64) u80 80),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2892,Z7779,Z2892,Z2892⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z5034 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1524 26),(R Z6472 u24 24),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2307 45),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3239⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5373 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6819 u24 24),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R Z7488 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3578⟩,⟨⟨(R u87 Z1180 87),(R (R Z5736 u62 62) u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1960,(R (R Z7173 u16 16) u80 80),Z1960,Z1960⟩,⟨(R Z2755 u62 62),(R Z7641 u24 24),(R Z2755 u62 62),(R Z2755 u62 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4620,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1411,(R (R (R Z6246 u16 16) u24 24) u80 80),Z1411,Z1411⟩,⟨Z2202,(R (R (R Z7336 u16 16) u24 24) u80 80),Z2202,Z2202⟩,⟨(R u43 Z3018 43),(R Z7807 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z599,(R Z5203 u84 84),Z599,Z599⟩,⟨Z1588,Z6570,Z1588,Z1588⟩,⟨(R u109 Z2324 109),Z7415,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3308 124)⟩,⟨⟨(R u87 Z980 87),(R (R (R Z5395 u62 62) u84 84) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1784,Z6858,Z1784,Z1784⟩,⟨(R u113 Z2552 113),(R Z7538 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3652⟩,⟨⟨(R u87 Z1197 87),(R (R Z5772 u62 62) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1990,Z7192,Z1990,Z1990⟩,⟨Z2787,(R Z7667 u24 24),Z2787,Z2787⟩,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4192 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1231 87),Z5782,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2020,(R Z7226 u64 64),Z2020,Z2020⟩,⟨Z2816,(R Z7675 u24 24),Z2816,Z2816⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z4666 u62 62) u126 126),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u26 Z1416 26),(R (R Z6260 u16 16) u80 80),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2212 43),(R (R (R Z7341 u16 16) u24 24) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3037 107),(R Z7822 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z612 u80 80),Z5248,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1602,Z6610,Z1602,Z1602⟩,⟨Z2329,(R Z7424 u24 24),Z2329,Z2329⟩,Z3318⟩,⟨⟨Z993,(R Z5402 u84 84),Z993,Z993⟩,⟨(R u107 Z1827 107),Z6875,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),(R Z7556 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4272 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1309 26),Z5819,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u8 Z2053 8),Z7263,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2843,Z7701,Z2843,Z2843⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R Z4730 u62 62) u126 126),(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1471,Z6312,Z1471,Z1471⟩,⟨(R u107 Z2235 107),(R (R Z7360 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u109 Z663 109),(R (R Z5283 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1618 87),(R (R Z6769 u16 16) u80 80),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7447,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3433⟩,⟨⟨(R u87 Z1083 87),(R (R Z5508 u62 62) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1870,Z7069,Z1870,Z1870⟩,⟨Z2628,Z7588,Z2628,Z2628⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4480,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1325 26),(R (R Z5862 u62 62) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2076,(R (R Z7303 u16 16) u80 80),Z2076,Z2076⟩,⟨Z2881,Z7754,Z2881,Z2881⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z5000 u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1509,Z6384,Z1509,Z1509⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7381 u16 16) u80 80),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z772 u80 80),(R Z5354 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1662,Z6790,Z1662,Z1662⟩,⟨(R u113 Z2506 113),(R Z7467 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3506⟩,⟨⟨(R u70 Z1135 70),(R (R Z5700 u62 62) u126 126),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1889,Z7138,Z1889,Z1889⟩,⟨(R u113 Z2712 113),Z7619,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3820⟩⟩,⟨⟨⟨Z176,Z4572,Z176,Z176⟩,⟨Z1393,Z6202,Z1393,Z1393⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7324 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2930 113),(R Z7786 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z557 107),Z5047,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u78 Z1559 78),(R Z6482 u24 24),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2312 45),(R Z7399 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3258⟩,⟨⟨Z906,(R (R (R Z5380 u62 62) u84 84) u126 126),Z906,Z906⟩,⟨Z1755,(R Z6825 u24 24),Z1755,Z1755⟩,⟨Z2522,(R Z7507 u24 24),Z2522,Z2522⟩,Z3613⟩,⟨⟨(R u87 Z1185 87),Z5746,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u70 Z1973 70),(R (R Z7178 u16 16) u80 80),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2764,(R Z7648 u24 24),Z2764,Z2764⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4214,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1254,Z5791,Z1254,Z1254⟩,⟨Z2028,(R Z7233 u24 24),Z2028,Z2028⟩,⟨(R u87 Z2820 87),(R Z7679 u24 24),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z4686 u62 62) u126 126),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u26 Z1424 26),(R (R Z6272 u16 16) u80 80),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2222 43),(R (R Z7345 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3045 107),(R Z7839 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z616 u80 80),Z5258,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u87 Z1606 87),Z6624,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2356 109),(R Z7428 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3324⟩,⟨⟨Z1003,(R Z5411 u84 84),Z1003,Z1003⟩,⟨Z1837,(R (R Z7054 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R Z7568 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4296 u84 84),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u26 Z1313 26),Z5828,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u8 Z2058 8),(R Z7291 u64 64),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7710,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z406,Z4930,Z406,Z406⟩,⟨Z1488,Z6326,Z1488,Z1488⟩,⟨(R u107 Z2239 107),(R (R Z7364 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z5292,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R Z6773 u16 16) u80 80),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R Z2456 u64 64),(R Z7452 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3439⟩,⟨⟨Z1102,(R (R Z5661 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1876,Z7086,Z1876,Z1876⟩,⟨Z2651,Z7593,Z2651,Z2651⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4508 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1330 26),(R Z5982 u24 24),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2081,(R (R (R Z7308 u16 16) u24 24) u80 80),Z2081,Z2081⟩,⟨Z2885,Z7763,Z2885,Z2885⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z5010 u62 62) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1515,(R Z6454 u24 24),Z1515,Z1515⟩,⟨(R u107 Z2275 107),(R (R Z7385 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3229⟩,⟨⟨Z776,(R (R (R Z5361 u62 62) u84 84) u126 126),Z776,Z776⟩,⟨(R Z1672 u80 80),Z6797,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2510 113),(R Z7478 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3525⟩,⟨⟨(R u70 Z1141 70),Z5710,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u109 Z1924 109),Z7142,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),(R Z7626 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4586,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1399,(R Z6232 u64 64),Z1399,Z1399⟩,⟨Z2155,(R (R Z7329 u16 16) u80 80),Z2155,Z2155⟩,⟨Z2946,Z7791,Z2946,Z2946⟩⟩,⟨⟨Z579,(R Z5196 u84 84),Z579,Z579⟩,⟨Z1575,Z6502,Z1575,Z1575⟩,⟨(R u109 Z2316 109),Z7405,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3263⟩,⟨⟨(R Z934 u90 90),(R Z5385 u84 84),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1772,Z6843,Z1772,Z1772⟩,⟨(R u49 Z2526 49),Z7525,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3617⟩,⟨⟨(R u87 Z1189 87),Z5756,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1981,(R (R Z7183 u16 16) u80 80),Z1981,Z1981⟩,⟨Z2776,(R Z7655 u24 24),Z2776,Z2776⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4236,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1293,Z5798,Z1293,Z1293⟩,⟨Z2043,Z7239,Z2043,Z2043⟩,⟨(R u87 Z2828 87),(R (R Z7684 u24 24) u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4702 u62 62) u126 126),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1445,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1445,Z1445⟩,⟨(R u107 Z2226 107),(R (R Z7351 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u45 Z634 45),(R (R Z5266 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1610,(R Z6686 u64 64),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7432 u24 24),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3339⟩,⟨⟨(R Z1064 u23 23),(R (R Z5462 u62 62) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1850,(R (R Z7059 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R Z7573 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4344,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u26 Z1317 26),(R (R Z5837 u62 62) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u8 Z2062 8),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2870,Z7733,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z446 65),(R Z4942 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1496,Z6342,Z1496,Z1496⟩,⟨(R u43 Z2243 43),(R (R Z7368 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 Z3103 124)⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z5301 u62 62) u126 126),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z6777 u16 16) u80 80),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7457,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3464⟩,⟨⟨Z1126,(R (R Z5670 u62 62) u126 126),Z1126,Z1126⟩,⟨Z1881,Z7102,Z1881,Z1881⟩,⟨(R u124 Z2668 124),Z7599,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4518,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1371,(R (R Z6108 u16 16) u80 80),Z1371,Z1371⟩,⟨Z2089,(R (R Z7312 u16 16) u80 80),Z2089,Z2089⟩,⟨Z2889,(R Z7775 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z5027 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1519,(R Z6462 u24 24),Z1519,Z1519⟩,⟨(R u45 Z2299 45),(R (R Z7390 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5368 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1676 u80 80),(R Z6805 u64 64),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2514 113),Z7483,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3572⟩,⟨⟨(R u87 Z1177 87),(R (R Z5723 u62 62) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1943,Z7159,Z1943,Z1943⟩,⟨Z2731,(R Z7634 u24 24),Z2731,Z2731⟩,Z3861⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4604,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1408,(R (R Z6236 u16 16) u80 80),Z1408,Z1408⟩,⟨Z2178,(R (R (R Z7333 u16 16) u24 24) u80 80),Z2178,Z2178⟩,⟨Z2999,Z7803,Z2999,Z2999⟩⟩,⟨⟨(R Z590 u16 16),(R Z5200 u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1582,Z6548,Z1582,Z1582⟩,⟨(R u109 Z2321 109),(R Z7411 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3298⟩,⟨⟨Z960,(R Z5390 u84 84),Z960,Z960⟩,⟨Z1780,Z6851,Z1780,Z1780⟩,⟨(R u113 Z2549 113),Z7534,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3632⟩,⟨⟨(R u87 Z1194 87),(R (R Z5766 u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1986,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1986,Z1986⟩,⟨(R Z2784 u126 126),(R Z7662 u24 24),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4250,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1304 u90 90),(R (R Z5809 u62 62) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2048,Z7249,Z2048,Z2048⟩,⟨(R u87 Z2833 87),Z7695,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4713 u62 62) u126 126),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1460 u84 84) u90 90),(R Z6302 u24 24),(R (R Z1460 u84 84) u90 90),(R (R Z1460 u84 84) u90 90)⟩,⟨(R u107 Z2230 107),(R (R Z7355 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5272,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1614,(R (R Z6764 u16 16) u80 80),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7436,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3395⟩,⟨⟨(R u87 Z1071 87),(R (R Z5492 u62 62) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1862,(R (R Z7063 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2614 113),(R (R Z7577 u24 24) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4368,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1321 26),(R (R Z5848 u62 62) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2066,(R (R Z7299 u16 16) u80 80),Z2066,Z2066⟩,⟨Z2876,Z7738,Z2876,Z2876⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4964 u62 62) u126 126),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1503,(R Z6354 u24 24),Z1503,Z1503⟩,⟨(R u43 Z2249 43),(R (R Z7374 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z747 u16 16),Z5309,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1655,Z6783,Z1655,Z1655⟩,⟨(R Z2484 u80 80),Z7462,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3491⟩,⟨⟨(R u70 Z1131 70),(R (R Z5685 u62 62) u126 126),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1885,(R Z7112 u24 24),Z1885,Z1885⟩,⟨(R u49 Z2682 49),(R Z7604 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4550,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1387,Z6176,Z1387,Z1387⟩,⟨(R Z2099 u72 72),(R (R (R Z7320 u16 16) u24 24) u80 80),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2893,(R Z7781 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z548 107),Z5035,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1530 26),(R Z6474 u24 24),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2308 45),(R (R Z7395 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3241⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5374 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6820 u24 24),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),Z7492,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3579⟩,⟨⟨(R u87 Z1181 87),Z5737,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1965 u6 6),(R (R Z7174 u16 16) u80 80),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2756 u62 62),(R (R Z7642 u24 24) u64 64),(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4630,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1412,(R (R (R Z6248 u16 16) u24 24) u80 80),Z1412,Z1412⟩,⟨Z2203,(R (R (R Z7337 u16 16) u24 24) u80 80),Z2203,Z2203⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7811 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z605,(R (R (R Z5206 u62 62) u84 84) u126 126),Z605,Z605⟩,⟨Z1591,Z6572,Z1591,Z1591⟩,⟨(R u109 Z2325 109),Z7417,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 Z3309 124)⟩,⟨⟨(R u87 Z981 87),(R Z5397 u84 84),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u43 Z1789 43),Z6859,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z7541,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3653⟩,⟨⟨(R u87 Z1198 87),Z5773,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1996,Z7193,Z1996,Z1996⟩,⟨Z2795,(R Z7668 u24 24),Z2795,Z2795⟩,(R (R Z4114 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4206,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1236 87),(R (R Z5784 u62 62) u126 126),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2021,(R Z7227 u24 24),Z2021,Z2021⟩,⟨(R u87 Z2817 87),(R Z7676 u24 24),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z4668 u62 62) u126 126),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1418,(R (R Z6262 u16 16) u80 80),Z1418,Z1418⟩,⟨(R u43 Z2213 43),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3041 107),(R Z7829 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z613 u80 80),Z5253,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u87 Z1603 87),Z6614,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2330 45),(R Z7425 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3319⟩,⟨⟨Z997,(R Z5403 u84 84),Z997,Z997⟩,⟨(R u107 Z1828 107),(R Z6880 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),Z7558,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4274 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1310 26),(R (R Z5821 u62 62) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2054,(R Z7264 u64 64),Z2054,Z2054⟩,⟨Z2846,Z7703,Z2846,Z2846⟩⟩,⟨⟨(R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24),(R (R Z4732 u62 62) u126 126),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24)⟩,⟨Z1477,Z6314,Z1477,Z1477⟩,⟨(R u107 Z2236 107),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u109 Z664 109),Z5285,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1621,(R (R Z6770 u16 16) u80 80),Z1621,Z1621⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7448,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3434⟩,⟨⟨Z1093,Z5653,Z1093,Z1093⟩,⟨Z1873,(R Z7070 u24 24),Z1873,Z1873⟩,⟨Z2647,Z7590,Z2647,Z2647⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4484,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1326 26),(R (R Z5864 u62 62) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2077,(R (R Z7304 u16 16) u80 80),Z2077,Z2077⟩,⟨Z2882,Z7755,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z498 78),Z5003,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1510,(R Z6404 u24 24),Z1510,Z1510⟩,⟨(R u107 Z2272 107),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z773 u80 80),(R Z5355 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1664,(R Z6792 u64 64),Z1664,Z1664⟩,⟨(R u113 Z2507 113),(R Z7473 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3517⟩,⟨⟨Z1136,Z5701,Z1136,Z1136⟩,⟨Z1890,Z7139,Z1890,Z1890⟩,⟨(R u113 Z2713 113),Z7620,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3825⟩⟩,⟨⟨⟨Z182,Z4574,Z182,Z182⟩,⟨Z1394,Z6212,Z1394,Z1394⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7326 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),Z7787,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z5049 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z6486 u24 24),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2313 109),Z7401,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3260⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R Z5381 u84 84),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1768,(R (R Z6828 u24 24) u64 64),Z1768,Z1768⟩,⟨(R u49 Z2523 49),(R (R Z7511 u24 24) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3614⟩,⟨⟨(R u87 Z1186 87),(R (R Z5748 u62 62) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1975,(R (R Z7179 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2770,(R Z7652 u24 24),Z2770,Z2770⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4216,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z1255 26),Z5792,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2029,(R Z7234 u24 24),Z2029,Z2029⟩,⟨Z2821,(R (R Z7681 u24 24) u64 64),Z2821,Z2821⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R Z4688 u62 62) u126 126),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u26 Z1425 26),(R (R Z6274 u16 16) u80 80),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2223 43),(R (R Z7347 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3079 124),(R Z7841 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z617 u80 80),Z5259,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u87 Z1607 87),(R Z6650 u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2357 109),(R Z7429 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3325⟩,⟨⟨Z1004,(R (R (R Z5413 u62 62) u84 84) u126 126),Z1004,Z1004⟩,⟨Z1838,(R (R (R Z7056 u16 16) u24 24) u80 80),Z1838,Z1838⟩,⟨(R u49 Z2588 49),(R Z7569 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4300 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1314 26),(R (R Z5830 u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u8 Z2059 8),(R Z7292 u64 64),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2867,(R Z7711 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4935 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1489,Z6328,Z1489,Z1489⟩,⟨(R u107 Z2240 107),(R (R Z7365 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z5296 u62 62) u126 126),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R (R Z1647 u24 24) u64 64),(R (R Z6774 u16 16) u80 80),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R Z2457 u16 16),Z7453,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3460⟩,⟨⟨Z1104,Z5662,Z1104,Z1104⟩,⟨Z1878,Z7087,Z1878,Z1878⟩,⟨(R u124 Z2659 124),Z7594,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4510,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1360,(R Z5984 u24 24),Z1360,Z1360⟩,⟨Z2083,(R (R Z7309 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2886,(R Z7768 u64 64),Z2886,Z2886⟩⟩,⟨⟨Z512,Z5012,Z512,Z512⟩,⟨Z1516,(R Z6456 u24 24),Z1516,Z1516⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z7386 u16 16) u80 80),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5362 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1673,Z6798,Z1673,Z1673⟩,⟨(R u113 Z2511 113),Z7479,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3559⟩,⟨⟨Z1143,Z5713,Z1143,Z1143⟩,⟨(R u109 Z1930 109),(R Z7144 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),Z7627,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z4588,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1400,(R (R Z6233 u16 16) u80 80),Z1400,Z1400⟩,⟨Z2175,(R (R Z7330 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u124 Z2975 124),(R Z7793 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z586 u16 16),(R Z5197 u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1576,Z6504,Z1576,Z1576⟩,⟨(R u109 Z2317 109),Z7407,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3295 124)⟩,⟨⟨Z936,(R Z5386 u84 84),Z936,Z936⟩,⟨Z1774,Z6844,Z1774,Z1774⟩,⟨(R u49 Z2528 49),Z7527,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3618⟩,⟨⟨(R u87 Z1190 87),(R (R Z5759 u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u70 Z1982 70),(R (R Z7184 u16 16) u80 80),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2779,(R Z7656 u24 24),Z2779,Z2779⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4240,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1299,(R (R Z5800 u62 62) u126 126),Z1299,Z1299⟩,⟨Z2044,Z7246,Z2044,Z2044⟩,⟨(R u87 Z2829 87),(R (R Z7686 u24 24) u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4703 u62 62) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u124 Z1446 124),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2227 107),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5267,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1611,(R (R Z6732 u16 16) u80 80),Z1611,Z1611⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7433 u24 24) u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3392⟩,⟨⟨(R Z1065 u23 23),(R (R Z5471 u62 62) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1853,(R (R Z7060 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R Z7574 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4356,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u26 Z1318 26),(R (R Z5841 u62 62) u126 126),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2063,(R (R Z7296 u16 16) u80 80),Z2063,Z2063⟩,⟨Z2872,Z7735,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z449 65),(R Z4945 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1497,Z6344,Z1497,Z1497⟩,⟨(R u43 Z2244 43),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 Z3104 124)⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z5305 u62 62) u126 126),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z6778 u16 16) u64 64) u80 80),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨Z2475,Z7458,Z2475,Z2475⟩,Z3465⟩,⟨⟨(R u70 Z1127 70),Z5671,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1882,Z7103,Z1882,Z1882⟩,⟨(R u124 Z2671 124),Z7600,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4540,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1381,(R (R Z6170 u16 16) u80 80),Z1381,Z1381⟩,⟨Z2092,(R (R Z7315 u16 16) u80 80),Z2092,Z2092⟩,⟨Z2890,Z7776,Z2890,Z2890⟩⟩,⟨⟨(R u107 Z542 107),Z5031,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1520 26),(R Z6466 u24 24),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2300 45),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3237⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5371 u62 62) u84 84) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6813,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),(R Z7485 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3574⟩,⟨⟨(R u87 Z1178 87),Z5724,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1949,Z7163,Z1949,Z1949⟩,⟨Z2734,(R Z7637 u24 24),Z2734,Z2734⟩,Z3866⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4614 u62 62) u126 126),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1409,(R (R Z6238 u16 16) u80 80),Z1409,Z1409⟩,⟨Z2196,(R (R (R Z7334 u16 16) u24 24) u80 80),Z2196,Z2196⟩,⟨(R u43 Z3011 43),Z7804,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z591 u16 16),(R Z5201 u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1584,Z6552,Z1584,Z1584⟩,⟨(R u109 Z2322 109),Z7413,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3299⟩,⟨⟨(R Z962 u23 23),(R Z5392 u84 84),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1781,Z6853,Z1781,Z1781⟩,⟨(R u113 Z2550 113),Z7535,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3633⟩,⟨⟨(R u87 Z1195 87),Z5768,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u70 Z1988 70),(R Z7190 u24 24),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2785 u126 126),(R Z7663 u24 24),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4252,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1305 u90 90),(R (R Z5812 u62 62) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2049,Z7255,Z2049,Z2049⟩,⟨Z2834,(R Z7696 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4714 u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1466,(R Z6304 u24 24),Z1466,Z1466⟩,⟨(R u107 Z2232 107),(R (R Z7356 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u109 Z657 109),Z5273,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1615 87),(R (R Z6765 u16 16) u80 80),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7442,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3397⟩,⟨⟨(R u87 Z1072 87),(R (R Z5497 u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1863,(R (R Z7064 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z7579,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4470,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1322 26),(R (R Z5852 u62 62) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u8 Z2067 8),(R (R Z7300 u16 16) u80 80),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2877,Z7739,Z2877,Z2877⟩⟩,⟨⟨(R u26 Z475 26),Z4991,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1504,(R Z6356 u24 24),Z1504,Z1504⟩,⟨(R u43 Z2251 43),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z748 u16 16),(R (R Z5312 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1656,Z6784,Z1656,Z1656⟩,⟨(R Z2485 u80 80),Z7463,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3498⟩,⟨⟨Z1132,(R (R Z5691 u62 62) u126 126),Z1132,Z1132⟩,⟨Z1886,Z7128,Z1886,Z1886⟩,⟨(R u49 Z2688 49),Z7608,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4552,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1388,(R Z6186 u24 24),Z1388,Z1388⟩,⟨(R Z2100 u72 72),(R (R Z7321 u16 16) u80 80),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2916,Z7782,Z2916,Z2916⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z5040 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1547,(R Z6476 u24 24),Z1547,Z1547⟩,⟨(R u45 Z2309 45),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3248⟩,⟨⟨Z883,(R Z5375 u84 84),Z883,Z883⟩,⟨Z1731,(R Z6822 u24 24),Z1731,Z1731⟩,⟨(R u113 Z2519 113),Z7496,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3589⟩,⟨⟨(R u87 Z1182 87),(R (R Z5741 u62 62) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z1966 u6 6),(R (R Z7175 u16 16) u80 80),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2757,(R Z7643 u24 24),Z2757,Z2757⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4632,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1413,(R (R Z6250 u16 16) u80 80),Z1413,Z1413⟩,⟨Z2204,(R (R (R Z7338 u16 16) u24 24) u80 80),Z2204,Z2204⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7812,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z606,(R Z5207 u84 84),Z606,Z606⟩,⟨Z1599,Z6586,Z1599,Z1599⟩,⟨(R u109 Z2326 109),Z7418,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3310⟩,⟨⟨(R Z986 u84 84),(R Z5398 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u107 Z1815 107),(R Z6862 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),Z7542,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3654⟩,⟨⟨(R u87 Z1199 87),Z5774,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2006,Z7200,Z2006,Z2006⟩,⟨(R Z2809 u23 23),(R Z7669 u24 24),(R Z2809 u23 23),(R Z2809 u23 23)⟩,(R (R Z4116 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4208,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1242,(R (R Z5788 u62 62) u126 126),Z1242,Z1242⟩,⟨Z2022,(R Z7228 u24 24),Z2022,Z2022⟩,⟨Z2818,(R (R Z7677 u24 24) u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4676,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1419,(R (R Z6264 u16 16) u80 80),Z1419,Z1419⟩,⟨(R u43 Z2214 43),(R (R Z7343 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3042 107),Z7833,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5256 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1604,Z6618,Z1604,Z1604⟩,⟨(R u45 Z2331 45),(R Z7426 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3322⟩,⟨⟨Z998,(R (R (R Z5406 u62 62) u84 84) u126 126),Z998,Z998⟩,⟨(R u107 Z1830 107),(R (R Z7037 u16 16) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2574,(R Z7563 u64 64),Z2574,Z2574⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4276 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1311 26),Z5822,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u8 Z2056 8),(R Z7286 u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2852,(R Z7704 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4921 u84 84),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1480,Z6318,Z1480,Z1480⟩,⟨(R u107 Z2237 107),(R (R Z7362 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5287,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1625,(R (R Z6771 u16 16) u80 80),Z1625,Z1625⟩,⟨Z2435,Z7449,Z2435,Z2435⟩,Z3436⟩,⟨⟨Z1095,Z5657,Z1095,Z1095⟩,⟨Z1874,Z7073,Z1874,Z1874⟩,⟨(R Z2649 u60 60),Z7591,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4496,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1327 26),(R (R Z5868 u62 62) u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2078,(R (R Z7305 u16 16) u80 80),Z2078,Z2078⟩,⟨Z2883,(R Z7758 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z500,Z5005,Z500,Z500⟩,⟨Z1513,Z6434,Z1513,Z1513⟩,⟨(R u107 Z2273 107),(R (R Z7383 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z774 u80 80),(R Z5356 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1666,Z6793,Z1666,Z1666⟩,⟨(R u113 Z2508 113),Z7474,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3519⟩,⟨⟨(R u70 Z1137 70),(R (R Z5703 u62 62) u126 126),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u45 Z1892 45),Z7140,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),(R Z7622 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4582 u62 62) u126 126),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1395,Z6228,Z1395,Z1395⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7327 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),Z7788,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z559,(R (R Z5052 u62 62) u126 126),Z559,Z559⟩,⟨Z1572,(R (R Z6490 u24 24) u64 64),Z1572,Z1572⟩,⟨(R u109 Z2314 109),Z7402,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3261⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R Z5382 u84 84),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1769,(R Z6838 u64 64),Z1769,Z1769⟩,⟨(R u49 Z2524 49),Z7513,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3615⟩,⟨⟨(R u87 Z1187 87),(R (R Z5752 u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u70 Z1976 70),(R (R Z7181 u16 16) u80 80),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2772,(R Z7653 u24 24),Z2772,Z2772⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4220,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1280,(R (R Z5794 u62 62) u126 126),Z1280,Z1280⟩,⟨Z2032,(R Z7236 u24 24),Z2032,Z2032⟩,⟨(R u87 Z2822 87),(R Z7682 u24 24),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z300,Z4696,Z300,Z300⟩,⟨(R u26 Z1427 26),(R (R Z6278 u16 16) u80 80),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2224 43),(R (R Z7348 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3080 124),(R Z7842 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u45 Z631 45),Z5262,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1608,Z6654,Z1608,Z1608⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7430 u24 24),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3327⟩,⟨⟨Z1005,(R (R (R Z5417 u62 62) u84 84) u126 126),Z1005,Z1005⟩,⟨Z1841,(R (R Z7057 u16 16) u80 80),Z1841,Z1841⟩,⟨(R u113 Z2602 113),(R Z7571 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4306 u62 62) u84 84) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z1315 26),Z5831,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2060,(R (R Z7293 u16 16) u80 80),Z2060,Z2060⟩,⟨Z2868,(R Z7722 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z434 65),(R Z4940 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1493,Z6332,Z1493,Z1493⟩,⟨(R u107 Z2241 107),(R (R Z7366 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z5297,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z6775 u16 16) u80 80),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7455,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3462⟩,⟨⟨Z1113,Z5665,Z1113,Z1113⟩,⟨Z1879,Z7097,Z1879,Z1879⟩,⟨(R u124 Z2662 124),(R Z7596 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4512,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1362,(R Z6026 u64 64),Z1362,Z1362⟩,⟨Z2086,(R (R Z7310 u16 16) u80 80),Z2086,Z2086⟩,⟨Z2887,Z7772,Z2887,Z2887⟩⟩,⟨⟨(R u43 Z519 43),Z5014,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1517,(R Z6458 u24 24),Z1517,Z1517⟩,⟨(R u107 Z2277 107),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5363 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1674 u80 80),Z6802,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2512 113),Z7480,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3564⟩,⟨⟨(R u87 Z1175 87),(R (R Z5715 u62 62) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 Z1931 109),Z7148,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R Z7629 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z4592,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1401,(R (R Z6234 u16 16) u80 80),Z1401,Z1401⟩,⟨Z2176,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2176,Z2176⟩,⟨(R u124 Z2986 124),(R Z7795 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z587 u16 16),(R Z5198 u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1578,(R Z6532 u64 64),Z1578,Z1578⟩,⟨(R u109 Z2319 109),Z7408,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z958 u23 23),(R (R (R Z5388 u62 62) u84 84) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1778,Z6849,Z1778,Z1778⟩,⟨(R u49 Z2529 49),Z7532,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3619⟩,⟨⟨(R u87 Z1191 87),Z5761,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u70 Z1984 70),(R (R Z7185 u16 16) u80 80),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2781 u126 126),(R Z7657 u24 24),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4246 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1301 u90 90),(R (R Z5805 u62 62) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2046,(R Z7247 u64 64),Z2046,Z2046⟩,⟨(R u87 Z2831 87),Z7688,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4704 u62 62) u126 126),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u124 Z1449 124),Z6296,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2228 107),(R (R Z7353 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5270,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1612 87),(R (R Z6748 u16 16) u80 80),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7434,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3393⟩,⟨⟨(R Z1068 u23 23),(R (R Z5479 u62 62) u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1856,(R (R Z7061 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2612 113),(R Z7575 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4362 u62 62) u126 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u26 Z1319 26),Z5843,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u8 Z2064 8),(R (R Z7297 u16 16) u80 80),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2874,Z7736,Z2874,Z2874⟩⟩,⟨⟨Z455,(R (R (R Z4950 u62 62) u84 84) u126 126),Z455,Z455⟩,⟨Z1499,(R Z6346 u64 64),Z1499,Z1499⟩,⟨(R u43 Z2246 43),(R (R Z7372 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3105⟩,⟨⟨Z724,Z5306,Z724,Z724⟩,⟨Z1652,Z6780,Z1652,Z1652⟩,⟨Z2482,Z7459,Z2482,Z2482⟩,Z3467⟩,⟨⟨Z1128,(R (R Z5678 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1883,(R Z7106 u64 64),Z1883,Z1883⟩,⟨(R Z2677 u84 84),Z7601,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3794⟩⟩,⟨⟨⟨Z139,(R (R Z4546 u62 62) u126 126),Z139,Z139⟩,⟨Z1382,(R (R Z6172 u16 16) u80 80),Z1382,Z1382⟩,⟨(R Z2097 u72 72),(R (R Z7316 u16 16) u80 80),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2891,Z7777,Z2891,Z2891⟩⟩,⟨⟨(R u107 Z545 107),Z5032,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1521,(R Z6470 u24 24),Z1521,Z1521⟩,⟨(R u45 Z2301 45),(R (R Z7393 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3238⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5372 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6817 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),(R Z7487 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3575⟩,⟨⟨(R u87 Z1179 87),(R (R Z5730 u62 62) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1955,(R Z7169 u64 64),Z1955,Z1955⟩,⟨Z2750,(R Z7639 u24 24),Z2750,Z2750⟩,Z3868⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4616 u62 62) u126 126),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1410,(R (R Z6242 u16 16) u80 80),Z1410,Z1410⟩,⟨Z2201,(R (R (R Z7335 u16 16) u24 24) u80 80),Z2201,Z2201⟩,⟨(R u43 Z3016 43),Z7805,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z594,(R Z5202 u84 84),Z594,Z594⟩,⟨Z1585,Z6564,Z1585,Z1585⟩,⟨(R u109 Z2323 109),Z7414,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u87 Z979 87),(R Z5393 u84 84),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1782,(R Z6855 u64 64),Z1782,Z1782⟩,⟨(R u113 Z2551 113),Z7536,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩,⟨⟨(R u87 Z1196 87),Z5769,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u70 Z1989 70),Z7191,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2786 u126 126),(R Z7664 u24 24),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4268 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1306,(R (R Z5816 u62 62) u126 126),Z1306,Z1306⟩,⟨Z2050,(R Z7256 u64 64),Z2050,Z2050⟩,⟨Z2840,Z7697,Z2840,Z2840⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4715 u62 62) u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1467,Z6306,Z1467,Z1467⟩,⟨(R u107 Z2233 107),(R (R Z7357 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u109 Z659 109),(R (R Z5275 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1616 87),(R (R Z6766 u16 16) u80 80),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7443 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3399⟩,⟨⟨Z1077,(R (R Z5501 u62 62) u126 126),Z1077,Z1077⟩,⟨Z1864,(R (R Z7065 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u113 Z2617 113),Z7584,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4474,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1323 26),(R (R Z5855 u62 62) u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u8 Z2068 8),(R (R Z7301 u16 16) u80 80),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2879,(R Z7740 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z486 78),Z4992,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1505,Z6364,Z1505,Z1505⟩,⟨(R u107 Z2269 107),(R (R Z7377 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5325 u62 62) u84 84) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1658,Z6785,Z1658,Z1658⟩,⟨(R u49 Z2495 49),Z7464,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3500⟩,⟨⟨(R u70 Z1133 70),(R (R Z5696 u62 62) u126 126),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1887,Z7129,Z1887,Z1887⟩,⟨(R u49 Z2694 49),(R Z7611 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4556,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1389,Z6196,Z1389,Z1389⟩,⟨(R Z2101 u72 72),(R (R Z7322 u16 16) u80 80),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u113 Z2924 113),Z7783,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z554 107),Z5041,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u78 Z1548 78),(R Z6478 u24 24),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2310 45),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3250⟩,⟨⟨(R u26 Z894 26),(R Z5376 u84 84),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1742,(R Z6823 u24 24),Z1742,Z1742⟩,⟨(R u113 Z2520 113),(R Z7500 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3591⟩,⟨⟨(R u87 Z1183 87),Z5742,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z1967 u6 6),(R (R (R Z7176 u16 16) u24 24) u80 80),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2759 u62 62),(R Z7644 u24 24),(R Z2759 u62 62),(R Z2759 u62 62)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4642 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1414 26),(R (R Z6252 u16 16) u80 80),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2206,(R (R (R Z7339 u16 16) u24 24) u80 80),Z2206,Z2206⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7814 u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z607,(R (R Z5220 u62 62) u126 126),Z607,Z607⟩,⟨(R u87 Z1600 87),(R Z6598 u64 64),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2327 109),(R Z7422 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3314 u126 126)⟩,⟨⟨Z991,(R Z5399 u84 84),Z991,Z991⟩,⟨(R u107 Z1818 107),Z6869,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),(R Z7545 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3672⟩,⟨⟨(R u87 Z1200 87),(R (R Z5777 u62 62) u126 126),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2017,(R Z7201 u64 64),Z2017,Z2017⟩,⟨(R Z2810 u23 23),(R Z7673 u24 24),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z4118⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28336 ok28336)
