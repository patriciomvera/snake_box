import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s37586 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 57349) (lf 57349)) (node (lf 15100813457) (lf 1135023667417153620) (lf 15100813457) (lf 15100813457)) (node (lf 117111478853765) (lf 9298059832039456702516) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 747674507178983436) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9740205152082650513412) (lf 3195235) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128105521160359) (lf 9371864802941729341456) (lf 128105521160359) (lf 128105521160359)) (node (lf 14832738501) (lf 950350789967396872) (lf 14832738501) (lf 14832738501)) (node (lf 16980484301) (lf 11409817642) (lf 16980484301) (lf 16980484301))) (node (node (lf 9961593097067841052678) (lf 954842291477438480) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 35737416572945) (lf 954876376337989660) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777863) (lf 17181696160) (lf 1777863) (lf 1777863)) (node (lf 1135041812513849524) (lf 9002839863767970807850) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 188435) (lf 1008913530189774888) (lf 188435) (lf 188435)) (node (lf 12416622761) (lf 7822194198753371848744) (lf 12416622761) (lf 12416622761)) (node (lf 14832804045) (lf 140753059340392) (lf 14832804045) (lf 14832804045)) (lf 17249050817))) (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 954842291477118992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794375) (lf 7822320312737077985344) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 107761535320076) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 3211631) (lf 1006739467) (lf 1006739467)) (node (lf 1417387) (lf 1008893184392282140) (lf 1417387) (lf 1417387)) (node (lf 131405532717199) (lf 122606285062156) (lf 131405532717199) (lf 131405532717199)) (node (lf 1958119) (lf 15570567272) (lf 1958119) (lf 1958119))) (node (node (lf 9346855575561) (lf 98966985670684) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 9297915704756752678942) (lf 29140480991253) (lf 29140480991253)) (node (lf 729173) (lf 950360687585460262) (lf 729173) (lf 729173)) (node (lf 8389615723) (lf 15570108464) (lf 8389615723) (lf 8389615723))) (node (node (lf 14564139157) (lf 1144021519279570988) (lf 14564139157) (lf 14564139157)) (node (lf 4362592287) (lf 7822320299542938452008) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818520) (lf 10738532360) (lf 193520556818520) (lf 193520556818520)) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3424585) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 7527028265980833103888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512069) (lf 9298167925027583557696) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 1098966279539032078) (lf 1925227) (lf 1925227))) (node (node (lf 42332338626571) (lf 3219847) (lf 42332338626571) (lf 42332338626571)) (node (lf 59926672416805) (lf 918828887084204060) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679505) (lf 1004392886386851854) (lf 1679505) (lf 1679505)) (node (lf 2105577) (lf 8560036937906308562980) (lf 2105577) (lf 2105577))) (node (node (lf 10805715085) (lf 878294296917508126) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025317) (lf 8264952079822667284510) (lf 134702591025317) (lf 134702591025317)) (node (lf 614427) (lf 1826864) (lf 614427) (lf 614427)) (node (lf 1711436586065690716) (lf 107764488110136) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10671579283) (lf 918841539252813888) (lf 10671579283) (lf 10671579283)) (node (lf 35738356228145) (lf 7527136367765052981292) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925351) (lf 855758700152225800) (lf 1925351) (lf 1925351)) (lf 3277077))) (node (node (node (lf 4765048839) (lf 3539285) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999399) (lf 8264952072126085890064) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772262603) (lf 9371954907919625748556) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 140747420860436) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 79169333723152) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040419495) (lf 927847081589604380) (lf 16040419495) (lf 16040419495)) (node (lf 102762089264516544363790356) (lf 14966489108) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329415253) (lf 8707718976887310499876) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46731190509573) (lf 1008893184392323102) (lf 46731190509573) (lf 46731190509573)) (node (lf 1396149973103820838) (lf 9298077834343338311710) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 2056347) (lf 15571083368) (lf 2056347) (lf 2056347)) (node (lf 1720444884831944766) (lf 129757942218856) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 88521357615255) (lf 954873085252239432) (lf 88521357615255) (lf 88521357615255)) (node (lf 581699) (lf 8265069181109560524844) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 9002650696090946486284) (lf 7852630117) (lf 7852630117)) (lf 3227941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326257) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 1144037463741677664) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 9298077846437966217268) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 93467883945996) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004103) (lf 3342691) (lf 13490004103) (lf 13490004103)) (node (lf 128104447385737) (lf 9371900831738748370960) (lf 128104447385737) (lf 128104447385737)) (node (lf 14832738445) (lf 950357387037261832) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590573) (lf 134151156957232) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731956871) (lf 1134986279256612880) (lf 9731956871) (lf 9731956871)) (node (lf 1369129474381414416) (lf 1008922871206674460) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 2023635) (lf 122606552743972) (lf 2023635) (lf 2023635)) (node (lf 17114783987) (lf 130853293113386) (lf 17114783987) (lf 17114783987))) (node (node (lf 1302679) (lf 864785690750451747) (lf 1302679) (lf 1302679)) (node (lf 16845889715) (lf 7084360464600666636328) (lf 16845889715) (lf 16845889715)) (node (lf 794719) (lf 6124949611188743929864) (lf 794719) (lf 794719)) (lf 3162371))) (node (node (node (lf 872488965) (lf 3473729) (lf 872488965) (lf 872488965)) (node (lf 95119098552453) (lf 6198817656675055681552) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486430125394151096454) (lf 7600977398250670227520) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274537) (lf 134149814779916) (lf 7047274537) (lf 7047274537))) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 810740295393411100) (lf 15772000427) (lf 15772000427)) (node (lf 15101190349) (lf 1004396184787566604) (lf 15101190349) (lf 15101190349)) (node (lf 17114718443) (lf 2097312) (lf 17114718443) (lf 17114718443))) (node (node (lf 1224988445433233416) (lf 109962102112284) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 7379472335485979164702) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101272277) (lf 1044951123167608870) (lf 15101272277) (lf 15101272277)) (node (lf 16980599027) (lf 2097200) (lf 16980599027) (lf 16980599027))) (node (node (lf 828750302433935496) (lf 918841538447507508) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1432213955031851038) (lf 9298113868637915480104) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 843877) (lf 6125057697579801018376) (lf 843877) (lf 843877)) (lf 3293453))) (node (node (node (lf 13221601413) (lf 3391821) (lf 13221601413) (lf 13221601413)) (node (lf 15503532199) (lf 9371702673355143708688) (lf 15503532199) (lf 15503532199)) (node (lf 13490495625) (lf 9371864833728054919240) (lf 13490495625) (lf 13490495625)) (node (lf 7315742763) (lf 9529851918) (lf 7315742763) (lf 7315742763))) (node (node (lf 42334217707533) (lf 3441021) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 1135001672419213340) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008919579920498832) (lf 1004403881503293454) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8255332403) (lf 855774093315014692) (lf 8255332403) (lf 8255332403))) (node (node (lf 1543675923) (lf 878296495940796446) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319140) (lf 7527136360068471586846) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810643) (lf 14161428530) (lf 1810643) (lf 1810643)) (node (lf 141304224719069) (lf 17181376568) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269899) (lf 1008911876090232867) (lf 1269899) (lf 1269899)) (node (lf 1441187619047669808) (lf 9298023798844391161900) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990891) (lf 101164197019656) (lf 1990891) (lf 1990891)) (lf 3440925))) (node (node (node (lf 10134610055) (lf 3490135) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128485) (lf 7527136352371890192400) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551710733) (lf 9371954909019137376334) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788191944845590572) (lf 134150351650836) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7527046280383705464964) (lf 878296495001272336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819161231) (lf 1144019866924613660) (lf 12819161231) (lf 12819161231)) (node (lf 9003002018649834406084) (lf 122606553661476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852564565) (lf 828753594659766310) (lf 7852564565) (lf 7852564565))) (node (node (lf 10182981059645083369476) (lf 1134993975837745182) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515577) (lf 9298086841542593069086) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 15973736558) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106334) (lf 134156257230956) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8191075032088930599054) (lf 927853686511222860) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 9298113870836938735660) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 738678309214519308) (lf 7852564517) (lf 7852564517)) (lf 3162407)))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 1144052856904466556) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 8265096207105371308084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 1044912086343614476) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342520453) (lf 3309929) (lf 11342520453) (lf 11342520453)) (node (lf 1044928033423917192) (lf 756691601501437980) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854107422429315212) (lf 1044951121154342920) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 12349341752) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955787) (lf 1144021517400522768) (lf 113810124955787) (lf 113810124955787)) (node (lf 11289920812058490978322) (lf 1144037459110920220) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1826967) (lf 950363985986175012) (lf 1826967) (lf 1826967)) (node (lf 7047159865) (lf 11945787440) (lf 7047159865) (lf 7047159865))) (node (node (lf 10805764245) (lf 918841537910636588) (lf 10805764245) (lf 10805764245)) (node (lf 16845791403) (lf 9371756729744811786280) (lf 16845791403) (lf 16845791403)) (node (lf 1843423) (lf 1152998479547695112) (lf 1843423) (lf 1843423)) (lf 3260675))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 7526983229984559317008) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 9371864829330008408128) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 1153049057351761932) (lf 15638257865) (lf 15638257865))) (node (node (lf 10403045515) (lf 3375481) (lf 10403045515) (lf 10403045515)) (node (lf 1417261) (lf 927833887449874460) (lf 1417261) (lf 1417261)) (node (lf 1695945) (lf 14161117196) (lf 1695945) (lf 1695945)) (node (lf 17248936173) (lf 1098986071956291652) (lf 17248936173) (lf 17248936173))) (node (node (lf 79724190736521) (lf 116559171977244) (lf 79724190736521) (lf 79724190736521)) (node (lf 11363716797751741415444) (lf 8264916051025648255006) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1777865) (lf 14966669354) (lf 1777865) (lf 1777865)) (node (lf 17114816747) (lf 1062977062656868400) (lf 17114816747) (lf 17114816747))) (node (node (lf 972878685320429704) (lf 1135006070465789987) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953575583) (lf 9372080988917983051816) (lf 12953575583) (lf 12953575583)) (node (lf 942187) (lf 8560027915313891016712) (lf 942187) (lf 942187)) (lf 3375377))) (node (node (node (lf 7231862348606289805445) (lf 3408207) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 8264916043329066860560) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638012041) (lf 9298167929425630068808) (lf 15638012041) (lf 15638012041)) (node (lf 16040960235) (lf 129751902421006) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119165653132) (lf 918833285130780700) (lf 95119165653132) (lf 95119165653132)) (node (lf 1745107) (lf 1044957718626762766) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 101166076067876) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 878307491057238046) (lf 10403094675) (lf 10403094675)) (node (lf 4228325427) (lf 9298023791147809767454) (lf 4228325427) (lf 4228325427)) (node (lf 1827019) (lf 1044957721445335096) (lf 1827019) (lf 1827019)) (node (lf 1153060609606975724) (lf 1153029269094957112) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1279072873654468620) (lf 1135012670153392192) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 141300197744801) (lf 8265042159511796252716) (lf 141300197744801) (lf 141300197744801)) (node (lf 1990819) (lf 107761266884616) (lf 1990819) (lf 1990819)) (lf 3359007))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061833) (lf 9298023783451228373008) (lf 31339370061833) (lf 31339370061833)) (node (lf 12249124504285601153036) (lf 9372081013107238862932) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726093) (lf 11007164452) (lf 15906726093) (lf 15906726093))) (node (node (lf 1171471) (lf 864770297789153296) (lf 1171471) (lf 1171471)) (node (lf 104465014505614) (lf 1008916274136809500) (lf 104465014505614) (lf 104465014505614)) (node (lf 9003002017000365523092) (lf 14966587440) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 8560118003799113007142) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295408787) (lf 1144003926154002462) (lf 14295408787) (lf 14295408787)) (node (lf 4362543145) (lf 9371900839435329765406) (lf 4362543145) (lf 4362543145)) (node (lf 8389369941) (lf 2097363) (lf 8389369941) (lf 8389369941)) (node (lf 9408965512754617893054) (lf 1153029269497610302) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140077751713934) (lf 1135019269370642508) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 55531042054213) (lf 9372080991117006307372) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241477) (lf 10738565132) (lf 15638241477) (lf 15638241477)) (lf 3326247)))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 810727101253779472) (lf 1351717) (lf 1351717)) (node (lf 4899528711) (lf 9371954894725486215220) (lf 4899528711) (lf 4899528711)) (node (lf 16577847527) (lf 101164465455116) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261177481) (lf 3244397) (lf 110512261177481) (lf 110512261177481)) (node (lf 1342096881098178570) (lf 900806791724777500) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 12322920488879339945998) (lf 140752454746120) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1648378493627318350) (lf 1098979474886524984) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 13892706439) (lf 92369915805724) (lf 13892706439) (lf 13892706439)) (node (lf 1089970077883973778) (lf 7084306415907579953182) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9076798002143725928598) (lf 140751649669156) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 206715166064696) (lf 1044936275599491120) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 10805747849) (lf 1008913530458210348) (lf 10805747849) (lf 10805747849)) (node (lf 137451705548954) (lf 7822284270745919422504) (lf 137451705548954) (lf 137451705548954)) (node (lf 1843297) (lf 1153002877594271752) (lf 1843297) (lf 1843297)) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 9371657637358869921808) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12101532535098123534404) (lf 9371873836529263165504) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15638241449) (lf 1153055654421626892) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624500363) (lf 3473785) (lf 13624500363) (lf 13624500363)) (node (lf 24741897609229) (lf 1144006672784883740) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679561) (lf 1071979316256817164) (lf 1679561) (lf 1679561)) (node (lf 2105583) (lf 140753864228980) (lf 2105583) (lf 2105583))) (node (node (lf 9731956873) (lf 138549404860444) (lf 9731956873) (lf 9731956873)) (node (lf 99517816152213) (lf 7379508364282998194206) (lf 99517816152213) (lf 99517816152213)) (node (lf 680011) (lf 122607894986800) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 129754318340146) (lf 2072701) (lf 2072701))) (node (node (lf 1946378259) (lf 1144021519816441908) (lf 1946378259) (lf 1946378259)) (node (lf 2089151) (lf 8264952087519248678956) (lf 2089151) (lf 2089151)) (node (lf 1925349) (lf 8560036922513145774088) (lf 1925349) (lf 1925349)) (lf 3522833))) (node (node (node (lf 4764803079) (lf 3391829) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061863) (lf 7379508356586416799760) (lf 31339370061863) (lf 31339370061863)) (node (lf 7181279307) (lf 8265096220299510841420) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 10738630676) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 3473791) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062944631225090188) (lf 1135006070465789980) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 950350790772703252) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 127554355527716) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 954849988058570782) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228325399) (lf 9298059819944828796958) (lf 4228325399) (lf 4228325399)) (node (lf 2056403) (lf 14966833214) (lf 2056403) (lf 2056403)) (node (lf 1153060609204256988) (lf 127556503011396) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10551960982613777399830) (lf 1144019866924638272) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441922720) (lf 7822338316140471222316) (lf 140750441922720) (lf 140750441922720)) (node (lf 7315726437) (lf 17180983304) (lf 7315726437) (lf 7315726437)) (lf 3490079))) (node (node (node (lf 40133315338245) (lf 3490145) (lf 40133315338245) (lf 40133315338245)) (node (lf 101716168335525) (lf 9298059812248247402512) (lf 101716168335525) (lf 101716168335525)) (node (lf 15906480331) (lf 950340894362599432) (lf 15906480331) (lf 15906480331)) (node (lf 130307900154029) (lf 11141382182) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43432789811215) (lf 918841536031588368) (lf 43432789811215) (lf 43432789811215)) (node (lf 130854635749518) (lf 954875276826345500) (lf 130854635749518) (lf 130854635749518)) (node (lf 581655) (lf 1826976) (lf 581655) (lf 581655)) (node (lf 139104664330421) (lf 130853024677926) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295670933) (lf 918841537642201128) (lf 14295670933) (lf 14295670933)) (node (lf 3825639465) (lf 6641602578033813061672) (lf 3825639465) (lf 3825639465)) (node (lf 8389369885) (lf 1098994320709419076) (lf 8389369885) (lf 8389369885)) (lf 17249067233)) (node (node (lf 106113677910161) (lf 1008919579315667022) (lf 106113677910161) (lf 106113677910161)) (node (lf 97926681115941660810297348) (lf 7822284277342989189172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 140748226920460) (lf 15906676901) (lf 15906676901)) (lf 3260715))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 90117) (lf 90117)) (node (lf 15101075617) (lf 1144030866671910996) (lf 15101075617) (lf 15101075617)) (node (lf 125908377247941) (lf 9371846808334429126708) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 91268860657676) (lf 1892455) (lf 1892455))) (node (node (lf 9731907719) (lf 3228003) (lf 9731907719) (lf 9731907719)) (node (lf 128104447402121) (lf 7822347307946563190800) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906480325) (lf 1004393985495842824) (lf 15906480325) (lf 15906480325)) (node (lf 16980484269) (lf 1044928582776586282) (lf 16980484269) (lf 16980484269))) (node (node (lf 87420906365067) (lf 954870333050617872) (lf 87420906365067) (lf 87420906365067)) (node (lf 11215908654132547092496) (lf 1008919572671741980) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2023641) (lf 950350791846445092) (lf 2023641) (lf 2023641)) (node (lf 1103514964915290292) (lf 107763548586026) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 253975) (lf 1134999473396146216) (lf 253975) (lf 253975)) (node (lf 12953526441) (lf 8264916056523206393896) (lf 12953526441) (lf 12953526441)) (node (lf 16980353237) (lf 1099008065611399276) (lf 16980353237) (lf 16980353237)) (lf 141304224555201))) (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 1008885487810871312) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512007) (lf 8265042170506912530496) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 127552744914956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885787659) (lf 3244399) (lf 2885787659) (lf 2885787659)) (node (lf 11611234443) (lf 1134993975837704220) (lf 11611234443) (lf 11611234443)) (node (lf 131405532684431) (lf 1004392886252634124) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718415) (lf 15839002732) (lf 17114718415) (lf 17114718415))) (node (node (lf 26939175854093) (lf 107214463729692) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412517) (lf 9371702681051725103134) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288969) (lf 1004403883113906214) (lf 6510288969) (lf 6510288969)) (node (lf 8523833459) (lf 15838576688) (lf 8523833459) (lf 8523833459))) (node (node (lf 12416458889) (lf 864790095440904244) (lf 12416458889) (lf 12416458889)) (node (lf 8523358271) (lf 7822338313941447966760) (lf 8523358271) (lf 8523358271)) (node (lf 15101304993) (lf 1044923083607834632) (lf 15101304993) (lf 15101304993)) (lf 3178765))) (node (node (node (lf 13221568645) (lf 3457353) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 7822176171160722800656) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 9371954901322555981888) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 140748226936846) (lf 7449976939) (lf 7449976939))) (node (node (lf 15944059559941) (lf 3375485) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926672416781) (lf 927836086473162780) (lf 59926672416781) (lf 59926672416781)) (node (lf 1843401) (lf 1004393985898496014) (lf 1843401) (lf 1843401)) (node (lf 140753462198504) (lf 93469494558756) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10805715081) (lf 774706000279396382) (lf 10805715081) (lf 10805715081)) (node (lf 134702591025301) (lf 9297969747952281223198) (lf 134702591025301) (lf 134702591025301)) (node (lf 1007643) (lf 127558314950704) (lf 1007643) (lf 1007643)) (node (lf 1711436585663037532) (lf 127555697705016) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10671579275) (lf 927848738507571264) (lf 10671579275) (lf 10671579275)) (node (lf 1441187619047669808) (lf 7600923344060025405484) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 1044909887320358920) (lf 1990887) (lf 1990887)) (lf 3326229))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 9297969740255699828752) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 9372081008709192351820) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478765) (lf 97866467393556) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112711552835717) (lf 107212047613968) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819193999) (lf 954868679756480540) (lf 12819193999) (lf 12819193999)) (node (lf 102762974726248130400632852) (lf 950363984912433172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566565) (lf 1153051257985663012) (lf 8389566565) (lf 8389566565))) (node (node (lf 46732801187861) (lf 1008895937332641822) (lf 46732801187861) (lf 46732801187861)) (node (lf 1396149973103820822) (lf 9371864810638310735902) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 9224371956932425629850) (lf 15839420524) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1720444884026638398) (lf 130857453863016) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 88521357615247) (lf 1008916280780783688) (lf 88521357615247) (lf 88521357615247)) (node (lf 1614019) (lf 9298086849239174463532) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1152999579327774732) (lf 7315693637) (lf 7315693637)) (lf 3260709)))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 1144052852273938467) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 9371864822732938641460) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 828739301008605196) (lf 7449927751) (lf 7449927751))) (node (node (lf 110512261111943) (lf 3178857) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160329) (lf 9298167898639304491024) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906480269) (lf 1004403881100640264) (lf 15906480269) (lf 15906480269)) (node (lf 130307497500845) (lf 17181179952) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671497359) (lf 1135014318145765392) (lf 10671497359) (lf 10671497359)) (node (lf 1369129474381381648) (lf 1135023662652096540) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1728663) (lf 1004403882979688484) (lf 1728663) (lf 1728663)) (node (lf 17114783975) (lf 134151828045866) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237127) (lf 864785697394393132) (lf 1237127) (lf 1237127)) (node (lf 12819194011) (lf 7822230227550390878248) (lf 12819194011) (lf 12819194011)) (node (lf 778319) (lf 630578717843881992) (lf 778319) (lf 778319)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (node (lf 125905692598437) (lf 6346391609265000529936) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 7822338327135587500096) (lf 1646665) (lf 1646665)) (node (lf 7047258185) (lf 17181016076) (lf 7047258185) (lf 7047258185))) (node (node (lf 10403029131) (lf 3359091) (lf 10403029131) (lf 10403029131)) (node (lf 1400971) (lf 864783491727163420) (lf 1400971) (lf 1400971)) (node (lf 1695949) (lf 122604942131212) (lf 1695949) (lf 1695949)) (node (lf 17114718439) (lf 1044942876427747396) (lf 17114718439) (lf 17114718439))) (node (node (lf 1225005488064806924) (lf 109964249595932) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 64325255864341) (lf 7527046288075924013086) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564368585) (lf 1044957720237375526) (lf 14564368585) (lf 14564368585)) (node (lf 16980599019) (lf 1062953972912341040) (lf 16980599019) (lf 16980599019))) (node (node (lf 972865490509791368) (lf 927848737702264884) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1581247) (lf 9371900844932887904296) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 738665108900970504) (lf 876645) (lf 876645)) (lf 3326221))) (node (node (node (lf 11074183301) (lf 3457357) (lf 11074183301) (lf 11074183301)) (node (lf 15503515783) (lf 6641602564839673528336) (lf 15503515783) (lf 15503515783)) (node (lf 128106595131529) (lf 8265096218100487585864) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255299691) (lf 140747018207246) (lf 8255299691) (lf 8255299691))) (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 1144008871808172060) (lf 130303739125925) (lf 130303739125925)) (node (lf 696403) (lf 14161133582) (lf 696403) (lf 696403)) (node (lf 13651140117478999998514) (lf 1044925280483147812) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 1812111379) (lf 878300893987373086) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319124) (lf 7600923336363444011038) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810635) (lf 14161477688) (lf 1810635) (lf 1810635)) (node (lf 141304224653533) (lf 1153025970560024632) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1279038238836817932) (lf 1008911880586788928) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926222979120) (lf 9371810775139363586092) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925315) (lf 8560117987306438590472) (lf 1925315) (lf 1925315)) (lf 3473693))) (node (node (node (lf 11208351879) (lf 3359067) (lf 11208351879) (lf 11208351879)) (node (lf 31338833158153) (lf 7600923328666862616592) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551661581) (lf 9372081009808703979598) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 17181081620) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 918828891648401546) (lf 878300893047848976) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040583335) (lf 918844280247222300) (lf 16040583335) (lf 16040583335)) (node (lf 8117540287063797563540) (lf 122606687879206) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852433461) (lf 11140464678) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840616371454885892) (lf 1134996726899245086) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543157) (lf 9371873817837565493278) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 16376291444) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099733975230) (lf 17181802604) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140627843104918) (lf 954875282128011340) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 9371900847131911159852) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 765699906978791436) (lf 6778560549) (lf 6778560549)) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3326259) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 711647907975233552) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 9298113875234985246772) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 140746883989516) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004101) (lf 3342697) (lf 13490004101) (lf 13490004101)) (node (lf 1044936279962468488) (lf 774706000279355420) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695823) (lf 1062965519663857672) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 855785095008075832) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13892706443) (lf 86863767650332) (lf 13892706443) (lf 13892706443)) (node (lf 12148170899) (lf 1144052852273938460) (lf 12148170899) (lf 12148170899)) (node (lf 2023623) (lf 1044951123033391140) (lf 2023623) (lf 2023623)) (node (lf 206715971502168) (lf 12348489776) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 12416376981) (lf 927848737165393964) (lf 12416376981) (lf 12416376981)) (node (lf 104465551409306) (lf 7379562412976084877352) (lf 104465551409306) (lf 104465551409306)) (node (lf 1827023) (lf 720654014831771656) (lf 1827023) (lf 1827023)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 3195205) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 7822131135164449013776) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 7822347334334842257472) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257833) (lf 9003074034455920082956) (lf 15638257833) (lf 15638257833))) (node (node (lf 11476787339) (lf 3408249) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131685) (lf 954855485616750620) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843407) (lf 14966423564) (lf 1843407) (lf 1843407)) (node (lf 1958125) (lf 140750643003460) (lf 1958125) (lf 1958125))) (node (node (lf 88520417992845) (lf 116561319460892) (lf 88520417992845) (lf 88520417992845)) (node (lf 101716973740197) (lf 9297933719155262193694) (lf 101716973740197) (lf 101716973740197)) (node (lf 761931) (lf 1004410480452206634) (lf 761931) (lf 761931)) (node (lf 2089211) (lf 1071984262045827120) (lf 2089211) (lf 2089211))) (node (node (lf 972878685320413320) (lf 1135006070465912884) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 17114341567) (lf 7084360466799689891884) (lf 17114341567) (lf 17114341567)) (node (lf 942147) (lf 747672308155727880) (lf 942147) (lf 942147)) (lf 3408145))) (node (node (node (lf 1105927) (lf 3440975) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 9297933711458680799248) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262138234951729288) (lf 9371954905720602493000) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 134149948997646) (lf 16846266603) (lf 16846266603))) (node (node (lf 81000834017453136398098442) (lf 3383707) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129753983303844) (lf 927840484519739420) (lf 129753983303844) (lf 129753983303844)) (node (lf 1728707) (lf 1098994317085540366) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 8560118002699601379364) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 900827138461597726) (lf 12013707411) (lf 12013707411)) (node (lf 3825623079) (lf 9371810767442782191646) (lf 3825623079) (lf 3825623079)) (node (lf 2056415) (lf 1062965522885083192) (lf 2056415) (lf 2056415)) (node (lf 1153060609606975708) (lf 1153049060304551992) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1279072873654419468) (lf 1135014321366990912) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 141300197695649) (lf 9298059827641410191404) (lf 141300197695649) (lf 141300197695649)) (node (lf 1597603) (lf 127552476479496) (lf 1597603) (lf 1597603)) (lf 3408159))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728186064937) (lf 9371810759746200797200) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939107644646129676) (lf 9372081019704308629600) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726061) (lf 1044925284241702948) (lf 15906726061) (lf 15906726061))) (node (node (lf 43431850270731) (lf 878307490117713936) (lf 43431850270731) (lf 43431850270731)) (node (lf 130854635782310) (lf 1135017065582231580) (lf 130854635782310) (lf 130854635782310)) (node (lf 729159) (lf 122607895838776) (lf 729159) (lf 729159)) (node (lf 134706483601589) (lf 107763280150566) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283283) (lf 1144021518340046878) (lf 117110136283283) (lf 117110136283283)) (node (lf 532537) (lf 9298167906335885885470) (lf 532537) (lf 532537)) (node (lf 6241820701) (lf 2097247) (lf 6241820701) (lf 6241820701)) (lf 17249067261)) (node (node (lf 10805829777) (lf 1144026466477916236) (lf 10805829777) (lf 10805829777)) (node (lf 46734143692805) (lf 7379562419573154644020) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241445) (lf 882793497290637324) (lf 15638241445) (lf 15638241445)) (lf 3162411)))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 864770297587531792) (lf 29140078370853) (lf 29140078370853)) (node (lf 6912860231) (lf 9372080995515052818484) (lf 6912860231) (lf 6912860231)) (node (lf 16040911047) (lf 8781478918390379118604) (lf 16040911047) (lf 16040911047))) (node (node (lf 13490266249) (lf 3309933) (lf 13490266249) (lf 13490266249)) (node (lf 1342130966025822242) (lf 918821190502694940) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 12322920488879339913230) (lf 1004380791624548364) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17114718443) (lf 140749837697080) (lf 17114718443) (lf 17114718443))) (node (node (lf 13892837519) (lf 107213658325020) (lf 13892837519) (lf 13892837519)) (node (lf 1482805) (lf 7527028273677414498334) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 140752454975524) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 140749836845104) (lf 2056315) (lf 2056315))) (node (node (lf 12416458901) (lf 1135001675037114412) (lf 12416458901) (lf 12416458901)) (node (lf 137450900242586) (lf 8265006128515753967656) (lf 137450900242586) (lf 137450900242586)) (node (lf 1585320401457348696) (lf 738678308946083848) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 6346436645261274316816) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12101460469257547055112) (lf 8265096213702441074752) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 128108474212521) (lf 738678309348737038) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 810742494416699420) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758963857) (lf 1099000914021089292) (lf 13758963857) (lf 13758963857)) (node (lf 17248919785) (lf 747687701318516772) (lf 17248919785) (lf 17248919785))) (node (node (lf 10805715087) (lf 138551552344092) (lf 10805715087) (lf 10805715087)) (node (lf 134702322573477) (lf 7527082316872943042590) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007699) (lf 679984) (lf 1007699) (lf 1007699)) (node (lf 14020088513050675347548) (lf 134152364916786) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1946378251) (lf 900825489529700416) (lf 1946378251) (lf 1946378251)) (node (lf 17114325151) (lf 9297969755648862617644) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 93467615510536) (lf 1990885) (lf 1990885)) (lf 3178773))) (node (node (node (lf 2617368583) (lf 3424597) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663433) (lf 7527082309176361648144) (lf 26940786663433) (lf 26940786663433)) (node (lf 5167996939) (lf 9298113888429124780108) (lf 5167996939) (lf 5167996939)) (node (lf 16040943787) (lf 90169885884436) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787531) (lf 3506559) (lf 112709673787531) (lf 112709673787531)) (node (lf 129753983254668) (lf 1144013269854748700) (lf 129753983254668) (lf 129753983254668)) (node (lf 51132995510293) (lf 1004396185324437524) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566579) (lf 129753378816036) (lf 8389566579) (lf 8389566579))) (node (node (lf 1220629) (lf 954852741804097566) (lf 1220629) (lf 1220629)) (node (lf 4228276263) (lf 9371846796239801221150) (lf 4228276263) (lf 4228276263)) (node (lf 1728667) (lf 14161576004) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 129755526299716) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777399822) (lf 1144021520621748288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1153027620231119008) (lf 8265060173910305767468) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852597349) (lf 9002893888271801679880) (lf 7852597349) (lf 7852597349)) (lf 3522847))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 40134926016521) (lf 40134926016521)) (node (lf 92919941079177) (lf 9371846788543219826704) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980237) (lf 1004384089891045384) (lf 13758980237) (lf 13758980237)) (node (lf 16980484325) (lf 882796797167697958) (lf 16980484325) (lf 16980484325))) (node (node (lf 43432789794823) (lf 927848735286345744) (lf 43432789794823) (lf 43432789794823)) (node (lf 35737416605737) (lf 1008918473160097820) (lf 35737416605737) (lf 35737416605737)) (node (lf 12617996333166321254422) (lf 122608298491966) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 134705544077493) (lf 17181229094) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283269) (lf 927848736896958504) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543145) (lf 7084324435803647606824) (lf 4362543145) (lf 4362543145)) (node (lf 15101305045) (lf 140751649931332) (lf 15101305045) (lf 15101305045)) (lf 17249067201)) (node (node (lf 123705863954577) (lf 1135020368882270286) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926681115943859833552900) (lf 8265006135112823734324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 90169349013516) (lf 16443547845) (lf 16443547845)) (lf 3309867))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 90119) (lf 90119)) (node (lf 123708011454609) (lf 1135030264486920288) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747289221) (lf 7822338320538517733428) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 8560036924712169029644) (lf 7449944167) (lf 7449944167))) (node (node (lf 92918464454791) (lf 3260771) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168319113) (lf 8265096187314162008080) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758931085) (lf 1004396184519131144) (lf 13758931085) (lf 13758931085)) (node (lf 15906480301) (lf 1310768) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731956875) (lf 1008885487811190800) (lf 9731956875) (lf 9731956875)) (node (lf 1369129474381414440) (lf 1135020364117164060) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1777815) (lf 1004393987374891044) (lf 1777815) (lf 1777815)) (node (lf 9298262528114529304756) (lf 127554758180906) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 188423) (lf 1144021519011135528) (lf 188423) (lf 188423)) (node (lf 105565532881064) (lf 9297933724652820332584) (lf 105565532881064) (lf 105565532881064)) (node (lf 16980353229) (lf 1099008066416705644) (lf 16980353229) (lf 16980353229)) (lf 17248821441))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 1134986279256293392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893165191) (lf 9298059838636526469184) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 129751768203276) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3285391) (lf 2885804043) (lf 2885804043)) (node (lf 15772000427) (lf 1144001175226662940) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092016033906830) (lf 950350790235832332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2089199) (lf 15973220462) (lf 2089199) (lf 2089199))) (node (node (lf 26939175854089) (lf 105564055535644) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412501) (lf 6641602572536254922782) (lf 64324987412501) (lf 64324987412501)) (node (lf 794713) (lf 14161330214) (lf 794713) (lf 794713)) (node (lf 8523833451) (lf 15972810800) (lf 8523833451) (lf 8523833451))) (node (node (lf 14564139169) (lf 878307492533633076) (lf 14564139169) (lf 14564139169)) (node (lf 69823350956063) (lf 8265060171711282511912) (lf 69823350956063) (lf 69823350956063)) (node (lf 17248821409) (lf 1098966279136378888) (lf 17248821409) (lf 17248821409)) (lf 3195149))) (node (node (node (lf 10000375941) (lf 3539273) (lf 10000375941) (lf 10000375941)) (node (lf 10847144904496058220550) (lf 8264898028930557345808) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13490512009) (lf 9372081002112122585152) (lf 13490512009) (lf 13490512009)) (node (lf 8255283307) (lf 1153012773601722382) (lf 8255283307) (lf 8255283307))) (node (node (lf 24740957921293) (lf 3391869) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 954857684640038940) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646737) (lf 122605076348942) (lf 1646737) (lf 1646737)) (node (lf 1990771) (lf 828752495148138532) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 774708756708950046) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702322458773) (lf 9371756724247253647390) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 130856849883184) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224768245) (lf 129754720993336) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1302683) (lf 954868685058244672) (lf 1302683) (lf 1302683)) (node (lf 175926223028280) (lf 7822284272944942678060) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892547) (lf 1062924286098276360) (lf 1892547) (lf 1892547)) (lf 3375389))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061861) (lf 9371756716550672252944) (lf 31339370061861) (lf 31339370061861)) (node (lf 8634004080183119200394) (lf 9371900865823608832078) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792233005) (lf 101165002326036) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 774698310208405636) (lf 711647910458277904) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583339) (lf 1008911876090232860) (lf 16040583339) (lf 16040583339)) (node (lf 134705007206549) (lf 1044957719029415956) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566549) (lf 1153055656032239652) (lf 8389566549) (lf 8389566549))) (node (node (lf 10182836931262867980292) (lf 1008893184392585246) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1396146674166186006) (lf 7822347315643144585246) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1810525) (lf 15839518828) (lf 1810525) (lf 1810525)) (node (lf 141304358985975) (lf 17181769832) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 105014166282395) (lf 1135017070347386952) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630403) (lf 9371873825534146887724) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 81373255860236) (lf 7315693605) (lf 7315693605)) (lf 3309861)))) (node (node (node (node (lf 1138821) (lf 3195187) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 1144052854756982908) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 9298086853637220974644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 9395634188) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731907717) (lf 3211625) (lf 9731907717) (lf 9731907717)) (node (lf 828755251310133384) (lf 9371954874934276915216) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130305886822541) (lf 14161084424) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 11946688562) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13892722831) (lf 1144003925214478352) (lf 13892722831) (lf 13892722831)) (node (lf 11215908654132547092496) (lf 1144030862041055260) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1827015) (lf 14161313828) (lf 1827015) (lf 1827015)) (node (lf 139654554599654) (lf 17181261866) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 10671546515) (lf 864785690951942188) (lf 10671546515) (lf 10671546515)) (node (lf 16845889707) (lf 8264952085320225423400) (lf 16845889707) (lf 16845889707)) (node (lf 1040479) (lf 76974940848136) (lf 1040479) (lf 1040479)) (lf 3227907))) (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 6641539514444890226704) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259987013) (lf 8265060184905422045248) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047028777) (lf 8707718963693170966540) (lf 7047028777) (lf 7047028777))) (node (node (lf 11476770955) (lf 3391859) (lf 11476770955) (lf 11476770955)) (node (lf 1925291) (lf 900812289282998300) (lf 1925291) (lf 1925291)) (node (lf 13893214353) (lf 950357387305697292) (lf 13893214353) (lf 13893214353)) (node (lf 17114718415) (lf 1062957274937262148) (lf 17114718415) (lf 17114718415))) (node (node (lf 1225005488064806920) (lf 112163272884252) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 64324987297813) (lf 7600833264370896437278) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777877) (lf 122606955397162) (lf 1777877) (lf 1777877)) (node (lf 2072827) (lf 1044942872669356080) (lf 2072827) (lf 2072827))) (node (node (lf 972878685320429716) (lf 954870335466537012) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953575583) (lf 9298167911833444024360) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 6789140484234552836104) (lf 942181) (lf 942181)) (lf 3162383))) (node (node (node (lf 13221666949) (lf 3539277) (lf 13221666949) (lf 13221666949)) (node (lf 1035920284480454790) (lf 7084324422609508073488) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638143177) (lf 9298113886230101524552) (lf 15638143177) (lf 15638143177)) (node (lf 7449960523) (lf 101164599672846) (lf 7449960523) (lf 7449960523))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 864790088797028380) (lf 130303739125901) (lf 130303739125901)) (node (lf 680003) (lf 14966439950) (lf 680003) (lf 680003)) (node (lf 16577896691) (lf 140748494602276) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 864777994168983582) (lf 3422724115) (lf 3422724115)) (node (lf 1098977826827436180) (lf 7822284265248361283614) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056413) (lf 14966784056) (lf 2056413) (lf 2056413)) (node (lf 139104664527069) (lf 8707746009480191049784) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10478164980977407000588) (lf 1008911876090257472) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691389089) (lf 7527172396562072010796) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925283) (lf 1153022668803866632) (lf 1925283) (lf 1925283)) (lf 3490077))) (node (node (node (lf 13355835527) (lf 3391835) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999397) (lf 7822284257551779889168) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249124504285601153092) (lf 9298167936022699835476) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13429788191944442740780) (lf 765702107344224292) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 918828891447050372) (lf 864770297587589136) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040386703) (lf 927851479636181020) (lf 16040386703) (lf 16040386703)) (node (lf 9003002018649834406036) (lf 122606956314666) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329169461) (lf 1044926379994775590) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981059645553156100) (lf 1134993975838007326) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3825639465) (lf 8265096195010743402526) (lf 3825639465) (lf 3825639465)) (node (lf 6510321693) (lf 16376389748) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099197104318) (lf 17181818990) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8191210140627843104910) (lf 954875284275494988) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 55530505183301) (lf 9298167914032467279916) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906709733) (lf 87970325856268) (lf 15906709733) (lf 15906709733)) (lf 3227943)))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 756683904920027152) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 9371900851529957670964) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 97865930522636) (lf 15638257863) (lf 15638257863))) (node (node (lf 11342585993) (lf 3178861) (lf 11342585993) (lf 11342585993)) (node (lf 1044936279962452104) (lf 810734797835190300) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12322920488879339946054) (lf 1062972116733624328) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 69826438291535) (lf 882806692772347960) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671480967) (lf 89620801110044) (lf 10671480967) (lf 10671480967)) (node (lf 16308936883) (lf 6346436652957855711262) (lf 16308936883) (lf 16308936883)) (node (lf 1630359) (lf 1044957720103157796) (lf 1630359) (lf 1630359)) (node (lf 206715971502136) (lf 855785088431358000) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 12416458903) (lf 954870334929666092) (lf 12416458903) (lf 12416458903)) (node (lf 137451705614506) (lf 7527136365566029725736) (lf 137451705614506) (lf 137451705614506)) (node (lf 2089183) (lf 78074452492296) (lf 2089183) (lf 2089183)) (lf 3293443))) (node (node (node (lf 4630618117) (lf 3227973) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 8264852992934283558928) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 8265069192104676802624) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608430249) (lf 1153051256375050252) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131661) (lf 1008898681950502940) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695889) (lf 1004410478438940684) (lf 1695889) (lf 1695889)) (node (lf 17248936169) (lf 1062977066146562152) (lf 17248936169) (lf 17248936169))) (node (node (lf 9731956877) (lf 123156241842204) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 9371720695450234617886) (lf 101716973740181) (lf 101716973740181)) (node (lf 1007709) (lf 1071979318270083114) (lf 1007709) (lf 1007709)) (node (lf 2056435) (lf 140753863868464) (lf 2056435) (lf 2056435))) (node (node (lf 1269787) (lf 1135014320561684532) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 7379508371979579588652) (lf 140200686117023) (lf 140200686117023)) (node (lf 106994141370981130044981282) (lf 6789149491433807593480) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440913))) (node (node (node (lf 1006706695) (lf 3457359) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 9371720687753653223440) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 9372081006510169096264) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 17181032462) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017453136196747268) (lf 3408255) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062944631225090188) (lf 954862082686615580) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1990867) (lf 140752454795278) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 104464611000356) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 918841536971112478) (lf 12013723795) (lf 12013723795)) (node (lf 3825623063) (lf 7822320294045380313118) (lf 3825623063) (lf 3825623063)) (node (lf 1826971) (lf 1071972722139840568) (lf 1826971) (lf 1826971)) (node (lf 1153060609606910172) (lf 129755123646526) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1302559) (lf 1144019866924613667) (lf 1302559) (lf 1302559)) (node (lf 106115624272032) (lf 9371846803936382615596) (lf 106115624272032) (lf 106115624272032)) (node (lf 8929278100447367282850) (lf 129751499767816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440927))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 7822320286348798918672) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124504285601103884) (lf 1004379691844468744) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127639757) (lf 140748495519780) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 17043571204103) (lf 900827137522073616) (lf 17043571204103) (lf 17043571204103)) (node (lf 130853293572238) (lf 1144024264971190300) (lf 130853293572238) (lf 130853293572238)) (node (lf 729111) (lf 1310803) (lf 729111) (lf 729111)) (node (lf 139104664461525) (lf 127554489745446) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12147925125) (lf 864783498371137576) (lf 12147925125) (lf 12147925125)) (node (lf 466985) (lf 9371954882630858309662) (lf 466985) (lf 466985)) (node (lf 8389369933) (lf 2097375) (lf 8389369933) (lf 8389369933)) (lf 141304359002337)) (node (node (lf 12953329823) (lf 1144026468625399884) (lf 12953329823) (lf 12953329823)) (node (lf 46734412128261) (lf 7527136372163099492404) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 1044923083876270092) (lf 16443613413) (lf 16443613413)) (lf 3195179)))) (node (node (node (node (lf 1335435) (lf 3506487) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 900799095143366672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302181895) (lf 7527172407557188288576) (lf 5302181895) (lf 5302181895)) (node (lf 16040911015) (lf 1153022669072302092) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454313395251101828) (lf 3342701) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994736873683535806474) (lf 927828389891653660) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644899552838074382) (lf 1004384090159480844) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958123) (lf 12751994942) (lf 1958123) (lf 1958123))) (node (node (lf 7600770206283894702214) (lf 94568939094044) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339638579237) (lf 7822176178857304195102) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288981) (lf 1004396186532397094) (lf 6510288981) (lf 6510288981)) (node (lf 8523849851) (lf 12751192112) (lf 8523849851) (lf 8523849851))) (node (node (lf 14563942549) (lf 1135014320024813612) (lf 14563942549) (lf 14563942549)) (node (lf 1126004372394033306) (lf 9298023796645367906344) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1585320401457348696) (lf 747685508200841224) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227913))) (node (node (node (lf 9463472261) (lf 3375433) (lf 9463472261) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 6641584550441164013584) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12101532535098123534344) (lf 9298113881832055013440) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15638012073) (lf 87970460073998) (lf 15638012073) (lf 15638012073))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 864785690750451740) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843405) (lf 122606285078542) (lf 1843405) (lf 1843405)) (node (lf 1941737) (lf 6789149506826970382372) (lf 1941737) (lf 1941737))) (node (node (lf 88520417976457) (lf 139648916504604) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702322573461) (lf 7600869293167915466782) (lf 134702322573461) (lf 134702322573461)) (node (lf 679963) (lf 1728560) (lf 679963) (lf 679963)) (node (lf 1711436586065756268) (lf 17181327410) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2080595987) (lf 900827140743299136) (lf 2080595987) (lf 2080595987)) (node (lf 17114325151) (lf 9371756731943835041836) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 828737101985349640) (lf 1876163) (lf 1876163)) (lf 3195157))) (node (node (node (lf 4764852231) (lf 3473749) (lf 4764852231) (lf 4764852231)) (node (lf 57727649128487) (lf 7600869285471334072336) (lf 57727649128487) (lf 57727649128487)) (node (lf 7181295691) (lf 9371900864724097204300) (lf 7181295691) (lf 7181295691)) (node (lf 15772246187) (lf 93468420816916) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552835723) (lf 3539327) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819194023) (lf 900825483422728220) (lf 12819194023) (lf 12819194023)) (node (lf 64327135043605) (lf 950360686377500692) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679253) (lf 134151425392676) (lf 7852679253) (lf 7852679253))) (node (node (lf 46731190509587) (lf 954849988058832926) (lf 46731190509587) (lf 46731190509587)) (node (lf 3422871575) (lf 7822338308443889827870) (lf 3422871575) (lf 3422871575)) (node (lf 2056395) (lf 14966882372) (lf 2056395) (lf 2056395)) (node (lf 69827243663423) (lf 130855037943876) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 10551960982613777367054) (lf 918844288233209928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140750441873568) (lf 9298077842039919706156) (lf 140750441873568) (lf 140750441873568)) (node (lf 7047258181) (lf 720654015100207116) (lf 7047258181) (lf 7047258181)) (lf 3178789))) (node (node (node (lf 9740061023700435124228) (lf 3539297) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104447402149) (lf 8265060158517142978576) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871749) (lf 122606285029384) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 1044926383753330726) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961376916589078724614) (lf 954842291477176336) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 26941055115281) (lf 1135019264605519900) (lf 26941055115281) (lf 26941055115281)) (node (lf 1777875) (lf 127558315409512) (lf 1777875) (lf 1777875)) (node (lf 1135041812513980628) (lf 11408900138) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954862087049461892) (lf 954855485616971816) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288703145) (lf 7527046293573482151976) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101305037) (lf 1062977070374420584) (lf 15101305037) (lf 15101305037)) (lf 141304358772929)) (node (node (lf 123708011454623) (lf 1144027568137027662) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747322053) (lf 9298023803242437673012) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 7010501415318493364236) (lf 16443547813) (lf 16443547813)) (lf 3326251))))) (node (node (node (node (node (lf 155659) (lf 3309873) (lf 155659) (lf 155659)) (node (lf 1008911880453079184) (lf 1144037461594194016) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311429) (lf 8265060178308352278580) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274567) (lf 1153012773467504652) (lf 7047274567) (lf 7047274567))) (node (node (lf 11342520455) (lf 3309923) (lf 11342520455) (lf 11342520455)) (node (lf 128105521160357) (lf 9298113855443775946768) (lf 128105521160357) (lf 128105521160357)) (node (lf 15906611405) (lf 122604673695752) (lf 15906611405) (lf 15906611405)) (node (lf 139104127590605) (lf 127554087092272) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 87420906365063) (lf 1008913528579162128) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369121227708629008) (lf 1144027563506122780) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1728711) (lf 1004396186398179364) (lf 1728711) (lf 1728711)) (node (lf 1135041811574325428) (lf 129753781469226) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1237139) (lf 878300894926897196) (lf 1237139) (lf 1237139)) (node (lf 12819259563) (lf 9371720700947792756776) (lf 12819259563) (lf 12819259563)) (node (lf 1135030266232471756) (lf 720652915320127496) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 1157564759124213952))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 1143993478645252112) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503777927) (lf 9371846814931498893376) (lf 15503777927) (lf 15503777927)) (node (lf 7047274569) (lf 130851279847436) (lf 7047274569) (lf 7047274569))) (node (node (lf 5033287691) (lf 3342703) (lf 5033287691) (lf 5033287691)) (node (lf 11611234443) (lf 774711497837576220) (lf 11611234443) (lf 11611234443)) (node (lf 13893214409) (lf 1004393985764278284) (lf 13893214409) (lf 13893214409)) (node (lf 1958095) (lf 16375873652) (lf 1958095) (lf 1958095))) (node (node (lf 26939175837705) (lf 107215269134364) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638464533) (lf 7084324430306089467934) (lf 31339638464533) (lf 31339638464533)) (node (lf 729161) (lf 14966636582) (lf 729161) (lf 729161)) (node (lf 17114833147) (lf 16375513136) (lf 17114833147) (lf 17114833147))) (node (node (lf 14564139145) (lf 900827139937992756) (lf 14564139145) (lf 14564139145)) (node (lf 8523341855) (lf 9371864816135868874792) (lf 8523341855) (lf 8523341855)) (node (lf 9445746397716005191840) (lf 140748226887688) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3375437) (lf 11074117765) (lf 11074117765)) (node (lf 11342766215) (lf 9297915697060171284496) (lf 11342766215) (lf 11342766215)) (node (lf 15638012101) (lf 9298077857433082495048) (lf 15638012101) (lf 15638012101)) (node (lf 7315742795) (lf 93468018163726) (lf 7315742795) (lf 7315742795))) (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068532859376786243596) (lf 1008900880973791260) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1843345) (lf 950360685974847502) (lf 1843345) (lf 1843345)) (node (lf 7852679219) (lf 11006246948) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 774706001822973982) (lf 1204243) (lf 1204243)) (node (lf 828761849185206420) (lf 7379562407478526738462) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1827037) (lf 17181696048) (lf 1827037) (lf 1827037)) (node (lf 141304224719085) (lf 134152767569976) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269907) (lf 954870336271843392) (lf 1269907) (lf 1269907)) (node (lf 175926223028272) (lf 8265006130714777223212) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 140746615554056) (lf 1892515) (lf 1892515)) (lf 3391773))) (node (node (node (lf 13355786375) (lf 3473751) (lf 13355786375) (lf 13355786375)) (node (lf 26940786647049) (lf 7379562399781945344016) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 9298167932724164952142) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590604) (lf 129752305074196) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 918813498284261508) (lf 756694357259911184) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040419471) (lf 1135012667535654940) (lf 16040419471) (lf 16040419471)) (node (lf 134704470204565) (lf 1062972117538930708) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566517) (lf 93469628776486) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182981046450943836164) (lf 1008913529518686238) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1396149973103722518) (lf 8265069173412979130398) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 6510321749) (lf 15973638254) (lf 6510321749) (lf 6510321749)) (node (lf 141304358953199) (lf 130857722298476) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 105014166282383) (lf 1144024269602144328) (lf 105014166282383) (lf 105014166282383)) (node (lf 1663171) (lf 8265096202707324796972) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1153002877862707212) (lf 7852564549) (lf 7852564549)) (lf 3326245)))) (node (node (node (node (lf 1204357) (lf 3227955) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 1144052852273938499) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 9371873829932193398836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 855760899175481356) (lf 6912794663) (lf 6912794663))) (node (node (lf 92918464454789) (lf 3228009) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044936279962468516) (lf 9372080975723843518480) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130306960629901) (lf 14966390792) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298226494919463764140) (lf 1098976176351641650) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671480971) (lf 1143993478645571600) (lf 10671480971) (lf 10671480971)) (node (lf 1466419) (lf 1135030259721961500) (lf 1466419) (lf 1466419)) (node (lf 2023647) (lf 14966620196) (lf 2023647) (lf 2023647)) (node (lf 7852597305) (lf 1153055656434892842) (lf 7852597305) (lf 7852597305))) (node (node (lf 10671546503) (lf 878307491996762156) (lf 10671546503) (lf 10671546503)) (node (lf 12013887643) (lf 9297969753449839362088) (lf 12013887643) (lf 12013887643)) (node (lf 778271) (lf 8559919828922833928200) (lf 778271) (lf 778271)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 7084261372214724771856) (lf 125906229469349) (lf 125906229469349)) (node (lf 40136939708425) (lf 9298077853035035983936) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 1153029266142167052) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 15771984011) (lf 918826688060915740) (lf 15771984011) (lf 15771984011)) (node (lf 15101190345) (lf 950360685840629772) (lf 15101190345) (lf 15101190345)) (node (lf 16040960233) (lf 1071964474192019524) (lf 16040960233) (lf 16040960233))) (node (node (lf 1225005488064790536) (lf 113262784528412) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 11363716797751741530132) (lf 7822194193255813709854) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1843417) (lf 14161362986) (lf 1843417) (lf 1843417)) (node (lf 17114816755) (lf 1062957271447273520) (lf 17114816755) (lf 17114816755))) (node (node (lf 972878684649324680) (lf 1008913530995081268) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 17114341567) (lf 9371954888128416448552) (lf 17114341567) (lf 17114341567)) (node (lf 876647) (lf 90169080578056) (lf 876647) (lf 876647)) (lf 3293455))) (node (node (node (lf 13221798021) (lf 3359055) (lf 13221798021) (lf 13221798021)) (node (lf 1384489) (lf 7379472327789397770256) (lf 1384489) (lf 1384489)) (node (lf 14564270217) (lf 9371900862525073948744) (lf 14564270217) (lf 14564270217)) (node (lf 7449960491) (lf 1153022669206519822) (lf 7449960491) (lf 7449960491))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 900818886352863260) (lf 130303739076749) (lf 130303739076749)) (node (lf 942163) (lf 1004407180038225934) (lf 942163) (lf 942163)) (node (lf 16846332147) (lf 97867541135396) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422740499) (lf 864780749256523806) (lf 3422740499) (lf 3422740499)) (node (lf 1098979476296204436) (lf 8265006123018195828766) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1810587) (lf 1044951124375568440) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131228) (lf 8781532985775163473976) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1279072873654468628) (lf 1008913531800387648) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 141300197744825) (lf 7822320301741961707564) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990851) (lf 104462731952136) (lf 1990851) (lf 1990851)) (lf 3522845))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 57727112224777) (lf 8265006115321614434320) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249052438445024641036) (lf 9371954912317672259668) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16980484331) (lf 90170691289124) (lf 16980484331) (lf 16980484331))) (node (node (lf 918828891648401540) (lf 864780748316999696) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040583311) (lf 954873077803057180) (lf 16040583311) (lf 16040583311)) (node (lf 9002984002601856041108) (lf 14161281072) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576213) (lf 101166210285606) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12147925139) (lf 1135014319085289502) (lf 12147925139) (lf 12147925139)) (node (lf 466997) (lf 9298113863140357341214) (lf 466997) (lf 466997)) (node (lf 6241820749) (lf 2097235) (lf 6241820749) (lf 6241820749)) (node (lf 9445881518900173848766) (lf 17181868148) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8191210140627843072142) (lf 1008918479804039244) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 42336097181701) (lf 9371954890327439704108) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443580645) (lf 828750301762093068) (lf 16443580645) (lf 16443580645)) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 774698303697944592) (lf 1466531) (lf 1466531)) (node (lf 6912811079) (lf 9298167918430513791028) (lf 6912811079) (lf 6912811079)) (node (lf 15638257831) (lf 1153019370537369612) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490069641) (lf 3195245) (lf 13490069641) (lf 13490069641)) (node (lf 1400875) (lf 864777994168942620) (lf 1400875) (lf 1400875)) (node (lf 12322848423038629232654) (lf 1099000913752653832) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1648386740300103782) (lf 1044936279357980728) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 113810124955783) (lf 107212987154460) (lf 113810124955783) (lf 113810124955783)) (node (lf 16308920467) (lf 6641584558137745408030) (lf 16308920467) (lf 16308920467)) (node (lf 2023575) (lf 1071979317867429924) (lf 2023575) (lf 2023575)) (node (lf 206715971371064) (lf 882806686598234160) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 12416376969) (lf 1008900885470511148) (lf 12416376969) (lf 12416376969)) (node (lf 137451705614490) (lf 7600923341861002149928) (lf 137451705614490) (lf 137451705614490)) (node (lf 1826975) (lf 1152999579059339272) (lf 1826975) (lf 1826975)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436549) (lf 9297870661063897497616) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 9298086860234290741312) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 1153052355886694412) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476885643) (lf 3449251) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416811) (lf 1134999473395925020) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101173961) (lf 1044957718492545036) (lf 15101173961) (lf 15101173961)) (node (lf 1958121) (lf 140753058922600) (lf 1958121) (lf 1958121))) (node (node (lf 88520417992841) (lf 123158389325852) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702591025331) (lf 7084360459103108497438) (lf 134702591025331) (lf 134702591025331)) (node (lf 761883) (lf 1099000916034355242) (lf 761883) (lf 761883)) (node (lf 2056427) (lf 101167015591986) (lf 2056427) (lf 2056427))) (node (node (lf 2080612379) (lf 1144013272338382900) (lf 2080612379) (lf 2080612379)) (node (lf 1564831) (lf 7822230229749414133804) (lf 1564831) (lf 1564831)) (node (lf 1892581) (lf 91268592222216) (lf 1892581) (lf 1892581)) (lf 3457297))) (node (node (node (lf 2617319431) (lf 3375445) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241189) (lf 7084360451406527102992) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 9298086866831360507980) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 1153055654555844622) (lf 16846282987) (lf 16846282987))) (node (node (lf 81000834017453136398098436) (lf 3441023) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 129753983303820) (lf 1008905279020367900) (lf 129753983303820) (lf 129753983303820)) (node (lf 1728659) (lf 950349691261059092) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 107763145932836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 927848736225869854) (lf 12013756563) (lf 12013756563)) (node (lf 4228325415) (lf 8265042151815214858270) (lf 4228325415) (lf 4228325415)) (node (lf 1728715) (lf 14161526846) (lf 1728715) (lf 1728715)) (node (lf 1139548161054703836) (lf 17181425726) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10551960965571011592206) (lf 1144019869408149568) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140750441922744) (lf 7600977387255553949740) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876069) (lf 130851011411976) (lf 1876069) (lf 1876069)) (lf 3473695))) (node (node (node (lf 40133315338247) (lf 3473761) (lf 40133315338247) (lf 40133315338247)) (node (lf 57728185999369) (lf 8265042144118633463824) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980293) (lf 1004380791356112904) (lf 13758980293) (lf 13758980293)) (node (lf 139104127639725) (lf 91270202916902) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43431850270727) (lf 918813493921603600) (lf 43431850270727) (lf 43431850270727)) (node (lf 130854635782286) (lf 927853678659469340) (lf 130854635782286) (lf 130854635782286)) (node (lf 679959) (lf 1728672) (lf 679959) (lf 679959)) (node (lf 139104664461493) (lf 129753513033766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295408773) (lf 900827139132686376) (lf 14295408773) (lf 14295408773)) (node (lf 4362543157) (lf 9372080983420424912926) (lf 4362543157) (lf 4362543157)) (node (lf 6241755165) (lf 1062972120760156228) (lf 6241755165) (lf 6241755165)) (lf 141304359002305)) (node (node (lf 15100813471) (lf 954876383787122766) (lf 15100813471) (lf 15100813471)) (node (lf 97926681079912863791333380) (lf 7600923348458071916596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1098966279404814348) (lf 15906676933) (lf 15906676933)) (lf 3244331)))) (node (node (node (node (lf 1597579) (lf 3244351) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044227608610) (lf 918813493921284112) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217785703672605851654) (lf 7600959383852160712768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 104463000387596) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3162479) (lf 1138699) (lf 1138699)) (node (lf 10994736873683535806474) (lf 954849988058529820) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16040714383) (lf 116009215295500) (lf 16040714383) (lf 16040714383)) (node (lf 17114718439) (lf 13154648132) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 107213926793244) (lf 1187857) (lf 1187857)) (node (lf 64325255864371) (lf 8264898036627138740254) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973385289) (lf 122606686961702) (lf 5973385289) (lf 5973385289)) (node (lf 8389615731) (lf 13153894448) (lf 8389615731) (lf 8389615731))) (node (node (lf 12416360585) (lf 1144008874291871788) (lf 12416360585) (lf 12416360585)) (node (lf 1564735) (lf 9371810772940340330536) (lf 1564735) (lf 1564735)) (node (lf 193520556818524) (lf 87970057420808) (lf 193520556818524) (lf 193520556818524)) (lf 3293449))) (node (node (node (lf 10000343173) (lf 3408201) (lf 10000343173) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 7084306408210998558736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12101532535098123517960) (lf 9371900858127027437632) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1049465172316979368) (lf 10738581518) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 15944059559947) (lf 3187075) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941055082509) (lf 900814488306286620) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101173905) (lf 950349690858405902) (lf 15101173905) (lf 15101173905)) (node (lf 2105581) (lf 91270471270436) (lf 2105581) (lf 2105581))) (node (node (lf 9731940489) (lf 139651063988252) (lf 9731940489) (lf 9731940489)) (node (lf 101716973625493) (lf 7822230222052832739358) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007691) (lf 778288) (lf 1007691) (lf 1007691)) (node (lf 1711436586065756252) (lf 104465953177656) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 2080595979) (lf 918839888039215168) (lf 2080595979) (lf 2080595979)) (node (lf 1581121) (lf 7379562415175108132908) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 9127198728) (lf 1876131) (lf 1876131)) (lf 3227925))) (node (node (node (lf 2617434119) (lf 3490133) (lf 2617434119) (lf 2617434119)) (node (lf 31338833174537) (lf 7822230214356251344912) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302214667) (lf 9298167931624653324364) (lf 5302214667) (lf 5302214667)) (node (lf 9224444023324234301610) (lf 9932505108) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743109) (lf 139651063988259) (lf 95117487743109) (lf 95117487743109)) (node (lf 11476983951) (lf 918839882200645660) (lf 11476983951) (lf 11476983951)) (node (lf 102762974726248130400632900) (lf 14161182740) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679221) (lf 17181212708) (lf 7852679221) (lf 7852679221))) (node (node (lf 29139004465157) (lf 954870333990141982) (lf 29139004465157) (lf 29139004465157)) (node (lf 4228177943) (lf 8265060166213724373022) (lf 4228177943) (lf 4228177943)) (node (lf 1663131) (lf 15570985064) (lf 1663131) (lf 1663131)) (node (lf 1720444884832075870) (lf 17181474884) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 86441664369572064459407374) (lf 927851487487967304) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 9371864818334892130348) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 78074720927756) (lf 7047258149) (lf 7047258149)) (lf 3195173))) (node (node (node (lf 79791760605864921497911300) (lf 3162467) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335497) (lf 9298077826646756917264) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886871693) (lf 1004392885984198664) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676909) (lf 93469226172458) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961593089371192508422) (lf 954852740864573456) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 35737416605713) (lf 1144026463994478620) (lf 35737416605713) (lf 35737416605713)) (node (lf 1827033) (lf 134151156957267) (lf 1827033) (lf 1827033)) (node (lf 1135041812513980596) (lf 101166478721066) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 954870334661230632) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 7600833269868454576168) (lf 12953526453) (lf 12953526453)) (node (lf 16980386013) (lf 1099005867393450088) (lf 16980386013) (lf 16980386013)) (lf 17249050849)) (node (node (lf 12953329809) (lf 1008922877850550356) (lf 12953329809) (lf 12953329809)) (node (lf 125908377215173) (lf 9371810779537410097204) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 1153011673955860492) (lf 15369543845) (lf 15369543845)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p37586 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a9c8498b870e4e1dcc87250e38b12438a872caa716f6424c5c3859721ca0e7c873c6a50ed94396553858916f6438e86b887910f620ac1b983c4a1bb2a9c8538b1521ba43548708b7b0a36140c27f81b70b1e15b42ce887111a61f447be839f074e2e1c399877b0ed543862c786890fa2234c43890d721a9437655381b721b22dec86e8b830b221e0c5c290b7170e1df42d384c70afa28ec5be90df81d6031c6fc50b78b1e0e9c85b50dd954e43645bd81b70b1e14942b6859d10e2234c3e88f7d073e0e9c5c3877b07b1436e3738716a1b30dcc81d50d78a4a15b42ce50d58a5e2e0a869d0cf0a2e1a9485050d18f0a0f62849c37307461634292856d2125053e1b08367029e0c42865c597038a0eb408581ec8f071e0c86550cf8b2e0eec7c350cd8eea432e2bf85a6a19305e427650c79ef20092862c71d20cd430e2f9823aa17f165c85f50b78e3a42dc7be50c18a46166a85fc3ad1f0d42f646988d120d1421e411882b11a621ec3e88879210e076285dd03b1629408626890208fb720bc3ed50b986c6206e45b881aa0fb234c83e50b78366419a85ac8c7118a1d02859c71d215542c62bf90af8e5a1d4a856c8231056234c43d87d110f2076429b859ca07340e40ec50ab874641868309068a06b40d446850a98b2e0edc7c350a78b2e42061db902e8e6342043e8472f8e621cbc2ea50a589aa1cbc36b50a391a61f4434450a18b2a1ccc1dd8770a13f13442c084eca13b134427643fd87fa13a284dc0f103a2426605e8144a12f1344274509590f621e2849d0750b3942461cf83c6a11f16541de86a50edd42362bf8752a1171f444698823078d42260638e2aa10f13d42ce504989964122842c36b1d211a7e34d869f0ba9420e2c6907ea103234c438507d8b1a41f283fc59d10e2234c83ec8d10ec141ee43d87cd039d41e60e1810303d141de7bf9075878a413e43c887b105521668278858a0e721c4838c8d311a141be396906d8b0a1a043aa506b8e3a41a62c683a30ec141560b19054a0cf16341d38760a0cb0ab42ea5063874a4132830c8d111a6417e41183c4a0bb0e8c826505b918e231282cc8c910b6138a82bc859107f231c41f485b916e216a82ac57320a7132c28e84e31f523dfa828c8c5209f231c46a504d8b1a1c7481988c5118e23543b0504b8fa2234c438859ca093138c42d88b70f92073a823c6110ed1411639f859d1f3f3e7c46250438a861cfa820c6d90e7d1f6643d87d8a07f231c3e3503d8e2e21e443d88baa0770e843449039878a40de3e8903591a6208a749c3a106e63a4a819c71d0e7d40c63e888d30f8940be0c48f86844300ec110502d8b020ff427546218c42187c28c407184261884038502b808a03b2814c69707460c12813c0ad01c9228e2fd84e70e0d2276451869681df0c0c44e87de81d703ac00680eea04b17ec37f47f58c9e0a723f4c05b04121fa412285a90b5e087c80e829c8fd308243f487eb117e23043ee87f5043e16ac14e502380d2146214ec0a5053940862bd84eca03f0f7c23583faa03b3f643ee501b842e0cdc3688318906f21bc41b50199fe21f7280bc47f091e158a80ac3df09ba0fe2809c7df113a0c127bbc2171eed40463218668a01f028409180cca01b14ac28c500b8ce61752038c07104993ebe0268fae911f22bc44750098392071c012500787560e4a3d2c8c10f491e263c48008a00b048c1815003838e0e5a800c7e9117e20041814fff915e22627fecfe706153fee29584ec901722fc4054ff98c86181433485b5112a22fc43f47518ea215343ac441187c610427fbc0710a313fd63348305113a225a7e7c649041a3f3a7f9c7a5113b230440147978f2e22727f8c8bf0fd13f3e051846b1f9e0a7a7f7c211009e17fc11f47ed912a19aa3c7c78f0fd93fb63f986490ffa186e2da87971111128e1f2806d0946186c21447f38c920a6a3c5c7f30f1620041824feb87820c127f4c3051fcf1fa445f88009fcb028c15a82989fc7084436885fd0482003c18c4fe18fd6204646087f48f271e4c4084fdf9fb21e8a7eec3e3009e17fc2064fdb87c6013c2ff840e9fb322fc3f9480d8fd6230440647a990de1ea27ebc7a71fab22bc41a4fd38422013c2ff823c9fa322643f0c8af0fc1220e3c788830b693f3e33587f3117e22527e6c20d00b609127e5c8d30fa13f262fb874e9f8f13ec3ea88b710c93f16368833b0e053f0e02b860904893f0605c85629f7f1b442f786fc9f7b1c647ddc3c91f7322d445b8826908722a44214fb78032002c2fd840e9f6b09741288db09f671cdc39a85d49f133e240f88fb1838600927d7c3e309ce17ec20846598cb2195c2b14fad8a6206ba7d5c53103613ea64398fa7918e21627d2c85b116e1f227d1c56d039a166c7d0c7c71f3f231c4394f9d88ae11ba7cdc38102f206ba7ccc2a105ed3e5e3968f9585420e627c9c7330ed93e4639687569f1f0b9c1cc4f8d9b6636f41308dc2872b1d840d9c7d910f6236a0d4c1b30a0a06a21c9c3950ac20e4a7c5c6050c9e1a627c4c18d038207c2343c377078919d633a86870ba91a262c781b71f0519de33b86890ba93e1e0e281ea9f0b144c281809b08a53e0e1d08f7c9f0306ac0d6809507093dfe2c4851d0ace16727bec18303b13dee2b4846e9ef302ac05785629eef054c18c4f75841208827b9c04501cd) (ReplayFast.packedGroup 6 0x22dc420482f8cf645a23e7c82f0f9d45a633785d4a2cf06dc7be512f8b2215fc89751658efe455a407c8af101d1ed603d87b4a2831c9c8a0516390f221ec45d9138a2c318b403d83eb087d3c562968f14a2bf02f4238515d8b2e153c1de81eaa2b744c441e5159825609c409444e18996138258acb151169455e2cb857f0a5e07dc2d3515583e618a28a9c45708e118a62cb839f021607ba2cdca3b0b360dec314903b0b35454603d812ea06f163c81b512ba07e20923dad119025a210445b87b4a19b44c43d8459b8b364334894c5272251433651d859b0a5e1644314912b17964334100884f909e2932895ca3b0c52166c0db912aa20715dc881484f8b1e130c25984bd22a22efc5e18bc1107a03e420a845711a6213a8a8c4c309662efc88c8bc2a25744ac1ba8f7d0fa2234c4588718a09315cc824514f84220d22825c56d036e163c8258f82a29b16142c18bc107d62f1289dc34922760d2a8a3c1632091166e3148a3b0b360dec81d4795801221bc3ca51278e5a449a78ac6f91e292dfe268858316fd44fe2c790d7214621c2893c3b91289166e31481d5178e166c10391270c5214942b6858f0b3a21c446987d1036e1dcc89acbcb1efb163c1d38f7ca24f14942b686290b1e28ec89a859d10f221ec45d91270c5a44fa893c72d224e1c4a89ac56d0b0a160c5e08bc5226a44fe2628bbe8b372f1c89f8a3b0c5214942b6858f228e167443c887b1176166c39686bf0eae1b648a5c3750e2d4526265815b09c5451e396906d149a437c5e051418b1e45022cdca4d0a4a15b431481b70b1e16145e080c70b3645164399143918e1f1c0e851419efa0e7c4a2513f898a28ec3148bc70a4a15b42c7859d10f221ec45d8bbf227b18b489c513b809608f289cc3750e3144de1c281a8a26b14942c7862d07d6166c43a88b7108244ce21c8415096a2f0a596d03f0f6518a6314877f0c5242042bf8b2c90bf21ec42f4b2d964e164451d852f0b4e08045158301098612cc25e8b29165a2cac03d9119018e211409787b9905e1ee2427c84f092d44c6469884ea25f1dfc2d3512d807a0392895c62d2253130c5df51278db21d4a840c59103ee42024a2c595128944962a18535039d448e19281cea24315b42c4845722361ec43db88d31152213c43b849709e6166a88fc4f506cd4476265852102c61bac2b984e287fb13441fe511b818e04aa816c4d120594466316852700f6445e20a843ca1cf0e8c1e2504f8b12435c8278686928b1dcc87346298c5244445988a3b164e16244a489450b2a1cb41b883b90a4a435c43c887b11761c5c36c87730eda1dac3a8869b0cf62e1a5c2c589170913a61ff84e8a2231cb41dd81c5073207141dd859522213fee26885830df23fea888c18903e20b9c3b98f92a193056c0da81ce9f1b0dc41e24f1589a2160c8644dc19dda09dc7c648198b0a1d52314ca3b0c522f2c5f78b350b120edc2cb902f03e6370452a462994761634888837b0c522064598852521ae21e443d882b11761c643168b29079628ec18084c51455206639681c5072e0c3c40c4dc186020dec86b88d190f221ec41583ca90330e8c40c488986020f2a40cca3b0b2e0dec2c6902f03e6222452883010792208c469881906c20d8c27a8fbd04c63c540d18dc091130dec29290d710e221e4469887b103220ac45d83c90e3209741b04629873e28ec1bd858d076e250c4a38b310a4a435c438887911a621ec40c88d1105622ec3b0868707921c5c38c87230e4a176c314825d0b6a053c444882110252e165c290d6a2232f1c59381c50b2e15b4292858d0e5a06242ce887110f221f4469887b105e206442788bb0f720edc1cb902f03e20c3c0f98a4d01e214942c683750e321c5c36c911106ca13e408d8bc3092e115c5e091158d02444e2c28756a22303c4131825d025940e62c79038a21f1344864510da0661c5c87bd0f71189442e82d8824872b16341ca50e9a1d21c5a884c71d220d05ce0bd81730049441e3739044a20b160c3ab5103818e0732880c78107ad43fe2af8490a1fb14947bf86eb207941fe2c4856b0e3a41fa87dc7c503a143e60b185730dd6412287bc8c7116543d63e6887b119943ce373873e872b0e540ec50f18a5a06b2877c54d0a9e0e5a876c4cb0dca138a81bc1d9206e0f2281ad035078d43ae0ad81cea13303c484c50e99f4e22ca872c08d01060092870c6eb0e2d41162c485250ad6411286ec8d310311aa63548b86a1ab41c445850bb882a218e469886309f52e1e384870b0ba92e1682783c89707150c8334b7f8a5a13b25bcc6d90e2d2c5645b88750b3920b6417882c954f236442ac8a910a928ee55390dd16f207d458a81ff14762dfc1018b8296ff060c0db858f0a4a15b42ce887111a61f447be81d7073e0e9c07c8b8716fe1654356877b1f252e067bd8b7d8a8207425bdc6f90b061d4a5bcd0dd16f243545538b7b21c22c5428d83730b12424c86b8b8710f214b40d2887b170222ec38b86e5170a1dcc5be4b7996f60dcc55390bb21ba2de40fb8b8296fb2dec1b985970e5a0edc7a583a321ce2e1a5bcc59716f60dcc55385890a4a424c86b8b8710e621e4463887b109220ac45d87170db243945c286e50dce0f145c08b79073e13440e286a52142145c0f8810b023628ec5bf8179213e13bc5be83e9018e115c7bd50e596f6)) (q (ReplayFast.packedGroup 6 0x478615583989efb3f2c8388b8397063df28efc6050c861764317866b23bb221444651db8e3a1d7a8ecc42d0e25475e1c88562a3ab07140f851c78b861bf282bc43f20ae137a429c7d510a63e8a32cc3a7238e419a250c659094211928e9c0f1076e07c28e8c3eb2389473e20a8496a39b010c20551cb877a07c28e4c0a901d9467e7e5919ea38f236c3ec81dca38b159c37291c39efe3ea426f51c18ada16740db88711f96075a8dfc3eb09c211b48dec84b10b946ee27091b99f4e46de439859c909f15bc1f5884f09c146d60c68024a3670e7c8d8c71d0ec146be2af84a4a35b449439f47078bf61032380c7070b761c028d5c6e50ae246a687484e2a34f03bc7ba51a5882a468e22b8496a343150424b519f81e2075a8cec59d1f52138a8cdc18d02b146661cf81f0a32f13c47ee834ea31719843a851878f2a21a28b0c5f10819451e05680ec8f771e243dd50fb809e17fc12050e78e4e1da286bd1870ed1430622b8494a15b189414a508788da14fc3a05053809a103280fc2410529404623c85629fdb13b455e4fe5807e010c2754fcf82b613ba7e1c04b09dd3ed636c86610e753e8e2c5918a9f3714b487d4f89841a3fb2469c573228d231e2c490ac9183162484348bf8b2e3e2245bc5891f4522d628f9160915f159c82948ad86e6439a455c2bd1f9d22a62c490c0844317ac11048a78b12435a452c5d920210a76105829c913f178c80f489784b63ed2449c2631f85221e1068fe48fe708343f9487b8a5a3e6a0edc58f03b516862c485a08623083c18842458416091214cc20d05310a7e106829e8537083414d43f787be0fda1fcc3df07f10fee1ef83fa843f082410f42258412089224bc58b092d138e26584e289bf132c26f459f8b12167a3b0c58d0ec1077e2c781de83af163c0eb41dd8b1e07723afc58d0ebd12762c5849c8937162c24d44958b16125224cc58b0931088e1048222843b082410e479190f61e423e6c87b0f991e36457878c8f7f22bc3df479d915e1e72433c8c110cd20ce46088328f7b23043de47df91821f7a442c8c1112d212e454884a8fff22a43ff47b791521eda41dc8b71075220645b88b4902b22dc40a486d918e21b2432c8c710c9212646388488d97234c365454591a61512410c821114d21be41088929073208441c441f90de107a3d7c86f0f5d1e7e437879e8f8322943e0486b917e21aa3c4c8bf0f1121fe45f889e8f5b22fc3d646cb91561b2a436c8ad0d9516d644285b490d721fc2da4869910e16d2433c8810b691516435854490cb21b42a244fb90ce13ea41dc86509f51e4643484fa883f20ec20f40098f2200223c6c78d001146560c181d98b1e07628c9c3370da205560aa831887fb14ac2c083fca32306240f547638b1a1d8a7c1c58f1f0513a62c184e8a08f165482349458e4e2512817c597205d1e0e2c887828feb08343fa4fc58bfa3f127f1c33b1fc53e4e2ca8f9284830844120423f842208fa204c3e30811103e1f1840e8daf135436b415989ae056211dc211047508f6108823c8473084411c424d842609322d3c5910b4d13c626884f089d7134427544ef89a213ba232c3e708c9102e1f1840a881b0f8c206442987ca10a2252c59309491dc62ca87708ed316543b4476d8b2a1db218cc217063107be2cb81ee83d3165c0f44f878b2e3e1a0f5c59703d507b62cb81ec8ed716543b5476f8b2a1dba852c7092149463e0c381aaa31b003408e41f18b2e07c28c5c1d70a82125a8c4d0d50e2d460625c84b123022f02274c4d10dea13a2823c70b208d461e37a86ef0d3d19be3378b868eb319ec37b8758a30b0cac1968ed0a1f706b40d8817121c941e62cb907890f31bb443c47d18fa2234c87d4fff8cd620d67ff88349f6f1bb47db5183836e42da43cc4cb0af221e28b9c85f119920fe20a8f9d087620fc4245163836e073a82cc71d0af21cfa6fbc5970312071407883b703e121e639f816320b1213e82b84388207040c08380248a37433c59344ed8b362f242bc8a3b09da146c2978531178e2efc316916289db166c5e48879147613b43bc884f0af62f14372857d0b4637da7dbc579228d37de5e08bc51476131c2618a4d01d62efc03d80c707d6361c6fb8df300863edc04e487990f22f1a8b1d1630b3b16242ce48799476166c1ba8878a2e3162481e859c90f32f2429285790b12167443c887b117621cc463884922e62f1426887170e321b64373862d176645c45df51819f3a2f0a8b9c5250b1215e4372859d162b21e443d88bb22951f1e46387c703a513b65e5859b179216342bc8a3b09da146c297852d0a622f1c5e28bbf0dca18b458a871289db2f2c8b984ed178d45fe26384bd149a2f048bbc0eb018e37c2894c1f7035913b651d83750b362f248bc8bc5225215ec268859b17921c742bc917b176605e427686d922ed45f62c881f7205d45ee38e85790dce45da427c5910b4e07dc100884f164d45e638e85790a421b948bbc7171166231646388c50e7d45d64598712a2e72f2c292859b17921c742c685791476441c2ce8bb310e621e4463887b109222ec1ba859b179215e451d87190e2e18b436c86e5177e2f14268917182f2427c2778bc107d213142588a4d178645be0638f9ca2db21e443d882b06f60f2a861c211218545ae0ad81ac8e571cac39485d4a2d3153c2b087569083) (q (ReplayFast.packedGroup 6 0x2f1c55e8f178ada14946f743fd978e0fc47f6852508ea2af42b68f170b3a21d444083fd0db2139c7d543fd978e2af42b683f109da149478b859d10e6056c2c1852d07fa425c5e083e9098a47945264f17978e2af42b68fed01360fc427685250b0611d429684eb213a40b426281a907d21b645e08a4d1e2e031c4598849230146b63ed88bc89db11d41f8852d178e2f242b58fed24422efc2918abd235a167443888731f9641c481f84ed243606b2913d16324473e842ce52219fda2f2423a83f1178e026c8d681a902f22ecc1b78e90a35b15ac1c08bb30a4a1b9c78b8def917642542ce44e98d9e1bfa23ad221157a2f1c2b684e9177e148c2ce8873207e056c23a91ad178111d61f88def244205dc91184e7178e2af42b684e9177e148c2ce88712262160c268868109562f0c20a84c1040e11d42cb849101ca1cb47bc522387e214b46f78583212e2af42749221033606640bb859b244610347ee92258be20a52911cdef07e248840bb84e90a5a160c84b901f131e262c55e859b0806488c319872b0d821d3a911c3f11bde3c5491081770a5a160c84b840304822af40cd8199052a166a80fc6810cf61032274d221033606641f881771bde2af42cd8f150a5a13a431e901ea4432f1c55e856d1bde0fc478a8bb30b0614b484e86d9243f1494899859ca40f2efc1f48abd0b3601d404892070819474e05480e49bdf0fc45e38bc90ad6474c5df85230b3a21c44398fcb20e240fc55e84ed1bde486e0ad81791766449488344ed82fe145c0c484ed164e2f2c0db81d9073e485635291f18e661dc26f7cbc91fda474c5df8bc70a4615ac2ce8875110247c455e887d0f722104438907107e214b40d78075012a02440438a4d040e37bc0788129018e48545e04def9316263c6f75215978e148c1f8852d0b0213ac1f49207887610542558bc2a3e30e0478b86e7176513b60c484eca3a73fb45e3856b07e214b404d85250b3a21cc43a903f11022af490a887b17661b9c8838f17224a46ee0ad81aea35b458c0e98b27018e07cc5264fab9e2e14b404d92071f55146e55e856d22c6146a8a6c087031606aa899c875110243061b787169feb40fc82d91ac9f471b643894f7b8a7e11c2337c67b0cdd3a56281851703552636024840a9313145c0d647c7882a430222dc095052910fe2b3851d07d646ea1f8c3f102b61f1c5df8bc7178a159c28e8f7f10e63e9c27084e307d62f0421f8bc9229a116a21fcbc50ace056c28e90ec887307c41f9c10f022a00921f8c7c7177e2f1c5e285670a3a10e41f88bc107d6167443988751f4e220442084df0dd62ecc7bd81a900ea10fc316870f147602442058e9487e30fc42c2868108721f1c5df8bc7178a159c28e898d13121674438887310ea21f48988fa7110221043dc8fa309be138c1f483f309562f0c20a8f17035201d490d843d149a18b455e815d23e202f4248845508ea125c07c8b269f473d3c1f8445b8d02116a7bdc381227a28ea7a8c4151f4513b68628b2688731f1c5df8bc7178a159c28e8f7f10e221cc43a887d22623e9c3dc84ed149a0fc421c83eb229a2f04340845b09c6081c44083e9229a0fac5e0868109562f0c20a884122320fcc4c68989157a057423a8491017a47c470dc4370e2511d60c484550abe474c24b445b8db23e4221ccbc5178e14742b387c7177e3dfc4398fa710ea21042768a4d109226344c484e109be1ba436e8475087e10e403c8077082a105c5e184ab17822af40ae80c71ef6116622d8459230d11d65e28bc70a3a159c3e38bbf1efe21cc7d384ed149a0fc426f86eb17661b743748739109226344c4862d0e1e28ec1c08f5117822af407580c708ea38747fc86b91c353d465e28bc70a3a159c7bf88731f4e0fc426f8f4f8db21fb634085851f210fc65e387c7177e2f147bf8875110221cc82d85670a3a26344c48bc90dca47448e283f10e26189c3f64def9bde22fa3f6d0450e861c7c390886b0fd93d3644087129e2f0da438b44ed978a2efc55e921f178a3dfc4398fa7223a2ecc276887510822efc2b3851d1e2e13045e083eb22653c5e1c08bc9012a093c4398fa7177e2f14312862b052a08b4117840f09822f041f584df0e1e3d4478b8773096a1afc35c8bcb17863d347a786931fe9487e28e91d109822f0290ec24700e5486e04a8feca4331cc42ce5213812a06a28dcc77103ca158a6fac5010a2a06ba6f7c39f077646c45e547c7978e2f142b3851d157a13b431e87c72372056c25c8bc1098a167452680eb10e6031c6fa8fa709c644743878bb3070237ba8dcc09b0ace14740d48381176646e488e47c7957a13b45e38bc50ace147490a921302b612e45e084c5149a031c2ce87c710e5485e2ff8410a427026c9098faca42b06242628206a4270da41c090fd176548461a38fbf069d483e42a8876a41b13e424b520b87d2114a903c515240d48260f48b26a40f114c3128712a40b15040eb52038a2612928f2c0c723c948062ae8756a3ff0fa423751fd809210328fdc6d51eed2a9e24a8aa70ebd47e605480e8a3ef210421d51f58aba12428f9c6610d8547c6094812f01ee03cc1828795100d212e23887cb90961f2a7d1c0f91f4547be399876aa3db21543eb51eb8e3a19628f4c48b01d1452636c9148a3cf03c409451e58aee40fc42481cd0a8211ba8f1c04501c9) (ReplayFast.packedGroup 6 0x45142ce4ecd9d9a37fc1618ee29bdf37bc38c507b810e009240bc2631d750cbe197907b102d4c5e00d817ca62b3de496c80e4a627261c49180c511d54c460108023170d4c3e2fc823aa61b01140be530b8022004c5c341d38af614a42d341cb839614dc0e953098ad6167a24cc4990a66167208bc5690b39044608b811100494c1e0758df8a60b01249814e43824a390a981c0a901cd2e064398849207e15b45c0530185be0a42303c0ad01cd107e1f08607083e224431752ff8992127e24f86c2a5fb03ac71552fb8096013c27550cb83f2432a936c1830a4a0e9c9369239a47216727d8c7551f621d4a97cc20b041e0d9297bcfd905354a069408872a137426c0eb52f5848e0092979c56b0b394bc610b821507254bbe3eb88550faa163c07c8415107614e424b52ed8d5a3e4a975c5290af61e142d352e98da24b9e2fa86fe8cef19dc3aa52e58dfe17ec27552e38a9a153c1cc52e185420b4a0d9c3a70366459a96fc4c51fb9435638e871721aa1d7a96ec72b09d140b6295902ca5b7189438c52d9808a012427551fb810a04240a24103a592040a7d8c7270cde435a0f6c39923f60e4a081c103031f4b240f781ed031e3ec296bc10502120092047c08f010a009293ec04724f91aa63b586a90ed94b5639d80c91ef54b4e317886f0fcd4b463c092a6a453060c0db83a7245207628dbc3eb0ace3e7442491b6a59f07140f6527b8a0a145422943cd879a49ea966c78120d94b2e36c87810ea54b260e0818d03d54b1e37688aea33b159c8ce52c5a0920fda8cdc1c123354b0e38b90f70e854b061d78944a57f0a8416b518b8a3a15cc063859d116e21cc2a088491f4e11c48c584e2a57b18bc03f92bb8f3e224295cc03d01cd4ade22b8498a56b1a0c3aa50f98a4243e2959c2a107254ac63968396a55f15743b652ad838e0c62955c6d5063146d60c791b4a553058c2b986eb235314848d452a787560f623c8c7910e31494e312866124a542ee2c590baa54b1b9487452a38d061d42950c0c70aee074294fc11b03d943a687484dea53b0494720529b8cca1d0294cc6e70dca304294bc68305b54a469489299252e3bf294cc2b3057e382294bc2b91c194a4676392911d854a5615982c11e0d4a4e15d8f22a5230ad46fd528f8b861c0a946c04b251717f41205289809a1042943c5350b394a163b19283a0e6167230ac56f09c5110e22684430a31184e30a86130a314a064248470a49317bc924527f841a0acc1104e8d9d1a3a9a93ec5f9059e090293dc3cf1d5149e62b786eb235149de1f584e0a2e745cc81952758dd6298a939c6e723131c748c48760a4e30fac5e1526f814a0a62746ce8d064639c2936c5370a6a0e52935c3ab1f2949a615082d0a4cf0a841cd51ab8a4246aa759c4371d6542e685c88d69c7b20444014ddd8dca148438b4d939bba364c0938e3ca4cb15b4931c5252445458e2b69162a4c30e840c188c70789497e3e89166a4bb031c70e525b8ed61db4384866f0d3e496637b8750a4af1e5c3355255818e0fac71752538d221b0a7d4cfa9223949162b992451efd4946372873ea3171b648c551bf8a3e46fa927c04701c949360598024a49708b414a52498bda1d42923c11b09494916439903f22c5490e3c2922ca4831a943b6523f862a175291ec6d10e0548ee1218292a4733df4438523787ce158a91ac6e5208948ce3bd9231875e48be3528f92a45b0eac1eb522b8ace1672914c7311efd06ce0d98762a443145c0f8521b903a206c3ec920d91ae2e0a904c5f90c77011c12046358c6a18ec2ea5207848e0a32902c5f50ca319442ea51e590d220dc1fb51bd8e660e5a8c6c0f9240a12628c0c2ad073145fe07c8128a28703e40eb51358c2e002c126504990721f9a55ed09d212e1d3c0bb84af8bee10320c9cabd095e45fc0c94bcb9fea22ca5e4c1b703b12f1e2148518978b03e48e74bc38ade3e748de84de964f2c9c26f4bc18386043c0f44bbf89c62c9e7d39174949b058c73447918f2222ea4c7c83b11ad12be0c9820103ee29345938abd036e2f245e08577018e12bc5df84b3131e2f0a257c1930402293455e8bc91782031c2bb8bc5178e15fc0fb8b27036e14bc2578bc301f2115c5e5815b039a3fb63e28fab9f9644c47c3d20d03ad2f2e2bb84eb07d211bc42687cf03a12f2625e8192978b064c5e38abd03ee2c9c1008a4d178a130c3bf8bbf097a2f0407584b3018e0fac5e18e2f01f2102c6f1800b23192f1e0c98abd179215e40fb8b27036e080452684bd098612cc5e08bbf17862ece063898f88ae03e420a8497228621424c5c6e71edd146e2e186fe89db17ec20444758306075a1fec6e520910fc60638e3883270fc42968bc71316263c23a84ed0b063fb42928abd0ada3eac0ad817102ee064c28d81b100ea02540438a4d004a167443e87b907fa2ecc45b8129036a06dc0789208976702f40638bc10d02118c24843fd978e2af42b683f109da3fb429284750a5a064c28d81b1012a29342ce8875108221cc1fe8fab02b60fa48f28bc10806481a28dc193178e2af42b683f109da149478a8bb308ea0624593836f036e167474d88710ee63f2c89a41939f56064c0ad8bc70a4a11d455e856d0b3a21c44399071207e146c5e5912522c61d84593839f1f0d3eae5e383f109da149478a8bb30b0614b484e86d92182)))) (q (q (ReplayFast.packedGroup 6 0x33f630e824c99d7093c674825104d233ac6b48cfc9917322c6858d0904d6321a685c27104ca31fa645cd391a16099c645421f9a36087a691c4510139346e1278d411a9a09cc13882591ac2323c6b48d269a0304dc9bb424b8b8a092c0124cb58c2e093264cc06500c60bd22a8cc990aa61554150839b0626085c10f824f0b2214442cb84ff1a020ce40d681af040e32d409b8551027a171416b824d05ea1ac46ba4d018aa61554150839b062a085c10f824f1aa20b4c69185ed0c2e093400c900a993315542a982a10736087c2ca8591066e0ccc6bf87871a8e340468d81a304ce32626bfc5530a8e31ee34187568aa315542a8813d18f535f65a683eb168d35de80e82249a47348c69c8d0904a6347a691cd771a0a09946914d7784b2094468548ab8bc622aa6b4c6171a8b01941264d438c920a7a69bc333072d320e641825104b631fa641cc8304ce3412699c6430cd534ae0a181ae9a2b34cc68a8d0504d234aa68ac25d04a23452699cd091a86095c68f4ce5a4da2a4248dc12100aa01f210fc21f0aa61554935421f843e02f448d9268997733946a04cb784920a3a4c2c523184125062aa855324cd246e2aa855312360ccc933491b844e08c4108821f017a15542a982a107360ce41898cf90aaa15442c885110b2e13fc1038cb5035e047c09b8097017600944c28981123625044bb856d0a4648e265ac5910a22165c27f8207010606ba653c7a9019931ee09b90e5054602ea4c2c5950a2213fc524898521ca06ba398c05726fd139e052829e843f1cc49c08d4109ce087c18d82b1005a08743ef880318f60c1c0928ccd05ce35a210fc4e70e62087c63dc2d30d6635a210fc4e727020ac418d8c7b059a32e43578cb70bbe087c3ee8ff1196a0b846534cb58c12091402d82e7193531ee2738d4127020ac418d8cb50fbe200c63d4cb5843e17946b24c7b85620c1463d8d6905ca356263dcce51a8a323a273cd4127020ac418d85930b2e32cc2738c7b015a32ec65a8d33023a018c6474d3386364e046a08cb309ce0ac463d82cd19760c146998c8f1a6e33946a2c1a319f134de69382dd1ab134ce6b28ccd0bca339c80c821e99cb0f046a64cbb86360ac405684e7196a0c6c016821d0fba3fc42c98597060e0494666811d05be014c9c24c7ba70232cc39882b105a631ec3ee8fd91975336e327829e99770ac4698829b8c9e0a6a63dc31b043a31ec10f4cb5823e0c1a64ec5df0c0a4b4c10f4c978c0a18ba64ac11f01cd31ee2f485df0bd6175c013802d006e3574246840d18f63ebc6bf933f192d31ee63d844b19c9139e10482b1100a20043f08fd90442087410f8003005a00dc2eb85ab0bbe17a42f28c95059a0a7c6998cdb1a6e12342739288992b32546be4c75843a087c2f48cbb0bbe32dc2f58cb5005a00dc63a938719391fa66bb8d4505d60bbc68f87e9198935de32787f5053e331400282e926fe347a673c05b26fd325664a8ce71b0a35dc9c3c4e702a14e169bf8d26a707016c12252f78c924bdc3ee53818e62343a9bfc60d04894d563279354a6fb193c9b6537b8cf217529bac0a902394dce02d8609048948ae23384c88e631cc41648cb2a3d718347f347318e6232ca5d5c1b70ada0732398c7311a812ea62cf85a10a6613cc24b4731a6e64dd411385550aa616542c8854709fe2ea45d7839b07320ce419d839f213a060c3988baa97530b3c11385550aa616442a38ba907360cec3ab818323d62eb25d4c2cf044e0e9c2aa85530a8e13fc1cd833906761d5c84e937b1752060c398c51d24561cc40ee537b8e3a41fc27a8658a6eb0b3c11385550aa616542c885970a8e13fc5918b1f07360e6419c833b073e1d5c84e9374a6e733e42aa855326e604f4935937999f24dde2c88597040d4dd658e8b210a3a41fa9b9ccf91a624dcc1df80a5059e0ac49ba8125192a19243c5829ea6eb0efc05282b126aa19246b253738b22165c0a08206a6e318bc9b7c86f0fe14db60529355a6aa0c0a9b3c033043935469b38d511a7209a4685536b8a5e169a9b4c3271db94d9e9b38d4304da34229b3c26504e634529b2c26904de36f29b1c02d1ee94d862fc82cb0f021a3a9afc5e526b63f467e8866aa6bb028c9ab535b80663dd29acc4491fb94d5e327830726ab38f414f535380b64d4a7f9c3071fe603429a9c6091fcf0c1c7f382448b5316a42d7866aa6a3028c14f534f83fe0f529a6c6d106314d2e01e81312605054622585f10086103a058c151016200929a4c52325e54d1e29185a09ff317647fc53458ebe236446d8855212a1254279859ca68714b4046817703554d067068ec7058a3c8a99fc0430be2112c206533d8592011c07647778eee1c9c920533b87060f5a208c5830b0a10426d9c011003a03926d4c5f70bf61d4240bc81704d2097413a8da8902f205c13782571b654ce699c8f28902f205c6d553399dbe0afc71553378bfa0d043815335801e039a999cf051db20acc79053319db2388c15f8f20a63b4cc498e8e09057637ea98ec2bd26394cc67128edb05723c1a997c25704ba3b1a996c01f002603b2985c5f9261608f2995cf1d1daa0b047aa532980824c9e2fc823ca64b0df41eb53238f7221f2990c1f503d504be063812e8f07080c3c1531f8bfa08ea98ec2c51d854c6e0238238a6333de48f14fc98b061bd47e490969dc7) (ReplayFast.packedGroup 6 0x36406f8024a31f14b40b8918ea7170a1c2238050a7130c4c0acc18702b126262818988a70b092c1265379831601ca9b4c109243b108c90e53658d7649f414a53618d720bda9afcf1f1e4e137472f535d884601ca9a9c063007a027290ac3b92429438629090e0999333246638518926324c44998024a6a305e499045b58f2616d299ec575264f1b9c82653218702484a967c96b12de0092949c18b011206aa874c5270ade0fac37590e89f93026c1c081a88ed70edc96746a98ed61aa42818fc8a51b1c2418c52818dca413293bc6e72219499e2ba83eb254949162c6907110c614ec3b052078ade49da64ec26919394746162935ea38b09749a950bf8ada48e2852c52323a119660c18658909f147c4274cc186fa3302125c2130495403615a93509fcf09b49b24d858caa4d826bfc32b26d135b615992928d9714748e244cf899e1b2a436c4cf10d935860c49320844302b499e42098412088244fc035113d34b60c48d2c996714a465947838a5e1e0a6aec34525192dee3968b7a9ab30c548524d378a42347269ac163248934c610181d29a5b07d485f4d2b8e161c24397869f0ed9347e268900c8943105424a40b58ac602d425045518aa20d3a68ecfb70a8621e268dc1c50b2e1cb42c285629a2f07140f44d09821a12924d6cd09135a1b944da4d15898a18fa684c6eb0dce2802683c37f07a93416294857b212d340606588f899f70ecc1ed4cf387c6173c2de852d09d6425c0bc86fe998b15843aa4897902e331444b8ec104ce36e2678c013003e039426080ec99db0e2c2b14ceb8e5a1d52674c72d0ac533861f18cd582b6334629684ea999f15a422b92811efd33361f183e70b0a1a042484cc5902e370c76582551dd9330e2b391451efd33061138294997b089c1a44cb985420b4c19d8392996715ec2754c8b818a031c5954743854208cc16846578c22195c2ea473d8e7a14d43a1447581f211d2641c2ad0cbd1fa605683988d430d3c2fa8551868e1b4437e450d9a82320c698421f8fd2087c0c9850d12f23504350937919f204f42a846a1843e1fa40c9850d12f21a842c88b9b0b2e2c642ca86d7a4da2e7a350ccf907021a849ae851109fe4ddc0d846a1812a0e0428884ff028206c234ec085240d143665983810a1918d6350869d0ba9143e4ed89cf24da2542286ccb319f214349ae8d848a1b32cc1178339068a32f464582110aa615541cb926707c6143c36b8cb90caa175432a83e30422143428782dd0c4618d42418fdc99170aac19c85530aaa0e5c67c8cb305c613fc1a28547212e08b410887e90b2a16442cb935d191605bc01289db139e25444939229138d32f62aa8553073532ce27f821f1fa6151c659833f09d60d043f48cbd19c235b426e8d5c997b16542c88597197730fc61d926d169932ce10f8cbb196608f265dc5f90bfa32e668d8d749967012c0208d8499572e643728b9c8fd333e43f48141270932a617582929947085c10a839a9943197c2ea4c9b80b63f9a449c20b1125322e28685112439321e09f80e499070acc6874c7f9aca35041608d0e98fb011c9934c758be625fe023823c92ef04f410348d191a23dfa3f4c977199a31f44bf87e912ee0efc6b085550aa632cc6808c751b0931f64bf87e912ee32f46508cf319e20f0415a8cfb05c633b24bfccf912fe1fa44bb83bf199a34046c28d590aaa154c63e8c75867231d263ecd01043e322c51d82e9051925fe65d87e992ee1fa463e897f199e330464d8c7f077e087c2ca85910b2e0e046a3859b0f0e335263fc2bf198925fe63e87e90aaa154c1cc82df19f2087c0d183811a82320c4bf4c7d8fd215542a98d368fd325dc66687e9066615542a98c7585c60e6a3f4c977063632cc3f48ca1193632ac6518ce918ea0b8c17787dd195232e463bcfd905351fa66598c7f006631dc6788cc50346321c3f4825505d2347a3f4c31b043a1f747f88fd905c61fa46964c77843e31f463b838114753216363831098ef09a4133825119a231dc6b48cc298fb32141338ce919d631f2674c1a305d2320a642c033063608743ee8ff11fb20b8c17782e9110e33b468e8d3503461cc46424c7f99d2330468482e305de0ba46838d171a0a221c3fb878f034631fc6418730996732cc68a8cc11a120ad41718d069a2b0afc15c8cc505c634b2659cc9b1956328c15982e3195125de1df85950b2235d44bb878692ff28ec4bcccb32712343a4bbcd751a5633e41df80f112ee15542a98547072e0cdc35f875692ef087c2c985550aa614342c885110a8e4ddc0d1838103363c5436086bf098213143ab8341066e1bdc0ac839b0812085416e82ab00a201cc68a8025147625dc4bd898112fe25e46bf91b6a7130afc6a04d2b9a5635d29c3c79d0fed4e161df9376a70317bc31f535d8b22165c04a8206a36f149c8db52d38be64b4a695ccf90d7e34aa6c2c51109fe06ba695ccb3077e34ac6c252d385124a22695d3770a2213fc68d83451a554a26020823c9b0b0efc9bb821f1afe050c6c24d69850635a2933c5530aaa0b941cd4d8599161b0414a8a3a9aff343c1628d649ac332ec6ac4d518f3e1f9268dc5530a8e1d5c68d4d4787422a4a69cc7dd10160c42693c2b526b9346e2ca85910f0d342e2aa85531f29323e5518b0f24da2c4a2a8cd0f04ce323a151c2a30049087e2a8837f043d)) (q (ReplayFast.packedGroup 6 0x74242ec3eb10ba1f1a53fd2d901cd01462008fe525b24bec02844b7a1160762234ca7f171e12dc60d846924da305a234c46914fe2e3c25e8c08971f2e3c83ac37328ad40de2b893ea971f12dc53f90d915b529fe25b83bf14fe1e1c7544a7f897a2e3c263846914fe11a426184b3188e2ecc62b4c0d8f1e4dfa600c4770ac512dea2d9037096e513460b44b7a8b640dc2348c09096e300425f84a914c62ecc6065037a8b60e84a148373206e149483a92f2a3ef47dc43a481d83062072a1ac5d50ce2320e2308c82903b0d8c40e90950fb250d2a2dd44d171e50a41bb903b161d5166a0c88b111763f2c84a94359f0614dc2ce542d8a7e14cc87953a790421f9a93bc56b22e314948b85025904e220438a4bb381f2149c1d0818325de07725c7c3a1117b1b9c1bb83c5104e220443293a70a6e40e2432c4f50e2d13de2759025213911a65c788bd0aea50d4234945889c319940648f7b286d11a6a2d9435171e22f427084c3096611a456d8a19285a2b4a234c5750b1e06dc5d983a50e3a50ac1ca88d509ee40fc93b886508d207425d9c1b714ca300c5d98c0ea8b750d45c788bd0aea131ca2cd0d915ae14942ce887120e250ac56d545586e60e840c183670e320f248e281dca86b2e3c86c9435289a2b5aa1ac9b109c1506e1c983990e124ab2a0ac373079549de424905b210e506c39e50878aea421a905c6a70d8539d67458da704ce39d25c7cb8f11793fb607c84571fda0742758c413241526ce15082d4917b513445e44a3894614624d8c77903a522f645e90d90742060c26384c30966289457993a1160922f686c8b0e89c3513427088bd0e0226c486c857516122bbc56a852706ee1b9c93b8eb90ef22c324d8d41509c3436438084e10dca3ae445e8b8f159e2b5c1f5943510ae41c4a15877915b5138645e945511a6305c4698c0107d626c44d981b70ade1484265858f1d621b74374942918360e941b98183241a486c1ca885b10761c94270815d0b693ac660083eb0a5e1c042338eb91d6250d43bc840b10ae306c021804d1f960e940d5817f03b1234e29086eb11a551565798ad906ee43a245ec8bd28aa436456a5457874a1c748305455971e22f4a0ad0d9161522f645e84c3206f436456b48bd917a2e3e1bb9414917b1484265853108ce163c45e86eb15b206dc1b983a103061a2481b87d51102206c41d871906ce104c312824304ba2e3c04d8291242e114aa29c2a125c5234e0db88d2a8a30dec18083c8a89f1ac48f8544d8a4a0dcc93053a1882a4e82a25c36f17fd51265f983791725217642e9434a88f0faca1a544586ea2e4aa21c36f14ad51061b78bfc917b0e841b988bca86b14842b784de917b148438b88bd105a0f12211c18b0845392e7098dc70242392a94cd4352532305aa1fc18320f94e8607c8457274150f616493d6a877220490654398bee1022a0ac3a103065052a1bc575253550d618d92990dd631b237bc6f70de21752a19c8d910aa2f12593c521164d50c63c787a69f4718947d1515f85a60b44330915ea8433f74a10840ca7434e840ee542f83064e727ddcfbb0e2d50b607c8457074a50ac46c88db10aa1f6424b84f903b9197632e8464a8570e948d84bc588ae2f12a14c779245f0ee491750218a524082a13c23305a5509652186e5148d508e3bf92b4a84317dc16954038dce500a553c415154d507e29492d927ed053e449814ea83b1e943cd53a5a74a22ca3b4c69f0ef21da2a0dc3e90db234120dfc2b31dbd017602e81bd037e00243e08164a8330dcc38b50b58aea19941e29039104a150c85a54178f2a1fbaa0ac575274d504e37a867b0ead504639387732569217642a885ca81f16fc2e886fea81b011c9e9451b8b6e146aa05ced11e6e0c8473254098b7a173c37f53c584224f12a03c621049950162e285cf0e1a4e42a01c6e51829485e0279216a44b102c2048fdd008648926d4cda90811500619f93ff809608fa9fed21b074e0d8a9fdc22d069d4fe67ee8d04a7ef14a4810870719654fd639683ab072d108e2118d1ea7e7084410a82d0a7e3089c16853b78efa0ebc9db85a699f71df467d53ef844e0b6a8b0c44722c14fb60a9833506314fae29090eca7d317e411f4e439b4e390c74553e7848e0a429f2c5b90b921bfa9f1c0f9092d4f8627f8562a7bf1b449d94c4b8a42149c62553dd8ef633ea9edc36f24e54f662fc8240a7af02b407443db8ef60f6a9eac2a707314f4e2fe823ea7a317d437e45b586c60d9c188860f0b6948363ea920ca79f053418853cd8e4e1d529e5c2a105e54f261be93bea3e718948f953c78a4a15a437591c29a5734ac8f753c5842a0b4a9e1c23105b54f06139827702594ef63bd93bca77f1e0491653bd875e47ba9ddc665019211c29dcc77b075e0f5a9dbc50323dd4ed6032809ca3870fac8e153b38bfa1bfa9d8d07123614ebe332873ca32f42742959196a5ab416c42485750cca4b529d6c211068d4eae1b790fca7533f940d553a7878a40e44128543274b416c87953a388ae03e40eb93a1a3da125a9cfc2ff07954e761d290390a8641827bdc5351ef541f61d283c9206e208c2a1907ca7373a149ccc5a51e514e5e2d28f6aa72b1c4c87bd0f70e751cbe31986390e5d4e4e9c986e70dca2fe29c9cbfd0dd630f29c8c3e509a614629c7c59509a2160c3938f78a71b) (q (ReplayFast.packedGroup 6 0x18b41ba8791292f105425a8c34a92b51042938431292a45060db856d0b3a21c47e59140a92b510429384311e2a21dca36932115be045c43a8881227a2aaaa36c15b15be10fc5715441898a5104a3688771846309ca49c525217d478680491e1004952460c3816f035551b643b946ca91f1c9c3b9906ca91b42fc61f548ba17e2ffaa44cf7901d91aa639387730d51521e41d8874a90b4274278852b1fb94536296914d09d6101401254798db25062a3bc02d0bca088a933d06124ce0f12a2ac04b02f949261f589ee90ef43641b98876a44b1b6484b909d009a407c3ab48778862131c43b9127285e2c4243bc43110ee449ca3e83a1290651528d6c8b128ee22ea74dc8210fe13a5e2758707213921de86c843110ee131c55a926d224e2ae243bd2250a4e18b48d68431244a3a6c26383a106f6149c08f887728f22c4243bc37b1d2e0e1478a8876a35b1a248d69138a08f012c11c4e9b88624894316842b0e4e1dcc75b9047249218fa74bce9b0c5a1b0474b5483918e0f12a40c885114148962639224a8ff20941e5507582de41d2a3cc183241a486c83e888106ce097489c54678ee6519a4d8c0970b06463ca3d89b100494da604b9368a44b13149125455964e2b6a463c52528f121de2928183074249b4463887715720f24438887505f63f2c86e888128a951f61c08e90a71f060c1d081dc93634e3c4d8547b8a6205dc0285467870a3a6a912d467244943ae875909ca8f3208c4159477a0e242548d55467a88244fc9368af4a8c314d48305441a24e10c29b4c18b26d1499e412903f2249489686c8af0a20b06dc81c50f584620b42876c25b0e61376e1e08e84964f0ddc292926090ef229c7bf8b0c901b1be4882443180ba10c440684c71881203602e8431101a30f429084cb0ace13146128877173a2c9c9c9944122e12c9e990815b087e130461748778306163c1ba862d0f22105425a8c369087210c43b480d898e01742188c4115ce15b4292859d10ea22044388fcb036e27444e98183217e46540eb8c45073e03c490a86a505f2131417b8517184a0aac9a1913d1f362e7413f824721351f2e0ad81a888631304218443b882a10ea218c4c7101a01743e594670af2163c0c184c51876148437284cb185a308c1f5926709be2c9c1b4836f06ea215c3128bfb1736218c990809508620a5491283451bb51f2e292880d00ba163c3e58c2b0306132c37286cb25e621c443a84c510c622048ec8c1c8f9715ac2929461098a1f2c87686e51a3a470c5f950ed8a4a4bcc43a888110e63e9c2b587cb0dca470c876815b22964c845c947cb8a4a4bcc4388fcb036e1f2c87a5461898a5182a39c375155551be17b935180d6093284dd18f004942662fb85f5212d2036a37805d101a426c1b4909906de2fea84cc1b700ba1494979887110e621d47e5903f11024d442968095242606c40ad817f175642640eb545f82b6458a84dc80d28de15e402e945f17f6060c3739473012a426c860852728eb1314611509b836e22c44598fcb207e426aa39c3851d21517e02e852525e621c443a8fcb110251c485f8bff036e2fd43e5c7cb030646540c981d7073e517a9a8c4c528e22fcc89e8b8893771e1c74d480da8de01744dd94730a4a20349a890bf06ea2e7aa39d35106ea2e6a406c9bb06d205e440649bba8de06dc02e89bb28e642dc6215473a6a2017429292f310ea131485f8881184e44f45cf49bb80ba26ec4e789cb26a205e483a92150d4a0ee43858e950106439412682ab05e526eea3781b700ba1494979887110ea3f2c4408183232a075c38b8719073e03c436c84c5137618b4296935102f22e5484e94530f96064a4ddc9bd137605e490a86a520ea3a5417b82ab21c951be02e94670a4a4bcc43a88810a4a51bc56694718dce4302a37d351155644f4a36c4c515b94e5638e9394a1eb42dc61f47cb8196199487a83630f963deaa35c22725c143d62bc90f4a8d316042b150f58cca0d8c87a8740a8cf01745725465a71a0b42a31c6d909dd47fe22b91fea8c32b8c8528adca8bf03c43528f98971718b45c5545da8ba22ea90fc6e70ad6487a7a6cf4d11ad21668d88859206d517684a9308a04701b4811545b80c60092a2cc52724cd44f6293913ca87f1484372914aa2570f1c89581d0a7130dcca1f52f987020dcc74d405d86e650bc02e51aba50e1d8283ac1c7271126c6082814480bb0dcc02e481d8a660742234c09102ea06a202ed03b00b90d8e2bb836280bb11a402e9429162511a6a2683732076017458743638196074202ed0751362207402e90d91621017686c881d136211a418d836302f201745844363903a26c4234831b00ba2c241b989b1103a14b40c183a120720f1429b85431046209486e905b06c61cfc18786d9213e0ee49598afb216a2b1a40ec469063606f629292f310fa20b443a888110e243747e58373037920364c49214837b0e840c1881d28b23e0c1b387190792077436d81bd00b6182412e8311101a0912201c40309e126c683a89b0976720b445649b188d20c6c4d890d900bb1b942b885210996163c1b983a10306506495291ab11620f7c01c8fcb21ba218c7c181dd25f201724d8c9b121b250a458649b1a1b226c426384c315ea289c2598bb3160d515e1dc92b2a7d70c442d68224a1170bfc1e34c098a421b94a0c4b8f818a) (ReplayFast.packedGroup 6 0xe8c933551d807e07aaa8dcf6b1dbe0aec7865221a4421dc2a8cc77f0afe1a0c67550a386c6428c3e25517a07e0d8aa8ad095114d544e33e85d49757148c20a8baaaa2315ec7f293f6a3cb0f7c8f24ddb9d3a376c7484d39860a20143c78ce68b5716ac2d88d390449328626984d50aae1564650550f9cb23a9c1958e9089cf1924273550d888e10229f5c7f70fc2203c9f5550ba97a08faa84c3ab2565112e22594feaa0f0054006809c9e7739c474282511cf1398e7318e5b1dba0c947674e639e76398c1918e689e770cb41908f3aaa0b05340b44d51805e354403f55038fe21ff4a80c245000a0a7aa7fc5f10c7d4a7e100936a8eef0ec494f43b5876a1dda0e0c1c103d153f6101936aa1af44c47e581b721ad53ee12182f8820f062c0f9810703d153e60a6816480b3016404054f79dbe39ac1908f3ca9eb376421b8f5ea9e71084229433d867a3ddaa78c5ef0dfd53be1d583d4977f14845df54ed8ace15a42b68af8a9d7060ca725007842a085c8034d519aa20822a74c5770af2317a6f7c5251bdd539e7f7823f0be6114a93bc6e724ed539629291c0a9c75304a70d323025541068209020a9bf4fa416b8238a9bb1e149b5403f836206b4031803f0161536e02094d98be608faa6bc4d709a205f29d4c52d02ee4ea2a6ac6a705ed4ffe1a293fea9a70154014812100fd52b62ee889307ee20cc3f54861a23a058c43087cf03954d069a094ac816b02d49104f8f838a1ccc7c790a0a21f14b488740518a560142a68c7cf119e40ca18ecf3b1dba0c747a354cf86a63ce2a66c5250b414b96296858125ca427aa65c6550ca60e62a64c34127a5531e134935aa98b3b14769825d1d794d06a629341057e3892a62c2c505823832a56cedb295a4d025e3c621178d530e393857f0eea1d4a3ddc7bb02cd3b8e8988fcb1dc553062b4859ea19b433488d54bf831207dc0f754bd801e002c18c85c3049952ee21b83f683430b2c9ec406980d201b40d08518a973058c6f25035874640d483544b78742060c0db84b6a7571a4442e48798a3e21e290ec56d0b3944de8988fcb226d12663eb849910aa13cc24d41dba34221c40ed408b81164872920c3b324814d4e28e93aa9897149462552078a3e481a98ac13126a54a4e2989292a407134498a50578a3e415a3b7d2030edd47b624186c288c3118432f470586761b44382439583060e520edc0f9296e168429b853309e6076c8f693e2a96f167c8d08870a4c30dac93054b5877247c2462d039078a150c4628824a96717f438254b18e3a52be1b590aaa95b0b0c6fd54ab90e2167aa54c04b0481529e124829288074a2c2018240a94b1c743a052cd8e5a4b32a51c4d709aa0c62a50c2ab017549063bd9240a34344c47e580f903ba076c27c91a0a4f7026c93d51ad8a4a46b2912c3812449527e30c870ca92f0e0404d863d24f518de31b9496a93b011ca1e527b8a6249ec0d7549b8e5a3e4435f8752a933484414a54978c621752a4ac0f1239d48de2699236a91b0bfc095548b83320a4aa3acf691e160adc793546d89aa1c0a436c86d230d4eb610b93aca8cf29c478a8a6ca89702247d654498d1a1d5aa20c6eb21813e7e7cf8740a757159c26f4b27848e4de20decb270379436e1bb90daa4f348543c3522785fe0c0451d522581363eb2911c0f91f0f44c47e585430a7e3e1a8fbc40509d54636419888ca26f03e48c684f9093543862b4859d10e23f2c89890d788ae3b8e07c8f8689331f5c7e5885510e212625d5d1f711512af62b68ee290ef15b49118baa88d30e042344431898221dc55e90d7098e2af4218887728822fec9138ae4a18f142c0c590c6a1af131c61649b184861a4417a4431957a26c4293842b086221dc870852d0b06131c0c190d718860e9c39691371162489486051378a4e523286bc877157a10c426389cb139e26c421585830e4e435c3b9866f0ea926c626389b0a1af1c9c296858321ad438678a84c717f52af643b8abd24f243849d58c2aa1c349e455e8599136251042928877086215a49e3859d10ea220489390e1217e2b8a7d4cfa91efd2af62cc89b108565104292887708622af45fa836f15be15b4a3690bf18612af629288770ad216744398875207e220493c8abd289210c4296852526d244daa24c52524722ba255ec4310b3226c429285690b3a21d493c87270b062204296842b15794da636c90c0957b430436c8773157949e643b8599288210c42928acd224e522a86bc77321ae2af2913cc3b0a42058c1b79278936321dca3a89b1098a489a870cc3f2896438289bc583226d489e2928877184e42fc56e5137a8be42724d8c87728ea10c4a2088771362025404b944928cd26c6a2088770862525460e8bf5226e0dbc4d890fd185526c64df89c126d226c289bc8770a4a44dc0ad8adf0ada489aa4ad4410ad2149443b8431098a2fcc1b7946d184249e40b18adca8db1dcc39385830a5a2af436c9170a88321dca369495188610c478a8c3b099630b4a20852703060e9ca4c8b9b2642056c9038857291b525c922546da92a5104293887728da30c485f8adea8db149c2188f1510ee15a42ce8875110244f4a4d932102b651b421f948ca9372e7c85f8aaaa92b10c443b9441292a060c6168f151876132c293858f29322e6c990815b240e215ca4b8862a933060c29388770b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x14f48a15529836e54a4881557190c6215ca23555baab647340d4556fa5f64a2aab6c4c31651458e1098211051d1f462bb80c7036e1f447c14bc79fee2f1a818c1b722c640c40ec556b9f424a82ab4c1b72acf459caae87d2867b1b4419e5065a0ca0bda7b9c0a91ee555968428192a93300bca4c55639de209a4774556183fe0f6aaafc1d710e213d42ce555da07e4a8241fc3eb107d556e026840aaab301ec543c56f150d3fb6987931f0ea12f962bb8fec97bf29545ea8bdf27422f92aaac52725dd3ec62c187271f612f5e2598bd6aaa31e7403e536f890a45827e6c6091f993e363028f8c9f9b18bc9b78fcca6e314b484b501584c6405297cc5bb1eed455674082b71d09405630484370bc63e369b888929dc700e480a4ead906a199a642c14d190920e641c87a1010139b6448879f010137ae02184ae9bd32be4064881698933ad421b8eac97972074540ca811d092e9e5d38deb056637a25d3c2bf056a39b2540cdf1056a3a02460c5c90d1d207615880ea8207040c57f47b381f206dc06282ff02561ec43d98ee3207e2072081c1032aa918a6100843082072bfc0818a8117963184453887d105a23046318629282927ce1f988be8c530bfc4818bde82072f2c63088a710fa20b4439903f0ada06244fa89f303e6040c6058c49174e0dec31483c4820707cc5e58c61114e21cc7d381891182318c4fa89f3209e44741cf8c5d0206160c9d44c49831207cc83c84692642056c0b781cf004a06d40834bcb9182459463148c195fe23048aa8c0a91831ce47c683bf179631843c388c125f22e9a5e5c373179631227c6cf8d2aa2302a5e5c6d90dca2f2c62e55518e720efc86c8b6303ee3184618859911821e1c5d3838106e63d22a2ec37328ba37728aac6e706ee31227c6c3770dce5542460cc3115fe45545b181b70ada55644608f8caab330c48aa83a116c5555e7e984eea2ab2bfc618818906f6229c8b6887d060220b4540915507893ee67dc941898933124aa8d55103ee555686c8b62aaa33184292903d114d312639c805d214e2d8a5e5c57b2aa240840ad8aff0af22f2c6244d318f0a34c2624c57b2aa2443c60584c31892554e29390c0aaa31b64373910f1815553e0bc902099f7080c1bf8cfaa093412410452b58f024ad2aa6c20703124752251d02d0b0213441dd8595031214b48ea909f09d617ec5c384a32141552e04a814483bf060c1d381deaa93105424d53bb88ae4eea8d5c5670ad6304a299c5250a66473c898885510e223648d545338a4a14fc2999082a0ef0e7c83b5547a4f629628c4c5210dca462294dc579253555162b680c505fe53828cec6e52339550e1b18543286d55060e28562a55f0e3c8eb476fa55e1dba8bfc0c721ae1ec48bf553f836e4a82a9ec01501cd54ee0bf90a8a2df15dc8b755398b06158aa9bc1c5031207cc0f5553583120edc8ea53b1836e0e940e893b10f8954ce101852f06fe05e4a8881a8a4e3149c3729270aa63056c05e8876a2a30bf48a8552f812206baa96c393073254ae0e3934ca2db45b445354e1a9c2167a848c0f1024642440f84fed836e031c7f65529a1ae1f12a93c095035d549613e82f4aa4322046ee551d82161daaa80c485260952ee0c4951ca7ff17f49ff54998bba52ea9f1c1c50e660eec1cc45af8c1a193ca80429d9fe23f647e685af0539433622b90cd092d4f561bd8a428a2b0ef408d87710aba1584252851503e14a062b89280a6b7528c7bb86d50ac54a561f982e3259149d614a8293045a091c8f050578156039a73fd0571cfd496610b8215073946162b791a8a18f162c0c190c1116244c4431853927c5077e97781de9cff39fc5a150578dce1bac5b74ded9bda04846cf4ec39fae035273fc6e5167d0ae67378e7f057237b2222cec3102d019e222806708513cde109821505e93b3e0c390c69d871b9493a4d6d9d864a546b68efc9d873b1c76d82b71d85070e0e181e89ccb3dbc3878f649a2f345c732432386460c7c1948ece86473b441918f369a2f46147a34a89804a40249ea4a8787d6415a33dc67b24b129b61b5903a94bf07cc8694a33850232d2510c1a5032a14624c5c5e5058a4d6a3b4c18903ee345a3acc7270afe530c3aa87590de219bc3b44817902e29b44c592331511262ea4c8a5f1442262c543881714da15fc5194a87902e29b4a908a329317262c5435521902e29b451094fca933205c5368a21150b0dfc9164a33950a34b49368a32a1570eac9924bb3812205d411694989443205c5368bb3102e29b46968a330a4a288485f877b15112ece3c28a8495070f4c7424a75819619947124a438c5a37ba4c5c7011315205ea928a21150a229c40b8a89176621f2481c1c52a41205e40b89032a4a2a14292859d10e23f2c5108689222228ca481d525150a15b451049018a4a41fa47fd07120d5205e5438817151223f638e889d86e642aa40bd52714662a1c5109525077606248ea80f1150a229c43a888110e244c4292875b120623f448088ff06e6485408a811b0a06144c3858a832832436c38c86e30db6297c83a83f3102e29d420a91cf0c4e126c22e88831139205e0ba8625012648942298a43049a013c40b5527aa4a0efc0ea820700b954961b99081146640ec5105523836e0d8a8aec1f703121de48ae936aaa430edc7cb551d83ee14bca8e94beaa3f) (ReplayFast.packedGroup 6 0x29360bf89f90b2214bc0c4940512f705fc4fc915d1326270c49790d912ad05fe4c989c3125e229c43a88810a4a0f8c0bf89fb28e226ac1b994191bba453a0bfc993138624bc45388711f961cb40bf90df0a8f165c0e2923682ff264c4e1892f114e21d444088731f4e14942cc85470b0627dc0bf911d13564e3c1b994190e3213747a0838112f618b45264f4187c63d029c7c92f114e21cc7d3858313ee16642c289e902fe151c9038a4d93be14c45269390a1bf1a244ab4a4d8b9e1714893870c9327264c4fd92c113fa34b43c1895724da27e24c9c3e3149a27e42c485252a4221c443988751f4e22049de8369132627dc26586e5271e4d4c696895706ea060c389886312f61894216927b13bd264ea908873207e21c4838892f0e7234b467989570b0206dc86f89e9075e0d8c97182a113254ef6a90887511020f8c9de89f72a2e1b643739117135554864978a4d114e27e2a8bca4d13f2536e2928716a77b24bc52689f90a4a4874a908874a71f29344fc93238a4a056c8ce51778a4a4672526c92f1a5a255c0db8a4d19f642dc4fe4a4d8e72456c2e785bd0dfa27dc3728013004626ac0be8a4ca1bf27f486f91b0a2b715ec679514f93ee44ee36c91178a5a552a878c28929b505fe4fc856d02fe145c0c48957036e43c44388fcb03b23e0c86f93bd138543c62cf89f8a1d340fca9f50df874e27f2805c5590aa614627d0c523222d33162a78cc49e97086c7624e178b06425a6ffc14101d5379ea8b88729b0f19fc8054bf190421ff25f6cf5f08d638aa382c5fd0e092fa617183d697c70a14a644bdf8c9240325eec48501cd2f5e0918d86887710541f584570876456c24b4bd386fe2f360bc90f09777453c89d4b858416183430d4b339b5e096c75f41fb83f65472564c3730325266e097877f025e455c3eb48d187461a1a3ebc12f0f06266c09788d1097a064c3eb8bd709661f4456147d789861f5c55f8be517991f5e07c938f0fb623743eb885509260e840c1811f082a125c29f9069224e2f7a468c8d1133655f4529c201142d266e468812f133655b45298193085628ac2bf8a930b3614bc3bf84bd165603ac64583731c3a066c1c08de7164a43a4597902127ee1bbcab7800f063237fc1908e1694a71e0c097499b84022346097877f1d51094e1298f1889470ddc93341fd83fa4baa23ac3b71e9504be23a8b33025e0fc66968192825f45dc529812f07e22fb47bf887d105a128c5f883a328a228ec438907120d214fc8988475166606244ce899b076e4754078811b0d0e2f8c5dd91cf20ea2f4c1f981752449128e09783f117da45dc5298f7f10ea220423a8b33031214744ce899b038a0eec0f884a3244e1a94a5a850328822eec253d07507020fcc0ba952e89470dcc09783f111a22fb223acac9025e0fc45f695311efd04be1f88bed22ee294c23a8bdd298221cc81f812f25422b22097c12f166606dc5644475825e2ccc5f484a317a62b240db83f117da15b48bb8a530b3e21c47e584a708ea2f8a097cd2d025d20d6ab594c0825f0fc45f6917714a62fa456484a317a620d4097815b02be12e45ee415f818e53047d081ca825f2fa40c9812f02be2eea097c3f117da45dc5298ac90312128c5e98179205a3eb49128bdd00ea489ca609323025d20d60c983f117da45dc5298be9159215b40c484a317a60da441a838102f2489c8168b8517ba0e7c06391d501e2538241acbbb02be066c853415f87e22fb48bb8a5315922fa42518bd3205a2f7407580c7298238ac6f2887309621afc35c86c102be21245f18e251c4e388c8b786430bb219a441a83f889470fc45f6934710fa20b443a888110e621241f88bed0a4614b48bb8a53159254cc599818921be28ec696819309460e045dd868728320e7c36c90a723aa066c08d84ef213e2f8c1f4916f17b9128ea998b3321be28ec6968193031221f4416852d2aca55cc0d78091010e128c5dd887d105a0dcc0c4899d13360f141cf907513e5128e0c9818907e245dc215899d13361a1c1cf83a3117e2fc49f1811b055a128c2645573832645dc5298ac910fa20b4439903f02b605e40cc8bbb06d60f2c0e581271b91559629681ad02f255945dd554b82f213baa99cac92a630fc44388fcb0d1255e40c95177959254cc599818307e22fb42628bd30a4655cc0c99177243a470443a80f1110244f451d8383242654c4aa55533aae6432c0c9517783fe55cc0c943f187e20804a9943f1959245dc0fb8b3307e255f686c8192aab70dcc38c43f184060fc2a99d57303260fc61f88bbb2a66064cab99177959212f45ee917714a554ce25e8bdd176a10ac1bf87852a662fa4aad84c7159203ac1f58a53018e38ba1f8c31b098e294c25e878517ba074c5f48701159203ac37583f0aaf32fb4919926d17e155ce1df957917da080431495729f1f3e3c8ea557b831207cc8545579aaf207cca268b32aaf30efc2189573aa3a2cca86fc875110244f2826c18324360d9a5dac4c3176940be940881697ab062408581e8976b2afc25e8bcd176a2f543bc84c721bd2ed6ab981930a5e44bc5e9805d165212f45e68bb5179f0e7c8174bb58aea4cf4940904d176a2f3c36c954eaae7131cab950dfa1be293aabbc11b0ed523fea5288ff118555d637392c2aae7293c55f84bd0f0a437c5e641df81f2077a977d2ef1076)) (q (ReplayFast.packedGroup 6 0x33c40db84c107c61f6c3aa85831896213447c8f4103fe37ca47ccde7022d213606589e3198627823aac0cb0aee115c39687550cc211c442687cf06c51f6e0db89cf137a14948db88b7138e160c67047d7898e106c0ea87b302fe007c00c811d0fae1e0c49347d7aa3233c40ea87390fae12f43bf8d010fb603e46f147db8f0623ca3d9c739083607540bf87db19d212f40da898113fa54643eb87b3214623e2680c0c51a0127f63ed857f0efe4a7a4c0c4c3097a24b44958981098e238a4c0c41519d206d40c193a28fb7106c89387db24da1494825893e8fb7282449b8689074a1f4c7e587db207e208c46e86870ec626bc34889fd09821a044ab890728d651444c049fd926e06dc1df8013003e171400c89ef06c6266434182a128d64afc12680e705ea04cc218484b926e49b449f45478dca435220dc84b0b2e06242a389fd1096429c20d85471412212c69689cf03120f9c26981f3126e241c75b8a051a3627bc06383b7120647544cc80f105fe04ac3db882911593ade20d884b1a5a273c2a388fd1411151e4258d2d08360eec3998a5f22fa151c48389cf126e4e3c4cc9111140a0dcc9cf8825104e40fc82d88812a8637744f7858113fd106e4258d2d083526761b4916a93230ccc44b48fba12e0d1427548df867a13aa427c0c51c51106e20d884a8937437c43a441b8836126c2cb81890a5a5012282c58311f5106e282841b0a8e1c6c47d889d138e48d44e945058836151c38d88fb0936284490c9044883726442b2849b038a16640bf88df0b0e119c20d899d0a0a23f449d45058a0a213c47e8a00909f229c439905b038a3adc1db94532af6213c0f84eb78dca41624cec17f038a126c2b288df0b32161c233841b138e274c4cac71d2469237e4c883e709a6346c2828599215207cc29884c88837173c2de86fd0b321e1c4ed88df1406284490c893f03123ae420d81f31221264624d85971d6d213e078884e92a7470c4f0449ba24e1ccc2a385650a4a0f8c2ce88751102126c4a98927127651c4a0c913b1245254e39985470aca14942ce849b10ea220489380130046007c00c892712763024498449b92a61ccc2a385650a4a167443e882d224e267424d8991138233344e3499186e64e3c52f8991273e205c66688f8932326546668990933b449c1dd81c513a6062452f81f101e24e3c427449b8e66151c2b285250b3a21c48988599224e119c2c3849b10e621240bf899d14be23cc9dd938f0325267639985470b32119c2c385650a4a167443a888110e6416c81f83e32832550c36c84ef02b6057c9c78a5f11d1126e39985470b020eec0e285030a0a14ac85081f10d2203c424d49538e66151c2b285250b3a21f43dc88751102449c1dd81c512a6274c0c48a5f233a37740f888f302b60da4078938f242a064c28180c5035e01d409449538e66151c89385650a4a167443a8881077607140c48a5f03e203c49c78c09109f2674aa2890a893705fc95b849b082a2772425c95312e6212c893896e9097212c4b3895312e61ccc292856b0b3a21d4440884f24822542427d47112960f8c1b994191bba1b6442749539096259c8bc91bf12de1c744a98955199a48d44af4953909645e41d58967237e25bc292811710ea2204a38894b06fe254c48b51bf8046004c2e785bd0f024a9c916838306fe066c11f894b063253da8bcc96712a242461b983a32905254e38e884b12ce14940bf801f0032045c8f288730d22416c94d934f12920474848484fa22e257a425c84f12de33a40da89170e5a15fc0bf84bd0efe508c4aa875512921984425484f8e72456c427895106e6257c48b9179285225ca427d1bf109e257c1f18d051966173c2de87390dfe21761a19242909f12f448b817f12aa213c4a9885d0dca46fe3c1896e909f213c4a9c4c312a5213e20a869108ae15cc3c2884f02c62a144a5484fa37e47cc4275345863243ba674c59107ce134c2bf8ce89b57025c22949c384e609b46d547c78a461f1c89889c2a3cb15a422b9344a1230a8417b839f12011c8643e87b902511c7e38e865889bf55343b5441b8a3a167c43e882d10e6416c7d388712262137c457873f0e7a00e42a1853f0e421c7c2f18cc32122473c24b841b23c94ec61dc87330b2a0f9c26994530ac54e462918569247144de26e8e66893315b40db80f9093244dcaaf538f8e66151c1dd9452a4ab1b944ff524997ca241a90cca030dca28428e1c6e513c945d61439400a29f0dcc1e449f78dca27da8a2c45713dd3ee67dc83caa1bf2204a0c4f41a49227fa75bc18928093ace07c89109097115c2bb83630196212a6b0cf0d1e520adc7b54ccd8b0233ca526c52d0b0613aa4fec52f280927ee43d89c693f332cc6ae8d0493ef1cfc82d91748dbf1b7c7fc49e9818a45124efc51d2385270e4388116935726e44da90b712950c8e12682f0863b0c8c18e4993a4322f224bdc3b11ac1255e6788ccc925f3acc75b48fb8e5a151a0bfc95713ee437c4fd817f13f23d0410088fb125e0f8c009801f0efe130c25e89df13d2039c92a4957a1be27ec0bf89f9125e25ec4fe8993138629344ab83a507c632cc78a815b094626aa86fc17f13f23d0410088fb125e29344ab897b13fa264c4e185792762031c25e89e89e8324bc526895712f627f40bf89f90a5e264c4e191670fb62374835912f13f5) (q (ReplayFast.packedGroup 6 0x220c3018d869a874b4c1588d2f1a86352c66f83391a9235a4729c3531a49350e6b184dd0146227c4188fd91a85390641b889b112216a43174e09a42e12e47ed4df3a31a18ba6f3d0ed04b640026f0c4d109ae142c27e817d035d370626884d728a936f62ef82570c1218ba2f6c6110bd936e626e846b17b1321621b8c849b6b0edc1ce4bb7824e0c1a328c6e5176d17b626a84d30bda19426bfc055024a01fa68bc03d09a6135c054945a9a0313f49f04cff8c1a339c67dce9b0d3103fe3f787af01fd0af615e8cfb1c4a0adc7044cfb857a0b0c15a8f06857b3c8c70682bd1df933c60818c308653345c6bf8e5b065239a2676cc2507d630f25d3c64f0e623f8414f438d871a33b215ccba7057133a60e291bc99c315ac292928323b5331683991da99871b94a234c878bb2181445291dd0c5d321601794ac93cb15c44f2492b807624aa48dc029123531f62ba93ba964f021c5934c4b8a5254425f1c2bf298d277e2b489de935717ac4d544e7856e139a192c32519092af609a9500949b179c7714a038d9a53c24ffc56d29d1017639c805c93fb01045f1465d859e31f205cc0b90cb927ee25a817e93eb12ac0bf45b589f216d24f8c5812299279e145938a93cb148495244038b02100a4f1c18327f927862909440937315fca1149b58af6507a4d6c583282526ae01d83fa93530a3c0d18290932715b44c949a7818e15d481f905b2542072c2a1815b208126960db8b8e9343060c8184999807a474a4c0c03d015a321a4abc287299124ae2f592c50411242e025833f047123e62f28f7491d716048fb425f84be23ac6e0827304e236e2475c25f1b6a3ba413a8ef084bf097c475825b04ba372a475c25f1b7a098c78c425f84b2098412f8dc284a723ac12994c504b2098476548eb91d6558c132826d1dd923ae75e8ebb04e63b02129c25104ae094a42ec5e526c51f2e2f18ead07f51dbe809898a8edb2db43728b728ecb433c3aac517214115f63b9925a8a2b1ab428a4499877a1ab408d876f0a2a1d94910441b8d5a06241de811b0a2a07c428991ae83b31c9c3b9876c818715cc0618161039905fe20d87550afa12643e588a710e23f2c0bf868913a505fe20d81830afa1f2c20d817f0eaa12640ec45c585f645b20ecd0d903b1162e1c0952683b316640ea81b7114e21c47e5914310ba081c0ec839f29ca03c443a88810a4a49b4a3889db134a485428b86a50b16171400c84c5137a0be420a824d1076025426589fa90bb10c402e88f28f97106c2be84990f9643644e747cb82fe106c3aa857d093207542e7801f0b7a00648ad86fd0c52047486c89d3138e23cc37280f91c82169472b4499883615f43aa817f0f9648cc42e849903fe06dc475852511f242fc50848f9836e07fc475940903aa26ac4538873207e0f8c7d491070e3a44944958a0291d750242c58a05141226bc2bc871d1a6e1b9c4ff903319fe333446191450a8912663aa885d24661f2c2be841b03aa05fc00f8019023a12645028907135e03e447c4499914e21c44ab8499121644244754499836e229c438856d0a4a03e424c90e1296e488c348839f13023ea488389f1199a28024c0d4090026007c4d482f7054233340729313135a37824abca1113722444911910690bb48cc3e5841b0afa06dc3aa817f030624cc42e926d1d665392499c37f0f6524ae2968fce92471b643729117102d23e618d86e72812394a45bc36f1d31217650290b714111f6e92a8a048faf089c90847cb8b9e1d542de87cb0dfe0f8c37e885d19651f2e26183e31a0a106c2be81b70eaa173c01182030f96280485b8a03075e4edc67d93448f9715f40bf841b0eaa162c26585210f9610543eb818310c620ec42b87d5223a459c4da8cfb14211f5e37282031d4d1f2e29081b713ca3edc4d38cfb216e279a2bec7db02fe106c3aa857d126e24b449d80130046007c00c915b109a24c40c18615098624aa30ac5210996162c20a95708afb14940bf857d0fb624b43aa893b022e21c48988575083621343eb861512562f1447187b383fe53ba30ac57d0eaa24ec3ed892d0aea21343eb8525022e21cc7d385990026008c00f8019116e24c43d9861503fe025c3e548b792762134292811710e6416c679854d0a9e4ebc935891e909b0f8c36c86e70dca248c88b89328fb71d542be893b097a24dc2b580130046007c00c8ccd12621b943d983ab269e1f5e1b491708f671d5449d8019003e008c00989310dca24dc20d817f11c64c2407c88711f0e41122bec9270f661d5420d893b126e15f449f942b11ae0dcc3eb457d88361d543d989370afa247c1b987d70faa3e0c0da93b08faf24ec4408ddd22b624ca2bec93b0b220f9c26988fd127e1ccc0c183a106e642d481c892d036a15f42b147b38eaa106c49381bd12751d563aa87d70f661cb420d87db0f0222dc4268998916f106c3d987d70eaa1f6c96088b724da268245bc7810e5a21363418cc524d51f6e4e7912724da276a3aac7d70f66106c0ea817f003e00641588755023a1f6c4ab884d249227ba426cd01036e212e2928abc8fb71f6c49392cd12591f6e3aa82b10026007c23380e9124e1e0447180f90192378a3aac755124e4b04425475589821d544f789c1258249b44fa4755898a032c0db83e30eaa1e044e789bd0a4a46dc45b89c702b629323aac0cb0562) (ReplayFast.packedGroup 6 0xa8c1ad81511a5e156c2ac84d10a0e142427e80d100620ac44438fd319be357c2fc85e91ab608f43118041191a53cc16e8437072e2e8426e87928063034415181511a5e28ec1658d6302a234bc15180d114760b2c2a4861d06b60c6c2ac82af06660d043ab8cdf1ad6359c6a48d5f0d8e083c32185e10062134430284910dca25f430d87c32a0912464c18ff8855f0a8c0688a3b0466187424884d109aa0aba248c4911a95134e2b39170892315242ac81511a5e0a8c0688a3b05961d5c19d873906b6187405e855709a2359c66f8d5f1a92321c4528711041e10ac44c8fdb1faa12446ad889f07be11ac26d8ff90d9226e495a9411174a2e5408183c121050abe37e87f881a3203c11682a306b60544697821509a6135c15780b3004a018c2688e0901a10abe4078887045a08bc30e82a306b60544697821509aa134c26b85070a12142c63c8c891a9609e431180730baa0abc0124c8984f60a146aa8cc71a9e34843028c818246326a63cc22d045e18741ad81511a5e085426a84d309ae141c284850b09fa0da40d7808704f6009431182af0ba9221e1618d62901f08bc30e835b02a234bc26a84d10a0e14242f4862304f2203c37e87471ae1203e30e87f99abe352c3878d6a8c3b02f42a486bd0aae187424882a306b613443fc828925a60ac46b18cdf1ace356c2f18641006211ac44c8ba31faa13741fb8cf71ad61e4c21581a31a92352c9c086171ca51fe635e861d05460d6c06843258bc61902068cd63191a359c6ad82c3024e00a42f1846b0c82226444d879d0f520344002807c85470544697824f0546096c407832505961fe2192c80f0546094419286bb1a31203e15182511a1a0a8c12e825904160d6c66f8d4b1ac6359c6af83330682190c306861d1a9235ac6ad86c70bc213741ef8869106e227a3fcd32919190a8e1518d248c83190c235866a85470a8c32086171a1a09a46af46418546093c12680650c8234323c4cacb074e2a4a320c26719190a8e12782a31a8a323432081511a5e0a8c2f48cdf04e209d40188d631ad6352c6af833305be18746a48ccb1ab6083c0a680a100aa0f7c26e87891062227a320c341191a09c46a5461d89a2111c7ed45e9842a135426986550bf21752151c617054609d46af42a3991a16dc12781511a5e085426984d700820194151823c86b7054469782e706b50c9612883248b6709749b9435b86b60c442d985e91a1a0ac418d8251043a1f7c4018ccb0c23048c18345e982a217a469745b382a234bc2f4835b062216cc6a5861104a23432308c31b1a1a332c02d812301420afc10e8a3b0fba1f941c187ad0f52064c07e903b201d0d6e0a88d2f05ca184419981511a5e0b846a48d5706b63492308c5b31a9517a61708d248b67054469782e102a234bc17285b28bcf09641398d288b6734941ab8d568b5b048c8e24225857e34320a8c225042e0544308861d0bce0da42f4834f0b660ad418d8d0d0b5a358a2f4c1510bce17a411246118bce08940a886110bd30cec35b85e88c2302f42f3836902a20ad414b82d10d6e0a3c1298a3a8b5b16b480e8bde8bd335ac3878d5e8bcf08942f38d4b066634322f3c151056a0a5c18d855b0ab2221c3fb87e126ce09441cc82eb1a490c46019803119ad08961128d4882a308946a483110bd20cec19982b501460a5c2688d251ace35ac6a582590c222e9c6af8c8d0bce05446ad43119a1a17a418882511a490c4618d82b501460c449b345e999be089415a80a3063600c46a4864106660cdc6b38d0d1ad6336c2f48d768c8308946a4831b0c821e4c15a80a31ace352c6868cdb203a16b23c9c33b1ad51906109829709aa134c26886110c82357c30b827d0be6179c65085d51ab6485c33c8fd28c831b641a746118e1e352a2d9c4d509a648122d8c5a50f0d16ae3278cdb0c0a1ff44108696864b09746894225856a028c11285ab1a1a352c1a08cdf064a35aa2d5c2b501460c6c01985ab029a337a2d5c5ab27d60a7a188c6410fb9089615a80a3052e083405e831b0ab6155c26984d7044a19043ee85ad0f2600c40a68611062216cc2d8835306a20a7c3fb878d00a63494109861d05da093405d82eb004a08b46884793844a0d4c1a88cd905d6338a320cfd9053108961128d66864b0c94308c7930ff20a62112c2b50146336c3fb8fd910020dcc63c822519bd16b601982650439089640787e1056a028c106831b00620534188835306a216b42d982250f1a014c320824f0c2119068028641197e340c1748d1098f30ad40518cdb1fb220041b98d5f170b09cc18246418c2209f46924611996a34922f3cd4307d202f42f98d2f0aae13442a482b5190212442f38611192611ac320823d17b2012c26e8c788c8302f416b4611817a34bc15a82d7017a15241f485570922134411e8a3b009609c466e8db91aa5179e6a1850b09fa46ec69785f304fa323412785e7006a0f7c10884d509a62e1430885d50c8234940938057201a55443fb4c819a86179c1ef82110a1613f42f68e5b23762e1613e824f1a5e0ad40518d670c9e336c3fe8e6918f2320419c8b850d8e3222734c2b501462e9c6924e5b9a96350c6978e69056a3a6472d8a3a9d3309c46464e6982b613f428581ae9a871af46a14e5b814608442f682b10bce0f7c10684d509a6337c6b383390c9e352414f86c70fee)))) (q (q (ReplayFast.packedGroup 6 0x3174913859b1dd64cac1ab8f1298bb02441464c0596e20e8c602495992b255ec40b8c5d2a2a20aa62ecc5b115a27aa62dc2ff282925664ac83a316e1304e2b68599169a429cabd83b712061494aa6881703261674078811b10e221cc6199131207e12e462c8c2091a321f4416887120e241ac4688c1298b3473c2a08b8e982b2dc44808b6e980b46b459fc525283125769128c2092b3413c59f4741a9622dba371c0f7227e0ed40c194e5095630cc07c84c1102d1b6e5fc921f187919e61038ea881ef03dc1da44a58d224f2a0ddc4a502fd03de69680f7037648cc5b846638d5651aca2b868b0cf248fa1d7cb6f243e2cfa0ddc183075606ec1bf934f102e48cca7280f9095631920ddd2cd2466305490f8c7083730ebcab040f79a5a524c29292cd16de338c59f890106fe41d41cf934f114e21c483891db0d22205c439905b207e44c4480839f0a4a21d46718b3f0e3a25644ae856d180a2cbc5c780c520661d0429e8541037206ec0e586d90dc61b6c331815b069e30ac58e84b916aa03dc2558b6481ef1a441cf85890d2a473c20a886901e203dc41d82f90f2a0d6413d802b1b9130ae17e83751e253016150868527960bdc60292bf28d601ac06e9384980b038c87a42a58cf20a9416b4bd981c24afa5d1d23316192d7624282da95f30a849f14a8395063ca24f5c90317d525ee06281ca876b27ac61583b518ba25ec62c926d1a5a2d721dac3b516ba43549198c2a93db22c486049eb92f631644f58af8876b2be44bd89ed076a161c3bd80b493db25ec62c89eb185525ee4bd877912f62f644f68c5b11fa317205ac733016925ee5d18b5d0e22153c363897b185630141de8c5c980b27b486f497b974625ec5ae4ba393da316c86a8c2b04061e1457c936b036e15349208ba297b31e146154ba3a16e3172429d2ef10a527b63c18c2b21aa45945ae40b5838a165c1dd908f016a3e4a4f5c59918b227b44f58525114e0dcc438887510fa41c4440882d28321b6489d8c05229a316c870906b102e0f2c62e939f060235645ec8ba30d5645466c3946aa29b3014453887d105a1cb41b989ed13d60f14456839f0afa317289dd0d516ba31640e288a710fa20b41b9913b209e487c1e58817073e316c17f8f9717b1451604d8294a2772be462c904f21aa2d741cf9536a1c3316489d90e118b944ee86a8a5f16b943861d18900a1bf23f462d50d5a1b22be2758d1a31d623e72867c0b90719428e7ee88faa0932f1c310870c810b02149f349aba09226aa84cc4851965425e2cb831929461b54aa05073808e53624c1c98324dd36d63968db48b2705fc2c99236a097153c1cd4edd9dba3c9c15f8e28a08314b426892d9291140e60ff92d0a0631b34386501d83fe0e0c909500380160054076500180ae182495e4ff59ffa4dca7f0c72d07353f3e1c1922c9f6f3b4c7944fa584fa3e1a769ced31e193e1e30b93509f0738141794f419ce23a041598e84837f3c340df8f289e330a1c63a4efd9e2638641618f449de30c4c8014ebd815a3af2776ce110ba93ba670286c29dc73b4477f82b31e2538462c187290dde1d4a702c6a702fe18d2700c68325c1363e7938e29056a3c2a6c4cd8904ba096c6c74d899b1209d47024d8b9b1638041318e109da70ad47154ecd8036003c0764ecb89a254e20bec011004205f2760c017001605f20c7c3f3031d3af601e80ec9d77046c0bf4eb98b0643ecab78e169d6f160c2784eb3aade425a756cf7d0f893a66309863e9cd3188430982529c1f006c00780e49bfb37f47074e5b801a4c5a729d26d152938f62fe863a9c6b010411c4e2d84362c7a70dc0c510c137f671682c11bf936e676682c1057e38d26d5c5b7238d35de1a0931e8d571aac38594b49aab006c99a4d5383a605f26a7c39325560e626a1ce911ce20c9c72c4d298e5a1614a244d198a4a4302689c5bb047d34460c5944a9a071cb48f04ce999d209ac1388eca99d33c641338ed299c70dbc8bd4cdd818a454266bc56d171e422caa281b519ad336643a888110e63e9c2918e1b26a5335e07891988e431c847bf4cc78e660e7265fc5130a0636aa564cf79205502d628480b48ca30e04a9744a79a5a064c1db851723aa140c0e2849902fe1ccc92c8ac90a4a4c2443a887d110220b4a38871928320f2c3129227094e1b641db851723aa42a438485030ca2321c9f18f7705be327627790fb13512b266968ac8992715e47fa4c899f4a481a643c3bb19d131e62f1803507ed2e962ef826f1ee92e8615b812509ce260e71e830692fb15b493181ca914b1bec84e489f86de502a42bc213042a0bca407c03b234d1fe69d993f88f871084510477d8efa53f23c9d0990d8617c42f790968e2307dc9b546c9952207dc55a44f78a5a13da363c18903ee07aa30ec2ed1df5155e3738f4689b717e42fa8328892308ac16882d30d16039a1adc30114490abe7be885685470edc21c422583ce04ec103421d869e1d1c35040319ae21afc15182af06b600c46b18225043a0c462358d5a844b134410e8467092108768e886431acd054609380d68063358c1518225006202f416d831b06220abc10e87df10061f9c3cb835b02a234bc308831b0bca28ec2688d671abe332c3218641193a47446ad842b08ce473498044918be25432157c0311a190896018822481a3016ca0b40318c3a) (q (ReplayFast.packedGroup 6 0xddc2518687220a2de60ad882709ea40844408b78a46f436447e8a38a46b2d84293902d16b1488e86c8a36a44328dc5368a62a433296c5368a30a42743ec4fc521181720e62903d1b51069481634282a1256632e416983392041471615093f1091a51aa475d28d23891aa639983b9072d05ee0bd88ea8a0b071439983bb24b214143544d599ab24e7a824c1790a5a13440e2818920ea4acc15091670546514c18a947b114a41247c1516d8b7a173c8b64173821e05cc1f94fb18ee63ec28fbc3e507ce06ea8f9c72d10692f1e1508bc6a3bb29b460c50659c0a419228ac2a10a29471e0bb88eaa38b402401282a7198d44ee1c992ad073111862c08461227655ba8e1d183183130465b68a6d1821410e81f905b20864a828dfc301175920d60e283b7237d057ea60815f106a2e04439815b0a860fa482d94630e7d2e060638b81298146fe92c8438a37b05c40bb83f2a35f46bc95b51bb880213ba875c54f036a43aa5eac1f317a946be907859ea33b05c40ac4fc3a1f63f0a8ccc2fb18da51fa8bdc213042a0bc20b9c17311d510ee28f843a878f266c17f83c6a2f305fc96b4c7b8a9e158463d51738d064afa084c10925ae4e34118926897b31a145ec4c89818e32228b6ce0507ce491c0bf4889819629f21b8c371111121e638e8878991332240e5516b854208c4169469d812a454c34e5149844e32f48a48346a17b089c93443c78746266c1e386631046150c85e4f95838a0edc7ca5167823654d28a9c21304220a32271d17309c53f1e2c6916703063f1a8a6c36b2a3d44ee345937a88e713742394d5998da20922c5c5030a2e162a3a1c6f11ab11ab639983b90d56515c15092f1062a0e640da81d1017a1d0c168869f044e1456a3793ca83b3145435681d8a257140c32850f59eae0f047a4465182ea19422bec86b0f311456399857c83df0ef40f792c902fe063a0f7c3bd0a2a046c28b81eea1d3396474f84dd1d4d435686a90a0a1c30eec7c950d58776145c8ea50b1877607141ce4e779cee3a1c1318d9ea11f00f4a8380e6a0e711ec2448562a0670b4c83982d6978f0b4ca0682d68d5b1a8c0bf444388862f1a34fc6ad02fe1a7a7d1cf131e3a0d5c7754ce182c64b1a363c7110a9e1b1a65dc739189f54644cd4c1588ce4d2a602c77f21612e2e7d1829496cb0a8483a83810d392d561d78cba963b0eec26f495d8a6a2e3a4acc2a103250ebe1d789591a5a2a7a4acc3af12b24b04586878312b925661d78b0b24662c3486288d910aa25644aed26d161125664ac8817075e30141da84c320662bba4acc3af19462c2458584c515de4d24438887520e2220489e90c515662c341c181b8875f30141da895d075e40e440b80c7171634b43c08577114e21cc43a884911020eac916933b06d225648b886d909621d445b2866122a50ebe5c58d2d16de257460283b50aee14945aa8817018e4c241d7887310ea21f41bf8c6d11021ee459793b916e23054670839f0d220f5c15082f701e253840948075189a2c745d9908f0d763302626c27522712d566968b8b12ba2dbc0ff84c516aa4d24438887520e222044ac838303720f548d98b70971730141da895d171640e48704b8b980a0ed44ae81b7189e43a460283b512ba34b42bb81ff098a48cc626934710e23f2c86a94ef06d20e0c93b8b8b1bdd43a660283b512ba24cc870c81721bf53048748872a1ab459c638421d843a0b4a4aecd2d180a0ed44ae878320724b045b688172ad231ba4aec95d04061e14a6e854d0a9e131c40b8c05076a031c9359306a11f089c9f786078c0e0b4a827c18b036140ce5e284b316013a76005953c99471e1410292a6989b31345aa4c83818e538a636d05b207e550a34ec2270d3a5192163c2fd058d313e41a8816980b12f46024c4d989e460c6264c658af2269437394d098bb15742af926a980b119c07b8b09259a25766968b6d036e31b4696895d16d92e8e7a282c11da1257e17e8f2892bb48cc85b8c6e92b73ca41e88f1c92b32d5489e8b1c8dc7038c11892968cc7031417f912a88c70f4c74e40f7876a03dc2318ae30cc6205ca268a9f03120edc0e281f1299a21f44168373115a2c348938b0b243e4e7c56a8ac520ea256a331d57b289a2a7a231cd2d153e49b45d1410587020a5206dc0db08c6072408294a081ef03dc371866291a30e041168c5c8cc716641da895912ba234483a8663214e55ec1db954d102e03c44ad895f242a5514609495f92b603c4aa2812f11fa2faa4adc11b02fe0edc60292f107e5198e4ad895f16de0dcc453887110fa41c4416906b07962dc42608817273e0c04597866316392cfe338951291a30ed44ae89590b321c041d781c5214e55ec1db954d102e043c08d817f11a2485459f8c13190e0bfc062928d1c1e3832609c4a7025d2cfe384873324b21a9435582a10d0a4f2c6638c8326a24a342ea800f045618e43008bdd05a923462b6859f10ea23444408c7128062cfa4aec9590ada16644e289c7169a1b6c0e28189214e55ec1db852520ea0a8caa688170b3a05d4078811b10e221cc6199131207e304ca708c0503262e3c17e85411732473c4ae4c13817a03140c986852785301634280e3278525662cc85850e5a1a044fa91271826256483a8f910db230140e28189214e55ec1db890319460e5c151954d102e0e647e2901b05be) (ReplayFast.packedGroup 6 0x251484d94b50d521c249468f7705aa2ee40978e0f25521b9c1cc8be705be0ab4972931117b618e406389a91fc638a216ac00f0d4a52d43848503128a1aac39982a12796361c45987010c0248fc07382d504f609e40d746018c7208ac3008abd136522ce007870909ee4b942a580e70cbe0b54115931090a30d9c1b9953501e2459c0bf8bef140e30646348903255231cc63785790dce46f442890c1116222cc898905b208650b408191cf205a314a428c57906ce13cc2938c53205a040c821885123451276abd8367093a322e5288af91519265e645810318ae31ba24ec49d20ea20a43db8827110254d408a80f122ce05fc1db818906ce3ef457c89450e66265c90a812f106a0dcc2818ddd0ca22f9c913817322362f6a7ded16702fe0edc2cb8bef140e240c8248373191631ba24ed53522ce0624abd836706e6209c440882520b6208c89880f1076e07147de89450e66485435492590e120c3c9468f772136093c8818be1177204bc373942d21b6127439e8715239e13cc8d191dea2071c2435587330d4a25144138881104643740bf82a12796361c12183650a06219436c9299213e13bc84e854b0992197c1ff9310a1370efc1db92150a12140c08a8597070a501c3a092271f453ef64138881104a416c1df8bef183231a44818c730f0e1b9c24e873d24a61c5274dc60d048a3a6c34b4fbba686426a75dc2b105660ad473892091be139363878f20911303144444cbd81d616049014c8b9bba31ca5b7c4af05b528c611389a892d7066ca4548fd83320a5242dcf3f1d22079c726474fa13e3f7224ec823104a209c898905b110250b424e84f321b51d0635586a50a290f1e1c0914886cf43643a083670e7212f4a8c84c713360f1c64580cb14611d068b2836689db1dfc83744bf89861dfc2bf87390e5a54644cd80eb019638bc27694390e9d11cea5f8ebb29750f1e3bf906f25f90d9e86c88fd21020f1c25f8b610402216c1b38b6f07460dcc2b9852106ce22b444e9267104a209c2a1903f11020d8c0e88717133602f426e9269242e3a7a1e3c37311fa42044b7896b0e822d0c1b38b6f10b628dc1e382a108e60c045908381217a51ac5bc82270d0a19fc35080e716c2056c05491850db232f418a8d871c0a092417a447391fa216c1e3908106e60ac41b38b6f12da25a423984bd16c102fe1b983a30ae61484456889d24ce208c41288270a861c94391816102ba4374838903f11021d8c0e887170e32181405f86e9230e16d40c2924488e7031c1d185730a423eec7de83c90dba208c4129071207e212483487630a8614fc7fc8473220543ce1248f8291fb23f442d50ad8a421b942715025a15a2efa42dd0d92852216c26390811471313e1b98fba90b7436442d4a6d86f618b481283ca90b750a442d908116ed216e42d85210ae61b9425e8103208622cca0c485ba1b2471a3a0ca6d0e820ddc1b392a9098e205a3a0c85b0e821ce4a8c83c68e830d9c42d908106ee4aa43a0485b897a216c39c90f310c2031462750f386ce1dfc8ab912716e1216e8e38573223a43e4430885b0a86031c464810321e645745b051c786ce4204a148b70a08347fc6594367897a42041b3872d1e2a1ce42bd85910efe131ca8c899b208238ac06280cb2431022e04589f297bb01245ee504d874e41328e2c1b7274545b63068698a2a716dc947514d8bb234ca858c13323a53b3e1f2916c9cdb080ca6e4ded8e6642c25d2c02d174931e62358c78933304c44cc4d9386764f7a5f1c5df17c52b8e1d78ae298af14b48e34bd780924dba5d9d15324e92de61c08bb296d74bc48f04b5b806e39b253fc2631f1929e62888ece8eb31dcc3ac49a5842a4a5231ac5791349128e1d1933c86cf0dcc53f9081098e18d4251857b244228dc8878179096e0e8434481830db21f54440881b28321c541b3852704ba29e47e48a4694ff128c0e986352102131c3bc923692e3364c6f6812517ad1f462bd852905b60b4c343c0ad14fd18d631a84a3097a074c3bc84b3098642043e88b7716c2227462b88ac8c6b23f425181d30af6456c8408687221e05e436c86fb0de6047c3bc83730c691a1e84084a300ba074c1df84bd098612cc35c877919e22d6c5a28b6b134e0ddc6ac8415104a214459a91a30d0e0a84078839f05ed128e2639263094607dc91144a386e6128c5bc89708947498c0fb8971094605e465983a3078e45341808b21238a496c85e514d83ee498c251857b221e1b641b98fbb0a4e130c5ac44a3a4c625c40fb84c7229a298c2518a36a29b436493181f7229a2d0a211c42320114536931897103ee4534a5788ad02b6150c4128827204240fc44086d9254248d4a0c526391fa25c292dc4c3136925c6a1481f712e243645bb52558d4e303a924c6d109ed48167bc8a7e92e307dc263915b285215ec924910f02f21b6437d86f306e648dc31accb321b225c431a9255273e0f141b88b35073e2c8c150920505ee4c1485e5255a1b2209441389a71102040ca0c902d0a4e2d6a924c4c7285207dc91b83bf097a33c44d388b321b22d14a38852709862d6a923d02d02052de61d2939d24ce2de41e243c787460dcca3083c6a47f3ecc31a943482134acc150831302120bda62bc8250a865572623c6211f051f463e886890306315caaa8c469b2f048c6cb51058d4a0ef442b44a3874a))) (q (ReplayFast.packedGroup 6 0x18145ab88670c36025c3f58813029e36fa428c72d20ea0a843418e0105ae0364872885106660d0463d839a90a33d246e48f1304ea1b047a146ad86f60d9c0b9803f21662dca25dc17306ce00fc58f837b077e2d041c292a916da14b424e8b730b060dc45988eb905f63d2a24ec5790dce41721b8c683178e180201fd0d906ce05cc42890d906e200fc0b9836716ea28d45b9857909760dcc90a85170d5a1aac1dc86a5093912ee0b98367007e28d45ba837102e60d9c1b98b730af2485428b84bb163e1ab604a858b10f6216a25dc36702e62dcc0b9836706e615e41e58825104e40fc440913d16ae12ec5af8c6d0d5a2cc242dc15b16da1db48d44371807e0dc486c836706e605cc5a08a3516e615e41dc86e70d4a13045af84c516ae149ca3892c3116219948988b311f3203c408691a516cd12de09d8f80893b2c7c28a82fb166110e629384c516ad0dc60b9836723ba2dd201fd0d910b600fc0b98367077e047c103837100ba31cc1dc8e930702127425b437186ce05cc01f8b7316ea485428b87090d560d9c0b9896712c60dcc21c939f06e22cc48a88b1e88730ee41b9817306ce0efc08f8207104a209c4408ddd16da05e45e68381163e1d0489e8b3116ae31b421c403f807e0d9c473912723b9239e01f885b86ce05cc428d12716e920a63128f84807f0d9c0b983bf023e081c1b9903b16e6258c4b38b7516820ee435592151a6e1c246088851163e20a417f8b3105421a949e58d8705ee091c01f827904fe26cc8c78e95008a23aa01fc7090a2e140c4c4803f1eee331a414c36716e61b9c7dc83cb0a4e20a2428c36716e61b9c180837114da20a6412836716e61b9c2bc8fa7223a2db41b38b7316ae324c821815b087340b45af417382e6424c21c46018d063e4221cc43902e512768df8a8a887355ec1b983a3093a10e41b381c52a6a0edc07883c520c242cc41285430a6a1c6c81f83630cc629f45458585072e216c34083371f2112761d18439076e07141b38373078a418441288270a8614d438d871d207e22041b1866324b22a2c53e8a612552205c50684b90db2554c53b4439aaf654d4078916707460dcc1e29061104620942a1853f0e3644c481f8f9506ce2f84528836725422f6c8e784b917a10b566df81211c9105ce16a849d087205cc414885082e72144300841b02fe0ef452f88a710ea220443985c50a4a239ca0c953520ea1ccc3528945022a1dc452394250a0631b40b98a4090a318041de8a5f0b8a0ac4428911114be0dcc20d817f077a229c43a88810a4a06249f18c8725e242a4a9a921505be0ab42818709170e1c5c7bb86390db232742224851947a251490f8a468c03229c253c87d105a316a21cc8a710e640fc2e2856d094e1804428843903e62f54864932088730e044538875110214940c48911121a0dcc0e283b720ea1c6421c86250122492a428d57b1491180630088a710ea2204292957b121a29941b990fd2182205c36c8a0c894f229c43e882d10e640fc0c48cd6893b0b5424e84a7222221441b38a5f083605fc0c48a8b06e641d43998829106a291417d9199079629f44138c571102377440b485190a2297c1b38a6106ee4aa4282881690a3297c1b38a6106ee0ac454586e7038a1aa490a92a90e124a3440b8f771c1e4b944448a7d1c5219949738e24894f129c16a4829883605fc0c490750e6648548958834894f0dcca9a80f105fe03141e588290f6e04aa24ec367093a55ec546449d893a0bfc062811f0562129c2cb81c52a6a0edc3968399072e0b7c7d18d3d1c1a0cdc07590172225129e1b38373093a0bfc5048a07031231cc1e58825104e07141db907518da22044cb8438893b0d9c60c849d06ce03144308c6f06ee0bfc5048a0722ce54d45068c6901e246f436c8fb906ce13cc29390cd248e314a24ec367018a30644308c6f06ee047c5048a07056206241df8c730f0e356471581031c1e315c151c1c5054510063c38f4885ab127442891110e66459c0bf957b114e21d444085250312485428182d520ea2be441a812f0ca2129c51d837b229644f46ee8923149e100440b42d5aaf6267c16a812f243e292a4cfd21518260b5690a8709038a1aa418c8f77076e1ccc92c9535021e459c0bf957b03120b52428d535022a459c0bf83b7114e21d44408525077e2144481859b133e0dcca0c86d9141a27ac9548bbd20ea0e046818be782ea4fea506d16702fe54d42968583237a4272428c3b72af62f9c4288a0d14a92f9e10b92b3133d214630088a710ea22044288a0d025e30245f54a0d8c023e542ac81c50312459c0bf9075054608c40ba9535022a0edc85488a710ea2204292859728321b641a78381034a501c4dbd2b3062a0a847c1867f22d521460e2818922ce05fc83a82a32a6a045407883b70b2e14b40b986510206031ca719049244d1806abd88a710ea22042928851136e180453290db151d26de506921f136d2146453887511021494a0c9403183627846384601aa6a459c0bf88a710ea2204292852d237a51e484f84ef02060fa45c0449daaf60d9c24e8c8a85ab0b543a0449d893a459c0bf81890c0241d44288af90e6620d41b88a3b0d4a194428194b490a3180424e8367077e2fbc48183730f0e0dc47a48381175d180642883b7038a1ccc92c836706e654d4087916702fe55ec0c490a90d4a) (q (ReplayFast.packedGroup 6 0xfc6968bfe865f0cbc01f8c431a5a2dd2197c32f08b634c4197c03f21022d4a0ebc46d03ae12741978bef17720f361d3836f079a1aa2197c46d065e075c24e8423075e0da49548c19074e0f32211c46d065e0ebc0eb849d0f6615cc0db88d318322984ab387431efa301c3e2868d03a202f495f432f88da12740eb832f0e5a0eac15090070846173c89d43cd879a118a197c32f07560a8497183930e82056c27947418a5a1d023a1d1c3182d0cbe1978a09140e108a197cc1906de31cc37385790a5a06dc1d582a125c60e4c187832f02b61d06924909c8d533a447a483d11e7d13ce0db83951efa1f14892446d83ae00fc5fd849d036e13cc24e81d7007e310c3a08bfb0a5a0dbc2c18739007e27244e681b7072a3df40d989e30a6a14fc39188b10f8a211c892912302b61aa438a84eb0a4e3fe41f48c23205a11b46164741807e31048c18c4283af32ec0eb4395874e0e52392c4d124091bb65ca86ad97ca2e5a354cf7d13d9075e24e858b03ad1a760938e2a8d13302c5f284b3181d198e0db8d3121f20eba0ebc1d7007e2ff48c18bfe894b18a440b4401807e12f42598cf117ca30e20ebc03f03260dbc0eb8401209a12940d944f5874e0f0a200c39f036e00fc1e184c714e2559c25e8c2e83af06dc01f8c4508021b9c314818314e613d48ca81d722860e7c0788c390542535227ac03f0fa61f5464989a71102056c6188717205a149c613446388c63d5a24ec49d197613d46968b3112ce2d044b183c5075e108e396852d0b060a841d592b31f2e342c89d85bb0da61bbc694909d1c2e05dc211905289eb127465d803f0326240c5a744f3a1f230ea24ec03f093a064c2798d2d166113ce24e812f007e064c1018bb5210234c45928b3510f22cba24ec49d054213cc1d58393061e34b45a08b7316ea1b9c671836f20b213d446190dd20e20d948ed84a584861292279c03f18822fec4e58b4f139e310c8b395350dce0f146718c3501e2416461d84f30a4e230c8de8c23226240b48d18c2c8b8b0f1469883ae8b371bb482c449d893a162e1d584b78406434224ed081007e2cdc01f908116a22d4c671852709862d1a22dc3c5075d100601f8bff187e0f161b792a8878715e49934367818e2e520b9ce191e260afc76841038a1614247c740bf8df2160c300403f807e229c4388fcb0d120dcc01f88a710ea22042928719078a040c1b38173007e229c43a83c3017e1cb42008743073e4bc41c09075077e189424e8207012a116c5d9822f07ca0f9c0bf869f1a111276081947d017d10061c0839f20ea220429283bf1bb6081c04a8373073e0e8c38c89730c4a2eca1e2c03f227e0dcc20092150e660efc1b38173020602fc24e83c3073e0f141c09075007e229c43e882d10ea220429283cb0e32189425b82ff0b1625bc51b80951765162e4538875110221cc82d903f2a86377407b44b7825e3774597449d8a2e0e040bc8bcd0b16081a200c37306ce05cc08183c3073e02fc1e2803f114e21d4440887320b640fc29283a308022ddc59a95431bba2d8c2c08b70878b0e0483a83bf0542376c10389fb0d3902fe01f88a710e23f2c34483c507860dcc1d1849d224e00fc453887511020f1443e882d10e6416c81f81730796489c05f84c5096e1714590954309822c6a25bca3b227a2ca205fc03f02e602fa24ec03f02e62c8c2e28b34878b0f0c1cf8103007e229c43a888110e23f2c29281730e820f14344837309390f1634183c4893b0e7ca298401a8320e8c36c8b77221e37745b843c5997204da1e1d0e3007d053e38788ae826f31ec7cb4103807e229c4388fcb0d1200fc453887d105a22b409b803f114e21f4416817306e621d444088731f4e40fc2929127168a4474a0c8b710db2160c5bf860102b62cd40e5939f019628e42608102826f00fc453887d105a05cc1b983c5073e04dc43a888110e640fc2b68525077e0f0c39992150a061c2438b86d91cfe43ac354925906323ddc277909f00461c243558733029e3b3487d913b055a17542fb9341164a49dc097414f8d4a008c00d87090a2e140c35587330542361c7cc84b7116504de09b9093007d04de01f88a710e23f2c344814f02e600fc1df849d026e166c2e29127164504de01f88a710fa20b40b98373078a0e7c1df838510ea2204439903f0ada14941b38401242a1aac7a48e910a06145c38487670e2e1b6473f90eb0d520c647bb8017035e093409b82f8893b00fc453887d105a0dcc1e2839f093a12ee15092e306e112760b98373007e229c43e882d078a0e7c3a083c3968a487c5bb414f877e0e140b9837306ce081c74840bf94561714514403fa1b202fc0a7836702e6259c4b1803f07862d9425d43c386ce0dcc85983c316e5053e05f8173007e0d9c5a0814f07860ddc9548b6d12ce258c24e84bb96620d9c44e88ad0a86209481f836309822d7a24ec0950e5a160c29682a10c02380434189ad0dde08a495f8e0514f205048c781b125ae09e417a43c386ce0e8c51a889d115a150c29a88250cc640fc59892a103a20a845af80bd0d020b5a0a7c36702e62d0401f849d16e502fe1b38173163e00fc1d184bb06360d9c0b9896512c200fc3568f1516da02fc51a8f1516da148418d837b12ce258c4b2896110a22cc417d83c3189e208c41386e90dba4374838888120d21d8c89e91390e4a) (ReplayFast.packedGroup 6 0x336c5f88f8a88773ca440a84f501d638ac21d8a1f142e3edc99c82c300823dac0d086550bf21a3c261901f16f628744098f5e887713d40758e2b102a01d479481231d5239542d18063098612cc3888199023a312c1558ed315862b0455f843b158913d626184f50562205479485ab1c564d2c01e908f1caa039c12782a713063c322d5c4f5102a0a6615080bd05320b4401a93591ebd13d640a84c3096616ac715934b007a39540738769054e3aa4a1081991ebe26d427a80f915ee2c041f58aec8b573ca426182b1102a02f40918ea90b460a8478682d705a2083405186bd0d664d647b28f6d1ebe17743278cdb0c0a16ac388819907be1fdc4418c4b0e46196427a48159e52376440a80eb1c56049c50b933905863dac2618a1d1fba1a2240acdd90ffe38ac1588f29102a395409282a11e1a49bc7ec8801060e099c12d827104ea3b7c77d8f491eca011ca9e8a32902b12cc05480e70016420408e481387d6205a3ffcdd91e52049c014829985620a8478680a305323f7c06647d5817a3dac16d846b0ec51f4e23587cf88923d7a3e4c2e71ca90486050812101991d8e7ee8f5e8e873db477d864319fd1cfe87d8f5e8c1f10ac26440618c1e01841224715985a30ec1f58c228d530e841d38c428d131af42e2466385ce1b0a2e2d4f51ec9166e8d0905e89eb2a6c54c83eb153d13b65638afb144603ac0648e2a897f1b94571443985c63d5a1e6cfdf19b50f0e38e89f6866310c45a8432f9afa2d220ebc1892251072e8aa8ea2836b3a146f882bf1ce102e605c81cb219640e40eb81b50e862d0210dd31f1f8608e20ebc1cb017240e40e580b9036a0cbc0eb82b11a5a0cc41e683ab269e0e0c1d38e1f26363b5410d83c31759108e2dd88c0879b0cbc0da80b9039634b419881d70196130427a8c5e8663072c0da832f16e610e467141cb839606dc0da832f03ae0cc42118a608663072c05c83cd065d0b1e29683ae839706d40eb833111120ac407581cb017213b45a083c506de0ebc1638583094a0e0c7168dfa866302e40da833108db34b451a4331817206d42cd81d7036a02e40e580c50b0a0ac427683c506de0ebc396852d094a0cc41c18b1f0436343c65e8dfa8663353465e8e18858f1e0470e41cb836a0cbc0eb81cb097e06d405c82c71a5a2dca163c32f0e3a06d40eb81cb11120ac407580b909da28d45a08b5f0cca4a6c1b788cb0ffe38641c18b1f04360b1a0e5c1b5065e072c5308a8b07860e9c0da81cb14c20cc454541cb817206d419781d7039634b42368b728397075c0da832f039602e40da83310b3734b45a04331817206d419781d7056213b41e283af0b02129419844ed9a5a02e2198c6e719c60dbc82c852711922d5c40a8881205a1c540ad86250662086c58f8383228912fe44489ff036e497a252c52d08b743ec75941cb98ca1d0a05cc1b5065e075c01f81cb017255ec5a7803f185a06dc75683628173075c0da803f039630b406582b101d602e41038df08173075c0e581b5007e02e461d803f17f630b40658860817306d40e5845b0e5a165c0e28ecb007e272c1db8a0d22ce1bbc05c913a88b7075c15881cb01d606d401f8c2d01963104200c6651c561afc71241cb836a00fc0e58b4f080210c40da803f03962d3c19781d708da29ba200c1cb036a130410341cb836a075c0e590a7007e2fec61d81f31c3629ba0e5d0a703ae06d40f982b10a5a100475c81cb0d0200fc53780c50b2e0ac43968cbd1b72384a0e5c1f3056214b475c859703961292200c1b5007e10045a781b7188242dc1974401865e06d401f8c4117f6075c2008c3b02c6166c46188cd20e21f348d8839f2a6e25ec5374401aaf606d40eb832f0802116a252c6bf2681116e01f8a6f018a315c29681890b2e0ac46208bfb1c5632f48e9856103e20e7c1e144018f0e06d60eb81b50f06100433184bd1a62328c1d78203094a298c3c2845a894b080c3c284c30966116c52c8a5d14b6032c938449d965a04a2200c7831a6212f42e28d2d0e020ac473f8b3b0f0a328c06580eb1c7106d60eb81b5080212742bf877f253e13b4261803f0966129446984f3097e2fd2252c03f094a0ed45f28c3289db1dfc15881d3098e37fc2318e2a893b13b4200446d836e108e7be83950f8a2572200c629007e12f420093930e0211b2200c2b1097a03ac2318e2b0b4a10020dac32f03ae14bc0da8423093a44ba279cbf507d62fca231c03f08c5127601f81f704022cdc5178e1b1699108e0da803f27261c042118ea688db0ac401f80eb1c52118e06280cb14d1108e01f81f7166e2d4469b8b4c836b06d4200c2b12426074c26384bd0d7e10020dac03f03ee080451780c5036a1dfc01f82b10a5e28bc06285910845072e3968cbc836b00fc59b857b16a215e438e83c30dce1cfc1cf88cd0f9a072c0e8815b036a1d0427b90210d9e0e5a211c72d197a38aa200c0eb26810cbe197840103ae108c231803f188640e43c08a8d259a116a231c423007e310c0eb82b103fe2a34062846301d61e047154463807e310c96684239832075c6398423151a306463986e703ae130463084c5275e314c46488812aa5108e3738579036e2e3c3e487cf1102233c9d78c610972554c62944018846100222dc2b1023e031498344238b8a328c53284bd0d111006314803f080229ca197c32f168a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13b43f287df0d7a1acc3d488031eca3db480782691caa04e44b08f0d1d520b8c18281a321e9048632084c51bb23ca4090849f1c56049c320861d1eca09d404f85f911c628543448a170d663b4c7b686550b561a3c7af921721f63fec27a833f294d1a260938029013e0ac416580cd1e1a1e8c0518fd90d66204a320cdd91e52127c715809f02423f747af861d1eca1acc2d58f6c819b0ac416580cd01463c3227ac5f904223bb4347449f8242027c167816d01d504866ec849f024210ac08f8f291dbe099c016809f09ea38ac99c88151ebe111c7b285df17c6209c3f287a7116513d67948edf04ce00b409a8e551afe1e643cd87a11fe21f7c43786bd1eca177c5d285b3192e23240df4121893e37647948edf005a027c27a8e2b267218747b2812117c5187635e809e89eb047c14c81351caa1af44888f64893f37647948edf013e127c7159339024e285c30e842b102a3d7c215844709e918760138a1f0ad2027c3308a1d0a46167443986bd0d06212482d8f65144a10dc843449f9bb2027c07582b1093e10ac76f8f290d7a13d67b288791749127e04f86bd11223d9221dc4471fb9027e21d809f0ed2376204fc43b023e027c7158f6b1e520b0c27a861d085620947af84471eca09d424f88c11ca9187604f8e2b1ed61a243b144f59c5600a47b58f2905863b7c133898b02431f943d481211caa127e09d8ea8887710ec6ec8f29013e38ac7b5849f05b64d647af88510c81127e21d8dd9013e38ac7b58f290586009c2cc8a171582048c23587d31caa3d7c264933f093d10ee04f8e2b1ed63ca41618029024e287c50b846b0faa0b5c7af842b088e3d942ec827520023bec17086c2813f027c21d809f007a3ca47b580270b3203ac07380ad05a6223c3ff409f9ed63ca46ec84f504423c346b0804702da009c2cc80e7013e02a472a812500aa139c3fd8fd90f5e200407e81d506120efc33c44f582da37647b58f291dbe0b04133885d0fce21bc3f2879f005a03ac16980ad01ce012427a8f6d0d6e3d94a7a8dbd1afe18724b3c2ed1ca913d66ec82c104ce21743ef88030fba3fc427a400399b6000c7ba49639dbe3ca401e8599027e259c9eb896292cf166409f82cd12c73c3443089618d7a3d942ef826912c210ac2248c971ebe22343ef927e92c31af47b28269099237ac2498f5f1f164e9c93f495d9bb23d7ca7a8923805e17746bf92bb192d244676f85df1bb201547948267005a3d7ca7a8d7f1aa21e643d081bf1fe221bc2d98c9711933bec1708f6c90f3177c133887891233b7c2ef8dd91e52099c01686b31eda0a647af94f5192e222c44688911fe21f7c3cf82091afe06fc4648e5491d70fdc01c8e6a911f093c01e8d711aea04fca1e8f0d111e3d9412e82731df63d24032844f832e02742279406911f192409f8451121a132498a80650d6e124c72a8efb1eda139c5f8916c8fff16643a1cf29007a3dac09f93591ebe178ca1e8f0d1ac21d0c215845111d63d9472a84e71f9a1fdc7ec8efb111e20047548c97060a068c7b682eb21e91d0e09f8f6b0992124c3ff8e5524160a2448686b700ca1d0a486c03d027e348a475cf6b1eca176402380a9026a03a41648f0d0c92234c77d88e785da1b0a469c6090c5e21bca8148cf826a4bfa465c047174250f478648c9a1da0b7c77d44f5a1da3bec27a8125060d23060148121283a35fa459c79f019a001403f48839e1a0834051885b0ad21acc7b6864f0c0a336c3fb888f1faa220c64b83f904e61b748b8485188561f4c2f18c790586209441b885b0246226c0518e5510a23c323e4cf6d0f923c32444cbe304d221e63f3886f192e21863598f6c90b700d476183f690a311441738f65229a3db2413c275111e1e7464b807f1afe3db402b861d8c3a3952412c035058611ac63c8fd701ad20567158f29024e00d476f933904ce08246a887e5000a329a07fc2e71ed9016e05085b300b603fa3ddc1390139052610583df0a4610b41f5886300be05243dd44ed9dbe08245f184ec9027336c7b646419ed6178c79482c3006a009c2cc84c90ffe395480787ab0f2e19043538f6c8fff0104031849f051202723b4c1431d511a2601481270586178c23580d70f4e1eac7ea8797293219047b286598d6e3db22d5c275024e349c7868029086e177464b900111223bec3cf94d309eb0b7c72a44ed84a23d946b48efa853317dc8fe4027804e05b414c84c5004d0a6671584f515f62bc42768f2905322b1c7db9339058601047ee8f6b03423d7c32a85f907d61a3c5bd8b088533009c08f829889db13d45788e2b09da2b1c794933905863f743448f6a8b471af47b244f5898e009a276c7ff1c5510ee09e8ea882db050475440278876288c27a8e2b004e4d2c72a8ea902da12c458180f915420edc0fa84de82db13240d19167245a081a013c4f51c563ca421d8a2309da0ac449a8afb126e37640928e5501524c140738f5f0016003c0138045008e39ac76f826704122ad43f187c102da2bc4258863d0542047414882d31f2a092433f8fb282db0fac584816d0a5a13bc18d934d29ed13d6794843b144613b41588afb024e03046ec8ea909ea10ac3e9844908a23dac1508f5f1eca1acc78685dd1eda336c0d186050fee3d2444782730c5d13d621d8a2315f6030427682b10faa132435e86b309263d947b682a11e1a) (ReplayFast.packedGroup 6 0xcc2fc804101aa0ac411e827b1df6093c013848b1c56120c7af80351e52119c07e8e550142048c673814ba862033a07ec05b027200cc2fc804101aa0ac411e82851e9209ec77d802709163ca476982e306ae3d5a06ac03310c200cc09c85f900b60104013848b1c56120c7af8035090e11e42338d711aea035478682cb047a0a141c680fc81ab028c1e680d4827300cc013848b1c56120c7af805b1e524ce424f814b1eda00cc013848b267238ac2418f5f006a3ca4233900f01aa39540518138829700cc013848b26723b7c71584831ebe00d402d8f2908ce13b43ee87e51fe21ea480780d51caa00140518f0d05be3bec128937e82730b9c786412193323952069c531030e501a019cf6b02423d942ec8f290066016c013846700be38ac16180d31eda04e477d825d0c12018478682e70b5a3952069cf6b004e016c019812100be38ac0a58f2905863d9423386430c0a453444a889b0f2e3fc47ec887f0f5220240698efb04ba16cc2d78697060a395478683a30871034e020802708ce019413d8149013a395408f80a101a5052e02d8f2910a21f3a02fcf6b1eca119c242805f02961764794846702723bec12e860900c23c341648151050a28ea0a8c2c905ca03f209cc06504f633f202fcf5f1ed63d947948d6f1ae63db409c8efb0296097410586050c860f7c2ec91df229a10cc21688950f2e3fc443f886b1012091434b8723060a0e8c02f898f0ec104e609f80411ed63ca4032827b013a10ac09c814b856226046b041398bb2477c8a6827311323d247ea819f11d5048635b8f6d1ed63ca40908e2b00b600cc96982b105120104013846708a204e477d860d0292395405081231936034c12c87ab1e921e5c4fe8d330bc23dba0a4c0630f7504e6228806509820272090c6b70066016c96982c90512016c64c890c82033c34030c64924ae540a01dc25105821794699889511323fc43f0937f000223e2019cf6b1e523b7c0138467007638ac0198efb02023d9413491d10c8619247b682e11e1900ce0198f2905821794013846704a223e43ee87e50fce3f643d4879717be0182080cd6900b501868078d330f9100ee7b58f291dbe0b042f2805b004e119c6b78d73090a3d7c01d80611eca09a447c89ab0fc61f9c26c87c10f2e19b433587390ae2191432386e524a23dbc46188cd0e02151442f831b206e052c0b240619dbe00ec7b58f290582179431280a71df6094447c892b13561f743f3851f1fe21e5c6998f6d00c24bdc786406180ea35bc6b98061087a20f4431835f01af0b947ab40a780ca0a0c486405b9e52376402d8861004e122c71584831ebe16ac2d1405b80b63764794802708ce3dac0538e2b00520b0c09380d70f4e1e8c3d5878f0f3a3f643cb8bdf1e1a119c16180c11eda049c01482e71caa01541708efb04b601f2060cd3321da45342f18efb1eca3d7c30b827d088e53fa053cf6b00b63ca405382b11ac237640138467090a3d7c0608f6d05c20b9477d8f57190a3d9478c83571e9103067af85e31bb2009c23380c11eca09d4a7a9499019b463464b40c18c8600bc2f183df004e119c2f98c750c7609f418d8efb041643b430687eb0fe2186c44287bd1066208433383f707f61a5c39c86e1086a13642b88f6f09c61c14a7c8f3c814f3dac02d8dd91e52009c23384851ebe178c05380c11eca09d4a7a8e41293103067948f6b013e3db42428f5f005e011c2f98c751e3218ec127827d1df6015c0608f0d019a03f41778e55053a1e6403e40fd9e5243d41eb8192819b047c09291d31ca9030617290ab21ea064a053c027090a3d7c2f1805b1bb2119c1648f0d0c92029c7b28fff2931029e02d80271e52376432c809f890a3d7c2f184671a66225444c8ff11fb23f5487694991df63d9413e8c7505923c342738fa51ca9016e6ec8f29004e119c76f802d04ce016c2458e2b2672049c06b87a9100e2eda02dcdd91e523b7c133802d004e119c7b582c111f21f943d4805b02a238aa02dc02708ce3ca47b58edf0bca0b046ec802d04ce23e43f387971a663db43ef88030fca20dc3ee87ad1fb235bc6b984851ebe0fdc21a842f00b63954092805509ce3c341708efb05ca0c0c7ab835f074213ec07e810110aa029c24a405b9dbe3ca41608dd904ce00b447c87dd1fb20b9c3f98f0c804f18747b281210272010404f85f9004e35bc6b993591ebe177427a8e2b006a016c21580c10d6608f47b6824f04f618143178efb111622347f8883326fe01841fc805f0a3a521c7bf40c180b610ac090813926b23d7c04f84f51c5600d430e8f650bba0f7c794802705620b2c441405b82421da404f81390bf203343598f6d1e520484020823d04f63bec30e8f65050a093c27a8e2b004e166426484930182349c02d8f0d1caa2fa417190f51435030601381210272010404f85f9019a08f413d8efb050a13d471593591ebe18747b28f291ade35cc0918ea91caa066473580c11da6032417f8be915bd030601a8abf15824d1c060814910e1033604f8121027213d471582cb1e1a028c15893591ebe00d430e8f65004e16643598f6d19b61fec3fe87a9104203347c5811f0926132227ac2cf027e03aa24fc7a70fc213b209ccedf1e52048404f802712c638ac09c842b08a23d942ef888882733b7c0138121013e258c715803326723ca42cc8deb1ebe)) (q (ReplayFast.packedGroup 6 0x9c01f8f6b0076091416b805f05ae3ca4361809f014e3d241eb8dd905d209c41818e54848b3ca47b58649004e00fc7e98f5f0bc609141768e5509ce22ac3fe8fd91c561e5c400866b0612119c08f80ea848b3f4c7af8f6b0d8631d44558e2a82db3dac786803b1dbe0aec79482d3147600ce13382690065052e01d816d049e052c13e827b1bb20c0c4738e5482db3c34013803f1ed600ec0a58f291ac2064c16b816d00bf0bb472a84e71fb220041828309024a376435b805f111d05b60a58027007e35840c982d71e1a00ec0b68f49013f3db416b8d611e523dac6ba8d710d86185c2f9840d1bb232d404f8d151d3900ce0198f6482db3db40238f291ed600ec36180a71bb209c404f8ba102da4c0c72a414b804e00fc7868f6b1dbe0aec169819282631b349d9412188723c8478982771b7d04061fd8ec71b7e09bc79040ff84fa114402093b481af081c75140d580160054072403b81aa093c0138f6b1df600fc01d8f290242035c71582c301fe3d940808e55026213b430e40ff9ed63ca4715824f01fe3954098828717d104c67b58f291c560b0c013803f0ede3b7a07fc2c3004e00fc1279005100a1f843ce898b1dbe0a2448d8dd881af3ca4013803f1df63dac12780d71eca052c72a8245053e19b409880fe853f0e0c1474245849e3bec7948f650296395415882c113323b7c6ec8293202a0df439f414b804e00fc7fa8101024a0ac44c08dd881af3dac794824f01ae39540a58edf0ec237641458be8829719b4143814a82433ca4013803f1ed603541278f0d1ac219240908e2b0f164032090cd611e1a3ca4013803f1df63dac06a824f02423d9430485d9061a04040308dd9182a3952090c12105a63bec7948d610076009c01f80d5049e0a241438dd907ae0c0c2278e5505de3db2090cd611e52009c01f8efb01aa093c1228f65061a04040908dd8848b35847868f291df63dac06a8649004e00fc127830501ae201440088031caa1f843c78fd9110a2664054829f1bb2001442e82451dbe16a4023846701d900ee013803f1df63dac01d8f651e520f9c71582c30b5a064c72a866305ad18762d68e55004e00fc07fc0ff1bb10f9e01d80d5049e196430e8659007603541f3828e8cb300ec7b28f29004e00fc77d80d5049e3764148830d0cda047c7fa86631ca90c367948027007e358433343039e52009c01f8f6b1e1a3584324830c8077009c01f8f6b01aa093c794803b1c560b0c0c982db051237640938659100a0c0a32cc027007e3ca477d8f6b007638ac16180d5049e064c16d82891bb200a409380572aa100ee06a8efb00760a246ec8f6b1e52035c72a824f0cb204d433646599e52009c01f8d610cb100ee7b58efb1e52035c72a8027007e093c76f82c103260b4c3b08dd92696119c173803b1ed91d861608027007e03fe22780fe81af009c01f824f0ec23b7c14482871bb23d245d081251e1a0c2c402878f21da3db41ab80d68ec3009c01f82c10bca0c1440288030fc21e3c442936304124e0c6ec8f5f0b52119c99f44ed850a2fa216ac4ed05a91d0e3218e9a8e63394415b8e468dc33ff4876466d815a0b24927443d887a3a1206ac0d51df50c36092936c81ab3ca47b586e11eca1b0c304825d01aa0c3430e8e2b058628ec16b82e71902395230ec05f0e850c36794825d1ed6009c01f8edf058228ec16982e71caa04067f485b281ab3ca43708f6504ba3dac2ec86091bb21cc406a811f098a13047ee8f5f29ea19b206ac6e11eca1824794825d0e62376402b8f6b004e00fc06a8e2b024e00a4161830d2aa2201206acf291eca09747b585d90c12035421584b90c5e08844378f0d1ac2187206ac0471e523d9412e8f6b0bb2182406a8e5523a6233c15882c908ce040206ac25d01aa232a398cdd91ed617647948027007e3b7c160802d174a28ec8d387e705b604944378e550c5e2af4a7a46e19e523dac013803f0dc21cc46ec86b71ed63ca43828a3b004e00fc7b684511a7239540a4931500820b6a398c7050cb3113c32c470585620b0c1608e2b18ea3b7a370cf2904a2096c12c8edf1bb23d242f98d751ae2114431f8689834e065c309466d805e4002333cfe91125191e15880e484ab0fe412a8ec680ff015c03f46458a9a47d2320c18903e10f9e0d18ea88377173c1f3869f0375187632495028c37187c510425584aa36fa16ac2d51c1917860a6878c8a8b09ec13c854486b70d6c57344bf897e2b9a2d7d1b503e116ae7ea8a4c8a8b32a41eb443d887a38fa27dc7390cd101fe014807e89eb00c465844ed89da36340918d9489db04940938dde893f09746db44799fb216ba227cfe921d910f60928da0887310e46e982711e8510e613a82731b9110ce1608f60881b019401e813f089d0fee1fd8daf04ea3b621fdc26904ce374a1fccb3304ce09446db43f79ce20b0475143e58c0a183477a43cd83463a8a172c64305c906ee1f281ba85cb17947e8885c853b10ac2064151886e248a0a5c13307b904e63068cfb0e6103f60a08ea281ab119c2428c851ebd016e3028dd908ce12347af94f50bba37cca4c40339ad23762000c6090c5e222c4468ff11066091400083f6804f00cc02d8f29004e119c241848b1ebe38ac01a8139008217e406a82b11da64b4c11e8f6504f63bec07e8f6d05ce39540508123029616ca07ec05b0272) (q (ReplayFast.packedGroup 6 0x1f9601f8c3301ee469461043dd8ada0f742ce417b9a5a00fc3f2817b13b61f9e0838a7282f71f942968d2d031200fca9a83b722ce55ec078817f14d629c44539109237a14944388a57226241d4151817b14d2469432c8a670326514c0284107838a06240f9907926863e6c0838fbb004a025483a83848fcb34b401f87e50e0910fe38e843e8fcb34b401f957b14e2265440b415f8ada057a3f0cbf719c230da3ead14b17291f4e440913d147d1f3e01f8439102e29a48528a708f2b2e541ba8c1d14862e52303c60705b50ec61d8818e8d27085c2df82110ba21bf41a4464d9b4e3a2c0938df88a730f4c14a446f854e353a22cd21f025d10763499187030a107441d443f914e0f761ee8872883303ac7f69338882f1e043a841699fba2dba081c56d087e0fac4ef84170832057423786dd0dd2116203bc3bb020500264538875110221cc81f8871226214942b68079024a01dc8e795490a8214e4326845f0d2a073485d818106b21e5400488650e321f042ed81690dba21a23e4ce311c3a1c3c71c47bb9cca3d22189d50906263e5439a871b05420eb4978922d0f620bdc98483f310e645ac3c9905b1f691ec635894271c09103606385251906313409443b38ad60eca02fc77300bd09fe13f840c829704d40a5415184ea05423d7c5d9192d1eb66518628864b0b0c19244e3875e138a14cc48d05311eae2e98ece88c3170423045b587c216d23d4d17b20c91e9e13190008f4715a48d747a19b12362a3ccc579171d0fce08d817f07e51e4e118834f008a0b4239bc7372301022e0c4922502de05d41f9808a8a27062428185130ca20fcc59389f28f1b24dc01f89ce8f172a9401f8b528edf292431f8ab8858b0b0c1624769a0a21cf23b1cb4f007e2a823b0c54f21fd1cfe622803f16251c16abd8a728d5f14744c246a9842a493445f466f807e5134551466795ca01745504663a61221cc424856b0cca03247bd83b28cb3199406585790b3a21cc424905b1ef64a6a31fc57913d24c2230ec52b23750ece7cf930885d71a941d988570ef61a9492083b323de34ac2a682ea8bcb199471945df87724bb2184c51f061116b607c91a10f620324a4645a99b2e36422d1cbc510aa23648d841d7a15a016c831815b06d2075c54d458f882a149c2c7818310a51516582803f186d13d65a8803f154513b672b81231e690bb62b882ec858b0b1476443c3878629c2271cb4d007e2a7a227ca2f007e284a21dcb47007e2a6221cca67007e28721fdc36f15b10fe66cf8e8704de39ba1f3c8170dd6295a1eed05b0341063e964818e8787460c539430d874e4f6a184c56f107d0c0ea1b910b21150bbe38e93a521b50bb62ba83b4850315c427141a18ae24942077c03f13360174549405b8ae21b94290910c806715c429083c2800737640198f29000609d42d14027885618fa001c0ef1e52016c6ec8027007e00cc0d08e5505da3db4140811f024e38ac245865d01d61af476f82b1059a3d942ef80031e190a0617782ed1eda04ec16f8027148a15b42cf8873109240fc79480331e1a349c71581d109161974075854122be29020d0c0ef1e523764013803f006604941868f6d07ce0c2c40287e10f3a0c247b2895d23da068476f802d174a35fc21c830283430b2c7e940ef9e523764013803f0066093c07781a11eda0a0408f81271c56122c55e80eb0d7a3d7c15882cd059e3d942ee8f0d00063b7a140c05b01de376414083fb1ec9068607782ed00b503be1278f2900b63764013803f0066395409283f91eca03bc7b6895d09060c2c1ee88050fc21e740d08edf005a2f8c6bf8e2b087310ac14c41a18caa17dc241804f0596485c0d08f150d1d03be72a8f29024a03bc1fcc24f00661abc1fc8f6c87cf3ca40198f0d07ce349c32e8e2a87f73ca413a8027007e0b7c174830b07ae201413c87e11dbe06fc5d243dd9e52009c01f8f0d07ce02949aa827905623b4c6ff83dc81df3ca47b28275004e00fc1708545037e3b7c0778ba48503016c14082e907ad0fe613e828107ae0b741f3cf29004e00fc78681bf26f9016e77d8dd9004e00fc0198f2904b60c247b2830d1eda43b42278ff10562200418581271c563aa402d8dfe861b1acc01943098d7a00ca181c2b11bb238ac99c94d31fa653d2177c2e907b10a7e2db829e85d7140c3c942bb80ca501a14fc5c10d1d06360c68934850700fc51f42559e06397426e8f0a848b1aa45a741c1808208fa0c6c03f139505b60c681c082970b3c05491e8818313d469e40a79bca388426e8e28813f096412e8f4280bf19bc873403b84aa0fe477540338076017c17080330076027c13e86c2813f00ec02f82e1007600cc02f8f6b1e523db4013803f0d860b7c3828d691caa37640928309100a200c3c788850182119c110843b17d900ce02f803b05c23dac7948033049e3b7c1608027007e00ec36182831bb2404c42e40339dbe3dac79482c100be00ec0198a3b05b63dac79485e505820b84013803f013d00ce0198ede813f1b0c16f8bd7014e39547af8dd9024a203a019c0331e51017e01d814b00be093c04f827b04f237641eb830305d2395204fc05f049e052c7b58f0d004e00fc01d8edf057617947948003013e3db2001c305100a20043f08fd90005027e04f827f05d60f5a04fc24f1bb20c0c4b3405f9ac23ca40b6814b1e1a) (ReplayFast.packedGroup 6 0x14b443d865120f504ae01f80591e2a1f4c69688a710fa1ee443a88810222166452f8b1d01e244f42068c1f097230a2088cd2d00b23c543e9859914be2c7407893e30e66071401f859714e229ac29288a710e244c43578a67097229a407bc65912b1016607b911100b20144696803f187e3ea45ff405981ee444401f8d2d00a203dc0888c3f025637dc01f8d2d00a227644ea88a710fa1ee4439884910e244c41ee8b9f02c21b6436e86e90fda30c4063916f0f46468c8d28129199e0fd4321860b0afa01620b0c4cb007e34b402889d913aa229c43a888110e63e9c43891310a4a062445787170e264d4c0ad816102ba17749128c272176189c0c2835508b90f766968051007e229c43e87b910ea2204292914b081a1b643f68c30822303dc01f8d2d00a2444438240f78fa6106c3e98d2d007e03dc9c983e70b32297c58e80f10db6229c43e87b910ea22044398fa710e244c42928d2d007e22bc88e93530c6e056c5fe83e91bba1c4c1b4862527822e2493d83dd17e503de1f38d2d0b321f4c52f8b1d01e20624399803f220a071483a845f0d46428428184ab0b0e164c0888651114e21d443e88810f721f3c07b840d17311f3e0c487d31a5a166452f8b1d01e20f9c22f86a3214212ac281803f220a41d439981c50b0e164c0888651114e21d444088731f4e1f3c5ce8b951bba330c25894448f9f229c43e87b910ea2204292803f0f9e103461747cf807e1b946ee87d5018e456222fc7d320ea0f9c696859914be2c740788189077600fc882856d02fe229c43a887d11021ee457c92150326144c06294e102520bf403a8b99173a32ac66c91771bba056c1b48fad28890f9e69685990fa6297c58e80f10b1200fc47688f1102e0f9c5388525114e132c37286cb22ee21c44398875190e0fa401c815b02ba44c4440830f22961c4c51f85dd292e299c3e7842d0c4e218c0c2845d095629aa22ed1cf0a7e117422f886c87bb473c29f83dc8d5f13448e791a508aa51a45344637807e1f82095d1671871014609580510ffe071425c85970e5a3b2c25883b7242101468b3805082f72074709405180a205ec09585311a5a15b401f8637186603dca6080c7120654d4438887310fa064c078913110921ee4641812905fa01d43fe8b988c6f05ec7bf8873109240fc438913100a21cb43f9812b0a620714696856d007e240ca9a83b7032603c492c80c50fca1abc641872105fa01d431b8bf717121ff631e8eb08c6f07141db92592a6a03c4439884910e244c40bf853101160e5c39b8b97062a18dc75846af82fe2fd404594e105fa2e52028c75b1a5a00fc02889c51efe21c483886ae8fe712e409547e582c625ea357c75b1a5a00fc02889d123664bc20bdc75b1a5a00fc3f986ae8257459c0e2859702fe1ffc396812b0a5a160c7659535076e49648de84eb08ee05ec08f87fc825705ec696803f0ffe15b42cf8873207e21c4898817f120654d40c980f10fca201c4098c59120600fc69681930ada167c43e87b9018a54d4078812b05fa04541db88731f4e07144074813807e307c61483eb1701201e0bd803f1a5a1ffc48181930ada167c43e87b9018a54d4078812b05fa21c489887e5022a0edc4398fa7207e05fc0e28807101e2df48e7480f8e5a496401f8b93223a2fcc83a8d0307320b7c468480782f600fc69687ff1206064c2b6859f018a54d4078887122621f943908c1f1e9e33623ffc75b0fa701441db92f082f7459c0c4817f02f61cb43e9817b0e5a05fc0e2875b1a5a165c2b6803f0d5e3b2c083845514ce29ac454887122621feea4a953482f71d6c696803f02f61fceabd88ee8fa700440108834883b1a5420e4425884a2c9a357c6af2af60f9e696803f102e295c1f390548d5f459c83a80510e5a07146968189007e05fc3578531098a54d41db808b05460e5c1cc8737147e05d4049831505be18dc4c881ae8d5f05fc396873920ea07146968189007e54d41db957b05460e64a3384391efe0b7c43a88d10fa50146696803f0d5e3114028921f17fd01463f9817b023e01423f9cd2d007e1abc622930910ea220429289db031230fc69b86e517fe41d48a587fb173d1abe0bd8d2d0312165c01f86af0a5a0714a9a916701e205fc8de8807186e229c438887310fa44c442487b90fe61ffc612902d185e031c8d1916f0252104c1f480751a3e114c50184ee8fff13448d291cf0ffe30ba3f9c8a710fa1ee46969167007e30dc0bf953501e214b40c4856d20ea0a8c62b8651185e1fcc5ce4807aa6a459c0bf91bd01e20714296811f1a5a165c01f9309221221c4898805117ee201c5f9902d02be2fd2403c4d1234a473c5fa87ff88aa160497287350ac50146a9a916702fe46f41db852d031241d41518c5700a21ff62cc84c880a3024c30e8051035e406c87747f3818e4484094915904ea37ba357c17b1a5a00fca9a83b722ce03c40bf86af0fe630f4453887310ea21f47d388810f7244745fe808b173a103425c8c2e8fe71abc8b3817f2a6a03c41db8d2d007e1494984910910ea21f444087b9087e30cc07b8bf9018e44840458129189a2e62357d16702fe54d40788d2d031215b401f86af0b3a21c4439887522623e9c42087e50fe6309461b911d22322ff45ce90750ff72de415147f39a5a459ca9a80f1007e15b4357859d10e244c43f2871d07b9)))) (q (q (ReplayFast.packedGroup 6 0x1d04169819b27da0f642e186b10a29111638e86e521ee377221fc3ab05420e4c187923306d20dfc2128b1313c62a8a212c3ab084a10fc90f8a94887f0a841c9830f085b060c1d390b92189109690f8ada883f2ebc58f8ab523062eb220ecce515711066292859d261214dc29a8395162507b629681ec87eb09746ce41ed87ea07b2209c3f904d2099c6d1440d971a0f1455a43f59fde4ffc9e984eb001e4d3487741ed8a5a3fbc9b884ef21de05dc6898f7683434b8c2969371213a3fbc02681ed05a2068416943e786320c7210ec35506fe03d40bc93ad24660eac499821d06b21bcc37d8e050306539407882f923ee09243d4435982f24eb42969117069e0d2c1f180f302c508760bc852d036e044436c8525261221d444090b704390d5607a833586fe05e49d6852d075648b4150950928a624cc18a910f09d61ec465c8d9305ee1a1498282d0843b452c3b78a3a82230d3c088834a83770eac150950928a60cdc19a8333213a13c416982d10a560a620d0c48d20ad06069788a8882274bc439981131de22daa0b1c3390e9e13ba089c17f021a057a088c3392aad03de04d923a81eb00243c080f7023e0ebc28e856d0b3a21d444080f52582044496683ab25a248b499d83690346066c08981630e2e1b6495184190205044e43b8e61024e3662088c0f5075e14742b680f70b3a21d444088731f4e2124004878100a24b341d5933b223a2c5c59d913d2296462c59c84dd096245bc59e40f58012030e3c08a8480130ebc02880090636058c69a8e7f115d002600483af0a3a01442b6923301ea030c5a140f5875e14742b680f70b3a21d444088711f96132c2c48111036e1b9436587130306452c2ee91c12286218c07a8354822348cc1d7800900a210fc5a24103a4722ef2061d2391835002691981a101ee0ebc28e84cb0ada16242ce887110e63f2c81f8849001206dc06192390306283c505914318d6218c2558c630962031c0818c5480130dfc80383ab034241d407b83af00a225a44b7896d16ee06ec5908b7901e62d64088800916d21a9c08c92cf0556044c17b4111817a031408840f3a0ea026c31e8293052a2ecc124822f1f65002628e856d0b3a21c4898800901e203cc0c0854109421a4417b82f905564bd20c0c4cb0a3a15b42ce88712176060443a8841110221cc81f8589018607340ad821d1f422eac31584dd0e2e0d6484192850e46107210ec4cb0a3a21c485d818120e221d42c4807519b237d437486dd164e10745b5871b0ebd00262b6853329c2002439041bb80a248b41d7851d0ada03dc2ce887d0f7221d4440913d06ea2d6410e81bb025d0876028913d16b2401c1d582a12a120c543d882f7097203c42068b608377047c15880c505fa382c25c80ea834348cc07b83af0a3a15b42ce887110ea3f2c44081a1036e060c8e0914301ea147426585890dca0f9c36541a1875e14742b680f706fe48b42ce8875110201440d082a1037645dc372914b02b62c8c113821c834314742b6859d10e6416c81f8051087e2cd43cc854303410f9e8a5871310c617741aac42d083d06ee21f83ae830b37741d740f7875e061407b83551a6a0ebc0c280f703764b041aa83dda4da29921aac0511f5228b20ddc0f7030a0ebc2229055075e061407b844503761474265858914c61b2c984917707d221c443a815b1102060c8a588630e261c5c51e8625085a0da4aa341bb80a228b46708a3681ef0ebc07b8d3520720ebc07b8f7f10ea220443881850a3a132c2c492290306218c26292330a3a306c60186e523b21b2a07bc185075e0f14028903901ee10fc9198b44830b48cc1d7893306fe14742658589030a3dfc4388875110248a41d581832202218c54786e50d9645dc8a5871307d2056c524842d292e29ea0c2c3af12660dfc0288a39087e4efc51b415f8b7a06ea095c22d01222e2c5f3411982321092088d0bd025d03de1e28b4280b3026c6604051a2ce03dc02c852d09a2062469685970ada166401f8111023e01442828b1d01e204ac2cf887110e621d443e9131109222043dc852506aa125c0c28413097214640af8bfd185e0dbc206916f0e322e741f4882882bf0164296856d022204ac2cf8871226234b42cc811f00a22c740788355007e03dc28281850972057c90f8bf486ab04ac02c80510a0a03dc39981c509a234b42cb803f0a7e115422b85630b022fd48838c2e830b473c5f9921f184904ae696805100b2141401f80f717ee487c61b40518222071402c852d00a234b42cb803f0fa630e445385830e5a3b2c438887308aa44c442487fb184e12e461880c722de0fa4275815b12f904460bf80f700b20144696803f0222141452f8a71243e295a088c9d70fcd03de02c8f150fa6106c69680591e2a1f4c2cc8a5f163a4f8c05980f103121ccc83a81c5007e44142cb856d02fe14944538871226205840958111173a061425c80f7172906162688b93239e469422a94690f29044602c8f150fa634b42cc8a5f163a03c40c488a70222441483a93e3016605fc0b0887d0f7221d4440852502f214b42b6818506aa1b6438993c122e10d5602c8f150fa60624399907502fe05e430e8834830b229c43e87b910ea2204292856d007e452c20686d9213e1e52095c18900b200fc6968f150fa6441483a859914be2c749f180b302fe05840958b9682c3) (q (ReplayFast.packedGroup 6 0x3bc81c812f243e076c1bf8aba8b43076c0ff80ee8763131c07741db83b62b1c1d88a930c5203ba1d8c1fb01dd076e0c981db040b55ec07741dba89a2a4a077c1db158e03bc549926d15960814919820681df459c077420587622b2c10285df01dd0ec60ed8ac70b4249b4549420583b62b1c077820503260ec4565926d152607143bb43b1840a1dec0c94205840a076c56383b11582149408b887120e23f2c3b98acb0b422e0c54945a1aaee03ba102c1db077e03bc0978787040a01743b28a92876312ac07742058d461e1a101c2030325076e25980ef81de2b2ca1481da81df285c0778a93158603e40ed871f133503be0ed81f703b62b0c5da899b01de081425e8ac0840b1b94a9d861483b72b0c50b8ac7040a064c1d88a9303b60fc6919878887630fc4102cac7040a42445654205942e2b0c56383b115261a941de8ac7123a1d94a668373040a21d433b888113c2377455d81d9025d0ec61d081da83cf39540f38f56840b081456383b103ea3c54097930910ea22044389071031205e429681930a4a247448f906b2832556c56586d90c4a0eec9f18733163a445c77882df0166058451d81111fa6068c44b43b1840a2b1c1d88ac1298221d444081891576149448f921f218204bc36c8b7f02e205dc8f943b1840a2aec563852509a2487c0978d1b0b4221d444090c10db211dc1fd4205807e07d40c941dd8556481a077c677076219dc0ee80ef25d6064a0eec67703ba1b2c5158a93040a00fc0c946cb8cee1b2c0c981dd098e266c50b86db2306295236dc1dd098e23a417546cb8cee077401f8a5283bb077436583b18af606240fb93a907621df40c9803f123a07ba1d8c1f70af606249d4899b0e7233cc2cc86db03260ec45e980b8876324741d846db83ee2ed4293842b0af606249d4899b0a5200fc25e8acb15823a5c2ba817905de2aea05ac57b0ef212f405a46cb8d96064c01f8a928d9707743c292eb097a37fc5959089152507760ee8d310325077601f81dd28522b2a0eec183133650ac46d87d9074a077407c803f09662b0a357c823105644c484a8ba88cef0ebc0c9803f1589196615b8f051e161c3c77f4637985a00fc57d437997f60de45cd462b9396182e02889248b53268c01f89208b2725d401f89188b0f38d411c930f2186011c2c343f787a60fda2c3c2bd028a0b7c73b87a105863a8a2a0c71d23c90fde1fb8a8289232e8c789443f8e3a0eca212d341204e35b20b1c33b02c5106628e856b0dca106438e908288332bd44ef8afe839302e456b41bb83920a9c7f0405980b206ec3d943fb8b024dc2086c10d22f1077e1fd833503bd0fee2c2868d278a077a1d6c93f01ea28221aac5590aa6184c3954335803a004407393f283bf1cac33b41858a5a3fbc97d93d326e1060697d92d905b5016619a878100b104ae4ad8e848233056c35040b19c9616a409281271bc5016620c833507f606141d680b1037634b483a877b00b210941aa8a0516e631cc62881b7072a3df429381df0e3622c4633812b0b0e0f4408c818086ab0eb41aa83fa884b2a2c51b926d151d0fee0dd9243016234b42c98c8e875b06ec92183ad0756061425d81bb07aa14b42688c5d05424acc68592e30e823ddc679935b032205dc36990090a32091c03682f0875b02c41d783ad078a2c3c1fd90fc875b2b640048c1681631064058433d874e2a52186c5210a8103de043904e81630eac186923301ee02e40c284bb246603dc90f83ab00a20cf402880f5075a252c5a284550d224f2c7cc8c5d05424acc685824725c61d040bb80b126b50eb60db90b70306539407880f924aa3e6219eca65230628b207bc0f707560c360c293250d7e51aa07bc0f7030a07141d684bb087e0a843d58f950e6e353c39a800f092243cc2ea40f7a46606140dd833d15422c4456b90c5074e0c341b788d70a4e206c578911f0c7a03da19ed2330ad6487c292831395b648e454a40598c7a01620d0c34f02a60d220c2c18503422adc189841917590c4e0288593164249b45d841a18832161c0fa8185062648cc0d04313830a48cc55a856b0376107490f8313155106860d0841e866b06ec9164185883206140fa8586830b06140d0859303760eac1eb92b3061e0a8480382b106ea0cf44b28b7516e61c7405c8579066a0c541d7876d0f6211146ee89e50a2a178c45886031b56133c7c48f00867b0eac959830f03760f5c1509007036e060c4f180b918e60cd418a83af0f62377417b919f1161068607a83ab05424acc971833503420cf43a04185830a10660dd9242830b164c2c381f508322a8c5508185261110662c983ab05420e4c187841916220dd44f144198b0e07d42c9926d162610640c2c37510ea109444083350309164e0dd93b88b0f06eca77457d883a151e004841e8a831b947a691b08a6f4eac558453581ea02e2299c56d0a4a2c542ce45058a4a3c5c86044f180a202e225dc01d0022084410a93f301ce1a1416943f987f2104c6cd82751ce512865548ab5155e4f1c556446f867e52120ddc37f03760e0c1d584ba883b107455a445f8a42151a0ddc3ab05424b8c73681ba88bb120c5ae443f803611ba216c017063106ee6969233054206ec216837f017110b655083ab07260c3c5888b0f06d210b20ddc43f0376002222accc5114d06ee0dd83ab05420e4c971838303da) (ReplayFast.packedGroup 6 0x10ce00991b48833004c4d2440d80261d621f8c01316d50f8e00989f087b7004c39743d980264e321d8c0130cad0eb60099008873b004c96e435980261caa169c01321c9086e0098b8683ff004c7d941b9802622fa081c0130ce9016e00985d4804b004c012400980120e0c3d940098982040c1bf805b194640e41ac83af075a0024206410380b6328c1ac81ff098a0ebc0818d0707b614d42504103873e34b40dc805b20720ebc2628ca306b2151c55b84191569016e3d981ff00b21314296903906fe008410d805b095e0eac21192e709de4dc40cf817127da15342a7839d0326040a02dc21b06fe40e40ff808d02ee0eac29682d307b2016c27b421b802614b402c837f043600840ff80eb1ada4d040568ebd200603b48158fbb00924b642779193075643ba1d6c36900b203ac55b8ab5155e2aa42b586650a4a55d21b0ced908663c821acc933049e07fc02c80eb0b0e0eac3d9835903fe1afc1ec435983fe0f6402c83f701d50cf619e8ada866b016499c80ea85430a84075431f863602e2169c5c90b76016434787811c210b3627a8665057f2d2401f8a9a85030b7c0a2418d9dc237f415f8f2a82ff466c1f9417d8d0603aa010d00702fa0084305817d200e253c0bf89d1004214944d189251f52229c4e2887310ea40fc440936928be2dfa0bfd00702fa268c90f802082fb008401f817f02fa14940c69261122906360ef803f03aa085410b818d1279077e2b5852505dd06366f6891482fb05f401f893882fb06340be803f004224f49368914831b085410b81c51b6905f6010803f042a085c6f6944d1229008601083b925e1057e3c394f68043077c80385d1042a08442df82170b5206340ed817d0042398c3a3815f0e060874008801d21320a02010c17d004200440cd877f1aa505f6108821503b60b4c0cd817d0a5215ec16642d3a00e16a41088217281e398a166c6bf0b4d0af6803818c83bf05fc803818d03be401c05c8924850303b40a0833483bf084410a81db0cc2085c18e86d9007e0dac49e8ee3281603ac0be84e503be24e43b4906a83bf004c108821503b617442e385bf0e8e4a7c0ef421d842a08449f9929101d5076e1698d6d01d505fe80385a882bf17442df81d30e05030e00982152499007e0ff801f17f5016e0d581a9030e0f3c9a2401f807e2b5a00ccf150171004e0bf84b50026007c00c89f501ce016c2de80c301d63c5412081db01d31afc99c40c38026007c00c89f501ce45ca011c05901d61e047db40198032008c4e9803f1275008e00c80c30f1a27ec2e785d30b7a008c34f91f701e21eac10380e912a253ac49340238032030c0bf878722ce030c00c89fb059a004c00f802301ce081c6fc80e91382031c49340e9807e017448b40c3a2b6016a011cccd00b500664fa801900b203ac2e585bd0d1e4cb40118a05126e29d44f7402380b60f8c4fc82bc8033004c01185d3003e0064061893b00a24b3c93681831422057ca7240c3818627d4496856b0a4a0164075817f096a16744718873109a4b52061c05902fe004c00f80c3265a12b407240c382fe12ac028805901d6004c2e585bd0d1e030c120821d14ea2552061c0590579016e18f80c302fe016c07489f50502274c4e389c10dca277c25889bc850300fc14080e906b2149424d859c86b3030c2b3856b14010a0606180130046007c00c893b0dca24c2074c78d00b7016c49b828100b627ec0bf84b113ea03a41d790a5125903a602c80eb0b9e16f406186fd0026172c00f88f512a627d4074868f13ba03242f24281818624ec02dc05b018600243ed85cf0b7a1bf43bd8f6e80b7016407580c3001228141d785210fb6173c2de86fd0026007c05c83ad0502016c0ad83690aa208f480e80e5109e241a061c359007e0c7c3d591270a1e0d6418f83af01ea0f1406189ae86b30c7c3d59127127e245c9368936863f12cc0bf42d989da38e20afc0f102bd0b5e6e284371e5d0b36471803f11e50af69a080ea841f0af4102c2d701d5080e748831f1d4d076e21280ea83270b348a3412fa2aa3a8c7408ebb1d09044616c931d01d504361d088c4820704340a240f38a4a126c98440ef8416083c1b040eb81de03ac07980b901de1ccc01f9241032503ce07580ef007e064c02880f501e62c9422c85830e5a4b2c28240f381de149490e8875110200fc0c980f501d649b4079858325822ef468c872d259503ce07780eb0ada149490e8875110204bca38803f032603d44c382eb020503ae077803f03260dfc0ed80f3025e3c5407a811114760dd43c092cd20722f6c075925d14a10446077803f032603cc9e4812e81e7080c33b80ef007e064c0bc852d06fe03cc51d81110db214cc077803f03260dfc0ed93b9007e064c69683b081e703bc01f819302f240741bf93ad0af21ce40ed8d2d040a0ec4292821d114e251c4a48943166a21c4439887520fe1c7422a905b11020eac1ac80f30db22ca439d87170e26176432183510c4e133c433886b1142225434c866b092648aa1d8cb3123062fba102c37f2771080e077803f0326076c26c80f51a5a2cc48c18bef0ef603bc01f92310325076e077803f04063aa401f8785032503be0ed80ef032608146a340ef81de0ec48658a928763076c0ea83f083b7076c1d88ac701de40e409785a112022b2a2d0c5a103b64f740ed83b1158e))) (q (ReplayFast.packedGroup 6 0xfc1df84bd2362235446e905b105a50dc94084e30c52017440b945115660e041138b790c0e1aec47e86a080cf075c01f859b0aea019c03686e50a420bbc28c90631529146629781f7031245f41cf885280db15d401f8ad50dce4cf4831839f22fa138a033c879023e166c29781d70efe12f42c884d10af6169402e84b30d7e130c44d81770f42220c3bb8d050ff2364c098851b0d9e224439281890a32019c214806d12e11e863d08424913715ec65989b527ee3f749a08180912300fc54a933d073e1f6a447c4b315a522262618fdc910712f42618fdd0c0d21e60eb859b10ef00fc43b84c7143121de2ba83bf0dce418c2639081089d166e3bf803f15b21dfc01f859b09662c122cdc77f007e131c51283bf210213d41bb83a50b351a1e17f881d1c190bb6294857b097a131c35f84c32146076c3bb86872681075e3bf803f097a21dc1da8afd05da00fc57e86e50a5e075a43bc4c30a5215ec3bf803f097a2bf443b83bf00ba0afc01f8aeb0a4e06249d48e9702f22b441bb8bcf24e521de01f84bd15d6149c3bf8afd03ee2a6c1d2942b117a235c568888128f2553a1e1c44f0786286a436cc1f007e2bb2434cd2f10cf34f415b8d6290cb083c38281da90c3170c2db90f290bf0aac012458f81f2163a039c073004921761948cb30e011a4e349802090b334346b182c11a79214e8c4899d10b121466ea8dbf058236ba427c05115552136054806b004921061d6839a907f18cca53483d850a1d0241bca6f00a2286a276c21b289e13b241ac81714ce0fac5344833870a067c148482784ca370a2a0cae915ce2b7c572854115c109be674882704de3b12417c487202120a627f85110355209e13a8ce8904b169c62384ae9037086ca5a48158d4a0bda409c1710049203e9368bfe900f014456647ff86ae3bda3fec1c5076e4ac20f4c43303d11fee311805a8fe700fc0288c408fd317e411e85bc8fcf1e1c7db47e5867e0ccc8cd47a78bba10dc3d342b18d720bd2055c2b10155039615880e4882f0ac420b47e1856235da211c2b1084506ee158931a81d706ec0754181830203aa212c2b108491f6e95980ea897712ec07546078c0e03aa22ec45d01d5016602c80ea82d305a4075429f85620a7a3c9c79301d51f5e15891f88fab0ac489647d385623af23e8c2b11b65035615880d48f9f0ac494447b3856225fa3d8c2b1208d1eae15894a8894b0ac425247a98562478a3d1c2b119791e8615892128f3326dc0754795946203aa3c6cc7b01d504de09b80ea8c031804075437186e203aa3c4d17301d502fe05f80ea8a2b1454075477da17a03aa3bbc7d101d5042608480ea8edf45ac075476d9f2a03aa3b4cbd901d51d7e81980ea8eb32be4075474f856247223a0c2b11c690a9615280ea8e770ac478c472f9c0203aa371c6e301d51cae1588ac88e430ac498c471f856238f2382c2b1249d1bee15889988df30ac470746f7856242c236ed2bf01d51b6e3eb80ea8d970ac448546a985622602257c4af01d51a7e15890c28d330ac46ff468f856243ea346c2b1263d18ee158863a8d174f2c07544038562100a342c2b125151a0ea3580ea8cff26e4075467785624f6233ac2b127ad0f661ec80ea8ce74a8c075465985624b4a32bc2b118e9189e4a080ea8c2b0ac4985460b8562474a2f2c2b1261d177e1588d5c8bab0ac47e945d385623f8a2e7cf9701d50b3e16780ea845308a40754231846203aa120c2b104810b2616480ea81c7038c07542cb859603aa154c2a901d5037606e80ea844f089c075423d856208f211cc2b10471172e33980ea8b7b1a1407545af85621a3a076c2b101d90b6e16d80ea8b531a2c075422b845603aa2d3c67f01d508d611a80ea846708cc07542d185a203aa06cc0d901d5037e06f80ea854f0a9c07544ef8d1a03aa1e3c3c701d5038607080ea8157156c2aa856101564c6489681a889bb240c07542c580b203ac27785a681cb035407283ad0fd106366fe82c50319116e0c483810ca206b407b816f07e6070e0e18024856734bc69e82b31a1909569af8255056e44dc7ad441791f6116a11dcb17171a2aa4a498b908257016407584dd047617f498f86f91f8a25fc1c387471dfa105c09582c31d463ce41e883511ea904ae02c80eb1dfa04ac1a88f10882f08ec02c85fd12fe4c7c37c8fc51c2a137411d83870e8e01642fe897f01d63bf46f883d106a2387a1c3c4dd245908ee26e80591fa603ac11d84170bf2197411e8bbb00963adc3c083d7075e0e1c05345a18b4251d432c83199e8a1c3c7b0423b80b208e4007823b0b764c3c8b4831927e9137602c8fd3121635dc26e930f263616a226ec05912163f4c6bb8eb7075e0ccc1d590ef215e0f4c87440a79b1e4d7c05382b51cba137478145a99d6e016407585a78ace0eba2d0d4751c9a3c4a2c3ca4500a2285223ccff108f1159e9af80a70586399c7ad84dd1ed115465a083a71831151e02c80eb03bb3a8c73882c11d09004e00981dc86ab004c1aa416180260582083c013020d022e009808a8a6b004c35445138026144a175c01305d5063e009818e80bf004c02f4533802616ba230c01308c1042600981088a1f004c8de4505802620d227bc013167d0a8e00982a289db004c69544af8026361a256c013105d023e009808e8943004c7d8449b80262eca22cc0130ded) (q (ReplayFast.packedGroup 6 0xc8c18b805906521e0435d85af0bea05ce02c8edd26621c3c99c83d302e5068617581a102a60c7400f43238646195402c92d10b5e17e418b81b486530c5c19a432380b20c5c35f8fb6862f0164189c009103908ee1a68e63003d06460df8058825f01640ed806d025e1d1c11d8191053e146c247848d058f05e4668427784ee270a11dc1db025e17d43a38059056601b428687010dfa08ec36786d1091e002439086a1079e0e4a0c8c1db00b2143403682b3025e1d1c0c882c70012016440e86f300b21f4427b42c78bea4b9c27490170845064602c81db056601b4286854f0ac200243908191091a33420c8c2c700d9053e30580d5064504be02c814f07a604bc1bf814f83b600240368059103a19f4246848f0fa21aec99987810ef61e14159850d1dc60c4c1a7834902b61c840ff838907aa06640c8819d07f614e473483af029e107a189c81d003e0ca41fd8e5b0f510bae1a78329003d00be21b9499005e20e2039c50b0a0e135c03942c7903a0162162c5f9009608f211dc42327a107f632a85f90b5d07260c68acc803f07f41d581fd096e08ec27981fd00b20b143bd8781003e1a3c163839325c6174c0e4937106250b1e0fe823b05d6016200fc23b03fa016416282c7062e08ec0fe8059058a076c358806d003e047c1c982f305ee52f424587d6862f08ec0fe8059058a076c35886bb00da007c08f802107064d941478065007a0eb41d5856f0726353c17b831709ee1f5a175c2c5058f0f4409742c585d606fa11dc4a503fa0b141c1805904761a3c3f081bb0f620b1a11dc23b03fa016425284f303ae4cac05692330aa207f402c801f023e2074323833d18ae03d211dc01f03fa016411d82fd058a0f3c794423b89e607f41628383047512960fe82c5070613cc252823ba46608ea252c1fd058a0e0c02c85e5094a0f4c35d801f03fa016408f85ad0b1a0fe22d6c1fd0b4706d402c44a5803e07f44af805887af122c40e42c5803e047c1eb866d03fa4efc0fe923300b20f5c34784f3075648b40e483130a5a12942c090ef1b0a174c162859ba5f21eaa163c0590ace0b1c16243d789e607f402c801f023e166c0eb93bf0b460f5c3bd81c9084a207462b83128b470eac0fe459b83fa0eac0fe86bf07ad0c4e0fe83af01ea46ac28e83128b1b02b43ea44f39a5a07f20e4c1fd0ef607221eec6bd03ad07f60c681fd17ea12f45fd8acd00a22cdc407818d159a07f45fa84bd17f6014459b81b7003e1ccca4786a5296a0ee45fe87090c7e0a8489d41fd831a07f41ee8bfb0ef202e456643dd831a0f744038b3687bb063456690df003d0d6e150881483fb063456681fd17f6014400f811f0cf107f625984c3031a2fdc25e8bf5159a2fcc0fe8b370e2207dc2bd8bf906b613cc74f41fd882a007c0c191c481971a8c02f401f803e032c0fe818d0862547459b401f8196007c1ee81fd031a0a842c68bff0e660ee4a0d92148b1b07f40c68acd00a249b459b43dd83fa16340c68acd17f6014459b83dd0b362fd4a47880e8b3706340fe8acd114e21cc81f80512a462cda2c6c20101950f760658201031a07f45668bfd01962fec984887318da13045fa42eb9ac249f47db41fd8012032e0c68a5700b20bac51683dd097a1e140fe8a5b1432207440b84c3019629641f5858d14c6199471294391c41163640b8a5b14b20fac02c80cb094f36a471043dd85d628b4530805114310bae0c68a5705d6298c96082eb14c6063452b83dd0f062982175c18d14ae48cc50c80b91432063452b80f523060bac53242db8ea60b6c3a8441387460f24411882b20e242549439068874b15bc0ff418d807e0e940c68a9508262b5c0de912715b1104ea1483a5807e063454a8adb074a104c56b84bd05a22b4425384b3197616b456944a785a200fc2618acf097a2b440c68a95074a2b642d1888e882700fc56d803f1ca606360e28bd5007e2864209858d15ae063456c84a72611063601f8a190b1a2b5c2cd8ad10826523c340858515b60e8c1db87fd1f224d342e986f90319166e20982ff007e5304331887d15b220b48888adb0746453a2c6c03f1432104c17f84bd15a220740648e0c882700fc3ac8adb038a0edc3b684dd05421c6c56c8d4f20d24b2446d9095261207dc56b42af83060aba009c2150025086610c841282270ee408941079a5a041a2b8d4df00d915be2e388608a7b00bc3d3401f8402007a222c57108890e76010839c8a7704cc7b944ad842621320a5c0470295126e10b86d100b511862e6846081df03bc2da44399de2126a030c2b700c10f1e12e88d286b750e490b898d03ad0b4626382d100ce00fc1df844f0a5e455c38886c7031207dc512857b073e214c40b42d1898e12f401f8a1f074a019c2c8835b10ee28942bf84b3197620746b882d11ead0d6e01f84bd143e0e9403383bf06b62894a1588d711020f1caa784c30db210e42939418878f00fc8178a2486b712f42c8857f09863c542598da9197610e440b881d07d63dc46bd82d085b71ca425642d1a19e3eda157c2af0a7a14ec1ca42af8b1a20ec90641d7a6820b6a036d29105a1019e03682ed00cd01b626383bf0efe01b40eb908109e9075e3bf803f00da2c2c03381d7055e00fc51285210ade0efc1b9818313c641f4187835b05fe0f1c55b42ef8a9a412a036d08107461c7403381d70efe) (ReplayFast.packedGroup 6 0x53bc3a3833725d10c4e2a380ab80b20c4c02c80ab03b631fc42c8391071e41ca1fbc581058d02ae055848d091e055c2fa874707a2532c24d8dab06ff0b1c28d417380b20e3c011858109a2123423e897923ad055e1fb802302ae123c0b9415782ae05ce2d186c102e5055e1fb80ab004611fc0ab80ad0722340428590170a220dfa285c50b06ff002402c87d50f5206ac1e981ae82af34b409740ab801201642a7855f02ae0e3c097806d03ea02ac1bf909687ef01641fb81db03ae02b402c82eb00121ea21fdc3fb1cb503de0bb852d01ed162602086768aef19241e345078a0e13543fd456f9b963f9c6d6455180a22b8a2a4c525268e0ddc81e453b810e0a320bbc177102514e604a92b88a33011c2f9824089e7086c3b844e7805201f2266c6430f95132e71582c31ed512de1688a26894f00fc17f82fb094b0b4455c436786ce28fa009c1c5076e3bc4009839888d302cc054811088a702dc7e044279d3e3a946d08ea11d0a054471f4423973600fc55a441f842208540ed43e184f635121e1c6a507721ccc3b6805925e20424a148206839f0f0c537856b14ae030450d80b5040e28bc0db818324ca0f84a728733039e21c4078815b1f962f241cf92150d561a942818e9505f20f9c6a243c3878629c420f921f14dd107ea1480c087870f0c40b88ef094203021e1ca1b0636510c95440c1803229bc53980b5018100661e18019102d0f0e26580b5145e286c53985211f8e130c5338415096629aa00cc599143600641e180b5883e02d441b84bd1976130c3bf8383103a20d4253441f906e02d440b841f14e61464538441fa2ba20da05ac41f14e602d441b441f943601443ad831f14ae20dc0fb82ed85da074a1f3d075070203dc23483f087c3286c4538a6e87ab15dc063952921ae056c4239040879f1dd49e6438388c60e0a1c4c0470fad0d1e44f8347003d0e1e61480f916910e0e50d80c915bd0a0e1418a1483430e140d083e7003d0d3e10a82ad10350d262139378867b1ccc1c887872a350cd63d482ea86530d2400f4323840e0c464278b9a858b3d846428f5a856b3c7c6df8f21190a3baa11cc939007e2742102c06300490306936844e8147081448780a30a4a030485f88e0840b03040518589099a0f84470803f11e214940c1886310e24c2496089088183028c472805111c1028e05188f1007e2382051c9050f06242425e88e100b2008c40e8a7511ed028604380248073134401c84b9242d02662ec860900c101ce16e820e807334f404c8039067e352c039827304e209646af8d251ad23232039c0c1013201cc113805900720d1426882b5085612e404c8039067e01cc06080a31a96198401f83c11ab6355c2f182c5040a08e4658885b01420b8c66542c599ee0b24162853b1a5e2e8466542c5991a066467b40c18ab2026401c8073068a15240be8756814701cc0608d2f01460b3c6b140c180e60b2c6b140a3813200e419f8d4b0422026401c833f068a01cc11380c1052e081402c842b1a7a028c1b982c50d7e09cc6c040a3842217b47d28d691ab632c46468d67199600d4051827119b64e1c6bf40c180b203046a583731a7a179c162c4d1056b32ac6b540c1852e08142f684511a7a32c46928c8d1ace028c12d8ba680e701cc01c80c1058a052e0a58cb08183142427e809900720cfc060850708a601cc15a8d2f067209ec191814b065217a20a5c8871a79030601c804b0be618f411e40738072012c25c82110a0e13f40608869293a02b409a813f00e6114c068c27d0cad030601c84b90a0e13f40608453033204fca4e8bca818300e431e82c4807334f404c833d06820cec18d814b018234bc188845101a2084468b886719be356c6af8d4b1a92332c6b1803904e6139c3fb8fd90f7e2004182803f29f103461088d17041a0b3c32e865904f6337c6ad8d5f1a92332c692803907be053405280d10b650306060809886531acc311414b8132052c060c3350181052e04c833d09fa141c22980310bfa0844658832910d21ecc2f6814b2a490ca60188cb10bfa08441678328867b35ac69e8d5b062210ac66f8a4d10623f6419a80990a160cf443492250cb90cf669780990422141c27e82cf0466358c27383291996345c229433589720882188c0c1013108e61888cb081330cd40208099013608e204cc3350082026404d93e88133026419a80410422135c1078089054e009219ac33d00b20cd219ec4fd0a0e114c2f98dc10132142c120869f13ce3eb219acdc10a163eb427e850708a60a1c1c243298d6e18c465040998972141c27e832900b206ec31d85f308a6026440e4329808e141c27e832908a618f4a734329a4fa12e4215821109aa13448788d17027e5274697881d0652093c115828504f61c0c2ac84d10a0e1424285854909fa1d5c6af8d3d066a176c9c9818d06ee33247e68d20866b35e46c185e306690ca6878813f0972011ca4e8d2f0422345c215823f0b6e34f46a28047047e175c1948cca866b334c194cd251abe09747e64323995e32b41a98ca4856b32c415a8d3c862f1344a3640a786563792011c323062e0ca40118059084601b42fc85af0ca6016419a805900da3edc1e980a680470c5c1948022866b0f447db40a780b20e4c971913b1b260ce48cb83af242e029a194c3291b0a195402c85f90b5e3f3c1c343298caa))))) (q (q (q (ReplayFast.packedGroup 6 0x3bdc016870f1ed21a1419d94ce81ab00b432c8041047a17f47b48ea303460c62051c467058900de01b8e51049e00b407e8f2301aa08247a282231baa015409282750752028c7b082c90ebe17cc8ba8f070666399c10680a50fea3ce40158146844700b406a80fd0cda08247a281a7049e065c7918d631aca3c1c1118f6104ba0aec77b422384123d140cf8e67034e093c01680d5008e065ca648f69006e39446b18d650be6195c34487f508963a643fb8f5b085616aa104cf2304e609c412c8f610446375206acf2301aa37541048f4504e609647b082239ad23bda104c0d5079a375206acf23041e093c016827504b63d8477b85f3054244d411e4037806e03546ea41478bc21fda06acf23049e09d412d8f611f0e3bda01bc24f005a084407e80630082027401b82051e4603542288f6081ab03f41278041030e018c04e85311ac6359412e94071ded00de07e824f005a0104031809d08a23d84791820f04ba0eca016cedb006e00b406a8dd500c6075c1278d631aca24347b0825704da0f8477b40d584ce3c8a016c03703b63a8c1048ef705c63d540168dd506ae068c7a2402d84123bdc751803708d2075c0ed8f231db603f46b18d65005a43b40a387eb02ca1ea43ef8f5b1cce17ac11183211e72035418581e30d320e44839430b83ae03f49ba80f5066a12a434c4209806e0b7c0ed414783ae3c8c76d90ed2032051a0b2c48500921f5a01bce511e4600dc6ea81251db6099c016805503ae01f43cd87df028e3c8c72880371baa075c07e81db0a8e3d6c0a883a6828f2e941048f6117ae3d6a01bcedb1e4600dc0328ef704a2014c9bf87eb0fbe075c01e81db015a03f45ee8f5b084a082201bc1d7007a076c0568e511e46107c76d80fd004a051c1858f6104d218145ee8f5b0df208243ef8803060a00fc75180370332399a01bc0371ac635943ee87e31fe21f049c181651dee0c9c1f0c27f1e890efe32b82c8870717bc24d413b9e463d8412e83070a7a3d6c242837f0ba903f607e8f5b070637541858f6b1ec21ae47918f6702a2394409d8ea2875309d41338f610cae3b6a07ec0fd098213147ee81d6800b3fcc1838005181a20121d3c30b1ec10e0e0a18ea286ff01d47b0824f0486182429e889305263d6c3f88fdd0d1e21bc21583410c5e176c7b4430b8d823daa06bc0f5143602d41bf80d683a301041f0827b0b6e08f207acf6b070601643c283d300461e047918f4507a23d5400480f51baa074418581d70cb23d8413983a904f61ffa185cf2300b21bec3ea803d015a109432c8f6105e209cc13d83a883a303d46ea8009074e008c1e88059018a389437d87d5015a4d8207ac009074e3c8c02c80f5018a04947128e51103a1b0455e80a908ce0b141d9886481eb0f4c7a28f2304e201d400483a7083e1e043c2838300b235941d4830b1c4a20740e880f50b0220fc29685110f46105c2ff81fe83a32a2c5468579294a23343e681d1036e11b2185c0bd041e0f4c7a28f2304e20efc18588050f3a246c2738e5100ae0ece16f8ef687532924523843f14890e9e004802307a23d541e98f451e461e043c2838300b20e9c1d48b11144e4c2417e887315720d441ab905b1e723bdc39e80ab04fa0c621d4c02303ea008c1e88f5507061e143c083a9074f2c4c1d38d2d15450ea638e83b3074e2a821c1c77b1ed50dfe01f84bd0ef20e0c1bf41f98afe0f3c3ba8727211a07e401f948f0706207410e94b9081a007a1bfc81d1c550d0e23e8f68857350a40c9c0770e6616541038193103a1f4467b82b9091e405c33e86711ef213b4382838b0add0ae60c980d50df201dc39983b907e2011c19a419380ee081c5408077224e4854384870b040e0ae40c9817309ee07f203bc03f0e6616543ad81d5016a06241dd81c527c6434c03b80c523aa0b7c17383431c3e389c70183570752386440f81a31c1a1e3c8768d8c868741cc40e42b98422085415c42b3839e29c214fc03f096d04be2ef812f01d107e62ef812f0e8e4ce20c9c207036904be0c985df025e06fa0c9c0450a121a040c9412f8bbe1d1c284850d056607e414f812e83f31d1c2fa85c90ca619c439584e50df904be3a385090d76177c0fc80210fa20d0c097837e83f31d1c2fa85af091e177c28482b30a1a016c36787210b6604be09781f9004516ce3a385f50b5e016c36684bd24f10dfe109916304a6164a14fc29f091e12342e1837f27a114262fa8655091616ba283c5090a0d16b635f86b30d7a04fc7af8f291caa3d947b681511bb115be1038f40867b1cc472443298652076a19ac20703b90ca60eb80ad10b231fc3d4823b103a12f419484891f220e3c19e907286530cd40eb431d863a0ca219ac425103a12f46b680ad066a00f40014335866a0f4e1e9802284df09bc2b745a3a41e4d1a102c03d015208120e0c285038116360c4919103e20b7c4d44547890a012433a4511884a4b640eb44398526092414a822f03fe10e2265c4cb1e51142e01f843b289a2bc223fc2850f9d11f679382c31c510fde37786f500b50d360ed820f0f66195c2fe85a086270d3401040238d7e0c4c011805903ba016405680090e09008e18980590396122c011431380b21afc0b9cea31d0a0b0c6f84157956e01445d640ab82ae02ac03681d70caa1d1c01185f5093636ac28d817307ed02ae0ab80ab0626) (ReplayFast.packedGroup 6 0x21543ec80cd09862ab47a884b31561088e5488003155650a455c83730746088c033847484472adc1b484bd155e088c559945909862ab2111c003097a2abc2bd8aab0b320da41c2954f098e0b1c1a082ed0d920e840c190b505421ddc03684c30531085e21b8e22841b37442358d8c83eb36fc24f8dd2837f00f402081d68377000c3f98ae681ff000c07f415780061aec358815705f63c843c393e3242a435432a861505be06420abc003007e198421181570b2615ac47f8ab9242a43543558709021613dc2c38663155d06460518eeb04d23afa0afc00302bd058e0018976829f0b742c64149885a09320a3c07b1bb104ee0018678825f1a74794412b876e0a841d2876c80130b0c79486c11e42075c2628fdd1e3e0024097803f02562baa097c00300120b0c79486c11e42075c2628fdd1e3e3074095c4371b7e050c0b9400983ae119c96f80088243000c56f80510c6d039601f84bd0ef2019c57f40ab83163fda052c75b00062b9402c957b0ec5016601f944d16220dcca1740458422085406b400988d60b0c78f40038012000a011c0a501c9000e02c802300060f4c05580448007008c02c9339024202b42c5800300b10486011819081eb454c1a4817681cb3ca4053c1bf1dbd000e3ea8002808b0d1c18e812f03ae0114212404b8baa1b2c3f08566804704ec0fa802300b2012c2fe823d0016162c07281470256364c87787cf014e1dec1e985d5058e36ac2be824d0d82097a025c58b0046029c02c85d5222e012a053c0590376029a025c3af01ca1dec0a383d30b16016401185d5009608f42db85f901ea159c336814e81eb04ec0fa85f30332008c09581210af9012e023804b01ea0d2a072c58b00b2008c07285f90f9e000a072c0591ac219b426540a18cba072a011c3ab2676052411780a1008e008c10880590dee19b407281ff04920bc20a4c0a1008e0164347927d0e3e19b4382881d28ea0fec2018255075d02863c280a7045e08440a481ff01ea0e4c11683d320ea0aac050883e82930844053837d01ea0e5c11683ad010e052435a84388293029c116821101ea0e5c1d6837d048e0be403186c1087103d6053833301ea0cec02c80030cb21eea07ac0f5028e029c19d83330422016488b852d0baa058c31e809b087103d635f80a70672382410640a780b2085c265821701ea052402c83d31dfa174c2cd801f06860cac05382c31cbd052610b805907a63bf40a381490045085e02c85890d7e000a106c059075e3f142b3420985860002053c0a7068506fe1608000834b3bfc15b8f1282d71c3c0a8ce2305863c820a4c0f502920d4470a82c31e21052602c80f512b60b0c70f410386b2040c40c414787a2008a09dc0231d5103fe611805115b903f60e283b70731035e34081da81ab01b424581da81a7085c18940cd807e1292052d339014a207409a9339014a06fc05680ed00920332067d07505a503362d6881c814b16f42459338800f162c00387790b1648bc00340a3a65e3c841288ed880ff190c306866b29021a5a039c1d70e66490442c94290b2a0cd440e81c520e500de31c83db09e500b683a80a0805328fc3768aaa803315fc1e74007853e0062000c0011ece1ae47b54001805a3c8c0008dd5000e049c0928e251ca200a40398ef704f209f41748f451ec23d541e0803705922e147838c77100100de016802900e63bdc13e8f61000237547918007024a39440938e25006e03f41c4816508ce3d6ca4c85dd086e0332039c0011baa3c8c00381271c4a0494728802d008e03f430580011baa3c8c00381251ca23a8c03980f5272e0892039cf23000237541218691005a001c093807f1c4900a60008dd51e46001c0928e51024e3894016869100523bdc051807300ff0b24179407380fe01ca051c0fd0baa195c051838880ff00046ea8f23000e049472882e31e0e00a477b90ed0fd6204417f829a805300a4039cea301ea00dc07e9397064500a60008dd51e46001c0928e511d460ba47aa806b1ac635941e08f45032a0694a03400781ea00dc07e828301ea1a44003802901fa030436187790ee60aca014c0fd01ea001c06080011baa3c8c016827d1dee035c6f340079ed61b0479180071e8a0f047aa80011baa00dc01680fd1ec20a4c1748e5102a23d6c0398485293a3c1c052881d26ad001e0008dd51e4600dc01680d3050e09e47b08ef70a7a43b43708f5b0fd61fbc7f8803f0f4a1ef43cf8801060e04ec1bf868f1c4a119c18d833f005201fc0678e670856001c7ed84d902d5034e01b80fd01ea0a0a000c02d1e4600dc0a38f0701a63bdc0008289050a3d847a280d508f2089c400801f06ee2e12000c0d31dee03fc0318f23028e3c1c327820f005a010401b80fd0292243421584491ec23d6c2ee8001078e119c1c440d3805a08440a3820f01fe0814031804101fa358c6b2827b01a64ed207fc1471e0e00b4020803701fa394405289b11dee09ec9da80ff085611247b08f5b0bba325c4458fd903a2336a0a3c0d504123bdc1e68146841300b41648e2500823c8c01b80fd04f64ed407f842b08923d847ad85dd192e21bc404861105be39420a3c02d01aa0b247128f23006e18340a38c811ca1051e06a81471fe220047918f45006e0b8c7f58f54828f3d1401b835719ce3d541718e5081ab00b402086591ec20354142827b1e8a)) (q (ReplayFast.packedGroup 6 0x3020e7c003039d08e600182388393000c0e4438b80061cfa1c2c0030a810dfe0018832857f000c15f437d80061d8a166c00305990de6001863686cf000c9bb436380060de21afc00313750d6e001878a86b3000c3334357800615121a8c00309e90d2e0018cec8693000c227433180060cc2197c003065d0d1e0018462867f000c2d84335800633c210fc003043d0cb60018384840f000c103432b80062532193c00313990c8e0018924863b000c4a743198006272a189c00318610c460018c288617000c5a44303800626fa17dc00314dd0be60018a7085e7000c57042f1800630ca176c00318710bae0018b4a858b000c61a42bb800630ea159c00318810a7e0018c3c8517000c617428380062b9213ec00315bd09b60018a1a84bf000c573425980062ba212bc00317f909560018bfa84a7000c3c3425180062a5a11dc003169908be0018b36845b000c5ff42238006310a0e3c28905160bac14582891f7e0d1a0acd401001e08fc199815882c3225c1488018816f0c544204085800612f40428223091a1a0405b8787267102de001804f0baa1a3c1118681091a08ec042822d097a1f9c05b81c7075a0e2c043838102c210e431e8fda8447000c042822d0ac212f424281d709721a3c2ff804f081e20343c384ca810b08ec04285d5044608ec2fb8671045d08ee20f848d043905860c58160810b0214338869b097208b42b0855f0cbe02dc2e485b9291e15542ad854f097a07141c7838d038e1dc428b823b0d1e05847ed423b8006075c19a8049011e103c11d887b0dfd08ee18e823b03360772042c22d045e19f42ff85fb0be2101c1948085075908be352881a845b120c00182230d1e12f424284810072087c23b85630996089600187330e5a1e1a111c48503ad00e626880391fb507e67538e71065a3962039c003024201cc01441ef800618aa0ecc0970051074e36786d50695034e2df82110ba21bf406941bd813600a20c9c2a907ed033635287330d560ee4150816b019a44ea0bdc253003105ae35583b90a29055e0018430825b089c14a41298d7e1712083c00102d63bf207fc4f71039033611384af03b5032e4218fa080e71c541f58550802744440658073007e004ca148b0e819744440398029007e004c52f8a25268e21f441693e306e64e7c15040b387020062039c01322ba44440dd401394be004ca148073005101de03d801880e7000c58e93e30776106c15082df00ee2b945118b0305fe149c1b983cb1a763c74775882306be42ea009ca5f0052004c00185990e72014405a934910fa1ee443a888110e6416c9f18b1d016603c41dd92f10e66148c0c49471227a2b341888ef102c22b8c25f8cd90e7a04b409480bd05861df2009c0030b321ce40148527007e0ef435288570e664f8c8f8876521c20d3c3b681f3261221d444090db03923bc40098513046e055c0394029819a00a401f8af52852032a066c0cd0052032c65d82d100ce0bfc79440cd805200fc579871d01fe033416884bd15d615d41d19035295e23fc1818301031a1984341801881ff00a42cc80ca81df1ba40774029800603fc0149081168d00a600180ff15ba12cc25e87ad005230745f28a6681ff000c56e80cd01fe10ec0db8525030649b461386a503263094984887110e63f2c81f83b91f26041c0bd8363098230720c9c945073e264a0bdc00301fe10ec56e80cd05721dcc612930910e23f2c083c1b703064654a72839f01e20d6a065c0cd019607540bd803f224e06f457940cb800600fc21d81c5020e126489380cb15e5041e00180cd007e041c57a843b076e137c078811b00521abc456417b800603340bd926d0875041eabd810682f700fc57a41078006142a066c003184600fc57840cb8006032c21d803f15e20334577852d125203cc90f86d9031a05e484f81070991033601f945d15e1032e001803f019a10ec577915d031207dc297803f15ea032c429839f0d8d0336001857b007e24a421d81f703121c449d481ef019700fc0338af48053000c4364019805200fc0658019083a000c014803f01962ae41d180cd0032108ca9a957b22ce03c450a8ab105fe1abc8a740cd805200fc0668ab7000600a401f80cb15720e8c00c890108450336014803f0196006426e841c8197000c014803f0b26032c1b984a11566006421190fd031a41dc0ec40cb8006032c00c8423005200fc55b81bd1522033436c86e5156614b40bc910f213e15345578a5f142a198c3b640cd800600a400c80f30845032e0018029007e2adc00c842315521b9c07940298006032c5ce8aab0032108c453887300521aac1dc86a50a2a064c63684c11729032e8938029800600641888b190dae108a00cc003003200fc2638a3f097a2e540148b9d0afe1dfc38884b30d5a2c62014c003003200fc01480cb0006006401f81f709862e4c25e8b9500521d6c2cc8593063e2e241768b99031207dc297885328b20e7c1b484728197460c58c4029898e000c00c803f173e1ccc2c98029094219fc0fc8b988053000c00c803f097a0d9c5cf84b3172e1de42618b93172a2e74938802917322c640fb81d280bf047c23380c902f5006600180cd15561dfc00c8f29094e32ea00cc003097a2abc06684c3155a164ca6180190942017c06586d90a6e2aca066c00304462adca148ab9155641ac0c188d911b6) (q (ReplayFast.packedGroup 6 0x7c6aa859103b607740d280ff09860cb4124805b03fe10a426a817b261a1c0473186d3144207e2106c6bd03b501de0ed86bd02da01b425e8e9d0b22085c1c08019041a0584038824d0c3e130c01480770c5a32446d88a210431083601e820c842f01b425e8e9d03b607740d280ff02ca04f401e80b704920836261809c816f016c0ff80b683bb19f440e85a683a70404519803a834b1f4425d416d80da04fc0ed84c505321af40148141125e369a07fc0ff00da076c09f816c82f714a42c8857b0e4903fe0ed806d0b9217342e080ff0b9505b62e485cd0b820014257416983b604e41544165852a0064137827719d2209c6d8413d851e05ea09cc1d703b604f442880ad02721f5209ec075000904e609e81dc81a314942908b08805b024401640a785ae3cc202ace851b4209d47504005800a01540688299091a131405340f3858a00fc58140d181a2015409480c081a301541eb8004814f1afc0b6405581e60594002805502d2069405380d10272085c014416580120014242881c81e7001402a8169034a029c0688009000e03cc0b284850a8e0cf4092820c834b015400480050cda21a20b4c0550012001c002821f1a82146434780f2814f001402a804700122074382866d0c1612247bc8001000a12140b48009000e0cf4092805508ce029c28c873b034a3bac2f9841f04c2074c1d882f484c30ce41a440a7800a03cc15a40558012001c00281db0a8e015407986c1014d01560ed800504c20b8479280090a8e3b1c056885100021ea416f8e5f1c920154131813906c204045ad87ae84c71b047944261800a00240ed85471e3e3b1c0568851000200ec10b8029027210dc21a842f103a1ea400c84891cbe0a341948cd104c2098ca3b86c50da21f74788880b279d098e77585ef06d234ec69f8703066e3c441ae879084c317bc763831b064248f47884217800a002425c881c82d336fc15b8dba80131304262800502d2002401182211ac105a60248fdd04c100263608005026a050435c8426800b00140b48001058609a413180290996130400486c1042e3882134c005098a05a40eb80851fb9098e262800482d3001435f84c502d200a40118fdd025105460938df0800b001c16a826b041e09a409782df0756000413486c1000a098c0a8426b800e09a435f812e84d336fc6c682c305fe0314064800104fa05a624186bd0d7e05a2106c00110a20adca4e8dba81e7047c40e83d70972000401482c1056e03cc134420b897200a20c8c11f103905b60038f291bb2008c09283891ca905a625c85c5005100d60028035098a130413582911fba05040b4403582c200d425e85a5098600a47ee809882d300a404ccda11d4210dc74f4035800a00d424284b90052026409ccdbf03223c8204cc005006a121425c8029013203ce079866d1b7503ce3368f05086e3c0a04cc005090a12e401480f30d7205b41f284670d7e000414b82b700c2026403f85e31eb100d600280470d7e000435c949d006a10ac09c81691dd63be477a8ee70f5e0adc63b888a82d305a47908f250bb229fa0b4c20b0c9205a2105c007024a3c147848e470fae01fa0b4c2b702d23d8c87687eb10220a6a0b4c2b7074d04e66df8db71ba636ec2ec82b70aed00d60148fdd099203cc0b684930c860f9409c8dbf1b7645b441082b72a05001635f80010d72083c0eb83a9000a001c1d5803502d23c84792939b00ff190c2ec805700fe224a0b4c057024e37c47118e270b4a176432190ed00ff1d0c3f5875b110a13ec1294035800e0b546df8dd31bae176430486430416013c01a81690856325c171888b10de373c43f8809205100d632185d908ce01fc33582e30f2e373c404875d0069082e6eb86430c1217646df820b1ba2083419283df00fe22543cb886b10121c8c01ac89d0609001608f84c1098a3f7401480f302da0ebc6df8d8d1ba2083401a8004875f015c8f58f210a7a3c7a1d4c6bf03ae000435c8151075e00a41618437075213040048fdd1c410b0e6df82c31b190ea600386bf0002054421b83b3024e0ea471043b387523c7a1d7c00102a2176421584c5000e0ea41d586090c5e222c4468ff1110a224c192cdbf1ba236341928dd6875736dc77581271c050ea60eb85d50d1e0e0414943a78bb20f1a04ccdbf1b6e374c04c8dba86a70d04237434986a63c4217dc2e300d90be61298ea8828b051417c428185020b7c17cc971000d02860508f4084d7050417c426585f609946df826b1d8d099613882651b5d0bee6e48ed104ce3c4a17cc2f9027e368217cce85003209d43608ea084db062405a426990a20d8421b8ed6813f027c77a426183b602b407641cf84e6098477541c39e863c4c12e8eee832310dc78f40a38146064477a418d9ce209a475041298d7a04a20b6cdd71eba10dc7b140f39b6e3bcc21b8ef48183131401440b582da070a009c68d0921001e0038013018200fc51390911445004e05a82fb0a4a09b40098349039e450417c40b5807e288c009944d0691004e05a803f1446004c8888a2501e6517440b40f3a61221d4440852503121ccc05a90db031a03cc0bc90750db21874282410d830604321d2c2eb007e2a721ccc6d91a310ae6583803f05d901de00380770051000e00182b8848b000c122438d800651ca0d0c00303410e1e0018386816b000c05a40c18006) (ReplayFast.packedGroup 6 0x2bc17b4113807e052a084c4b5019f1664103808f017e000c2cc82f8806f00fc8c182ec80070ee49788599007e48bc90a8709019a001400180370106023408940bf811e022c2cc803f063a02fc90a88a70e1221cc0668c6d0006130405440bf86b600fc18e8599011e022c12988a7243e240422a8873045e0e7c34880bf000a31b409d80cf01b602a205fc03f063a042409d408f807e00242c1808f0c0202fc36c8525114e44cc117408fa24e00242cc803f017e023c00f414ba3060c4a073cfc9005102be63682a0815300fc09082be8137130c0144095812a001a04bc71b0e3a022c004867e806f007c01b8253011e49b412c408f801207544538fa910ea2d5444085830732180201bc01f0ee6487c01b407380e6013c90b8fdd0bfe104404794850dde3c5429582110012026c0d78d11030e055404b409b81363f7405484c506cd02a60398211009e17fc01c92171fba104478a8185011e5214011809b12ae09e405480af041e1bbc0a5865b293e039a0a5c0730422013c2ff8039242e3f742088f15030a023ca4280230136255c13c80a9015e06542208a2120621704361820f0e8a114c2d284b1098a11947658207014a078c9ae40af841e00249e680af0b2a196c3b380e78f860fda057c14b032502a605780a90266039a0a5c4210e16188a057c1951e2a061413c948512ae008c108935d015e05046aa40af9e2a14ac004802507b2415c05783671d961d141ce842120161864361409b80e6013c90b8fdd0bfe1044047948504220024949918f0352406c04bc0eb0049023e7d7804f0bfe1044a4d4073808601cc2ff92171fba104478a809b030901ce021800900e61c1c0be8009011d01ce004817d00860024039808f812e181a039d1cd0b063e42011c17d001301cc04781d7000a070c23f8efd037e090410f823d0cb2008c0a5820f0376107c004870f06861d140e5c4530059070e039808f0012075c2fe8f90811f070c0568005011e1f520e1c1bb000a01cc0df808f0012076c43486590386207432384b91ef2541c3a282850b41070e03980090aa6087c0e141bb80e6002467540738376087400280090e5a072c02081cf002a0aac42080732935073e0e585f9000a010411e85890376087401641cb81d206ee34081ba83871c7c3ab41bb811e20720dcc5c30de20b6a047c1b9011d02960f080a48373050c002408f800a04fc0b981b5037233dc0478a808373087c2c48004811f06d4004872d000a0aac2fc821d00821f3c2c491fb011e0eb4778882f096a433a0abc28102c102960f181e5037101ce19d868480473c841048e228013002405e802303ae160c2c292170012008c05e84cb000a1d240398143017a05ca039c0bd068e37a42b3819902e5008e00480bd0e961d3400293390bf2196423f87ba80131614004881d027e0012004c0a50b0a160c0eb92171c4215fc2c18023098a00242c2807303760cba052c0230b0616143a5874d26721af490b85f91c6238bc26280290f9210dc23f8d908047160c2c280070046384c265933905fa1d3435e9217003238e47188e2f0d66176c71b87c9050a09e46c88e07086e3e32011c0070e961d241a186c103ae383417e8019000a0a1408340098b0a00243438006801300242c2815700460294110874d1ac1055e2c2874b02ae1f4c00241578282072a052c5830b0a008c3a89217008e1d3c2d64009814a00240ab803f0b06161426284b50052547427182bf236e2a72052c57f007e029455081bb8012055a052c57f014a297c58840099c561d2c0a180088117022c01f8037056606ec10081fb066106ee00381bb011600fc01b9081056506ee045803f006e0acc25e828b09660d5c1a890d707aa211c8b784c3069500de01b838b0116014429290bf06a100de1dc81bb011600fca1482b3006e095c39982390a4a0f14453836f053e21d490a88810e121c6489d8625055a0a8410d800307fe32fa0ddd429011600fc0dd8351030600dc12b81b7056615b401485230b3a4704438887310ea03c47e590dd207e22048ca839f06de430489183650d4a53ea01bd429011600fc0dd8351030600dc15981c3000e539407c84b106ad070e2628037811650a401f81bb06a206dc159856d047200a4291859d10e221d47e58881030646548e0839f01e21a9417b82ad054244f40018019012a00dc1c084388117070c1a8808b214d070e04581c3161e12cc26183570052163c0ab80068117073c1c5808b06a207dc9368b0e83ef022c1a88183039e0e2c12f83a305a2130c25984bd00520d5c9d08afc811707dc58781f3000e073c1c5825f0472459ca9a835701e21abc04588711efe53049a38b0b15fa00a4287902c811754d407883b7074644c483890690a7e1c6c8e7876d00520bfc04542198402001a0e7c25f28522c3c3379429161e097c1b981f3000e533443e882d0e664e7c3b6408ba8a20f2400c836b011607220e1d44d04bd03fe15480fe813f070c0e7809f1e41085e01181fd099508367378d9b024a38ea0eecda5253a3a220d2c07b0c5a22d454388450db21ee466e867282d305f4113863302d211620bdc531005105b611985a703b501de0b6806d097a35540ed8077003e08340bd8165007a130c14c885d0332354a0bdc06d02da12f474e84b321024dd40ed817b0d660bd20bdc06d02da12f474e84b300ee)))) (q (q (ReplayFast.packedGroup 6 0x76c052814e809700fc001851f0026022c68e8255006615cc316803d86321b9483a83c304460c349ca82450cc206243b782a28067004c04580050006147c68e803f00960c6412a8033018a00f4016805b021e1bec0608df080b754d41be80c100b500f601980c5000a006401382fd018200f47064033807e000c28f8013011634740258255000a025400c80270c5a00cc0b582228097004c045800500061b9428f8d1d09b23dfc8bb904510e6056c2a1905b01a618fc425873d0106025404680bd003e198483a804b10be0d3202fc09500a900f601e809d00c654d202dc03f018a38fc6f880f9032212ac162403183122f040bd8031292206ac0ba8c9507e60512018c189178205ec0498089192a063c05a802505f61f94018403b878a000a01bc1892395004e8938009000600ec02f80511efe21cc7d390750e5a0a8401181e503ee05b420f86830ede006401380c102c600dc09980d9002600940c580a90402024404783151c0a0bd432f824b00b502a626c86d90de20d1499b944702f606ba048c54b2401017e0018521007e088c01d81c306fa09140db8f7d243606cc1ca82af11621f1432587230006148418d80090ae6008c0fb8683017a00640e6914b06ea0574077403b8172000c2908573007e01447bf88731f4e447411792390459004e001851d0ae600fc05492390625000e01f80030576004c01f805f00760c6405c83b90e66485438480cd2276001415580950122030406282071be1017e01d837d0a5a00fc78a808b2306088c1dc873307ce03040b5403b8a5a00fc18c81890076194483a82a2807700fc12a84f10e660dbca9a90a70eda042c00280c50df6068c70c4013807e000c15d8019004e004c1be805f007e095400c836d0312165c29684d12a6a070c0e283b703da04540458737280e0c7c01d80a3190e1aac0d183830aad017e00c802703e6017c3ac8005034630aa02fcf1504a6006401381f30312165c29684d1007e0c64a9a83b720ea04541f9940718ae033c09082fd00bd004e00c802703aa030401f800305760564045801302df05ac8c1822282d741d41e183b90e660014041808d07e1004e0ac803f04aa0d8c18f92150d4a0ee4384816b03da0cb40d092e7002505662c18f15044100de004819501c207f2001c051007e00dc11d800316a9054639680bf05421a0ca96414983a6099209dc5f90f9d04de2cc831e81db120c14e40bb9d0a05446d040a183f2054c74640558032009e742802700aa096c73c40279b423aa405d8027049e028435d875f041e107c35a805505ea41d41024027804e368402a8e7904b63a12013c02700aa3cea042c0ad1929009e01383751d2100c60b781870359009e05d90f1049e0efc0e78031034e04dc0cb90f1043e17cc3098026806333bc0188c9e80ab02ec6b48e85010a093c02a82df04c2052413140559d0a021405d824f028a0efc6d082711d22052402a4085849e02ec30b8d45010902ee742818d00df02ec1278159027603b432e85f900de028416f847f028901be12782cb00de0e4a076c0ed0276056474280bb049e084c1648054842704ec1078df11d423a1416f8e3f02460836316800681db3a1412782fd014205cc0568047047a03b209dc13b1d09056674280bb049e0ccc0a4820d00821d049f4815882930ccc0a4950a82b31b7412780bb06663a14023823f0b6e05640a4820d841a09d41fa41498b7616dc0a4420d9cfa096c6d141599d0a093c6a2813b9cf20974750406f85d201ba05dc25f1d0901be10982cf028a0194020857110820eb42ae80bb20ea009202ac06f07260284313807105d2084c02a80651a8a16dc30f813b00da00f44208197034e402a09dc0650426010442083ad0ab2157413f80bb02b20092037cd6904c636841c98cb500de35a430b82e904ce04ec12b8e708277099c03d820d027617cca0081aa84c736841388e9084c30ba41c9425f9d2209cc75042578be650040138248849b019404e424982f607640d5411f86023ca204ec11f0139090608f860e840f047c323411d823e0472060c11f040d001e060800683b3076400340e181c2001a11ec4c1000d08e625a8006826b04d400341418282001a099c133000d08ce26380068287050c003413f827e001a085c10b000d036606c800681bf037c00340838106001a0f9c1f3000d02360468006842f002410b4169801205a2025c04b03ad0886004837081430284540406780ce094a081c0450205086e00486e284130024166420180121e320fec0090db900de028803683f707f416541f780121e220f2c0090e5d078600485ce839f17cc8ba41c3801213720ddc009197503ae00480ea832b0024277409d885602720c9c42b08110616215840e82fb10ac2054029896200a20b8c447005105562248028829718f4014413b889a00a209bc4510051022604480288127024c01441138a5600a2084c32b007e244a06dc5c908c1033e0088798817f002409b40af849e3aa4748828504f20a1c01a408f85420e6a042ce750d820fe201bc08f011602fc00180cf015e1a443538037010a044c3e380c0810b02fc06785810ed2021406d800502120e7c9788cd102e20b4a084ccd5134102be05f81b70ada02bc1cf91951f9652aa057c08f011602fc0018109006e033c2b684c1022652ac0db856d08ae3eac2cf80f110e6) (q (ReplayFast.packedGroup 6 0x1541bb814b00e602bc13c819b006a00dc7358dd91df6364c01580571e7a02040a6879b0f7a023a057cf471f5e06ba039c1890189015600a80310116007c90f8088806f00d47b740298bfe013c14e8007002a007c7f780370052022201bc377015d00a600a8fef0bfe013c14e81bd006200a40454031805e01ca014c04f0bfe0fa42b5930910e6212405d80bd090a0a7403f8f9d0052023200ec015003e17fc0278fef07d201d40de81c1053a00bc045801d268e148c2b588751756220486d84ab011900768428088802b00744448055042200742ff804f053a485c0bc803103e601cc11380190312044c10f803926b206bc199835302fe153c01b8253016232546ec8f29002a096c09294071c8900c60c48031049101561138055003a17fc027829d018b030400340b986660bbc1a940b7a7fe0cec8cd401da0ea089c02787e9016e007406e82a7041d00762ff804f007e0844012818b018a00740c280b9179903160d59401036102de25e80c5016e087c01c80c1038a120460040c5844e038402787e90db902e6a649401213d02de105854d044e013c2ff8185003202dc11e807b221e0d041ba8dc8816f17fc0278185042207fc39687330072153411384bd047a006410f809d0a5a062c88782530c2627f43168f5301530dcc05440b585c64642056ce4f024a3732001c00301a102a6001838c814f000c1c2409380060d62048c0030645023e0018166811b000c179408980060a0a041c003161901fe001827c80f3000c12c406580062c42030c00304a1016e0f0805b04a6054c946921480b708941cb40538456075a025c5f307b9011e7158dd9024e3cd2022d18f07c500be0178009054100fe0bd852d030900f605586c1052500be3f684bd008e000c0e480d70bfa00bc18b80450db2082c23d84ab0a4e0dbc01e854901e610548638d1b06f900f6001828309a62b8a017c52d032a00bc70b8485041d00be0ca8585007a134406b8009004217f437793d3008e037424284eb02ee021c025803f0d8200ba01fc02102ee06542c2803d01ae091c9e9402f805e134406b85fd0dde002401081950b0a00f49e9804701ba12142758177010e012c3a280f507ee1ae406d402f89a20024010803f0b0a011c06e848509d605dc0178627204500be2c280d70042082c0ca803d27a6011c00480dd090a13ac0bb808700d60a4c1b4896b09a217f4377804b0e8a014c05e8527008a093c36c871711721edc01783f70e1a1d9c06d402f89b20654004873908ce180c30c84bd00b6479c0178c491cf601fc757405b9b4601e402d8e7d1d563a0c75a85e300c1016e0538f2d099a3cca025c18b032a008483681030aa60d5431080f50d8618648114047832a083a022c19500120384107403f8fda54ac396803f090a07da01fc03f294608f43f684bd032a01147e281d720e6165c0608cf8808b161446f403f8fda1b4401f852d0e0500fe3f6906f0e8a13fc27e85fd01ae0e3c0ca907303ad002e03d862d1ba5000e00194290016007c09b8002807b4bec96c81108027011c64a400b800612f4005803d03220314004808b0802002c00184b3000a01d4004808b007a0314009803f06160e1c24e863480770e0401d401d81260072005c00b0136000a01dc1bd0259002e0228179008a000c81086f3196614a42bd88a50016089c01e84bd053a00440c08fe5095e18cc082400b800601142bd852900320b1c0bc88a500760a7400582311fca0522022c03d0026000c01f80450476147c25984bd05d60c2c06383eb17860c2464486d900f6056c602805b0031011603280190c5a00f403d80450116020c37295590b1e012a041c003097a12cc01f83b522fe0bc2032c045011600f4001803f096612f402d815b00ca0ed4a9482f080cb149c0db83fc80b7089c1c086db0d420a540eb81db015a14e2022c003097a00f4001803f00b6006403d804522fe12cc3bf81a505e1011600c862d0006301401f8003008a103418985270db250ec389405b807a000c008857f0efe008c60281b90cf605a47744045808a0c0a025c003007e12cc02540518542076a025c4bd062100f61198002807712f40014033876e1f6a00ec0890049004e8408002802300740088c950439000e009808b0006136401982bd2646034a019c03b003e004c04580030dca00cc2b9803d004e00640de838101ce00140ad8227204900f601e803b003e004c04580030dca148401984d90182076400280511efe21d4440943f0095014601e80c10076007c009808b007e05bc1be403d8076007c009808b00061b94290803302f600fc0f7818900a20c9c01e9075076e459c15182c502ea024c3288005035e006415083c30eda1f6c11883692296088c129871b061e0cdc77289e508be111445884cf1e1e17ac34a8f8880971c4c00c862500b500f622d80548067004c04580030a3e347400f804b007a009c00c80330026022c00186e50ae6136411383810d0604645df404b807a009c00c80330026022c001851f1a3a1364312801f16f2089c1c080ff02ca32dc3498087054205b405b403d8066004c04580030dca147c68e84d9007a3dfc8bb887502b622040698713003e1894316805b003100f601980030a3e004c0458d1d0ae6136401f831904aa012c00c805b0c4a00f202dc381044e2de43ca816500ca066404a86a10182) (ReplayFast.packedGroup 6 0xc635280cd0e1252d2017c219003e1aac018802f011500c60a081f6805f1ce4373851b008d00b600381290282083a014c07900c249b4044401d8f2a006200bc13d03460582005c0c101250006000800b0031000625e8031007200bc045824f091611ec24480e301ba08f4105841f005a007c020801d007a1b9c025843d005201143808017004a00049644017803e022c373824f002e01ac84b8e63050e00da014c0310072038c245841f01ba08f4017808b005a007c00e8041007a012c24480290086463c9b8804902ed012e90f80928093535c2cb843d095a01a4501813106fd010e11e803100720374071802f0956122c20f802d0082007400f808b0dce082c1278ec10e02077408e818f000300041748036807b007c04581a901ee1c0437388b6803b01040168031091600e420f84ab005e11ec24480e301ba00a411e80c10b2e10cc01e80d500920a541468de10086067400e844314064dc2024c597003e066c66887011cc6528c957403d80620104016801f005e022c1278489005200f413c8287033633443738701006d00f601c803101c6122c20f80dd047a0104016802f08f612240148de1018210cc2cb801f0086067400e937102ee04c401e902306de02b478d401d803e022c3738ec10e020074399804784a63dba021c01f01161b9c2cb81af19a2140c3808f6f067e1ae439991b8808300c401c802d0916107c017847b0912038c06e8029047a021c01284d70082068c0608199003a33448cd8733038e0e4436a81db2966094c3dd4041806200e406e848b01c600b401784890052107c0438025003e022c02082850dce010c66887012a1d010e07b81530e02080c7474041814201046a180f70e0101060cf8cd10e0100d63608ea8805b00e411380d50062122c20f802f0912038c014823d058e0e0401680c1006a021c0cc80a5038e053c09e403580720e04113820b00020a52016c3810072089c06a80310916107c25580e301ba08f401a8043008200e401880dd0916107c016404385be14ec08e4041852a1b0472140358832063c22d826d05ba14040439378805f00e4017803109161a0a014c0390051000600584bd0d6e1b0401a802f003e022c6ec86e7007200c4071848b08ce01041bb80011ede255c7a440418dce02249a488751102346201ac039006200642458467044e3764000cedf00020b947b6400b847a00d4005820b0d82051a005c23d0016082a01ac4bd006200d404581c302c6009a01ac20b007200d4018824f01c608f412680a30c4a01d411e86c1095612f408f8042806b093c01a80390062038c11e82c90416093417a84ab097a1ae40278026806b00c401c80e3047a018c04e820a806300e411e80310b520104105804b00a6006403d81d7041e08d416f803503e9010601c80310b52075c0208039006208ac00c82350be608f410582d5049a068c04f4041806200e411580190be601ba018c047047a00c405d804100c63aa401c823d0d7e12ac10782a702390106023823d1c7e3a140918df0806300e4018821d008e00e4014823d0b7a1d8410782a70092010405a82d4809310640f44047897a011c36080390b7a083c15382a5043a075c0148645047a03040249115005e086c22c8341044e02dc125809f0031012625e8047047a030402483bd067d012601c8029097a011c152821d0d7216f432284f3067d011e01c823d018200a42de820f0ec2082c0248641022a0b9c361812f1bb2011c026404981820e7c024404f80f618b4021830106f6371c0d18f1a809b06fc04e40499e5238ac09181e6808f0a240eb40398072120c2438049058e00140268039027609ec2fc847f0cb2012410f84870012011c10e86710d661afc2838fb70f764f4436781ca809b00e402380e8809300e402380050b1203a201cc04703ae00140df865900721a1441e8107068500e600281bf008e08f425e820f043a0aac0b980c1007241d41f94047808e1aa400240478916358400286a901aa1bec35481d10561010e046808901964d2201fc10b2a6900e61db81c522f614ca01ac063013900c62de81d68057043c15382f6805300ac014809a80570a8400a802b0d66076a015c015006200ac014815503b617dc01a8f3700321afc721812b018100d600a8abd00d900c600a802902aa05c4080402b800e00a600a800d00520504150806c8053005422e802b0326169c014402b806200ac00680c1002a00e402484050482046c0eb86bf016100c60218038801b005422e8047002a00340248043007d0036023800d006a0054018802902fa13448b08031042a075c09f81610a5a20a474a918f01560092023c015008e012403640478062076a01fc3dd02ad00360068031002a00e406c81d6807300c40144035809a00c400a80508053005422e8028806317dc076402b802a12f411980290b4e1af414e8049008601b40b082df05a900a60eb81db0092021200ec0c10b2e02942b14015802a00c4014847709021214241802b0bfe013c7f78039042208f41058185007e094c00e8253041e022c00f86e70182165c02a8087006a158c274804680ab165c0528563072213a48ce80c305b10076014848500560074326403f8b2a1ccc2b183ad006b021c05d80c103c60b52015c4bd0053222401480151fde17fc027829d037a485c26c80310116007c01f824f0dce))) (q (ReplayFast.packedGroup 5 0x1b642928599002e0e7c05f82a10116094ca3886e51e36007c05c8082801f003ca6d4017800200141e4882b118e4254a608334801f1b642cc801b003e00140f28253003a000c00780c106be009c059400f8002000c150806d001e05b410f801101fa0624853812b054615640ff801700e2186c3c9401b8dce0794045400f8002006c0078c94803b0004001819100410036001800909c2022a003c14b007500160008003002248bc3bc8005018200c40008191003900160e28001077a1a9400387330ee2145c9178779003e0dbc001801103d64f8c02d8031069e064400281a309b63bf2003c6a5038a1d541de86a503d607c408a93e30eb241d41a782df0a6a08dc0168016800700e40018025000e00fc00687790ee6022c049856b03b202549ea8018801b000c7544007800e0014006802f00063a7a006c003001900be00183e9005e189404c402f80063a840018034804b00040038039004a08cc0328379005e03c411c813501e6469442a88d903ee010a017c025005e08cc032402f80061dac012803905a20df401c82d1005e08e4079402f800e105429382ae804b00040128335005e49b415f402f805e042c00080250072513415f4025847200fc01283a505724e44003402f80061daa012c02501e200bc003402588ae15a400180070a464d1c20a887110e621d48988849110212540208f9d08e20f7c1f5803d027e01143b58024808b000c0038039268e21c443988490ad201047ce845708e200f409f84152262125432183ef07da00bc07d805d0006009c04580090cd222643cb879d101201f41838d9e804b0004330841f0072000c084835b09c608248c7852d01be0364012818b036206ac1b48179003e077c38c86df0e2d010e835808a8083000c05e803d80be051201cc00300720184085876a8073000403f8239011a08cc04480030306149408b8871000e33d485d403783aa00a2017c5a32349008600082171f6d0076000800902e62a040fd81b48007000c01080910062000c00e807903e649b403040158b06526a001c0150286001400181410ef9000e001808b003a4c2443a88810a4a0dcc01780188007000400a801d0b3200240118f150d0653b400183730032167443a8881005f083438c401d84320072016c6bd0271007600a802d06e607cc1be802f011600248938f1500ca000c9c48f7d209a22c4121955b0c4a097400e402f800207cc1be8183005a0e841b98379216a00bc1e18064805f1d6c02c402d84320222010c1430009005610c8143000a00bc01082a100620054045803703c9005600f87390dce094c7b7802d27ca00542fd88a30936057a01bc0150059) (q (ReplayFast.packedGroup 4 0x2a41b24009802200340e18008801b0004002800700f201fc005808d08ae025c006401180020014003807900fe002c04684570116029c38e800d954e026a005c4b322ce002600380050051001e003808b03ee000400580270032003400281bb00ca002400181e5044e08a400f8c9506ee03ac0e1830f13c60df2005c1bb0006070c06040078016000c006800700320c0401380110006006418093988023000401382a1000600440608597076e54d48b3818901fa03c408780f30ab21cd400788250f6a05ea007c00103b6004c107400b80020034001819105fe383479480c901ca0de2003c00100060044150801503b6169c095800d001e002c00b800680171ce400680050006019c03b800a802f0014001806506b612cc2c782b8801f001400740158002000c00880050456089c095800f803e0ddc373800f0aea128c086835a801f0004a588334801b0dcc0008525000a003445d909529824bcc2ce8f7f066a0ed40458565235a002401181e503fa3c54a4d839f02a25032006c52525b6003ca6d8525001a104c10886d900060bfc1808019044e08ac00f86e70dd6022c095949b0b0649b4271400d80021b640018005066a5304439884920b6003400b83010032089c00f86e70dd6022c00a8082802f00040028335298221cc424905b001a) (ReplayFast.packedGroup 2 0x8003000a001c03f807900160234004809701360034030943320cd0036840800980020014003807f0006002c046803700c20224004869108ae02440e183b701165304438887321ba44c44248c7d006600ac150868b061e003c17b82430b4e03c4095849709f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37586 : (runProg 6 (evenMask 217) (s37586,get4 s37586 0) p37586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h60 h64 h76 h78 h87 h88 h91 h93 h94 h104 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s37586 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z821 76),Z4688,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1772,Z5623,Z1772,Z1772⟩,⟨Z2574,(R Z6947 u88 88),Z2574,Z2574⟩⟩,⟨⟨(R Z165 u12 12),Z3767,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1024,Z4882,Z1024,Z1024⟩,⟨(R u104 Z1980 104),Z5974,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨(R u120 Z2774 120),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z325 u23 23),Z4027,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1218,(R Z5172 u78 78),Z1218,Z1218⟩,⟨(R u107 Z2228 107),(R (R Z6292 u16 16) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2995 u124 124),Z7595,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4296,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u76 Z1453 76),Z5321,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2360 109),(R Z6686 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,(R Z4762 u78 78),Z906,Z906⟩,⟨(R u107 Z1818 107),Z5755,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3820,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z5068 u78 78),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2038,(R Z6040 u16 16),Z2038,Z2038⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z354,(R Z4138 u78 78),Z354,Z354⟩,⟨Z1315,Z5206,Z1315,Z1315⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6362,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u45 Z3113 45),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u76 Z607 76),Z4368,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u27 Z1578 27),Z5384,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z6770 u16 16) u30 30) u94 94),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3654,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,Z4791,Z934,Z934⟩,⟨(R u104 Z1864 104),Z5781,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨Z2681,(R Z7066 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z251,Z3868,Z251,Z251⟩,⟨Z1108,(R Z5094 u78 78),Z1108,Z1108⟩,⟨(R u120 (R u104 Z2091 104) 120),Z6112,(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,⟨(R u120 (R u104 Z2883 104) 120),Z7406,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨(R u104 Z394 104),Z4192,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1348,Z5242,Z1348,Z1348⟩,⟨(R u45 Z2310 45),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7734 u30 30) u94 94),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4560,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1630,Z5465,Z1630,Z1630⟩,⟨(R u113 Z2511 113),(R Z6821 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z998,Z4833,Z998,Z998⟩,⟨(R u109 Z1924 109),Z5831,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2734,(R (R Z7237 u64 64) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z289,(R Z3979 u78 78),Z289,Z289⟩,⟨(R u87 Z1187 87),(R Z5150 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2177,(R (R Z6200 u30 30) u94 94),Z2177,Z2177⟩,⟨Z2952,Z7464,Z2952,Z2952⟩⟩,⟨⟨Z477,Z4233,Z477,Z477⟩,⟨(R (R u27 Z1382 27) u59 59),Z5290,(R (R u27 Z1382 27) u59 59),(R (R u27 Z1382 27) u59 59)⟩,⟨(R u109 Z2327 109),(R (R Z6584 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3234 u59 59) u64 64),(R (R Z7787 u30 30) u94 94),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨Z751,Z4600,Z751,Z751⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5489,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2527 49),Z6899,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3551,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4708,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1778,Z5630,Z1778,Z1778⟩,⟨(R u49 Z2579 49),(R (R Z6962 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3774,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1031,Z4893,Z1031,Z1031⟩,⟨(R u104 Z1984 104),Z5986,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2778,(R (R Z7341 u16 16) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u87 Z332 87),Z4043,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5178 u78 78),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u107 Z2233 107),(R Z6304 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3037 107),(R (R Z7602 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4329,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u93 Z1505 93),Z5342,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6717,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z921,Z4768,Z921,Z921⟩,⟨Z1833,Z5761,Z1833,Z1833⟩,⟨(R u60 Z2637 60),(R (R Z7007 u30 30) u94 94),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),(R Z5075 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z2077 104),Z6052,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u87 Z2828 87),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4154 u78 78),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1322,Z5213,Z1322,Z1322⟩,⟨(R u107 Z2269 107),Z6382,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3137 109),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u76 Z612 76),Z4440,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R (R Z1596 u23 23) u29 29),Z5406,(R (R Z1596 u23 23) u29 29),(R (R Z1596 u23 23) u29 29)⟩,⟨(R u49 Z2490 49),Z6779,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z969 87),Z4798,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u104 Z1876 104),Z5795,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u49 Z2688 49),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z263,Z3876,Z263,Z263⟩,⟨Z1127,(R Z5100 u78 78),Z1127,Z1127⟩,⟨(R u104 Z2097 104),Z6132,(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨(R u49 Z2911 49),(R Z7426 u88 88),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4196,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1355 u94 94),Z5269,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2314 109),(R (R Z6498 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3196,(R (R (R Z7740 u30 30) u64 64) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4569,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5471,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z6839 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1002,Z4860,Z1002,Z1002⟩,⟨Z1953,Z5846,Z1953,Z1953⟩,⟨(R Z2756 u56 56),(R (R Z7263 u30 30) u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z296,Z3992,Z296,Z296⟩,⟨(R u87 Z1191 87),(R Z5156 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2202,(R Z6236 u16 16),Z2202,Z2202⟩,⟨(R u60 Z2960 60),(R Z7502 u88 88),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z483 u12 12),Z4245,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1413,Z5296,Z1413,Z1413⟩,⟨(R u45 Z2331 45),(R (R Z6592 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3258,(R (R Z7792 u30 30) u94 94),Z3258,Z3258⟩⟩,⟨⟨Z772,Z4624,Z772,Z772⟩,⟨Z1731,Z5497,Z1731,Z1731⟩,⟨(R u49 Z2531 49),(R Z6917 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4732,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,Z5638,Z1782,Z1782⟩,⟨(R u113 Z2602 113),(R Z6977 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3799,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1038 u88 88),(R Z5057 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1994,Z6010,Z1994,Z1994⟩,⟨Z2787,(R (R (R Z7353 u16 16) u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z341,Z4048,Z341,Z341⟩,⟨(R Z1279 u29 29),(R Z5186 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2237 107),Z6318,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u60 Z3072 60),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u76 Z592 76),Z4340,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u93 Z1510 93),Z5351,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6730 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,Z4776,Z926,Z926⟩,⟨Z1847,Z5767,Z1847,Z1847⟩,⟨(R u120 Z2660 120),(R Z7030 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z231 65),Z3858,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1095,(R Z5081 u78 78),Z1095,Z1095⟩,⟨(R u120 (R u104 Z2081 104) 120),(R (R Z6066 u30 30) u94 94),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨(R u120 Z2868 120),(R Z7381 u16 16),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z380,(R Z4166 u78 78),Z380,Z380⟩,⟨(R Z1333 u30 30),Z5217,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z6416 u30 30) u94 94),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u109 Z3145 109),(R Z7678 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u76 Z616 76),Z4461,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u87 Z1606 87),Z5417,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2499 49),Z6788,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3392⟩⟩,⟨⟨⟨Z87,Z3682,Z87,Z87⟩,⟨Z990,Z4808,Z990,Z990⟩,⟨(R u104 Z1882 104),Z5809,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u113 Z2708 113),(R (R Z7141 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z270,Z3880,Z270,Z270⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5119 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6152,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),(R (R Z7444 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4216,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1361 27),Z5275,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2319 109),Z6552,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3206 u94 94),(R Z7753 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4582,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1661,Z5476,Z1661,Z1661⟩,⟨(R u113 Z2519 113),(R (R Z6849 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1006,Z4866,Z1006,Z1006⟩,⟨(R Z1967 u40 40),Z5862,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u120 Z2763 120),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z300,Z4011,Z300,Z300⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5160 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2206,(R (R Z6248 u16 16) u88 88),Z2206,Z2206⟩,⟨Z2979,Z7526,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z489 76),Z4250,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u27 Z1418 27),Z5302,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2335 45),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3263,(R Z7802 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z776,Z4644,Z776,Z776⟩,⟨Z1745,Z5508,Z1745,Z1745⟩,⟨(R u113 Z2551 113),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,(R Z4755 u78 78),Z883,Z883⟩,⟨(R u43 Z1793 43),Z5646,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2612 113),(R (R Z6992 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z186,Z3813,Z186,Z186⟩,⟨(R (R Z1063 u23 23) u29 29),(R Z5064 u78 78),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R Z2020 u40 40),(R Z6028 u64 64),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7360 u16 16),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4126 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1304 u91 91),Z5198,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2241 107),(R Z6346 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R Z7647 u88 88),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u76 Z602 76),Z4352,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R u93 Z1516 93) u94 94),Z5376,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨Z2435,(R Z6763 u64 64),Z2435,Z2435⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z930,Z4783,Z930,Z930⟩,⟨(R Z1858 u40 40),Z5773,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u120 Z2667 120),(R Z7036 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3862,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1101,(R Z5087 u78 78),Z1101,Z1101⟩,⟨(R u120 (R u104 Z2087 104) 120),Z6092,(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨(R u120 (R u104 Z2874 104) 120),(R (R Z7397 u16 16) u64 64),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4182 u78 78),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1341,Z5238,Z1341,Z1341⟩,⟨(R u45 Z2306 45),(R Z6456 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,(R (R Z7701 u30 30) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u45 Z625 45),Z4468,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5438,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u113 Z2507 113),Z6801,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z994,Z4829,Z994,Z994⟩,⟨(R u45 Z1898 45),Z5823,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2719 113),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z276,Z3884,Z276,Z276⟩,⟨(R Z1146 u94 94),(R Z5125 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2155,Z6178,Z2155,Z2155⟩,⟨Z2946,(R (R Z7456 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z455,Z4229,Z455,Z455⟩,⟨(R u27 Z1366 27),Z5283,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u109 Z2323 109),(R (R Z6572 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3210 u94 94),(R (R Z7777 u30 30) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z747 u16 16),Z4587,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1675 u88 88) u94 94),Z5482,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u49 Z2523 49),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3465⟩⟩,⟨⟨⟨Z154,Z3762,Z154,Z154⟩,⟨Z1017,Z4874,Z1017,Z1017⟩,⟨(R u104 Z1972 104),Z5962,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2770,(R (R (R Z7311 u16 16) u30 30) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z309,Z4020,Z309,Z309⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5166 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2223 43),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2991,(R (R Z7536 u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z501 76),Z4284,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u60 Z1428 60),Z5314,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2339 45),Z6646,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u120 Z3298 120)⟩,⟨⟨Z811,Z4656,Z811,Z811⟩,⟨Z1755,Z5611,Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z822 76),Z4692,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1774,Z5624,Z1774,Z1774⟩,⟨Z2575,(R (R Z6950 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u76 Z172 76),Z3769,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1025,Z4883,Z1025,Z1025⟩,⟨(R u104 Z1981 104),Z5976,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u120 Z2775 120),(R Z7327 u16 16),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z328,Z4028,Z328,Z328⟩,⟨(R Z1222 u23 23),(R Z5173 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2229 107),Z6294,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2996 u124 124),(R (R Z7598 u30 30) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4307,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u76 Z1456 76),Z5322,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2361 109),Z6694,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,(R Z4763 u78 78),Z907,Z907⟩,⟨(R u107 Z1819 107),Z5756,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,(R (R Z7004 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z200 1),Z3821,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1071 87),(R Z5071 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2041,Z6044,Z2041,Z2041⟩,⟨(R u120 Z2821 120),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z356,(R Z4140 u78 78),Z356,Z356⟩,⟨Z1316,Z5207,Z1316,Z1316⟩,⟨(R u43 Z2247 43),Z6364,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3117 45),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u76 Z608 76),Z4430,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u27 Z1579 27),Z5391,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u104 Z2476 104),(R Z6774 u16 16),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,Z4793,Z936,Z936⟩,⟨(R u104 Z1869 104),Z5782,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u49 Z2682 49),(R (R Z7067 u16 16) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z258,Z3873,Z258,Z258⟩,⟨Z1111,(R Z5095 u78 78),Z1111,Z1111⟩,⟨(R u120 (R u104 Z2092 104) 120),Z6116,(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7414 u30 30) u94 94),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u104 Z397 104),Z4193,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1349,Z5245,Z1349,Z1349⟩,⟨(R u45 Z2311 45),(R Z6476 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7736 u30 30) u94 94),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4564,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5466,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6824 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z999,Z4836,Z999,Z999⟩,⟨(R u109 Z1925 109),Z5837,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2743,(R (R Z7239 u30 30) u94 94),Z2743,Z2743⟩⟩,⟨⟨Z292,(R Z3980 u78 78),Z292,Z292⟩,⟨(R u87 Z1188 87),(R Z5151 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2178,Z6202,Z2178,Z2178⟩,⟨(R u60 Z2957 60),(R Z7485 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z478,Z4234,Z478,Z478⟩,⟨(R (R u27 Z1383 27) u59 59),Z5291,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u109 Z2328 109),(R (R Z6586 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3236 u59 59) u64 64),(R (R Z7788 u30 30) u94 94),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨Z752,Z4604,Z752,Z752⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5492,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6900 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4729,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1779,Z5631,Z1779,Z1779⟩,⟨(R u49 Z2587 49),(R Z6972 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z177,Z3793,Z177,Z177⟩,⟨Z1035,Z4896,Z1035,Z1035⟩,⟨(R u104 Z1985 104),Z5992,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2779,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u87 Z334 87),Z4044,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5181 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u107 Z2234 107),Z6312,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3042 107),(R (R Z7603 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4330,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u93 Z1506 93),Z5346,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6719 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,Z4769,Z922,Z922⟩,⟨Z1837,Z5762,Z1837,Z1837⟩,⟨(R u60 Z2642 60),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u65 Z225 65),Z3833,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z5078 u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u120 (R u104 Z2078 104) 120),(R Z6056 u88 88),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨(R u87 Z2831 87),(R Z7378 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4156 u78 78),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1323,Z5214,Z1323,Z1323⟩,⟨(R u107 Z2270 107),Z6384,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3139 109),(R Z7663 u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u76 Z613 76),Z4444,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5407,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u49 Z2491 49),(R Z6781 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z981 87),Z4800,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1879,Z5802,Z1879,Z1879⟩,⟨(R u49 Z2692 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z267,Z3877,Z267,Z267⟩,⟨Z1128,(R Z5101 u78 78),Z1128,Z1128⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6134 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2916 u59 59),(R Z7429 u88 88),(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R u1 Z411 1),Z4204,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1356 u94 94),Z5270,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2315 109),(R (R Z6534 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3198,(R Z7747 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4570,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5472,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),Z6843,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1003,Z4861,Z1003,Z1003⟩,⟨Z1962,Z5852,Z1962,Z1962⟩,⟨(R Z2757 u56 56),(R (R (R Z7264 u30 30) u64 64) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z297 u78 78),Z4000,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1192 87),(R Z5157 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2203,(R Z6240 u16 16),Z2203,Z2203⟩,⟨(R u60 Z2962 60),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z484,Z4246,Z484,Z484⟩,⟨(R u27 Z1414 27),Z5297,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2332 45),(R (R Z6594 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3260,(R (R (R Z7793 u30 30) u64 64) u94 94),Z3260,Z3260⟩⟩,⟨⟨Z773,Z4626,Z773,Z773⟩,⟨Z1742,Z5498,Z1742,Z1742⟩,⟨(R u49 Z2532 49),(R Z6919 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3561,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4751 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,Z5641,Z1784,Z1784⟩,⟨(R u113 Z2603 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3800,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1040 u88 88),(R Z5058 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1996,Z6014,Z1996,Z1996⟩,⟨Z2801,(R Z7354 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u87 Z342 87),(R Z4121 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u93 Z1286 93),(R Z5192 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2238 107),Z6330,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R (R Z7643 u30 30) u88 88) u94 94),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4344,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R u93 Z1513 93) u94 94),Z5373,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z927,Z4778,Z927,Z927⟩,⟨Z1851,Z5768,Z1851,Z1851⟩,⟨(R u120 Z2661 120),Z7032,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1096,(R Z5082 u78 78),Z1096,Z1096⟩,⟨(R u120 (R u104 Z2083 104) 120),(R (R Z6068 u30 30) u94 94),(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (R Z7382 u16 16) u64 64),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z381,(R Z4168 u78 78),Z381,Z381⟩,⟨Z1335,Z5220,Z1335,Z1335⟩,⟨(R u45 Z2299 45),Z6424,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7679 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z617 76),Z4463,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u87 Z1607 87),Z5433,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2502 49),(R Z6794 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3393⟩⟩,⟨⟨⟨Z88,Z3683,Z88,Z88⟩,⟨Z991,Z4811,Z991,Z991⟩,⟨Z1887,Z5810,Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R (R Z7143 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z271,Z3881,Z271,Z271⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5120 u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6162,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),Z7448,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4220,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1362 27),Z5276,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2320 109),Z6554,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3207 u94 94),(R Z7762 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4584,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1670,Z5479,Z1670,Z1670⟩,⟨(R u113 Z2520 113),(R (R Z6851 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3462⟩⟩,⟨⟨⟨Z139,Z3759,Z139,Z139⟩,⟨Z1007,Z4867,Z1007,Z1007⟩,⟨Z1968,Z5868,Z1968,Z1968⟩,⟨(R u120 Z2764 120),(R Z7302 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z304,Z4012,Z304,Z304⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5163 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u43 Z2212 43),(R Z6256 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2982,(R (R Z7532 u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨Z495,Z4252,Z495,Z495⟩,⟨(R u60 (R u27 Z1420 27) 60),Z5305,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u45 Z2336 45),(R (R (R Z6599 u30 30) u64 64) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u76 Z808 76),Z4646,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1746,Z5608,Z1746,Z1746⟩,⟨(R u113 Z2552 113),(R Z6925 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z894,(R Z4758 u78 78),Z894,Z894⟩,⟨(R u43 Z1801 43),Z5652,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2613 113),Z6998,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3816,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z5065 u78 78),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R Z2021 u40 40),Z6032,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u120 Z2815 120),(R (R Z7361 u16 16) u64 64),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4128 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1307,Z5200,Z1307,Z1307⟩,⟨Z2242,(R Z6348 u64 64),Z2242,Z2242⟩,⟨Z3105,(R (R Z7651 u64 64) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z603 76),Z4362,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R (R u93 Z1517 93) u94 94),Z5377,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6764 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z931,Z4784,Z931,Z931⟩,⟨(R Z1859 u40 40),Z5774,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2670,(R Z7053 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z244,Z3863,Z244,Z244⟩,⟨Z1102,(R Z5089 u78 78),Z1102,Z1102⟩,⟨(R u104 Z2088 104),Z6096,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R u120 Z2877 120),(R Z7399 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u104 Z388 104),(R Z4184 u78 78),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1342,Z5239,Z1342,Z1342⟩,⟨(R u45 Z2307 45),(R (R (R Z6457 u30 30) u88 88) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3179 u64 64),(R (R Z7703 u30 30) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 Z627 45),Z4554,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 Z1614 93),Z5441,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2508 113),(R (R Z6809 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z995,Z4830,Z995,Z995⟩,⟨(R u45 Z1899 45),Z5826,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2720 113),(R (R Z7193 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z277,Z3885,Z277,Z277⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5126 u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2173,Z6184,Z2173,Z2173⟩,⟨(R u60 Z2947 60),(R (R Z7457 u30 30) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z459,Z4230,Z459,Z459⟩,⟨(R u27 Z1371 27),Z5284,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2324 109),(R (R Z6574 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,(R (R Z7778 u30 30) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z748 u16 16),Z4588,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1676 u88 88),Z5483,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u49 Z2524 49),Z6867,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3467⟩⟩,⟨⟨⟨Z160,Z3763,Z160,Z160⟩,⟨Z1018,Z4875,Z1018,Z1018⟩,⟨(R u104 Z1973 104),Z5964,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u120 Z2771 120),(R Z7313 u16 16),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z318,Z4024,Z318,Z318⟩,⟨Z1212,(R Z5167 u78 78),Z1212,Z1212⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z6264 u16 16),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨Z2992,(R (R (R Z7538 u30 30) u64 64) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z505,Z4288,Z505,Z505⟩,⟨(R u60 Z1431 60),Z5317,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2356 109),(R Z6650 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u120 Z3299 120)⟩,⟨⟨Z812,Z4668,Z812,Z812⟩,⟨Z1756,Z5612,Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R (R Z6937 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z823,Z4704,Z823,Z823⟩,⟨Z1775,Z5626,Z1775,Z1775⟩,⟨(R u49 Z2576 49),Z6954,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z173,Z3771,Z173,Z173⟩,⟨Z1029,Z4889,Z1029,Z1029⟩,⟨(R u104 Z1982 104),Z5980,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u120 Z2776 120),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u87 Z329 87),Z4031,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5176 u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u107 Z2230 107),Z6296,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2997,(R (R Z7600 u30 30) u94 94),Z2997,Z2997⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4312,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5325,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2363 109),Z6696,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,(R Z4766 u78 78),Z908,Z908⟩,⟨(R u107 Z1828 107),Z5759,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,(R (R Z7005 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1072 87),(R Z5072 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2048,Z6046,Z2048,Z2048⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z359,(R Z4150 u78 78),Z359,Z359⟩,⟨Z1317,Z5209,Z1317,Z1317⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6366 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u45 Z3119 45),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u76 Z610 76),Z4432,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1582,Z5392,Z1582,Z1582⟩,⟨(R u104 Z2481 104),(R Z6777 u16 16),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3660,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z959 u23 23),Z4794,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u104 Z1870 104),Z5788,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u49 Z2686 49),(R Z7094 u64 64),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z261,Z3874,Z261,Z261⟩,⟨Z1114,(R Z5096 u78 78),Z1114,Z1114⟩,⟨(R u120 (R u104 Z2094 104) 120),(R Z6124 u88 88),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,⟨Z2893,(R Z7424 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z400 u88 88),Z4194,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1353,Z5246,Z1353,Z1353⟩,⟨(R u45 Z2312 45),(R Z6484 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3185,(R (R Z7737 u30 30) u94 94),Z3185,Z3185⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4566,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5467,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6825 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1000,Z4837,Z1000,Z1000⟩,⟨Z1939,Z5842,Z1939,Z1939⟩,⟨Z2754,(R (R Z7248 u30 30) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R Z294 u78 78),Z3983,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1189 87),(R Z5152 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2200,Z6216,Z2200,Z2200⟩,⟨(R u60 Z2958 60),(R Z7488 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z480 u12 12),Z4235,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R u27 Z1384 27) u59 59),Z5292,(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨Z2329,(R (R Z6588 u30 30) u94 94),Z2329,Z2329⟩,⟨Z3238,(R (R (R Z7790 u30 30) u64 64) u94 94),Z3238,Z3238⟩⟩,⟨⟨Z753,Z4616,Z753,Z753⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5493,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z6908 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3555,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4730,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,Z5636,Z1780,Z1780⟩,⟨(R u49 Z2588 49),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3794,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1036 u88 88),Z4897,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1988,(R (R Z5994 u30 30) u94 94),Z1988,Z1988⟩,⟨Z2780,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2780,Z2780⟩⟩,⟨⟨(R u87 Z336 87),Z4046,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1227 u56 56),(R Z5182 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2235 107),(R (R Z6314 u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R (R Z7604 u30 30) u64 64) u94 94),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4331,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1507 93),Z5347,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6722 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z923,Z4771,Z923,Z923⟩,⟨Z1840,Z5763,Z1840,Z1840⟩,⟨(R u60 Z2648 60),Z7012,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3835,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z5079 u78 78),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u104 Z2079 104),Z6058,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u87 Z2833 87),(R Z7379 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4160 u78 78),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1327,Z5215,Z1327,Z1327⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6404 u88 88),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7668 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z614 76),Z4448,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u93 Z1601 93),Z5410,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2492 49),Z6783,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3679,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z986 u91 91),Z4803,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u104 Z1880 104),Z5805,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u49 Z2693 49),(R (R Z7128 u30 30) u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z268,Z3878,Z268,Z268⟩,⟨Z1131,(R Z5117 u78 78),Z1131,Z1131⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z6136 u30 30) u94 94),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u113 Z2921 113),(R (R Z7433 u64 64) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4213,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1358 u94 94),Z5271,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2316 109),(R (R Z6536 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3201,Z7750,Z3201,Z3201⟩⟩,⟨⟨(R Z693 u16 16),Z4571,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1657,Z5473,Z1657,Z1657⟩,⟨(R u113 Z2517 113),(R Z6847 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1004,Z4862,Z1004,Z1004⟩,⟨(R Z1964 u40 40),Z5855,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z2760 u56 56),(R Z7294 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4009,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1193 87),(R Z5158 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2204,(R Z6244 u16 16),Z2204,Z2204⟩,⟨Z2965,(R Z7507 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z485 u12 12),Z4247,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u27 Z1415 27),Z5298,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 Z2333 45),(R (R Z6596 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3261,(R (R (R Z7795 u30 30) u64 64) u94 94),Z3261,Z3261⟩⟩,⟨⟨Z774,Z4628,Z774,Z774⟩,⟨Z1743,Z5501,Z1743,Z1743⟩,⟨(R u113 Z2549 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4752 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),Z5642,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),(R (R Z6983 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3810,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1041 u88 88),(R Z5060 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2017 u40 40),Z6016,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2804,(R Z7355 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R u87 Z343 87),(R Z4122 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u93 Z1287 93),Z5193,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2239 107),Z6332,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R Z7644 u88 88),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u76 Z597 76),Z4348,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R u93 Z1514 93) u94 94),Z5374,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6739 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z928,Z4779,Z928,Z928⟩,⟨Z1852,Z5769,Z1852,Z1852⟩,⟨Z2664,(R Z7033 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1098,(R Z5083 u78 78),Z1098,Z1098⟩,⟨(R u120 (R u104 Z2085 104) 120),Z6076,(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,⟨(R u120 Z2871 120),(R Z7388 u16 16),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4170 u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1336,Z5221,Z1336,Z1336⟩,⟨(R u45 Z2300 45),Z6440,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7687 u64 64) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z618,Z4464,Z618,Z618⟩,⟨Z1608,Z5434,Z1608,Z1608⟩,⟨(R u49 Z2505 49),Z6796,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z992,Z4812,Z992,Z992⟩,⟨Z1890,Z5816,Z1890,Z1890⟩,⟨(R u113 Z2714 113),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z272,Z3882,Z272,Z272⟩,⟨(R Z1144 u88 88),(R Z5121 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6168 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R (R Z7453 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4224,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1363 27),Z5279,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u109 Z2321 109),Z6558,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3208 u94 94),(R (R Z7772 u30 30) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z724,Z4585,Z724,Z724⟩,⟨(R (R Z1672 u88 88) u94 94),Z5480,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u113 Z2521 113),(R (R Z6852 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3463⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨Z1008,Z4870,Z1008,Z1008⟩,⟨(R Z1969 u40 40),Z5956,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2768,(R (R Z7306 u16 16) u64 64),Z2768,Z2768⟩⟩,⟨⟨Z305,Z4016,Z305,Z305⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5164 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u43 Z2214 43),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2989,(R (R Z7534 u30 30) u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z499 76),Z4274,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u60 (R u27 Z1422 27) 60),Z5306,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u45 Z2337 45),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3293⟩,⟨⟨(R u76 Z809 76),Z4648,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1749,Z5609,Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R Z6927 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3578,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z904,(R Z4759 u78 78),Z904,Z904⟩,⟨(R u43 Z1802 43),Z5753,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2614 113),(R Z7000 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z190,Z3817,Z190,Z190⟩,⟨(R Z1065 u23 23),(R Z5066 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2022,Z6036,Z2022,Z2022⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z348,(R Z4130 u78 78),Z348,Z348⟩,⟨Z1309,Z5202,Z1309,Z1309⟩,⟨(R u43 Z2243 43),Z6352,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3108 45),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u76 Z604 76),Z4364,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u93 Z1518 93),Z5380,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6765 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3652,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,Z4786,Z932,Z932⟩,⟨(R Z1862 u40 40),Z5777,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u120 Z2673 120),(R (R Z7056 u16 16) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨Z1105,(R Z5092 u78 78),Z1105,Z1105⟩,⟨(R u120 (R u104 Z2089 104) 120),(R Z6108 u16 16),(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,⟨(R u120 (R u104 Z2878 104) 120),Z7401,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z390,(R Z4186 u78 78),Z390,Z390⟩,⟨Z1343,Z5240,Z1343,Z1343⟩,⟨(R u45 Z2308 45),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7704 u30 30) u64 64) u94 94),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z631 45),Z4556,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u87 Z1618 87),Z5442,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2509 113),(R Z6819 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3712,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z996,Z4831,Z996,Z996⟩,⟨(R u45 Z1904 45),Z5827,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2726 113),(R (R Z7218 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z283,Z3886,Z283,Z283⟩,⟨(R u87 Z1185 87),(R Z5148 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2175,Z6194,Z2175,Z2175⟩,⟨(R u60 Z2949 60),(R (R Z7459 u30 30) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z466,Z4231,Z466,Z466⟩,⟨(R u27 Z1374 27),Z5286,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u109 Z2325 109),(R (R Z6576 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3226,(R (R Z7779 u30 30) u94 94),Z3226,Z3226⟩⟩,⟨⟨(R Z749 u16 16),Z4592,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1677 u88 88) u94 94),Z5486,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u49 Z2525 49),(R Z6885 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3488⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3764,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1019,Z4878,Z1019,Z1019⟩,⟨Z1975,(R Z5968 u16 16),Z1975,Z1975⟩,⟨(R u120 Z2772 120),(R Z7315 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z321 u23 23),Z4025,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1213,(R Z5170 u78 78),Z1213,Z1213⟩,⟨(R u107 Z2226 107),(R Z6276 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2993 u124 124),(R (R (R Z7569 u30 30) u88 88) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4291,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1450,Z5319,Z1450,Z1450⟩,⟨(R u109 Z2357 109),Z6676,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3300⟩,⟨⟨Z813,Z4672,Z813,Z813⟩,⟨Z1768,Z5615,Z1768,Z1768⟩,⟨(R u113 Z2557 113),Z6938,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3550,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z827 u78 78),Z4706,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1776,Z5627,Z1776,Z1776⟩,⟨(R u49 Z2578 49),(R Z6958 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3773,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1030,Z4892,Z1030,Z1030⟩,⟨(R u104 Z1983 104),(R Z5984 u88 88),(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2777,(R (R Z7338 u16 16) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z331,Z4032,Z331,Z331⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5177 u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u107 Z2232 107),Z6300,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2998 u124 124),(R (R Z7601 u30 30) u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4320,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u93 Z1503 93),Z5326,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R Z2381 u78 78),(R Z6715 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R Z3313 u124 124)⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨Z920,(R Z4767 u78 78),Z920,Z920⟩,⟨(R u107 Z1830 107),Z5760,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u60 Z2636 60),(R (R Z7006 u30 30) u94 94),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u1 Z207 1),Z3825,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1076 93),(R Z5073 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z2076 104),Z6048,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z365,(R Z4152 u78 78),Z365,Z365⟩,⟨Z1321,Z5212,Z1321,Z1321⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z6368 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u109 Z3134 109),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u76 Z611 76),Z4436,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u27 Z1591 27),Z5396,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2484,(R (R Z6778 u16 16) u64 64),Z2484,Z2484⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z968 87),Z4797,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u104 Z1875 104),Z5794,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u49 Z2687 49),(R (R Z7098 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z262,Z3875,Z262,Z262⟩,⟨(R Z1121 u30 30),(R Z5097 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u120 (R u104 Z2095 104) 120),Z6130,(R u120 (R u104 Z2095 104) 120),(R u120 (R u104 Z2095 104) 120)⟩,⟨(R u49 Z2902 49),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z406,Z4195,Z406,Z406⟩,⟨(R Z1354 u94 94),Z5268,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2313 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3195,(R (R Z7739 u30 30) u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4568,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5468,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1001,Z4859,Z1001,Z1001⟩,⟨Z1943,Z5845,Z1943,Z1943⟩,⟨(R Z2755 u56 56),(R (R Z7261 u30 30) u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z295 u78 78),Z3986,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1190 87),(R Z5155 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2201,Z6220,Z2201,Z2201⟩,⟨(R u60 Z2959 60),(R (R Z7492 u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z481 u12 12),Z4236,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R u27 Z1385 27) u59 59),Z5293,(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u45 Z2330 45),(R (R Z6590 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3242,(R (R Z7791 u30 30) u94 94),Z3242,Z3242⟩⟩,⟨⟨Z758,Z4620,Z758,Z758⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5494,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6916 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3557,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4731,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1781,Z5637,Z1781,Z1781⟩,⟨(R u49 Z2591 49),(R Z6974 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z179,Z3795,Z179,Z179⟩,⟨(R Z1037 u88 88),Z4903,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1989,(R (R Z5996 u30 30) u94 94),Z1989,Z1989⟩,⟨Z2785,(R Z7351 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u87 Z340 87),Z4047,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1254,(R Z5185 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2236 107),(R (R Z6316 u30 30) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u60 Z3067 60),(R Z7632 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u107 Z556 107),Z4332,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1509 93),Z5350,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6726,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,Z4774,Z924,Z924⟩,⟨Z1841,Z5766,Z1841,Z1841⟩,⟨(R Z2651 u56 56),(R Z7021 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1084 87),(R Z5080 u78 78),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u104 Z2080 104),Z6062,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u120 Z2867 120),(R Z7380 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4164 u78 78),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1330 u30 30),Z5216,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z6414 u30 30) u94 94),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u109 Z3143 109),(R Z7669 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u76 Z615 76),Z4452,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1602 93),Z5411,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2495 49),(R (R Z6784 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,Z4804,Z989,Z989⟩,⟨(R u104 Z1881 104),Z5806,(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R u49 Z2694 49),(R Z7136 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z269,Z3879,Z269,Z269⟩,⟨Z1140,(R Z5118 u78 78),Z1140,Z1140⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6140,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2924 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4214,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1359 u94 94),Z5272,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2317 109),Z6550,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3205,Z7751,Z3205,Z3205⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4572,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1658,Z5475,Z1658,Z1658⟩,⟨(R u113 Z2518 113),(R (R Z6848 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1005,Z4863,Z1005,Z1005⟩,⟨(R Z1965 u40 40),Z5856,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u120 Z2762 120),(R (R Z7295 u16 16) u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4010,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1194 87),(R Z5159 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2205,(R (R Z6246 u16 16) u88 88),Z2205,Z2205⟩,⟨Z2978,(R (R Z7522 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z488 76),Z4248,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u60 (R u27 Z1417 27) 60),Z5301,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u45 Z2334 45),(R (R (R Z6597 u30 30) u64 64) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3262,(R (R (R Z7796 u30 30) u64 64) u94 94),Z3262,Z3262⟩⟩,⟨⟨Z775,Z4632,Z775,Z775⟩,⟨Z1744,Z5502,Z1744,Z1744⟩,⟨(R u113 Z2550 113),(R Z6922 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4753 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1792 43),Z5645,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2605 113),(R Z6991 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3811,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1042,(R Z5063 u78 78),Z1042,Z1042⟩,⟨(R Z2018 u40 40),Z6024,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7357 u16 16),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z344,(R Z4124 u78 78),Z344,Z344⟩,⟨(R u93 Z1299 93),Z5195,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2240 107),Z6340,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R Z7645 u88 88),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u76 Z599 76),Z4350,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R u93 Z1515 93) u94 94),Z5375,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6747 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z929,Z4782,Z929,Z929⟩,⟨Z1853,Z5772,Z1853,Z1853⟩,⟨(R u120 Z2666 120),(R Z7035 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1099,(R Z5086 u78 78),Z1099,Z1099⟩,⟨(R u104 Z2086 104),Z6084,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R u120 (R u104 Z2872 104) 120),(R (R Z7391 u16 16) u64 64),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z384,(R Z4172 u78 78),Z384,Z384⟩,⟨Z1337,Z5237,Z1337,Z1337⟩,⟨(R u45 Z2301 45),Z6444,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7688 u30 30) u94 94),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 Z622 45),Z4466,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5437,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u113 Z2506 113),(R (R Z6797 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z993,Z4828,Z993,Z993⟩,⟨(R u45 Z1892 45),Z5821,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),(R Z7172 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z273,Z3883,Z273,Z273⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5122 u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6174,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R (R Z7454 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z449 65),Z4228,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u27 Z1365 27),Z5280,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2322 109),(R (R Z6570 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3209 u94 94),(R (R (R Z7775 u30 30) u64 64) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z746 u16 16),Z4586,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5481,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨Z2522,(R (R Z6853 u30 30) u94 94),Z2522,Z2522⟩,Z3464⟩⟩,⟨⟨⟨Z148,Z3761,Z148,Z148⟩,⟨Z1009,Z4871,Z1009,Z1009⟩,⟨(R u104 Z1970 104),Z5960,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2769,(R (R Z7308 u16 16) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z307,Z4019,Z307,Z307⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5165 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u43 Z2218 43),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2990,(R (R Z7535 u30 30) u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z500 76),Z4280,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u60 Z1426 60),Z5312,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2338 45),Z6640,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3294⟩,⟨⟨(R u76 Z810 76),Z4652,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1754,Z5610,Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R Z6930 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3609,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z905,(R Z4760 u78 78),Z905,Z905⟩,⟨Z1807,Z5754,Z1807,Z1807⟩,⟨(R u113 Z2616 113),(R (R Z7001 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z194,Z3818,Z194,Z194⟩,⟨(R Z1067 u29 29),(R Z5067 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u104 Z2032 104),(R Z6038 u16 16),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u120 Z2818 120),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z353,(R Z4132 u78 78),Z353,Z353⟩,⟨Z1311,Z5203,Z1311,Z1311⟩,⟨(R u43 Z2244 43),(R Z6356 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3111 45),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u76 Z605 76),Z4366,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1572,Z5381,Z1572,Z1572⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6767 u16 16) u88 88),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3653,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z933,Z4789,Z933,Z933⟩,⟨(R Z1863 u40 40),Z5778,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z2678 u124 124),(R (R (R Z7059 u16 16) u30 30) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z249,Z3866,Z249,Z249⟩,⟨Z1107,(R Z5093 u78 78),Z1107,Z1107⟩,⟨(R u104 Z2090 104),Z6110,(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨(R u120 (R u104 Z2880 104) 120),(R (R Z7402 u30 30) u94 94),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4188 u78 78),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1347,Z5241,Z1347,Z1347⟩,⟨(R u45 Z2309 45),(R (R (R Z6459 u30 30) u88 88) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7733 u30 30) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z633 45),Z4558,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1625,Z5464,Z1625,Z1625⟩,⟨(R u113 Z2510 113),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3713,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z997,Z4832,Z997,Z997⟩,⟨(R u45 Z1905 45),Z5830,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2731,(R (R (R Z7229 u30 30) u88 88) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z285,Z3970,Z285,Z285⟩,⟨(R u87 Z1186 87),(R Z5149 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2176,(R (R Z6198 u30 30) u94 94),Z2176,Z2176⟩,⟨(R u60 Z2950 60),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z476,Z4232,Z476,Z476⟩,⟨(R u27 Z1377 27),Z5287,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u109 Z2326 109),(R (R Z6582 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R (R Z7781 u30 30) u64 64) u94 94),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨Z750,Z4596,Z750,Z750⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5487,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z6892 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3489⟩⟩,⟨⟨⟨Z164,Z3765,Z164,Z164⟩,⟨Z1023,Z4881,Z1023,Z1023⟩,⟨Z1979,Z5972,Z1979,Z1979⟩,⟨(R u120 Z2773 120),(R (R Z7320 u16 16) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z323 u23 23),Z4026,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1215,(R Z5171 u78 78),Z1215,Z1215⟩,⟨(R u107 Z2227 107),(R Z6285 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2994 u124 124),(R (R Z7588 u30 30) u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z512,Z4292,Z512,Z512⟩,⟨(R u76 Z1451 76),Z5320,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2358 109),Z6684,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u120 Z3304 120)⟩,⟨⟨(R u76 Z820 76),Z4676,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1771,Z5616,Z1771,Z1771⟩,⟨(R u113 Z2558 113),(R Z6945 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37586 ok37586)
