import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s29777 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885450816) (lf 57349) (lf 57349)) (node (lf 1053936882281627786) (lf 1008905279020367900) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535523123217) (lf 936836692953399310) (lf 44535523123217) (lf 44535523123217)) (lf 7584194641)) (node (node (lf 900812294115631238) (lf 1135014321366990912) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 64324987412517) (lf 8855364989270316662824) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023623) (lf 828753601639153702) (lf 2023623) (lf 2023623)) (lf 136905641238713)) (node (node (lf 720655664502898824) (lf 7600923328666862616592) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35738221977645) (lf 1044957718224109576) (lf 35738221977645) (lf 35738221977645)) (node (lf 1826975) (lf 11006738468) (lf 1826975) (lf 1826975)) (lf 3440927)) (node (node (lf 123156108132496) (lf 116560312827956) (lf 123156108132496) (lf 123156108132496)) (node (lf 8486430125394151096454) (lf 828750301493657608) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487820840) (lf 1071971067906326608) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3342691))) (node (node (node (lf 7158066364012550996100) (lf 16913031292) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119165653132) (lf 1135023662652096540) (lf 95119165653132) (lf 95119165653132)) (node (lf 132505178595473) (lf 107761669537806) (lf 132505178595473) (lf 132505178595473)) (lf 66528306159701)) (node (node (lf 95117487743115) (lf 1135039060579942512) (lf 95117487743115) (lf 95117487743115)) (node (lf 99517816152213) (lf 7379562419573154644020) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885001) (lf 11946688562) (lf 16711885001) (lf 16711885001)) (lf 2072827)) (node (node (lf 117110136283269) (lf 11274616860) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592287) (lf 122605076840462) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 93465736609834) (lf 1892581) (lf 1892581)) (lf 3424567)) (node (node (lf 99517145063557) (lf 123158724870216) (lf 99517145063557) (lf 99517145063557)) (node (lf 7969930299079227113608) (lf 9127297032) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132506789159081) (lf 3408249))) (node (node (node (lf 13221666949) (lf 136352529055772) (lf 13221666949) (lf 13221666949)) (node (lf 2886000655) (lf 7600869293167915466782) (lf 2886000655) (lf 2886000655)) (node (lf 1744981) (lf 738671706776043540) (lf 1744981) (lf 1744981)) (lf 136905641205973)) (node (node (lf 113809185431691) (lf 756683904920027152) (lf 113809185431691) (lf 113809185431691)) (node (lf 11437512781245633052694) (lf 9150666023434607001652) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1827019) (lf 1098986071956291652) (lf 1827019) (lf 1827019)) (lf 16980590812)) (node (node (lf 1302683) (lf 109961766567966) (lf 1302683) (lf 1302683)) (node (lf 4362592313) (lf 1071979318001647654) (lf 4362592313) (lf 4362592313)) (node (lf 7047258149) (lf 882806689282687032) (lf 7047258149) (lf 7047258149)) (lf 3424585)) (node (node (lf 1384489) (lf 131956428636256) (lf 1384489) (lf 1384489)) (node (lf 7315529741) (lf 747685508469276684) (lf 7315529741) (lf 7315529741)) (lf 8389533805) (lf 3383707))) (node (node (node (lf 40134926016521) (lf 1080956280485314600) (lf 40134926016521) (lf 40134926016521)) (node (lf 11216124835160998084624) (lf 8855392005370522796062) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 729111) (lf 1098959680723976212) (lf 729111) (lf 729111)) (lf 1040503)) (node (node (lf 5435957263) (lf 9297870661063897497616) (lf 5435957263) (lf 5435957263)) (node (lf 105565532881064) (lf 8855365006862502707272) (lf 105565532881064) (lf 105565532881064)) (node (lf 6241820701) (lf 765702100633337892) (lf 6241820701) (lf 6241820701)) (lf 3211529)) (node (node (lf 88521357615247) (lf 136350717116456) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681115941660810297348) (lf 130856849883244) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 8560172060188781084734) (lf 16040927463) (lf 16040927463)) (lf 3490133)) (node (node (lf 128104447402149) (lf 1116979577059786780) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967751) (lf 828739304498331660) (lf 131405666967751) (lf 131405666967751)) (lf 140203907735759) (lf 1135014318145765392)))) (node (node (node (node (lf 1204357) (lf 13825065027) (lf 1204357) (lf 1204357)) (node (lf 3020251149) (lf 1008911876090232860) (lf 3020251149) (lf 3020251149)) (node (lf 7583965257) (lf 6789149494732342476814) (lf 7583965257) (lf 7583965257)) (lf 16175186152)) (node (node (lf 10403029131) (lf 1008916280780783688) (lf 10403029131) (lf 10403029131)) (node (lf 64325524332597) (lf 9298113868637915480104) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777753) (lf 936839992696242214) (lf 1777753) (lf 1777753)) (lf 1121531563521933496)) (node (node (lf 936836693155217544) (lf 9371810759746200797200) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 68723839311917) (lf 1004380791624548364) (lf 68723839311917) (lf 68723839311917)) (node (lf 1585320401457348696) (lf 828753594928267302) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195173)) (node (node (lf 303139) (lf 138550545711156) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 1098966279136378888) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404841) (lf 1071984262045859944) (lf 132506789404841) (lf 132506789404841)) (lf 3342697))) (node (node (node (lf 2483134469) (lf 17047249022) (lf 2483134469) (lf 2483134469)) (node (lf 95119165653132) (lf 1144046255204073500) (lf 95119165653132) (lf 95119165653132)) (node (lf 132506252353681) (lf 130851414065166) (lf 132506252353681) (lf 132506252353681)) (lf 66528305913909)) (node (node (lf 774698310208405636) (lf 86871082516496) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025301) (lf 9150449850652492824628) (lf 134702591025301) (lf 134702591025301)) (node (lf 680011) (lf 1098979474886524984) (lf 680011) (lf 680011)) (lf 2056435)) (node (node (lf 954862087049461892) (lf 13422362652) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956063) (lf 14161182740) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876131) (lf 11409391658) (lf 1876131) (lf 1876131)) (lf 3277117)) (node (node (lf 6641602578041397330052) (lf 139651399532616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8560262142083443753096) (lf 114358336749576) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8855486620552901755048) (lf 3506553))) (node (node (node (lf 2617319431) (lf 878307491057238046) (lf 2617319431) (lf 2617319431)) (node (lf 368657) (lf 9371756724247253647390) (lf 368657) (lf 368657)) (node (lf 102762974726248130400632852) (lf 7674593213570546450452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664461493)) (node (node (lf 113810124955787) (lf 900799095143366672) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362543157) (lf 9372080995515052818484) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 127554087125096) (lf 2056403) (lf 2056403)) (lf 14093884496544902529118)) (node (node (lf 33537050976269) (lf 131951999451166) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115624272032) (lf 14966161468) (lf 106115624272032) (lf 106115624272032)) (node (lf 7852564517) (lf 134152767569976) (lf 7852564517) (lf 7852564517)) (lf 3457357)) (node (node (lf 3825541159) (lf 136355548954736) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688330010636) (lf 1098966279404814348) (lf 12249124497688330010636) (lf 12249124497688330010636)) (lf 110016824881924623630630956) (lf 3506559))) (node (node (node (lf 9740205152083120300036) (lf 1135014320024813612) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16308936883) (lf 9150593953745941037086) (lf 16308936883) (lf 16308936883)) (node (lf 581655) (lf 9002947938064399990804) (lf 581655) (lf 581655)) (lf 17114783987)) (node (node (lf 5435957257) (lf 8855193839290336739344) (lf 5435957257) (lf 5435957257)) (node (lf 1116998273120764072) (lf 8265096221399022469198) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 15101305045) (lf 801730897652367396) (lf 15101305045) (lf 15101305045)) (lf 3293453)) (node (node (lf 105014166282383) (lf 105564659515436) (lf 105014166282383) (lf 105014166282383)) (node (lf 954873085387358340) (lf 16376291444) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577847527) (lf 114361960628286) (lf 16577847527) (lf 16577847527)) (lf 3539287)) (node (node (lf 101716168319113) (lf 864783491727163420) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092566125297862) (lf 7674728317161321299980) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1144046262788374758) (lf 10940039198)))) (node (node (node (node (lf 1204359) (lf 15033720928) (lf 1204359) (lf 1204359)) (node (lf 4094009381) (lf 954873077803057180) (lf 4094009381) (lf 4094009381)) (node (lf 7583965201) (lf 101164599672846) (lf 7583965201) (lf 7583965201)) (lf 16175136976)) (node (node (lf 13624270987) (lf 1008922877850550356) (lf 13624270987) (lf 13624270987)) (node (lf 33538661720085) (lf 9371954888128416448552) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510288969) (lf 1098969579281874982) (lf 6510288969) (lf 6510288969)) (lf 1121530463204868280)) (node (node (lf 12013707411) (lf 9298086833846011674640) (lf 12013707411) (lf 12013707411)) (node (lf 68723570810909) (lf 122606285078542) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890896033) (lf 855775192826740774) (lf 123709890896033) (lf 123709890896033)) (lf 3211569)) (node (node (lf 1466531) (lf 116561118134336) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877828) (lf 8560027915313891016712) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803301) (lf 15972810860) (lf 136905372803301) (lf 136905372803301)) (lf 3375473))) (node (node (node (lf 9463472261) (lf 109964249595932) (lf 9463472261) (lf 9463472261)) (node (lf 352271) (lf 7600815249972386922526) (lf 352271) (lf 352271)) (node (lf 1080987069898670224) (lf 801728704534691860) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 139104933028083)) (node (node (lf 1171471) (lf 105562780467216) (lf 1171471) (lf 1171471)) (node (lf 1098979476296319124) (lf 8855337974269622157364) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 614427) (lf 10738303036) (lf 614427) (lf 614427)) (lf 14020088513050675347548)) (node (node (lf 253975) (lf 16107044892) (lf 253975) (lf 253975)) (node (lf 8523341855) (lf 130856850292846) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 1098976173398392882) (lf 1990891) (lf 1990891)) (lf 3440961)) (node (node (lf 8412526040113556504708) (lf 136353267253326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893197963) (lf 134149546344456) (lf 13893197963) (lf 13893197963)) (lf 7449976939) (lf 3375485))) (node (node (node (lf 13355786375) (lf 1008913529518686238) (lf 13355786375) (lf 13355786375)) (node (lf 925737) (lf 9150449838557864919070) (lf 925737) (lf 925737)) (node (lf 134704470204565) (lf 97866467393556) (lf 134704470204565) (lf 134704470204565)) (lf 9298276040563618513076)) (node (node (lf 927820697673220230) (lf 1116971880478375952) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8120705081) (lf 9371873836529263165504) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956932425629850) (lf 130852622024812) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 115457101795695841518534718)) (node (node (lf 10478164998020038606860) (lf 94569274638376) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115624272032) (lf 14966833214) (lf 106115624272032) (lf 106115624272032)) (node (lf 15638241445) (lf 13153894460) (lf 15638241445) (lf 15638241445)) (lf 3440975)) (node (node (lf 2751766537) (lf 139654620758136) (lf 2751766537) (lf 2751766537)) (node (lf 61028331806735) (lf 738667308729532428) (lf 61028331806735) (lf 61028331806735)) (lf 7584211023) (lf 13087408144))) (node (node (node (lf 92918464454789) (lf 900827140743299136) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538930286643) (lf 9372080983420424912926) (lf 33538930286643) (lf 33538930286643)) (node (lf 1827033) (lf 134150351650836) (lf 1827033) (lf 1827033)) (lf 13872496543863466164312)) (node (node (lf 114908697059469) (lf 9297933711458680799248) (lf 114908697059469) (lf 114908697059469)) (node (lf 12013887643) (lf 9298276029010826690656) (lf 12013887643) (lf 12013887643)) (node (lf 1826911) (lf 8560118002699601379364) (lf 1826911) (lf 1826911)) (lf 3375389)) (node (node (lf 8191210140627843104910) (lf 123156845821996) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 6124949611188743929864) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 114362363281476) (lf 15503777959) (lf 15503777959)) (lf 3408225)) (node (node (lf 828755251310133384) (lf 1134999473395925020) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8781650092016033906830) (lf 1044912086612508684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1144045712696983758) (lf 11543085091)))) (node (node (node (node (lf 1335435) (lf 16107724912) (lf 1335435) (lf 1335435)) (node (lf 7315365933) (lf 1144024264971190300) (lf 7315365933) (lf 7315365933)) (node (lf 132505178595529) (lf 7674701296663068655630) (lf 132505178595529) (lf 132505178595529)) (lf 16443662515)) (node (node (lf 1946296333) (lf 1080987068958376032) (lf 1946296333) (lf 1946296333)) (node (lf 93091568025198314593337364) (lf 8855337969871575646252) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564368585) (lf 1044928582776586282) (lf 14564368585) (lf 14564368585)) (lf 8523833451)) (node (node (lf 46731190509587) (lf 9371954874934276915216) (lf 46731190509587) (lf 46731190509587)) (node (lf 11658900734476825231388) (lf 1004407180038225934) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1013431976714764448) (lf 104464745218086) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326259)) (node (node (lf 88255274414891845003001860) (lf 138551351017536) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595131529) (lf 91268592222216) (lf 128106595131529) (lf 128106595131529)) (lf 136904835899561) (lf 3178869))) (node (node (node (lf 10000375941) (lf 116559171977244) (lf 10000375941) (lf 10000375941)) (node (lf 909351) (lf 9371702681051725103134) (lf 909351) (lf 909351)) (node (lf 1745107) (lf 1098966279941685268) (lf 1745107) (lf 1745107)) (lf 139104664576181)) (node (node (lf 2080497675) (lf 136349106503696) (lf 2080497675) (lf 2080497675)) (node (lf 3825623079) (lf 9298113875234985246772) (lf 3825623079) (lf 3825623079)) (node (lf 1810643) (lf 12751994942) (lf 1810643) (lf 1810643)) (lf 14020088509751603462204)) (node (node (lf 1269787) (lf 92369580261406) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 1071979317867429924) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 1098979471933276216) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260741)) (node (node (lf 126455112851618) (lf 131955623329876) (lf 126455112851618) (lf 126455112851618)) (node (lf 7315480589) (lf 78074720927756) (lf 7315480589) (lf 7315480589)) (lf 16040943787) (lf 3473789))) (node (node (node (lf 11208417415) (lf 1134996726899245086) (lf 11208417415) (lf 11208417415)) (node (lf 4362444817) (lf 9298059819944828796958) (lf 4362444817) (lf 4362444817)) (node (lf 9002984002601856041108) (lf 101165002326036) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9298276040562678857908)) (node (node (lf 1187857) (lf 6641539514444890226704) (lf 1187857) (lf 1187857)) (node (lf 106115288703145) (lf 8855446067257749012544) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389402717) (lf 16375873652) (lf 8389402717) (lf 8389402717)) (lf 1148553160883421374)) (node (node (lf 10551960982613777399830) (lf 113260972589096) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 1071979320820219984) (lf 1630403) (lf 1630403)) (node (lf 1099005867796758692) (lf 884796) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3375445)) (node (node (lf 7046897705) (lf 927828389891653660) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929465358) (lf 765688909715030028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203907735787) (lf 878307490117713936))) (node (node (node (lf 756683911430455428) (lf 954870336271843392) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538661834789) (lf 7379562412976084877352) (lf 33538661834789) (lf 33538661834789)) (node (lf 2023635) (lf 90170691387428) (lf 2023635) (lf 2023635)) (lf 13872496542763149099064)) (node (node (lf 88520417976457) (lf 9150395787665754980368) (lf 88520417976457) (lf 88520417976457)) (node (lf 137451705614490) (lf 1004380791356112904) (lf 137451705614490) (lf 137451705614490)) (node (lf 778271) (lf 1098968476816998436) (lf 778271) (lf 778271)) (lf 3490077)) (node (node (lf 123705863954577) (lf 139649520484396) (lf 123705863954577) (lf 123705863954577)) (node (lf 15503794375) (lf 78074452492296) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642313) (lf 130855037943876) (lf 66528037642313) (lf 66528037642313)) (lf 3514795)) (node (node (lf 1044936279962468488) (lf 1080958476085461020) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7583965263) (lf 7010429358823966933006) (lf 7583965263) (lf 7583965263)) (lf 7584211049) (lf 12080930868))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087801408) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 1080962874132037660) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 1071944681774759950) (lf 62128917192783) (lf 62128917192783)) (lf 7584161873)) (node (node (lf 900812294115631236) (lf 1144021520621748288) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 64324987412501) (lf 9150512894450206359592) (lf 64324987412501) (lf 64324987412501)) (node (lf 1630359) (lf 91270203015206) (lf 1630359) (lf 1630359)) (lf 136905641107641)) (node (node (lf 936828446616682632) (lf 8855301925681393827856) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35738221977629) (lf 122604674187272) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843297) (lf 134151425392676) (lf 1843297) (lf 1843297)) (lf 3473695)) (node (node (lf 123158188531870) (lf 123157382692916) (lf 123158188531870) (lf 123158188531870)) (node (lf 1646665) (lf 87970057519112) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 13959528528) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211625))) (node (node (node (lf 872488965) (lf 17046683683) (lf 872488965) (lf 872488965)) (node (lf 11611226276) (lf 1080987063388209180) (lf 11611226276) (lf 11611226276)) (node (lf 132506252353737) (lf 114358739402766) (lf 132506252353737) (lf 132506252353737)) (lf 68727597867093)) (node (node (lf 95117487743109) (lf 1144046259834699888) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702322573477) (lf 7600923348458071916596) (lf 134702322573477) (lf 134702322573477)) (node (lf 761931) (lf 101165807665208) (lf 761931) (lf 761931)) (lf 17114816755)) (node (node (lf 98966046916740) (lf 11543085084) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523358271) (lf 1071979316391034894) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 1071950177185005610) (lf 1925349) (lf 1925349)) (lf 3506487)) (node (node (lf 125906229469349) (lf 131954818023496) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560226109437932765320) (lf 7231979435594699227144) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136904835670185) (lf 3424633))) (node (node (node (lf 13221798021) (lf 138551552344092) (lf 13221798021) (lf 13221798021)) (node (lf 7449600039) (lf 7822230222052832739358) (lf 7449600039) (lf 7449600039)) (node (lf 64327135043605) (lf 9002749779680795328532) (lf 64327135043605) (lf 64327135043605)) (lf 136905641205941)) (node (node (lf 87420906365063) (lf 774698303697944592) (lf 87420906365063) (lf 87420906365063)) (node (lf 11437512784544570589206) (lf 9298239976024551850036) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 2056415) (lf 13154648132) (lf 2056415) (lf 2056415)) (lf 139105000128732)) (node (node (lf 1269907) (lf 113260301500446) (lf 1269907) (lf 1269907)) (node (lf 4362575929) (lf 14966636582) (lf 4362575929) (lf 4362575929)) (node (lf 7852630117) (lf 107764488110136) (lf 7852630117) (lf 7852630117)) (lf 3457353)) (node (node (lf 2751782949) (lf 136354475212896) (lf 2751782949) (lf 2751782949)) (node (lf 7315431437) (lf 1044923083876270092) (lf 7315431437) (lf 7315431437)) (lf 68727060930605) (lf 3408255))) (node (node (node (lf 9740061023700435124228) (lf 1080971124227833896) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1466419) (lf 9150539910550412492830) (lf 1466419) (lf 1466419)) (node (lf 974931) (lf 9932603412) (lf 974931) (lf 974931)) (lf 16712130803)) (node (node (lf 1140957193) (lf 9371657637358869921808) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261812) (lf 9298086864632337252424) (lf 136352328261812) (lf 136352328261812)) (node (lf 1024093) (lf 765702103854563364) (lf 1024093) (lf 1024093)) (lf 3227913)) (node (node (lf 105014166282395) (lf 138549740404776) (lf 105014166282395) (lf 105014166282395)) (node (lf 125908377215173) (lf 134155384815724) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 8781532989073698357310) (lf 16577798375) (lf 16577798375)) (lf 3539285)) (node (node (lf 101716168335497) (lf 1134993975837704220) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405666967695) (lf 76973062193164) (lf 131405666967695) (lf 131405666967695)) (lf 140203773485263) (lf 1144021517400522768)))) (node (node (node (node (lf 1335429) (lf 13826023502) (lf 1335429) (lf 1335429)) (node (lf 7315234859) (lf 1080969471201902620) (lf 7315234859) (lf 7315234859)) (node (lf 5436416017) (lf 747675607495917582) (lf 5436416017) (lf 5436416017)) (lf 132507124957392)) (node (node (lf 11476770955) (lf 1080973874818842696) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 9371900844932887904296) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288981) (lf 1044926383753330726) (lf 6510288981) (lf 6510288981)) (lf 1121531563521802424)) (node (node (lf 3422740499) (lf 7600959357463881646096) (lf 3422740499) (lf 3422740499)) (node (lf 68723839311901) (lf 122606285062156) (lf 68723839311901) (lf 68723839311901)) (node (lf 1585320401457348688) (lf 7010591501604692099110) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227941)) (node (node (lf 1351843) (lf 139650057355316) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 10738532360) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 15570141288) (lf 136904835915977) (lf 136904835915977)) (lf 3178861))) (node (node (node (lf 2483200005) (lf 107212987154460) (lf 2483200005) (lf 2483200005)) (node (lf 11611177100) (lf 1144050653250650140) (lf 11611177100) (lf 11611177100)) (node (lf 1080987069898670280) (lf 134149948997646) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 68727329169461)) (node (node (lf 94567664820362) (lf 92368640737296) (lf 94567664820362) (lf 94567664820362)) (node (lf 134702322458773) (lf 9298023803242437673012) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007699) (lf 12349341752) (lf 1007699) (lf 1007699)) (lf 2056427)) (node (node (lf 954862087049461892) (lf 13825064988) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516127) (lf 14966489108) (lf 516127) (lf 516127)) (node (lf 1925351) (lf 828760191998033970) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 8412526040113757855906) (lf 116562057658446) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663051) (lf 127552476479496) (lf 1663051) (lf 1663051)) (lf 9150634525732254580904) (lf 3539321))) (node (node (node (lf 9597689991) (lf 900827138461597726) (lf 9597689991) (lf 9597689991)) (node (lf 925741) (lf 7600923336363444011038) (lf 925741) (lf 925741)) (node (lf 102762974726246480931749908) (lf 6789203541226405904404) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 139104664330421)) (node (node (lf 113810124955783) (lf 927820693310242832) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825639465) (lf 9298059838636526469184) (lf 3825639465) (lf 3825639465)) (node (lf 2056395) (lf 1071984265401319528) (lf 2056395) (lf 2056395)) (lf 14093884496544902398014)) (node (node (lf 10478020865789331144716) (lf 136350046027806) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953567416) (lf 1728572) (lf 12953567416) (lf 12953567416)) (node (lf 6778560549) (lf 1098982770468175932) (lf 6778560549) (lf 6778560549)) (lf 3490125)) (node (node (lf 2751782921) (lf 138554572243056) (lf 2751782921) (lf 2751782921)) (node (lf 12249124504285802479628) (lf 10738565132) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 1957999) (lf 3539327))) (node (node (node (lf 92918464454791) (lf 954870335466537012) (lf 92918464454791) (lf 92918464454791)) (node (lf 16308920467) (lf 9298167906335885885470) (lf 16308920467) (lf 16308920467)) (node (lf 974871) (lf 114359142055956) (lf 974871) (lf 974871)) (lf 17114783975)) (node (node (lf 10035389073414974177288) (lf 9371702673355143708688) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12819259563) (lf 9372081009808703979598) (lf 12819259563) (lf 12819259563)) (node (lf 16980386013) (lf 9002812838871671652388) (lf 16980386013) (lf 16980386013)) (lf 3375377)) (node (node (lf 105014031999119) (lf 109962706092076) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026930679425286276) (lf 16376389748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 127556100358206) (lf 16040911047) (lf 16040911047)) (lf 3391835)) (node (node (lf 128105521160357) (lf 1008898681950502940) (lf 128105521160357) (lf 128105521160357)) (node (lf 8191291231262545068174) (lf 107761535320076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1080995317913796814) (lf 13087522846)))) (node (node (node (node (lf 1335431) (lf 15033983072) (lf 1335431) (lf 1335431)) (node (lf 3020201997) (lf 1080973869248479260) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192777) (lf 882783596854083598) (lf 62128917192777) (lf 62128917192777)) (lf 7852679219)) (node (node (lf 13624500363) (lf 1080980471888609364) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299813) (lf 9150666016837537234984) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120967257) (lf 11141382182) (lf 8120967257) (lf 8120967257)) (lf 2056315)) (node (node (lf 12013723795) (lf 9150539902853831098384) (lf 12013723795) (lf 12013723795)) (node (lf 68723570745373) (lf 1004396184921784334) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709622460577) (lf 936839987327369254) (lf 123709622460577) (lf 123709622460577)) (lf 3244337)) (node (node (lf 88253503491431971867082756) (lf 123158187999296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135164195684672269221896) (lf 90169080578056) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388489) (lf 16375513196) (lf 132506789388489) (lf 132506789388489)) (lf 3457393))) (node (node (node (lf 10000343173) (lf 113254932439068) (lf 10000343173) (lf 10000343173)) (node (lf 909355) (lf 7822176178857304195102) (lf 909355) (lf 909355)) (node (lf 8855446076609906933904) (lf 828750302298963988) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 136905641320661)) (node (node (lf 2080514063) (lf 116557896908816) (lf 2080514063) (lf 2080514063)) (node (lf 9002839869819446395028) (lf 8855364995867386429492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007643) (lf 134151156957244) (lf 1007643) (lf 1007643)) (lf 14020088513050675347516)) (node (node (lf 10671546515) (lf 16643981340) (lf 10671546515) (lf 10671546515)) (node (lf 12953575583) (lf 1826976) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 11945869362) (lf 1925315) (lf 1925315)) (lf 3506497)) (node (node (lf 335911) (lf 138552290541646) (lf 335911) (lf 335911)) (node (lf 1053955576127045770) (lf 720654015100207116) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 7315742763) (lf 3391869))) (node (node (node (lf 10134610055) (lf 1080971123556745246) (lf 10134610055) (lf 10134610055)) (node (lf 532497) (lf 9298023791147809767454) (lf 532497) (lf 532497)) (node (lf 9003002018649834406084) (lf 828743699323617300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9298276040563618382004)) (node (node (lf 927828394321764490) (lf 1134986279256293392) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639529) (lf 9150539929242110165056) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 1310828) (lf 1810525) (lf 1810525)) (lf 1148555360443678942)) (node (node (lf 10478164998020038557708) (lf 98967321215016) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953518240) (lf 122608700719172) (lf 12953518240) (lf 12953518240)) (node (lf 16443547845) (lf 1044949469739221052) (lf 16443547845) (lf 16443547845)) (lf 3457359)) (node (node (lf 7046766629) (lf 139654889193596) (lf 7046766629) (lf 7046766629)) (node (lf 43435743043599) (lf 90169349013516) (lf 43435743043599) (lf 43435743043599)) (lf 8523735147) (lf 89619861569552))) (node (node (node (lf 110510650499205) (lf 927847081589604387) (lf 110510650499205) (lf 110510650499205)) (node (lf 31339638579237) (lf 7084360464600666636328) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777863) (lf 747687708834709540) (lf 1777863) (lf 1777863)) (lf 13872496543863466033208)) (node (node (lf 88520417992841) (lf 7084360451406527102992) (lf 88520417992841) (lf 88520417992841)) (node (lf 16845791403) (lf 9372063005305799114848) (lf 16845791403) (lf 16845791403)) (node (lf 794719) (lf 9002839860469435924516) (lf 794719) (lf 794719)) (lf 3391773)) (node (node (lf 8191210140627843072142) (lf 131952938975276) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302198343) (lf 8559919828922833928200) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 127556503011396) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440993)) (node (node (lf 1044936279962468516) (lf 1144006672784883740) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1712209) (lf 9396125708) (lf 1712209) (lf 1712209)) (lf 1974385) (lf 11544059948)))) (node (node (node (node (lf 1597579) (lf 16644333688) (lf 1597579) (lf 1597579)) (node (lf 7315234829) (lf 954876376337989660) (lf 7315234829) (lf 7315234829)) (node (lf 114912858284177) (lf 8781505941087655018510) (lf 114912858284177) (lf 114912858284177)) (lf 16577880243)) (node (node (lf 3020038157) (lf 1117015865977405536) (lf 3020038157) (lf 3020038157)) (node (lf 101716973740197) (lf 8855364991469339918380) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711885013) (lf 11409817642) (lf 16711885013) (lf 16711885013)) (lf 17114833147)) (node (node (lf 46731190509573) (lf 9298275985030361579536) (lf 46731190509573) (lf 46731190509573)) (node (lf 95509714830349899516968988) (lf 1004410478573158414) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1013431976714698912) (lf 127554489745446) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3506485)) (node (node (lf 99517413531813) (lf 139650862661696) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035209) (lf 8560117987306438590472) (lf 128107132035209) (lf 128107132035209)) (lf 128108474212521) (lf 3277173))) (node (node (node (lf 11074117765) (lf 116561319460892) (lf 11074117765) (lf 11074117765)) (node (lf 516111) (lf 6641602572536254922782) (lf 516111) (lf 516111)) (node (lf 1728707) (lf 10738630676) (lf 1728707) (lf 1728707)) (lf 139104933028069)) (node (node (lf 2080497671) (lf 138548129792016) (lf 2080497671) (lf 2080497671)) (node (lf 11437260579666500304918) (lf 9150593965840568942644) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1810635) (lf 936856485370658884) (lf 1810635) (lf 1810635)) (lf 139105000128732)) (node (node (lf 2080612379) (lf 94568603549726) (lf 2080612379) (lf 2080612379)) (node (lf 139650863194270) (lf 14966620196) (lf 139650863194270) (lf 139650863194270)) (node (lf 1876069) (lf 12348522552) (lf 1876069) (lf 1876069)) (lf 3342663)) (node (node (lf 1035920284480454790) (lf 136353669906516) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7315529797) (lf 666609714691473420) (lf 7315529797) (lf 7315529797)) (lf 16846250155) (lf 3506557))) (node (node (node (lf 13356032135) (lf 1135014319085289502) (lf 13356032135) (lf 13356032135)) (node (lf 4362412049) (lf 8855364983772758523934) (lf 4362412049) (lf 4362412049)) (node (lf 9003002017000365523092) (lf 855765297222090772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023543)) (node (node (lf 9346855575561) (lf 7084261372214724771856) (lf 9346855575561) (lf 9346855575561)) (node (lf 136902151184565) (lf 9371954901322555981888) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510321693) (lf 6789149506826970382372) (lf 6510321693) (lf 6510321693)) (lf 9408965512754617893054)) (node (node (lf 10551960982613777399822) (lf 116559507521576) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 127558314983528) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 15972810812) (lf 1892455) (lf 1892455)) (lf 3391829)) (node (node (lf 7046766601) (lf 954849988058529820) (lf 7046766601) (lf 7046766601)) (node (lf 100949364644900102929432590) (lf 93467883945996) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192090831) (lf 900827137522073616))) (node (node (node (lf 900799099506311300) (lf 1008913531800387648) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538661834773) (lf 7822284270745919422504) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728663) (lf 1044925284241702948) (lf 1728663) (lf 1728663)) (lf 136905775554793)) (node (node (lf 114908697043081) (lf 9297969740255699828752) (lf 114908697043081) (lf 114908697043081)) (node (lf 137451705548954) (lf 122606285029384) (lf 137451705548954) (lf 137451705548954)) (node (lf 1843423) (lf 11006345252) (lf 1843423) (lf 1843423)) (lf 3522845)) (node (node (lf 123708011454623) (lf 105565196386356) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490512007) (lf 747685508200841224) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642281) (lf 134153572876356) (lf 66528037642281) (lf 66528037642281)) (lf 3539297)) (node (node (lf 1044936279962452104) (lf 1135001672419213340) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5436465169) (lf 81373390077966) (lf 5436465169) (lf 5436465169)) (lf 7584211025) (lf 13087703092))))) (node (node (node (node (node (lf 1106053) (lf 13423370312) (lf 1106053) (lf 1106053)) (node (lf 3020251173) (lf 900825483422728220) (lf 3020251173) (lf 3020251173)) (node (lf 53331750412305) (lf 10738581518) (lf 53331750412305) (lf 53331750412305)) (lf 13577312605488510992464)) (node (node (lf 1006739467) (lf 927851487487967304) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286629) (lf 9298086847040151207976) (lf 33538930286629) (lf 33538930286629)) (node (lf 2023575) (lf 855775199403425830) (lf 2023575) (lf 2023575)) (lf 136904835801273)) (node (node (lf 936836693155233932) (lf 9150449830861283524624) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 68723839311925) (lf 1071979315988381704) (lf 68723839311925) (lf 68723839311925)) (node (lf 12986944728738600517712) (lf 765703200144965670) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490079)) (node (node (lf 1008911880453079184) (lf 131953475846196) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120453701) (lf 1044923083607834632) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803303) (lf 130855843250256) (lf 136905372803303) (lf 136905372803303)) (lf 3228009))) (node (node (node (lf 2483101701) (lf 17046986878) (lf 2483101701) (lf 2483101701)) (node (lf 95119165653132) (lf 1117024657037197340) (lf 95119165653132) (lf 95119165653132)) (node (lf 123709085524113) (lf 127552879132686) (lf 123709085524113) (lf 123709085524113)) (lf 68727597867061)) (node (node (lf 774698310208405636) (lf 1144052856904466556) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973625493) (lf 7822284277342989189172) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007709) (lf 855785095008075832) (lf 1007709) (lf 1007709)) (lf 17114816747)) (node (node (lf 116558232961156) (lf 12080021532) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362592287) (lf 14966439950) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 11408998442) (lf 1990885) (lf 1990885)) (lf 3522871)) (node (node (lf 99517413499013) (lf 136352864600136) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262138234951729288) (lf 8560145008904202862600) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9150666052579048063176) (lf 3449251))) (node (node (node (lf 1105927) (lf 139651063988252) (lf 1105927) (lf 1105927)) (node (lf 368681) (lf 8264952079822667284510) (lf 368681) (lf 368681)) (node (lf 102762974726248130400632900) (lf 90169885884436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905641074869)) (node (node (lf 113809185431687) (lf 810727101253779472) (lf 113809185431687) (lf 113809185431687)) (node (lf 11437512784544167936022) (lf 9372026952319524274228) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1826971) (lf 1044949473497514064) (lf 1826971) (lf 1826971)) (lf 16980541660)) (node (node (lf 1269899) (lf 116558836432926) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 14966669354) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 936849884811231288) (lf 7315693605) (lf 7315693605)) (lf 3375437)) (node (node (lf 22542605918217) (lf 138553498501216) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285802479684) (lf 87970326347788) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 7584194605) (lf 3441023))) (node (node (node (lf 79791760605864921497911300) (lf 810742501865848876) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11289920812058490978322) (lf 9371900839435329765406) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 778263) (lf 7674728321559367811092) (lf 778263) (lf 778263)) (lf 17114800375)) (node (node (lf 44531361882121) (lf 7600815242275805528080) (lf 44531361882121) (lf 44531361882121)) (node (lf 136351858458792) (lf 8265096218100487585864) (lf 136351858458792) (lf 136351858458792)) (node (lf 761885) (lf 93469494558756) (lf 761885) (lf 761885)) (lf 3293449)) (node (node (lf 88521357582479) (lf 139649252048936) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111478853765) (lf 1826924) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 107764890763326) (lf 15638257863) (lf 15638257863)) (lf 3359063)) (node (node (lf 128105521160359) (lf 1144001175226662940) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532717199) (lf 9395732492) (lf 131405532717199) (lf 131405532717199)) (lf 140203773452495) (lf 1335324)))) (node (node (node (node (lf 1597573) (lf 14228414548) (lf 1597573) (lf 1597573)) (node (lf 59926403964965) (lf 1135012667535654940) (lf 59926403964965) (lf 59926403964965)) (node (lf 7584096337) (lf 765690006005432334) (lf 7584096337) (lf 7584096337)) (lf 16175186128)) (node (node (lf 13624254603) (lf 1135017070347386952) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 9150593959243499175976) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385289) (lf 91270203408422) (lf 5973385289) (lf 5973385289)) (lf 9187586568371679461560)) (node (node (lf 10134659219) (lf 8855337954478412857360) (lf 10134659219) (lf 10134659219)) (node (lf 33538661785629) (lf 1004393985764278284) (lf 33538661785629) (lf 33538661785629)) (node (lf 1585320401457315920) (lf 8560118003799113007142) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309861)) (node (node (lf 1368227) (lf 109964048269376) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 6125057697579801018376) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 130857453863016) (lf 136904835915945) (lf 136904835915945)) (lf 3260781))) (node (node (node (lf 4630683653) (lf 107213926793244) (lf 4630683653) (lf 4630683653)) (node (lf 352295) (lf 1144052852273938460) (lf 352295) (lf 352295)) (node (lf 1008921229322158224) (lf 738678309751390228) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 112434676557187077582389300)) (node (node (lf 94567463469188) (lf 94567664025616) (lf 94567463469188) (lf 94567463469188)) (node (lf 828761849185206420) (lf 9371810779537410097204) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 679963) (lf 104464342564924) (lf 679963) (lf 679963)) (lf 2072701)) (node (node (lf 116560313360516) (lf 14227767324) (lf 116560313360516) (lf 116560313360516)) (node (lf 1040447) (lf 122606687879206) (lf 1040447) (lf 1040447)) (node (lf 1990887) (lf 9002839868166017318962) (lf 1990887) (lf 1990887)) (lf 3375425)) (node (node (lf 8412490009117514285188) (lf 123159127523406) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 647243) (lf 9127690248) (lf 647243) (lf 647243)) (lf 9150666052579047833768) (lf 3187075))) (node (node (node (lf 10134560903) (lf 927831144039825438) (lf 10134560903) (lf 10134560903)) (node (lf 532521) (lf 7822284265248361283614) (lf 532521) (lf 532521)) (node (lf 119311307415701) (lf 801722101559345172) (lf 119311307415701) (lf 119311307415701)) (lf 134705544077493)) (node (node (lf 711647915559436422) (lf 1008885487810871312) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8120639541) (lf 7822347334334842257472) (lf 8120639541) (lf 8120639541)) (node (lf 1663131) (lf 1099005863165591656) (lf 1663131) (lf 1663131)) (lf 14093884496544365527102)) (node (node (lf 10478164980977407000588) (lf 138549069316126) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115624272032) (lf 1826876) (lf 106115624272032) (lf 106115624272032)) (node (lf 16443580645) (lf 12751192124) (lf 16443580645) (lf 16443580645)) (lf 3359055)) (node (node (lf 7046766631) (lf 139654083887216) (lf 7046766631) (lf 7046766631)) (node (lf 12249124504285399777292) (lf 6272631652368769122316) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 69826572574799) (lf 9663963152))) (node (node (node (lf 110510650499207) (lf 1135014320561684532) (lf 110510650499207) (lf 110510650499207)) (node (lf 1089970077883973778) (lf 9371954882630858309662) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 103367511432038938879508502) (lf 127553281785876) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1144050661371822310)) (node (node (lf 79724190736521) (lf 6641602564839673528336) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819194011) (lf 8855446078252865290324) (lf 12819194011) (lf 12819194011)) (node (lf 16980353237) (lf 97867541135396) (lf 16980353237) (lf 16980353237)) (lf 3457297)) (node (node (lf 8191075032088930599054) (lf 113261241024556) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670170696942895236) (lf 5239505895649074839560) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 1071961172301676606) (lf 16040911015) (lf 16040911015)) (lf 3318163)) (node (node (lf 128104447385737) (lf 1080956277062172700) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297806) (lf 8781587004781436207116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1144046262788374734) (lf 11275624488)))) (node (node (node (node (lf 1597575) (lf 16107044899) (lf 1597575) (lf 1597575)) (node (lf 7315234853) (lf 1117002666804314140) (lf 7315234853) (lf 7315234853)) (node (lf 62128917192721) (lf 936826793187835918) (lf 62128917192721) (lf 62128917192721)) (lf 16577896691)) (node (node (lf 1155085) (lf 1135023667417153620) (lf 1155085) (lf 1155085)) (node (lf 64325524299797) (lf 7822230229749414133804) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120901705) (lf 93469226270762) (lf 8120901705) (lf 8120901705)) (lf 8523849851)) (node (node (lf 7748434236364146507923) (lf 8855446040869469945872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11658630518499183001628) (lf 1004400582968360974) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1013431976714764496) (lf 11140562982) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260721)) (node (node (lf 88255274414894044227608610) (lf 131954281152576) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128107132035269) (lf 6789149491433807593480) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388457) (lf 134156391448686) (lf 132506789388457) (lf 132506789388457)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 113260637044764) (lf 11074084997) (lf 11074084997)) (node (lf 516135) (lf 8264898036627138740254) (lf 516135) (lf 516135)) (node (lf 1080987069898621072) (lf 87970862825492) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 136905641320629)) (node (node (lf 43432789811215) (lf 123154966773776) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098977826827436180) (lf 8265096207105371308084) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584825608356753915930) (lf 1310780) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14020088513050675216444)) (node (node (lf 10671546503) (lf 16912449564) (lf 10671546503) (lf 10671546503)) (node (lf 17114341567) (lf 1004393987374891044) (lf 17114341567) (lf 17114341567)) (node (lf 1990851) (lf 134152364916786) (lf 1990851) (lf 1990851)) (lf 3522881)) (node (node (lf 127004935774343) (lf 139651802185806) (lf 127004935774343) (lf 127004935774343)) (node (lf 7315529803) (lf 7674485122781442850828) (lf 7315529803) (lf 7315529803)) (lf 16846282987) (lf 3416479))) (node (node (node (lf 11208351879) (lf 1116982328389730334) (lf 11208351879) (lf 11208351879)) (node (lf 925761) (lf 9371810767442782191646) (lf 925761) (lf 925761)) (node (lf 8117540287063797563540) (lf 7010591491709087449108) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9150688575524852891828)) (node (node (lf 927828394321764486) (lf 1143993478645252112) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 66524816023605) (lf 9298113881832055013440) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321749) (lf 1099009161700474990) (lf 6510321749) (lf 6510321749)) (lf 1148555360443547838)) (node (node (lf 1302559) (lf 105564391079976) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 14161576004) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 13959299132) (lf 16443547813) (lf 16443547813)) (lf 3490127)) (node (node (lf 57727112224777) (lf 756691601501437980) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465414) (lf 8560036924712169029644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523735143) (lf 107212047613968))) (node (node (node (lf 110512261111941) (lf 927847087293972544) (lf 110512261111941) (lf 110512261111941)) (node (lf 31339638579221) (lf 8264952085320225423400) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023641) (lf 801730904363253796) (lf 2023641) (lf 2023641)) (lf 113643491687329514818043960)) (node (node (lf 114908697059465) (lf 7600869285471334072336) (lf 114908697059465) (lf 114908697059465)) (node (lf 104465551409306) (lf 9372081019704308629600) (lf 104465551409306) (lf 104465551409306)) (node (lf 778319) (lf 101166076067876) (lf 778319) (lf 778319)) (lf 3440925)) (node (node (lf 8191210140077751713934) (lf 136350985551916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217785703672605851654) (lf 720654014831771656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1071964470836559940) (lf 1908841) (lf 1908841)) (lf 3473761)) (node (node (lf 1044928033423917192) (lf 900814488306286620) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465225) (lf 130851279847436) (lf 5436465225) (lf 5436465225)) (lf 62129856946281) (lf 11543273516)))) (node (node (node (node (lf 1335443) (lf 16644595832) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 1080977167783411740) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353743) (lf 104463134605326) (lf 132506252353743) (lf 132506252353743)) (lf 9224480056519836713138)) (node (node (lf 3020136461) (lf 1135030264486920288) (lf 3020136461) (lf 3020136461)) (node (lf 101716973740181) (lf 9150539918246993887276) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272265) (lf 97867272781874) (lf 15101272265) (lf 15101272265)) (lf 16980599027)) (node (node (lf 46732801187861) (lf 9372062961325334003728) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 1004417075643023374) (lf 1564735) (lf 1564735)) (node (lf 1013431976446263456) (lf 101166478721066) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3359031)) (node (node (lf 95119098552453) (lf 113263120072776) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107668906121) (lf 101164197019656) (lf 128107668906121) (lf 128107668906121)) (lf 136905372803273) (lf 3252619))) (node (node (node (lf 13221601413) (lf 123158389325852) (lf 13221601413) (lf 13221601413)) (node (lf 909375) (lf 8855211861385427648542) (lf 909375) (lf 909375)) (node (lf 1990867) (lf 6567779561946705330196) (lf 1990867) (lf 1990867)) (lf 139104933028053)) (node (node (lf 5301854223) (lf 139647641436176) (lf 5301854223) (lf 5301854223)) (node (lf 11437512784544570687526) (lf 9298167918430513791028) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 2056413) (lf 1044942876427747396) (lf 2056413) (lf 2056413)) (lf 16980590836)) (node (node (lf 10671579283) (lf 98966650126366) (lf 10671579283) (lf 10671579283)) (node (lf 1581121) (lf 1004396186532397094) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 104465953177656) (lf 7315726437) (lf 7315726437)) (lf 3375433)) (node (node (lf 1035920284480454790) (lf 138552693194836) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436383245) (lf 81373255860236) (lf 5436383245) (lf 5436383245)) (lf 15772246187) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 1144021518340046878) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583834153) (lf 9150512888952648220702) (lf 7583834153) (lf 7583834153)) (node (lf 729159) (lf 882786895388966932) (lf 729159) (lf 729159)) (lf 8523817079)) (node (node (lf 1140973581) (lf 8264852992934283558928) (lf 1140973581) (lf 1140973581)) (node (lf 136901614280873) (lf 9298276011418640646208) (lf 136901614280873) (lf 136901614280873)) (node (lf 761941) (lf 8560036937906308562980) (lf 761941) (lf 761941)) (lf 3326211)) (node (node (lf 10551960982613777367054) (lf 123156577386536) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 1071984269629177960) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 16375513148) (lf 7449944167) (lf 7449944167)) (lf 3424597)) (node (node (lf 101716168335525) (lf 1008893184392282140) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644899552838074382) (lf 7231952416195958210572) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 140203907735783) (lf 1008913528579162128))) (node (node (node (lf 7379454313395251101828) (lf 1080971125838446656) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 64325524299827) (lf 8855301938875533361192) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827015) (lf 90170691780644) (lf 1827015) (lf 1827015)) (lf 136905775554745)) (node (node (lf 114909770817677) (lf 9371756716550672252944) (lf 114909770817677) (lf 114909770817677)) (node (lf 137450900242586) (lf 1004392885984198664) (lf 137450900242586) (lf 137450900242586)) (node (lf 1827023) (lf 104464611000356) (lf 1827023) (lf 1827023)) (lf 3359007)) (node (node (lf 123708011454609) (lf 109963242962996) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503843527) (lf 765699906710355976) (lf 15503843527) (lf 15503843527)) (node (lf 62129453998121) (lf 1044949470007853136) (lf 62129453998121) (lf 62129453998121)) (lf 3162467)) (node (node (lf 11611234443) (lf 864790088797028380) (lf 11611234443) (lf 11611234443)) (node (lf 53331750412361) (lf 747685508603494414) (lf 53331750412361) (lf 53331750412361)) (lf 62129722695761) (lf 12885426211))))) (node (node (node (node (node (lf 1138821) (lf 13825064995) (lf 1138821) (lf 1138821)) (node (lf 4094009387) (lf 954868679756480540) (lf 4094009387) (lf 4094009387)) (node (lf 6510223433) (lf 90169483231246) (lf 6510223433) (lf 6510223433)) (lf 132507192074449)) (node (node (lf 9597722763) (lf 954873085252239432) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286613) (lf 9371873823335123632168) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002143725928598) (lf 882796797167697958) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1121531563521933528)) (node (node (lf 936836693155233928) (lf 9298023783451228373008) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35738221912093) (lf 14966390792) (lf 35738221912093) (lf 35738221912093)) (node (lf 12986944728738600517712) (lf 93469628776486) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522847)) (node (node (lf 123158188531856) (lf 136351522422836) (lf 123158188531856) (lf 123158188531856)) (node (lf 57729796874311) (lf 87970057912328) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404873) (lf 134154378182736) (lf 132506789404873) (lf 132506789404873)) (lf 3309929))) (node (node (node (lf 4630585349) (lf 17046683715) (lf 4630585349) (lf 4630585349)) (node (lf 11611226252) (lf 1135039055815114780) (lf 11611226252) (lf 11611226252)) (node (lf 132505178546321) (lf 9530343438) (lf 132505178546321) (lf 132505178546321)) (lf 66528306045013)) (node (node (lf 79174300680324) (lf 9663905808) (lf 79174300680324) (lf 79174300680324)) (node (lf 134702591025317) (lf 8855301945472603127860) (lf 134702591025317) (lf 134702591025317)) (node (lf 761883) (lf 1044936279357980728) (lf 761883) (lf 761883)) (lf 2089211)) (node (node (lf 116560313360530) (lf 12885426204) (lf 116560313360530) (lf 116560313360530)) (node (lf 8523358271) (lf 122605479493652) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 104465013653546) (lf 1876163) (lf 1876163)) (lf 3244349)) (node (node (lf 125906229502117) (lf 138551887888456) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560262142083443769480) (lf 104462731952136) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9150666052579048063144) (lf 3473785))) (node (node (node (lf 1006706695) (lf 756694358199435294) (lf 1006706695) (lf 1006706695)) (node (lf 532525) (lf 9150395795362336374814) (lf 532525) (lf 532525)) (node (lf 102762089264516544363790356) (lf 747678906030800916) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664461525)) (node (node (lf 113810124972175) (lf 864770297587531792) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515577) (lf 9372062981116543303732) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 13959954512) (lf 1728715) (lf 1728715)) (lf 2089087)) (node (node (lf 33537051025429) (lf 123155906297886) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115691389089) (lf 14966784056) (lf 106115691389089) (lf 106115691389089)) (node (lf 7852564549) (lf 114361557975096) (lf 7852564549) (lf 7852564549)) (lf 3391821)) (node (node (lf 57727112241189) (lf 139653010145376) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249052440094292082700) (lf 1071944681640542220) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 8389500973) (lf 3473791))) (node (node (node (lf 9740205152083120300038) (lf 1080971124496269356) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12148170899) (lf 8855446048566051340318) (lf 12148170899) (lf 12148170899)) (node (lf 974919) (lf 107762072190996) (lf 974919) (lf 974919)) (lf 16712130791)) (node (node (lf 5435957261) (lf 8264898028930557345808) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261800) (lf 8855392028460266979400) (lf 136352328261800) (lf 136352328261800)) (node (lf 8389369885) (lf 6789203550022498926628) (lf 8389369885) (lf 8389369885)) (lf 3195149)) (node (node (lf 105014166282391) (lf 98967589650476) (lf 105014166282391) (lf 105014166282391)) (node (lf 1026937276696404162) (lf 15973736558) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257831) (lf 8560226103384309628990) (lf 15638257831) (lf 15638257831)) (lf 3424599)) (node (node (lf 128104447402121) (lf 810740295393411100) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532684431) (lf 104463000387596) (lf 131405532684431) (lf 131405532684431)) (lf 9372026984762366017742) (lf 1597468)))) (node (node (node (node (lf 1138823) (lf 14228676692) (lf 1138823) (lf 1138823)) (node (lf 33538124898317) (lf 1144019866924613660) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510223377) (lf 828740400788733966) (lf 6510223377) (lf 6510223377)) (lf 132507124957392)) (node (node (lf 11476787339) (lf 1144024269602144328) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 9298167911833444024360) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120901717) (lf 1071947981517602854) (lf 8120901717) (lf 8120901717)) (lf 1121531562716496056)) (node (node (lf 10403094675) (lf 8855364976076177129488) (lf 10403094675) (lf 10403094675)) (node (lf 68723570810925) (lf 14966423564) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890961617) (lf 101166210285606) (lf 123709890961617) (lf 123709890961617)) (lf 3326245)) (node (node (lf 1400995) (lf 113262583201856) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 6789140484234552836104) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 134155988795496) (lf 128108608430249) (lf 128108608430249)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 107215269134364) (lf 4630814725) (lf 4630814725)) (node (lf 516139) (lf 7084306415907579953182) (lf 516139) (lf 516139)) (node (lf 1080978823360086160) (lf 747685509006147604) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 112434528969722038816768052)) (node (node (lf 94567664820356) (lf 98965710602256) (lf 94567664820356) (lf 94567664820356)) (node (lf 1098979476296319140) (lf 7600959377255090946100) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1007691) (lf 127554087092284) (lf 1007691) (lf 1007691)) (lf 68727329366077)) (node (node (lf 1237015) (lf 15033171996) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 122606956314666) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 101167015591986) (lf 1892547) (lf 1892547)) (lf 3408193)) (node (node (lf 8412526037914533249156) (lf 131955220676686) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15772278987) (lf 130851011411976) (lf 15772278987) (lf 15772278987)) (lf 9150666052578913616040) (lf 3219847))) (node (node (node (lf 11208302727) (lf 954870333990141982) (lf 11208302727) (lf 11208302727)) (node (lf 335889) (lf 8855301933377975222302) (lf 335889) (lf 335889)) (node (lf 121510330671253) (lf 9002812830075578630164) (lf 121510330671253) (lf 121510330671253)) (lf 9298276040563618513108)) (node (node (lf 7600770206283894702214) (lf 1080943082922541072) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362543145) (lf 8855365002464456196160) (lf 4362543145) (lf 4362543145)) (node (lf 2056347) (lf 15570567272) (lf 2056347) (lf 2056347)) (lf 14093884494345342271550)) (node (node (lf 10478164998020038606868) (lf 139648580960286) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953567392) (lf 1071979319612260414) (lf 12953567392) (lf 12953567392)) (node (lf 15638241477) (lf 107759387836476) (lf 15638241477) (lf 15638241477)) (lf 3408207)) (node (node (lf 3825541157) (lf 138555109113976) (lf 3825541157) (lf 3825541157)) (node (lf 12249124504285802430476) (lf 6789140486433576091660) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 8523751535) (lf 9664225296))) (node (node (node (lf 110512261111943) (lf 1144021519816441908) (lf 110512261111943) (lf 110512261111943)) (node (lf 1482805) (lf 9372062969021915398174) (lf 1482805) (lf 1482805)) (node (lf 1777875) (lf 130851816718356) (lf 1777875) (lf 1777875)) (lf 2039929)) (node (node (lf 88520417992845) (lf 8855211853688846254096) (lf 88520417992845) (lf 88520417992845)) (node (lf 16845889707) (lf 9372081013107238862932) (lf 16845889707) (lf 16845889707)) (node (lf 138553499295956) (lf 828752495416639524) (lf 138553499295956) (lf 138553499295956)) (lf 3522833)) (node (node (lf 8191210140627843104918) (lf 116559775957036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026937276495052932) (lf 720652915320127496) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 134153170223166) (lf 16577781927) (lf 16577781927)) (lf 3375457)) (node (node (lf 128105521160329) (lf 1116985074618007580) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092566125265038) (lf 114358605185036) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144046262788341966) (lf 13087604776)))) (node (node (node (node (lf 1204363) (lf 16107044931) (lf 1204363) (lf 1204363)) (node (lf 4094009357) (lf 1135017065582231580) (lf 4094009357) (lf 4094009357)) (node (lf 123709085573321) (lf 9529950222) (lf 123709085573321) (lf 123709085573321)) (lf 16846332147)) (node (node (lf 24740957921293) (lf 1144030866671910996) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987297813) (lf 9150395803058917769260) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272277) (lf 855777398426681386) (lf 15101272277) (lf 15101272277)) (lf 8523833459)) (node (node (lf 1220629) (lf 9150593946049359642640) (lf 1220629) (lf 1220629)) (node (lf 11658900736126696718380) (lf 1004403881503293454) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 8302034753247350751392) (lf 9002866883166711824422) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3326257)) (node (node (lf 88255274378863047984037892) (lf 136352327729216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455598217) (lf 8560036922513145774088) (lf 114912455598217) (lf 114912455598217)) (lf 136904835899593) (lf 3506545))) (node (node (node (lf 13221568645) (lf 113254932701212) (lf 13221568645) (lf 13221568645)) (node (lf 319503) (lf 9297915704756752678942) (lf 319503) (lf 319503)) (node (lf 696403) (lf 1044923084413141012) (lf 696403) (lf 696403)) (lf 139104664576213)) (node (node (lf 5301739535) (lf 131951059927056) (lf 5301739535) (lf 5301739535)) (node (lf 1098979476296204436) (lf 8855392017465150701620) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827037) (lf 1044939577892864062) (lf 1827037) (lf 1827037)) (lf 14020088513050138345532)) (node (node (lf 86871553228934) (lf 17046683676) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200686117023) (lf 1044957720103157796) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990819) (lf 855785088431390776) (lf 1990819) (lf 1990819)) (lf 3547567)) (node (node (lf 92370185240710) (lf 123159530176596) (lf 92370185240710) (lf 92370185240710)) (node (lf 7315480645) (lf 8781289767206029213708) (lf 7315480645) (lf 7315480645)) (lf 16040943819) (lf 3441021))) (node (node (node (lf 13355835527) (lf 1116999920575774750) (lf 13355835527) (lf 13355835527)) (node (lf 925713) (lf 9150485867354883948574) (lf 925713) (lf 925713)) (node (lf 9003002018649834406036) (lf 9002839851673342902292) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9298262528114529304756)) (node (node (lf 927828394254614662) (lf 6198817656675055681552) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524816023593) (lf 9371900858127027437632) (lf 66524816023593) (lf 66524816023593)) (node (lf 794717) (lf 15973220462) (lf 794717) (lf 794717)) (lf 1148555359906676926)) (node (node (lf 10551960965571011592206) (lf 109962437656616) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 122609506025552) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 15570108476) (lf 15369543845) (lf 15369543845)) (lf 3539279)) (node (node (lf 3825541129) (lf 810734797835190300) (lf 3825541129) (lf 3825541129)) (node (lf 100948774286038799349235726) (lf 765688906493804556) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8523735119) (lf 864780748316999696))) (node (node (node (lf 110512261177481) (lf 927847081589628992) (lf 110512261177481) (lf 110512261177481)) (node (lf 64325255864371) (lf 9297969753449839362088) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777815) (lf 828752502127525924) (lf 1777815) (lf 1777815)) (lf 13872496543862660726840)) (node (node (lf 114909770817679) (lf 8855247882485865283600) (lf 114909770817679) (lf 114909770817679)) (node (lf 137451705614506) (lf 122605076635662) (lf 137451705614506) (lf 137451705614506)) (node (lf 1040479) (lf 936838887815741476) (lf 1040479) (lf 1040479)) (lf 3473693)) (node (node (lf 106113677910161) (lf 138550008840236) (lf 106113677910161) (lf 106113677910161)) (node (lf 13893181639) (lf 639585917903945736) (lf 13893181639) (lf 13893181639)) (node (lf 66527500754985) (lf 13154222148) (lf 66527500754985) (lf 66527500754985)) (lf 3490145)) (node (node (lf 8560118005452542083208) (lf 954857684640038940) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6510223439) (lf 666610814203101198) (lf 6510223439) (lf 6510223439)) (lf 7584211053) (lf 13087637548)))) (node (node (node (node (lf 1597587) (lf 16912769148) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 1144027563506122780) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573265) (lf 7674728318260832927758) (lf 123709085573265) (lf 123709085573265)) (lf 2007157)) (node (node (lf 80999653353768227677749252) (lf 1144037463741677664) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134702591025331) (lf 9372026947921477763116) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711950553) (lf 1044932980823097394) (lf 16711950553) (lf 16711950553)) (lf 16980599019)) (node (node (lf 117110136283283) (lf 10603446300) (lf 117110136283283) (lf 117110136283283)) (node (lf 532543) (lf 1044957718626762766) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 882798990016872490) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408183)) (node (node (lf 125905692598437) (lf 116561655005256) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262142083443769540) (lf 936823494652952584) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 136905372803241) (lf 3375481))) (node (node (node (lf 11074183301) (lf 131954482479132) (lf 11074183301) (lf 11074183301)) (node (lf 909327) (lf 7379508364282998194206) (lf 909327) (lf 909327)) (node (lf 1728659) (lf 6789140490831622602772) (lf 1728659) (lf 1728659)) (lf 139104933028021)) (node (node (lf 87420906365067) (lf 711647907975233552) (lf 87420906365067) (lf 87420906365067)) (node (lf 11437512784544570687510) (lf 9371954894725486215220) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1810587) (lf 1071964474192019524) (lf 1810587) (lf 1810587)) (lf 139105000128732)) (node (node (lf 10671579275) (lf 105563719991326) (lf 10671579275) (lf 10671579275)) (node (lf 4362592317) (lf 1044957720237375526) (lf 4362592317) (lf 4362592317)) (node (lf 7852597349) (lf 7674728341350577111096) (lf 7852597349) (lf 7852597349)) (lf 3408201)) (node (node (lf 126455045701766) (lf 139652204838996) (lf 126455045701766) (lf 126455045701766)) (node (lf 7315628113) (lf 738678309214519308) (lf 7315628113) (lf 7315628113)) (lf 1126030764498567338) (lf 3359103))) (node (node (node (lf 1122313) (lf 900827139132686376) (lf 1122313) (lf 1122313)) (node (lf 7583834129) (lf 8265096195010743402526) (lf 7583834129) (lf 7583834129)) (node (lf 974937) (lf 936830091722719252) (lf 974937) (lf 974937)) (lf 991351)) (node (node (lf 1140973577) (lf 9150296708473952649232) (lf 1140973577) (lf 1140973577)) (node (lf 136902151184553) (lf 9372081002112122585152) (lf 136902151184553) (lf 136902151184553)) (node (lf 8389369941) (lf 91270471270436) (lf 8389369941) (lf 8389369941)) (lf 3514795)) (node (node (lf 86441664369572064459407374) (lf 131952670539816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5704851525) (lf 15571083368) (lf 5704851525) (lf 5704851525)) (node (lf 7047274535) (lf 7674728344649111994430) (lf 7047274535) (lf 7047274535)) (lf 3473749)) (node (node (lf 92919941079177) (lf 1080950779503951900) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405666967755) (lf 7674674273965792755724) (lf 131405666967755) (lf 131405666967755)) (lf 132507192058063) (lf 1080971122617221136))) (node (node (node (lf 900812293645844612) (lf 1116999922857476160) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 29140480991253) (lf 7600959370658021179432) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023647) (lf 11007164452) (lf 2023647) (lf 2023647)) (lf 136905775456441)) (node (node (lf 114909770817673) (lf 7379562399781945344016) (lf 114909770817673) (lf 114909770817673)) (node (lf 1126004372394033306) (lf 1004393985495842824) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2089183) (lf 127554355527716) (lf 2089183) (lf 2089183)) (lf 3408159)) (node (node (lf 105563922088080) (lf 113261777895476) (lf 105563922088080) (lf 105563922088080)) (node (lf 13893165191) (lf 801728703729385480) (lf 13893165191) (lf 13893165191)) (node (lf 66527500509225) (lf 8781695128555888640080) (lf 66527500509225) (lf 66527500509225)) (lf 3195235)) (node (node (lf 15772000427) (lf 900818886352863260) (lf 15772000427) (lf 15772000427)) (node (lf 62127843434569) (lf 87970460172302) (lf 62127843434569) (lf 62127843434569)) (lf 7584194665) (lf 12886237248))))))
set_option maxRecDepth 524288 in
private def p29777 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bc627d8ec29ddf370c3d04eed8cba390a6ddc4f3092613646dd4eeb886e0d7c222471d8f821c72774ce6d0f3d1d963e0876508d93b9e334866b0a713b962598e5e9dc7187c3394ee189f6108c24e85148e6b1cdc39a4edf8f8e1d4e3ca87529dbb187c2f74edb8b8202641e54ed98d361b5276bc64b09da1afa76ac31f06893b4e09d8ecf89f23b3a768c09917953a8627c832f1d413b3e26d85090ede1f0437e8ecd8656367a765c6250ce53b2619a834e9d8f124c26d85089d8b1b2c73785089d8710a428d426585ce32aa085c2bd0586042c1324ec18a020ce46d44ebf892a3af62bc86769caf13dc1988e568a0b124420985049d7710f42684eb988420fba75bc6951cbd3ab627b86611d593ad623b8eae9d671a7c35d4e3d8aa206aa708c14f1c2238f2758c14f1c221efa757c5011d5d3a8634a8ea11b3d11fe23f84851d5f0ccc6d44e8589da115a3bbc72d0e661f043bc86fd0eee3a140ac4e038872380a383c7370e0d3ab619686ca9d570a4c6764ea98e020afc753c7a50e413a962e08d929d47199c33185389d430bdc72f4e1b9c36056274fc6950616396274ec4eb0bdd39661918e591cc53a6e2f083e89d3313fc19b816f099e1b5273dce7b0df91a8e35286a30a713a5e01c8123002e02b274ac43d0d461872749c4ff0d4e0ce436d4e91818e0faa747c43908ad3a3626c84f30ede1ec428586010d6d32961a18ca488a710e42294e8b8ef21dda1bdc4e11c29020e09a837b090d0206040800501053a2627586be9c5b16447164e8789f202cc0ae4e8588c21422741c6350c8614e2740c66509fe18c431d869b1d0138c621b8e309d031b4c73fc5d90bba14e273ec4f31b4a1dbc3e086fd1b3d39e627b8e789cf71f043b74e3d89ee38f273cc5090ede1f0471ec6fd0f7e38f272ac4f71ca938fe2738e3e9cbb13ec72e413f827e02fc0b647258e6e1c9273bcda5068a39d63bb87790e6539ce08b82ac9ce312842ce868e9c8339043ad4e6f8ede39b63e087be9cd716743084e698d2a36943b787c10f7e397a733c30b1c2d399634a8e6389ee198419186ca9cc304747234e5f89ee198419786ca9c7f0ca471f4e5d893613a428c4e5b8d9639663df87c10e5a0d1272bc5cf0d99395626c8e171c861ecc22f87b50ee21422729c6610646390a728c6611c8538ce27d8e329c9f0ddc1d34e4d8f6a1eca725c7b70eba1122724c75b0e7f1ed439f475d8f4a1d72723c4e11c8b10dc24584491b8a3692721c4f70d2a385c36587b31c831ed43e14e3f89ee1a5470b87b30f6a1bfc3e18e3d82b211ac3654e3b8dfa1f043b785089c731a9c3328e3789fe0cd436a4e358eb61ed437f4e33893e3892718c4490eba1e9437a814e9c5f15843694dbb8d6a14246dd87b29c5b199427f85850a721a942ec86d29c5712cc35a4e298c3e1ad2713c6310c7614e2382c7790e091bce3da86f29c4b13ac28c4e23890a1a2a710c6731c3f1ddc3bc87a89c3b0c846d58e1b868a1bf43e0872c9c3313fc33286d49c2f1a5435a4e15827636ac0a78e138dfa38463e086f09bb713ec6ed4e0f8c8a383624d868a832f00bc0cb4e0b81163772704c5710ade121a703c5b90bd138166fe8619003e14e20dec18d0ae206f26fcc08b014937b62a685a68e1737b438440af8ace37e2055c0ab000e02ba362c6c50e15378e2b685b91bc606fa6e9c0cd00a6121a3c7c47308ea374a394c78f0e51380e27484569c0312842d1868c9bff00140664dfd83220a7c30c826c8b63044401c812286c317d42d8435586aa110c1b04dfb8312152414981948d2315342d441bd80b606f2344c68908ea1a423c2c79d0f09050e0a28143004137e602a81be8dcf1ebc3734df78a6217a26fac055040214ac0df478b82860be2362c79d0e4d05ae0b580cc8b6316c42ae85c90a3e1e2c3d6877c8d7b1af425e86c486df0d5c1b74df380b6121a6f8c5610b511e6e2b085a68e731ce43c7879a9bdf01540dd4ded8f5e1c426f5c18b0086155c0d74de98316155430c81b1001209b26f3c3570086155c1b54de586ae010c2ab836c9bc7003c10046e98eda1ba26f0c18b0086155c0d64ddf8f3a1c2a6eec5b90401376e27484970a2d2b863e086fc9237153c2d240d588da1c043d2876681a7034c00780d4921f186415186549217242c205840907ea243a485c91b121a0fe4485491b88220fec570491391f2244c315891a9bb307e40f885510b49375e04984d09bab18642a6864e9ba713ec28986d309960fa23a1c7950e8516be27d849d084a145a2d6c5af0a4216b26e8c4fb0872125c2434b91839a070c5c84dcf89f6127c28c4db789fa36da6e6c5b90bd516ee2dd82009b971aac35485389b9336bc0ba8dc7827e00821d4c37906f606fa1d1c3a908e60e8a2dac5b70b6a13426e2c7711b871ed43ad4dc18eba1e9437a4dbf89b605342838dbd8de636ee3da87708eab0eb41e346df8dbe1d526dcc49d09f6105c6da84bb0a29119623584650d9536de1bb83ee9b6b0ddc27d841707d536ce35386d68bdf1a8436145ed8bde14ac2f64db18d960bde38287790f910bd617b84cf05e936be099813d02e936b62a685a49b5713e409d8da69b5305040b74da78642367a6d2c4f3091613542844da3932e368616489869b3f04c40ac4d9d89ae103c1e34d9b811202342684d998312065a6cbc039014d) (ReplayFast.packedGroup 6 0x3f1e0a081749f8b13543118da51b8a11127e1c4db1ec204ec3b78ae102ad3f0603b84a10b463dea7dfcedf07a93ef63a4875e9f770f6c76f86cc9f73111c6e187710a0d3dae26e835f1ed6111a3cbc3d50c0a1b7e36f87969f6f04cc0104fb58cba3ece34a86ca9f6305040b64faf9e321ad27d6c55306d51966275851a8ca7196429286529f57127c28e470b9b321c2c1304fa989620f5a7d3c5071b8a11227d2c13302293e8e2b681be9f43116c6f382b69f3f1a6c36b4f9d8b9e1b3a7cdc49d0a293e662a7836a9f1b3e343384f9789d2125c28a4f958b8218127c9c3ad07ad3e46021855703613e3e70f850c9f1b119c1c84f8b8d361b4a7c4c3ad07a93df624d868908a63a3c2cc8f349ee3168c3444f3580820daa78ec5cf065a1b3a789c5cd07a93b1e34a8e568347153c1b341a1834606841b74eb986ee0e7a74dc4e90a31399e019803708a9391602884869c7f19142294e0587f217046fac3c507aa1d343a24de389ea3df26e4c4e11e691dde27987769b7f14046e44b9189e636fa3dac6611e391ebe26a8e448f5b0c2c71f47a585a23c4a3d1c1911c091e7614a8f708f2b106474d478989fa3ae20cbc54b032d1dfe2738e668efb13cc76340838a02020a3b6c18f1be91dae0c78de28ed3072c5c8415b89f2056a286c4f30a1906560c4819487af13d41eb4449886e1122222c4370889112e21b844a8a1713cc28546cb89ee1b2a0afc4f902bd055e27c815682bb13e40ae46cd89ee1b32364c4f70d911b4627b86d087bb13d41ee43db89ea0f6a1eac4f507a90f6627a83d8833306240cc41938312064a371c79d0dc51cee3d7873a8e131ebc38447498f2a1d22376c7950dd91b763d286dc8e8f1e943d144b58f6a12d2395c7b50e8d0dd639583748ecf1cac3c446e58eda1b9228fc7ad0efa147a39dc77f0a3d12d63b584b488db1da423646dd8ece11b21bac73b06e9000e36e80028a0b13cc2824f878262056627c81588a0f13cc2834113853e1864089826c8d9f13dc3674da789f2369a717c4ff1c5d3e160be8ef09c4b13fc71240af831a02ba6f7c18d1bdd382e0c78e0a921f15544874de9854637a21d4c18d07513e0e2b68dcc8b77063c2dd4db389fe36ca0d8c18b036106be0c581ae86cf0d5c1b3436d86ae0db230ec43d0c39045621f81148357062c0d541ad831606b20d4c18b035106fe0c681be8a3713ec28d451989f6146228bc4fb0a2d145627d8514837706340dd41b9831a06e20dbc18d036d116e21c845a88ab10e422a4459887211621d9c35b07650da61ab836886d70d5c1b543eb89fa0faa28ec4fb0a390e061ac83808403063c10043ed89fa0fb21f4c4fd07d10fbe27e83ee87e313f41f846db89fe1b6a369c4ff0da51b5e27f86d684db064413641738a0205ca0b6c50102d936a62808da882df14040b741718a0205c236ac4ff0da91b6627f86d89f031a6c70c4e958cd23a526d7c5011b5d05d628081749eff0de42434f7d82ae12c41eb4f7b86ee106c1d34f798b82334a094c01102513dde2ce86869eeb3ba43394f7383662e52717c66b1c5d3dc6147829719dd04fe280813e9c9718ac7254f6f89f61284211851c9ec718ac7b147798f761d2e3bc874a9c9710dc27383111c953db630f86888e7f0dcc3aa83930e7e1d1a284c48d0a111d6e2a885a88a1313cc28487710f6a1d6c7754e4b8d6a04747254f6b9c920e427b4ceef0ce93d9e2bd8f269ecb02fc06180209ec7139c1888f349ec313cc2844f5f82763b327aec2d31eb7197c3394f598b821ac27abc13b1d411ece32e869509ce0c4431287b30d693d561968ec49c7b062c71e4f538c7e1a2a3a0c69f0d3a14e239bc7a50e811bee39b86fa9ea313ac7614f4f89d63b827a6c5750c1d1f0633b879f0f7f1f0427b87bf0d953d2e27d8e249e930b5c1a24f479c3e19da73cce7908c2117c6d84ec389f605e47614e918a020ddc20d8e909e8b1d3439e4447886e111a7a1c09902a13d0627d85190a2a3cfe214817e8e431c043d287211e113cf61af8d729e7713947804f39822e1e0624d87809c6313847184f3783160aba79ac11d1c6138ee26d813b1c753cce332868a9c7713e471d8da69e6304740a74f2f850609f40a74f2d8ede1bf63e086fd1b5537760c78ddc9e57045c0a74d9f89f20cbc6cf4f29886e045c2244f278cbe0b4c33b4f2189b604ec27c8f211e4b1dbc791c7c10dfa3b3627c8ecc9e43124c2844e9b86ee3a6a3b0c7790ec11bbe39b86ee8e9b1f043a64f1f8d4218fc35f4f1d865a3c223c8ce6d0f213c6e3438e951c593c6625984a5029d1e0621c87809e2f118422f82c29e2b10dc247811d0c5213842244f1386460d12788c4f31d8e39d477e47938f2a1e4a711c4771c453c3e33385850d0d3c3624386870b3a0e02785c57b0ced1c6638c89689d0b32e419f8cb48f0318f47424719849a2542085c51f02161e0439587189e1306cc1614ef9883236da70dc4f91c351ece3398ef90f6536c627b8db09e0f3bbc3394e5b89ee396a782c61f0d7d36ee34a8dba9e07048408f80209b770c443128dba9e0302640a64eff8c6e14e2710c4931b4a18a47104efd85aa3bee18183449d8b13cc26c86951d893be63da87a08df31be43bc87ba9b6336c40ac4ed989fe3b6277bc4bd097e0be277ac4370c46112222bc4390c96115a779c3e301a5)) (q (ReplayFast.packedGroup 6 0x802877c35f1f7943b620e851aa14b022c85250eb894e12946d84d3584f234d2874c1ff0a711d8639287ca8e371d8438d50e7893a1462872c6290c4a26f2871c38d19852dd65d980e316e904b6096896ea1bf167416d8e710d12120432183a721b3431c1cf50bf8daa1b5c3348e7f07a7192435e412d87a6248c4b484e1025a05f40bd8973127643644bb90df217e25e2870c09906be2faa85fcf4f12d612342708d9f0dfe370c85f86bca1bf13ac0bd893b02fa22b43fb87f30d363a044ba8f0521bd436645684e121b225d431190df8cbe123c09884f9086e436c37f87011b861d1c36e844506e20d741af896b093a108c1cf85750b4219d41698950a1b704c485650d9826204ec27c84e1086e38e44bc8695065e367c33086ff0e021c1425a87c907560eb4368896d0b9610741f4837106ee1b74246896aa1a7436c3ac509b865602cc60e412d92460f4c4b490d3025a25ca3dfc7bf0edd04b684d8971025a25e435e861f2172367c49d8177115a43644b390dd8d420ccc0a082f9053e0d2a86cc4e1023a4362096c7f30fee3a044ba869b025a19a435e90dd0bc239fc4b6864907ee259c85e8dc59b8a3c5286ec3350dad403e73d90bc825b1a6c76c86d3066e178449d896d02620fdc1d680bd201d049e0968009024d2e462078b90a1b72b846cf50d98892370c3b8840f0a0d434e84d90d312e23d544bb50d78c4619ca86ac4a10b3a0e7a869d09b12d225c44bb89791c7225d43118da50ee61d1c19a865f0ce64346163834aa19f38b434450118ace06fa785c00700f50f4e4b483d3124605ec49d8f0b12f23f166cf87050f920cbc3308f9c9e173c2c7acc4eb216938d60ac8e3508913c2e0be88ad202225da1e9c96f07a6426c49189691eb225c44ba8da50cbe1dc43b98dc30e8e3c544b38f0b1ebb0ccc1a5476d811e1db27acc9711b4a1dbc5708f5f12753c2e16382d91e150f4e1e98923213625c42708da50ee2370c7348449023a259c76dc63f0d7939a630f86bc87a7248c1e98e6912de25a44b889771b4a1dc4726872b09c224ec4ba81770c4622b420a8f59095e3b6a5c8c099172139a684d896912e225dc71c8f5512f1392e34a8e4a87a7426c4918155030239a44b7843709c225c44bb89750c463f146d2835d0ede1dc43b9872b1b8639343a3844915c204ec27c81310cbe3d740ab87650ce225442ba857912d601dc1d183f3083625b41e985c10796052435c4e6992de25a44b88e6912ed433625d85149d033a0435e50cb81160802864cff90edd431e01b836ea18b0d6c26850c3863a0d2a860ce1f1b4942fe30f8eea9d0f0cc474350bd89aa141a85dc5e107d142e673d8da4a16f0bdc36750b58d361b027aac6611ea939a67348e3912f142ce2b086a29d5b1a5475650b1890a05d2857c5610a9a14e2856c32b1d0d3c2e7858950a15716f404982009dcb1c8c75387050f8a3b92854c03b0361429e32e8672a14b148c10043758b1e166c29c400386ea000a851c6a705f1410e05a904307b142862d1868ea13f02d4075509d816a055a84dc96f091625c284cc5e50bc614e284bc6d30daa172c18e908da11a0f6a6cfc13b1b3d425609d8158a1270e042435091823a318a847c0b50f053ef626e87551f7a11123a5c74b0f913bbe2228eef0ce142363ab870702b5422e329862b023a42261888c60a10f1bc4570874d210b412c0ab50838bee0f2a840c4eb1e3d41fe059815aa0fb15346d6907b8a5a194283cc55306cd41de2d08423074d1d8e3b186fb1e0141d63d490739d163d8230bc6170ca141c61bb83e89eb70b347ad4faf8de639347d7506f895e0f2a0a7c13b029d41b6745850aa0d700f41b45069807a154c1b6506786e63e227dcc4d50916101c1af8fb8a0cb0314010506380aa06fa830c57f1e4d417e05b83d6a0bb1994347505b81de0faa82cce7b0a0d415e34d90558cca1b4a829c35f088d2fa604c8be8a0a319847d9504f8b3214e2826c55706dd388632f8e209bab0ab46ea82b68eeb1d4c3ba504b88d20f5a824c3f71f11411e0988fc2a08b15d433850438962055a74dc4971d35410602781f2a07f1274211851ca07b0d7430f8452a0771bcc0a650398b3e1a2281bc7530f8e1b3a81ac5610bd540ce7838448a06300f41b5502f87aa3b7c364502d810e02a2815c48502dd40a620c8fdaa04f167c16e8688a04b00dc03d5023816e03aa810c3cb203f1d2437b501d8b4616641b550038d2a1974801501181561704808501b8672404a80cc07b202f004409150158c8a0b7434550138d4e1b52808c09917e5403e36a86d3063a172c0ae83d9201b1d4c381500b8d2a3f8a804c6a109a13ca630f8f28a00f1a54364500588d619ca801c5cd0d91400627585149ffb1d347368ffc9fff3c543148f069ffb0f547fdc4af0d913fe65708e6d1dcb3b946cf4ff78a723fd61d785db07d13fce3a983d89fe31a5432e86c885e70bcc2684fef81660cc40ae82f70d953fb6019807a9fd739b419686ca9fd3005c0914fe78a5a193a724ce4908893f960478ddc9bc71c043a88de29fc70cbc7e78e5e9fc3110c3384fdf8cba1b2a7eec5d70d9d0f962da83e507653f6e1bb83ea9fb33c3c7ebc7410d7d3f5632e8ec48f070dcc1eb473b8e761e0a7e9c03706d13f4604380ac9f9f1f24382815c9f9b127c28a4fcb88e614527e4c1bf03e9) (ReplayFast.packedGroup 6 0xb7c4c3865f0486260c4c09109058e1d8c6d250b9826204ec19790b902b144960bb8764a2470fcc1fb840712fe25f42f085a10c1d4466199814105f143f60a081709c432b847af4c9d88ee120c1d24c7586fe03141f5476586660d3a38dc7650e3643f41638e20979b01dc5e64c319862446413f827b18f130c66188c9d052231d238dc71b125944563308ec4a1fb1c6c87e413d827a04cc0b750fd85be24ca7dbc62b0f5d3e9613e82be9e4704f47d24ce1866605c23b2c71b048624ba38dcce10eca1c6c121813b136e3c54791875899c31c6c26d82430eca442409d8f251ec11d9616f871b0eca3edc09d89bb1d9a122c26d86ff15c21bcc6e1876f029a111c1de85068ecb0b7c12189c28e370b7c38d894b06660b7c4dd8fb719c20b643b282df0486270c4dd8fb71ade22e4872c177069d35be24584e1081e141c3b88dc31cd211223b2c653139e18ac638471b858e090c38d91090cbe0ccc4a3894509b618a43b247878b06019437287868e37090c16f82d90e3626dc26d8d6f0ca643948924d6f8cbe090c4db9109058e35ba87ac3e3086143ce01880a6a0670fdc7ffc3ad07b1352e13682f88e371c6c1218ce105be0b6416391090c52138408e903318e2196c76c86528f67047461d471b84860b6432f9109058e1c6c6a589bd0f6626fa38dc65f22120b1c38d89b709b635be7b087638ee61d1c73486728e37197c88482c71ffd0e1e35e80091bf9090e67082df05b20b1c121834702f61c6c1c38d6f0ec6197c86989448ec71c6c3b18f590ca64394892865f21e5434e2478ffe8ecb047481947638e361d8c35686250622194c3b2811d18c11d8e09d817d0ec6367c37f8dc31e2a41de63489bc8ec726fc45e84e11e2a04743b14d6f870e0b6416f8ce104860d1c38d817b20ee247c85686ad0c4a194c49b832f1add42b66348934a0ef0e1c16c82df19c2090c1a3871b02f63d643298935123e18941958d6e870f0b641c389248ddb127483b4387858e0b6416f8ce104860d1c38d817d02f6260449e88af086e123c32f83870dda422612b89848ddb04c485684f90e021c0c36e86ed06e242244bf80b506e625f424e907700be02641fd80eaa11310742f083e909961b5a1c3c13109f2197c247843713160cbc6cf87010e0e1d1c75386dd0f960afc1319089091e3bdc770897d06e625fc20e8677070e35a2844c98b130a19dc2fc86ce9e031734367471b930e05f40bd8fb70e3613ac85a89331376252c45c84e1027627446cf86ff0de63c0238dcfb70ca624cc38d89ba9f6f24cc08e89ba9d3b04d47db424385b20b7c67082431d393c4e20483ad06e63c4a74ec9bb130e422430f862b1d3a273a844c933130e26ec08e84e1211213ac7a590b508ee12244e88eaf0892434c4a550899266261c4dd811d224d1c6e4e7862b2111090e121911505be0b6438d90fd128a3abc23b8f4b0ca643944de8311196543ce2478d4b89c2047487a4765937e26f419783111a951c6e3b28243222a0b7c16c90f321fa26e438d899f0af244cc27591230bdd44ce3299125937a0c446ae471b893a3d2c38d50fd8486445408e84e1091e43cc16390fc8f27107c28d47658486445467082df05b20b1c81f911f0f263b243b2511f891e12544cf4793a1e61ecc3c950f38c3e3a7487247938f2631a627587a78d421b023c9c653137a047461c47658cbe40fc27c89bf135204c421b848f0c52138408e8f151ed21d643b28373070e26d4876841d09d6194c6344243a22a0b1c496848f0c52197c121903f1252137488f4243848604bc0988eaf123d090e498865f222a24b4314848f05be0b641638793126e19cc3cf87a10e3a39b472687a7123e3abc23b8f4b126a137c8798e170d2a09ec36486cb04860b023d3c32f1f391e4e498892d0c52123c898891f0f2615e4494849d1e9614743298425082e229c49580b501a630aa3c9c65f0cea1e9c3c986a7066a36cc36a85cb08ea3d2c28e9125126944c681585191d3311d423b8e98a05712fc25e8337205644a619b86d4a24f194c61c511585b2249489384e1222a40fc24782d9058e25f432f835f225213ac4c4912f8c463c1a894d03f12fa0d7c270848f0a363e1487683f3115e25fc04c83730eaa0eb439f87450e9a037c1eb5115a24e0b7c16c91150ca644a44c4512d884a01dc24e83a6a2571274212851ca253188c66c511589d6439c16f82d922293da62478f69089144562f79115130a25f42bc8ccea24f0b644c0512587e63e52891d115199d44861af8cc2a23f0d7c783cf07088944761d984d0a2371c143915119986a09e46164ce185b2049a38dc65319b10a66224871b05312f462e386b6979b168421383a2840b2f34102821304222f5a5e6cbd1179a085c6705117840a08541088d2097a308241038bd0a22b3aac2d2852d0ca904a60028128a22700fc0d8c5550361442624991089dd31b3c7748676a22312947b0510f8d9e44367378506a21704c44a55109891e26da883c5650ac6121a882c48b091a2682881c72b07953aae2a686bc86370654362831a9a6b34d48818eab1a65440e13e828119f534d66818d351ab9440633087bf8f7e141a87fc62909ba40ca87ec65f206523ee31488faa1f718947bac6951eea1b2a87cc67321ef387c28350f5a06643cc3148988a1e7188c81945bb85f216ec17a50f1800e))) (q (q (ReplayFast.packedGroup 6 0x2c2c0cd81a7034a13c427f84fb0a0212dc2388a91146a239c07e80ef13d62c8457b8b1d07760ed41df813b16360dbc1978f870dfe1bcc25a814d0d2a045c22b8a8e8d8728dc5a286c314652a26347868b0b0a3a0a542c48b21791b0e0cd84fd098a130c27f84fb096e11c43618a91150e101417e82fb05420a8c18e8e8f026246cc54546c38336131426184fb096e2a1417e82a30d8604c48058a8e950b066c117866109fa131426184b708e20bf415082a30d863a3c7f18a851512101409891b3891642f473d815c9fc71a5476284611fc528ce0cd84c5098613fc27d8501096e11c451c8a3505fa0bec15082a3063a1b0c7478a32946f08c45a24a33946628dc598c66109163b12597c56d0be12c4627e84fb11ce0fdc4724b0b83362c2c10f8b2f04662cc4118822d16222cb42b68deea36313f428091af811e015406b42bd850e0a2c67c42bb857a11ac15d51ad804a36628d5c05b00aa0faa8d4c0291b31469e6f3836b006e07ea8d2c3971bcd312e8d28c4b0522339a8d2c27b04f230fa8d1c5d70d9946861b983fd07ad467e2428fa30da5467630c826ca2c300c40769160a337126c276863d08a546662ef837d07d1465e1cc854f006e0db284fc3fb213d465624883fd0a0d464e248850c86c314f41b051918842182a7fec49106e60ff42eb850d1ffa1dba8c7c0551dc5463622e84690a0e39ec0ac518b8cbe15fc33a43d5a3121b2422f84670a0e1dd41ea51898f8e1f243a98e8b07aa117428350378b9a3c4c3309036a30f00dc2a7839906d5461666885ff1995460e10f803b015945d641f85791061342e0d9832d1a151e8e34d8ed90cd627fc8ba86c10d7a0d2c29385330f463bda8c0c4ed06dd45fe0058019015945f62a986bc971b074c0e681db171945d68ba8ebd22fa1af25e9cbd319f6084c5f24bd38422085c5e9517d8696090c7c0864905c937fe6ff80a6a2f715541538654a2f3002405351778bc210b430851759db21a6c36b8ee70b72451c3605173800e005c0925171800a0044092516b8036003405651659dee1b028a1c89b0af22222891c2d906953e9e2458fa6a01f122c8074ab385a62aca87bc4db156542262aa81aaa0c7090c1724feb87560b927b4d05902ad3d1e87b86769567124c2bd8f471ec12abe06385ea91db18a47b441538ada418a0a5c14b094e054a3fdc40f081a22da1d5c8ed22860b6416f898709262abc49e8ab3131213647f5898b066e0eac25e84bf205644a436b8177090a172c7b088af02ea1dbc20780b10e9a3ffc4bf85e121110eae55782d9127a3fac4c5833711da450c559898909b20b7c4c3865f09261fec3fc8243058e0eac4c2916b0b2a448c283876f0e9a182430885cb0bc225fc7ff83ad016e0f544578373084e25f21d5c4d9092645943b887730e561d1c3398ebf0c3e25f424c845306ba10342e083c5079e0eac1d6897f1d2222bc04c89249fd70b6416f89871566262432f869522e23fac3b7517185b22acc4c488ed2286136416f898722df124c7b04ab3848613b4476914305b20b7c4c38493058e249426d8ab31ec1191e27686470d7545b61ec84a30a0d45ae8b586d70db219ac351516b8bb2177477386a3225145a619b8f64a2cf135c8b2c40d0a0d032606580c90041458e01e9161810e029a8afc08b014d457630883e30c111cee39d8582a2b7135c7b05159807e010c22a51578a5e14cc2f551558a52002c29b81230ca23a3a8a9c5230bd53b8e0df866b0ada1b6a557c2d911da450c77184d9155e124c7b0876f15c245547664ee385b226247719152a1d704c432f8493065e43ac7c75153848613b40988aaf0cbe23b48a1849305b20b1c4c5832f156643ac7b04ab38cbe2aca7c7d0c91ec13b8e1218ebd89da42d2559c7730bde1d1c7714ab18926104c7c78ebc955f0b6416f89869407136428348ed85be0b644c3915302f60b6449e82d922aa090c274849722ae045c747861f08aa0d748a98f9702fa0b64163865f11da22bc49290db0dfe1c043958747140625f424a85790ce9280e1f9841722b225fa4ffc191031e0bd2476c2d90486454c0be84e9092e455c08b845506ba3a3c2a98f9707e63b3437f872b13fe231447b8ee1083a379c1b588f509ca0eb41e3803d013a08ac47649ff8dfe1cac098865f07e6280c4ff84950952261420e897e89531c0c3a9870109f212a2501c3f31dc2105c5019159156527fe1f98ab113fe10745579159813213943aa5157a2a605f40bd82d922ad12a605a83730dba12a41eb5157927a22bc492813b21b640ee37f809909ca40ea8aac13b1249454e74d82428e970eb42e683cb0e961b228a8cf571279453e24b84e92293114c8a48e8ea29b05040c0514b9d1e114c08891498082048a8a3c4bd097e0bea85bc32f216e367a8a2c4270b420e9a30bc7410c2d450e16c8982a2830014053513f9c1206fa60cc3fb183136fe6d7913d02ea36fc266837f07d544f6241813507d644ee1d88020a27308042dc860c991f08dc6475137865a3efa89ac039007a11527dfc5d706e60eb47df86d0a26715e46c64f65827a3d92860c7410d813d967b28dc7827a05cc0b881351b8d01ae038806b004138de04380d08ec71a9c71b471b80ee041a121c2d905be1d8c38d8243058e261c4c189811312442432f8623218219ca893c13b1e4a36923b1c2d90e36) (ReplayFast.packedGroup 6 0x105c727500fa01a0f5a805c6b71fc712948374fdb8c4a3e9e2e086b295ab2b54312862315492b56555862915a93dae1ac843b090d3d4e05080a3004106860d081fa8a57148c29585aa9e87352462c84431a853c761d383a10a9e0dba724c04b006201f241dc43709ba12d241cc83910760082034c49509c60d7c31180679c920e42000c067000201a2783c65d0b9a3ae63678edf1ffd216642c885b004139e624a84dd06be18a47834e3588363f6a702c66904d91e5e2e0857908120eb41b987969bf7127420b85169beb138c1af912e8e37109c38d4d7f883e145c239847707d635f6266816c9a3f13748294ca58af615e44ab4c1385a6462a559c65f15652dae2728f42812312ec0484b67891a3daa58fc2df163d2c4616c8b1096cb198478e4b6389aa3e9a15ec28f05792d8688489ba96bf0b6c1a54b5d893640520a7c4db029d1eb609d87ac88a3154c2284b5b80b2467a5acc08b23051e5624f8f32832f13fc3ca41898312065a580c49716012d5e0bd913096a70aac8894b5189d63f325a7c6a11dad2d261348e94968f0b4470e4b458d2a0ca473c4b4387de0fb41bf913a968319ac33486a31cfe1b5a1f2c4d1012302441f24b3f875a37d259ec3ad09c6381259dc2b7055a18643274b39875a4682436c33f194921a643388690b8a2282435cb3910d6188c4364b398c52189444a48678b82171c4334b378f863934358474b87f21d2a59ac49709d2114a596c35b0a660d64297841f16592cce1ab83590a5e149c24e8425073e0e8403b85a6965f35f42fb8d7e965b17a41f44b2b8bd20fc2593c4cf0d812c962e885d711452c8e8a188988ed32e343b48cdd03a22e5a590c46b02b12c7e2cf81f885db0bb42684b1389c22c4a58ecc130462347a442c3f7080e221258dc42106b60d6485d4b1986ae0d6486a4b178936115258ad00f02b12c4e08e813b1c690dee181837a9623066c0fd4b0f826e121a1bdc11d06f52c361af88789617223c1af88969613066c1574b0781820ec41f54b0588323ae2581c5cb0aea1822580c4e908a91146228836c8d73163482746b38d66129435c4aff89b63e3a1dac13b07692bf62858e7b02b52bee864850a88fb29fc23e4af9800a001c06b4a818322063c17e48cd8c3a14e22a4c33d0a91156e2a884f1807606b2238c55103da00d40d641e783ce11c2262c70d0dca018a261c6e50e1911f623e8b0103a22cda23ec1d315f10efe46a90eb119900ae01584f1053613fc28083bf098a130c17c43bf8ab60cea015c02b077e11f457d81c315012bee0158b4308fb07040dc81b70ace013c23e8b3715f3076c57e447d8382074c0e8847c95ef15b40dc4a8785360be2541c2690c3929fe2b381b894b701540db4715809e06ea388c04f036d13c601581c1168e075c0ec81c9160e2d7c2388b4288fb2c1c02781bb0ace2d7a238c04f0ace06ea1dfc223077e11c423e8b3503a62cfa23ec1cd03862cda18ac4c3096e1b02015c54914b613c419e820309fa13fc5a6802b0e521c5423e402b8a920cf4101826f062a152453f833d040609bc01582ab16d60c5c3578b64805700ac0a48b2a89e313f428080d90e2213c223ec2610be617b45b384fd09fe11f2540cb3504722ce253fc02b012a08aa23ec5d108f9296e0158095146d28e607f860e946f066c1154a33a1d62752518c32d065628e2475c2f70da11c4627e8501016e02cc518470985b63d4a2adc347166510ae1c1842a8a932ccc27d8501030511f62e78a868867136c2488f8e832b131426184ff0a0206521dac6951cf1065619d82f8805700ac27e8501032a036406f84f0832b080c015826f08fa00940c987090e220ed4111805f09fa13fc280819508e217b41df85f303ea098419e843306762d42219c4ff0a020c9c1928a38832b15245b3402b876a088c2a4847d076a080c13784fd09f608ac045802b0e1e1c243b387110ab62c145b08195164608ec5a788eb146617cc2ff860116ba2d641cd80fb086528ce11b8b4109fa140413080b3016e28c40f3860914b523ae27f850111af0cf419d455b811613f428084710ab62bfc11b8af901a603bc57d455b8b7213f427f85f10ab617b42f98471077e06545a18237046a2c8458c8b1f0a8a0bac2c18b15070613fc28082b906762c5c19e82d904c20364040419589fa140402580d680570654015854516911b0e27e84ff0bd9152623e88d70a9223aa015c189032e064c0ca8dfb00561504361454984de152410184fd0a0208e411f823d146e2c9406980d901e228cc1304a3789fe140419e8a3706762c6251bc4fd0a02034c07791b1165928ce2fd85f716ad23ae47588d68abb15742c148eb89fa14041198239047e2cf45898055010e035a472c0d9014d15260c482030e26377c0cb8193032a009401585410a921b0e2a286c316b5235e1da8221047208fc58691b116111b0e5818b2716c62d4c228919689e3034c592447d876a2cea238c4fd09fe115e2dc8b2e877f13f427f85b90ac217c21dac3b5043e2c3a1dacb0f1616066c51b86c3076a13c422b84fd08fa11c4098832f21d605743818ae10ea61dbc1df88e5150603e407e80ef16422c7430084071502235c53f43bf877e2c4426b83ad0a0e11741eb48d78b3a0e9a278c4fd09fe2a1c1df88ea88af13f42808a3111ae0efe07e80ef07ee2c721dac6c3146e)) (q (ReplayFast.packedGroup 6 0x3c661b991930ede1d3482444a58cba1f0433b84a520e91f0632e87c084cb0b443378264838b2e2c63f81c519253bf6098832102b93b667368e8b22211cbe39786f31e311cc63cc8ed90e613bc62758ef09db313ac2d7851b085209544d14e3185c632aa712ce2508ea3b62398c79924ea48bc4978325027649fc4c191fd1dfa38c4181872f0e6226dc70d86f30e8e13b424c90050c3e3cac747527f84aa27042138247049a25c44ae819b00ee1c6c2d0860b02a607d293ec9310606261293dc0bd12b149e64368caca4ef45f41b74fa189da3e8293ac9a124aa24a275bc30724ad1e663cc8eb7133149ce25e86d4a4e305245e552698662056a793c2d30af6197c793879f0e3a3c221c9c37307ea0e4a75bd26924e21e644c886231d6e26547c692729d6f188c3cc8927027610a475b899b245640fc28d8475131a12f436985cb0bc248044c74eb789f21a5475b5273a2562632938ce9b24d149be3698b491cfd3c26098832b1e1149a63cc926913251c86098832b0e423b32934d26324d149b6249926b9e4a48da934c799124d499e3ab870702ad49963a69052a407120423a85a124051be637c86b69563197c5585263892648dc710876ea4bb49743d452618f8a497e3a38670a4bb3a2c91e41a180ee16840d08bcca1af123c86b525b8c463e326fac4951be9418624a90609e5713947954a2194420d7c50b52478f9608e43675111a2223f7a3ccc2d10f32491a92ccc93046e30123ccd20b0f32493e12a89ca8f33482c19e866f19560b9c12988bb249e334a28fc51f0f31495e272809d02a1491e923920b1389491e92392559e5a1df2923c93524172d1c923920b125d47162e091c4a4a70b1c72d5251867632e2927ce9b207e10a46638611077616541b38cc2a49b01dc084524b80aa0332900c35f2402419a924d135014d48561e292150d61491e5a39247207e3a6c494892d06be188c661907919b1491e5a3924584aa24c2921c78f0bc2107425d84bd07d21204369500b8b82139c04c841102a21bdc37d87490f7a402a833c3f520cd4906129901f84aa22da1e3c3ad203e0f1a91fc9af13460eb41b980bd201e056a91ec493246d3bd626f8ef4a477095412988f6a47310946ed523789b23d8291ac4d921f3124c87c500588c24012919c3e1090d482e271849324152ce605e8b38a463109c308521f9716074463f5087816a0eb48438150a0df0c94182862505aa41bc1a2873108c2487a33cc579092a1d1c33c84671d7d48be24984d724173d843b78ae10e3a0b44905522b885214727c6c4091f1938c624786291c61408604c902116d52d1e1858b469c6304ec08e83031c61482e32f83210262482a7c9c3f71f254806900922aa45b0d7c9154f8d89ba0d7c2bc8f8ca4370eb490d4fdb860a3f6a915c48f09ba11126fcc21f1bf13e3624a8f8c8c93192431c8538a45310747cb4eef891e3bba913c61f0ce132ee65d8990a44b127420b8514a447379c1114f8d888a1d7c6e187430f423e322dec5bd076548861fd875492db25640cd896ca43f1d1c8024cbb86be32ea90ec623236d486e1fd83d6a43348541e6508f88160eb48474e03892e380a86cc4671f1140f624e8377082e0e8239bc497226a4752373c41706ee127486c90148dc31b9c37046798e8e1cdc33c903d072132ee65d81a319891e3e2f0841d21da1e3c28a5217883e31d290ac35d0c3e2cd2909c65f05a219ca41dc3ad1075484631186b4a41f0cec17d46db8cd61b6a906c3311f69482e0ae8237058541be271906ea413106c6db505387f202f4829520786fe0172902c3f9017a057c8069052a40701dc1d352018ea61d7a8ffc03b236541ee290907aa3fb0b544c951fb9a720a446794c4b989633bc695827f18a547e629385350ca147de2b681f8a3eb38240dd51f38a5e14d43368f6aa3e3149c29785a4965714bc1ac853306b62caa8f7c08723db012c06651eb92b6018445951e984860d4a826c04320993cf62bc8f3ca3cf0da41b38de7006e153c0fd51e5a2fa0d9a8f1c2a523c300fc0d751df873616b28eec07703f1476e0cd82b6a3b3021c066406fa08201bc0fd51d7836e06e402c8e08a3ab125c7018fad1601474e1cb8e6706d53c1e1fc83311e0d36b67368b649a03084468043cf8316063c110437583f60dd46d643c98792128c1e751d184f634ba7d0c64b1f4136b60fd81f10ace36b28e7c2eb04453e661ca8f98a39b044414e826c9deb123c77a51cb85d608828e4c2cd1315471e3578d8aa38b171c54f51c38a4614c432851c1816a0f5a8dfc04b00f146de34a91b6a37b26fc1af89a8a22707cc88981faa377154c01e836ea373095c45a51b7966e3ed28d8caf70ed13ade8d88eb6a3130eb41fb85d723121b3a87dc3f70a19419616690fa8183030483251b583fa0bea8d9c555035d46c61db87c2a1f7197487d51a1865630728cfc42107d9465e1a38cb4a3170cd46d95041a08207ea8c1cb1103364106820807aa2ef153c8bb8608a2870b641a4513b866a0d2a898c6950f7d2c1e1bb8b06876f39346e184e3091e188c22283b7107544be2aa86509baf13fc3538dd705f53e867d08e8e876f0edc3584fa189323e82889c04f037d43560c582aca1930b344c250bd8966056a837c305068a386c39784b31c9a0c1431286b4a0a717447ff504f800a001c0665015893a) (ReplayFast.packedGroup 6 0x30ba13dc27b18f205245df427b84f605240e18bc084f7070c641427984f609fc148829304f2313a13dcc3d04f633e41418ce884f709ec14a8cea987b30f4620827d18850a4613f8c4d0502318213fc297052209fc69852fb801e001c03c52f98c2a186c15a52f7873a02020c4c0270312019297ac1792255463605e813102b942162a785aa9f3710947cd500f866e1e8a6bfc74d15c204ec84243c789ca380c59a811706ba0f1c0a54d2f883e35fa145c0bd064a056c8c6900e84e709cc145827f1a5d09ce62c827318a14bce97992f5188a09ec67652f5852209e462852f399f6318c13f8d32a5e32e841c68d50a5df0de41d252ed80360034054467b8aa640c2328c54d0cf61942975c011002e0342486c603071e2432974c5f90bfe3642973c08f044d4b9609d8e7ca5c704ec261c65f0e4106262618188a5c315d47a3c4931e8d4b7e312865f246911f623e91d69ed304ec24984db1ed1424e31292349f87124c7e14afd82762bf2714ce291c0531de8498c76a5bb0ce40a090131b6612147f28174a5b7124c2bc85051c3e19c267ec1b31a312e9e68c81cd0396070c6b58ba719fa3bfe01a86bb8aa206ba21fc43f087204aa323c4ed0c8e3bfc35d51e18556478296cc0470046036c03252d7880a3ea296acf031c0542c61f290b0a5a7188c33a52d180c234e62058ba89a5b3b8c8c7813502e933ce6798ceb1a620a146964cf399e633e41398d3899e709c413c8cf287b31d3473683d8a59f178482b50d99cda1d342eb90d90d912c5e32b8b170ca14b3615391b2a597013c0ef807e99e333c40e68cda98ef31dc0ec8c7aa127074c0e78ca69c1338248494e898d363a22964c33d05a2368a963c66105854ad626b840f0a15043e0878122a56310e421e8656a55f0cf43a84ffb881e416486d4feb9fd60b8a1ecc3db07b2119c7fd4d7f818e35fc0bc84bb097e0fac933c48302d912ae25984ab01aa057a76fc40520861dbc95a92ae87bb05740ad846908d612c425983dd1dbe1b42841c405256245b43b7927e82af0eb41fd80b509ca026409d815724ce1bfc3959082a58b1a9c369506da0da2d92961c2df06a530fe6298c57052630fa960c4ed257f18f42f752bd88523eaa95dc45f1c85497e26d8f608bfb1364249865d1f6a1efc8db87c50bfa497a232c32908c94ae618e815aa56f165c2c586a288cb39b45708464a4ff05740ad846124fd410e3a68ae1208545b6381916d0ea611741ed52af8a16143425192b69f53136428544a79f521dbc2535203802600640665063a0c60b8a6bfc1791afd304e24a8c12812313340484445891611128aac4272405347e2468d1e9c9303b47244f0d9e1e3c3289ec01d22a9437e25090de968b13645a244a9880212a27dfc3f51f7d44de3309136826704cc89e473f87ea1cfa8e0c2a3217b186432b4e8786623a1a6d8c1311b613a1e57090bd1d0d129e05a8405255e143425384a308ba056c80691c0a497023c92552b788c2499a85ec0b321794ad6253850aa4cf02d493383d8a5670dc41ee52b1880a3ea2232c15b02ba12cc23252af880a142c7d4876ea55b12842ce86870d12480c17052ab8b3e1a3a954cae11cda1b3436784b316414a9e34a830505923962743ce6d15c20cc42328e86a54b199c34752a38ede142a950d0db253f39ec285529d8d7207ea94dc6b105121ada5dac6950d6d18b60718bb48a3f147c31652998cca3ccc343859f05c14a5e3ba83d69b6319846d845c38b861ada836d06d0f914a5619891a2a527005400d8359019a0faa7d4c74d15c202d40ae815b08d23ea286cc3f721b14a46166897a8d8b124c362528f85aa262a336c5690cd92c1e20d8b06a517164c945528d807637e2945c5870a71431621d90c4a5134a243e450d583224352222c4d508894a26745850ca50f16841cf4911817a2442821c0b5208611a41ed52858c4619c2941c4fd23323aea940c40509ae141c3b78ae10e9a421275dc5391b963aea93fc4a70a0d42161d680b5210945b63818ae10ea61dbc8b650bb884242ea93ac0fd0c210df61be8788a4cb104c92cc13b09b63c9428350d3859a197c8694dc59b8a369287fc48f023a0b3487f524785ee057a8c4c4d723114446932876ea05f0fdc7ff87750a0d3e3674a8e7e9977197c1698f088f33002c00e81228ea306643cc911109d63bc42d78995131a10242bc8f8d13361d444c7841f1bb632ea3a8c65d092a15e420483ad06e61734789902f0ea21a4c3a38f050ce13e3627585af131a3bc44ca869b1d3626447828f8ca47f124c57f5111a22206647908992a3fb1a6c3238b40a223066449350759d1e116c24c8de696832d0436a504998fe070c6494e258c3e484a397ce5b0e5e0d12398c78d19550666168879920921cc40cc8255064a3bc44e6865d026236ac7728707248e0b0a398c2550f321cc41c18199209213ac28d841f07e6389418e8ef1027648fa824d04905a21e6439883830cde32ac1718b4f23ca330c1af89b6a09349540cc445180821142802c255048e25ca76cc4130a19066616881988f1b0d0c65a47298ce61b163cf8ed90f510996394878c8333099439883830f321ab43378cab05c609bc5a791e5196a330c0cc8ccf07120e348028cc6833307040f781eb171631fc01382110a9606643628318a00b2e2c0f180f524b13cae22a8fad1d1d)))) (q (q (q (ReplayFast.packedGroup 6 0x13649e04bb3816a2eca8cad1950a1620141f98403163220629e0c4db09aa4ed29dfc6f31d6d4ef63a18392a777108c58c53b989d6127c7a053b7884e2c62871d0e3199d225e1ab8897233622929dac357001a007c00d80151072466c42153b386ae003400f8b01166a191409153b1893e4eae33293aaa75f13ac9d6c6a121894eae80d8f6aa753139470a53a786464452862c5010282431277fc1ed1dfd0ed619883b4a07704ec81d9094a74b01cc0844b27897e2c9a8b2c6a122c94e8e2e88ad0a743127c3434b3d86e60d7c59e539f9aa2319c0a48beaa38315548e0539d86960d4c079816923d94e6e30080e704c14a160f492cca28312342bc928496df03745b74e37810e450471b4f4586e60d7c1d683931e8a0f5a9ccd23708be3eca9cbc59f0c114e562e68cd69fb3126c7ec5393863a44529c8c2db06a54e3e298826ca02307c480881fa9bb306fc6ec538d8b3e18429c5c66123130cb48c453898f8e4e1e3a99066a70b0b444ba538398d225da9c0c12718b13c1e05e8f06a6ff0bdc98d537d84aa25ca28fc5470a3d4dee64d823118094de60bd8e9aa6ef41340fa5367a6ce4ad26dec099256a36f40a55375863e3bea963c661262d4aae1818d36a0072acc4a84ff39d164ad27bcc1311dca4b1a768c49f255527ee3228e028dd70fec37548f18d2a2b52477c3f90b821a545da85cd0d921ec239dc96b21ce1cec27588ef1ef244ac0558ed111e123be2758f7913f51cee477903f13f1188631386210e7523be81f912b01563b44477474ba0060eb42e6874b0f8e03747f95373824e30ea9b8c41d0a3936462e08d909d6b3ad47a5509d82f24af27dfc661065a3efa256c0db072512a625486dd095a427298cd3191e75431e24f8ee10846167473884e90d1212048634bb381322eca9b7c18d031607ca9b6c16901a5431e1cf93110aa6431a7fbc4810cc63fda704cdf31c11019e246835f07ea0dcc033536b8d1204847cc53699f2e380c59a80411f31053e09d814f1c2605629b3cdbd16d54d9633385850d1d2e3e5ca81c3171d3f5e276919b0c7a1e043448e0d06ae153c3cc86671fad40663888c80806700cc80c5363810e365a4fac35f13e93fee26b8ffa858b3a9c1625097a40a0fe42349096a6c317642df4f6b802a007c09b8f6aa6bf126c347518d83a63432859c32b231931363328c4d21661b528bec04106d13f668cd863d09da45f47ec511b9e12446c86d4173854e0b920b8c17302e212142679128a6bb19846165071883241c27b1c13b1ec54d6e2a6864f26b314b42d548ed823a23b29abd0890d7923b627088ec8f2705f43c9508789ca421a79fce9b1e7e3e5a9aac5d726714d4e3198e7e8f1f1e3c2f084bd20a94d4612183471d354d3e2a79030992b082c10c8c94a69b013403c534b8886330a9a4cde905f94d1e5e5820919354d1610180aaa5530ca49545343a6360bdc72b53418b961b3a99fc05501a14ce699c8d1ea5c33a7424343db86e610041ed4fbb8bae3eea78dc2c725c11efe3328f1a8947124c32e84af09461efa99ec48f1eeb188c32e8f7497a3139c1898bd0a677060c3a84d09846a342299cc7590e9a419a90cc31d0f7b1994809477982fa373a37dc17d1d351bde3bc86b68d671bdc37d87490f7a1adc35984af24314cde0bb835285e705dc1a442f185e20bca84fc6870d161ae417046eb813235fc375909ea66b061c65a5333806201ec998c00f014d4cbe2d19310a65b127c0bd851ca6571994700532989ca026491053278d2a4362992cf031d1d4c8e27684d0968b04ec5a2532195c2425298fc6f10de639b43b886cb08be3d8298ec5d719ad11ae09d8329061605443788ae11cda42542358fb2a1df125431190eea63702cc9344709890a1c22843c13b01320fec84353199afe1bc2983c19b260d41fe192907ea62f0c9c8c445b78e8e435a1d9c5b707654c562a78686a62714842b086570d0d4c4625083a6a61f0f8c2f651e18aaa4782939c66524e6373a986c1410d4e0ce417d530b8cba1b3a774c3270bae197477446db83722bdc36d530989be188c7764ad585a2396251fc191031e0bfa489ca3f06be290a47dc91311f622ca554cad515ba2b4c3158aa891f7188c47d51fb865204ec34a830b1cb611ac70d51c78d2a0c2c72d4d2b81322ee2677d1c71b1d30fe8eb8d148f3b30fc3ce91fa99cf0a4c6734ce984fa33ca13bccef04ee0a346744cef99de0a0469547a3866a1e8a983cb1103e6013c77151b58042050c8da53058bb641c28d4c30305923872798c4e11e613e2618184db1c2908762a2821d235133860bd8ce08d931d347368f8908ce1b22981c2d30e41170e27383130b854c066d68f60a5ff103428552fd85963c2293cc31324ad47ae04e83130b8e2f8a77dc2c91df536b66d6876e9fab124c7ea507388be41ca3bfc61f0efd421605e8185180912ae27c8373017a12ac7df4ed585a23b52698c66106461cba67cc665203533ae33292c49953173c954420d9ab233ec1068d24991f3a2c3be4c4f89d2399c8ea4341a4f221b41a08ca2989b199436c47398e7230d4659828f19451ce639c8c33051230e239cc287052a32a2317d1eb133d0d5622183550e7218ba61ec1bd037601642434c2d82761c825fec39921090a461488c8f18050a4611f823917f909fe007800700f909ee13d8c2d0386) (ReplayFast.packedGroup 6 0x1dc43579102869323ac47784551dee37f41a448ef85520d22475c35708b2114c77b829d069122961ab800d003e048c8fc845891470ccc02f880b07ee1f9c26d865f21a243e20bac1750fd5221e27693ac82eb05d4414805f1016200c32e931690df110c637485ba7ba221a427c18721f905d635390c509a60ce40a0805f0926202c80d86d7090a172c0ba80b1205d04ae193930880f312741ab800d06b2005481f928708460e840be807880bf017c09587ea8fb70c2c729412b903a213c24f84fb02561f6c42d93ab110521760be92bc90b7207471c88290fb7207442d885d114a21bc451800d002a213c03d85110036029c02f80cf10161f6c5d487d1016a18b2452c01b1146005402f80cf0d8e202c2eb880b114a02f460148a58a6614bc2f848a3909e207442e86c7101614cc297817d257a179c98e486f909e2174437889782fa44aa437c84f10b614cc40e93bb0d8e14bc2f3805f1016003400d8015019e029c43788970b9a20fc5d987de912f0d5c6688cbf07862f1a437c49f06ae00341ac80150a2221ba3edc49f06ae00341ac801507e63eac0be87db10df0e7c9f583a08fb70fec1fa87da90b7216c42ec12b1005216e3f3884f103a216c3bc87d090b70034427881d002a017c00d8779019e202c05a80a71a55214e27d835b087613ac804415b8276056a095c80b017a0cf440e884f093e13ec09593ab002a14bc00d805f01ae202c29985f10676306c422412b901602f4190833d1b561c1c3e5812b1cca214c414412b903a213c24f84fb00be04ac9d5801b002a035c40585330a5e17c419d8c1b114904ae00a852f0036017c06b884f103a202c1ab800d0a66007c8cd84eb1e3e04ac42985f10676306c5fc8897023a21ba429c84f09f64ec440e47098d2a0fe6197866111d6367a02fc05f10260fe440e87090fa24ecc1ab800d00361f9c40c880f2776029c87088048e131c241fc825f0fa11c261fc884f1006006c00a80d127bd129e006801b014d0fe602f881d094e204c1fc93e902f238cc299909d10160d5c2978b570bce228c452912b27a217442e08d7487f3427440585330a5e1b1c2f3909d07f2175c38443f987e60fe4996887c8e1305e4719909d0e1210949968d8110fa1704440470986ae0cb438491370d261a54862888109d20ccc44a835f1ac51c26438888b111a0ccc2e08d6c894f207440584a70e12213c719909d0fce139440c8821061623ba427c05f10251c2602f81791025129e2538cf91039129e02f881d101614cc297889f213a05e445185e71c6622942e88d9080bf207402f84a70ddf33e441444a7a716202a218c3d92545017e40e805f0862129c40583f709ae1fac71c887d0a161dbc57080bd1df9129e40583f70fd610c48b688a28863202c1fb84d70fd64444285428b87ee45b202fc05f103a202c9db8885051610c42538ceb0bae2172253c80b103a017c9db8885051633ac9db84a7092243ec3b7874d167110c62188f19276e33ac253d16d111d10c69db843085174edc442880b0b960a2c218cf1910950a2e9db8885101614cc297828b1c7217c2145c5cb1e32135c1d693b708620a2c43844319e3220c2075c49120ce1d349e2405f903a202c3e8870900be02dc21885cb10161014075866520260c74841885b1ffe1dd496b40eb8b96202c2028edf10b6217434a80ea88631014218885b19d645b44524431a32a4f9c675885c87ab0c9425340eb89ae0eb41ea405f8862005400d80cf0fa2140c405835706b2214c21684a10b3a0e9402f80b70d5a1014585884f09ae122c415850701321dec37780ea96171ab458586eb27692c2e2028a850ede410c2e5860890a70d5c2028b1910a602d460f8c0106ae466c28181851c7245b458548538d5a0d5c006801b109e212c1af80a717d220aa218c80b0fa22fb421880b510a6097c42444318a0610c400a801b019e202c58687d097db140c21880150036033c40587d1080a38e458680b510a64f2442e4b0d880a308a384c81d0a6a007c00d801521b20504586833310421a8417c80d102ea09b423b8708961b207467c90d910161f44202850306ae00341ac801b27da220426b919b10f2029c417848b0132141c3b8877b0e561bbc9948b0d10e212845f6859d074a017c8114bed9106202c299852f0862179c43e85cd17d94fb612987d0a7d7168c03c53e999f2220a993c3c317dd465620284d90a164c9c3b750d999f2136440588290d2a465486c876ea2db02f42eb833122da0f72145c13b05154f9e202832b094d3f761918fdca7cb3d544144f6d8b3e3db29f1c0bd24d12ed61858bb4a7c306cc61753db8bd64f6a9efc14119c1306e2eb832d1835217e05e8c288af715ec2bc857f10c515ee445857b10bd4f76311888ca7b7174460153d98fbe2ccc44c53d7880a100c3ef53d5a2ce1dd483353d386ae003400f8b01166a192c09153d182f23a6c58553cda79a3d2a615c0b518554f3e692820b1ab1417e1d6837320bd0f5e1fa83ad06e6419c11f83d68b6f16dc38053cd88ea455c7c553cb885205e46ed4b5396022d4c59a528786ae0d6424e8423250d428625082df21414f2640585330a5e17cc2e685e7086236129e3c33705e54f163b790faa7870ff492c4ce799e64f0c6738276a78733cc1448276a0b3416484a484f86ae003400f801b002a213c8cd8858a783)) (q (ReplayFast.packedGroup 6 0xbb617782ec81cb008c072806497eb04440924bed8282428a488c0b312212fa61b3907926292f1e26c8493221a3fc25dfce6f1fe12ef6311922c976f2edc43e82570fb12ede12a82530fbd2ed604380f107c64cfa486c0e912192ece0bb9168975f021c97345fd8d2a17f25cdc48f25a5129624984a4972f139c5da406789ba019a5cac6a526c105c619b8170971f125c627450989ae142259cc17b1d692cb633293a0965703c48b14b2581da47ba58dc3af26092c660f792f6961b00d496546518c2a1942585c4eb21d9224e1ad889295fb2cac02f44c7965a017a048c4c7012116f601a92848127024c2de4ad59636017a542c253049225a21bad29d06e923be02f8f0c9147109c95648a18d4e49ba037c00500dd05160a28dd691274a4c02f489189223b62445c07722891cde274873690d7384c5b5485f8a4214b4333858d26be195a42dccab0392324a3dcc4db20b11be627287b9096212bc37c8b6a8f73139404c83cb20421d2425987b90d6d214e04c84e30de639345b5814b0966045c714414f8262053a405c031011603ec052480583d64b323fdc03f054a06a23f1c21504362efa2a3c7e30a8e31ca3f1c1cb03922e3a2a3c1cf19010d562a383548fc31f843f181d903ae2e5a3f1c7e1172a076c68647e18392072c0e68b9a8fbb1f740e181c919e11f763ee81cf23191f7666d81d919b91f463fd88b5082227023cbc18f000e006c0478dc68bcf15148d6457b8a561822286d1850bee17e4664428b97de086c6c1419994a629343118a5082eb136c57e41579d82121474941398666031c87e40798786354202fc139104201e4401805f02ea2d1c3f340799016017c0ba87e700f215ec40940cf8336375203cc13900be19bc29a852700f2193c37d85350272149c02f866f00f2193c0ba87e710160d5c58081171f2e0fcc09d93190fa101e63f3813902ea017c337880b033201e459980cf0fc201e40ab88a0819f202c02f81750fce0664145801502aa006c33780791666033c3118c2b1d4a1f7a145c357166a19bc03c8b331166224c0abc13102ad06663f3813900be202c4028357166a447c0cc880f07ea0d5c1af8fbd198202640be87d08333203c3118820827305d4405819918d20a2c634819902721a840ba805f101614cc297850d0bce1e8c3cb889f0d821af4276861f112217c430685d7084e480444447979016017c2bd81748bcf21ec2bdc493075a0fdc87d876f0e9a02f48258f688a1b05d409d8c690332017c405850d02ea04ec02f880b0af6124c94083f70f4645b43f1457b801a006c05387a3002a05d40aa80cf18d2202c299852f0fba227c05a80990be2175c5db450d90f61f642499280851720bc3d1883d051621120cccc6903310f56275834982fe146a0ccc01b02ea055400a80d7067a017c405933b067a0554842413982ea017c40581390a1a15ec3d18349113221f40cc87df27ae0f521a4c57b0f46143409c817500be202c3a8834910f620bc3ec8493016a411a1a4c57b0f4614340ba81550272017c2998751002a006c067880b0a5e0d2405a93da869305d440587dd06921f522bdc1390a6614bc2bd450d827214cc297850d0af7179c40c880b272a20a2286d3cd0273017c0ba885b0a1a15ec42f825510a604e46d387010e8e1e5c44584951c4a3a2242fc2551131143628688188f2f20fc44c817502aa017c337880b001a006c00a8b3327b2029c06780b51a551436405805f02ea14342bd885b0a6614bc2f387970b9a20a23cbc85f113e055433787970cde47c4899888e90bf19741948f010f921c1405e83dc90b714344014797966605fa2bdc17500be14342bd887d24aa20fa2bdc50d02ea017c249880b080648bc92c882e8a1b14cc29787a30bce2064414880b0b9a0d5c6bc817502aa006c00a885f019e03bc07b8bf5077a36121a4c40309b602f41928afc82eb0d240ba881288ff02dc60b43498fd6050400d80150692228c42d8802869323bc42d880b00be1fac23f850d090a0504429866f1666455c7498b250692220443e879710e10d260a0866f0a6a149c19983490c9e15ec4358cd48af719bc8f891430af6332a477c05f0fd611fc286847724561fac0a0885b0036005440188a381a2338242dc05f0fd6228c0a0885310b521be6ca886f1af123ae58082a91669228e3f5847f110b121480d450d890a050442981670a1a404c42dc8211052197c3f382d10646471a23fc7eb0036005423f83391d823f1c0bc80d088ff1fac23f850d1d5e200a286c17b100511fe02f866f0fd614048f98497093a11fc0bc8513001a005403d87eb0282214c02f88290a6a19bc293864f10160d5c299852f0be2175c5d78d951b0a35e41c5885a88ff017c33787eb0a0247cc24b84890282214c6d48821063a20a41688f75101d0f6634a830b15a905d63f5817507b205dc19988a300be202c00d801501a23f1c242901b100a197c7fe882888ab114c155845487b3228c19990fd016211fc80d805f0926202c44288290a1a1dbc2eb83d886933abc23b833306ae007c44383491149228e89288a2874b0d5c1ac839f01ea0e92435c535003e21ac3508d4a9147228c02f84931016003400f801b0fa21014475880f150a1dc439580a7024a1f9c994809908862ef2475c4050c3e0d5c4438499104211643f384d9022e0eb487d80991b7a) (ReplayFast.packedGroup 6 0x12ac19e87a709da04b493a86090c222f4c21080ff178912de4db89ad00ce2682255c35309561af432582d91db63bc40ad818f224a1e8c3d384d3096e183430484270a56405a25bc7a709a612ac3d191250d7a192c778815b031e16e480b44ab86a63bc40ad84450f4e1af425b84b909da090c83184ab12ba4d5c34086831cf6475c40582128af7099c3c5438586b20d6c02f84212085056e222833d0f4e13b435e815b0956109c1c286091d5615ec2798353025a03f45e9935717ae167c32a457b8a5a161432a43858b720e12255c445067a18347f28e0b020604145ec8b1282b71af43d384bb088a063c0ad860d0d3a16e47f28ce10c91056e3d191250a061e9c2768edb16c21af431c861f0d3e136c222833d07e6109c210857b025a03fc07e8507162a2f4c3b9831d178a1d1c0ad86090cc24114255457b884e3b6c3d384ed06a6090c1c285b90af50e163d191250d7a1e9c276818f070912ae330894b2216269425589b08d3f402434f85b9105a182421384210aea24a449586bd0d82187c27680671259402622287e7124620b42138421125224ac86580eb0d7a2f4c2e5860917ae40ba416c4450c1a3f944168105020e022c804504387d240ee7f290ab07d540be35e8555031e14e42c49023a1e206b25ebc5310c7243c40d84bc58d7a37a42dc87a30d7a15548b28201068e001c5eb81ac905b11140c7833d0c1a184434e85b91fca3aac705810308e22f4c096882d0c6e14e2109c213178939862c48538962b0cf41a5834f22f62c4e5e9812c89e7090c34085aa888b063c35e912518d21e8c3d381ff09a613b480b8385870a24dc3f3891f21d624cc7f4861107e610848b6892a870b0e144df8945101e43ac4dd8fe90c220fcc210916d13550e1630f848b070a253c4149259065604c458983f313161a7432443858c3e0e142228e61127911163f586610c3e192434e842708424624284899c870b1984245843709e6187c87581311b3e04ec1978b130dfe1c0458a8dc30dba0fcc22286110d3a0e148108edb103a1922810c9870b3a25f280bc61f138e204c4db892f128e0cb46cf81310dfe1c046e18ea717ba26842138e6b24621a745b089c30b4219245898cbb14e939ee8d886089a4313745ee469d8c1a1584308463789da1a7431b86be99c30d643f1805e980713b43d3486583223384432483b8016007409290d482b7253c4da80bd21f639ec0ad44f589ea20ea5eac4070f712dce2c4874096e32dc40e681cb16e52dc65b881db17a92f6607f8eff0c212f5e2dc860723ee17c2105c4cb23321d02104c20b17ae08246014bd78416348410b8bd88417086410d820b17ad311600b8c44a01300c40564d05846e34127ffc55122b93ff621c93229c7b487c4a84bc592a2324c82481cd1c7a333a3f1c42107d5084e3f18c7d04262f127f7c0c7233d33b608e89be988b0024056427384e633b462244d1a20e16aa087c10f09a13fa62c28e269fcf1554854462d81d2037c3164fbb8a423f9a7d7cd63021e44727bbc65f25b5169e71c83350b4e1e6c33586d89eeb0cd465c434d86660d327b4c14105f53cd62f68be10dcd3c6620692889e1b005c8bc47098b9e1c22780c6611dfb1a540988fee9dd70c444354edf8262047481d4df78a5a37da717ce3905c92e5e1af895a964309bc1d58080896b1a9c717446b816e3eea1dcc3291f66118c34a84f709ce04ec590846b0dfe393425a83b9172d2c8609d8b2090d721ac6cf4ed9865a3f525a0c6a716811b461f483eb0b9602c492386d0879710442e083ca9d6b05e47194d6f864644023c8c11d1add18163c886049c871a9c17f4e299cda3a2c9cc4e25824e2fd41574e13859e36126ebc4792161375625086651eed371e2738fae9b832cd479a8e029b4f10747d54d999b82347a5f6c33917d9365602583e301ea03426c8c2a32365034604780d09b0b255416889608a8315040ea8d98919b24bc20689308def1a1c34782dd256105ae0c782eb1199014e243805302d50f2e25884b30dee0f2a6c1d161174119363268e8e96c32d84884848b138535e624b9148953b2a742d64d778de211849904d75800a405a676ccf504ea33b258bd1e1162d35b608e89909ac7001c7f44d4b8936352a1f8c35900be2b545ef85e107e1352e22986410d0d34ae249862524ba3d6a229c54f0a9a114a686cae10ede497a679c00900f933c60c18cb499d3199424f87950a9a1a3a673c27518c533863cc92f299bb337400881be99bb048c00281be99b7015489f4cd582a63452668cf9b02fd2c5e6f58555162d332e110820512ed2c861948b211f6533061a28e5b20e61cca65fc1272121320614482870f5d31ce1cb8fd298c307043884c4f83ba2bda621c2610e26018e3718062887710f421d90ae988307cc0fd8193809e3e8a014c029039e064a615c0f3237d307e2a081c70abe160a60dc60721e92a762a783a0952f18ac3128a9c952b2a5c3118a94808f011c06f80649807081c5f14c019bce47842294bf98616390a5f5c13b0d2a4d0a5f0c5210a4617a25efc015003603325eec48d1dd51e763ce8beb1ae20f046bb479d8f3a360c1de8bf28f3b0eec99342ef811e033215ecbdf17ba2f82146c79d05de0af4620828d18c109de5fc827719e52f761dd8bdc95832b0412b88f897f333a467342ef8f3a0af414282891885))) (q (q (ReplayFast.packedGroup 6 0x1499846b18d6204e43b2c17b0ec91ac609c86b109d625144dc8bab17a21e4c3bc89ab1e0e26ea358c13913721ac45e8c25711651ac64a2817d027626e44de85c1101e20342728d47137e1a541988ec70f861f143e387c91c9a3a9c3a9870517a21adc358905312de0c4430f89ab1302107c098815f0162041408380a11f5626ec65d895b04862c246b6c26700d5351e0be8ec88eaf105c28e46eb848638ba317c8b3016a1bac847862f0eae341c38392b89a4f0dcc1fa80bd2119348e0be8352827304e44964d0784860d2a09cc1390d422eac691802911660264693814106660be468382fa9a4f26dc09c8d23005222cc95a876f15c22eac57589449a4704e45d589b709ca26e468ec40d20d9341e1968be70116029c1c3834a827313bc68389b7137a2dcc4df81391166346e95a876f1cda3ab209cc66102ee04e48c489aa8df3170420886f89a0f26dc4de894502763d5c4df8e3916c23b3a681ce4d0de649e42598bd099eb1a24331865699cf26f47ab89be99cb04ec671d31b05ee4832670d37f1f39105620a92a09953039c2854c519cde3ea2622cedd214d301e70f9212956f46a455b4ab986060c2c55c4c018b7215ac2f84bdb8ede3a1c45943b589b60ed2543c1f9150e07d25ecc17722852f5e199832d1a992f1696e930c97571e8c4df4b9d866232a25cbc32b1ee922164428ec096e71a9c54b4aeb82764c6a54bc1410a020ce480d8dd71b652a565cb895686fb11541be486581260bb222acde708a91f8e274849720fa114c6e047198d2a1984098832f1cbe1f0c3e28e4d1d4e1ac435b929b1f491b262e6869509c617041d686c90e8a1ec490a46558b9e1744575437da2b230048d990748313177c1be41238caa1f8c0918865018e10840818189037b00ec35d418982ee031c21081bd03121c62432c17701f23bfc5e9822b05c2056a091c7e30caa031c0b9812301f201ac77f8bd304561fca091c1231017062c0c7820d04461fca091c0c70842040c3f1859502e6048c0f0880b21511e2654b8a948247031c21081030fc6167c32a81770312048c2f0878906fe0b8c8084189840608348558e0b07d9048e3f185950b3e031c0b98421020616840e085750caa05dc69780d916e6088c0518f531b7e048c432836b008a0bac1398189259225ea5b9c96912ce25c44ba897905aa0c9c25248658caa05dc2108864962b26241858924962720b44a941bd818e05cc210822b044603e40c781bd101528e66b689269343101c8c947e3884218420eacba119f607546ab4655818e10844d086548e83389c35e4655818e05cc21086550e82120c3f184cb099a2a024d0c107006204120c4cd431a8e2e7467a838b031121969c682e2905b0b244aa480b818e040c0518f530266481a0decaf7037a1e223fdc3c105791fb62cf82e28f0f0b3c3f64741818e3ec234fc0c708420fb43c484cd24cd19560638021026635f463a463782ee04e222dcd0303a22ec2109c1b30575073e292935882b7073c4a840298052056c11380a30d7a2c9c11186a10f4e0bf4276890f1b2247a407e938c836306c41388ce6836334cc1438c50809f336414b8c3a805300a4109804f007606c41e981ad05b249d41a941b183621af2027c15b0052084c22d820d009d074e024855f0f0d013e4a8863703a607440e18bab009e346a31bccff03b607345c98cdf009f03ec0278fa30c1d116e014845b048618dc16c83ab04263a5c9798c4504d9116e22d83528a5701ac0fa44b789da1b02255c80b19fe076c5c9445b83e607ec0278fa31471111663f81d3199d084e0ad8445040a00a419e86bd0c12116c31e8edb025a4b0c57b821288b71af4601833d025a0d4c12184b6888b056c35e8de9164e08ba120cc170462348c11f8c0c845f1a8417e417386b63382044c4bf05f900a60148eab02b605cc2ad803b22d6162405680890d7a062c3a0934882e705cc0ad820882e705cc014822f1d560cf409684ed0fee090422286c0848309040c58eab1dae3e8409087410b1206b2120c4ed03d64d5c3fd8de1054e116a117c47106a612ac084402982b614ac102822f12a21954117802902b60d1c53f81e6845f00a40ad852b02e607940f78109068e079e0f38d19045e341a0f3c22d046a349a014c15b0a56081419e80d906a604b43fb84ed039e254434f80f303ce20b40148ce5180e090466f4029867a17cc13087131bbe21941188d2500522f6a432cbb9182e00a61428028905b347460882411a1d073e416880b03ce073c0e18d0e905b33d40eb81c91726079c66f452b82b60cf4295835322d603e4106812d09da1a7c4a8880b19ea075c5c9480b83a2073c5ce469f9d5616240f8818d2181195682481e7243d0fa61ac835b07d2017a295c17302b61af4106860d0d0212dc279cc03048512de19e82e512a2192c0968af7209105ce0ad817301fa03ec1a984ab096e38f4106c20d222e081c10c8ce2896f05cc07e83530842017c75582430b1213b4360917f0e8112ae0f5855a82e71af4210805f084e056c10484ab06a61a0425b81eb02e512de35e83531d5612dc12184f312a2159c82444b78d7a1a0475584ed0c961b04172886516e512ae0ad8209067a300c096444583162dcc0d5415b831e056c255817d02ee1af430f87a30f4e134c27684450aea405c2dc860d084e108425b4445888a) (ReplayFast.packedGroup 6 0x63c7a94a938fba206e7758f9e826714842ca911280cf019c0998987023a0cf417192c908824e02099c13300ce206c7ac89ce9037019c40d894b061636ac37f86f3027609344b084e102a2025493c8a3712e9206e0338133110a05e43f4c25311711b6612a89c882671104099812700ce0cf496482e3130e04741bd894b063e0ce462a413380ce04cc36c47dd8d4e42fa099c33900ce0c7c4e1881b103a04cc35381411a5a1f741268e7704a62584163824711724e14986819b03fa2fb46b681f08fbb206c40e830b217e273a099c13300ce1b6618f84cf93864b944a5413382820ce435387e900ce0cf409992c905c634b436c84cf02ae38f441d44cf80ce04cc964833d05c6133c36c413382820ce435387e900ce0cf4696813315261f740ab883b030e38f607981f90fc22582549c2e703d22a1a3eec33d0672133c0c38340899f4c34445901b018e19ac6e6413386720504353833d00ce1fa469687dd05ce2a1c09984cf02ae03cc41d41338fd20ce40a086a7067a019c69687dd05ce2a1c9868a3f1c7a01c40998dcd0cd6404a099c0c71f8e43f407f881d02651f763ee81f304aa2a4a36cc441024e0cf40c38c33023a48ea267c33d030e1b64242816f099e1b5a71ec33d1c791fa619e87e91c7b061c442483b90763a4a6e4c05d1ea51fa63f48d77867236ca3f4c7e9164f031c445d01b10770ce42428fc685ff0ce40a082fe8fd315846e6930c84ff00c413f80a68f672c9c540478f83aa254237ec223037a089a092c22323fe089a033c6fd024a127c3c787e91076019c3d9833d0d4e41542e587bd063a4a64170861f1aee25fc85980bd210e0eb471e8703115e1d4c959888a80cf1bf4092883b0fd21ecc3de831d0f1e127c3ca905d0c3e15d46bb902100ce25fa41dc7e9067a372435390550b961e3c24f86650882406c41d8e8185c23dbc2ce817f11162f3403b83a926ed372635390550b961e3c8638cf9107724f44a08dc912851fa63c7805f093e0cf43f481551e8212e425e84bf20aa17642ee8e808fd30cf43c7805f093e1994675901b0bb217747a087e91d0612e441d4e8190762a04741483b8cca406c3c7805f093e13fc5968b491c5a004c00e813711dd151e0c38caa824b1bf4092883b0a8e1ece35390550bc2017c18189bb0ff23a022a3c33d02aa060c22081270f663b3c16387bd063a151a767c6a720aa17843328e71220a0dec4c1897f278625f241dc1250882049c332833d2036060c61d811d12791ee616489828a8f39dc4c143fd8882049c19e8183127a04741648c32824b1bf42a381250c7e0554332844119d6404c2ec85dd1e0e0c74741883b058e0b747ba830b103d04966ea910502aa19942208ceb20263b3c5a485e11e0e0c7409282c705ba3dd41858131138a269c4d983fd0f713dd673b824d12b9049609290ce8a8f151c37e4f0786b60fc2775c5e100bd0ace167895c824b0644005801d0316049415945478cca406c76785471d6f0c2c4a645478cca406c809831d0a8e0b1c75b4ecf99d6178402f86a70cca18fc78f83d3097e2a044504ec78916251a75bce77128d151e67585e100be199419e901b030617742ec85470d121fa474145478cca39c467585e100be17742ec901b0b22167c57b85471d0622822a3c0130016062c423807f0a8d372608e93389aef04ec7988d771b9114c629685309d5b1a8c82a4eab863e39da74bc11d1f6d1bf637e92409cf736ac45445318a6217aa37eccf90df90f9627783e49cdf46a44c14e3b891638ea71ecdab06f638f268bc0bd212d1bf668b86fc9c7b1c0c4bf938712f9345e5ed8f81063a04ec68b8b512102107c8d48131130a48144bf4d1782763e0418e8e7d16291bf637e8bdb84aa252237ed24f0276138418586fd02a23cc475b809504aa26144b98e1d059e28dc4af46fd8dfa1bc258ac255138126ee1818b1487b326ec1ec8d1717b626fc4a281391c7a060c3a88e2e9c7b2d1c7ac89bc97b7251409c8f57137a31a40c189b7255e2f6c3be4b959dce07fc5ca4e1b8b2a1842407c30b1c350f664dd8d171bc2203440783d916c226dc3be877b0e6a38f44df86a706720c7c76a8f110616260485f89bc9c7b1df43b987470ede39b432e8327262e4c2c4d585cb05a2094c33b88b30aea46421ecc3d9137e22140bc8e2f84a622ca1ecc3d920ed1bb603b86ed075207d21edc0b707b533861988ce099a333448734de98d4213ac54b4375844207fc1ba4de19a2e375e12a89b89a2f04e44c845bf875e16fa672ca611a3a2992573c40d080e2b9a671c59f0336444a60cc1b31a2d1c662e087188e97457c11146b19fe61f22317c65d0822170434a84e30e9504e649681390d6218bc5ab8141066605ec59c89bf02de40fc4de869508ee267c28e841d1f7e26aa317c13918d204e435889451bae22cc09d89bd0c5e108c60c8e3921be26fc7758980983326f44a281390d62375c459813b1376306419a8ce3137d30664dd81390d6225144de862f0846375c459813b0166338c4df924301a626ac1958c188c5f04e43588dd7116604ec4cf862f1356107467289bb271a093c4ad4ce5a48626fc67288b29baf04ec0be80291f0a10a442e912b137a12ec764851d1376267c4df84730cba1a541a7831d02623efc36889aa9b7f2eac8084d9186f217c26bec5930c212f4614d82229757)) (q (ReplayFast.packedGroup 6 0x19e041814d00ce0c0c4c3406787fa019c1938e77029a020c6d0406780ce020c1fe814d158e0b24755414d88960dec22383fd101e1a840a08a81104a36943b886f30ede39b438e8083067a2a2415682c705ce066c115809504a60c9c04184e10cc2398c3678fdd103a22e425985cb047226c4051814d0576031c210811704c63c8c5a142ad888e20941bd832707fa36943b88dc30de61dbc736848b088e020c270833d0cc2398c12686cf1fba207425989610b9626c40cd82ad0eba099c115886d030e03bc07e84ce95130dec1fe8da50ede39b40418b6513912096183808312e9203e1858083139d1d760cd8c548deb106458d91990c91133e0518b4288970dec0418323099d111e1fe837b1b4a1dc4379876f1cda020c27083231cc639dc2598151012a0cf47098247146e4e121fec08313850dee033808313a10b0e76890390cb6187c5fc41e382763ca46d541c79d462a22041c4470106019c0e381e306f60cf49dc8edb05850dee7678edb1279071e0e3808300ce0ff422582c723f604c41bd8dab13121c0416e8ea70f6a258a225c2c71d3e25321fec94f06f6262c16e81a0838f111c0418067067a071c0f193b91db60ff4161d0b906f6260a0f1c94f06f63b6c4c541c780ce111c04181c703c6112c86386f5065211047ab8131134e258c3308ff91dca0d7c16782c30eb2350c70e81c31a3e41348358149179d1bd64a68e9f06430b3c49c41e3929e04ec4e98321102a04c440741c780ce111c04181e3038e38ec19e80d902fe110481c89c7218e41e422091bd1985078e0f18067010638ec281844a83c7111c03381e3038f111c041844b218e167c0e386e788521842225c0671d8e39f20f1c9c7271a10a445e41238cce338a041c12318d2020a0e3c1e30de9020e2238123213a127c041844b0dea1b9c19e82e113761a540e3861f0c561a2c4a9865b06460b3c72d46f58b3e1bd439fc4230c211bd64dd86f51176269c4c48099023a36640a546f5838e187c37a9038889742742258c6f218e1bd61638e9e889742740f1844b0c3e071c373c8bb04b6258a225d09d03c60204270844b1176269c4b18099091a0d7c20580610e7e26cc20e8ba888970c2c2208e9f058e1a242c883671aa20b3c54a44499cb222aa14cc30b0d2a39620f1c49f0b3e409c16e861f0c861a3c9b2936f038e22ec41089a7013212341af840b1f7a2cc44d941c789c21f6a041c4470246427424f806709c2110419e89d3117a0c2c04c8083024e3e844c5814b0c561bc437a874d0eba112468f844b08ba26a41ae90c70846167458283a305c226d40f183fb243608dc6244083a13a22f40a0849f0a02110414c861f0c8620948638f6f08463b842ce86e7053e19f416e82a7097212f44da896505f2020c1fd816723ea354c67b81c71a25209645e80991052209424f8441135246f40d0848d0816167c16e8fbd0d1e4d944da8b31883a3fda14cd027034309344b24123888e06840338123053236943b78e6d0ee23b6c6e184e11662047433083230d9e172c3d386bd0976187c9638bdd12fe41c44be4b319cd2391a14cc3231db61ee44c18303023a1104093833d0a021e9c35e84b918a6316c61a82e10cfa1a0c340816702d2061c9c68bf72462108411b8e09188d048e76d89c70916262c1818fa10882049c270833d05923ee43c889a9117a228c30f8b6305320fdc13189b51e462c1c09141a18342019c5fd8ecf16612fee4e989c71d2e2cc20d0c1a100ce1bbc5fd8c6f84a622ea5fdce650f923a2c6d28b1d84a622d2377c2531179068603384470342198419186ef138a36943b78e6d1fba1b3c12689b30b96258c210859f0c151bbe27084410fb6399474f861f0f920b1c1678e8b1b4a2574123859f12e2066c58481fb056e01c45fa41a189c211044e9830b138e1bbc412848b246e0c7c3b88e771b860b1c40a82470b3e25e4156819b04ce07ec0d0806b1fa646f405f81fd1639205e183830b12ed20561678964888f019c6e3844704aa20545a8833d1c6605fc20f85ed01ee110484081271f4a2fec11f8c6e902b371c2238eb52481111e58a80671b8e09544e68da50ede39b419386ad09c21984767824d1cc61b3c40b8815130a257c34c86970baa18fc16e8447022e476c8025009847e4aa27f9c661216d3efe16e91da9f4b04744c24f29a77e1bfa71dce3b129d394e08e88ae855b066c5848f290559371e72992409a2f066c3798dc70296187c04a91cb1611147e08e8d16888f36943b88dc309161ebc28f84469b5b36b46d24fa1823a262a73ec323129a04ec73e89c49d8f3d5c7638eea9cb30b3c72c44f5a34613d43e146918d161a443474f9f831a062c0f84f9d8616138431592bb1c95035633084f71b3e04c406a4ecf823a34c61818d309ca7493c76784e11f3a3d5c1a0c69506164a9c7298e590c3e0b1c167900504aa25244c2895f02f2066c58491cf06813e760338f7584aa2732767c0671d9d34c61648d309dd7251c4a793a712992cc64c5898913060c8c5984ecf84aa0c7c4e589c1091644544e64e739c0a2fb268bc62b1b8d1b5636a831d1a2d38f62f08ef89adb0b3c70e4b95860e0c2c9c146398c721a6c78390b507a612ec3d98e7f172a4b1252bc35f14ad31561158223012a0bac739814c969303f411546398c722d22154c29f054e0aa479182230456) (ReplayFast.packedGroup 6 0xca4098815915c21dbc43684db0772142a00ec013061638bc4e9864509360c2c2a486651ed6053440f88a08027004c00e81c509b62d1457d83b9881e22ea0e2c6c70e5d0076009894d128a126c4a384491151004e0e281d50772136c009813b26ce22f2009c645093610e42a486651ed605344508013003a04dc47785e120aa12f41fe8e8e87730f2c322849b0a9219947b5814d102222820eac13b11664d9c4db41c5867a06144a28947038a1ad447141c58c8a126c21c85490cca37547b5814d16ba3c3c0408c3d038a22820a6c49b0c82164434340d7824605340ea83b901ae1dd23c1d00908c91dfe1fa87828eeb0c843aece6f0e9e2d148d489888e9f46a44c54321929e2534953893c829b075409183b901ae1d3c190814d0616274c57f8491134e1d74223414d829a1d743ba8d6d12c51dd65a288151c391d768aa8b5c829b05344e98433134d05365a28f2d02990c864a6877501ae0c843ae477581ae2d748aa894109223baa3aece9f129d1d3e09181d50772035c4a3872f938a1c6e09d8ea1138d035e19e872f19d617742f08ad50cca13fc24d843903064a6431986411cfe004c00c801d01ae04dc24383811ce21c6c170472f95aa199427f849b0872191434385911142004c00e813711de1b362f08cea838b062c0e28846899f050c01081fd1c8512c672684ce855b0ab428543c79eae2afa1dcc123059e2f6c12a91a913090b3e58a84db02460cf40c182cf078e0ee44e989cb1fe617ec57d43c7929a0cf40c183b9861632d2167c123162a07545ed8645059e272c6d58ae104ba1dbc4b1889105ba4cac4d342cf8c8a0c2c12a8dab1c3a2b8416382cf0ede257c92f932b0922268a161c9452352260214cc4e7027647ec3d683b9051e3ac212dca5f23522ad20eac06702460cf40c18cb5061626f20d0c40d253e36aa091c12318d2019c0d0812318de0a640ea924106161a542748ee1064e0b0c30f825a858713a424f8dc108a6352c344865b24a50ace9758dae853307546eb89bd09ca0c8c74f8299058e0b0c4ad41d58d9a1d742748cf903aa274c4dd84e70df227347e68ee107e610744d48099136a0f1c30f905f0e9e1bcc7268e2b16d507562748cf9093e19147018b3502420acc7e68ee1204e3e6422a808113a6259418581d485671d7467c89d3139a139c18582b284b7139c3ed42598936191499241238e5e0684033812325820c8c45989b7256a1dbc3b8877b1cda1bcc39a8e6304b63bec12c84b3130225bc79d895b0c7e045c7df444986164ad42588dbd0ee20d7408b8e4d0efe1162091c1a118de06843978067163a136c3ba849b06161a543ed92a70c3e094c92088af0892048c12388ac8eeb22cc4db92b50ede39b473289bc8963026495a93670ee212c43958d9c8e5f06840338e2f25821cbc1858cf913a51cbe03381a11c5e1cbc67c875d0d6b0264272849b256a36f43b881170de61cac7268b6b096212cc6ce835d08b2187c35a89d28ebb33e445e472f99f20f2e129891886830fdc3ba9032856702641e5900a8343019c0d0834105650d8e39789b2868305e46978eb5213a05541b19239068226cc4e5872f934e0c8c81b434189ce0d021b1ceb5213a0554272834113790ace0d080670eba4b041b1881706160acc26d89bb088e191424d82dd16ba048c0cd86671396444c83685a30826269a1b1c36305661e1c39784468f0f0c8c33084db0f0e262477d872d0e6639b47458fdd1ec226cc2488fc1134d1e1e19184db1d3e1f6c9539115058e187c248825512fa26148aa8e008e5f0cf474f829916250d8e15983270c8a126c330872f058e0b3c4b589630f0e1fbc12a8f5512be12444ab8e710b3a109c2408667073e46241b18ff712b125ae322849b16ba25ac12a89cb0246091c4bb496b864e1a5473291151cda124474682471512048c8aa896a95133dc44d1472f8cc2136c1a28e9f0e5e1cb439981171cda3a2c7478fdd0d9e142c25d89b30b960fcc06383ec90db0c2c4e242b3856627143dc8e9e8567126c32289c51d3e0acc12a82471382048c4b848258bae4e248d1475d8eba26dc19186611302375c77d91890e5a1ccc4d58e6d1d16031c367915b0b96124477c899e8ebb3b6c4de832309ca26dc7328299222a1f242488e8b0a160fdc4d5895b1f82267a0d0c1a10eba203e0bc8e9a8ebb019c366ccf9137d06860338cf90342300c4df41a199f2019c36681a10eb91dd63ba850a8ebb271c272898b063e0b2477d872d0e661c747458f610a16053478b83f7036626d47e08964834326fc24d8645138e274c0d0859f05ba048c346897922aa340c3b8814c8247167c16e81230d191b3667c8f74899f0c2c7d3444b87d6017a223c24d12c50dee1b18458855b39d477d414d89b63d8424889a8810712341fa8f4480cf094c1bd8083055a019c76788f880cf020c156837b00ce053419489871f3a111a0a6c083089611040938067067a0534041894a829b368c0a6444b823a261a156c2ad0616019c041844798d2273a1fec1171c290ab6156837b010609544e4806708820ff4194813b0d2a36c21fec9cf1e9e26948f2835f1aa10ab61bd806701061384156894b11720c9c0bc8d2f1ea226c44e785d70d2a1b3412682470f861f2c4b089751c9a1cd40cd86b5068a187c1638b09239e32b2156c0830db105360bc82e31865))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c311848f07e11fe606b801307b11fbe03380d700260f6408e830305aa09bc093906318a51f8e87482fa81af31a406b47db80662e3a3dbc49709d244d40538d630e6d0d5610d939a805b00b41aa47b387d22d0a3d6c6a10f651eae19e8e128f330fec6bf42ff8d4e0bfa2a0c0250a811e1e3548a828eff3c4403347778272281a260c4191635024626080908eeb1df403340138cde004a3aec5dd0bb2178402f85388e9f415c2ec85dd259e017c713472f85b24c1a36cc2d923051b26047939c8d6b199c7fb46b383822e9a33cc49127a919561fa90ee81af035c74d464796ea037c5b745bf89d2125c1158223011649222a4c66f067a0b8c1688ca28863019c168843087fb366c92440d780ce0b441fe80d713a615244a68431865210c22a4c3fd02f231ba1fec0d700ce0c2c47883fd00ce2d1c4a743fd80ce0c2c0bc88f10ddd035e1fe80d6896308dc60b43fd8d4e13a419e8a971e7d0fc690987ab029b1cd476a40d784a612c480f8f9709d2125c0bc8f9b083e03f40a684550456035c5e9938281af0534274849708aa08ac06b854902760ff41858a9f238a0fc22a4cbd31479035e185814d09d2125c22a822b1f2e0fcc06b813b07fa25e42e083f0829b019c33787e3029a17b44e5865525d2363214ccf9116a505367cb83f3061605344c28949053227320a6c06701ae0ff44c5928f136a26a47ed814d0f6d035e06b894e896313a419e84b116e605fa258d24f02f2019c5a38bda829b13a424b83ff0cf1019e0338013029a0f62224c1311d5236aa0a6c253029908962eb93891fb9053611280131172203c0a64225829a0cf479f822488633de411c8ff2880b114c2d243fd8616139c09d83290f5a1a5430f8e03022e38421f8c4e7013a1acc92b43db8bae0f6a1ebc5db03fe16fa1e5c4050bae10c21dcc1410d4e0ce451f888723f90c8e1d6877e8643124491b42c3982e05461188d24829b004c0a681511386252c4e88b45139e0b0c8d4898682a30544009814d13a20b0c4c38303064e0cf43308da305c63bec69b8ca30e5a05a47368c0f047e1b3a161c06700262d3c1ec4151802605344e883271386136c19e89cf06161a5472a8cc10c3e093412382c712c225d46d1819b056e353482881171a2e1f0a0a6c14d067a0b0c0c1815100ce004c1ec830b1d7a273a161c225067a0c7c16182cf830e1a9c19c8141109e055c7608d2d0bc204d464280d1045a325a161c225063e091c1268013067a1a9c19c81411a5a25844ba82691b460b8c69e426986721a9c0a08a3f15aa4c345f681fd03fe099c134806b058505460a8801312960ee445c415189b6004c4a58d6d027636ac4b086ff15c21bcc3b781511ec2142c248809507e649344d242c3947e2a1c2ca8e60855b2bcc5348f5715e1096e11a8d0e844b004c36c414d8026270a091c665029a18cc12d40d78d92250a009c0670246004c11280d684bb04ec4354225844a0cf479f93b9128a1b1c673425b9cfe33aa112c33d1e7e26fc112825d067a127c7a084bd09763cfc921921907e241542e585d90bba096c1568e81218d0ab609d899f1a4e26aa12dc80d1d050896112849f067a3d0425f84bd27723cfc1858a8115de225412d422584ba0cf479f8225055a093454542ad8f2a0b1c70e425d867a3cfc4a2425b8cca1a1c2c888a1253108962cf8b2d137d035e00980d709d2048c19e825d04b608947198b510c7a1e048cd8cd11fae05fc6bc804105c203fc008836b203a379c2908fc8844b0ab411282c323522b0a161cdab0e0e1f2c73289cc844b0ab46d587030ea613a421c84fb067a1ef46e78f9719a205fc20f80fd10ca089408b82c2844b2c046f38225040a2a641eb8a9a855b0ab41678dab0e0e1f2c8d48b6515910b3e7ab874e855b13a421c84fb067a19943de8dcf1a963e5c668817f083e03f46e0861f10ca0ab416181171602379c66542c393764ea2156cdab09621bfa12dc0d70026048c12d425d82462f6a12dc6451c06048459a84e9093e0cf474d8f9719a205fc07e80ff1f32115434482dd04562f4c5ca878e81af019c6eb40138026035c12d919b06ae126c31e8f0f09da3acc3c08b4f0f321a84323425b8026048c0338edb05850686574906715c9035e091801300ce035c0d0825d04b61e0408b82ad0e9e0b3c7c48984855b253c698893c84bb096c3c081171cde29146988a6c84b718f4276869b0d7d068606b825d04b6136c0d08a6506460ab212ec0d71f020c7412e82ad09b606860d08ab6855b136c5308a43081a0ab212ec25515d9035e12e80d6859f136c12f425d89da3c7a0eac4db1a39035e06b81d509b609744df89b904bf103457d425d89b633920eac69b1dae035c0ea89b904ba256a0eac4db0c7e0b749958f3315ce1224283876f15c236ac4a240d781ae271c0c2c9471f8a270206bc69b1dae26da00ec66519d6097c6ea401380ce048c06b8013003a07540c28b1d09b604ec19e875d0f7a0b3c18e87771df61fe2167c49b09fe199467592991ed6097a0c2c1d5003a0cf40c2833d11520c8424d84ff0cca33ac94c8f6b029a178431980d31cfe301405b884c84bf05349a941d5957207544a2401d9376007412f82cf0773136c09d8dab0dfe1bcc0a88ae10ede32a2167d1a9115d097e737801d9152097c4a440138246035c03382cf00260c2c00e8eb70276) (ReplayFast.packedGroup 6 0x265c17182cd065e0cec69b425d836a097415444e79ff21bc212ec4e704ba3d5c167898884bb1bec7ab825d11750aa64c581b509ce274c15488bd02fa1bec8958139024e33b48de862b18e241e463342a9859e036415486fb117a3e5c20e90871369139e252813b00263a844cc44a58026266a123c32f048d11261188c16888f173c2eb8ace8863372c3f143f182fe373a1eac01313260c2c4c1431f8bae0fec05b8eb8836b06d463480131326260c60182ce86174b0416741b5861606d44e38bd7128d0c2e0da83078026264a181ceff17410b3e65f813883c7139c77641b5836a078c167894b129a253c2738661065a32d47d98d4d02fa1f0c1a388a9049e393412b89391c2e3db44a441e3836a004c49f80131332265c4bd899b09ce1a54330832d1f661f0c726851f0d6e264442988b1213a17044ca41b583c60b3c4a6894f036a24f2167c17b19690aa64e988bd0df22732123c4e70c4a39420f1c013133225ec4cd81b589ce18941968e5082db066c0fa415983360562099c19f026505366ad8cd5182d04ae32f82d10ced035e2218de081870d7c6ce406780be031c0b98afc8027004c0958067067a035c0c1816d0ea2030c49d8307029905b606b8067067a004c0c1812b0ea2251a085c6950b85004e0b68247064e019c32e80c301ae004c4b887f50fe24e1425284930eea1dfc36292130a7e1dbc38e8e6d26163f7c2e985d504721a5c085416d848e030c9be80c312f2035c4b883390eea1dec39a87f70fe6019c76a88170fba0c2a095c12b063e1dd43bd87350186019c12988ad060e1e92095c12b02da04ac3ba876f15c2094c73d416d8186035c4b881e3128d04ae06b833d030e221437740c384aa030c06b833d030604ac363832724a1030e0b680c30eea1dcc3a3876f1cda019c249812b064e3f543bf81b500ce04ac3ba876f1cda4c2c2e58fdf0d2e1a6434984af1faa1dcc3a387710e56136c249865d0406004c7ee824d0baa0aa418182cf1dae1a7c1ec896d1012201c1689213045619dc04a862106c20fc2181c06702561dd43b78e6d0cba3f7498585cb1fbe1a4c00989af1dae031c90483d91346479411f835f18410b3e167857505a21292167c2030c16464407e896d04550aa64e589b305a210847a68676836b0c9c98585cb0cba261416889891fba3114181897e82db030c033812b064e3f54637877f02da1dd43b78e6d1fbe1a4c0098ed707b20b4403387750ede39b4193930b0baa3f7c34b86990efe1dcc3a3871d0926197433982530472189c3e787cd021505b612988ae8187035c4e080d7063e204c408814100ce04ac00982d11d3e271435082cf1dae2d84126895d0336088c11581fd03fe028c74e81b502da030c076901105521af20dac2d1049a2574193865d0d8e03f41ea85cb0d9e1f143a38677188a15d425d81b487ab204c408860b0aea16247748649135a0d062f7830389763fba167c0d700ce0b441938013067a260c16782e306063bec2a4872d02d239b4607823f26150c7e06b8b1c859f004c19e82e300ce0b4406b8983063e4aaa095c2550256035c19e81550306019c16787750ede1d44570813b02aa41fc73d42cf82560b3c06b833d02aa060c03389c7138218e44c183030a910b3e03380d7067a05540c1920b027627143ba876f0ea22b8483f88ba84b70f0c6ac412b859e096c06b806700260cf40958183129e252431c843082571a840a08a81025627345f6930d03fa0ce440c81410eea1dec39a87730e8e019c2498d2d0cbe0b4412682531daa19dc4af88b724fa15d40cd82670a5504ae350814115021dd43bd8735061604ac3ba877b0e6a0c2c350814115021dcc3a384db00ce124c414865f05a2484c12682530cee187c4b288bd0aea17bc0cd84bb044608ac0fe81ff01463a740da8fb10162031c07889b50c16172c1a041b581f203f40fa860b1f4646ac0da85f08617019c009833d05a20b8c18583391a7a0cfc69d430ba6ea262a167c25b01ae271c4e0894701ae0c7c009833d0d36221444586bd02820ee419c82f9059e03bc487822a84b7035c19e825b061626ec4e9894d13961a9c0a083391a5a0c7c167824d04d2258a12dc25b088e0f5422489491116406c6bb930d018e19ac0ff85ea8893035c0338449029a251a224c6a700260cf40a083391a5a09a43d582e71a1234da1eac0d700ce271c0a6c77d029a1dea12dc0d700ce004c19e82d105c60f540a08449063a1bb43538d2d04b51bb64c589d31a56271a224c0d7068a34f439983391d161dd44e3444781ae0cf499a4431867a0b4471843d5928e2534695893c86c710741ea42259ae241ac5f741599c4a476a095c3391525035e6348159086204ac40780d702b225344e58d2f25ea0d8a06bc80f00ce035c00983d9091e04ac0ac87ef08922e5432e8989129a34bc16889b31dd215d411289a7088e066c376444982b20c9c407806701ae004c1ec848f025619743f78989129a34bc16889b31dd23f742ba87cb0e6a3d244b182472706066c3768225134d0fc61af83cc82570564185806701ae004c09583d882b3203440783f1104209544e584290ff20fc44e98325027604c40ac87011d4e1d1c033848f103e32ec32f82d10892484c4b1867704c6187c70d85751f1a183a407c25307e222ea406c3f104a6274c45d894d02f222121f8c30b0ff2)) (q (ReplayFast.packedGroup 6 0x14fe07480df1829147e074870a8a2703bc1a9447f919e094c505444981be1c2a072c3830dc60f0c0728d51072a355221aca5b182d10460798cb487a3087c705407d809601f2057c39b015d0ae60b48b2484b708d46a682eb057234ca10ecd95096103d611c8d5b1fca12c206ec76d182d027e1168d24810b147c692403180622f946ac85cf013e02142e18ba0815f181c2a44085813e00c45f28d590436021406e8383078635441ca8d5703b602bc07a8c1681bb00c45f280791ab102165f280231ab2086c67d81d1043a1c343748085182e02be07b8cb4813f00c45f28d590b9e02bc5d0803117ca027c11591a504b5027e0578ba100622f946ac821b013e140c46180dd07860e5c60b8d51086a10b48c3915c815f00c45f28d590436008c07183c1118635541e18733044e35441c183951aae17fc29e81db03a6233c07a8d150832305c02a80d0806302bc1e880af22c2305c01886f0815f02bc5ac803b1a4a11fc22480a6815f2e846ac8cfb004a074410a85e70e1a1b9405785130a7e0e0c0238410815f2e846ac8cfb042a07442f3870f0ece1c343728025013e140c05582230116029c01e8d51077635540578d5b0b9a355c2ff92f1183e011c68a8bb5182d17363038c1b086a305c1c18046815f2e8410a81d10bce1c3c3b38545047208fc68a8c17015e355c978855c8a3f08b468a4449810e1122054c03101f637e469284490076021c07880a9043e34941168d15176a147a29fcd591aaa14fc1dd80471aa2305c9a78cb51aae1844077890c8abb17d42ae40f580460214370804680fb03d403e45c381fe32d22a4c56103da1d6a29fc38f0716355c9a78d5088ff08c4208cc1707c703bc65a4379847e356a161cde725e1027e497809f06f244ac1f180ef182e054404f837922560f8c07c8ba1058610440458b59015a33ec01e81d1179a2482208c379013e0f8c16184291aaa3e5c6be80a306de10446a84379813e0de45d083d107c510461dd8d5887c7027c16184290e690de604f82c3085235547cb837917ca41ac6a8838b12510de604f82c3085211fa161c2c3013e0de45f283d181f232d21bcc2c3013e11fc20f80f5182e10440a842c3813e0b0c24e8f9b2256109480084e91aaa14fc39a80ef0146305c6dc8f1d06f205446e68d591ab618041e88a1c85872e841618be5013e0f8c289c0fd1969104611b823f1a2a3e0c6ad43e39f2e35548358d510716284c3008d5885871ccc634853e813f24bc16180ab17ca0f8c16180ab17ca027c2e180dd1aaa32d460b85130a22012c2088423015601ec81280351cce35445e989f513ed104629f86ad01364e0a161c09f082215242118d550b9a2f948b08779058517361cb8d588a93027c39985d4882310442e688ce8823027c2e18d550822108c2ea85c31aaa104420e809f012a037460b804b01a2089a208c5c31aaa152404f84110bab4ccc5f24411813e037460b804b196a175403d409f9742027c0558be501c60f8e461821b1ab1027e5d0841117ca0f8c04f84231aaa1de40a68d248ef307f40538d59007a1d822e6cd590b8231a4469409f974210445f28779119e0f8c04f84eb11a617046ac4549996a144404f43e38a920f8c20e85cd182e2d2c5a68231047632d46928d4d0a2221922e6c3e30a92107471b43e38a9217341f1877981be32d460b8087014e1756827817b04a6095c50545499f2e355483585c31aa223241af88b288231044399842308fd10465d080950822027c27485d50455104607188cf0b9a10446aa83e3919e1bb42a483e30ef20b0a2a4cd5b231615223bcc3e3182e08dc11d8d151a9a15b419a8e068e6702546ac822b00f3379c03c4397878635441cb85cf8782355223fc7331aa9027e912847f16e617b42e78d5b143a175c5144085810a036c04f47759aaa1d861dd8d508eaf379c6a847359aaa2f94399c3c11ab11be61f18dcc8c7318e449646f1814e022c0a846ef82d232d2376c25704aa231a208c411081223222e8c49d0ead173e2f68d5b0b9e174234fc75112651a6e458898d00c2255234cc699016602f4480469991b602dc52545c381ce038407485c28c7324cc49b933d126911fe31c847e860707340e181cb1aae0c0c67d463981a6305c313c0b3017a232a23fc9d9117e034c23f462194ae298a2e8ca290ba2287a0a6c22d046208cc0a645d5a09a096e12d8d508a7f14fc6ac45d3928a0d7c4a045cd921610bc6aa45c3982e360c5f245498b9e235229fc53f13f2171c513453f8b8217149c1451f8466356a273cadd0ea2294a252c0130132236a14cc20305323e5c74d80fd17a50f5601890408617072c66f42bf857e2912183c5c50b8e272a12ec93d1c962532123c35f15410716195828e836b06d412e8247138e0f540e2428f860e34ea123c28f048e04e412e81b5094a197c18544a59576139c579430ba1fe260a183d1971a990afe1e38abc848f09740da89c71806270c4c1824713890aa63308b650ec24bf2147c25d060d0a0e141828f057d09760da813b04ba13ac15484a50ef20c2c4c5886b115d129609d86a1094a262c7f5886b1a4622ba252c4eb09f60b3c24b86fb1d360ff45f28099117a22e419782cd1a9a0d1c69d43fd88720ff2154c4a5055238cc5a8815500264ee40bf89951fe6107c2e6898e89cf04ec2738f30855312940aa801312f6) (ReplayFast.packedGroup 6 0x47a416f82d90756300c0df907b1a69027e00080651ab608fc06e408580f233ec0328001010a15b40128e0702a6222c67840258382356410a85450062004c2f98153182e064c01240858062004c67d8d59042a25a411580011ab608f411f8d4d182e012465a407980022bdc6ad823f086900965d0802508910126077804880cb349400082331ab605440a98c1680c71854897404980aa05a48ec404782d2492a011c6830d79000600081c11ab234540248085008e2f940328d570a7a17fc11b8c1700c6039401140659ab22f9411b8c1700c607ac1a582391ab6158419a8e070b4201e2031c22b00c5011e68a809f046e305c0328d15008e07d204fcd59013e17cc2fb86011ab635542b080d681eb080c100409f838208dc60b809f19f608745d081ef0d91027e94681eb0a25012601880131a2a356400081c10092355c29e85ff013e2f9410d823712d2305c1158227004603d44ca40239742038c01181d2813f027c68a8237182e03b499a40f58c223654304409f8092345400081f5013e087c07a41d383a60e0c1614065843e018e7f28064809300c40098d151ab200040e0823117ca086c4b4822b044e07b45d080e30472356c2b080490e260d541308d550be6035a024c031002634546ac823117ca086c00081c112d208ac0f68ba10046038c0248062846334546ac8001046217cc2fb86011ab635542b08237182e1be404f42319a2a08dc60b8231013e0f8c94642319ab2345411b8c170062004c0e08cfb042a25a4111821d174207bc12d8d3a843b151410a80310026009411c870b1ab603a46aa814d8c0e01f2072c1e90d91037e04580af81f243ca054c49117a901f62b086f8805b009426285e6804f233c0098902800300c40098d591a2a009c0008d570bfe073453e802d015200d405780df17ca039411b8c17072e01f2072c1cd17ca35642ff8d5501ce08dc4748411182d037e6ab81cd12a2009c01880131ab217fc53e802d0fba02a2057cd15004e00046ab802d039a00c40098d590bfe29f4054803504064f3c10d81ad214a2f92054c1cd1ab233ec10a89510456011e11a82371a9a305c1998b24805b07346ac85ff10c600c40098a7d10c214f42af8ba1005a011c4a882391ab602a45f2822701c6008c2dc823703a6305c1c792f11aaa155c9878ee70ec502a60e680e4808f356410193cf04362f9485284f0805b2e846ac853d0bfe00c40098cfb01be0854012851f1aa9000668a80271ab200c400987cf005a254405480011742011c77f80af14fa0b6c0a682270d9212c20a6c01314fa0b6c1a5835312a2087c15c8230815f18042fb8d55015e356a023c001174235643e78027005a254411580471aaa0e6c07d827e808f08741cc87608003009c0188d59008e00046aa82391ab61db41ca8d51029a0f0c5f2414d8f9e00b4072c7dd12a1000601687cf00261804074823904c2356c389876d0dc60e0c00040479ab21f3c01689510446011c1c182391ab615846f8854f1aa20eec6aa80d78df212c2054cd590b5a02a45d091df07321dd2054c5ad070635643e7802d12a2011c37480658472356a023c0491ab233ec11180250bce1c34372823900ca011c6ad80e9182e158437c8d54805b070c0e581c9060633ec5d08d3b04de15442de91e3053635746318d330c26035c33780a907060e640168d5081af318c6ae85ad07320e746a8845901ad009e6ac85f3004e19bc0728d570c2218242af853d039a08dc2c08c170ece1c5c0a68d95013d05360e6855f0062004c5d080df029a34941e88fe517ca080c071826081cb356401880130b3a1f3c054895101ca2e8410e822b006a08dc60b804b00fd087672484b081cb167405487cf0be608e46ad86071aaa03a413087131bbe179c1dd875719f502a65a68b4b0386072c0e48cfb174234ec01a86850cfe01fc0268e44804f35640728d570c2218240e680270b0602a45f2821b12a208741134583839a356467d821512a20874111402781ca355c0e68d590a7a157c30885f31742037c2c180d92462379c6a892f1004d160e2f980e51aae18442af81cd01be2e840248d590062004c2c18be501c6008c10d8c428b0700ec11b8c170fba40b206fcba11ab214f4018801319f60854012854112a21c2c387822b01be1d9c60b858316564bc2072cd590062004c2e180e517421f8c3038d551ab215843e647e39ab21f3c4a8860d073608dc60b807d1c9200d411540e58f9e25442f980490472356c3038d5501d209843898ddf0bce33ec2e780e517ca1f7610f809e8f9f080c10d821517ca156c67d45c39ab2070c0e581c919f62e8469d80350aa2170c34e8d550f9b2ff43b045c3969a2d2c1cd85ab0b862c649a691068f4b00d48d94027804e074a3cdcdeb0c9641320d5c1ab0352148c878477f947225ea3bdc01312611de625093111c9e36423b6c5511be117d62fa8dd28eb703f425e85148ddb16e481a437d892e0df223fc6ed08fd187630381bd0eb5071e0c58ea3038e3a0c14d861c8eb73bfc08146338c66383239ac52d26251bc627f81f120222d6c6f946e98aa21e6a370c85f0d1117d628092e08bab178402f85dd0bb23b9c0b58b40846308c4606822d181508c61188d048b9f15842a885aa8a7f14fc5cf80e116ed15262a48bfe87ab0f540fd45cda09a0e547cb454981be2e0a1b5c38306d5))) (q (q (ReplayFast.packedGroup 6 0x9644cb849321a61b144c882679eb613b476e42598026200c3ff897b1fb20e6c4c887af1f72187c451898c829708f489284db0026266c4cc86950cc20c441968f5520a2157498f84610f8a1f2470b86b71d4e3a2c1418fa90782052a11ec06b224a112211dc32d0d6507560099125132a07544cd422f882615e47a3421393a60c444c5412f8b4601dc99783a923b9020e2138e6a80d704bc00987ff00d622c4109808306722a4c12b89948107004c097808304261ab412c899700d61df43b987470ee21cac3b78e6d0cbe22c424988010ffa080c5a7899b07b20cb436586cf096612bc34b8099081e2e447f18d9d06c23f82109c12f00260964281806b030e22141e6899880d704bc0098259132e124c40187ff0282020c26d82130d42197c117833917da4c345498d2d04ce07f44ca91670ee61d1c7b38955033601ac54381f1081a3c6a117c12f002609644cb82130cbe020c40187ff169e266c160832d0efa4e2c3b7898f1cda031c0c483d70d9e19242e58340842704bc0098259132e050404189990b020ce43538bed261a34b413181ff247a1dbc38e874d0b8609a4173895505a6084c0d9823d047608bc60445c3a036222c6bb866b155d16060978013133209641e6c9971db2266a12cc12f00263b6c4cc8259116233e468d899a84b333e40978013079a266426d85811336200c3ff8f55271612444c7898d018e108477c84c10b3a1de403682588b03266c68e8994879b04bc00989991322122c67c8f55133508be05880c72066263a061c2dd056d020e5e285c3002604bc4cb899b0b02020c5a7899081071a84009812f065a197440187ff0282020c4b484db0a061df43b787710e3a39b43958fdf0d9e12bc2e585d7131e027406184bb075e42ac11782fb04c6084c4aa83cd192a17bc0c3816903121922061cfef20e222c4061898c879b12bc7f183cd081e101c1ae88b1179a26322e1cedb0b03004c0978969133616044cc42c180260b044ca4083825e004c0418994858326446d6899a825f170c2e986e5025e403c01482c112c904be372812f0ddd1c3623c83e48ddf274c4b186df0ddd1b9637290dd0d791bde4b186ef849e22ea374caf714fe1822372c12f066604d44b186e383660cb468c46e185a6342a358c3370695175619989ff0d4e2fb4986913b0ec636cc14f829d08ea175422c837b22ed04be19985d3025e1b7c5f6930d2276222c6d9829b25ba178406885bb975608aa2a2ce1f21ad04be19991230d62124c2e9865f27ca1b844b2812f0583093c45e412f85a606cc249833313fe05040bb86371eca3abc4da800721f604bc3b787730e3a1d1c160906104c626a42a285ba8dc33b64358c33316be274434a82f317b222e4330832d0d621b2a179c9d106662584330832d0d961f141278ea7117205dc1798eaf058e04bc3da46df866e4392364cfed2021074e2f981d28d571634370467f88f219fa342d1d318e5078696481e086fb13a41be45cd8b9a379a1ebc6ab07ad08fe09c823e8c67198c3194375879e0dd221fc43f1f5d05ae2dc816a8cff11bc37b462f90be41ea30ad00312e9184e09a8cfc84270b4c10945e787ee26ba2e9c5d3224a0ccc45b9123049e257a2e9d12504a2095c45585c38666448a09aca5b036e04d47e34583891624b22c0c32d20a2340c3e14573907a004c43d455f93ca004c52a4545814615122aec7b11c521eea2a2c427274914f656f80131459147e3bd899484b33a4458384bb04b1144e504920b13b913c60a086a7067234b419c820325ba079a262c155267512c664a8cd286f712641bd44ad891a3d8a254ccf902fd112e3ac8bbc8893004c4bd44479286253432a8940886b22a44a085d312862514246862b1a423ef43ac875f0e9a1d0c25683228823491449343e39f4607e2041c24b12d101860308082845b326c1168c9287a326244d389b3023a4d521ced07903461a221cdc1170f0228e21ccc44100261dfa1cbc9d90c5e27921cacc3b269633621bcd16117950d5600989348607004c49442ed87b640349f140b5816a0dcc24a84f90262197c2548de28587294c00989e285733e948648c5684eb11d43b14261802624da12dc0131259014624b8e67009b01ec02680511ba108fe526801313b508ce46d8013117d08c647f801311910876166898883c34a446d141df927e07763a8899683a7111c9d14193a0de23120a8c6df20cd0396197906481bb004c48f40d781c2039c5b6409f85a63612042c3d90eed01e626f921080cb004c453405587de0fb423984bb0a2d012627f82ec808f0d641ad844a8063003c78540258ae6389a000c001006235640098065004a01e40e081e103be355c5d085ff008e0f445f2821b01c6098438986e302a6305c3b592d907061cca023cd59004a000403c81e11aae14f403285ff03be2e840ee81c10062004c6ad805506a60d2c11f8c170092011c5f280d901ee086c1308d550e260e3c3c2855c80ab0094000807903c2355c6ad8d5900ca18242ff81dd1a7600c40098ad906f2305c11e8d4d05d634cc02a819b154e09d40a786ef149d0156018801312d22a1410d890307c62f92012c065000201e404280550ada009470383350d4e1d8c891834b1dc60eac0088d751c0a4bca012c02519f50156042807900ca00046ad809f045608f411f8d4d182e0bac02a804906a6) (ReplayFast.packedGroup 6 0x373407e8226835b169c6f6837a818304ec060834b066a0ed493689d082eb000418982d2825f25844ab895f09264992090c2a11bce1162060ce390182047e09d84db076a3b344e68ae10ede14147d489a907e604ba060c34b063a047432282671c72098c15882af0242047c70786891c460d4c240866714fe154415d81ad1b963a8c2d481ff05fa050c036805d0162030412c817484c70c7471c811d04c6383c32d813b076a3b344b28701036604c416242bb95fa03dc15942698922250208ec139091604747fd82ff0272122c26d811d1ec21dc46e1872b0ede39b40ab82cf057601ac3d183371e2a197c5248269065a103c04c8a410d9e128c2e58d9d12261e9c25d9070866f01ac3c88a4685ff0d0417f815700d61e8c4a742ff82ae136c17f813909163d843b98747066e0b1c73490a6866f055c16784db05fe197409c848b1ec21dcc3a3876f1cda1af41a5861f063a19c458186ce85ff04e424584db023a3d843b78ae102ae0aec03587a305fe436c53742ff8272122c26d811d1ec21dbc5708aeb02ae0b3c09c848b09b604747b087710e561dbc73682bb00d6215442b82690cc20cb404c8a5d0d9612bc6ce86210f4e1af425d86f4859f047409c848b09b63d843b78ae121b601ac0ab87a30272122c26d82fe859b1dbc73682c18772253a15dc50300d6055c19b82bb023a036409c82cd066e055c281806b023a036415d87a3027201ac28182c1059e24f20a3c01119e501e60a3807882af0d040ab42d38c2a25ca0abc11d0a0601ac06c818107423b2409c806b09160b4a08ec13906ca055c08e83cd082611243d1848b1b8a0f02224c13906ca055c08e83cd0f46104c47c90eb11f9104e03588d91b8a237a1e6c13906ca055c08e88fb0ca601ac28181270302394c61c411d823a055c1b2813900d6136c28182cd1c72122c7c788fc823b04e41b2806b02ae236408e806b0a060b021e5cf8f13a10b3e2458aff1f41097657f89d282af04e4893815706ca04e403583cb023a1ebc314894a82af0d9409c8e3902ae00a412e415786ca0f2c1b2812702720474167815705be01ac4a4825112710f2e035893c84bb122c035825d00d63e845248fb714e10d9609c836507950f0657f891c86cb0f041b283cc88071c844b143d78e4225821e6c341005204e424584db07ae44ec3b182c70cb60e847b0854507990f5e0148139091601ac16983a08797449c03588a887830d941e08139224e01ac4a481390796122c03584db00260f3432f894f066a1a9c3d19143129a188c7b087710ee61d1c33885750e5e340c09643cb879a01ac26d83ca879b01ac4a543c1878242e409c43cb956624e21e0c1390916136c7b0876f1cda01ac1dccb6512910e86035894c86cb04e419b83650916449c71c806b0a06238c7aa82bb11c10d9619b8e39027200a45af831d25ca01ac4a7806b129a122c26d8f610ede39b482843378272449c19b4341a24e04e219bc139091601ac26d8e3905ff2524980894e85a73d544a742cd823a0b060938181187502a605489a6857700a40c0939082970f5c0a542b38a5e14cc2f483e88507197c8a04269816e0f2a133c1911e6d08f63a5822a845f47fc35e40d1a4e230ea03ec6671efd01ae035822f01a20b8c0f0807d0a06151a117ccf9047a08bc00980d100d6266c4cb84931b761df432e89990ee21dcc6e187471e2a264427681e11dba19ca11ec22f0a0601f400980d1030e01ac4cd823d13320e6c9609372847b0344009807d1a3622c2117c0d1002601ac4bd41d5866e075210ec03b014d055e6408c588297067c29c40d180d60ccc0a5900f0d4e01f40ab821d045e2fb4986823d22521b5c4458e050bc20044068423d9a56272a117c06b00fa052c19987bd02ae1a9c0ea89c8843b01ac03e814b0666055c353898503ab44a436b85e1056639ca0b8cd2b12ed055e12b833300d6052c3de900f00fa22ec4578d2b1171052e0ea8157029601ac0b884930efa1dc43b98dc30e8e087478a8267027108761998feb069505c635089870f2205c20eac15702961a8403e806b115e22e48698171896e04e20a5c157029605c44e98d2b13a105c60a5815700d619840b889cf043a273c249877d0ee61d1c7ad87710de61dbc736871d09b60cb47ef86cf09663cbc11c82ba82e301f468d8dbb1171055e0ab92c1027205c408e8e690f5d05c60ab92c100d6262c199832d1a0e184c4a94157866601f40ab834b05be1bda0abc14b0622140c000414b80fa01ac457898b1a36262209ec5df0bb61d0203ec14b164e052c03e8013047a04f44cb90d31322055c28f83b91a5626620abc07d0026263c0a0823d027a265c86989910cbe01ac0f0814b0d4e140426d822f0806263484990f90932266430f84ed1ffa452c04982fe827b33e40a5407d80d6052c03e80bf866e1ef40bb813d201e1a9c56a93c7205644a40b88e9905ca418c33480bf231e452489e912f0ca214aa03ec1d500d6052c19b87bd02ee04f480786a70a02136c281814102ae3b0431b90fd147e172c23b847b0906017c12c8bb307ca0a0c134836500e632741d0856100fa17ac9c782fe850727244e590c925bd09a61348283059a197c849822f134d0a0e33c89a484d326cc4d8899d0c4a3dda12cc40d0bcd0756035814b066e1ef47f593c68297052c89281d500d6004c4bd899b065a)) (q (ReplayFast.packedGroup 6 0xcd418e8063058e0f041e3917122e60f340668d970c8d0f1e74d84fb078e40fc1e5846f04460bac15a935b0c22143c20e8864879b22f445d933d11710f2e1e38e9b066a13ec28c93710972034c8eb8291044607fc17585f11f760ad21e3ce9b066a0f1c1e585bb036d0f2e148904f04790f1e6fb8be10c9e473c15a43c180c64bec879822a87433b9c809437b975e03321b2c25715890d06127825112290bce0dc81b70a5a0ac6008826c84770cac60c41d5835a22a206ac365036902fe03180d503aa02fc19981350dc6257205fc1d5017e271a0eac2b101aa0754031833300d60b6c09a823b12410ac606a806b126a018c06a80bf03aa1a5476c82f283ab035405f806b126d035605f806303aa0f0415882c706f60b6c06a41d5817e018c1e0834105b60e8451882c703a90e861e081570682126c16d80bf00c6055c21c82c7078e0e844a643c7858e0f1c1da83a5927a06cc1d243c78742253a1a0c3c1017e018c1a083c1017e0b1c1e383cb129a43ac4e743cb874229c21e3c2d9078202fc036894f1db2252a1e0c0bf00c60b1c1dcc921123e24d40d68936874b0c445a68c3e874304ec3908f5f08be34321bdc2c7128e0dec7ab8af11dca32ea1bdc13b09862bca1b2c9c50622260a0eac28f12a60c444b141ad8d2a397c33087c51d4e3c2206ac1b5035a06d461681d508be119c23180d515e90d0649c8963076a2592169c31103690ac65488a3513d63d5c5474275946627ca12cc71108f9075618883c681c728ac46889e10cc2446a05fc063066a1a9c71c80e304b205045f682d3224a34b4172829f053a0a6c13a85d5017e075213ac335202609640a086a7111611e436b84ff07c9096619a901308ea1a9c0718e3900c61b6c12c8275069e0b9415880bf05da0d043b48960868303e411542ed854a0a9c14d8ef71d1d09d60c08ec884b30cd403190130cb6038c71c82c705da0ac412c827502ae30b453442ed9c720b6603182e485a72a3403589ee84eb09445124259951a04744f7400f8036003a0e2c1cd16f5003e0078007002e0962071c3350d4e13fc07181c502821b5c809870d1115097624786750f3e1c7412e88ed1e12291212eccbb13b908d64eb911b11890716071833500c60b1c0e282b103ce404c32d8251046a299c6168a22846b047449841e792ba047449041c58dd6038e19a8e3900c6038c5f682e5053e0a7414d86df202611d40e241d58ed22c8424c81c5857611620d6ca45062229aa071ce3900c60b9419a82c70562404c32d80e300c638e417283350d4e1b6c0d6832b1a3206cc4af41ad80c60cd4809866b0d4e1b5c05f832b1a3235ac30181e7046e35a437c8c1c81c7251c48f894921ee24e205fce39066a06b42d640638486038c27487a701c64d4412180bf05b20b7c03193791266197c37d8937114e247c77e893481c713cc0714177925e124c072c93701ca24d2071c0e305be02fc49940e3817e0eac07180bf125d038e6958934817f13cc071825d017e0ccc9a88946817f038c12e83ab05b2090c16f80bf00c606d4188834f02f62532031c49709d21a9c169901300c6071205fc25d07560b6417682d904861a9c0bb8275017e07520bbc6a701c609741d58947138a27040a08d2d06220b1c1478235237205dc64140e38486300c071433793823f144e340e384ba0eac16c80e3066a4d44176c337036905164e988bb134e0bb44d940e3848605540a2827504ba0eac16c81b506220cdc27486fb1dc23e5c20e87b70fb624440698bb916f2038c45d43378622271213ac9ff1e0e2d041a0819f038b1bec2df414584ba0eac16c8145036a0c441098fc51395051612e83ab04860b1c0a284e90389051612e824308720eac16c82df058e051413a81c5092e1bec8098063058907164e28311038909d635382d904ea090a12ec3ab05be13cc1b2833504ba0cda1b2c4f307560b7c19b89ff09e601ac28182df06ca0d0412ec13b07560b7c163825c86833c1c1a0436582763c9426d877d0a1610344e4434196820d3c70d819f1692060219bc06b05ff2534695894a84eb09d41694149987232cc0a48bc884bb097424989cf1d42274212ec4db24be1dcc3a3825d0796197c76542d3a2961e2c8a442cf9f8a2742162d24904550aee11e803d0455098e5ef8afc82eb098c89d811f82ea0b1415d83b51a56047c4e842c5876a27341288964857701b4150c13b1d42262a036c13b00da0b1c16c82db05420cd4809865b24c60f5a158c3350d4e3c1c36d9013231627fc2bd834f090a1204334875d0302069c11580ef01f23722150c13b076a259426189d080db01b4131d13b02760ed47668ae10ede48f47d4923713a20fcc2488e6b135101b6281806b00da06045cb817589b60ed445e8415139904be7ab897881832e0c5c486af170d01b606082d905b601b419a826280db030416d82d909b605d403682d306260c1c6ac406d85b20b6c163826302760474036812f2026196c3904267998a0734644406d8d4e15ec24c806d00e606b412c835b00be0e9471a425993fe46d20bac0c105b20b6c26d850302ea04ec06082d905b6047413186a704b21b6c2d6812f0ed20a94153829b1dee3a3c244926a84b312641a79013231606b4240866b04b1098e26d83b512ca274455989cc835b126416d82d90b4e148422981ad053a3bda12ccf7b074e) (ReplayFast.packedGroup 6 0x4d60c0811900d6074471c8333026a271c19986e283a304640c081d100d6270a0e8c1d1030204640358003066604d437089c683a307440c0c18100f904660e181e700fa05ec08c41e780fa06040eac0031eb9074600186b08387000c89d41b9862226145f58060836f000c4e3811f129d06ce18e896312ca41443e487051b3e0ccc49c41ad917a22a47ab88ba82bf01ac001893902ea258a08cc8a7126a247c780893681c7197c98140bf93be278c1cb88be80fb000c1a940638cba188c9308fb480572a544af8961194a35ca007c493001e3d6a003c1a5000e125c27482c4804b006400580a7079d000e001802500521e8c03180e300564b0408c895d09ae01f2015c0e3017e000c01280290f461ab40318203067a0b94137802b0c960a9c0f384eb02fa16bc3c9834f1e96146c2d685ed08de219411080fb01e2090418b87271bbe333c63f85411715038e012800302be0b6c071811982fa38ca071d2c1224a00a43d180e3023a04620afc00300c60b9405f829f054e057c8b2407d80fa25744f98d1d13d9046612889c081c70aa44924025800631a401282db00061a843d18063023202fc325829f223201f40714119804a018c05f82a70232057e1a3904902371c4490f4119804a02fc14f80030d420be48a6834e817f1af400140bb985e073461b40b983860744185407d823a2572012c0030d42018c36086bd017e00246fe8ef70666018c00180250d7a02fc0068009000a04940ff86a10d8212e43d6831518d202e43a086810d0619f409b869d00fa182424383e1085902e603180030d7a02fc82786a10d8213b409c8c690f4602e477b831d0176038c08e8a3511ce3b7c53a40e393de09d44f540bfa59a08f205dc0030d42009436086bd09da02e477b834700c604940fe80bb0272187c3748c690f460b1c071811d017e191c46e92e3122d02fe1178d97171a30c405f8aba81c7038c08c8647077e22fa08cc65f045e365c6188234817f197c12e40bba1e61e9411540b99bfa243c004823c804b0094031823a804b000c350802502820ccc17c838700c602e40018baf014e1af4966822a804b018c05c8baf14b6000c3d1904f06f6098c9018057014e089c0ff82e52582049c05f8181069e02ec01286bc817f480c2758b510bde3bcc012c6810cfa009205cc0030f46018c05c833327be04d405f86e3126d02fe03583408173018c05c8347017e06e438881b70a4200140d7921e817f0b6400180b9068e4b0409387a315fa018c14880bb044608bc11340bb97c21b0c350818f03fa07fc1758e071d4615842b580bb035e1af4360800500121a0c25c8b0e81771da461890f304f6249205cc003069e01766348180801f323c3d4400380061d9405f4003817e018c007817d1d92000c02e8dcf05b6217426980b912c6259449c870912bd02e64f989d513e2279c38c89ec80bb1bec09c82c70575000e05f800f02fa3b2437d813909f6018c163805d00063eac6e782db093e107c21284b9024e0bb41ca80b9035a0f4205cc2131f4206cc6234003817e003c0be8ec90df604e416381d500c602fc007817d1d92017409d800313a6273c098832b197619843918ea70e0a1f140af80b1017a26cc20f934100a9000e03180bf001e05f4764805d02761bec09c82c70006198417a83d6800704ec27c843713a2209c411865f0c46123c1958f0902621c7c391871d0e4a11b46e187050f3e3bd40af8b9b1826046c08c80bd017602e42bb800280bb017416d885d0781017637d82c700b90bd6198933c854b04e4093908a80c324f4188894c801f02fc27d8063054a0d1c0078e3905b6127c1768061146224844a989651272258c34a831107f208e46884061801e38e403042ed837229fc8eb85210cce4ac434341c39726070c5cc41d5929e0cb41e5405d8c720cac48f400f801e0a9403182e5058e017409c81d5057728c44b08965267a258a0eac00f00c30b1c12781d480bb0d1c05f849711d60bb415d400f817e0a9403182e5068e27fc16386a720261b5c36d800f0cb619a4030805d1e0e490c5a085d901a6069c11585bf012a43cc09c82f5127249ec8d042f58ed24a2c9ad82f5088e252a17ac13b08060f5c311845a80bb01841528347017e018c02e823b87ca22aa02ed01308ea0b9435386d70cd60bd43348481090a15ec00786db13fe0f1c7798417010216b402e87690536069426780a716e2026412887de80c30a941a390130cd202fc03182e50d4e003c36d86d713fe0e947839243168217640d385bf045604e487989210ed24a2c9ad806111a222fc469862304750e9603183a485eb37345e882f4878f27fc28a8893097612fc77b914708620a6c6e683eb23da2a743b443a59242094449842a5817e018c16382a51f5639746e78e3905b6127c1f981390972049c1d283c7079a40fc6d3808101a61524207813b028a0c44209c24f12a5103e49e843512990f361e683e584ae257a1e6c4fb23ae095c7d293e0878f397409c83c1207e369c4908061923e24a4495862700c10f064928921055324c448f82a9126d0e960ea88aa872b0e944a641d5917a075445d42a5817e018c1a78e9b02720b641e082a5054e0f1c81f83948797253c4a6933d12950f1e74d8139078e0e566f28394878f0cd427d85d121ce127406985ed0972475c14843c185b202fc1a78e9b0272)))) (q (q (q (ReplayFast.packedGroup 6 0x14014806f03860514000806b13a60184165935c8233005c002802900de01ac0018175127a01f6037814506220002037c1d5124201bc165892480df001400b802903860ee200bc06f028a07544a3806f002e1e8c0a28337035a01be00b81d500fa047496081190f4601bc4a54119802e1e8c08c849303aa43ac1608f191291046600b81d50f4601f4790894e80fb046400b807d258224ca03ec13909aa160c0ea807d023e4c044ef411f827213542c18f8e82330014001933700fa43ac48f407d802e1e8c49b4017800a000c99b811f000a01f40be89c5000a01f40be8119002e047c71c8184823f005c2728119023e38e44e989cb04be253208fc017023238e4001811f129210341668fa8802f005c0d6c00500fa05f44974017926a01f408c800502fa38e448f89371262233400b41858e36251a08cc1850362046400281b902721bec0d641b9830a06c40e1844102ae05141564185828a000c0e1834b063a06c40c281b7938a274c91f894c830b06dc7ea8184836324cc00280031a4624bc0e1800306960c7449a8fd5126d06b64e189cf00da252a0a2c0050006348a08cc00500060d4c0be81190386249408782be823304640e18933139e000c169813382ea252a08cc00500060d2c18e835302fa070c0998145023227120a2c00306220b4c31281e3026b05d44a74133926a0014001834b063a0d4c0be862502ee277c4f285fd13b9046600182ff02ea3c844e7410f800626240ba893c821b2eac786813681cb13b486040cfa2b244d4115400583ce31a400240bf938201ac498406f93920b3c4994033967222d2012c32d063d005e34a8c511cad004600193930695001e1dd91b6800b001c09a80110336000c00281e6800f079c09a80110336000c0038133004a005c019401183ce000c0378011129a04d40f38003017e046489d801113a604ec33080e5218e033c9c640e5917604ec67089ca817f00444c4801103ce000c89d806f0232274c4e7894d027604c41a5831d212a1bfc3838dc30f963c5409c84e91f2e02fc77080cf883a051205fcb65139501be0bd834c802f066c2df401183ce04d40018011002e066c002c49f009a444c2d18004809b1634952401783ce00440018135093e1aac02680170b3e04cc8d3806f16021f6c6ba81bf03f1005e02681e7002204d400186ab06a605ec24f913b09f6098c00b843909d23e5c31987db0f6e3df42178f9f06ea19046e58539033a0ebc0878f2a802f000c09a81e7227600441a9817b0696013409c849f04c6005c115831d024e0e7406780bf273e0a8448940cf8c56084c8e081b1051e474462c40178d564ccc0728bab1f3e067c0ce821f0286372c05382fd002e470413686630d1502fe4988257118901be67a868e809b079c008813500061aac1a9817b093e44ec27d90c70b464284131936f22261a24331819f0cae14e46e584e903fe08ea008c00303ce04d427d80110336001c0dc8133004a00cc21c84e91f2e10740728865044100ce0198b3a804b168439f4007826a066c001802500de125c27480070db210142b18567009a07c2037c1350336000c03783d5146d01be0cd80cf006745c43644025826a066c2df81350336000c012819b019e45cc6cb822a804b2c4403a91130a423eec7128b3a8023000c0f3813509f600cc0128133021a1cfc037819d017e125c2748011114a3e5c83d91c30c2e107421f8f2a817f01bc001813503ce00cc086873f037201f427d81390ca6049c6f281ad0c22144420e88650c12089c9998bab07c501be001813503ce00cc086873f037201f427d81f3222631040fd806f017e15bc2b8862f0c1e3fb481282350a22107409c8865035b2da45aa8443165104360f3803303720c740018135227613ec2ba85a1021a06b421c84e91f2e10743db8865044d06b609c8de5035a049c32981390c56084e7a18d5d03a30a1c638410d83ce16fc01981350b42000c09c8653024e0a3407291e7024e24949cf835f12f903969998dbe817f0f541104033817e079c03e817b000604d489d81d103720c74086819d01ca004483d80331aea4752072c1390ca6049c6f284df01ca0a944c38f430c460ae48e48d8f0bfe46da0e8c0bf03ce01f40bd8003026a44ec2ba907d03720c74086819f0b4a158c2b282350272039415281ac821b02fc08641ad845e262a086c1350006001611e822b000a4ccc80840bf83ce01f40bd80032276140c086824109d206e418e922526da02fc0da831103a22b047da87c70ea606b410940bf8bda24cc05f86271852304461285f92191090608681e700fa05ec001913b0272194c09382411e6a413407282a51582188c15c8d8f0bf221ba120c135000604340fd80750479043600181e7026a44ec03e817b04c6127427d858f0b36043421c84e9227a372c0dc922510ca08ee1fe8226821b04e42ba800303ce44ec03e817b01ca0a94086823b158101ee6e5814300f60082072c933124a123c072891e821b000c861407b85f209ac218403380f63762008c497087213ec8a78e0300220434019913f03f108be1178986847704e4247806303a108d68a78e03021a3742117d11f00c5084e46c88f720a623d20e8c36511f906ce76c8932826b04d449081b9038606ca0dcc003069506b60dc81b483030cb4195894e826b01f409a8119000605ec89d824f0359) (ReplayFast.packedGroup 6 0x4f4c003c05f008e004c29a80670a4e0294327852f02e6210400385a522ea363a003c05f00ce001c599811880bf056c02f8007083a0fa42e59243023e011c0098067001a007c00d8015108220c442281771071047e08f8047814a057c4408003001e001c02f800d028a107c0be804707d23f447f29346828b02940af88810006001c02f835b06b2051420e904325da04820a2c15f014a2204001886925da05120afc15f00ce0214311881c82bf057c0038067032e06145998bb6832f149c052853500ce193c00188671b250616033887f10f221c492d887c82ef3fc47208bbc82bf017c003841d0a6a019c29380a50c9e0d5c6bd8d870776364a0adc05f000e10740238357207a45843ce4007814a019c02f835b02b6057c003888110fe21e4311850910e205dc0cb818482ef02940ad80071102019c43f88790c4614d4293864f1d4a21f2003c013014a210c0d88013000e05cc0af81ad09260fa41f98c070a0d001e0bb805f0bc2029403385cb0362004c0af81ad0a6a149c327835702e621146bd8bc7064e001a08fc013023d06c6033881c835b029426a84d9112905ce0528067001a007c00d801510862104311883882bf056c2b941458006003c299801b17e6356410782011a51047e42180a580ce06b40d88013014a226c08e887e814b06c400981ad028a047c05285731092220c3be813b0ede2b845ce8e8724d221f40af80b102e502960d881ad023e000c007811d014a00a4159889900ce017c2978527083645ac2d28b230b8a02745f841b1835a051408f8067108a210441590eb107906b608f81ad098e051413141ad89d606b40a2c1450006006c29986a1036105160a293af0ae5051603587e6823f047c3d181b30672206c0a2411f83661e8c4178f07023d06ce3d1801310f206cc43e806710fe123c02f81b7037215cc206801300d6496442441b989d648920dbc87d00ce21fc1ab852f0a4e169479e88708367004c02f835706b60d6485d8197094e057c8708870836308041998f68835b017c20e88931f0a05d2033c06702b7000c00d853322d6056a0c2c883105e220403583b51091019e033880302ef004c08f4145905e047e12a883e80cf05dc033885d02e9019e0a2817715aa019c0d8888280cf05141ac805f02ee2b54033842106b60614428887b066200a408f889d107a04c434a813b0da106160c2814502ee2b5403381ad0363000c1c2800322d604820d6c849086620ba0c2c14502ee2b5403393b710e22224425888f005222341da8830828b05dc9db80131062004c0bb8ad5108a004c19e817715aa019c2b98491278205120bbc0a502eb200c00987e682e30e245d2415f8faa004c3ec40a58a66000c00d8201001a0294090415b840204820a2cf8f105504b6299801b0402043a090c209044e003a08fc661113d04665db8003001e092412587de821f08a4068c205001f0344491801312d2003c08e92c112ee38e403589791eae24ea068c971001e248c009896901a23e5c72e84e90872127c087811f1f22046435386651c32352c1a386850d1e1bc40ad411f9f2e0b6c4fd864526d5046608f8922821f248c00780d1166a191408f8923002625a471c800e81a3248c009810f025a0344890873a81a3248c009812d0e760e0c0078969073a37947e981a320d645f416f80d10f1d003e0a281211246003c08c801312ee04b4329878919b1003e0078970828b003c356938312e1003e0908923002625a4035811d12ea051451d817109da1a84782800e828b248c7908974824304844b8892300d6057c0a2893a82bf004c4b48b4f02390516009896900da25da090c92312ea004c0908441025a4e0c311848f12d2197c0af81450ce5057e0098121088204b439d93830f42370c5de415789b244c20a2c2c706a504d6168933c82674a5417b83dc825f0c9c34a846a8243043c08cc119024225a437d88ac8233046449d812126f225a2090c0131245047e9c1850305a6259a08cc923023204bc9c1411984a625a419a918b092e0364274851502aa3bcc84d410f827225a400989f680df01bc03e40d5a79e081c10c8d288153063c874407d965e17ec3008d8880df17e43018d8080c301ac0da40178422086463e401183b62e02002c2a30241000e0088005002e00a40a289c503aa000c89d8061002205140c24061828a24bc008c1d500c2001400b8029000601bc5af831d002201f40ab86450d1216744a68131015101f60028017005224d4008c003002e0184002806f16be0c74014801102ae05d489d86451c1e1a2432d859d129e09a4762401180de000c89d8937002e00140088491010624a2037c003000a005c89d806f028a00a408f811880df000c89d806f00fa3b6400280170052000c099407d836601be00280170052000c09a893680c301840a2892f00c2051400280170052000c89d80d480c3001400b802900c201bc035810e80df2494030c06100de01f408c8003000a005c89d81d5028a00a408fc1b7139d04660028017005224d2037c06100de01f60018017000a0d4c2cf913b271a49d430480ff0842089c22b8b1e80df01bc0018005002e0754014817505fd01be0ea891f0366000c0028017227600a40a28177145501860308145130601840028017028a00a403e89c480c3005c00280290232262400b8005005201bc0af8119002e)) (q (ReplayFast.packedGroup 6 0x35c48388c70546171c1898d4e80af015c9468363015610749218503031e033407a803501e604a46dc85ce825336dc0a387b281eb4a341b180ab083a490c06b8909120e236c46384f70d2a04ec0798905241a1f0c1db8f97116503ce0bf8da6819b16840f6819b019a035c47982d3120d033650288c70c5a34e202bd28d06c602ac20e9243031e023c06680f30b12167c0f5819b0296015c24b80f50ca604a40bf873913f9015e21e80cd00ae413c27d82270c360cec77b817f0a2d03d624b865302522aa40bf814881e7107404780cd00ae3fd482791ed0aa2063c35d80f301ea039430640f58aa214b435481cf093e071a079c49d057e3c72055c0f3046e1074162808f0156033402b8ff501ea413c15d823d0b9a05ca079c237058a023c055904f23da0aec80a80f309d20da40b9c41d0f3903ce11b808f058a02ac8f69015083a033402b8ff501ea0cf41b1904f2486004c7e6823d01e6066c3f4825311a6064c11940f3859e0df4079823125a2004c50a8a1105ae05ca118c013067a234416b8230857f05fc6ed41a389760d22055c2d5015648a40d141c383661e1a0d1c1a324860b1415d82cf067a107419d82be8287050c0e142d5883a1842166c173142103ce0098920815708dc06282bb011e0b1419e818f098203d405580f30ba102ae9219015207a153c2c382cd008602aa166c33b00f50aee11b82c5011e37fc0778da700260cf416a4237a4860b1416f823706ee31a420e82bb0b963e5c16642df883a4e3416dc013049a248216cc19d01550b5634f891e846f10741f584bb1f9a0b1492182cf11ae08da167c33d064a0c9c2af42cd802624dc48f8935126624a449692a9089508de19e8d4d183a0d0c11b8d3d1a320b9c0f286108597004c49942c59a5e004c12988a6846308c446088d111aa234c24a857f0d2a1f020b9c17314310b069a28bd2857f35a46b283bd17cd057e46988d111aa057c45942bb87de0fb423990cc81af035c3168ba885732f2c10d8cd281af18b406b40e58ac20392159c01305aa24ca156c3df07650aae570876f0e061d4c87d845d1f250aa627f85b520a90a963f682e0854722cc1af88fe8543065c962429799fe31b414b8d8e852313f4919404f809e31fa101c013124901f618c8013062d01be03785ff00f9053e0f68610817f16248fb409d85564704791406da71a0b82006c00d1292053c4e6851f16ae02fa006c51f001a22dc10189cb000624c4189806d0df6225c4dc8307134602741af8be320d6353a036c9310406272c0a789cd138201b44c28e391a562722006c51f0006080c4e5800d1261080e0a789cd0ef61e8c4ca414f8d8e025e498851f012e01ac4a4851f012e000c0a78313023a273487589cb258227220a7c51f012e047410189cd065e3d5c875814f13963ce44e442038a3e025c0358948835719742498728801b080c00640cf840606aa00ac2030029003e067800e815302a4007407b80f6003a0a5c14b001d08f611e800e8007000c007415982b2003a0b6c16d001d0a3e101902285031bf40074125824a003a13dc203207509d6101904284db080c5a9426b84063f9a134c2032111098e10190aa84bf488c00741b98372003a12ec20308e10946101855a849f080c7f2424584063772121c203227108ee1018e0a833b067400741a5834a003a10fc21f001d07fe0ff800e8337066c00740ad840602b20cfc19f001d069e0d3800e8143028400740a38146003a0fec1fd001d003606c800d001d08ae5e980ab8456003a006c3130019025e49889c10006003c11d8097005602ac120cbf304322f9211dc02b116d06ae0d58014802f005c658821518f108d64928989131601ac8a840e58b7205d2003c00701c908be00390c08153001c054407b800e01ea0a5c0070295032600380c88453001c1d0413d800e04f2113c0070be9071e00381c68447001c756401d800e0072091c0070245088600387408427001c7f44211800e3e32105c0070415083e0038ea282d7001c0b5420d800e2d02104c0070d69081e0038c4c840b001c3244201800e3a720f9c0070f7d079e00392d483c7001c95b41d5800e3aea0e1c007250506e60038f52836f001c35c4143800e050a0dac007213106ce0038e828363001c71341ad800e3c0a0d4c0071c59065e0038ee6830b001c3514175800e14e2010c007004100ae01586fb1a46090c001800f048a24820b9ca15267a285a015c18502e61bec0be8f4b093a47947198d2304863bc42d6802a82e705cc69181750df6090c1638661224a253409d8402830b000c122800e82eb274c0b9c003001e0c4c0be8cb482bf137c90e415b862606d20a2c33506a104b6087822b0401047e187830114190466165882c81a3001c405909e814b00943ff409b98fe32841408cd880cf029c087405f831e062c1e780d0808f088c106800e804b000c007818f0316083200fc6610049006e2909152802b06a401d8120801b026c2e380ab17c5001e003800d09da006c00a801b02ea0034023883d0f46211487581b0803700340ba87a30036007c414401b803601ac3f5401f803648fc0d8401b801a011c4094015a75a20aa006c175001a000c007916b002a22748f5883c802b001c1ab8b53025900360d88493001a007c00d801500be210c0358ed310b1017e3f3800322d6000c8f5800e808f) (ReplayFast.packedGroup 6 0x1a041708fc117d201b48e0805d011101b6115804701be07d2032c80b004a127c20f8515097a41542f280190bc606cc25c8fab00163d643328ce9217a0224032822b011602bc07786f11b721a42032c025083e413402ecb590f3900963538025002624fc02e800b0019017609d80130cca1b544c740258016104200cc665258a202c59687950032002c012805d008e04843b6810d1f360a6c044405d965a1584405879500160094332805d0eda15440f1816b040d017624f801904560174939875b1c310176596880b093e002c00c822b00ba165c0aa85b90f2a00942b093690aea0bac2f5841f05c23eac28a82b502be12ec08b83eb06e201b4009800d02720194494406d801a04e44c6806588122d9a02ec5610cca081c0c2816a804b19940f5858d0b321a9c3de804702d6088a00cc795165a202c00c81eb0b1a166411180250b72011a012c80b165a00642cc82070f2a07ac0db8e9505d6011a00cc019165a002c332849f0d4e386482a8df10eda38e429185250456011c068808b05d6365c15a40198cca2cb42cb858b1016078c103822302d6168c3ca80470242043400c829b0112373a00ccb2d10161e542cb8019040d002e71c8025001600ca012ccf9004a33ac24f924308523cfc093805d271a0192033cc5d18be0ef45dd406599f2005c170811920ba312c30e8af90d750176012849f253210a467585d90bba052c0368ce8804b127c02e8191031e019401280891e8101960058b57213a1f4c00987d680bb199467585dd0bb206cc0b981a91659002e1298cf901b2017471c8ceb0bba1764005860700c9002e24f8b2d00164172032c17f1f55017606c92431c721a64069866500ca127c02e8be900ce04749468c2117720f0c613411d80ce036400b87bd0456022c1758d9725e5019e71c80d902fe019a086d1ff037a2cb2033cceb0bba019406c92430cca127c27f8dcf097204845d58381021a121a032c0d90cca3b847388f6f097a386400cc3470951002e15381b30032002c0c7806680bb19942748d4b1b82202c091403380ca000c01988bb114e0c4c00180331176171c6ac403380ca00cc3d188bc806701744538013116200cc45c8e332582047445a4033806622a463490eb1169017602e8033914e004c03580331161019603288b0839f16e430441b1899212e42aa81b0838f05fc8968182838716f434741b18d824ac209cc13904b626420bec2b504f2005a0adc2b7051a005a0a2cda90f2e0802015c20313f9005e01480030492005a014c20312f5005e101897b115e005c01580290006056c06783ab227608d40a28a0082b7000c023822b01fa022c121414582b62af200bc3530756000c067801680572174015817d1fd605120d1c5df0bb606c20aec093008d02f61d683f7064a02f4155815d24fe11a494b417b95c21dbc0bd4193a46e4e642308fce82f7135c97f41738a6e070a028c4e900a105be35282a8816b100405a411f861a047a0afc0ef26c503960c780e482ab351c015414b832218640ba41498e9e1af20a3c4e9047d04d629281c6826715a439a412fa09a41ac11540db826a04b400980db028e24b4494892b081604cc1b9812f1269051e009812d026a051a06dc135025a004c06d8147883a02ac496892906be102c1128d71012a051a06dc135025a004c09f8149125a24a4499835f091a036c5de4149802642b209fc013125504d6009813f026a24aa0a3d04d021d04fe09683270cc20c7a09ad03f025a036419e817f1dc212ec6da80ab097e12f481f816905f5036e3af80db277904ce246835f093e400435e841d0c3e34843af874302660e4c49541339256036e3af87490eb21d341af84dd2442036c191412d8026229c19e812d093e42747a0813301561b1c19d914682671b1c84e82cf08522d4409a83550d2a004c49580bd0bae04ca09ad09d01b904b609a806508523e5c0a380dd1d8605e469784bf0a3a11dc97a813f02de0c7409681490f1a004c51086950d8e0b34412835f143504b6826906b06ce148c096414982f2330a0a3c0131ea2247a09ac0650596197419481550d8e004c2148f97125a04d449282b31cf218e47a78928826b004c2148f97125a1f94363833d026a13ac7a7900107a64794494847306be35c41fa892b0156082c7fa86bf040a483c2669198826b004c49681351269022625e8088825313a4580873723aa379c5e9800e819b14f40668a0e817f02fc2f8409f813e1eac4cb40f580260c4c1868aaa81e709bc16940cd80260b4c556407997422ec43578bac80c300c46348079245202ac20e9243019a127c09380f309020ddc5f480f514720ddc6358129120e01844634129825201842058a0480c30c44030412988162b2a07ac12713fa23cc5528aa1048e0e642058c6481e700c463480cd1b4e10747e684bb0972127c27d818f07d6059424382090b221842066c03100f248a405580cc80f31074001817b04c601e49b840cd824e02143298aa9019a28e463840cd93fa0e64638407988e609d202bc0791de900c616a841d2486015c0018263268a3e5c13a847306fe0ddc80082ef07da16e412280310582035c2a8828f1a0e4e3418e88bb23d6171c0af405780ae0b04066904f0479033620e80cd03460faa066c41d08e605fc28e405786c602ac20e928d00ae098c12e827506fe0ddc6f3826d05de))) (q (q (ReplayFast.packedGroup 6 0x202c61d8d751ac600fc0108111194209c40144117822e32ac1428289050e31fc66c91e1187505be1d1805682cf38f400240f7859603da0a6c7530f8e2d920a4c103235e043a05ac32b016903de0018996816b04ec0bd8f8680d3000c0028f3f0006001405a817f00ba002c02b83d901ee000c214800b132e01a47ac899880d30fd41b9862300d248042ba85cb0c1503de0019243131d02d6921805d0016001402b80b51de248ac21483d908ea146c25e86d30b9603dc001800b03b903de0018a511496066490040b58006490c02e800b000a015c05a8a51094a292c5268f590caa294a05ac0030066490c02e8057016a2b3404c835f198641ac5e540b5800600cc02e84e50016015c05a80f715a502d602b80b5006503de04c879906be1d1491040df80061d42040c0031e7d017600189268037000c168805c800b00146f4801b002602044974005803600141aa40818036052433780df0102006c0a4805705a22ac400640df8a06052a040c0f7111501e6001805c8037001400189991bd20172002c01b0066006c0a582532036000c0058997000611e424283391f8e13fc23a8cdb00160014067869b05ce027c0408f72800b0ce44ff80df09e2067c98681ff08f212147e384ff08ea336c335865b17da0014019833913fe037c278819f1aee12147e3866b00164c340b38595123605341158b352666021403c862301d2361a002c0030016015c88982c705c60a740028df50109052e80d8003067212140c38da8803733e4445801b01ef0ce44ff888501be03bc07b8e1b003208aa00dc33913fe36cc44580df018e006a0a4ccf90595015e1818003131901466e18e4d00ae0eda002c497000a13a4701864d053e052c0b781970ac201440fb41238006125c2748e9b02fe1154091413d884204f430641298006061a091c49709d204a411540cf800624840098954817b0ac40dd40af824a0a04343402b815e0a240e84015901602f40a48665001613fc00b86cd19d61ef42ee85d9002a4174345859f026610ec091812704e6033c14084ef10c900563de80bd0cca202c015868703e6167c1758047002a0a02015c003001600ac67c8cf0822f000c17040eb80064cd2015c003002e202c0a481230d021ef467586cd001600ac07582e1024e0644618819f189e19fc0c884ff09de219411640eb85d6470402340bd9016052436680bd0362002c00b8ceb0b96271418280bd0362128424d86650016005c80987b9063a34ec1a286830e5a35743a6862b034102f63668cf90d4e128424d90550b9602f44cf80eb135502f670c831d0362128400b880b029206dc182811715c602f452c41b7859239da0d8c0030016005c67c81b119e206dc0da41bd8006264a0dbc0030622249a0dac003133106c640581488353034410740c38336030a015c0030055037e6bb833901be4c320c8c0030672060a0b9cd3f1a8a0f0c15e41178a120a547dc4003822e000c5ac81728007000c0c2c191030a33ea0c8c2191a01061610a8d5882e70354001407d84ca01f20b8c6810d7905be0cb8e9282cf07fc0998bec82c70e0c228415f85360bca0aac251043d04ce2a6814a8253145407e8518823f3cfc093400f84ee003a08ec421048504661008fb0822f0124001410d8c12025c9748d8d0bee362a07ac1ef00fd037e2dc822881b714f406d899881a3073c09040af9a920a5462c408981122ea46af838d1acd02260448ba3071e3582044c38b02e101b615e83bd0ff6350202ec92700d6264a029c0a305b1013600b89848093090410d82171ab100ae07a811f0055009e275849f009a08ba012c6050d9d006630885cf0c19003e15780168017003c00c880b0016127c7ac8025097212f425f84e920aa009c31a8643036a012433284ff0456011c0458bab1b9a33e4053856b00122c3a024c66523820a9c34786ed05f9009e24f866500320124057802509d241347ac84bd20aa04cc70c84b91c72003c00584ff00ba04846e680531b7201b40098089004e241a057ceff0385022606b85110c8d009e009802711e60a8c2e083111a9d01b6005800f1c7211fa029c3e7011e014a02ec02509d23d6400c8049238212f425f800f251a0bf2024cf59004a12f482a84e9093e04cc70c8e39001e0064005822b008e022c8dd90f31b2e2eac1758dcd19f240f40df80490a9a1a040f88df080931da40fa804925e629da024c04914f227a45398a7b095a28ba024d2f30405009624f851500ba01241158047011633ac1568024809333ac24f866500ba14546e78e39001e012403682908093127c33280490d1e0064153800b001e3d6402e80890242155427f85310cae1a9c1fe408981260092036c7bd02ce05fa024c0190aaa017424f8515001e202c00584ff040e01b42c68223030a0124090803b1b36029a024c6ed07be0122036c06d003215544058681093e14547ac800b0cca2c5c13482810a5a088c34886ed029a36e2036c0191016155431a800f1c72373c02e806d096a05d2036c20702de058c0bf4065854e06c202ece39001e132470c833907e1009602487bc801f003c0aa8024801f127c00c84ff09d23e5c3228f9b00ba107c35382990252048482a800f0b7210fa012ccf90049017624f8dcf01fa1452012c80b004a127c20f8515097a41542f280190bc606cc25d92171f563d6433281bf00ca) (ReplayFast.packedGroup 6 0x5c31e80330252049c61d82530361005600a81710c22012401186bd0c7a020c93a80fb00ae41a405740158092008c35e863d0042020c02b9069002a167c9c6927501f602ba00ac0230c7e005409240218d7a18fc094802080931af431f818504d6012200ac80b027a3b6c00a86bd0c6218ec0ff8b590152084c34e860901f6115c05c40bf834e08aa057d0e3171502ae66380a78c06333a04fc1fb0956033a04eccc70c02334a044c08902dd02465c181db195d023e03c8064810f01240c28b5901a902167cb904c80ff2e0c5bf8b7d170a2e245c385b30bfe01b203ec1010c8e00ca03dc42700ad01d6075819b028501ce1bb805680db09f42a186af00fa1722031c0ff00262762030c005067227fc00684271afa083202ac14303f100e607180ce801f287c009811280130024007403189c600e2007c4290c190026007800b001200c421486e70456053c2e7403188523e5c03b80731afa03ac04f836f00da05ca007c0030b7217c4214869c801316e4214800301f23eac89586e70d3a17c4034873103de03aa001c41d24860024001800f0066011c055822b01da015407c85cb1b4e2c2c07b803107d612ec0e3403181ee376c697837700ae065c06f81bb047e064408f8d20801f03640018009001e4bec879822a801f003c02b80d90006002403a8019858208f2007c00300120e0c06c93330455000e03d80572452006405592430006127c07b808518d20b542ba8027036a138c311865d0095000e00c80db001208ac2ed8c690116003c1f3848300f6015c2ef92290156063c921841d0a2a184425e84bf0aea000c03080311b2e3f1c18e82eb02fa06cc07b8085092a009c03181b480071074308801901b60024115823b0bb60dfc24185df031e490c69781b9000603142bd4003802e000c08a81bf02660a32007c009083a08ac00785150a3a12ec82d400f801208ac00c9243083a036c2ef827b03fa365c01880610bb613ec28a851d0c2212e425d83eb01a205a42438ef725f204cc00780e480f748a4004841d06ee127481e8f1d00cf00f4115404b86be3bba015c1e700b219b46e84019808e002600480330096029c015841d012212ec8cc84e909d612f425c818b09f6035c09086110c1a3ffc04780610062176c12781a501960344064807b010e027423a816a8013012c015809109d24134275841d0012048408180ab011e04740334009812212ec20e8c751a5e012c053802b233212f425c818b09f60484308860d0032040c2a880e50bb60f9c24f8209026a121c35d8009026d012e04884bb083a012c1f5837f00fd012e025807f806a029c20e814f00fd029e04884e9209a12ec20e8377093a40a481e839f006a07b4615851c80570244274904d097600ac8149161207900ae20e8091097613ac9218057005645841f685cb014e34bc07c8da701ee037c0dd81a302ee051a053c41d0056053c13f402b80562d640488d2f097e12f492180be810f062c2a880af02e900ae5ac803b268a029c043802a815f04d40cd84d08057107404884bb07d61204241847307da176c019853f233213a427584bd0972062c8b986110aa205d4015859f026a02ba015c55109f613440f5819b002e194c01541c79a5e376c6fd80df00ae06ec0d18177047d047e7208ff08007000c08f41c38006071a014c0030051027e001809e837f000c15240cd800603320ddc0030abd06de00185128363000c1cd41a9800613120d1c0030585068600181de833f000c0f041998006074a0cbc00309cd065600186988323000c0cc4189800633420c3c0030329060e0018f4082ff000c43b417b800621ca0b2c00310e90586001818282b7000c0bf414380060b8a08bc0031545044e0018ad08223000c4c740ff8006292a07ac00315ad03be00182e881d7000c17340c580060cea048c09105a9019e0cd8066812310747e68ee1012203141d880eb006603bc0f6821d01ad03be2a885ab0b9e15941f740eb8122031426684cb1dc2154420e8fcd248634bc0c485ab03da040c5ac80be818b10747e583ea81233b842a8841d1f9a062c06d85db0b9e024428d80eb018a03bc090824f00a6050a075c41d01b6146c2ef85db0aa213ec0018091031605fc0b081d481b7107430640ad807602b2033c003002e490c20e80db1472049c03340d188ee059428e40bf8006483a05cc76903ea033a02ac0ed01f20152033c003124e0c440334065800624fa01cc695166e401a013c0031335003e29085230be210747cb800f0ab200f41b48377093a36e48b08f1c801f148429185f1083a3e5c2c885930b2a033c013800f02fa00e48b881bb01ea02e2013c41d1f2e009c01c8bf4804f000c173815a8047000c76d801700ca008c6348187022e03aa011c0650d7a18f4405859f272e034430881a30456088401380230b7a02fc634842c817f4134977402790161af49cb81a30b3e184431d81a9004e39c421640658d7a3b6c11580650f4a07a49c680ff00410196001812104561af476d880b027a18ec00a83150222167c9cb819d0352034411080bf0ad6008c032848702261e9c0fe8ef704020cea088c12110161af431d8631019e04440bd8585015105ee06886090fc215b4110411180063b6c170403f8006283c0358ada8043000c6558cb5004231fc14280288043000c65a8021050e00a2010c003196a)) (q (ReplayFast.packedGroup 6 0x1c004801704ae0032042c085000f02940038023005200041828048814b01240cd82da8147058401740a185260282002c005036d0286002831a813b001450d405d800a24ba024c00500b900de0498120805700dc024802a8123032400640038006003203ec031007500e603a8658805f01f404e800d198e021c00880cf1c3600e40508c7f012201ac661854b071600bc5c5870b03de1cc2035c36b00ae01aa050ccc703da06745c5838b06d6330a048c0e901c2039c5c58379180901fe032808e80d700cc018806b06d501f605580a880db00e4006403b819e00460088b8b0076072c649403581162392008c01100764122008c0110076216a008c0350022201435e8023196a334c3578cd88077004403680110ace07046f7801100fa00ec0e0815526f501b62b381c10e2900ee0e0811a8023111405081c100222bdc2864011802231840504011814a028405180110382024401d8a5b00f900ee0e0803b043e4b3403f81db1992333464f806d1931029625882b9011602b2050c011014a16f405380a1016a07340598c8c80db16cc03640b5999202ce35786bd0045028e00881c102be02942de80a3014f32440e68ccc8147004414d81c101460bcc0e0829b1bd6029c6648bc3078632f2053c1cd1782321c1e18c8c81470704008829b007606bc29080a3014e029605281db0389029e29285210179029664581cb1709028e0e085b10e2a02ec05082950826013403880a704cd028664181cd195d0266044800c8023070404c81d90022073480c4099994e075c0e48b850e22322a037c06f00f7182c006403f80e600fc1f7405380f60032025c55300a500ae0158073009500ce0848032812f0414019408f820e00ca01fc03f006501ee03d8032806300c40194089884200ca041c41f006501e6078803280ef03f40194075885200ca038c0fb006501ae038803280d305e40194065818e00ca030c0a10065015e051803280ab063c0a2405387060db2028c38306d1012e1d380568093106402b403f8836015a01cc5a100ad00de2ce8056806301dc02b402b8942015a013c0dd00c9009609f811080430984013401382f6004c419401f82ca004c41a401d82fe004c41b40198382096200bc057084a00ca004c42300ad0016012800d004a002400b8019003a00cc0098003003e00142118111016e0fec04c8bef1c6e308a00fc01700a500760098061004d006600b8009004a004c01f80610295005e004801300f2004c00b80250d8e025c0018110802f0094363809709ee002400985d700f2198419686cf0f861f1c00f87530066005c84e93cb004603dc1ec869500a1005e7a88f4f004200ca004c0170012127c012800b012e060c27580230102000c0098065004e044409c832b02761a5427a40178012009400980150046003404781bd014a0cac7ab8f5f25ca009c57081390ede00741908056802b005400640098012006407b81a9006602cc00b400998d20094006800902b6004c015800301a60654602402b801200cc00c80b301ee005e00981311f8606f2004c0f7002600240d4808e8013004c03280f7027600e407b80df004a00342818023002600c402b8069092a197c0798017001215d42ca8e210f3e19c430f86231b820f62004c025001a004c0188069018a000c21480370012021c0cd8049029204bc0c68003085240c433d80a104be182c2928c0100550126195808880132c340044037810e066c0b6800981f2002408740318b4201dc0e18087075205b402a4025802617cc01b802500d6020c07b8de10cbe10dc24780310096008c3118065034213e40988f5f1e4e1c0406787470dba0a0c33883710092015a025c5f31bc2138407b865f016a015c2bc80751d12187c0254075802601d205ac4eb0311020e012801300ca00dc0058013010501ae0128037002601ac07b800b00e9020e7e2802680eb01d47af806480eb1c1c3e58b65004d01ae03580570cbe19bc01b802500323d7c38087471d7e048c0cf406b806e0094274818880a7004c0134025804a00c612b8032804b00dc97a80371a5e05e4281801300ae00140cc805301ee38cc24f802309ca00942ba857d019e00c41b983ff010603342e08b3d167e03d41ae84e91c7d00c601b8503004603cc24f80130332003c08b803116ca0b7430f87c30d1a3934333810b0336444a012c02300260664035800f0cc20cb420485c1004901ae0a8806a8063008c00785c10cc200c2035c02307fe3e52029c00500ae00dc69780130cbe15e424a806b0f3e489c01b8d2f00ae0014009806b0af2125432f879f0cee0b1c83080cf0e7a19bc03a837307fe0e44125835d00a62cd40ac819e80eb34bc088406b83321d347368b6520ce044a01bc07500d600da03ac019016a00de00981bc8033004c0324007a09a010c2ab9181257e001c0438074800f413435e8de700321e6c2ab818b0b1e001a00cc6bd0aae41340c5800700321e6c0fc856f0ada3e2c0864019806e49dc06880cb230e0354067801901ae03e435e863d01de31da06bc0cb045500660658037003103560658037010e08f4276803700ee3eb42f740d1806e2d3c93b40cb9bce032c03b879b0d79032e8d2904d230e3e5c30887d10252331a064c01501ed02a6308800c8107053478940498aea070a011c935002606d2010c3db00ad005600a86bd0c7e) (q (ReplayFast.packedGroup 5 0x45bc00e4013809200544d087830edd0026001801301320064004800300f9004e009801a803b0244011401b80a6000c017401580a6000c03e808e8027002c00a800f00360124193801f0006004c049808d023212c402b401b880e000c03c8cc6802b002c00d8065001e012419380370006004c029807d0065004e3308013003a140426b8503080e12444d08d6f221e055c3b88773095e1a4c34b814100461cac3a38ffd010e005404e80f706be04ac1b083c48037002c0018027012d002e00580488033101c66340098006026403f400380920064001850302c200244d0876f0e9a006c19190670162172c41d80208037006401280030a060584032803500410066001850302c2006407b801b0012197426b89a1080e1dbc7a38e6d0aea4b1c193930b0b9601ec013c09900490026001801901ee009c029849309ae0fdc87d87710e560b6c018806d02de0d743aa809505160022013c0250006140c0b0801901ee006c029806500e600d401f83eb0b9612ec0108027004617bc30f83270355009e5df923c8033000c28180150046058467c802100163d54012824d092200ac067400ba58e0082001c04900ba00b4001800b0041000e07b805d18d2008c0348027000600e400c8025027242cc32f85b6805700c4015403b83fe048201cc2d10091003601c800c805700ac006403582ce0032016c12d001900a6108800c8033020400640178c0e0032002c54f00dd00060038067000a0064000800706d6154c0be82eb1d0a0122002c019000a03dc0008007001a15e400b836b1f3214ec2a9829700520adc15a82eb01d6070463d8cb7199a3324657833f0d5e028200cc007008d00160038047000a005e01e8009800e08aa002c0070002001400480170051002600492f2802f000400b80c300750026137919d009d0016002800905d61ef403a4009986200a400b82b4800b01541758f22800300140008007006a018411540058082113c0284001806a01041b585250a4201442268f9902c617bc00483f3000e0004044822b165601c404f8005239a061a002c007013e0b1c05c804106d614a408c8047045602540ae852100a2113421c81630bde008c1ae82f10086011402d8059090e475c00c865b00ee03dc24a8005140648d43b8872b01820f24357802d18f1000621584fd001a10e4011822b00e2027c05c91d700ee03dc025800080ef0b7466e4075830232e2025c57919dd010e0d6809b00510026004800d00ea00d6003822b008e00f401a40178c8a012a004c5f3000e005c2a7822b008e00f404588e50106002403880b91f06143200bc06706d5002603b822a800f155c021836b010a) (ReplayFast.packedGroup 3 0x9209540248253000632d402480030e6200140118309060a01340178009000201c402f80bf045600ec153829b00520a82002c0050002000c00686bd0b7a08ac03880a2800b002400188848003006c0438003001600440678001001e001c00280b8801f002c0018cc28003000c66180010a9e00cc02b836a800b000c000800502a6023a005c35d0006002c663800f015e005c66b400f80060044067835d015e000c024873103ca08e4649400b80060fcc0174005800a01aa004c00900ba012401680208013002404c8003198e101c00d40098012002c26b85030092018c0078329002602c4232876f0326)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29777 : (runProg 6 (evenMask 217) (s29777,get4 s29777 0) p29777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h24 h27 h38 h64 h76 h78 h87 h88 h93 h94 h102 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29777 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4083 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1091 u87 87),(R Z5122 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2056,(R Z7062 u16 16),Z2056,Z2056⟩,(R u24 Z2856 24)⟩,⟨⟨(R Z192 u76 76),Z4584,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1316,Z5399,Z1316,Z1316⟩,⟨(R u107 Z2238 107),(R Z7310 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3093⟩,⟨⟨(R Z400 u88 88),Z4861,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1530,Z6012,Z1530,Z1530⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7485 u64 64) u118 118) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3463⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z4985 u12 12) u76 76),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1833,(R Z6769 u16 16),Z1833,Z1833⟩,⟨Z2650,(R Z7837 u118 118),Z2650,Z2650⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4116 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5181 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2085,(R (R Z7157 u64 64) u128 128),Z2085,Z2085⟩,Z2949⟩,⟨⟨Z276,Z4716,Z276,Z276⟩,⟨Z1341,Z5608,Z1341,Z1341⟩,⟨(R u107 Z2276 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z505,(R (R (R Z4905 u12 12) u76 76) u78 78),Z505,Z505⟩,⟨(R u27 Z1578 27),(R Z6156 u118 118),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2506 113),(R (R Z7601 u94 94) u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3575⟩,⟨⟨Z923,(R (R Z5024 u12 12) u76 76),Z923,Z923⟩,⟨Z1885,(R (R (R Z6855 u64 64) u94 94) u128 128),Z1885,Z1885⟩,Z2673,Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4180 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1160 23),Z5240,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2155,(R Z7193 u94 94),Z2155,Z2155⟩,Z2986⟩,⟨⟨Z330,(R Z4752 u78 78),Z330,Z330⟩,⟨(R u27 Z1384 27),Z5647,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u109 Z2319 109),(R Z7381 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R (R Z3208 u94 94) u118 118) u128 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4928 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u24 Z1630 24),Z6392,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u49 Z2526 49),(R Z7750 u118 118),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3654⟩,⟨⟨Z989,(R (R Z5047 u12 12) u76 76),Z989,Z989⟩,⟨(R u38 Z1959 38),(R Z6918 u16 16),(R u38 Z1959 38),(R u38 Z1959 38)⟩,(R u38 Z2748 38),Z3881⟩⟩,⟨⟨⟨Z160,Z4298,Z160,Z160⟩,⟨(R u24 Z1227 24),Z5299,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u43 Z2214 43),(R Z7263 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R u24 Z363 24),Z4782,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R (R Z1460 u76 76) u91 91),Z5798,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u45 Z2336 45),(R Z7414 u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3352⟩,⟨⟨Z752,(R (R Z4949 u12 12) u76 76),Z752,Z752⟩,⟨Z1755,(R Z6692 u118 118),Z1755,Z1755⟩,⟨(R u113 Z2602 113),Z7798,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3713⟩,⟨⟨Z1019,(R Z5070 u78 78),Z1019,Z1019⟩,⟨Z2028,(R Z6997 u118 118),Z2028,Z2028⟩,Z2821,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4095 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1098 24),(R Z5152 u78 78),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u38 Z2061 38),Z7085,(R u38 Z2061 38),(R u38 Z2061 38)⟩,(R (R (R Z2888 u88 88) u118 118) u128 128)⟩,⟨⟨(R u65 Z225 65),Z4604,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1320,Z5406,Z1320,Z1320⟩,⟨Z2242,(R Z7314 u16 16),Z2242,Z2242⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z405 u88 88),Z4867,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1534,Z6032,Z1534,Z1534⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7522 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4989 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1849,(R Z6777 u16 16),Z1849,Z1849⟩,⟨Z2661,(R Z7843 u118 118),Z2661,Z2661⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4120 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1146 u94 94) u118 118),(R Z5189 u78 78),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z2095,(R (R Z7171 u64 64) u128 128),Z2095,Z2095⟩,Z2962⟩,⟨⟨(R Z296 u102 102),(R (R Z4734 u12 12) u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1349,Z5614,Z1349,Z1349⟩,⟨(R u45 Z2306 45),(R Z7360 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4912 u12 12) u76 76) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1582,(R (R Z6230 u64 64) u128 128),Z1582,Z1582⟩,⟨(R u113 Z2510 113),(R (R (R Z7629 u64 64) u118 118) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3602⟩,⟨⟨Z930,(R (R Z5028 u12 12) u76 76),Z930,Z930⟩,⟨Z1889,(R (R Z6873 u64 64) u128 128),Z1889,Z1889⟩,Z2677,Z3863⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4216,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u23 Z1204 23) 24),Z5246,(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨Z2178,Z7209,Z2178,Z2178⟩,Z2990⟩,⟨⟨Z341,(R Z4759 u78 78),Z341,Z341⟩,⟨(R u27 Z1414 27),Z5652,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2323 109),(R (R Z7388 u16 16) u118 118),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z688,(R (R Z4933 u12 12) u76 76),Z688,Z688⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R Z6588 u94 94) u118 118),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u49 Z2531 49),(R (R Z7768 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3675⟩,⟨⟨(R u24 Z994 24),(R (R Z5051 u12 12) u76 76),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u38 Z1966 38),(R Z6930 u16 16),(R u38 Z1966 38),(R u38 Z1966 38)⟩,Z2756,Z3885⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4364,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1287 93),Z5304,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2223 43),Z7281,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u24 Z372 24),Z4795,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1465 u76 76),Z5838,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2356 109),(R Z7435 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3378⟩,⟨⟨Z758,(R (R Z4956 u12 12) u76 76),Z758,Z758⟩,⟨(R Z1779 u102 102),(R (R Z6710 u64 64) u128 128),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2612 113),(R (R Z7807 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3724⟩,⟨⟨Z1029,(R Z5078 u78 78),Z1029,Z1029⟩,⟨Z2043,Z7016,Z2043,Z2043⟩,(R Z2835 u87 87),(R (R Z4054 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4102 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1106 24),(R Z5159 u78 78),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u38 Z2065 38),(R (R Z7136 u64 64) u128 128),(R u38 Z2065 38),(R u38 Z2065 38)⟩,(R (R (R Z2892 u88 88) u118 118) u128 128)⟩,⟨⟨(R u65 Z233 65),Z4676,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1324,Z5411,Z1324,Z1324⟩,⟨(R u43 Z2247 43),(R Z7318 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u65 Z440 65),Z4887,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1538,(R Z6108 u16 16),Z1538,Z1538⟩,⟨Z2476,(R Z7531 u94 94),Z2476,Z2476⟩,Z3546⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5015 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1858,Z6788,Z1858,Z1858⟩,⟨Z2665,(R (R (R Z7850 u64 64) u118 118) u128 128),Z2665,Z2665⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4156 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u23 Z1151 23) 24),Z5201,(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R Z2099 u102 102),(R Z7177 u16 16),(R Z2099 u102 102),(R Z2099 u102 102)⟩,Z2973⟩,⟨⟨Z300,(R (R Z4741 u12 12) u76 76),Z300,Z300⟩,⟨(R Z1356 u94 94),Z5621,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2310 45),(R (R (R Z7366 u16 16) u94 94) u118 118),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u23 Z1592 23),(R Z6284 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2515 113),(R Z7703 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3616⟩,⟨⟨Z934,(R (R Z5039 u12 12) u76 76),Z934,Z934⟩,⟨(R u109 Z1931 109),(R (R Z6883 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2682 49),Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4236,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u23 Z1208 23) 24),Z5274,(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨Z2201,(R (R Z7247 u64 64) u128 128),Z2201,Z2201⟩,Z2994⟩,⟨⟨(R Z349 u87 87),(R Z4765 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u27 Z1420 27),Z5773,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2328 109),(R (R Z7392 u16 16) u118 118),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3237⟩,⟨⟨(R Z695 u16 16),(R (R Z4937 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1676 u88 88) u128 128),(R (R Z6628 u64 64) u128 128),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2552 113),(R (R (R Z7781 u64 64) u94 94) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3683⟩,⟨⟨(R u24 Z1001 24),(R (R Z5055 u12 12) u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2006,(R Z6937 u94 94),Z2006,Z2006⟩,(R u23 Z2797 23),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨Z179,Z4556,Z179,Z179⟩,⟨Z1308,Z5312,Z1308,Z1308⟩,⟨(R u107 Z2227 107),(R (R Z7292 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3073 u64 64)⟩,⟨⟨Z383,Z4811,Z383,Z383⟩,⟨(R u93 Z1509 93),Z5866,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨Z2382,Z7448,Z2382,Z2382⟩,Z3451⟩,⟨⟨Z774,(R (R Z4961 u12 12) u76 76),Z774,Z774⟩,⟨Z1784,Z6717,Z1784,Z1784⟩,⟨(R u113 Z2617 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3759⟩,⟨⟨(R Z1036 u88 88),(R Z5086 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2048,(R Z7027 u118 118),Z2048,Z2048⟩,(R Z2839 u87 87),(R (R Z4061 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4108 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1110 24),(R Z5164 u78 78),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2081,Z7146,Z2081,Z2081⟩,(R u113 Z2928 113)⟩,⟨⟨(R u38 Z262 38),Z4696,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1330,Z5477,Z1330,Z1330⟩,⟨(R u107 Z2270 107),(R Z7327 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3119 45)⟩,⟨⟨Z466,Z4897,Z466,Z466⟩,⟨(R Z1544 u29 29),Z6140,(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R Z2484 u128 128),(R (R Z7545 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3561⟩,⟨⟨Z907,(R (R Z5019 u12 12) u76 76),Z907,Z907⟩,⟨Z1879,(R (R Z6805 u64 64) u128 128),Z1879,Z1879⟩,Z2669,Z3842⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4166 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u23 Z1155 23) 24),Z5207,(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7186 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2979⟩,⟨⟨(R u23 Z314 23),(R (R Z4748 u12 12) u76 76),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u27 Z1362 27),Z5641,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2314 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3184 u64 64)⟩,⟨⟨Z618,(R (R Z4921 u12 12) u76 76),Z618,Z618⟩,⟨(R u93 Z1614 93),Z6340,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2521 113),(R Z7739 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3637⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R Z5043 u12 12) u76 76),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u38 Z1953 38),(R (R Z6900 u64 64) u128 128),(R u38 Z1953 38),(R u38 Z1953 38)⟩,(R u113 Z2720 113),Z3877⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4246,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1215 24),Z5283,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2205,(R (R Z7256 u64 64) u128 128),Z2205,Z2205⟩,Z2998⟩,⟨⟨Z353,Z4771,Z353,Z353⟩,⟨Z1450,Z5779,Z1450,Z1450⟩,⟨(R u45 Z2332 45),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z4945 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6664,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2574 u118 118),(R (R (R (R Z7793 u64 64) u94 94) u118 118) u128 128),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3707⟩,⟨⟨(R u24 Z1007 24),(R Z5066 u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2020,(R Z6967 u118 118),Z2020,Z2020⟩,Z2815,Z4012⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4568,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1312,Z5373,Z1312,Z1312⟩,⟨(R u107 Z2233 107),(R (R Z7298 u16 16) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3078 u64 64)⟩,⟨⟨Z390,Z4835,Z390,Z390⟩,⟨(R (R u93 Z1515 93) u94 94),Z5960,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7459 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3456⟩,⟨⟨Z812,(R (R Z4965 u12 12) u76 76),Z812,Z812⟩,⟨(R u107 Z1818 107),(R (R Z6747 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2645,(R (R Z7831 u64 64) u128 128),Z2645,Z2645⟩,Z3763⟩,⟨⟨(R Z1040 u88 88),(R Z5098 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u38 Z2052 38),Z7045,(R u38 Z2052 38),(R u38 Z2052 38)⟩,(R u24 Z2847 24),(R (R Z4070 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4084 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R Z5123 u78 78),Z1095,Z1095⟩,⟨Z2057,(R Z7065 u16 16),Z2057,Z2057⟩,(R u24 Z2859 24)⟩,⟨⟨(R Z193 u76 76),Z4588,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1317,Z5400,Z1317,Z1317⟩,⟨(R u107 Z2239 107),(R (R Z7311 u16 16) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3094⟩,⟨⟨(R Z402 u88 88),Z4864,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1531,(R Z6016 u118 118),Z1531,Z1531⟩,⟨Z2435,(R (R Z7488 u64 64) u128 128),Z2435,Z2435⟩,Z3464⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z4986 u12 12) u76 76),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1837,(R (R Z6770 u16 16) u94 94),Z1837,Z1837⟩,⟨Z2651,(R (R (R Z7839 u64 64) u118 118) u128 128),Z2651,Z2651⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4117 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),(R Z5183 u78 78),(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R (R Z1143 u88 88) u94 94) u118 118)⟩,⟨Z2092,(R (R Z7162 u64 64) u128 128),Z2092,Z2092⟩,Z2958⟩,⟨⟨Z285,Z4720,Z285,Z285⟩,⟨Z1342,Z5610,Z1342,Z1342⟩,⟨(R u45 Z2299 45),(R (R Z7353 u16 16) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R Z4906 u12 12) u76 76) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u27 Z1579 27),Z6160,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2507 113),(R Z7602 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3578⟩,⟨⟨Z924,(R (R Z5025 u12 12) u76 76),Z924,Z924⟩,⟨Z1886,Z6856,Z1886,Z1886⟩,Z2674,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4184 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1166 23),Z5241,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2175,Z7200,Z2175,Z2175⟩,Z2987⟩,⟨⟨Z331,(R Z4753 u78 78),Z331,Z331⟩,⟨(R u27 Z1385 27),Z5648,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2320 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3209 u94 94) u118 118)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4930 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u24 Z1636 24),(R (R Z6400 u64 64) u128 128),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u49 Z2527 49),(R (R Z7753 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3656⟩,⟨⟨(R u24 Z990 24),(R (R Z5048 u12 12) u76 76),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u38 Z1962 38),(R Z6927 u16 16),(R u38 Z1962 38),(R u38 Z1962 38)⟩,Z2749,Z3882⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4300,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1254,Z5300,Z1254,Z1254⟩,⟨(R u43 Z2217 43),(R (R (R Z7264 u64 64) u94 94) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u24 Z365 24),Z4783,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R Z1462 u76 76) u91 91),Z5800,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z7419 u118 118),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,Z3353⟩,⟨⟨Z753,(R (R Z4950 u12 12) u76 76),Z753,Z753⟩,⟨Z1771,(R Z6696 u118 118),Z1771,Z1771⟩,⟨(R u113 Z2603 113),Z7800,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3715⟩,⟨⟨Z1023,(R Z5071 u78 78),Z1023,Z1023⟩,⟨Z2032,(R (R Z7005 u94 94) u118 118),Z2032,Z2032⟩,Z2827,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4096 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1099 24),(R Z5153 u78 78),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u38 Z2062 38),(R Z7086 u94 94),(R u38 Z2062 38),(R u38 Z2062 38)⟩,(R (R Z2889 u88 88) u118 118)⟩,⟨⟨(R u65 Z226 65),Z4608,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,Z5407,Z1321,Z1321⟩,⟨(R u43 Z2243 43),(R Z7315 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u1 Z420 1),Z4869,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1535,(R Z6040 u16 16),Z1535,Z1535⟩,⟨(R (R Z2459 u16 16) u64 64),Z7523,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4990 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1850,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1850,Z1850⟩,⟨Z2662,(R (R (R Z7845 u64 64) u118 118) u128 128),Z2662,Z2662⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4124 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),(R Z5191 u78 78),(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R (R Z1147 u88 88) u94 94) u118 118)⟩,⟨(R Z2096 u102 102),(R (R Z7172 u64 64) u128 128),(R Z2096 u102 102),(R Z2096 u102 102)⟩,Z2965⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4735 u12 12) u76 76),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1353,Z5615,Z1353,Z1353⟩,⟨(R u45 Z2307 45),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4914 u12 12) u76 76) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 (R u23 Z1589 23) 27),(R (R Z6232 u64 64) u128 128),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u113 Z2511 113),(R Z7688 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3613⟩,⟨⟨Z931,(R (R Z5036 u12 12) u76 76),Z931,Z931⟩,⟨Z1890,(R (R Z6877 u64 64) u128 128),Z1890,Z1890⟩,Z2678,Z3864⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4220,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u23 Z1205 23) 24),Z5270,(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨Z2180,Z7238,Z2180,Z2180⟩,Z2991⟩,⟨⟨Z344,(R Z4761 u78 78),Z344,Z344⟩,⟨(R u27 Z1415 27),Z5759,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2325 109),(R Z7389 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z692 u16 16),(R (R Z4934 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R (R Z1673 u88 88) u94 94) u128 128),(R (R (R Z6598 u64 64) u94 94) u128 128),(R (R (R Z1673 u88 88) u94 94) u128 128),(R (R (R Z1673 u88 88) u94 94) u128 128)⟩,⟨(R u49 Z2532 49),(R Z7774 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3677⟩,⟨⟨(R u24 Z995 24),(R (R Z5052 u12 12) u76 76),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u38 Z1967 38),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u38 Z1967 38),(R u38 Z1967 38)⟩,Z2787,Z3886⟩⟩,⟨⟨⟨Z173,Z4448,Z173,Z173⟩,⟨(R u93 Z1299 93),Z5305,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2224 43),(R (R Z7282 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z375 u16 16),Z4798,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1503 93),Z5852,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2358 109),Z7442,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3392⟩,⟨⟨Z767,(R (R Z4957 u12 12) u76 76),Z767,Z767⟩,⟨(R Z1780 u102 102),(R (R Z6712 u64 64) u128 128),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2613 113),(R (R Z7811 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3735⟩,⟨⟨Z1030,(R Z5083 u78 78),Z1030,Z1030⟩,⟨Z2044,(R (R Z7021 u64 64) u128 128),Z2044,Z2044⟩,(R Z2836 u87 87),(R (R Z4056 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4104 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1107 24),(R Z5161 u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2066,(R Z7138 u94 94),Z2066,Z2066⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z239 65),Z4680,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1325,Z5412,Z1325,Z1325⟩,⟨(R u43 Z2248 43),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3105⟩,⟨⟨(R u65 Z446 65),Z4891,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1539,Z6120,Z1539,Z1539⟩,⟨Z2479,(R Z7533 u94 94),Z2479,Z2479⟩,Z3547⟩,⟨⟨Z904,(R (R Z5016 u12 12) u76 76),Z904,Z904⟩,⟨Z1859,(R (R Z6792 u64 64) u128 128),Z1859,Z1859⟩,⟨Z2666,(R (R (R Z7851 u64 64) u118 118) u128 128),Z2666,Z2666⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4161 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u23 Z1152 23) 24),Z5202,(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨Z2100,(R Z7178 u16 16),Z2100,Z2100⟩,Z2975⟩,⟨⟨(R u23 Z308 23),(R (R Z4745 u12 12) u76 76),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1357,Z5634,Z1357,Z1357⟩,⟨(R u45 Z2311 45),(R (R Z7368 u16 16) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4918 u12 12) u76 76) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1601 93),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z7704 u64 64) u94 94) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3618⟩,⟨⟨(R u27 (R u23 Z941 23) 27),(R (R Z5040 u12 12) u76 76),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R Z1939 u102 102),(R Z6885 u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u49 Z2688 49),Z3874⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4240,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u23 Z1209 23) 24),Z5275,(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨Z2202,(R Z7248 u94 94),Z2202,Z2202⟩,Z2995⟩,⟨⟨(R Z350 u87 87),(R Z4766 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u27 Z1422 27),Z5776,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨Z2329,(R (R (R (R Z7394 u16 16) u64 64) u118 118) u128 128),Z2329,Z2329⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z697 u16 16),(R (R Z4939 u12 12) u76 76),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R (R Z1677 u88 88) u94 94) u128 128),(R Z6640 u118 118),(R (R (R Z1677 u88 88) u94 94) u128 128),(R (R (R Z1677 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2556 113),(R Z7782 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3684⟩,⟨⟨(R u24 Z1002 24),(R (R Z5056 u12 12) u76 76),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2009,(R (R Z6945 u64 64) u128 128),Z2009,Z2009⟩,(R u23 Z2802 23),(R Z3978 u78 78)⟩⟩,⟨⟨⟨Z180,Z4561,Z180,Z180⟩,⟨Z1309,Z5342,Z1309,Z1309⟩,⟨(R u107 Z2228 107),(R Z7293 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3075 u64 64)⟩,⟨⟨Z384,Z4828,Z384,Z384⟩,⟨(R u93 Z1510 93),Z5867,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7451,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3452⟩,⟨⟨Z775,(R (R Z4962 u12 12) u76 76),Z775,Z775⟩,⟨(R u43 Z1789 43),Z6726,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R (R Z7826 u64 64) u128 128),Z2626,Z2626⟩,Z3760⟩,⟨⟨(R Z1037 u88 88),(R Z5087 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2049,(R (R (R Z7033 u64 64) u118 118) u128 128),Z2049,Z2049⟩,Z2840,(R (R Z4062 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4110 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1111 24),(R Z5172 u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2082,Z7149,Z2082,Z2082⟩,(R u113 Z2934 113)⟩,⟨⟨(R u38 Z263 38),Z4700,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1335,Z5490,Z1335,Z1335⟩,⟨(R u107 Z2271 107),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z477,Z4901,Z477,Z477⟩,⟨Z1545,Z6144,Z1545,Z1545⟩,⟨(R Z2485 u128 128),(R (R Z7560 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3569⟩,⟨⟨Z920,(R (R Z5020 u12 12) u76 76),Z920,Z920⟩,⟨Z1882,Z6843,Z1882,Z1882⟩,Z2670,Z3847⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4168 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u23 Z1156 23) 24),Z5209,(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2983⟩,⟨⟨(R u23 Z317 23),(R (R Z4749 u12 12) u76 76),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u27 Z1381 27),Z5644,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u109 Z2315 109),(R Z7377 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R u45 Z622 45),(R (R Z4922 u12 12) u76 76),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1623 u87 87) u91 91),(R (R Z6348 u64 64) u128 128),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨Z2522,(R (R (R Z7740 u64 64) u94 94) u128 128),Z2522,Z2522⟩,Z3651⟩,⟨⟨(R Z985 u87 87),(R (R Z5044 u12 12) u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u38 Z1955 38),(R Z6908 u94 94),(R u38 Z1955 38),(R u38 Z1955 38)⟩,(R u113 Z2725 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4248,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1218 24),Z5294,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2206,(R Z7257 u94 94),Z2206,Z2206⟩,Z2999⟩,⟨⟨Z354,Z4774,Z354,Z354⟩,⟨Z1452,Z5782,Z1452,Z1452⟩,⟨(R u45 Z2333 45),Z7401,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3263⟩,⟨⟨(R Z748 u16 16),(R (R Z4946 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6676 u118 118),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,(R (R (R Z7795 u64 64) u94 94) u128 128),Z2575,Z2575⟩,Z3708⟩,⟨⟨(R u24 Z1008 24),(R Z5067 u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2021,(R (R Z6970 u64 64) u128 128),Z2021,Z2021⟩,Z2816,Z4016⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4572,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1313,Z5376,Z1313,Z1313⟩,⟨(R u107 Z2234 107),(R Z7302 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3080⟩,⟨⟨Z392,Z4836,Z392,Z392⟩,⟨(R (R u93 Z1516 93) u94 94),(R Z5968 u16 16),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7460 u64 64) u94 94) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3458⟩,⟨⟨Z813,(R (R Z4981 u12 12) u76 76),Z813,Z813⟩,⟨(R u107 Z1819 107),(R Z6765 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2646,(R (R Z7832 u64 64) u128 128),Z2646,Z2646⟩,Z3764⟩,⟨⟨(R Z1041 u88 88),(R Z5100 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u38 Z2053 38),(R (R Z7052 u64 64) u128 128),(R u38 Z2053 38),(R u38 Z2053 38)⟩,(R u24 Z2850 24),(R (R Z4072 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4088 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1096 24),(R Z5148 u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2058,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2058,Z2058⟩,(R Z2861 u64 64)⟩,⟨⟨(R u1 Z195 1),Z4596,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1318,Z5401,Z1318,Z1318⟩,⟨(R u107 Z2240 107),(R Z7312 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3098⟩,⟨⟨(R Z403 u88 88),Z4865,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1532,Z6020,Z1532,Z1532⟩,⟨(R Z2456 u64 64),(R Z7492 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3465⟩,⟨⟨(R Z827 u78 78),(R (R Z4987 u12 12) u76 76),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1838,(R Z6774 u16 16),Z1838,Z1838⟩,⟨Z2659,(R (R Z7841 u64 64) u128 128),Z2659,Z2659⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4118 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1144 u88 88) u118 118),(R Z5187 u78 78),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z2093,(R (R Z7166 u64 64) u128 128),Z2093,Z2093⟩,Z2959⟩,⟨⟨(R Z294 u78 78),Z4732,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1347,Z5611,Z1347,Z1347⟩,⟨(R u45 Z2300 45),(R Z7354 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z4908 u12 12) u76 76) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u23 Z1580 23),(R (R Z6168 u64 64) u128 128),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2508 113),(R (R (R Z7604 u64 64) u94 94) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3579⟩,⟨⟨Z926,(R (R Z5026 u12 12) u76 76),Z926,Z926⟩,⟨Z1887,Z6858,Z1887,Z1887⟩,Z2675,Z3861⟩⟩,⟨⟨⟨Z88,(R Z4188 u78 78),Z88,Z88⟩,⟨(R u24 (R u23 Z1202 23) 24),Z5242,(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨Z2176,(R (R Z7201 u64 64) u128 128),Z2176,Z2176⟩,Z2988⟩,⟨⟨Z333,(R Z4755 u78 78),Z333,Z333⟩,⟨(R u27 Z1386 27),Z5649,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u109 Z2321 109),(R Z7383 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R (R Z3210 u94 94) u118 118) u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4931 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z6448 u64 64) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R Z7755 u118 118),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3671⟩,⟨⟨Z992,(R (R Z5049 u12 12) u76 76),Z992,Z992⟩,⟨(R u38 Z1964 38),(R (R Z6928 u16 16) u118 118),(R u38 Z1964 38),(R u38 Z1964 38)⟩,(R u38 Z2750 38),Z3883⟩⟩,⟨⟨⟨Z164,Z4318,Z164,Z164⟩,⟨(R Z1279 u29 29),Z5302,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2221 43),Z7272,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u107 Z3031 107)⟩,⟨⟨Z366,Z4792,Z366,Z366⟩,⟨(R (R Z1463 u76 76) u91 91),Z5802,(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z7422 u64 64) u128 128),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3357⟩,⟨⟨Z755,(R (R Z4951 u12 12) u76 76),Z755,Z755⟩,⟨Z1772,(R (R (R Z6700 u64 64) u118 118) u128 128),Z1772,Z1772⟩,⟨(R u113 Z2604 113),(R (R Z7802 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3716⟩,⟨⟨Z1024,(R Z5072 u78 78),Z1024,Z1024⟩,⟨Z2038,(R (R (R Z7008 u64 64) u94 94) u128 128),Z2038,Z2038⟩,Z2830,(R (R (R Z4050 u12 12) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4098 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1102,(R Z5155 u78 78),Z1102,Z1102⟩,⟨(R u38 Z2063 38),(R Z7098 u94 94),(R u38 Z2063 38),(R u38 Z2063 38)⟩,(R (R (R Z2890 u88 88) u118 118) u128 128)⟩,⟨⟨(R u65 Z227 65),Z4616,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1322,Z5409,Z1322,Z1322⟩,⟨(R u43 Z2244 43),(R (R Z7316 u16 16) u118 118),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3102⟩,⟨⟨(R u65 Z434 65),Z4872,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1536,Z6048,Z1536,Z1536⟩,⟨(R (R Z2460 u16 16) u64 64),Z7526,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5012 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1853,Z6779,Z1853,Z1853⟩,⟨Z2663,(R (R Z7847 u64 64) u128 128),Z2663,Z2663⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4132 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u23 Z1149 23) 24),(R Z5192 u78 78),(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R Z2097 u102 102),(R Z7173 u16 16),(R Z2097 u102 102),(R Z2097 u102 102)⟩,Z2968⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4736 u12 12) u76 76),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1354 u94 94),Z5616,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2308 45),(R (R Z7362 u16 16) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3158⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R (R Z4915 u12 12) u76 76) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R Z6240 u16 16),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2512 113),Z7695,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3614⟩,⟨⟨Z932,(R (R Z5037 u12 12) u76 76),Z932,Z932⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R (R Z6880 u64 64) u118 118) u128 128),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,Z2679,Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4226,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u23 Z1206 23) 24),Z5271,(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨Z2196,(R Z7239 u94 94),Z2196,Z2196⟩,Z2992⟩,⟨⟨(R Z347 u87 87),(R Z4763 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u27 Z1417 27),Z5768,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u109 Z2326 109),(R Z7390 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z693 u16 16),(R (R Z4935 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1674 u94 94) u128 128),(R (R (R Z6600 u64 64) u94 94) u128 128),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2550 113),(R (R (R Z7775 u64 64) u94 94) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3680⟩,⟨⟨(R u24 Z996 24),(R (R Z5053 u12 12) u76 76),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u38 Z1968 38),Z6933,(R u38 Z1968 38),(R u38 Z1968 38)⟩,Z2795,(R (R Z3973 u12 12) u76 76)⟩⟩,⟨⟨⟨Z174,Z4464,Z174,Z174⟩,⟨(R Z1304 u91 91),Z5306,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2225 43),(R (R Z7286 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3047 u91 91)⟩,⟨⟨Z380,Z4800,Z380,Z380⟩,⟨(R u93 Z1506 93),Z5853,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2361 109),(R (R Z7443 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3395⟩,⟨⟨Z772,(R (R Z4959 u12 12) u76 76),Z772,Z772⟩,⟨Z1781,Z6713,Z1781,Z1781⟩,⟨(R u113 Z2614 113),(R Z7812 u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3756⟩,⟨⟨Z1031,(R Z5084 u78 78),Z1031,Z1031⟩,⟨Z2046,Z7024,Z2046,Z2046⟩,(R Z2837 u87 87),(R (R Z4058 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4105 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1108 24),(R Z5162 u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2069,(R Z7139 u94 94),Z2069,Z2069⟩,(R u113 Z2921 113)⟩,⟨⟨Z247,Z4688,Z247,Z247⟩,⟨Z1326,Z5437,Z1326,Z1326⟩,⟨(R u43 Z2250 43),(R (R Z7323 u16 16) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z455,Z4894,Z455,Z455⟩,⟨(R Z1540 u29 29),Z6128,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R Z2482 u128 128),(R (R (R Z7538 u64 64) u94 94) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3548⟩,⟨⟨Z905,(R (R Z5017 u12 12) u76 76),Z905,Z905⟩,⟨Z1875,Z6796,Z1875,Z1875⟩,⟨Z2667,(R (R Z7852 u64 64) u128 128),Z2667,Z2667⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4162 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u23 Z1153 23) 24),Z5203,(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨(R Z2101 u102 102),(R (R Z7179 u16 16) u94 94),(R Z2101 u102 102),(R Z2101 u102 102)⟩,Z2976⟩,⟨⟨Z309,(R (R Z4746 u12 12) u76 76),Z309,Z309⟩,⟨(R Z1358 u94 94),Z5638,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2312 45),(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1602 93),Z6296,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2518 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3619⟩,⟨⟨Z972,(R (R Z5041 u12 12) u76 76),Z972,Z972⟩,⟨(R u38 Z1946 38),Z6895,(R u38 Z1946 38),(R u38 Z1946 38)⟩,(R u113 Z2718 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4242,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u23 Z1210 23) 24),Z5276,(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨Z2203,Z7249,Z2203,Z2203⟩,Z2996⟩,⟨⟨(R Z351 u87 87),(R Z4767 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1426,Z5777,Z1426,Z1426⟩,⟨(R u45 Z2330 45),(R Z7395 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z724,(R (R Z4942 u12 12) u76 76),Z724,Z724⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6650 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),(R (R (R Z7786 u64 64) u94 94) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3686⟩,⟨⟨Z1005,(R Z5057 u78 78),Z1005,Z1005⟩,⟨Z2017,Z6954,Z2017,Z2017⟩,(R u23 Z2805 23),(R Z3980 u78 78)⟩⟩,⟨⟨⟨Z183,Z4562,Z183,Z183⟩,⟨Z1310,Z5347,Z1310,Z1310⟩,⟨(R u107 Z2229 107),(R Z7296 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3076⟩,⟨⟨Z386,Z4831,Z386,Z386⟩,⟨(R (R u93 Z1513 93) u94 94),Z5868,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7452 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3454⟩,⟨⟨Z776,(R (R Z4963 u12 12) u76 76),Z776,Z776⟩,⟨Z1807,(R Z6732 u16 16),Z1807,Z1807⟩,⟨Z2628,(R Z7827 u118 118),Z2628,Z2628⟩,Z3761⟩,⟨⟨(R Z1038 u88 88),(R Z5093 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u38 Z2050 38),(R (R Z7035 u64 64) u128 128),(R u38 Z2050 38),(R u38 Z2050 38)⟩,Z2841,(R (R Z4063 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4112 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R Z5174 u78 78),Z1114,Z1114⟩,⟨Z2083,(R (R Z7151 u64 64) u128 128),Z2083,Z2083⟩,Z2942⟩,⟨⟨(R u38 Z267 38),Z4704,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1336,Z5496,Z1336,Z1336⟩,⟨(R u107 Z2273 107),(R (R Z7344 u16 16) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z478,Z4902,Z478,Z478⟩,⟨Z1572,Z6148,Z1572,Z1572⟩,⟨(R Z2486 u128 128),(R (R Z7596 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3572⟩,⟨⟨Z921,(R (R Z5022 u12 12) u76 76),Z921,Z921⟩,⟨Z1883,(R (R Z6847 u64 64) u128 128),Z1883,Z1883⟩,Z2671,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4172 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u23 Z1157 23) 24),Z5218,(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7191,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2984⟩,⟨⟨(R u23 Z320 23),(R (R Z4750 u12 12) u76 76),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u27 Z1382 27),Z5645,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u109 Z2316 109),(R Z7378 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R (R Z3206 u94 94) u118 118) u128 128)⟩,⟨⟨(R u109 Z657 109),(R (R Z4924 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1625,Z6352,Z1625,Z1625⟩,⟨(R u49 Z2523 49),(R (R Z7747 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3652⟩,⟨⟨(R Z986 u91 91),(R (R Z5045 u12 12) u76 76),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u38 Z1956 38),(R (R Z6916 u64 64) u128 128),(R u38 Z1956 38),(R u38 Z1956 38)⟩,(R u113 Z2726 113),Z3879⟩⟩,⟨⟨⟨Z139,Z4252,Z139,Z139⟩,⟨(R u24 Z1219 24),Z5295,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u43 Z2212 43),(R Z7258 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u24 Z356 24),Z4779,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1454,Z5786,Z1454,Z1454⟩,⟨(R u45 (R u38 Z2334 38) 45),Z7406,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3327⟩,⟨⟨(R Z749 u16 16),(R (R Z4947 u12 12) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1731,Z6680,Z1731,Z1731⟩,⟨(R u49 Z2576 49),(R (R (R Z7796 u64 64) u94 94) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3710⟩,⟨⟨Z1017,(R Z5068 u78 78),Z1017,Z1017⟩,⟨Z2022,Z6994,Z2022,Z2022⟩,Z2818,Z4032⟩⟩,⟨⟨⟨Z190,Z4576,Z190,Z190⟩,⟨Z1314,Z5378,Z1314,Z1314⟩,⟨(R u107 Z2235 107),(R (R Z7303 u16 16) u118 118),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3082⟩,⟨⟨Z394,Z4837,Z394,Z394⟩,⟨(R (R u93 Z1517 93) u94 94),Z5972,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7467 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3460⟩,⟨⟨Z823,(R (R Z4982 u12 12) u76 76),Z823,Z823⟩,⟨(R u107 Z1827 107),(R Z6766 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2647,(R Z7833 u118 118),Z2647,Z2647⟩,Z3765⟩,⟨⟨(R u93 Z1076 93),(R Z5117 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2054,(R Z7054 u16 16),Z2054,Z2054⟩,Z2852,(R (R Z4081 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4093 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1097 24),(R Z5151 u78 78),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u38 Z2060 38),(R (R Z7081 u64 64) u128 128),(R u38 Z2060 38),(R u38 Z2060 38)⟩,Z2872⟩,⟨⟨(R u65 Z221 65),Z4600,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1319,Z5402,Z1319,Z1319⟩,⟨(R u107 Z2241 107),(R Z7313 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z404 u88 88),Z4866,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1533,(R (R Z6028 u64 64) u128 128),Z1533,Z1533⟩,⟨(R Z2457 u16 16),(R (R Z7500 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3467⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z4988 u12 12) u76 76),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1843,(R (R Z6775 u16 16) u118 118),Z1843,Z1843⟩,⟨Z2660,(R (R Z7842 u64 64) u128 128),Z2660,Z2660⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4119 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),(R Z5188 u78 78),(R (R (R Z1145 u88 88) u94 94) u118 118),(R (R (R Z1145 u88 88) u94 94) u118 118)⟩,⟨Z2094,(R (R (R Z7169 u64 64) u118 118) u128 128),Z2094,Z2094⟩,Z2960⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (R Z4733 u12 12) u76 76) u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1348,Z5613,Z1348,Z1348⟩,⟨(R u45 Z2301 45),(R Z7357 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R (R Z4911 u12 12) u76 76) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u23 Z1581 23),(R Z6220 u118 118),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2509 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3601⟩,⟨⟨Z927,(R (R Z5027 u12 12) u76 76),Z927,Z927⟩,⟨Z1888,(R (R Z6862 u64 64) u128 128),Z1888,Z1888⟩,Z2676,Z3862⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4190,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u23 Z1203 23) 24),Z5244,(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨Z2177,(R Z7206 u94 94),Z2177,Z2177⟩,Z2989⟩,⟨⟨Z335,(R Z4758 u78 78),Z335,Z335⟩,⟨Z1413,Z5651,Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3211⟩,⟨⟨Z677,(R (R Z4932 u12 12) u76 76),Z677,Z677⟩,⟨Z1657,(R (R Z6568 u64 64) u128 128),Z1657,Z1657⟩,⟨(R u49 Z2530 49),(R (R Z7758 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3672⟩,⟨⟨Z993,(R (R Z5050 u12 12) u76 76),Z993,Z993⟩,⟨(R u38 Z1965 38),(R Z6929 u16 16),(R u38 Z1965 38),(R u38 Z1965 38)⟩,(R u38 Z2754 38),Z3884⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4356,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1286 93),Z5303,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2222 43),(R (R Z7277 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u24 Z369 24),Z4794,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R Z1464 u76 76) u91 91),Z5803,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u45 Z2339 45),Z7434,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3373⟩,⟨⟨Z756,(R (R Z4953 u12 12) u76 76),Z756,Z756⟩,⟨(R Z1778 u102 102),(R (R Z6708 u64 64) u128 128),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2605 113),Z7803,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3719⟩,⟨⟨Z1025,(R Z5075 u78 78),Z1025,Z1025⟩,⟨Z2041,(R (R Z7015 u64 64) u128 128),Z2041,Z2041⟩,Z2834,(R (R (R Z4052 u12 12) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4100 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,(R Z5156 u78 78),Z1103,Z1103⟩,⟨(R u38 Z2064 38),(R Z7128 u94 94),(R u38 Z2064 38),(R u38 Z2064 38)⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R u65 Z232 65),Z4620,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1323,Z5410,Z1323,Z1323⟩,⟨(R u43 Z2245 43),(R Z7317 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u65 Z437 65),Z4885,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1537,(R (R Z6100 u64 64) u128 128),Z1537,Z1537⟩,⟨Z2472,(R (R Z7530 u64 64) u128 128),Z2472,Z2472⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5014 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1856,Z6783,Z1856,Z1856⟩,⟨Z2664,(R (R Z7848 u64 64) u128 128),Z2664,Z2664⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4152 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u23 Z1150 23) 24),Z5198,(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨(R Z2098 u102 102),(R Z7174 u16 16),(R Z2098 u102 102),(R Z2098 u102 102)⟩,Z2970⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4738 u12 12) u76 76),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R Z1355 u94 94),Z5618,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2309 45),(R (R Z7365 u16 16) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3176⟩,⟨⟨Z512,(R (R (R Z4916 u12 12) u76 76) u78 78),Z512,Z512⟩,⟨(R u27 Z1591 27),(R Z6244 u16 16),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2513 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3615⟩,⟨⟨Z933,(R (R Z5038 u12 12) u76 76),Z933,Z933⟩,⟨(R u109 Z1930 109),(R (R Z6882 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2680,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4232,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u23 Z1207 23) 24),Z5273,(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨Z2199,Z7246,Z2199,Z2199⟩,Z2993⟩,⟨⟨Z348,(R Z4764 u78 78),Z348,Z348⟩,⟨(R u27 Z1418 27),Z5770,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2327 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z694 u16 16),(R (R Z4936 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),Z6620,(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2551 113),(R (R Z7778 u94 94) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3682⟩,⟨⟨(R u24 Z1000 24),(R (R Z5054 u12 12) u76 76),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u38 Z1969 38),Z6936,(R u38 Z1969 38),(R u38 Z1969 38)⟩,(R u23 Z2796 23),(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨Z177,Z4468,Z177,Z177⟩,⟨Z1307,Z5311,Z1307,Z1307⟩,⟨(R u107 Z2226 107),(R (R Z7291 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3052⟩,⟨⟨Z381,Z4809,Z381,Z381⟩,⟨(R u93 Z1507 93),Z5862,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z7444 u94 94),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3399⟩,⟨⟨Z773,(R (R Z4960 u12 12) u76 76),Z773,Z773⟩,⟨(R Z1782 u102 102),(R Z6715 u16 16),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2616 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3758⟩,⟨⟨Z1035,(R Z5085 u78 78),Z1035,Z1035⟩,⟨Z2047,(R (R Z7026 u64 64) u128 128),Z2047,Z2047⟩,(R Z2838 u87 87),(R (R Z4060 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4107 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1109 24),(R Z5163 u78 78),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2080,(R (R (R Z7144 u64 64) u94 94) u128 128),Z2080,Z2080⟩,(R u113 Z2924 113)⟩,⟨⟨Z261,Z4692,Z261,Z261⟩,⟨Z1327,Z5440,Z1327,Z1327⟩,⟨(R u107 Z2269 107),(R Z7324 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z459,Z4895,Z459,Z459⟩,⟨(R Z1541 u29 29),Z6132,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨Z2483,Z7544,Z2483,Z2483⟩,Z3551⟩,⟨⟨Z906,(R (R Z5018 u12 12) u76 76),Z906,Z906⟩,⟨Z1876,Z6801,Z1876,Z1876⟩,Z2668,Z3831⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4163 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u23 Z1154 23) 24),Z5206,(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7183 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2978⟩,⟨⟨(R u23 Z310 23),(R (R Z4747 u12 12) u76 76),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1359 u94 94),Z5639,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2313 109),(R Z7372 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R (R Z4920 u12 12) u76 76) u78 78),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1608,Z6332,Z1608,Z1608⟩,⟨(R u113 Z2519 113),(R Z7733 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3620⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R (R Z5042 u12 12) u76 76),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u38 Z1949 38),Z6898,(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R u113 Z2719 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4244,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u23 Z1211 23) 24),Z5282,(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨Z2204,Z7255,Z2204,Z2204⟩,Z2997⟩,⟨⟨(R Z352 u87 87),Z4768,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1431,Z5778,Z1431,Z1431⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z746 u16 16),(R (R Z4943 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6660 u118 118),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),(R (R (R Z7790 u64 64) u94 94) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3688⟩,⟨⟨(R u24 Z1006 24),(R Z5060 u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2018,(R Z6962 u94 94),Z2018,Z2018⟩,(R u23 Z2807 23),Z4010⟩⟩,⟨⟨⟨Z186,Z4563,Z186,Z186⟩,⟨Z1311,Z5350,Z1311,Z1311⟩,⟨(R u107 Z2230 107),(R Z7297 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3077 u64 64)⟩,⟨⟨Z388,Z4834,Z388,Z388⟩,⟨(R (R u93 Z1514 93) u94 94),Z5882,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7455 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3455⟩,⟨⟨Z811,(R (R Z4964 u12 12) u76 76),Z811,Z811⟩,⟨(R u107 Z1815 107),(R Z6739 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2637,(R (R (R Z7829 u64 64) u118 118) u128 128),Z2637,Z2637⟩,Z3762⟩,⟨⟨Z1039,(R Z5096 u78 78),Z1039,Z1039⟩,⟨(R u38 Z2051 38),(R Z7044 u94 94),(R u38 Z2051 38),(R u38 Z2051 38)⟩,(R u24 Z2844 24),(R (R Z4064 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4114 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,(R Z5177 u78 78),Z1127,Z1127⟩,⟨Z2084,Z7152,Z2084,Z2084⟩,Z2946⟩,⟨⟨Z268,Z4708,Z268,Z268⟩,⟨Z1337,Z5505,Z1337,Z1337⟩,⟨(R u107 Z2274 107),(R Z7348 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z495,(R (R (R Z4904 u12 12) u76 76) u78 78),Z495,Z495⟩,⟨(R u27 (R u23 Z1577 23) 27),Z6152,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u49 Z2505 49),(R Z7598 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3574⟩,⟨⟨Z922,(R (R Z5023 u12 12) u76 76),Z922,Z922⟩,⟨Z1884,(R Z6850 u94 94),Z1884,Z1884⟩,Z2672,Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4176 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u23 Z1158 23) 24),Z5238,(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7192,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2985⟩,⟨⟨Z328,(R Z4751 u78 78),Z328,Z328⟩,⟨(R u27 Z1383 27),Z5646,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2317 109),(R Z7380 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u109 Z659 109),(R (R Z4927 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u24 Z1627 24),Z6384,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u49 Z2524 49),Z7748,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3653⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z5046 u12 12) u76 76),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u38 Z1957 38),(R Z6917 u16 16),(R u38 Z1957 38),(R u38 Z1957 38)⟩,(R Z2731 u118 118),Z3880⟩⟩,⟨⟨⟨Z141,Z4280,Z141,Z141⟩,⟨(R u24 Z1221 24),Z5298,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u43 Z2213 43),(R Z7259 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨(R u24 Z359 24),Z4781,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1457,Z5788,Z1457,Z1457⟩,⟨(R u45 Z2335 45),(R (R Z7410 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3337⟩,⟨⟨Z750,(R (R Z4948 u12 12) u76 76),Z750,Z750⟩,⟨(R u38 Z1742 38),(R (R Z6688 u64 64) u128 128),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u49 Z2579 49),Z7797,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3712⟩,⟨⟨Z1018,(R Z5069 u78 78),Z1018,Z1018⟩,⟨Z2025,Z6995,Z2025,Z2025⟩,Z2819,Z4036⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4580,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1315,Z5383,Z1315,Z1315⟩,⟨(R u107 Z2236 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3087⟩,⟨⟨Z397,Z4859,Z397,Z397⟩,⟨(R u93 Z1518 93),Z5976,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7482 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3462⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z4984 u12 12) u76 76),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u107 Z1828 107),(R Z6768 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2648,Z7834,Z2648,Z2648⟩,Z3767⟩,⟨⟨(R u93 Z1077 93),(R Z5118 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2055,(R (R Z7059 u16 16) u94 94),Z2055,Z2055⟩,(R u24 Z2853 24),(R (R Z4082 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29777 ok29777)
