import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s31622 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 218445) (lf 3589) (lf 3589)) (node (lf 16015909) (lf 16522768597016) (lf 16015909) (lf 16015909)) (node (lf 105037) (lf 9638996088840) (lf 105037) (lf 105037)) (node (lf 17073763371208) (lf 16799269709932) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 35982468) (lf 211867) (lf 35982468) (lf 35982468)) (node (lf 64317093) (lf 17068231524392) (lf 64317093) (lf 64317093)) (node (lf 29663817) (lf 7331424369671176) (lf 29663817) (lf 29663817)) (node (lf 12955629020815408) (lf 7331016616210474) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 76435) (lf 14182432414774) (lf 76435) (lf 76435)) (node (lf 17205419664554) (lf 8458018190561338) (lf 17205419664554) (lf 17205419664554)) (node (lf 23368217) (lf 8316175015505932) (lf 23368217) (lf 23368217)) (node (lf 65393337) (lf 15969252575292) (lf 65393337) (lf 65393337))) (node (node (lf 13078081645710) (lf 17070935568468) (lf 13078081645710) (lf 13078081645710)) (node (lf 5840189336398889988) (lf 8742245438120020) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 117411) (lf 16377289169956) (lf 117411) (lf 117411)) (lf 217369))) (node (node (node (lf 99979) (lf 212315) (lf 99979) (lf 99979)) (node (lf 50160295) (lf 7049677465744414) (lf 50160295) (lf 50160295)) (node (lf 31863445133) (lf 21510518792) (lf 31863445133) (lf 31863445133)) (node (lf 121453) (lf 12116655366180) (lf 121453) (lf 121453))) (node (node (lf 7118946179815563) (lf 30089954840) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 5588619561984091158) (lf 15421642156072) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 58963) (lf 8313288797461516) (lf 58963) (lf 58963)) (node (lf 30729779) (lf 7330605104653360) (lf 30729779) (lf 30729779))) (node (node (lf 48049799) (lf 15418170064954) (lf 48049799) (lf 48049799)) (node (lf 50691771) (lf 8742241948459066) (lf 50691771) (lf 50691771)) (node (lf 38427) (lf 12116139991054) (lf 38427) (lf 38427)) (node (lf 26129804081212) (lf 8390129521055848) (lf 26129804081212) (lf 26129804081212))) (node (node (lf 60115589) (lf 27400359960) (lf 60115589) (lf 60115589)) (node (lf 20745735) (lf 28364587050) (lf 20745735) (lf 20745735)) (node (lf 27576869) (lf 15965777612842) (lf 27576869) (lf 27576869)) (lf 202023))) (node (node (node (lf 39131781) (lf 207209) (lf 39131781) (lf 39131781)) (node (lf 16380783056014) (lf 8458014432464926) (lf 16380783056014) (lf 16380783056014)) (node (lf 106063) (lf 11425702497288) (lf 106063) (lf 106063)) (node (lf 122479) (lf 8177090014781476) (lf 122479) (lf 122479))) (node (node (lf 27824823943) (lf 13770109259806) (lf 27824823943) (lf 27824823943)) (node (lf 8739122713) (lf 7472305472045110) (lf 8739122713) (lf 8739122713)) (node (lf 8599858840176788) (lf 5992632050796556) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 65399525) (lf 7331842055243824) (lf 65399525) (lf 65399525))) (node (node (lf 79499) (lf 14182435036224) (lf 79499) (lf 79499)) (node (lf 97975) (lf 8458843629594688) (lf 97975) (lf 97975)) (node (lf 25475661) (lf 13488094214158) (lf 25475661) (lf 25475661)) (lf 115393)) (node (node (lf 7663276583) (lf 13768878748696) (lf 7663276583) (lf 7663276583)) (node (lf 5911824443228325896) (lf 28364535850) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 8601235784829092) (lf 14317583900722) (lf 8601235784829092) (lf 8601235784829092)) (lf 219447))) (node (node (node (lf 39657095) (lf 211321) (lf 39657095) (lf 39657095)) (node (lf 91699) (lf 16517131430952) (lf 91699) (lf 91699)) (node (lf 13040393805) (lf 8315624722817032) (lf 13040393805) (lf 13040393805)) (node (lf 122599) (lf 15965226039334) (lf 122599) (lf 122599))) (node (node (lf 18702447680524) (lf 27700010024) (lf 18702447680524) (lf 18702447680524)) (node (lf 95803) (lf 8458842287417398) (lf 95803) (lf 95803)) (node (lf 108231) (lf 8174475453420556) (lf 108231) (lf 108231)) (node (lf 64868023) (lf 13493731358776) (lf 64868023) (lf 64868023))) (node (node (lf 29569922196) (lf 15420031537219) (lf 29569922196) (lf 29569922196)) (node (lf 50691745) (lf 8741144315871304) (lf 50691745) (lf 50691745)) (node (lf 12391577405141072) (lf 6697145205284884) (lf 12391577405141072) (lf 12391577405141072)) (lf 198921)) (node (node (lf 87595) (lf 14595394670616) (lf 87595) (lf 87595)) (node (lf 7614145052117128) (lf 16246163167282) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 15194165801) (lf 32791128124) (lf 15194165801) (lf 15194165801)) (lf 200005)))) (node (node (node (node (lf 4650039322884967428) (lf 216399) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 28604977) (lf 12803044298782) (lf 28604977) (lf 28604977)) (node (lf 14651005509) (lf 11014210853896) (lf 14651005509) (lf 14651005509)) (node (lf 29153899) (lf 11429460593700) (lf 29153899) (lf 29153899))) (node (node (lf 52499078) (lf 26220194840) (lf 52499078) (lf 52499078)) (node (lf 64320149) (lf 15420031537192) (lf 64320149) (lf 64320149)) (node (lf 32401366733) (lf 8388192490790920) (lf 32401366733) (lf 32401366733)) (node (lf 63299305) (lf 15965762910250) (lf 63299305) (lf 63299305))) (node (node (lf 109205) (lf 16517144830006) (lf 109205) (lf 109205)) (node (lf 8809174868251802) (lf 7895343110854714) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 65385173) (lf 15961736378380) (lf 65385173) (lf 65385173)) (node (lf 63091) (lf 16245742149692) (lf 63091) (lf 63091))) (node (node (lf 59081377) (lf 17074693664880) (lf 59081377) (lf 59081377)) (node (lf 27567426181) (lf 14527762571272) (lf 27567426181) (lf 27567426181)) (node (lf 118435) (lf 22322116646) (lf 118435) (lf 118435)) (lf 213279))) (node (node (node (lf 3412485) (lf 213345) (lf 3412485) (lf 3412485)) (node (lf 62750385) (lf 7894102402167838) (lf 62750385) (lf 62750385)) (node (lf 29717011085) (lf 15964429144072) (lf 29717011085) (lf 29717011085)) (node (lf 57965) (lf 8315628480913444) (lf 57965) (lf 57965))) (node (node (lf 39437) (lf 32255041560) (lf 39437) (lf 39437)) (node (lf 25684176551) (lf 17072526508072) (lf 25684176551) (lf 25684176551)) (node (lf 124627) (lf 8313701114325004) (lf 124627) (lf 124627)) (node (lf 64349875) (lf 8175442357940272) (lf 64349875) (lf 64349875))) (node (node (lf 11960332821) (lf 16518895689786) (lf 11960332821) (lf 11960332821)) (node (lf 25954184863) (lf 7895069038252096) (lf 25954184863) (lf 25954184863)) (node (lf 113355) (lf 14315163262990) (lf 113355) (lf 113355)) (lf 128703)) (node (node (lf 10351222039006754) (lf 32241635352) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 52792967) (lf 28374548560) (lf 52792967) (lf 52792967)) (node (lf 30722597) (lf 12255731147824) (lf 30722597) (lf 30722597)) (lf 199979))) (node (node (node (lf 51718789) (lf 205711) (lf 51718789) (lf 51718789)) (node (lf 17064489) (lf 7895889108576286) (lf 17064489) (lf 17064489)) (node (lf 6020685853485732878) (lf 6204150064894984) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 12885191691914318) (lf 8601226628356132) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 3938825) (lf 15414394373662) (lf 3938825) (lf 3938825)) (node (lf 16255315481) (lf 7191380249055286) (lf 16255315481) (lf 16255315481)) (node (lf 45591) (lf 7329638200133644) (lf 45591) (lf 45591)) (node (lf 126583) (lf 8317829114798128) (lf 126583) (lf 126583))) (node (node (lf 49102491) (lf 15418957792832) (lf 49102491) (lf 49102491)) (node (lf 8740698681) (lf 8742242753765440) (lf 8740698681) (lf 8740698681)) (node (lf 47693) (lf 16786641680398) (lf 47693) (lf 47693)) (lf 33349025984)) (node (node (lf 14107824679) (lf 15418152481816) (lf 14107824679) (lf 14107824679)) (node (lf 31327621831) (lf 15971283161130) (lf 31327621831) (lf 31327621831)) (node (lf 29150759) (lf 13081438616632) (lf 29150759) (lf 29150759)) (lf 210235))) (node (node (node (lf 52252295) (lf 217465) (lf 52252295) (lf 52252295)) (node (lf 10774259677545490) (lf 14043757704232) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 21274185) (lf 7330599735944200) (lf 21274185) (lf 21274185)) (node (lf 15195757161) (lf 8319477040074790) (lf 15195757161) (lf 15195757161))) (node (node (lf 13380115) (lf 32255041576) (lf 13380115) (lf 13380115)) (node (lf 8471209515) (lf 8742241411588150) (lf 8471209515) (lf 8471209515)) (node (lf 102039) (lf 12113434140684) (lf 102039) (lf 102039)) (node (lf 16271069753) (lf 16792278825016) (lf 16271069753) (lf 16271069753))) (node (node (lf 81439) (lf 17069324955720) (lf 81439) (lf 81439)) (node (lf 50684577) (lf 8458432923343948) (lf 50684577) (lf 50684577)) (node (lf 59095713) (lf 14313536387092) (lf 59095713) (lf 59095713)) (lf 213265)) (node (node (lf 61699755) (lf 14183613110296) (lf 61699755) (lf 61699755)) (node (lf 8177645701662856) (lf 28371355708) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 6489131342348980264) (lf 16793095694398) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 206151)))) (node (node (node (node (lf 83589) (lf 212309) (lf 83589) (lf 83589)) (node (lf 28592653) (lf 16513910198302) (lf 28592653) (lf 28592653)) (node (lf 5984585725245949964) (lf 7328125834763272) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 65919723) (lf 6204153822991396) (lf 65919723) (lf 65919723))) (node (node (lf 37558923) (lf 26221245464) (lf 37558923) (lf 37558923)) (node (lf 32797451412) (lf 14595931543592) (lf 32797451412) (lf 32797451412)) (node (lf 30253882057) (lf 8600947992350728) (lf 30253882057) (lf 30253882057)) (node (lf 32408720049) (lf 8316591358901290) (lf 32408720049) (lf 32408720049))) (node (node (lf 14430743) (lf 13426116558906) (lf 14430743) (lf 14430743)) (node (lf 33341) (lf 7895480549809210) (lf 33341) (lf 33341)) (node (lf 17072551995592) (lf 7331837223405580) (lf 17072551995592) (lf 17072551995592)) (node (lf 128747) (lf 16386402865212) (lf 128747) (lf 128747))) (node (node (lf 22051) (lf 14039999593496) (lf 22051) (lf 22051)) (node (lf 8036632798268098) (lf 14523468636172) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 124611) (lf 16240118650918) (lf 124611) (lf 124611)) (lf 220447))) (node (node (node (lf 9705989) (lf 220075) (lf 9705989) (lf 9705989)) (node (lf 62740135) (lf 7190827272011806) (lf 62740135) (lf 62740135)) (node (lf 31863442061) (lf 6203737748031496) (lf 31863442061) (lf 31863442061)) (node (lf 32408721101) (lf 8175440747327524) (lf 32408721101) (lf 32408721101))) (node (node (lf 73231) (lf 33337176088) (lf 73231) (lf 73231)) (node (lf 6697699689188502) (lf 7190418176373814) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 6128983214411523140) (lf 12116139466764) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 31779443) (lf 14317294483504) (lf 31779443) (lf 31779443))) (node (node (lf 9857679021583368) (lf 17068651507770) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 50691743) (lf 7473131447949376) (lf 50691743) (lf 50691743)) (node (lf 128723) (lf 11289068849166) (lf 128723) (lf 128723)) (lf 65924847)) (node (node (lf 48057991) (lf 13768341875736) (lf 48057991) (lf 48057991)) (node (lf 102985) (lf 28362962980) (lf 102985) (lf 102985)) (node (lf 61196997) (lf 13492681738288) (lf 61196997) (lf 61196997)) (lf 216365))) (node (node (node (lf 3936775) (lf 213361) (lf 3936775) (lf 3936775)) (node (lf 29655601) (lf 8742238190362654) (lf 29655601) (lf 29655601)) (node (lf 32132404879) (lf 8174474916549640) (lf 32132404879) (lf 32132404879)) (node (lf 32409243343) (lf 7330466323521574) (lf 32409243343) (lf 32409243343))) (node (node (lf 21241353) (lf 16518888349726) (lf 21241353) (lf 21241353)) (node (lf 16255308313) (lf 8458017653690422) (lf 16255308313) (lf 16255308313)) (node (lf 60999) (lf 6203875723856908) (lf 60999) (lf 60999)) (node (lf 65400563) (lf 8390122004863024) (lf 65400563) (lf 65400563))) (node (node (lf 42284685) (lf 17068653080640) (lf 42284685) (lf 42284685)) (node (lf 11263474171670576) (lf 8739769926326344) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 58043085) (lf 8600948797657102) (lf 58043085) (lf 58043085)) (lf 203659)) (node (node (lf 14105727525) (lf 14044563013656) (lf 14105727525) (lf 14105727525)) (node (lf 28104297097) (lf 14524551819312) (lf 28104297097) (lf 28104297097)) (node (lf 64868007) (lf 16379973524536) (lf 64868007) (lf 64868007)) (lf 211265))) (node (node (node (lf 19141127) (lf 201607) (lf 19141127) (lf 19141127)) (node (lf 49112723) (lf 16517668303912) (lf 49112723) (lf 49112723)) (node (lf 13040392777) (lf 8316174478635016) (lf 13040392777) (lf 13040392777)) (node (lf 15195755057) (lf 6908254392180778) (lf 15195755057) (lf 15195755057))) (node (node (lf 47003283) (lf 12806265531427) (lf 47003283) (lf 47003283)) (node (lf 25684698795) (lf 7472306008916026) (lf 25684698795) (lf 25684698795)) (node (lf 25473621) (lf 8174887770284044) (lf 25473621) (lf 25473621)) (node (lf 13237654827085880) (lf 8317830188539960) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 10069198377856014) (lf 16520106008652) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 38467) (lf 8459669873934412) (lf 38467) (lf 38467)) (node (lf 52837) (lf 12116681580580) (lf 52837) (lf 52837)) (lf 220433)) (node (node (lf 12867085) (lf 17069842143256) (lf 12867085) (lf 12867085)) (node (lf 28089931) (lf 32804497468) (lf 28089931) (lf 28089931)) (node (lf 32407670473) (lf 15970877886544) (lf 32407670473) (lf 32407670473)) (lf 214345)))) (node (node (node (node (lf 83591) (lf 210263) (lf 83591) (lf 83591)) (node (lf 46487207) (lf 7049402587835422) (lf 46487207) (lf 46487207)) (node (lf 31864494795) (lf 11291504691208) (lf 31864494795) (lf 31864494795)) (node (lf 62772939) (lf 8174478674646052) (lf 62772939) (lf 62772939))) (node (node (lf 44899979) (lf 27423184920) (lf 44899979) (lf 44899979)) (node (lf 8470687283) (lf 14596199980072) (lf 8470687283) (lf 8470687283)) (node (lf 16522794081484) (lf 6202226456402956) (lf 16522794081484) (lf 16522794081484)) (node (lf 63296177) (lf 8317828309491754) (lf 63296177) (lf 63296177))) (node (node (lf 41758355) (lf 14182433463354) (lf 41758355) (lf 41758355)) (node (lf 8740695583) (lf 8458842824288314) (lf 8740695583) (lf 8740695583)) (node (lf 42571) (lf 8319473550413836) (lf 42571) (lf 42571)) (node (lf 30726717) (lf 8599306777960516) (lf 30726717) (lf 30726717))) (node (node (lf 87715) (lf 24441802776) (lf 87715) (lf 87715)) (node (lf 8036632797480068) (lf 14522663851022) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 117349) (lf 12254925841450) (lf 117349) (lf 117349)) (lf 207141))) (node (node (node (lf 37032581) (lf 207203) (lf 37032581) (lf 37032581)) (node (lf 62738063) (lf 7191377027829790) (lf 62738063) (lf 62738063)) (node (lf 8317833031813260) (lf 8174062599686152) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 16524545476812) (lf 15964957603876) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 41754251) (lf 12803741611038) (lf 41754251) (lf 41754251)) (node (lf 8668436978551958) (lf 8738530559816758) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 32939281045) (lf 14315162738700) (lf 32939281045) (lf 32939281045)) (node (lf 30722645) (lf 16791205083184) (lf 30722645) (lf 30722645))) (node (node (lf 8140299) (lf 14044996081728) (lf 8140299) (lf 8140299)) (node (lf 50165407) (lf 7473268886903872) (lf 50165407) (lf 50165407)) (node (lf 128667) (lf 12113702576142) (lf 128667) (lf 128667)) (lf 127713)) (node (node (lf 6587436581) (lf 15417615608856) (lf 6587436581) (lf 6587436581)) (node (lf 10890807817) (lf 16246160021542) (lf 10890807817) (lf 10890807817)) (node (lf 62245541) (lf 16791216646192) (lf 62245541) (lf 62245541)) (lf 205107))) (node (node (node (lf 37556871) (lf 219505) (lf 37556871) (lf 37556871)) (node (lf 29647401) (lf 14043220831272) (lf 29647401) (lf 29647401)) (node (lf 16383207115918) (lf 6697143594672136) (lf 16383207115918) (lf 16383207115918)) (node (lf 63299279) (lf 8175441015762982) (lf 63299279) (lf 63299279))) (node (node (lf 21258765) (lf 25812566056) (lf 21258765) (lf 21258765)) (node (lf 50688695) (lf 8458292531599414) (lf 50688695) (lf 50688695)) (node (lf 111315) (lf 6204150601765900) (lf 111315) (lf 111315)) (node (lf 126707) (lf 16241715607602) (lf 126707) (lf 126707))) (node (node (lf 58016397) (lf 14595415386184) (lf 58016397) (lf 58016397)) (node (lf 21998972465200) (lf 8739907365280840) (lf 21998972465200) (lf 21998972465200)) (node (lf 48719) (lf 6204151675507732) (lf 48719) (lf 48719)) (lf 208131)) (node (node (lf 7663276553) (lf 16518473613336) (lf 7663276553) (lf 7663276553)) (node (lf 29180138121) (lf 15971284734000) (lf 29180138121) (lf 29180138121)) (node (lf 16270021223) (lf 27959271484) (lf 16270021223) (lf 16270021223)) (lf 219457))) (node (node (node (lf 19149321) (lf 215421) (lf 19149321) (lf 19149321)) (node (lf 48588453) (lf 14182002491432) (lf 48588453) (lf 48588453)) (node (lf 25469517) (lf 15961199507464) (lf 25469517) (lf 25469517)) (node (lf 15195218481) (lf 8385998030921770) (lf 15195218481) (lf 15195218481))) (node (node (lf 11415071237) (lf 13768341875747) (lf 11415071237) (lf 11415071237)) (node (lf 33738815147) (lf 7191380785926202) (lf 33738815147) (lf 33738815147)) (node (lf 25473609) (lf 7330600272815116) (lf 25473609) (lf 25473609)) (node (lf 65399529) (lf 13494536666172) (lf 65399529) (lf 65399529))) (node (node (lf 11016497343630) (lf 16520374444110) (lf 11016497343630) (lf 11016497343630)) (node (lf 100933) (lf 8459670142369870) (lf 100933) (lf 100933)) (node (lf 118501) (lf 13491071125540) (lf 118501) (lf 118501)) (lf 206101)) (node (node (lf 28595749) (lf 17070110579736) (lf 28595749) (lf 28595749)) (node (lf 53843595) (lf 11013942417416) (lf 53843595) (lf 53843595)) (node (lf 33483510473) (lf 16248977021032) (lf 33483510473) (lf 33483510473)) (lf 211277))))) (node (node (node (node (node (lf 5639) (lf 210255) (lf 5639) (lf 5639)) (node (lf 12864013) (lf 17072526508056) (lf 12864013) (lf 12864013)) (node (lf 10891859525) (lf 6694669693491208) (lf 10891859525) (lf 10891859525)) (node (lf 17074703682760) (lf 5992772710976548) (lf 17074703682760) (lf 17074703682760))) (node (node (lf 26879528068) (lf 26213891096) (lf 26879528068) (lf 26879528068)) (node (lf 64317077) (lf 14045636759592) (lf 64317077) (lf 64317077)) (node (lf 29672017) (lf 7331836686534664) (lf 29672017) (lf 29672017)) (node (lf 12955628752379952) (lf 8316179042037802) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 55913107) (lf 14594749278262) (lf 55913107) (lf 55913107)) (node (lf 17205419664538) (lf 8739493169369146) (lf 17205419664538) (lf 17205419664538)) (node (lf 31765017) (lf 13075507345420) (lf 31765017) (lf 31765017)) (node (lf 33481405113) (lf 16244131530812) (lf 33481405113) (lf 33481405113))) (node (node (lf 50676383) (lf 16522781974624) (lf 50676383) (lf 50676383)) (node (lf 5840189336935760900) (lf 8742247048732768) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120551) (lf 12116950016038) (lf 120551) (lf 120551)) (lf 218393))) (node (node (node (lf 99987) (lf 218459) (lf 99987) (lf 99987)) (node (lf 46485135) (lf 7190414955148318) (lf 46485135) (lf 46485135)) (node (lf 31864494789) (lf 13078211099656) (lf 31864494789) (lf 31864494789)) (node (lf 29678187) (lf 6908253586874404) (lf 29678187) (lf 29678187))) (node (node (lf 72205) (lf 30107549720) (lf 72205) (lf 72205)) (node (lf 5588619149531696150) (lf 16521157978152) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 42515) (lf 11015017211916) (lf 42515) (lf 42515)) (node (lf 6669628066400871474) (lf 8315767530480688) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 12528190825606) (lf 15419384053818) (lf 12528190825606) (lf 12528190825606)) (node (lf 25954186911) (lf 7191381591232576) (lf 25954186911) (lf 25954186911)) (node (lf 63003) (lf 12665895809038) (lf 63003) (lf 63003)) (node (lf 26128998774844) (lf 8601235755161704) (lf 26128998774844) (lf 26128998774844))) (node (node (lf 30644978820) (lf 27669319704) (lf 30644978820) (lf 30644978820)) (node (lf 5876288089845695494) (lf 28366159920) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 28625477) (lf 16240655521834) (lf 28625477) (lf 28625477)) (lf 204071))) (node (node (node (lf 43326085) (lf 209257) (lf 43326085) (lf 43326085)) (node (lf 16380783053966) (lf 8739489411272734) (lf 16380783053966) (lf 16380783053966)) (node (lf 14919441935) (lf 7329775102217224) (lf 14919441935) (lf 14919441935)) (node (lf 15195756111) (lf 8317827504185380) (lf 15195756111) (lf 15195756111))) (node (node (lf 54337159) (lf 14044987168798) (lf 54337159) (lf 54337159)) (node (lf 16257413687) (lf 7894517940256822) (lf 16257413687) (lf 16257413687)) (node (lf 8600133718083732) (lf 6203738284902412) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65399509) (lf 8176266991667248) (lf 65399509) (lf 65399509))) (node (node (lf 95899) (lf 14594751899712) (lf 95899) (lf 95899)) (node (lf 50163359) (lf 8740318608402496) (lf 50163359) (lf 50163359)) (node (lf 49757) (lf 14312731080718) (lf 49757) (lf 49757)) (lf 65397473)) (node (node (lf 6587436553) (lf 14043757704216) (lf 6587436553) (lf 6587436553)) (node (lf 5912387943877872648) (lf 14525355555882) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 118375) (lf 15966851354674) (lf 118375) (lf 118375)) (lf 198969))) (node (node (node (lf 43851399) (lf 213369) (lf 43851399) (lf 43851399)) (node (lf 10770410849977362) (lf 17066889341992) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 21274189) (lf 8385993467518984) (lf 21274189) (lf 21274189)) (node (lf 62770895) (lf 16240104994854) (lf 62770895) (lf 62770895))) (node (node (lf 18702447680520) (lf 28505319464) (lf 18702447680520) (lf 18702447680520)) (node (lf 8471737907) (lf 8740317266225206) (lf 8471737907) (lf 8471737907)) (node (lf 126675) (lf 8315212942824460) (lf 126675) (lf 126675)) (node (lf 127609) (lf 14318368225336) (lf 127609) (lf 127609))) (node (node (lf 29569922188) (lf 15420057501768) (lf 29569922188) (lf 29569922188)) (node (lf 25952608929) (lf 8742243827507272) (lf 25952608929) (lf 25952608929)) (node (lf 24202299619416) (lf 8315626333429780) (lf 24202299619416) (lf 24202299619416)) (lf 200969)) (node (node (lf 28079659) (lf 15420031537176) (lf 28079659) (lf 28079659)) (node (lf 8177095005538440) (lf 28368205880) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16267907625) (lf 14319194513470) (lf 16267907625) (lf 16267907625)) (lf 202053)))) (node (node (node (node (lf 69253) (lf 218447) (lf 69253) (lf 69253)) (node (lf 28598797) (lf 13215362732062) (lf 28598797) (lf 28598797)) (node (lf 14649952781) (lf 6202225919532040) (lf 14649952781) (lf 14649952781)) (node (lf 28628523) (lf 7329778860313636) (lf 28628523) (lf 28628523))) (node (node (lf 52499076) (lf 24979719704) (lf 52499076) (lf 52499076)) (node (lf 64309909) (lf 16519547359272) (lf 64309909) (lf 64309909)) (node (lf 30253883081) (lf 8599298724896776) (lf 30253883081) (lf 30253883081)) (node (lf 63299281) (lf 16240641865770) (lf 63299281) (lf 63299281))) (node (node (lf 55913093) (lf 16518894641206) (lf 55913093) (lf 55913093)) (node (lf 17070651) (lf 8458293068470330) (lf 17070651) (lf 17070651)) (node (lf 59093705) (lf 16236615333900) (lf 59093705) (lf 59093705)) (node (lf 63083) (lf 16383181627452) (lf 63083) (lf 63083))) (node (node (lf 30115185310) (lf 21216902168) (lf 30115185310) (lf 30115185310)) (node (lf 28641168005) (lf 14521858017292) (lf 28641168005) (lf 28641168005)) (node (lf 124651) (lf 13079022697510) (lf 124651) (lf 124651)) (lf 215327))) (node (node (node (lf 5509637) (lf 215393) (lf 5509637) (lf 5509637)) (node (lf 62743183) (lf 8457052359783454) (lf 62743183) (lf 62743183)) (node (lf 31864494733) (lf 16239307053064) (lf 31864494733) (lf 31864494733)) (node (lf 29678157) (lf 8385997225615396) (lf 29678157) (lf 29678157))) (node (node (lf 53811851) (lf 32263430168) (lf 53811851) (lf 53811851)) (node (lf 25684176535) (lf 17074673999912) (lf 25684176535) (lf 25684176535)) (node (lf 108179) (lf 11291505739788) (lf 108179) (lf 108179)) (node (lf 65922739) (lf 8316179847344176) (lf 65922739) (lf 65922739))) (node (node (lf 9855475836790792) (lf 17067426214947) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 50691767) (lf 8458018995867712) (lf 50691767) (lf 50691767)) (node (lf 128733) (lf 16239308625934) (lf 128733) (lf 128733)) (lf 126703)) (node (node (lf 10351220159693830) (lf 33317474328) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 60661447) (lf 31730778220) (lf 60661447) (lf 60661447)) (node (lf 26511909) (lf 12668048011312) (lf 26511909) (lf 26511909)) (lf 203051))) (node (node (node (lf 51726981) (lf 207215) (lf 51726981) (lf 51726981)) (node (lf 25129) (lf 8458839066191902) (lf 25129) (lf 25129)) (node (lf 6020685853485730830) (lf 11700580406280) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 25166254492750) (lf 11704606938150) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 12852749) (lf 15419376713758) (lf 12852749) (lf 12852749)) (node (lf 8739115545) (lf 7261748993757238) (lf 8739115545) (lf 8739115545)) (node (lf 42567) (lf 8174063136557068) (lf 42567) (lf 42567)) (node (lf 31780467) (lf 8388197859500080) (lf 31780467) (lf 31780467))) (node (node (lf 49100435) (lf 15419385626688) (lf 49100435) (lf 49100435)) (node (lf 8740698673) (lf 7262026287585352) (lf 8740698673) (lf 8740698673)) (node (lf 59095765) (lf 7331425174977550) (lf 59095765) (lf 59095765)) (lf 197891)) (node (node (lf 14103629321) (lf 16517668303896) (lf 14103629321) (lf 14103629321)) (node (lf 28104298121) (lf 16246161070122) (lf 28104298121) (lf 28104298121)) (node (lf 62771943) (lf 13493755480120) (lf 62771943) (lf 62771943)) (lf 212283))) (node (node (node (lf 6977933276680327) (lf 219513) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 49114803) (lf 14181197181992) (lf 49114803) (lf 49114803)) (node (lf 15192072783) (lf 12662653087752) (lf 15192072783) (lf 15192072783)) (node (lf 15195757137) (lf 8601226896791590) (lf 15195757137) (lf 15195757137))) (node (node (lf 39660179) (lf 32263430184) (lf 39660179) (lf 39660179)) (node (lf 5660817894048293914) (lf 7050093540704314) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 126615) (lf 6697144131543052) (lf 126615) (lf 126615)) (node (lf 13237654830239832) (lf 8316593237949496) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 10069194215795726) (lf 14183643782220) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 13288408703136) (lf 7895895282591820) (lf 13288408703136) (lf 13288408703136)) (node (lf 59093665) (lf 16237689075732) (lf 59093665) (lf 59093665)) (lf 215313)) (node (node (lf 16105366963338) (lf 14595931543576) (lf 16105366963338) (lf 16105366963338)) (node (lf 104011) (lf 28374507580) (lf 104011) (lf 104011)) (node (lf 6489412817325690920) (lf 14319999819844) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 209223)))) (node (node (node (node (lf 99973) (lf 214357) (lf 99973) (lf 99973)) (node (lf 28604941) (lf 17063668109342) (lf 28604941) (lf 28604941)) (node (lf 5984586550283113484) (lf 8313288260590600) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62248651) (lf 6485628801799204) (lf 62248651) (lf 62248651))) (node (node (lf 40704651) (lf 26222821400) (lf 40704651) (lf 40704651)) (node (lf 32795871380) (lf 15420568410152) (lf 32795871380) (lf 32795871380)) (node (lf 32401365705) (lf 11014211902476) (lf 32401365705) (lf 32401365705)) (node (lf 63298257) (lf 7331841249937450) (lf 63298257) (lf 63298257))) (node (node (lf 8138259) (lf 13768878748707) (lf 8138259) (lf 8138259)) (node (lf 97855) (lf 8458430507424826) (lf 97855) (lf 97855)) (node (lf 47691) (lf 8316999649232908) (lf 47691) (lf 47691)) (node (lf 128699) (lf 16386939738172) (lf 128699) (lf 128699))) (node (node (lf 26147) (lf 15414394371096) (lf 26147) (lf 26147)) (node (lf 7473132551373956) (lf 28356671500) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 124579) (lf 16377557605414) (lf 124579) (lf 124579)) (lf 198949))) (node (node (node (lf 9710085) (lf 221537) (lf 9710085) (lf 9710085)) (node (lf 50157199) (lf 7261196016713758) (lf 50157199) (lf 50157199)) (node (lf 31867640461) (lf 6485212726839304) (lf 31867640461) (lf 31867640461)) (node (lf 32408718029) (lf 8316178236731428) (lf 32408718029) (lf 32408718029))) (node (node (lf 8134155) (lf 12528863702046) (lf 8134155) (lf 8134155)) (node (lf 8668436978558118) (lf 7471893155181622) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 6128138514200037396) (lf 12665895284748) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 30729813) (lf 15966568216624) (lf 30729813) (lf 30729813))) (node (node (lf 9857679021582344) (lf 13769684058147) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 50165431) (lf 7895343916161088) (lf 50165431) (lf 50165431)) (node (lf 108187) (lf 8314800894396430) (lf 108187) (lf 108187)) (lf 65920703)) (node (node (lf 60649127) (lf 14043220831256) (lf 60649127) (lf 60649127)) (node (lf 14112034373) (lf 16246159497252) (lf 14112034373) (lf 14112034373)) (node (lf 61196965) (lf 14317315465264) (lf 61196965) (lf 61196965)) (lf 197939))) (node (node (node (lf 10228231) (lf 215409) (lf 10228231) (lf 10228231)) (node (lf 57905) (lf 12806265531432) (lf 57905) (lf 57905)) (node (lf 16383207118022) (lf 8315212405953544) (lf 16383207118022) (lf 16383207118022)) (node (lf 63299303) (lf 8174891259944998) (lf 63299303) (lf 63299303))) (node (node (lf 21258767) (lf 17068644167710) (lf 21258767) (lf 21258767)) (node (lf 10981929802813464) (lf 8739492632498230) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 36375) (lf 6485350702664716) (lf 36375) (lf 36375)) (node (lf 127735) (lf 8601228238968880) (lf 127735) (lf 127735))) (node (node (lf 40708749) (lf 14045667956808) (lf 40708749) (lf 40708749)) (node (lf 21998972991544) (lf 7473269960645704) (lf 21998972991544) (lf 21998972991544)) (node (lf 113365) (lf 12116141563924) (lf 113365) (lf 113365)) (lf 204035)) (node (node (lf 7661177353) (lf 14182002491416) (lf 7661177353) (lf 7661177353)) (node (lf 29178038921) (lf 28366108720) (lf 29178038921) (lf 29178038921)) (node (lf 60657319) (lf 16792290388024) (lf 60657319) (lf 60657319)) (lf 213313))) (node (node (node (lf 6558213) (lf 211325) (lf 6558213) (lf 6558213)) (node (lf 63796915) (lf 17067426214952) (lf 63796915) (lf 63796915)) (node (lf 15187876425) (lf 13074970474504) (lf 15187876425) (lf 15187876425)) (node (lf 15195742769) (lf 7330466860392490) (lf 15195742769) (lf 15195742769))) (node (node (lf 7400970914441363) (lf 12806293058614) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25684698779) (lf 7894518477127738) (lf 25684698779) (lf 25684698779)) (node (lf 23374409) (lf 8315625259687948) (lf 23374409) (lf 23374409)) (node (lf 13237654558650424) (lf 8319479455993912) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 5155429569463331854) (lf 17069861826636) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 101059) (lf 8741144852742220) (lf 101059) (lf 101059)) (node (lf 54887) (lf 12666437398564) (lf 54887) (lf 54887)) (lf 198933)) (node (node (lf 28598827) (lf 14596199980056) (lf 28598827) (lf 28598827)) (node (lf 5948486421909898250) (lf 16248990390376) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 33481412297) (lf 16245755795536) (lf 33481412297) (lf 33481412297)) (lf 216393)))) (node (node (node (node (lf 99975) (lf 214359) (lf 99975) (lf 99975)) (node (lf 50160299) (lf 8456777481874462) (lf 50160299) (lf 50160299)) (node (lf 28105348749) (lf 11703821554696) (lf 28105348749) (lf 28105348749)) (node (lf 62772907) (lf 8315216164049956) (lf 62772907) (lf 62772907))) (node (node (lf 53288587) (lf 27431573528) (lf 53288587) (lf 53288587)) (node (lf 7664854567) (lf 15420836846632) (lf 7664854567) (lf 7664854567)) (node (lf 16522794081480) (lf 9776971914252) (lf 16522794081480) (lf 16522794081480)) (node (lf 32407659185) (lf 8319477576945706) (lf 32407659185) (lf 32407659185))) (node (node (lf 48049811) (lf 14593515615267) (lf 48049811) (lf 48049811)) (node (lf 8471211551) (lf 8740317803096122) (lf 8471211551) (lf 8471211551)) (node (lf 63059) (lf 8390117173024780) (lf 63059) (lf 63059)) (node (lf 26129806186588) (lf 8319482677219408) (lf 26129806186588) (lf 26129806186588))) (node (node (lf 91811) (lf 24979722264) (lf 91811) (lf 91811)) (node (lf 101959) (lf 14522665423892) (lf 101959) (lf 101959)) (node (lf 28627557) (lf 22858987562) (lf 28627557) (lf 28627557)) (lf 208165))) (node (node (node (lf 39129733) (lf 209251) (lf 39129733) (lf 39129733)) (node (lf 13080367549582) (lf 7261745772531742) (lf 13080367549582) (lf 13080367549582)) (node (lf 8318658068976780) (lf 8314800089090056) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 32274502860) (lf 16239836559396) (lf 32274502860) (lf 32274502860))) (node (node (lf 27824823947) (lf 13425303909406) (lf 27824823947) (lf 27824823947)) (node (lf 8668436843023510) (lf 7050093003833398) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 8600134121530564) (lf 15964430192652) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 13096848487663700) (lf 6909217270168624) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 15482395) (lf 14182002491427) (lf 15482395) (lf 15482395)) (node (lf 97979) (lf 7895481355115584) (lf 97979) (lf 97979)) (node (lf 17209452237978) (lf 7330463102296078) (lf 17209452237978) (lf 17209452237978)) (lf 127681)) (node (node (lf 7661178405) (lf 16517131430936) (lf 7661178405) (lf 7661178405)) (node (lf 14112033289) (lf 14523476500522) (lf 14112033289) (lf 14112033289)) (node (lf 64342725) (lf 12668316446770) (lf 64342725) (lf 64342725)) (lf 207155))) (node (node (node (lf 39654023) (lf 210291) (lf 39654023) (lf 39654023)) (node (lf 29655601) (lf 14180660309032) (lf 29655601) (lf 29655601)) (node (lf 16383071587470) (lf 6908249828777992) (lf 16383071587470) (lf 16383071587470)) (node (lf 62772943) (lf 8316178505166886) (lf 62772943) (lf 62772943))) (node (node (lf 21258761) (lf 26222821416) (lf 21258761) (lf 21258761)) (node (lf 65368759) (lf 7473267544726582) (lf 65368759) (lf 65368759)) (node (lf 111303) (lf 6485625580573708) (lf 111303) (lf 111303)) (node (lf 64874167) (lf 8316592432643122) (lf 64874167) (lf 64874167))) (node (node (lf 58010253) (lf 14595423774792) (lf 58010253) (lf 58010253)) (node (lf 25954185889) (lf 7895894745720904) (lf 25954185889) (lf 25954185889)) (node (lf 48671) (lf 11702191019028) (lf 48671) (lf 48671)) (lf 209815)) (node (node (lf 14107828777) (lf 17068231524376) (lf 14107828777) (lf 14107828777)) (node (lf 31327621769) (lf 16246162642992) (lf 31327621769) (lf 31327621769)) (node (lf 16270021221) (lf 31180509244) (lf 16270021221) (lf 16270021221)) (lf 220481))) (node (node (node (lf 19157513) (lf 217469) (lf 19157513) (lf 19157513)) (node (lf 48588437) (lf 14594320924712) (lf 48588437) (lf 48588437)) (node (lf 29663821) (lf 16236078462984) (lf 29663821) (lf 29663821)) (node (lf 15194169905) (lf 8597104265027626) (lf 15194169905) (lf 15194169905))) (node (node (lf 18969802318852) (lf 13768365740086) (lf 18969802318852) (lf 18969802318852)) (node (lf 25145726619) (lf 7261749530628154) (lf 25145726619) (lf 25145726619)) (node (lf 31769177) (lf 12663189958668) (lf 31769177) (lf 31769177)) (node (lf 65399513) (lf 16243326221372) (lf 65399513) (lf 65399513))) (node (node (lf 13078217176214) (lf 17070130262094) (lf 13078217176214) (lf 13078217176214)) (node (lf 11428729413) (lf 8742244632813646) (lf 11428729413) (lf 11428729413)) (node (lf 120549) (lf 14315704852516) (lf 120549) (lf 120549)) (lf 211225)) (node (node (lf 16012813) (lf 15421642156056) (lf 16012813) (lf 16012813)) (node (lf 61710027) (lf 5990982246471688) (lf 61710027) (lf 61710027)) (node (lf 8742248285587656) (lf 16386415975528) (lf 8742248285587656) (lf 8742248285587656)) (lf 212301))))) (node (node (node (node (node (lf 9735) (lf 213327) (lf 9735) (lf 9735)) (node (lf 28598821) (lf 17074673999896) (lf 28598821) (lf 28598821)) (node (lf 14649955909) (lf 7327988395808776) (lf 14649955909) (lf 14649955909)) (node (lf 17074703681736) (lf 6203878945082404) (lf 17074703681736) (lf 17074703681736))) (node (node (lf 26879528068) (lf 51138584) (lf 26879528068) (lf 26879528068)) (node (lf 48581269) (lf 14183076237352) (lf 48581269) (lf 48581269)) (node (lf 28105874121) (lf 8177086256685064) (lf 28105874121) (lf 28105874121)) (node (lf 32409246441) (lf 13491852310570) (lf 32409246441) (lf 32409246441))) (node (node (lf 76421) (lf 15417633194038) (lf 76421) (lf 76421)) (node (lf 17205419660442) (lf 7262024408537146) (lf 17205419660442) (lf 17205419660442)) (node (lf 59093717) (lf 13487825778700) (lf 59093717) (lf 59093717)) (node (lf 8777846451450040) (lf 16381571008572) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 59064991) (lf 16522790363232) (lf 59064991) (lf 59064991)) (node (lf 28642218693) (lf 14522662278152) (lf 28642218693) (lf 28642218693)) (node (lf 124647) (lf 12254388970534) (lf 124647) (lf 124647)) (lf 220441))) (node (node (node (lf 6836920372497540) (lf 207763) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 62743207) (lf 7260783699850270) (lf 62743207) (lf 62743207)) (node (lf 28105345677) (lf 13490527963144) (lf 28105345677) (lf 28105345677)) (node (lf 55915) (lf 7330466055086116) (lf 55915) (lf 55915))) (node (node (lf 20191755) (lf 30089971224) (lf 20191755) (lf 20191755)) (node (lf 5588619561984085014) (lf 17070915889192) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 109267) (lf 6202638773266444) (lf 109267) (lf 109267)) (node (lf 64875251) (lf 12668021796912) (lf 64875251) (lf 64875251))) (node (node (lf 7656975881) (lf 16517668303907) (lf 7656975881) (lf 7656975881)) (node (lf 50691771) (lf 7261750335934528) (lf 50691771) (lf 50691771)) (node (lf 6237280849675981850) (lf 21512091662) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 128759)) (node (node (lf 85543) (lf 28476198936) (lf 85543) (lf 85543)) (node (lf 54366919) (lf 28368257080) (lf 54366919) (lf 54366919)) (node (lf 28625445) (lf 16378094476330) (lf 28625445) (lf 28625445)) (lf 208167))) (node (node (node (lf 51714693) (lf 197999) (lf 51714693) (lf 51714693)) (node (lf 16380781481102) (lf 7473126884546590) (lf 16380781481102) (lf 16380781481102)) (node (lf 6020685853485732934) (lf 8174200038640648) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 15195754063) (lf 8319476771639332) (lf 15195754063) (lf 15195754063))) (node (node (lf 54345359) (lf 14182426123294) (lf 54345359) (lf 54345359)) (node (lf 7664849433) (lf 8457467897872438) (lf 7664849433) (lf 7664849433)) (node (lf 45639) (lf 6485213263710220) (lf 45639) (lf 45639)) (node (lf 64342741) (lf 8317004481071152) (lf 64342741) (lf 64342741))) (node (node (lf 41760403) (lf 15418957791267) (lf 41760403) (lf 41760403)) (node (lf 97951) (lf 8459668263321664) (lf 97951) (lf 97951)) (node (lf 24422989) (lf 15962004813838) (lf 24422989) (lf 24422989)) (lf 65397441)) (node (node (lf 14105727527) (lf 14181197181976) (lf 14105727527) (lf 14105727527)) (node (lf 5912387943877871624) (lf 14526160865322) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29151847) (lf 16241729263666) (lf 29151847) (lf 29151847)) (lf 201017))) (node (node (node (lf 52240007) (lf 214393) (lf 52240007) (lf 52240007)) (node (lf 10774259678340642) (lf 13219120837672) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 13040393801) (lf 8597099701624840) (lf 13040393801) (lf 13040393801)) (node (lf 122575) (lf 8177090283216934) (lf 122575) (lf 122575))) (node (node (lf 18702447679496) (lf 30107549736) (lf 18702447679496) (lf 18702447679496)) (node (lf 8471737899) (lf 8459666921144374) (lf 8471737899) (lf 8471737899)) (node (lf 108183) (lf 6274931663331340) (lf 108183) (lf 108183)) (node (lf 16271600185) (lf 15967641958456) (lf 16271600185) (lf 16271600185))) (node (node (lf 29568346252) (lf 16519569137736) (lf 29568346252) (lf 29568346252)) (node (lf 50688689) (lf 7473270497516620) (lf 50688689) (lf 50688689)) (node (lf 24202299619408) (lf 12664263700500) (lf 24202299619408) (lf 24202299619408)) (lf 206089)) (node (node (lf 10492234942923786) (lf 16519547359256) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 8177644761352328) (lf 16242520925752) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 6489413298765219912) (lf 15968461967422) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 204101)))) (node (node (node (node (lf 71301) (lf 221519) (lf 71301) (lf 71301)) (node (lf 16009741) (lf 13765120643102) (lf 16009741) (lf 16009741)) (node (lf 5984586550283113540) (lf 9776435043336) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 29152811) (lf 8174203796737060) (lf 29152811) (lf 29152811))) (node (node (lf 11279883) (lf 25007256600) (lf 11279883) (lf 11279883)) (node (lf 24742807700) (lf 17069305270312) (lf 24742807700) (lf 24742807700)) (node (lf 32401366729) (lf 8319473013542920) (lf 32401366729) (lf 32401366729)) (node (lf 63299249) (lf 16378081343530) (lf 63299249) (lf 63299249))) (node (node (lf 77335) (lf 17068650459190) (lf 77335) (lf 77335)) (node (lf 17070651) (lf 8739768047278138) (lf 17070651) (lf 17070651)) (node (lf 65389273) (lf 16786373244940) (lf 65389273) (lf 65389273)) (node (lf 63035) (lf 16795500060732) (lf 63035) (lf 63035))) (node (node (lf 18979) (lf 12803044293656) (lf 18979) (lf 18979)) (node (lf 30791801541) (lf 14522663326732) (lf 30791801541) (lf 30791801541)) (node (lf 120515) (lf 14315973287974) (lf 120515) (lf 120515)) (lf 217375))) (node (node (node (lf 9703941) (lf 217441) (lf 9703941) (lf 9703941)) (node (lf 50157223) (lf 8738527338591262) (lf 50157223) (lf 50157223)) (node (lf 31867640517) (lf 5851894024521736) (lf 31867640517) (lf 31867640517)) (node (lf 55909) (lf 8597103459721252) (lf 55909) (lf 55909))) (node (node (lf 53811845) (lf 33317471768) (lf 53811845) (lf 53811845)) (node (lf 24878337687) (lf 6768205708162102) (lf 24878337687) (lf 24878337687)) (node (lf 109141) (lf 11428944694284) (lf 109141) (lf 109141)) (node (lf 8813030826419378) (lf 13080339183664) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 9857674860046344) (lf 17067437518906) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 50691743) (lf 8739493974675520) (lf 50691743) (lf 50691743)) (node (lf 113307) (lf 16376747580430) (lf 113307) (lf 113307)) (lf 126655)) (node (node (lf 5299825683971458054) (lf 12806265531416) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 54365831) (lf 14522669618212) (lf 54365831) (lf 54365831)) (node (lf 62247653) (lf 23664293936) (lf 62247653) (lf 62247653)) (lf 204075))) (node (node (node (lf 6907426824589445) (lf 209263) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 29647401) (lf 8740314044999710) (lf 29647401) (lf 29647401)) (node (lf 28105873039) (lf 6907837511914504) (lf 28105873039) (lf 28105873039)) (node (lf 32409245391) (lf 6486041387098150) (lf 32409245391) (lf 32409245391))) (node (node (lf 21241357) (lf 16513910195742) (lf 21241357) (lf 21241357)) (node (lf 16257413673) (lf 7472855227863094) (lf 16257413673) (lf 16257413673)) (node (lf 61011) (lf 8314800625960972) (lf 61011) (lf 61011)) (node (lf 31780455) (lf 8319478382252080) (lf 31780455) (lf 31780455))) (node (node (lf 49100427) (lf 16518487007296) (lf 49100427) (lf 49100427)) (node (lf 8740696625) (lf 7895344989902920) (lf 8740696625) (lf 8740696625)) (node (lf 59095757) (lf 8317824551395342) (lf 59095757) (lf 59095757)) (lf 199555)) (node (node (lf 7663276581) (lf 17067426214936) (lf 7663276581) (lf 7663276581)) (node (lf 31325523593) (lf 16383600024618) (lf 31325523593) (lf 31325523593)) (node (lf 61197991) (lf 15967656661048) (lf 61197991) (lf 61197991)) (lf 203071))) (node (node (node (lf 70153) (lf 221561) (lf 70153) (lf 70153)) (node (lf 48064147) (lf 14593515615272) (lf 48064147) (lf 48064147)) (node (lf 25469519) (lf 7331012052807688) (lf 25469519) (lf 25469519)) (node (lf 15195757105) (lf 6486041923969066) (lf 15195757105) (lf 15195757105))) (node (node (lf 47000211) (lf 33317474339) (lf 47000211) (lf 47000211)) (node (lf 5660817894048289818) (lf 7190831030108218) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 16934037458070) (lf 6908250365648908) (lf 16934037458070) (lf 16934037458070)) (node (lf 13237654830239800) (lf 8317005554812984) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 10069198377858070) (lf 14595960645708) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 35395) (lf 8458845240207436) (lf 35395) (lf 35395)) (node (lf 59089569) (lf 11429486808100) (lf 59089569) (lf 59089569)) (lf 216337)) (node (node (lf 12867109) (lf 15420568410136) (lf 12867109) (lf 12867109)) (node (lf 20748875) (lf 31193878588) (lf 20748875) (lf 20748875)) (node (lf 6489413298765205544) (lf 15969267273796) (lf 6489413298765205544) (lf 6489413298765205544)) (lf 211273)))) (node (node (node (node (lf 71303) (lf 217429) (lf 71303) (lf 71303)) (node (lf 10562739783616524) (lf 6556821374921758) (lf 10562739783616524) (lf 10562739783616524)) (node (lf 5984586549879670796) (lf 8594763239398408) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 62248619) (lf 11704338502692) (lf 62248619) (lf 62248619))) (node (node (lf 44898955) (lf 26886311960) (lf 44898955) (lf 44898955)) (node (lf 32797444244) (lf 16520084232232) (lf 32797444244) (lf 32797444244)) (node (lf 32405562057) (lf 5780013988191244) (lf 32405562057) (lf 32405562057)) (node (lf 63298225) (lf 8176266186360874) (lf 63298225) (lf 63298225))) (node (node (lf 8138247) (lf 13770116599866) (lf 8138247) (lf 8138247)) (node (lf 8740697655) (lf 8739905486232634) (lf 8740697655) (lf 8740697655)) (node (lf 63069) (lf 8177086793555980) (lf 63069) (lf 63069)) (node (lf 65922747) (lf 16799258171452) (lf 65922747) (lf 65922747))) (node (node (lf 84643) (lf 16513910193176) (lf 84643) (lf 84643)) (node (lf 8036082504795268) (lf 16246153205772) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 100003) (lf 16789874468902) (lf 100003) (lf 100003)) (lf 199973))) (node (node (node (lf 18098693) (lf 197987) (lf 18098693) (lf 18098693)) (node (lf 62750379) (lf 7894514719031326) (lf 62750379) (lf 62750379)) (node (lf 8318658068976836) (lf 11288263542792) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16524545476812) (lf 13491047004196) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 8134151) (lf 13424767036446) (lf 8134151) (lf 8134151)) (node (lf 8668436978558102) (lf 7894105623393334) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 6128983214411523092) (lf 21511567372) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 31779429) (lf 16241447172144) (lf 31779429) (lf 31779429))) (node (node (lf 79387) (lf 13769707917376) (lf 79387) (lf 79387)) (node (lf 25684700831) (lf 8458293873776704) (lf 25684700831) (lf 25684700831)) (node (lf 128715) (lf 11701385712654) (lf 128715) (lf 128715)) (lf 33619041470)) (node (node (lf 60640903) (lf 14180660309016) (lf 60640903) (lf 60640903)) (node (lf 9816541705) (lf 14522670142502) (lf 9816541705) (lf 9816541705)) (node (lf 64346853) (lf 15966582919216) (lf 64346853) (lf 64346853)) (lf 199987))) (node (node (node (lf 10231303) (lf 216433) (lf 10231303) (lf 10231303)) (node (lf 17064489) (lf 13218583964712) (lf 17064489) (lf 17064489)) (node (lf 14321487285390) (lf 6486037360566280) (lf 14321487285390) (lf 14321487285390)) (node (lf 63299279) (lf 8315628749348902) (lf 63299279) (lf 63299279))) (node (node (lf 12851721) (lf 26220194856) (lf 12851721) (lf 12851721)) (node (lf 10985779033828392) (lf 7473130105772086) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 60951) (lf 11426239368204) (lf 60951) (lf 60951)) (node (lf 65400551) (lf 8316180115779634) (lf 65400551) (lf 65400551))) (node (node (lf 42281613) (lf 14183076237347) (lf 42281613) (lf 42281613)) (node (lf 21998972991536) (lf 7895482428857416) (lf 21998972991536) (lf 21998972991536)) (node (lf 113357) (lf 21513664532) (lf 113357) (lf 113357)) (lf 206083)) (node (node (lf 14107824677) (lf 14594320924696) (lf 14107824677) (lf 14107824677)) (node (lf 31325522569) (lf 14526162438192) (lf 31325522569) (lf 31325522569)) (node (lf 8671741968485542) (lf 25543343164) (lf 8671741968485542) (lf 8671741968485542)) (lf 215361))) (node (node (node (lf 19141125) (lf 212349) (lf 19141125) (lf 19141125)) (node (lf 25146779283) (lf 13769684058152) (lf 25146779283) (lf 25146779283)) (node (lf 21273161) (lf 13487288907784) (lf 21273161) (lf 21273161)) (node (lf 15195230801) (lf 8174891796815914) (lf 15195230801) (lf 15195230801))) (node (node (lf 76309) (lf 13425310200886) (lf 76309) (lf 76309)) (node (lf 33738815155) (lf 8457468434743354) (lf 33738815155) (lf 33738815155)) (node (lf 31765077) (lf 8385994004389900) (lf 31765077) (lf 31765077)) (node (lf 65400565) (lf 8390123078604856) (lf 65400565) (lf 65400565))) (node (node (lf 21650812559) (lf 14596229081166) (lf 21650812559) (lf 21650812559)) (node (lf 102083) (lf 8742244364378188) (lf 102083) (lf 102083)) (node (lf 58983) (lf 22053681188) (lf 58983) (lf 58983)) (lf 199957)) (node (node (lf 16012837) (lf 15420836846616) (lf 16012837) (lf 16012837)) (node (lf 54368971) (lf 16799283079276) (lf 54368971) (lf 54368971)) (node (lf 32407669449) (lf 16383194750032) (lf 32407669449) (lf 32407669449)) (lf 218441)))) (node (node (node (node (lf 75403) (lf 218455) (lf 75403) (lf 75403)) (node (lf 46487183) (lf 8738252460682270) (lf 46487183) (lf 46487183)) (node (lf 31863445189) (lf 12116138418184) (lf 31863445189) (lf 31863445189)) (node (lf 65918635) (lf 8385584908751908) (lf 65918635) (lf 65918635))) (node (node (lf 44906123) (lf 27700010008) (lf 44906123) (lf 44906123)) (node (lf 8470687271) (lf 16520352668712) (lf 8470687271) (lf 8470687271)) (node (lf 16522794080456) (lf 6694807669316620) (lf 16522794080456) (lf 16522794080456)) (node (lf 63283889) (lf 8601227433662506) (lf 63283889) (lf 63283889))) (node (node (lf 41758343) (lf 14593536337978) (lf 41758343) (lf 41758343)) (node (lf 21861400081462) (lf 8459667458015290) (lf 21861400081462) (lf 21861400081462)) (node (lf 42523) (lf 8601223407130636) (lf 42523) (lf 42523)) (node (lf 26129806186556) (lf 8389851421921360) (lf 26129806186556) (lf 26129806186556))) (node (node (lf 84517) (lf 25786601496) (lf 84517) (lf 84517)) (node (lf 20746823) (lf 28358768660) (lf 20746823) (lf 20746823)) (node (lf 30724709) (lf 13079559568426) (lf 30724709) (lf 30724709)) (lf 197927))) (node (node (node (lf 43324037) (lf 199017) (lf 43324037) (lf 43324037)) (node (lf 16380783056038) (lf 7472852006637598) (lf 16380783056038) (lf 16380783056038)) (node (lf 8318657665534092) (lf 6203875186985992) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 31871060172) (lf 16377276037156) (lf 31871060172) (lf 31871060172))) (node (node (lf 54337163) (lf 13426109218846) (lf 54337163) (lf 54337163)) (node (lf 94777) (lf 7190830493237302) (lf 94777) (lf 94777)) (node (lf 7755433910044820) (lf 16239308101644) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65399539) (lf 8316592164207664) (lf 65399539) (lf 65399539))) (node (node (lf 81563) (lf 14182024780864) (lf 81563) (lf 81563)) (node (lf 50165407) (lf 8458431312731200) (lf 50165407) (lf 50165407)) (node (lf 113245) (lf 8315625528123406) (lf 113245) (lf 113245)) (lf 123617)) (node (node (lf 5513169417) (lf 17066889341976) (lf 5513169417) (lf 5513169417)) (node (lf 14114132489) (lf 14523744937002) (lf 14114132489) (lf 14114132489)) (node (lf 64342693) (lf 23932729394) (lf 64342693) (lf 64342693)) (lf 210231))) (node (node (node (lf 43848327) (lf 205173) (lf 43848327) (lf 43848327)) (node (lf 63275697) (lf 14592978742312) (lf 63275697) (lf 63275697)) (node (lf 107089) (lf 7330462296989704) (lf 107089) (lf 107089)) (node (lf 122603) (lf 13491315439654) (lf 122603) (lf 122603))) (node (node (lf 18698143799304) (lf 26886311976) (lf 18698143799304) (lf 18698143799304)) (node (lf 65372857) (lf 8458429970553910) (lf 65372857) (lf 65372857)) (node (lf 126681) (lf 11701117277196) (lf 126681) (lf 126681)) (node (lf 126695) (lf 8317829383233586) (lf 126695) (lf 126695))) (node (node (lf 21515282572) (lf 15420031537187) (lf 21515282572) (lf 21515282572)) (node (lf 50691769) (lf 8458844703336520) (lf 50691769) (lf 50691769)) (node (lf 115297) (lf 8315214016566292) (lf 115297) (lf 115297)) (lf 220075)) (node (node (lf 14105727497) (lf 14045636759576) (lf 14105727497) (lf 14105727497)) (node (lf 31329718921) (lf 16383601597488) (lf 31329718921) (lf 31329718921)) (node (lf 16270021193) (lf 31717382204) (lf 16270021193) (lf 16270021193)) (lf 222127))) (node (node (node (lf 9808654857) (lf 219517) (lf 9808654857) (lf 9808654857)) (node (lf 64320179) (lf 15418957791272) (lf 64320179) (lf 64320179)) (node (lf 15192072777) (lf 16373517940744) (lf 15192072777) (lf 15192072777)) (node (lf 12955629021876304) (lf 8315766725174314) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 18977855382532) (lf 13770115551286) (lf 18977855382532) (lf 18977855382532)) (node (lf 33737762475) (lf 7472855764734010) (lf 33737762475) (lf 33737762475)) (node (lf 25473561) (lf 6908800121466892) (lf 25473561) (lf 25473561)) (node (lf 65399481) (lf 16793084132412) (lf 65399481) (lf 65399481))) (node (node (lf 13078217176206) (lf 15421668114516) (lf 13078217176206) (lf 13078217176206)) (node (lf 13578312261) (lf 8459670947676244) (lf 13578312261) (lf 13578312261)) (node (lf 124645) (lf 15964972306468) (lf 124645) (lf 124645)) (lf 213273)) (node (node (lf 28604971) (lf 16521157978136) (lf 28604971) (lf 28604971)) (node (lf 54367883) (lf 6202088480577544) (lf 54367883) (lf 54367883)) (node (lf 17074703682788) (lf 16798732839016) (lf 17074703682788) (lf 17074703682788)) (lf 215373))))) (node (node (node (node (node (lf 34323) (lf 215375) (lf 34323) (lf 34323)) (node (lf 16015885) (lf 12528165343262) (lf 16015885) (lf 16015885)) (node (lf 10354461197) (lf 8313150821636104) (lf 10354461197) (lf 10354461197)) (node (lf 120427) (lf 6485353923890212) (lf 120427) (lf 120427))) (node (node (lf 26879528068) (lf 24441800216) (lf 26879528068) (lf 26879528068)) (node (lf 64320165) (lf 14595394670632) (lf 64320165) (lf 64320165)) (node (lf 30253883085) (lf 8317823746088968) (lf 30253883085) (lf 30253883085)) (node (lf 63299309) (lf 14316489177130) (lf 63299309) (lf 63299309))) (node (node (lf 55913093) (lf 15419383005238) (lf 55913093) (lf 55913093)) (node (lf 17205014647962) (lf 7473130642643002) (lf 17205014647962) (lf 17205014647962)) (node (lf 56994505) (lf 14312462645260) (lf 56994505) (lf 56994505)) (node (lf 128635) (lf 15970863194172) (lf 128635) (lf 128635))) (node (node (lf 30249665183) (lf 17072546181216) (lf 30249665183) (lf 30249665183)) (node (lf 30789702341) (lf 28355622920) (lf 30789702341) (lf 30789702341)) (node (lf 118467) (lf 12666705834022) (lf 118467) (lf 118467)) (lf 210207))) (node (node (node (lf 68101) (lf 211297) (lf 68101) (lf 68101)) (node (lf 50160271) (lf 7471889933956126) (lf 50160271) (lf 50160271)) (node (lf 31867642573) (lf 14315161690120) (lf 31867642573) (lf 31867642573)) (node (lf 29678157) (lf 8174890991509540) (lf 29678157) (lf 29678157))) (node (node (lf 20191749) (lf 30115938328) (lf 20191749) (lf 20191749)) (node (lf 24878343847) (lf 16522768597032) (lf 24878343847) (lf 24878343847)) (node (lf 108227) (lf 10189288777740) (lf 108227) (lf 108227)) (node (lf 65923827) (lf 7331017421516848) (lf 65923827) (lf 65923827))) (node (node (lf 7656974857) (lf 16517681700922) (lf 7656974857) (lf 7656974857)) (node (lf 50691767) (lf 7472856570040384) (lf 50691767) (lf 50691767)) (node (lf 113363) (lf 13078212672526) (lf 113363) (lf 113363)) (lf 128751)) (node (node (lf 10347921624810502) (lf 30089957400) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 60658375) (lf 55394364) (lf 60658375) (lf 60658375)) (node (lf 30722629) (lf 16790411339818) (lf 30722629) (lf 30722629)) (lf 197931))) (node (node (node (lf 43330181) (lf 203119) (lf 43330181) (lf 43330181)) (node (lf 90673) (lf 8458289310373918) (lf 90673) (lf 90673)) (node (lf 6020121941324106766) (lf 8314937528044552) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 25166390023270) (lf 8390120394250276) (lf 25166390023270) (lf 25166390023270))) (node (node (lf 14177456166022) (lf 14594742986782) (lf 14177456166022) (lf 14177456166022)) (node (lf 16255315497) (lf 8738942876680246) (lf 16255315497) (lf 16255315497)) (node (lf 61017) (lf 11288800413708) (lf 61017) (lf 61017)) (node (lf 17075377129684) (lf 8177091625394224) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 41760395) (lf 15418975371328) (lf 41760395) (lf 41760395)) (node (lf 98881) (lf 8741143242129472) (lf 98881) (lf 98881)) (node (lf 47701) (lf 16236883769358) (lf 47701) (lf 47701)) (lf 63292097)) (node (node (lf 7661178377) (lf 14593515615256) (lf 7661178377) (lf 7661178377)) (node (lf 27030030985) (lf 14527771484202) (lf 27030030985) (lf 27030030985)) (node (lf 27577895) (lf 24738035768) (lf 27577895) (lf 27577895)) (lf 205113))) (node (node (node (lf 43855495) (lf 215971) (lf 43855495) (lf 43855495)) (node (lf 10774259140674578) (lf 13768878748712) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 15187877449) (lf 12250336224264) (lf 15187877449) (lf 15187877449)) (node (lf 123505) (lf 8317827772620838) (lf 123505) (lf 123505))) (node (node (lf 75283) (lf 30115938344) (lf 75283) (lf 75283)) (node (lf 8202774059) (lf 8741141899952182) (lf 8202774059) (lf 8202774059)) (node (lf 126663) (lf 6486037897437196) (lf 126663) (lf 126663)) (node (lf 16271594041) (lf 16242520913976) (lf 16271594041) (lf 16271594041))) (node (node (lf 29569919116) (lf 17069316567112) (lf 29569919116) (lf 29569919116)) (node (lf 50688673) (lf 7895482965728332) (lf 50688673) (lf 50688673)) (node (lf 24202299617360) (lf 13076581087252) (lf 24202299617360) (lf 24202299617360)) (lf 211217)) (node (node (lf 49108619) (lf 17069305270296) (lf 49108619) (lf 49108619)) (node (lf 8177645701663880) (lf 16246164740152) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 6489413298765219880) (lf 16243339876414) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 206149)))) (node (node (node (node (lf 75397) (lf 211285) (lf 75397) (lf 75397)) (node (lf 28604965) (lf 15414394376222) (lf 28604965) (lf 28604965)) (node (lf 5984022775292528652) (lf 6694807132445704) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62773995) (lf 8314941286140964) (lf 62773995) (lf 62773995))) (node (node (lf 19668491) (lf 24982090776) (lf 19668491) (lf 19668491)) (node (lf 32797451428) (lf 14183613110312) (lf 32797451428) (lf 32797451428)) (node (lf 32405562063) (lf 8389841758244872) (lf 32405562063) (lf 32405562063)) (node (lf 63298281) (lf 16790399776810) (lf 63298281) (lf 63298281))) (node (node (lf 8139287) (lf 13219146793018) (lf 8139287) (lf 8139287)) (node (lf 31291) (lf 7473268081597498) (lf 31291) (lf 31291)) (node (lf 65385161) (lf 7331424906542092) (lf 65385161) (lf 65385161)) (node (lf 128755) (lf 16248963387452) (lf 128755) (lf 128755))) (node (node (lf 20003) (lf 13765120637976) (lf 20003) (lf 20003)) (node (lf 28642216581) (lf 12113440169996) (lf 28642216581) (lf 28642216581)) (node (lf 120483) (lf 15965240741926) (lf 120483) (lf 120483)) (lf 218399))) (node (node (node (lf 18092549) (lf 218465) (lf 18092549) (lf 18092549)) (node (lf 44912271) (lf 7050089782607902) (lf 44912271) (lf 44912271)) (node (lf 29715958413) (lf 5992631513925640) (lf 29715958413) (lf 29715958413)) (node (lf 55885) (lf 12666411184164) (lf 55885) (lf 55885))) (node (node (lf 27417449604) (lf 33317488152) (lf 27417449604) (lf 27417449604)) (node (lf 33200369319) (lf 7049680686969910) (lf 33200369319) (lf 33200369319)) (node (lf 15725791765) (lf 11703822603276) (lf 15725791765) (lf 15725791765)) (node (lf 125557) (lf 13492657616944) (lf 125557) (lf 125557))) (node (node (lf 9857679021583380) (lf 17067426219578) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 99007) (lf 7262025213843520) (lf 99007) (lf 99007)) (node (lf 108235) (lf 6203738553337870) (lf 108235) (lf 108235)) (lf 122559)) (node (node (lf 10351222038742022) (lf 13218583964696) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 60657287) (lf 14523474927652) (lf 60657287) (lf 60657287)) (node (lf 64344805) (lf 13080364874800) (lf 64344805) (lf 64344805)) (lf 212269))) (node (node (node (lf 69127) (lf 211313) (lf 69127) (lf 69127)) (node (lf 33329) (lf 8459663699918878) (lf 33329) (lf 33329)) (node (lf 32132931215) (lf 7330049980126216) (lf 32132931215) (lf 32132931215)) (node (lf 63299307) (lf 12116923801638) (lf 63299307) (lf 63299307))) (node (node (lf 12852745) (lf 16514593382430) (lf 12852745) (lf 12852745)) (node (lf 16257413657) (lf 7895067696074806) (lf 16257413657) (lf 16257413657)) (node (lf 42519) (lf 8596275604768780) (lf 42519) (lf 42519)) (node (lf 31780407) (lf 8389847126954032) (lf 31780407) (lf 31780407))) (node (node (lf 42284693) (lf 16518897262656) (lf 42284693) (lf 42284693)) (node (lf 8740172337) (lf 8458294947518536) (lf 8740172337) (lf 8740172337)) (node (lf 115421) (lf 8599299530203150) (lf 115421) (lf 115421)) (lf 201607)) (node (node (lf 6587435529) (lf 13769684058136) (lf 6587435529) (lf 6587435529)) (node (lf 31327621829) (lf 16795916888106) (lf 31327621829) (lf 31327621829)) (node (lf 62770855) (lf 16242534570040) (lf 62770855) (lf 62770855)) (lf 209815))) (node (node (node (lf 6558215) (lf 199555) (lf 6558215) (lf 6558215)) (node (lf 63794867) (lf 15418152481832) (lf 63794867) (lf 63794867)) (node (lf 29663823) (lf 8175436989231112) (lf 29663823) (lf 29663823)) (node (lf 15195755089) (lf 12117460672554) (lf 15195755089) (lf 15195755089))) (node (node (lf 47001235) (lf 33337176104) (lf 47001235) (lf 47001235)) (node (lf 5660817756472759322) (lf 7261199774810170) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 111193) (lf 7330462833860620) (lf 111193) (lf 111193)) (node (lf 13237654830231608) (lf 8177092699136056) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 10069198377858062) (lf 15420594372684) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 36419) (lf 8740320219015244) (lf 36419) (lf 36419)) (node (lf 15491466895520) (lf 11704364717092) (lf 15491466895520) (lf 15491466895520)) (lf 218385)) (node (node (lf 16015915) (lf 16520084232216) (lf 16015915) (lf 16015915)) (node (lf 28088907) (lf 31730751548) (lf 28088907) (lf 28088907)) (node (lf 6489413298764681256) (lf 16244145182788) (lf 6489413298764681256) (lf 6489413298764681256)) (lf 213321)))) (node (node (node (node (lf 75399) (lf 218453) (lf 75399) (lf 75399)) (node (lf 10562741395805196) (lf 6767927609027614) (lf 10562741395805196) (lf 10562741395805196)) (node (lf 5984586550283110412) (lf 7328538151626760) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 65920747) (lf 7330053738222628) (lf 65920747) (lf 65920747))) (node (node (lf 53287563) (lf 26894700568) (lf 53287563) (lf 53287563)) (node (lf 93751) (lf 17069842143272) (lf 93751) (lf 93751)) (node (lf 15421268400328) (lf 5991120222297100) (lf 15421268400328) (lf 15421268400328)) (node (lf 63296209) (lf 8177090820087850) (lf 63296209) (lf 63296209))) (node (node (lf 14433815) (lf 14044994508858) (lf 14433815) (lf 14433815)) (node (lf 8740697631) (lf 7895892866672698) (lf 8740697631) (lf 8740697631)) (node (lf 47643) (lf 8317824282959884) (lf 47643) (lf 47643)) (node (lf 65918651) (lf 8317830993846334) (lf 65918651) (lf 65918651))) (node (node (lf 85667) (lf 17063668104216) (lf 85667) (lf 85667)) (node (lf 8036632260609156) (lf 16795909023756) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 8530729332999330) (lf 12117486886954) (lf 8530729332999330) (lf 8530729332999330)) (lf 204069))) (node (node (node (lf 18106885) (lf 202083) (lf 18106885) (lf 18106885)) (node (lf 62740111) (lf 8457464676646942) (lf 62740111) (lf 62740111)) (node (lf 7754883078391948) (lf 7329637663262728) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 32274502884) (lf 14315683870756) (lf 32274502884) (lf 32274502884))) (node (node (lf 20725263) (lf 12803044296222) (lf 20725263) (lf 20725263)) (node (lf 8668024526163094) (lf 8457055581008950) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 32940337861) (lf 13490529011724) (lf 32940337861) (lf 32940337861)) (node (lf 31779413) (lf 16378886649904) (lf 31779413) (lf 31779413))) (node (node (lf 8140307) (lf 13770118172736) (lf 8140307) (lf 8140307)) (node (lf 50165431) (lf 8739768852584512) (lf 50165431) (lf 50165431)) (node (lf 104091) (lf 7330050785432590) (lf 104091) (lf 104091)) (lf 127729)) (node (node (lf 15829951136902) (lf 14592978742296) (lf 15829951136902) (lf 15829951136902)) (node (lf 14114132549) (lf 28363487270) (lf 14114132549) (lf 14114132549)) (node (lf 62245573) (lf 16241460828208) (lf 62245573) (lf 62245573)) (lf 202035))) (node (node (node (lf 18619911) (lf 218023) (lf 18619911) (lf 18619911)) (node (lf 15183667753) (lf 13768341875752) (lf 15183667753) (lf 15183667753)) (node (lf 16383207117966) (lf 12112897269768) (lf 16383207117966) (lf 16383207117966)) (node (lf 123631) (lf 12666679619622) (lf 123631) (lf 123631))) (node (node (lf 21240329) (lf 26221245480) (lf 21240329) (lf 21240329)) (node (lf 10985778093510680) (lf 7895342573983798) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 6165082517612825622) (lf 8314938064915468) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65400503) (lf 14317562918962) (lf 65400503) (lf 65400503))) (node (node (lf 58016405) (lf 14183106911304) (lf 58016405) (lf 58016405)) (node (lf 21998972989488) (lf 8458432386473032) (lf 21998972989488) (lf 21998972989488)) (node (lf 49759) (lf 16239310198804) (lf 49759) (lf 49759)) (lf 207763)) (node (node (lf 14103628297) (lf 15418957791256) (lf 14103628297) (lf 14103628297)) (node (lf 31329723081) (lf 14527773057072) (lf 31329723081) (lf 31329723081)) (node (lf 119401) (lf 26348652604) (lf 119401) (lf 119401)) (lf 217409))) (node (node (node (lf 10760713) (lf 213919) (lf 10760713) (lf 10760713)) (node (lf 8527424342803602) (lf 14044563013672) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 15192072781) (lf 14311925774344) (lf 15192072781) (lf 15192072781)) (node (lf 15195230769) (lf 8315629286219818) (lf 15195230769) (lf 15195230769))) (node (node (lf 11415071251) (lf 13426115510326) (lf 11415071251) (lf 11415071251)) (node (lf 25684694683) (lf 8738943413551162) (lf 25684694683) (lf 25684694683)) (node (lf 23374361) (lf 8597100238495756) (lf 23374361) (lf 23374361)) (node (lf 33485083321) (lf 8601229312710712) (lf 33485083321) (lf 33485083321))) (node (node (lf 25677872783) (lf 15420862808142) (lf 25677872783) (lf 25677872783)) (node (lf 104131) (lf 8740320487450702) (lf 104131) (lf 104131)) (node (lf 6381115388755739682) (lf 13078754262052) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 205077)) (node (node (lf 11291149) (lf 16520352668696) (lf 11291149) (lf 11291149)) (node (lf 61709003) (lf 5005819820644360) (lf 61709003) (lf 61709003)) (node (lf 33481411273) (lf 16795511613520) (lf 33481411273) (lf 33481411273)) (lf 206155)))) (node (node (node (node (lf 83595) (lf 210267) (lf 83595) (lf 83595)) (node (lf 62743211) (lf 6768202486936606) (lf 62743211) (lf 62743211)) (node (lf 27567950477) (lf 12665894236168) (lf 27567950477) (lf 27567950477)) (node (lf 61707947) (lf 6486041118662692) (lf 61707947) (lf 61707947))) (node (node (lf 53302923) (lf 28505319448) (lf 53302923) (lf 53302923)) (node (lf 8470160935) (lf 17070110579752) (lf 8470160935) (lf 8470160935)) (node (lf 43603) (lf 7328126371634188) (lf 43603) (lf 43603)) (node (lf 8495820645179568) (lf 12255704933424) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 48053911) (lf 14594750326842) (lf 48053911) (lf 48053911)) (node (lf 25954186935) (lf 8741142436823098) (lf 25954186935) (lf 25954186935)) (node (lf 63051) (lf 11291506264078) (lf 63051) (lf 63051)) (node (lf 26129806178364) (lf 8390126299830352) (lf 26129806178364) (lf 26129806178364))) (node (node (lf 10280713976038404) (lf 26862440472) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 27041351) (lf 28363014180) (lf 27041351) (lf 27041351)) (node (lf 27576901) (lf 14316510158890) (lf 27576901) (lf 27576901)) (lf 200999))) (node (node (node (lf 51712645) (lf 201065) (lf 51712645) (lf 51712645)) (node (lf 16378902432910) (lf 7895064474849310) (lf 16378902432910) (lf 16378902432910)) (node (lf 8318658068973708) (lf 6485350165793800) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 32274499788) (lf 16789594470436) (lf 32274499788) (lf 32274499788))) (node (node (lf 41754247) (lf 13765120640542) (lf 41754247) (lf 41754247)) (node (lf 8739122729) (lf 7261199237939254) (lf 8739122729) (lf 8739122729)) (node (lf 8600134121530516) (lf 16789063919628) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64349909) (lf 8598067143015472) (lf 64349909) (lf 64349909))) (node (node (lf 79507) (lf 14182002492992) (lf 79507) (lf 79507)) (node (lf 50163359) (lf 7895893671979072) (lf 50163359) (lf 50163359)) (node (lf 25475669) (lf 8316175283941390) (lf 25475669) (lf 25475669)) (lf 123585)) (node (node (lf 14103629349) (lf 13219120837656) (lf 14103629349) (lf 14103629349)) (node (lf 5912387943877872708) (lf 14524550246442) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 60132005) (lf 13080633310258) (lf 60132005) (lf 60132005)) (lf 214327))) (node (node (node (lf 52236935) (lf 203659) (lf 52236935) (lf 52236935)) (node (lf 63013041) (lf 15417615608872) (lf 63013041) (lf 63013041)) (node (lf 10892384841) (lf 8174887233413128) (lf 10892384841) (lf 10892384841)) (node (lf 62770895) (lf 14315952306214) (lf 62770895) (lf 62770895))) (node (node (lf 18702438766600) (lf 26894700584) (lf 18702438766600) (lf 18702438766600)) (node (lf 33336423094) (lf 7895892329801782) (lf 33336423094) (lf 33336423094)) (node (lf 111255) (lf 7330050516997132) (lf 111255) (lf 111255)) (node (lf 126647) (lf 13081412925496) (lf 126647) (lf 126647))) (node (node (lf 15139800164492) (lf 15420049113160) (lf 15139800164492) (lf 15139800164492)) (node (lf 50691761) (lf 8459669337063496) (lf 50691761) (lf 50691761)) (node (lf 12391577405141072) (lf 12114507882516) (lf 12391577405141072) (lf 12391577405141072)) (lf 222127)) (node (node (lf 14107824649) (lf 14183076237336) (lf 14107824649) (lf 14107824649)) (node (lf 8177645701663940) (lf 16795918460976) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16270021161) (lf 31985818684) (lf 16270021161) (lf 16270021161)) (lf 198981))) (node (node (node (lf 4758337233296296964) (lf 221565) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 47008405) (lf 16518473613352) (lf 47008405) (lf 47008405)) (node (lf 25469513) (lf 16785836374024) (lf 25469513) (lf 25469513)) (node (lf 12955629021863984) (lf 12667216490538) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 18977856170500) (lf 14044993460278) (lf 18977856170500) (lf 18977856170500)) (node (lf 13081846043802) (lf 7895068232945722) (lf 13081846043802) (lf 13081846043802)) (node (lf 31765065) (lf 8175437526102028) (lf 31765065) (lf 31765065)) (node (lf 33484559065) (lf 14319978842172) (lf 33484559065) (lf 33484559065))) (node (node (lf 13078217174158) (lf 16521179750484) (lf 13078217174158) (lf 13078217174158)) (node (lf 5840188786643076100) (lf 8741145926484052) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 117443) (lf 16239850215460) (lf 117443) (lf 117443)) (lf 214297)) (node (node (lf 28595725) (lf 17070915889176) (lf 28595725) (lf 28595725)) (node (lf 8247326714725514) (lf 6483563459385352) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16524007557320) (lf 16386952846444) (lf 16524007557320) (lf 16524007557320)) (lf 216397))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e889d931cc32e2e99f55003c87e61b800e7d74b8743587d34188f051cccb5a2fe40d30cc9f89003df666408c72634990631c98d21cc9916350887e61b8b527d999020c697127d3989e3d698860cb844a11187d2644982204683ca3d590be3db906e13284d214b853200398da2bb83f22e18b8a643836e6428f3a03480ce37b8e062764f5b7d3989e31c98d21cc9916350887e61b9f66640831a14f84ca3dc90923d18f5a7d8982211599123068b927e35f6304680aa7d883c97d3cc7263487326458d4221f986e7d999020c6843a10c843e6089886644853e02a8b921329f0a0d7473321f986e1cc8b322d28b42643990a3489f1a7dd47d310c844a7d3989d1ccc7321f4990d641c5c663b47d321f990661b47331cc9f7e64287d263b433f0c6833d1f4df666408c72634887e61b831a0fa989e10e8432608988602a853e0df87d27de833d7dfcd227df84bd7e3c35e00183c97d9d8ee7e39f666275f8f21f986e10d9f5f7d798b97e2c12a0f55f8704e8a757e0cc227db5f7f1b4984d3cecd222d68b9a2fe43530c68f863e390de4248f3a3cb83520d38ae2000833d7dcc0c22765f6721f83ea61b5f632b9835d31cc87e61b8c72643990710798ed31cdf66641828631c59077d9887e61b85fa7dc4c735c48c727db99066024fcf4128fcd641c87e61b841a63b4c737dd8c2a7d8887e61b831a10c843e10e988664498222e480aa34a8c722cc8b6e2d69906642806e0df833e0d59f7b41d8f257ddc87e61b9f7362783ea63b5f6f210886629d5f6b20f8a757d9c33621f986e63b841a0fa841e602989e6438e9b04a8e9960bc75201249731b6895e1c047332da887e61b804e01b8066018990660b980a1b989721cc5f6362e887e61b9f5f10098ed7d6ca0e2765f57034836d30cc09230c5f533078c6d0a5c29a0a580497d3cc1a6444e973a580117d2c2961815f472dc8c6d7d0cc3a29d5f3f3b98c797cec6e61ccc8621cc485b1b68b4e257870520ec85a20e8a7521fc87e62e832a7ce8346021980a10398ed7cec87e62e8b72643841263b4f674378f653c2c2623afcebe3c25f3729a88757c9c0ca2765f231b987317c3cb962fe50bb3f2909242e4f4f3d390de3ef50774378f393d0cb9637c8bf93a8cea23d04eb72bb8eb641d5eff31a8ee73088c2629d487f21f99160ca8ee602183462dc9efd3b9d8ee7c99f0d21fc87e0ca8b7a0d1808660298ee0fd8432627487f21f98ed131c1d2131487f3b9989e21f99162de9f2260284266438c2a34a8c6d7ccc2861815f2321f99163d4cb7a3a7c32a3a74ee721f99162de832a0fd980a3a7c0860d14c0f3d990de3e1487f6218ee6636832a21f853a64098ee303990a2d98346021980a10d9f21303cee6636853a64098ee0c78b8e0e48e326438b7234a8c6e3038c2a627844e608811a7ba8f3e3a78f5218783c97cbc6e60258b7e1ca5f2b2c58c6d7c4c6e60258b7e1cb4e9b30a83d521fd88621f982e3b998da7bd99061b68b4e01a895e7c4990a3748b8e0e49f2a3ce8e9a3ef907a1c18bce2008cce3138c766435f2b63683922e38ef30c783513abceae3bc5f276028b7234a9f257c4c32a2d9834602198ee7c49f0f7c398097c4cb660ca8346021980a63b9f127c9df1a7c8c3f66275f1f4378f4d7c6cc2a31b5f1730a8c717c4d8ee6028d227c3c426643487f0ca808e21f990e2dc83457c2cf3e3dad0e23da487f21f980a0aa984d21fc42663b487321f8a5221c5f077a982c97c0ca0e7becaa625f4fc742f8fc53b9def66419f02013808e60b84f214398d264598ee0c981d2350895e07e9efa3b95f030ca83461438b726459eff63b8e326435efb3a68f6613485ce171989e10d99017bdc32a0258b7e0d15ef330f813e0f55eef3a8906e2bb4c7f2a58a0a2b74c7731d8af631f5eeb0c880aa0d55ee74408f0d7b7d4a205b96f55a5dede5a5969e23196ad5a5c8f623796957b8c59a161859e4cc535f16385a24d75edf24088ea23496d17b6c0a62e383557b5d55635b95457b4c13e29d5ecf3548b5e3635ecb04d8a757b1c6ae7b0d0ca4338fa9302cc0a50694862ef94817afd0ae3f94c0b30294262ee9421302cbc22f194a1301cc0a2bc8c057aec94a28289d961cc38a0dc98717adc90e1fa88a90bcc27a0bc5eb37ac8cf633c9de57acdd5233a9d557abc60e7aace2e38a8b2d0a3c28e01247d32e383591f1c7d226d87c530cc6e625c8b761cc4c2f30c8c2e29d5ea709f82820125ea34148bdf43b90212f6cbde2b88bd97a7c28e0505e9b43b9051405c9da3928a753aeceba4055e971d287ea24288a97a4c9167a3c74a22c5e8b1d2891622a5e871fa88697a0cdbe3898e6a79fc46e1825e7b61e98aa0e498bd79dc262180cf0e4408ef517fc60229c85fd79cc2320a2830179bcb5e2fd5e6b0a482f5799ca061648ddd796c6327965e632ab89e229f8ac5797c27a0bd5e5b08b82d9795ca8223c881d794caae24189fa2b35e4f2a08aae23c9e4b27e8abd049c12604b8a75) (ReplayFast.packedGroup 6 0x1c1488f2ac888d25ac93e25a496324f89612b2caae2b242e72ad82e50b5cab60b542e32ad82e1225cab2225488b2ac8889224cab22244a4b4188a493f4d0623f44edf4188edd3fad0623fa4fc34388fc13bad0e23ba4f2b4388f293ffd0ae3ff4f6342b8f613b6d0ae3b649af43389ad3fdd0ce4324fd743b8fd53fbd0ee3fd4f5f43b8f5d351d1023514f9f4408fed3e4d1023e44eb33e78eb1410cf9e426503f3e790851f9d04a1f9474741287453b2d04a3b24f8f4248f8d3bbd0923bb4aef4378aed3a5d0de3a5503b4379089351d0b63514aef41a8aed40dd0722bb4a4b4118a493fbd03e2924fd74108a4926bd03626b4fd340e89ad1f9cfee1f947473f487453accfd61d140133ac80113a9cea600461632e3835b0c783592afcaae2af615f08b82db2ad82d9856c9fa2b0caae2b049772838aa225d5e673679e65796cab679661570c19fe13d5c94a3d5485b01a88591c8c6e61c8472f1b9872d356c95235641e725581e50d1c32a0d1436f0cb836d261c94a261497b2528979260c94a26047ff1bb87fd1c9c6e61c9472b1b987290f5c3320f5586f21f986d13bc33613b612b285a12982bc66a82b5f8f0c19f8d7f6cdb27f64e9b0cc8e997bcc3327bc615309ea14f08f867e0c0497f2848aa6252821225f614b0b58a42223497f361897d851c222792c9fa2ab82627ff9e493c2c9fa7988f0a419613b252a139850c072040613f2d78d8e2c28bf984ecaa6357821225f6137088854984cc74a276612f03686f21f0479b1e689d984aca9a2488add7d7d0fa400d062400505f3ee90f93bfcaae7d7905e415906243390d63bfa0f53f9d0ae2688fe61e160f728185a203e8bc683d4ac72ab8ac5849c58e3678ddd848ca0616880fa2f1a11f0988b86378611b2a6890e21a61172ad821e0b661137b086a1843c1ea7f24f0f2648f0d3f8d0ce3f8610b7ff8255841cefe4338faa1a960f783d8261840c9562764ed703d8ed583fc58e83ecd9e3784fdb0998fd9259c93e25960d783586b1819cab68194f0f2ad86ae3e88faa44090ce3c390ca0b6a0f726a8de13b5e0ce0718fe24338ed583ccd0643290ce42960ef12c9d8d83ac32a14760df147a0de1484eab004904a3aa60072ada005839c21e09760e303b8261837c08e0d1502f7af8f01401c9027634fbb418902d3b8cfba3b842674409005095c2662648255836cf7a3e860d7097a0d37fe8fa925dc94a25d4f072528f05833cbc627f80f61ce88d21e160cb419a0c73ed86b142ad0ae42a5e7b72983be79e607f08885460e582613dbcab63db50eb81f90e93d6c62e08786a63d69021830ccca7a460bf6458fa5823ce2682360bb19b82927a0a0ad820ca0682060b78168ddd82cc1ea0965ff30859ff182bc23e82ac2920c060a727489ce15a609f36fa09d828c7ea29d609f19ba09b389a0978228e69824ca6e21e608f0a19f95822ccae3a4608705682c9820c25e2e18ddd81fd0ee431456713585fe10c856315889d6159601b8068dd581eca56296860581dc93e35b896981cc61a1a9606f07aa06b0a182c1819c2da818cf5a1ab605f3348e35816cbde43158d32ab89f62a198d17c0c94a7c04f9743b8f95815c93e1bd8961814c0720574f7b4408f79813d0c63775033440903226b5fc736c8dba2cb5f5718c9f567f15f7f7df86ad7bec94a7be604b3578ddd7d5cf0e1869f553edcfba3ed5f77417861a7dd501342b9011811c0f2098604327fa03f2ee8de180ec30a807603705181c180cc63e1b55f8f09e9f8d2afc9f223e8abd80bc95229d602b2e68bfd809c8fe808c0f2003601f08f867e797601b2688785805c9a6096601303c8259803c9f223f8ac1802c9d679ac64679a5fab3e88fb244090623c3905e7ea82d9801df5e08790660b68f233ee8f213dfd0ce3df60030979fff4159ffb4338efd36acdaa3688b2d7fdca9e7f25ff308180493dbcf6e0b65f777dd86a57fbd0ee43a8e417facfa23ec91024188f0e41782da28b8ac57f9c67279a5fe31989e5d7e4df923c35fdf3888e1e2cb5fdb2548e1e3565fd72d68bfd3c7cf1e7dd86a97f4ce2619e8e697f3c94a2a8897d7f2c94a25f49771c289757f1c22e4085fc32a18aae3e8904e43986aa2b28cf23905fbf2d68c6d7eedb921a79b5d7edc94a25d5fb3418905d7ebc60209741170879021044c11200581157eac9922b15fa732e8cc22cb5fa335e8d822cb5f9f13585fd7e6ce1a1868e3d7e5c4d61815f93440904d7e3c65208f82f5643c9ee24f990d7e2c6a67dfd05e7ddd0623ec5f6707a82c137ecdfa1b55f6319a823e79a5f5f27e8ac57d5d1023e886a57d3c74a1f35e9b6218e3d645d0ee43a50232ad862e09d82d93f7d02243b8fdd409d0ce409591324f89e225a9ea2798590f25a825e641d02243b8ef9634ce3e2b198877a690e9608c4d615a571305b81c542fd0623c7506f03681c53dcd05e41890d53dbc6a63d6cf0e4408fa13d5ca0e2a989793c1caa21c289792e9c59e28182612e8cba6)) (q (ReplayFast.packedGroup 6 0xbe823a0a342cf2a99e5e08c827a26f823a0be82be25e812202280490aec2ba29682cd90ece1a38f643738d81528b3636f209882e1f7a36e1c0643327e8ac590bd03e3cd642b09ea4272aa82c1908db526d685ce6cb641f29a8869906c2920be634326f89d21f2615f8d0a15d905c9be1f0618f24193957e4df92856616729fa18d0a2c28a859641337790ea391423308c9e5d903c27a0b0640b2278931901c8c2900c7da2246083357a081861c23a86163ff27a89fe4f060b735ba0b58fecc4e3868e418fdc18a0be60b782d89618d9e3660b9502b2a286f640a5faf08b9fae857625f1cea25d8fccd9e8ec63ef0f5846e3888e698facc5e39063df8f7a3ee8fa9cde10699b18fbc3da101840266e63eb0fa83ee67463df8f79c4266183f670863df8f799821039c298f9c3da102840274563e30fa83f275a63df0f883de66363db27da3d9897c0f289763db27a8a064fd63d71eb879227663d329f89698f3c9e227b89e64f163cb3fb88258f1e00279363c3088825d8efdffe2b163bb7ec8ac18edcdde3dc8ac189bcd6e89b63b327aa3af35b8a8e89b63ab088a0818e9ceb63cd5813649981206a9a418e8c9062b2639f18c822e2ab86a58e6c2868c663971c5820e3d5639316880ee095638f35b8ddd8e2ca1e2fc87bd8e1d9163c463836458e3d3e2cfc23e2637f2038f9d8dec132012637706288b5194c65216ca0ae135856211785fd8dccc4e209636f2bb8fbd8dacc2a7d163678858895838c5a2838636302ea1418d7c6ee29d635b2de8d8d8d5e00e3dc9e618d4c0f6071634f4198ee2071634b29f8ac18d1ccaa22963437e49e618cfcd6e875633b27583018cdc656823633303c8bba87c582326f89ba18f98218cbcf72799632b03b85a2792632740d8fce1bf6323006a30d8c7c4d68c6ce26181631703ba30a16890d68c4c7d2098630f2aa81567c1630b1688bbe379627b05ba27a224630706f82d6051826a0b263030f486098bfc16e0b562fb2aa8a757e0c7ee2aa886e21a82a27e04cbf03b90e132dccbe32d8b2d1cacb6e1ca62f74398e3586dc16e86d502b258902a20b62f33868f9d3f4cfd2435628f8a382d58bbc75a0619eb58bac7f221e62e73c890d98b8dfb22b162df05b9a518b6ce2639a62d727387cd8b4c74a22962cf28f88258b2cfee645a233313a2322064da33688d598b1c08a1c962c32dd872d863e18e25a62bf1cb8b6e21d62bb0c0a2b705c817e01262b33749b9d868c9121faa1a18abcaaa7a982c18aac73a8865e872449e858a9ceea3e262a37e48ac18a7c7f23108879870c15a870629b2df9f218a5dbe26c6837e6bd62931469ece14a628f269888d4d7c8c24d7628b18d827685762872718a758a0ccca229627f2258892269a27b29082d589dc74a24c627327388b589be0b625a626b3aa8bb240d62670228729898d05e38d625f087816e096a25b7fe900d895c12205762530a0815d893ca9e0b1624b246a1c5891c92a2a78a162b7624308f867e0bd623f1ce816e88e900d641d90625a623b3f88785805c78a1e1895e8056237209a23328f8e3588bc24e25a61d32808d5e26186f21e2a1d21e0622b2698261889c07e041622336f868639a604b8129fc9887c21e886c16e42662174048f19884ca0e0848f05883c9aa377620b2eb87c9881c07e01c8871880cdb61378d5987fc3ce18261fb049815d326cb2e1fdc7f632688a587dc5fa29d61f386e8b8683e61ef01d810587aca4638d61e701c886d878cb5e79ba1df2c28d8d876ccca22b4fdf1e28fde258617b08da17986fc15686f500f3c5900e42661d786e8b8679961d3269a1cf3748261872cc4233f610f357a10d228cc2e22887fd83ec59283e61c71d288a9870c15601261bf1fc886d86ec222164826186dc73a22361b301f872586bcbba80661ab2da8c6d869c7ee29d50b709090b5868ccb222b619f29f8d6e7989ea37a88961866d04e865dee60b56193259a18f2f790522b1502b3ff90293aeceba42c618b0848d8d861c23201261833138cfd85fc9fa2b3617b13681e585dcb761ca61731fa88a5813c9ee35b8a8e25a990e2f789aa813476b36789ee24f8d6e2a39e6643090c640c8bde1da896185bca42223616b29f8d6e2b09ea225a616708c81e5852c9867cb8529851ceaa40d5fab2d88729641d90609658733fd98727ea86f2357898581fcc360f5600f35b9e657b6c2627fe9ed97facf722b35fab2ee8de57b6d0562b35e830b599137b9904e2b358733f88ff62ee877e2688de14d7c7da2225103135856143bc83229d50e3162a145437c07601f8979433c242432c0be27650b708d804942bc58a81f509b2aca1493b5c8d23b54aaf2ab9fe9424caae7ea508b29f9911421c6667a050732aba00d41acc2231b5063166935d412c38661c44c70c984c5411c3967b642df2ad82dd0d3c31e0d34acf2ab8acd133c32613344cb0c984c9134c32613443570c783550d7c31e0d743cb0c883c91bfc6da1bf47031b687011c1c6da) (ReplayFast.packedGroup 6 0x6786ad3d6c6163d6663f2a4821e43090c64359ee63fb99161f48e362e98a4628a81920b5663b09d862e81962cf6db8ada7644a2b28aa2cd8f2c7da05b82d60708a2e8f28ed198ddb5a2b69d6198ccada753460318b821e84586022e965c72a78a0a9716627281859e37861833159e8a7a487d63208826989a181847ca06847662f09d862e185a5d998ac8f60548c5620b8d06989d00242c5db743a8e3576cdc5286e9ced748c20a0ae5cfb73e9d2276d85ce77d5cfb76c9d161719cf976cc5d21729db1988dd063749d39987c6ea25389d9986c44a1108e69652d9ee2579949985dd5e711841e76266132958a720af660f0cd832e15b660b7579d722579abd981c752035609b19da099980c27e0cd84ee2c89ea5376c93e2a28fd5263cdda2638de597fccb28b462f309da2f1968c9ea968516b14a851a35484ed459d16645a804997ec67290665f72a9828697cc2120b065ef2a486f682d65eb357a5e32a7a5e1417ca9235b86f67e6905e25865e726d8add978ca0a0849fc9977c23a0758049933cbbe2ee933d7acc6f29695ddf7ac9ddd8feca928fe63ef04ca3ed838ca0683861d7281a1d58c2ca068c261f3281a1f13d0cb5e3d063e301d81018c7cc2a93361bb0f6a3e1867c9e286760fb19ba31d351ca0683e4943281a1b91f9c94235146e31b887e53acc6de3ac47471b787458ffca068ff582316c982186fcaaa86f608f19ba08d95eca0a95e5fdb1399fd9976cf1e0b7645322c88ae1d6a4512afcabe23e905a975d0aa3415f5b2529f59974dee62ad8e1a40882762678f9d228c94a2a9813729d813622865cf14a851a3548d8d966c8f220ba59a8d265cb1b98aa6971c21225e65c31f6a4c596fc61a8fe5fbb7ee86921a59b5596eddce67d881677065b774c9d920f79e1196cc9fa27b92f98eee3ba43e65af3178c524b85e472fd985a79165ab6458e35846c6e61bba119969ca0a2a59fb5279c9e627f9301968cd6e8985e3b78d9d8e3369e39965ca720b064ab4588bba44b585b92a9309412d85a965904a706839e622659f03b9e490cec33a76e841e76b45ef17b8a7540ac8ea40a52a74a988c223892ad4a9d2d623292a5966cffe416659761698be713837a729638b1b986ea8e26593284a58f2a98979962ca1225e658708f8571960c59e91762632a3a26225a657f23da18195eca9625e4e471298cfd38ece3a28a8e4533fcc5233f616b27da1697ebc6361649fad95dca2a291a00595cc72e21a656f95186d595ac6423a6656713d8605958cb5e37c8c01957c0167cec02a0574ca70228b6e7ce4c9f3298c9e2cb655b35b94f5955c4fe18165530cd833218350470c790457dedf7a0cf654f02e8101952c3320f58b1a01265470aa8529927c086927654304a83d694fc08694ecaf60d16523948833d94dcb663a765338329e6194bcd42134611709da11594acb66949c07a0d1642f90b833d948ceca3cc4d3734d84bd2e7cb9e0db651f1ed8109946cb9a0db651702e80b211f651302e836d847c21e847650f41da4f5942df7a93d6507029a4ed940c5d214c84c993fcce293ecb8a2f464f702aa4ed93cc0ba01264ef2e4835593ac0aa2e38355939c8da2419539938caca2b38a26262888d8d2c9e28d264df0d5a4db2f4a4d740f8f49934c0b2063410f287810d647d8be6478cda64664cf2dc8c79932c16e23699120b764c71ce88ca2234ca3328875622947ab1ea8b6201f872d40ac9e640a64c327c88ca2b064bf27c8acd92ed9d2710842275a5ddf7789d4e33b9ddd922cbbe2ee951161ec9f661e8acd91ad0aa416587b91a9059616d87a0e8838a0ee985961ee48a0eb837e61e648b922986192ddc5a10699ed92ce4b27449c720f69d6592ce4b20f7840270c64b371383ea73a64af92b9c72684840675964af92b99e2100999592bc41a1039c4d923c52a07684ed76eddba92399ba0fc998d923c3fe9235dbb6859c760fb9d1576bddae0fd841a70d5daf67183ea66659f376b99f21099db992ad30e2ee92c5929cbae00d80261b991d647781021f28bba46f64a301ea49f2dc8345233d30a4b188ce4bb649b3b89065925d95e0fa9955924dc6e6838406758648f1089c298a8c19606ca2a20b5648b0e59c09921c8f224193dd90fc30690f648327d8ac591fc89291eca262b05fe326f9fe1060ca822b0417706081760126477036a34191cc9fa23f80f22b39ffe86e646f023809625e63ab2a99fb5843c2860b2603f3fd9ffa8435feb27d88fa7faa03d3c1ca0e25d8f0635781ea8ea43270c78326151646b42a8cfd919e3ca41464632a9a06940bceee07e4a333c690123c58ab628c478b2818bba03c826240b878928cc16e1ce89ae28c888d917ca06097645b281a331915c2860b1610f2819e66843825d8eacd9e8ea604b2958a5a1825faf3678a068a282763c59fae3fd81ea81264531fe8049913c8b222b89d229b8301912ca0e3c1644728387cd910c082022897990fc27a0b15f430f59ef27d0428f08c82fe))) (q (q (ReplayFast.packedGroup 6 0x92288f678d670f35784fa6ee9bce6e285c64e4956a53780ee87566ab3a3868e9b088029c386c21b48c769c98aa625288029aa88022a9a14a35f8c4e9c2a73a0b28a7209f82820f58c3639a89ba36f897a13b9ef6146673b2a9894a0a8a7319c2c4a675e9d6a73ba70a172a73716894dd9ccdef204aa72f29da72b38883d59c9cc4e9c8c4a675566871ff9fc69a1671f9b59372163934d9c6cb6a2db89859c5cafa2c58c699aac2863899ed29aa86099c4c61e75a670f1a3a6c23138e8e200a70d9b5c5929b5670f2a9a14a35f8d8a0b0828209f8a720aea46231d815e0088026021a4428e5851a26e893a13b865639a8cb65a59be59c2c61e4e4670755a94be187849a75a4e8f1a38cce3a3a6c18bccab68bc67038f6a0764fd5db776d8ddd9bfc12a05766fb2a9a6737c0a6719bde0e255066f381ea0699bbcb6a36366eb1648d9e3fd8f7e799854235784c214866e71d688b59b8caa629d6683645a6819b7ca929af66db04c84859b5c5a252f66d30618049207d05228f8fee20766cf2a989859b2e6be4e366c729b82c19b0ce7e3e766bf386a6819abc27e85e66a318798d1988e62274d6683187a3e997fc5b218f8286135a07a17f851a0b2a40b04aa6818f1e0e252e601731781522095e4b90d90515aec91a97f4f9f3e796ba4ec968a8f1965603c9e4a5a082122a0965627d88e22b090567fe8fe241480f279296822a9a1d290d5e4b27d8a822388ac24159ffa3f89ea21bda0161e08dd22699e498f1cf9e5ae968a2a089f62b190522f7a3c607a821281d96818f1cf9e5ae968a27da40a5a09f02357a3c59a3c52a9a0c086057640b3e796ba35ba6925a263c72a0a68d5aedf8e8f196ba50095ca5af8a06164a40a7e395ca367a6ad902df8e5728d9e0c1827a97ba6825be56bb9afa6a290282125ae66bf9a8a40a9b066a3902a6a20c1827a0b08aa65aed3fa91c96b99a8c3067e3827a570a6832a982c1902c9f62a0a40a35b9ea1902df8e902a3564f2640b25689f62a08d6e9a063c78f1940290296fa99ec2122a98306903640b7e395ca36785929ab9f8e5728d9e1648a8a28193064c2830609e88020b082ba295a0b61bc830609e866285582320be89be27489d608e812239a804a902a6a18f1e67a9afa6c207a89f608493fa16482228f166c37e3821257066bf99ea6923579f8e7c093fa5708d5e7c08a8237188f232f9ed5977c27a79782fa048a5dd9a8c0721f062771f2a2761f1666f2a088e299b4f9f3e78dc63a466835709ea25684ddb6458bde2a489ea35b89629a08dd97a8c8e21bd9ea22b04f9f3e7932a9a8943652785b22818a922008ac64158ff67fe94221688a0683880ee26a825637781ea3578d6e5258aa685266a3527932a2a482221648a063718ac68d590565258ff62a98d4680f8a0e3024f9f3e794029a8a08e58e827636f86560878802553a0e23bd9ee60b5816205b96f29aeccca9adce6a29aa6b322b88b61d289399a8e6a250066af07a82128ec96f99a8d5ca1648d9e087a6ae9a8963a8a286363c58ff67fe8f7e3518942152839655366af07a821281396f99a8d5ca0a1864a389860a200a6a22528aa67b4a6ab0b2a6a738982862528aa629d8c3e1ff815e9108cca26ea2d99a8ca065bea33e03b954d99fca7630ba67d7b4ce267b486099a7c0f2874669b3178e399a5c61e6ee667f33287fd474c0f25454f9f47489f62a48ac641490562f79ffa3e781ea084a0764fea0e616895453e7e67e200a4862a489f62b1905216ca08e4e58f9e4fe8aa68528d5e90d4f9f2a489f62b1893e8678d6e3e7667f16c880299f8aa68528d5e9a4614b8529fc999fc21e2a489f62b190567fea67a99f66932a489f69a3cac679590513e7d052645904e2ad8a9209d8e1a3e7a6832028e35795c8f290d51d32a489f62b190567fe88f247481ea084a16a4fe95c2164a0e5474c8f22a489f62b190567fe8ff64148fee4139ee69a0857a9a38d9e8a28dde35b91d232f915245593fa7959395474d54653891d24759e559a3e68e4dd66832a489f62b190523fb904e7b9a6829a491524559376795a28a4e566932a989f62b190563fd8802087a6921649e6680f8d5e852ca0e852669327d8ac64159ffa9a3c21e9a2e0e25305e572a9894a2008286389864a8e682ca1828a76139814604a87d630f87fe79586f2261897a36289ba9a1ccb68b666832a489f62b190567fea67a4fe821e99fe0e2551667b23c8a9227d8ac6414a67735ba4376458fee2a48c5e90d66737cb89858c1c21e07a824e8c1659b257a59999bc77620b666b8399ffe90c666743a898d8b1c4a21ab5d238b19d221c966633578d6e978936d997c6a2996e0be38e65bf2a4861a96fa65782f86a97d3ca162459f4d994e0620b84f0f09d862e3c3a639993c7da05b82d6885888d992cd5e35ba5e2536663398c9b55836e0da1506647186a3fa82f86b1990c632087859e8759e6643090da7b98fb699050bf087859e3e08f7a1f490be3e88ba6990c2e2) (ReplayFast.packedGroup 6 0x1a8863e0b993ae82393722eac58618c822e2ea5fef3678586377520b4dc85867d593911a8c2e618f93ae4e4a7421a84f7f2eda2691a8e6de43f8fb61a8859a4d346a318586a2124934d152c59e3fd9ffa3df8d46799a5822e985421528d4207492097c2c62e9d350bf42f8541482c4d27c290450b9ca060b9859e7fba73e18f8dc6189862e18c956a482920e0a18e268268a9218289ba3648db236e83d21888c5e9048b2e35b95be9d5c2120f15fef7fb82e6167a73f0878ba97fbdfee0b966bf295a73d7fbc63e8239fed9a0c4921ac5fef2a4862e189859e371862236f8c5e8258e0e39090fe3ed86b212494dd7bacd6e990529335b8e3d2eaca921888ba94a2cfa62919fed3e0c21e07a82129178ef67b9a116813962d2eac6a62ea8f6d0b9c63e0b985a253e4a4b29b82c90b9c21e18f8a4a56182e657992920a1958636792964a38dc63898676826a39a18289ba2738db236e84c20f48b2e150928a3e081ea1f4a45d4a4c63e29295860b995e60a192964a38dc61898e268e6a09a18284e626e89ce36e83d22cb928a07a8212813967d4a2d5863678a922818dc60f1967e8cfa0b697b80da1bc96521f28b6616fa2910f1cd8a7be42e73678a9218f92924a2821e281827638686361878c5e9afa41243990f23578d6e35a8d627b98f7a3e48ff659f82e615285da35182122e383c67c08eb65948f4a2f19ee9292e08e18f8a925798e1a292a1169a08f119d1c1ea084a04e9d14a4b18f95e638682762a4821e2818c5e9af90e643e90f27b987d23fd82d6097826205881ea29287d61f6967633288b603c874a5944a4b400863e57982762ad8a4a24f899a9d18dde3788aa63579f0226196521bc877a2064bab3e98a463179fed1d7c75e2ea67530a08a759d3c63255a674b295a5959d1d67e18b962d9d0d3ae18b93919cfca720b25fab42d9fa99cdc59e3d6672329788b59c5cba20db5de72bf8b0e2fe5cd37229de60dd9cd19c4cafe2c38bf59c2c8b634588a9376cab609d8e1a376670703d934998acbba1bd84a698a629b025a2999bdcaf62c18bf99b5c0829bf66ab1ed8c059a5c27e13b648f923851d97fc2127c065d72a9a14b084a149959de2a769840272464632829ff685da5798dfc2a629d613f31584a605499e5816c4a68b35fab1d49f59550cc2a0f5482f7739d561009c65208c822289882d18fce8218f46b78df85a216494b918fe5fe1ad8d6e18f8c4e55093f577bc64a1b555435508bbe087a6f63c088f612ca5d51e7c79e7ea5cfb34190aa3c046b73a086b53a3ccce31d4c3327aa0751ade5fe3a3863e31381ea2a48c320a79cfa3838e1a8169dee1ada56577bca9207a8c4e73e8e1a8168e0e0a78cce200a13e9188c7677b6463823a71d84fc5061b0860530cc63e3138c32700863e333880231d605b8f6962e4e494de81da05a8c25cfb9688e364fd954243c8ff68c257cb0a18e261824c331978a923a3863e3138dc6200a5fe333a46284f85121419e2e30c81ea2ada39a9a582763869cfa9688e3603493f655090e616897c99a5d3925378bbe1689de59a3c7521f265ff0848e8d973ccca8b6601b27f8bba239a01980ccfce3cc833d543c0f203b950d18fc68e3a0a6c1159c63e159a0318dfd34a163936d776c16e22357cb77697ca8df9a01922c0b204062533139c0178bcaf62c58d8d3a3ce823a359f36ab824e61550cf2bd83d53a3d0ce1b390ce1a3a6c23138e8e20086d231d99f297fa71e9c859f34338e8e894868e9b086d22008c7631399f235b9e2e58b59f31a3a6c231390ce67c86d22008e8e31d84a676959f343386ce67c61f3187a7364e459f38948e8e433868e9b086c21b499f177add567798ce277a59f337188029188c4e67ca08e8e69ece9a3934e9b5a72167ccdc6200a462313a7229c2a1f267ca29292b8bbe5379e2f129a71167ccdc6200a4621408b7a3638e1e3528e6a1188cca158893223d99f29229e121719e2d87cc12a9bf83d60218af697350cf1a3a6c2313a2523a38a9220090ce87ca69631d9c0187ccd6e4fd954216c8bbe03ba1f256f66978f68dc6357a46284f85b213e857a1b286ba8e6a7063679db638694de9a3cbbe1269d99433c802433a69681a864a0aea04a04aa68d9a5c8023a3a2521a3a6c231390ce31d9c0235ba69658b50cf3718e8e1a3a6c2313a25220082ba9188b76433a06a192a39a81286d67b3a6fe10f80728b689ba89da715433cdc6200a4623578c4e2ada6aa12390ce4fd939223d82763868dda4288d062ef934d433c802371a462313a7166e79aae093985601c88f66f987b29b5975636f90ce040673b01ca6fd9c5c80224e88f66f966ab3138a921b5a6aa6e74b772dd808a7c864639c5a6ed894e2529186727087a2fd894ca0a0c48aa620082ba0b0a442894670f2a4882e7d78e359aac626195a48a3868e364399ee6845a28a4dc648b4e4859255a62f7386a2f28bd64631a3a6c23138e8e2008dc69aa86ce1aea46216c8c769c39f0224e8c06)) (q (ReplayFast.packedGroup 6 0x8ff880a39e8fd635b938e4fe84b63138bba34190a68238ff64e9936d3f5d0a24fe93968239376367858697b480b2a485c2417880a9b2499705b87da2a48ab609d862e38682de2658f122678fd541bcff6883480b88d861a18b827623a8a9243990fa43f9ee69748fea3ed90220b7880a1aa89a606787811e2c42e004906e1e28e7a4f2478b20084b6806878a4e0601b18ba5bd41bc42e41ba5ea428c4b623a8c4e2ee8d064298ff642c8fea42899163fb909e7b989fe2a48e3a38da01a3798a4628a81921a482dd41bc01289a880239e906d89acc5e88dce1a186862e2a48e4243fa1833eda0f312786a94e9cd9e161a04141bc78a4e54ed3320a2d910be1820048e7a4ec88f60048152129842e83c8ed24288bae3918c8241b93a686dc16e070506f7a49f4e058906d860c01239e93b24e78bba83ccc4e23d84a610b90a23415eb3231888d3d8c8ea1f6a1b51e2c28683c442f3fb8152317a43699d88223579eb24ea40131e2859e0048e260a186761828152127862231783c21ac842e3d88fad42fc59e087863242f612f127a12d7fdca0a7fd617707aa5827fe8faa18886b184bc622317a65a1ac582f1ba982d49dd9163a9c6229a6478b49d80123a98789816cfee645a2353a9ca1639ea08e3a988f62008c7631584be8164ea70878ab65a0958a2a28d6e36785927998ea643188ba99d5277004878a2a7a3962008286389894a0848fd387e82c93a9c93e281927637787363f4478b0048286200a0f2823a12e1e285925608ea655d478b84b801223da08e200828683c8a062a7878a59395763679db72a28c4e35ba26e3779db607a90c60b28fee0518a291e2c21e1e28a068cc958184bc012823a12e164a17584bc802004828683ca08e84ba26a281a176367a5ed85dce7a562612f39e968183cc2122a782ca73eca0a910a46149fcb6e2d687bd49dca0637790c64358bde1f4896284b82611e2c8f61e24ea72a2a6291e2c6f61e24023167821e85d4013004859e0878f5a0088e7a49f8ea635b963223d84b6313a64a8388bbe73e4ea71678f5a49d8c4e23d8ea612b8bbe83ca309847cc066f8527f39e859e3d6821e49f89168478d6e58c8cca12da2d229aa056559a17736786321528faa1ab611f16789163d6a642332a2d229aa05655987de55b605736f868239a527f39e859e3d6821e281927e81595fa5808d6e83060572a4859e03c8ba63be8f022f790aa8158d6e58c8c4e12d8bba34160572818b86815963149fc8f623a96013f7c0f205b873a8968ba5008c59e3d6821e281894a978a5c628282123578d8a35f86e61bc80228e58fde49f8c4e23da3163a9cea6535527f2528a0a9788d5e97186e61bc82123628d7e008a3963f78e7a49dc59e3d692765894fdf990859e3d68a920878fde31388f698f898e2eb9f4e0368ba68b28ef9008cd5e990859e08786e63d6880285da266008807e39ea11e7e9927d847d55e2e1956d49fc59e0878f5a281927e2e1a0c38c594cd49fcdbe58080f223a86820038e6a2b6a61149dc8c63178ea53f7ce7a493a13255b482b29182d5203ccb234f480723d81528dc4013087882a2018e7a00495e257a880e57788f6313815299d84a63c4a3c9203c82a20180125788e7a57a87df23d8a92054a676129a1823b48162070401339e8a920878a0609d8e1a2658fde24f8d6e3768f123b482d6058816605a8012830967a31388f6968a2f638d824e43e8fba258880e3b740133768efa4318d6e24f8a920878a0681382622638dde07b81f20368bae3668d967d3967a49d927e3138bb6004a2f61f78eb53f7c21e2a48e1a09d899659c8fde3c4900b645a6dd3f7c27608782d6058a0c1201ca92281880657895d635b80f223a86f63f78bba39e95e93f9e11e3f98f01201d00a168a55a2014edf12981c9201c1529b790e643c8ff643e8fba3b78fea3178e1a2a48a0639ea5aa24fa5a2258a2f209386f620181ca129965596ad64e5a080f2806500b087a6de43e87d2281826283880f253a482b978a5c6362900a1648829265cab6265482b1b98d5e282894a2a7882a487955a054a5aa8e58e7a84c95ea57788f6129816e90d9e8b3b481c120acc5e1bc8d5e2a4821e09d8e1a9b790e643e9ee640082d6058a64e39e815205ba70e20a88f61f59e8a59e664f31786f235781529c388f623aa26b39e9655402e5c69788d8a40249971f6816e231a64e0b589963f58f11402c6f21b98d5e2818a9e317a26a054a5aa39e95ea23da4363a990c6577900a37765ab282880285da26657590de03c88ea6028ada5fc626b317821e28182769b790e643e9ee61f490020b5826205481a2208613336f8a9e84c874a245824242d9ea61fe8a7639388a5865c1627a2500b2a789161d2a396487894a3648d9e7ae955a09090b67a987fa8b48e4e29d4ea72a4821e281816e3a989a276d8dde291a1964304ea705b87da2a4a64e2238a4696a90092e1ca0603c8bba0988b8626340af02b826e09c86a33a98eee07d42e7) (ReplayFast.packedGroup 6 0x3178b2e99b9bba5668d2649f4f6304787663d8920a1d99f0a1678f5a55a86221a98f823ea4f6361ca01a3d89359806c9f68ed904e7b980ae796a11e09a9ec72a9a5f161cc9f68ed859e452cb86419514318890bf12786b13e0c21e806411f3f7811e3e0859e281a3b64159ffa450a0e53e0d0be1678f5a1d9868e0b996123e0914a8cc4f839d18f81452ca7290950db12a98391c6cd8a1a8c71a261411f3f78766436811e27d8a868ed8f6241486a22f78c32450c1ea9d2a3313d8c9f68ed90663ed9052645904e3e48a8609d862e1868f611a8d38e2a98212965a331047c68e4e4914a450a74209d98728f693f62a38d6e7e690e643e9ee69748fba40882de9c08962089822a047806a1a858730b993da1a3a742084a44a4f186824d3811203d9845436cfde42fce268cc48fb23e98713ffc0ae4d94fdf371868e1d98e913d8ce1a17686aa3bec3e63904ed7583961e3d895f93aec4b61aa40af35b8a8e27a893e2ad8d9e161863208b9fee82da3b243086da01a9ee63de903279682e20c980ad379c62283c476739e87652e1c622127a0c51d9dec684aa5a28ff90be3ae859e3d68766379859e35b8f5a0878b86087a12a8304de784a8dc657e8bba2408fdd1d9c59e3d6821e84a960258c80f22a38d6e2e98ef63be8ebe7b982662f790da2588de61d9876e887a55a5894ebb42fa5a284a8dc684c8a8e35ba1763aea26e3b58ffe878936189bc8ba243a26e09d862e1868ffe918936989bd3824d6a2f64e24ebb42fa5a284c8a8e35ba17684a8a9a3ae8ade26d8ed609d862e1869f9a98b90e61fa88aa7b981620b74ed7371a1e24e04ebb2a38d6e85da12a22e890e3b582761868eb93b5d3824e284b605b8ed64cd61774e58276956a64184cd3fa4e38276186a55a84c611f4db8ffe4e350bf9688a9a84790be087859e0a184a285d82c142fc59e2a6a08e42fa06e81350bf5708d9e42f84c296a611f3898a9a847a656956a12a89b86226ec66572a682860b1883629da64f188974d847d3fa82382864dd82c236785869964fdf3f7a11e243961d956ccca956662f89b9bb184cd38e84c93e5878c9022ee9bee8789be1976c4b605ba62d968cc7e971821221282b984cc4b605b862e9764ebb99084b63ae862e9684ebb4e0938a27f8bba05b873a84c8eba26a8c820b5a0563c48e0e8e066434fb939605b862e7e6a3860b7613337590c24318266645888e28f8e3d1c7c71e437a64d7baca9e81a5ec739e9ec51ffc1261ff5ec784ca6567b1858616793657b1dec63d6a64299795627ba960d997c21e2a782860b081ea813a45e56a96da7fe86323eaa2c5990cf5a978a5f6357a6425585ec72a793667b18d9e97d82864f582c2996c1ea8ec665784ca656166859e4d06657823a1327b1821e2818f5a585a65a5838d6e995665b5858a069788d5e995e31653466533148e397b1d38609d862e1869ec63db8faa3fda20e3578d6e97893d5993e46e0264f1f3c782d9992dfa6815663f7e9a2d998ac9f68ed661307aa5ef2a38c3197ac9c229d65e731484a29976113844898d7eac70a912a1be7ea65cf2a39f9996fe5be5a78bc654a65bf2ef8bba54165ab19da399969c61a968ce1a9958e3d956ca9a243a5e685c646312d816e97664131c6a5a58fac8fe92f5fab8e59faa7fc63cb18c9fee7b086a58edca862b1637327da3b53c3cf0e3a4633332ba0553aecd023ae88958bdc16e27f8d9e18c822e28c82e13f7c21e3f762cb83190d989bc8de24093bd883c992883626b1288cfd41bd06e3db6237332a055865cc5e0548a2a10b61332ae82e541bcfaa264906d84bc4ae1ac601b36786321525ec718ba0717accd0e8b65e9327d85868e7466f36f866e9735e8b1bd8a8976dc7da7ac53a719d93a52a2c9ea2a289614e9c22e3678542130a3990f1c3c67f150f74e98a753ffc5867d54fd32ef8f9d3c3cd1632dcdbe19ba2d92eac4ae2ef859a3c347232db872120acd9e904463f645842f2a486228fa42e718f842e0b9478b1298d0510bc42e004882a1e28d6e39e93fa12da01a4e3a08e2eaa661202c6221aa478b20a842e0048e7a1e2a12e161880a823936a32d936d202cfd24e38cb64e247df2ef898d1e2ce7a20a842e1e28a92004880a3ff858643da08e4dd87de4db50f74e387de4e54fff84b842d3fcdec63774cb705b88c6054849e99d9e8920ae5ea32d878a8e5894a10b80122a7880239ea5c608486f220a8fd318b89964fb84b696f482b3f48a924e293961f6816e2318c4e2068ff23ff9ee609990f67ac8e3626988294e9ce267b4860a428cc3e1ff505f12d86b132de5ea1e28a16972a396252842e2a480122a7880239e880a97882120f18d7e32d8fd30a18e263f44cb7285911a4e5a13232d84b64d69e92161863208b8162994480b09d862e7e690e67b9a5d21f5a1960b7478b10b80121e2a3fe20293c22a7905e4e0828639e93ca23da08e4d88d9e1619db5417c62e1868dda3e986aa39e84b64f24fd73fba015202c8ea)))) (q (q (q (ReplayFast.packedGroup 6 0x3218a4609c826e8178d6e3588d6a18e9236884922518edeee8518f9a039894218e477f27d89062b390563fd9052645904e0999ee6445911e4e28a8605b85a60b5a2aa886a27a2919382268a05e3578d6e25d938d169c16e2a189f62418ace4158ff64149916413826626989aa08b888e2258a4228f87e2322a4ca817863a3588d6a7bb8f9903ac65e27d84da2418ace4159ffa4139ee62aa8ab609d80ea087a1160b5816216987ea33288b627387362708e6a29c86d2120a7320b281ea096819e06499d25c785c640c99ca8398dca14199ed1b8c2129a745a703a89f62418ace4139ee609d821e0b5816e4159ffa8388aba1698936044a02254245a727d89062b3904e7b9827608782d605b90567fea0e216946a33208e45169ce1a9a88d5e35b897654c40eb27d89062b3904e7b9a28a09d90563f88ff6200868e26787ea3328f061a893622ee80ea0b5816222d87361e180f64cc40eb26989aa1e1877e3758de203d80ea2d38d6e1698f8a1c146a32678cca3c187ea220827619789f62418ace41690aa4158fe23fd9052645904e7b98dc681586ce1b4a0ee0b5816222d84861cd87560cb8112301a4ce0598e0e241880227d8a861a88dd638d899a3668c42311a2f264786e206790963258d0183bcdbe24189f608689a626aa3da15ca4ce0d98dd61a8cd5e2aa89f635b86a21e1877e03d86f24d2934708489851a8caaa44b93c27f782121a8499f2aea0ee1d8893627d89062b3905a42a93462ee89f62418ace41690aa4158fe23fd904e0999ee62aa816e1cea4c68aa88961df87d626a86f2375886a21b8d5e31082aa261899e34160ef27d89062b3904e7b9a28a09d90563fd9052645826683b936a4d8816e2a18e1a0b589a626a88968178d5e35b89764db605f8178dd583bc27627d89062b3905a42a904e7b9a0ee0b5816e4d1d34612c8bbe3148d0583bc9063718aba8c389361b48c064cfa4ce83b630f26a89f62418ace4158ff68c393462ef8dd63578d6e25d93e58c3c65e36f821a8f689a609d89f62418ace41382663e482d205b888e2258a3e1b386d215c856a0d884c28c38c829d3630f063845e0068042055a30e13fa3dd9d3e74e120499f12c8ce24d28d6e37544db13688ba23688fe2679626580a7433328f05267c9f609d899e1fa8cca3c188ae4f28162087a19b866a3b5267c9f64fba75e8ed44db27d8ace4159ffa26789f62b3904e7b9a28a13690567fe8fe23fd8f923328f069d095a24dda0f6530675b22d848227389c239a8a729cc82c99d0ccca3c1865e09d87ea8158e0e1b386d29d0821e0b5816222da0a7120a75a829674333293ca9d882d605888b61cda7419d8c9a69d0e7424d461c303d87853c1c7ea242a2d1136c9f62b390567fe8f06136899f4e5821e83894e1136c65636f89f62b390563f89052645904e0999ee62aa82769d7915645493ee2a1816e0b585b2086899e269857215aa2f222583620d9935213687d6320a0ce39a93ca7f7870e9d8a1c221e67633868c42801675f09d90567fe904e7b9821e83882d605b95399d6c4c29d3c3c218785dd3c1d0563fd904e7b9a74e4e5956e803a47216496323c196019d3c2768a293769c995b99d1c0f2071647b3c69ee6404904e91e888d9d0c0f62f187859cfc8da2a08ac24139ee6099a73d80bcb2e7aaa02d9cfc7da9c3c16e8a367030b5a27a28b8266413a15991fcf1a7b99012413a47d9a6c7ea244a34599bc212843666b2aa896225a86f207a8a4b292886d13ac4ea079666329aa055642d90a720837a732665f2ee8abd996ca6e0af61ff0a5a1fe01260ff2efa0fd995dfc698f66432db9f2198bc28695465f30fc9b35974c05a968cb4a0cf6597161859e4dc655b1858eb9918d0921aa50434108f494d7c73a92f904e099935d917c2e654962e38b88fb1909c22e18c82e18f6c3360cb85754eec2e64ee63cb0e1a505124c4a2124954d8e3c6921a69b598bddff27c062bf7ee9ba989bc3360cc85fd88ce08e56a61e31ce88be1e06177031836d406cb6e2da9fb53c8d01a3c882d584ccb6e31b611f18d95bd831cb0631b60c32a189f69b08c4e23b8ac28169051825d0fa7eca62981bca6e0b160672c78c6d806c21e79d82d5801c61e3905f730329f717c2cd7e88055bf2a1a00556bca8699a53a702c8049482c9ea8e3506f2a4a2313ffe2be21b4f8318c822e8194f6316f9b913bdca8e36ccd6e7e64c3341b86a51d9c8fe072411f36f868282540af04787663d88c3236c937202ba5f64fd4db3087859e0b98db218c8f8207aa45e3bd8f7a4e94f830b9a5f6281859e81a8aaa5b58d6e188a3c936ce5f656f95ae8138aaa81b4c3336c89f68ed90526458bde3fb8a863d8811e97d8f824db8c3207aa06a2aa8ffe3f7c8f28654f831889e9136ccf620478fde27da3b64159ffa167a0e607a82ba051a06a2aa8e260a1a55297d821e0988ff64148fee17087661a38dc682686763e089ba2738d9236c8dba1828dde37883d235b920656a8622) (ReplayFast.packedGroup 6 0x4dba0fe4d240df27da3b64158ff603a868e2ae81660379e660b6a6c282395b10b6c0ea389864a1b381660a1860a8e6a55213982da2528aa69758a767b48d8a1bb8c3e9a142db03aa08e27d80de8ed90563fd9e667fe821e83894ba2a189f68ed90522f7a07624f80de4158ff63f88906266821e4198ee2645904e03a864a2ad82da8b68d923778dd640c824e2ec8c46338a05e0718e1605ac16e05a8c961d190950b6c90627da3b641690aa1a840df05989f68ed90567fe821e838868e2ae86de03a864a8e684c20378d5e05989f68ed90567fe821e838a08e0b68aa6975821215e9f0223e94ad037cd6e08789f68ed90567fe8ff64138f7a7b98ab691c8d9e1648d46250854656b90462ec80de0398f3e3d28eea07e894609b90320b5816e3ac42db35b89f68ed90567fe821e8f1416708789f68ed90563fd904e0999ee603a8286389864a8e68aaa0b6816618e9e6633e95c22528a761fa95ba236a2aa5688976141a44933ecaaa0a18e26192a39a95484e633e85a7252832629d8d8a1bb85a533ec9f68ed90563fd8fe2241899a799821e414991641382667b98a86192959a33ea2da3c18d9256d816e89e82d6291a05d33ecc822678cca56d463b03a8e261b4816627da3b64159ffa087a0e2357863a0c9954518ec64a24189f68ed905a42a82863118c828b689ba27589c627386ce2aa901631484a63418bae3749dea20c9d4d059c2da2aa89f68ed90567fe821e8388ff64148bde2a180ea0a18e26192860a0f085c21a38d6e81da00e86781ea07b86da0b2814653089f68ed905a42a90663b890567fe90526458f5e2a1890631484a6341842a38d81c22ec8bb60c68e1695d8e1205a816618e4c4727da3b641690aa2418e45267c8da89e480705ba27d1b8caa699b45a71fba6550c9caaa0a1894a99b82127da89850b6e08e03a414f1409e19052c5b21fa8e1a33288b61b4a0a503ac0ea169814a05389f69218ace4139ee68a2865e2ae87d64148a862018aba27da4862b390524139ee62a182da26a991638687d68a290663b882760b786260c9899e3768c4e38d8d5e1b8936e084a5d67c0857a7fa93611b8c6e29b2499f44d91324d98cca815817a061822a2958a72012820a4d082ca12ca0350b6c7d68a282760b682d6189880705883251f5c68e9b093dd0c9d91638683264d98cca3768c4e9ad936e38d89ba84e414f08780ea1a389f62aea3b64159ffa838814e1b7e6c254a414f052827608789f68ed904e7b982d605890567fea0e22a19052645905a42a8fee56f86361898e1a16980ea2ae89060538e3631394b20c9cdbe9ae414f058a0e23578d6e0538c4e0c98c829ad89ce22d8a521f58a6e2098146064a0b20b24327313a57e33e819e873422b080a6ad053d4b21b89521052c5a622080ea2ae86de0c989f62418ace41690aa4158ff641499164e18a8244791161a38aba31388068308e36052814e2918e16384822a8a88d0695f8bb22ed9eee4238c9508ac9aa08a82263df8dd5201c9f63578d6e4e38aa6084a5d67c0857a23e93810c9caba03a83261b7c68e1b7432708789f68ed90567fea0e24148906201832690d94d10c9c90608789f68ed90567fea0e23fd90523fb904e3de8a8635b8d6235a899e91c8d9e35185922508bb20c980e606494d231388221b6a36d267cd6e35794a616ca5d6536480708789f68ed90567fea0e24148fee4139ee62a182d65348a4220145a703a868e27d8aba1698276267a6c25b493de236816e0879e81267c9f62418ace4139ee68a290567fe8ff6414991609982762a18e1a2678c4638d8c4e4f4816e0b589a626aa05e2254c4727d8d5e35b8c469cf93d61b89365311d36a1b893e5267d91609d821e83882d605ba6de54746e316ca5d5169c68e2ae85a61b7e6c258545a727d89062b390526458fee41382667b9868e2a186de445911e4e1938a313a73e1f685a6886a27a291827209b88261d0873e3218e360538d6235aa1451b7ca8627d89062b390567fe8fe23fd9052645904e09986de1b8899a57c95f6313a1ea9cf46e3087a0e235b8ed62a986e11b7c9f62418ace4159ffa2a18ff6414991641382667b9868e1b7816e582a4363578d6e26746df08782d629186de38d8c4e582a21e89e89a281746df08782d609b82720b88d5e35b8d6235a899e887a27a1b787421cf8c8618ea5fe48d499f97f961d266c0f286b47e31fa890a3c18876320a1c91dfc9a622544db8c1825903ac9f613689062b3905a42a80ea1df8cca3c187e24e08bba1e2cc521e247e327d84da2418ace4159ffa087a0e203a877e3328f061fa865e2aa87e205888b627389c239a8a721b484829cc82ca07a825a03c94cd1f8ca8627d89062b3821e41499164139ee60b58a4626689f62418ace08790567fea0e23f88aaa35b86e353386e2536477f1a3877e27d89062b390567fe821e838868e4139ee609990526458ff62a187e2535499b3148e351f8c21e05ba21e8aaa27a0b582e21b789a21d0873e)) (q (ReplayFast.packedGroup 6 0x5bdcbee2f99fdd58dc2667b98805587c4aa8d44a3f28f8aba0b48e760c548973c6a47e404898a22548932b28ace289889157cc8da56bd4d641395ad4fcceb22b24a3f2a1814a44c93f223680524e68aba0b4831639f8aca28f9409052caba0b4831639d8149547d912845525f0a1a6013d0cd123d05257164a03d41cc6ea9294eab281a3151dac2221da4a332348a3135cc9ea8cf44db234a2a909cc9ee641426f84c886d052c9fa087826e09d814a09c9e96058a19909cc26e09d821e0b48aba0c5913239f96f641390527b999160b58e127b7414b09b827608782d22ae831644c8e7e13693d24139ee68a282d6058816e0528271136c90623f96c5052d3d241390523e499163848e7e1b0814a57442732ae89365ac8eaa647426f01491322a190720b48aba0c58e7e5c0964209ba74258a426f41382667b989061d88a86497925627e821e2aa816e887951e1df82d6136874209c826e0398e9641ea21235c963541cc9fa08782d22ae8316014913258195f223f9072426905658a9ffa58781ea1fa8aaa1b086d21368162332a75977ade6229f8a3d753ceb22b358cb38c98c967bd382672c0f64cd598f03b94cd647c0f25c7c11200356f727e9e522b388da5bd57034e69e525904edf3868edd587d39a57c821e27e825957cd60603c939956bc16e23695ae2b38a2e289898a0b7a216776489326488913c8ca2e2b2489305b8f2222455c736993fd56ecda656dccca4ff40eb05b88da56b8aca189904e39a9ee60998c8203a536f32a936d56bc8da2b294d641355a334b8d1e21c4aaf2ab8de554fccc622d509b236816e27c90721ce904e91e826642655338008acd4ffc6768b651db235a2692f0ca468e08fa52afcbc22af515f105998d456dffe0964f071b386d270f4ebb1bb86e621e4eab24196f5359d93e06a9a75267c0f254649671888eb9251dfb28ed47e327e85828e747d77a584563c143271faa6e5014c2d22ae831644c87d68238e764de822e457915a1928e260a18aaa39f8326267940a4ff84a6416890642a8e460148c824fc8e6a1faa2851f5c9fa08782d22ae8316823828639d8aaa44c8e7e0c9a3b641490564168bde7fe90aa2a187d60b281ea839825a25195322598eaa1b6858a476890612980f2014951a1f8953d1f5ca8605182d22ae831627ea3b64198ee24159ffa087a08e0a18e7644c95323aa89fa087890612987d63598cbe07080f254f81627a595193aad0663b890567fe89fa53189063aa5533574955640dc0ee40d4947571970255283c72418cbd0c9c286389864a18283d28e684e69548aaa42582120f1832636289453b7cc523904eab03b8d672aa825a07a8ede0b2499f4f48906502405327890663b890522f7904e0999ee605b899e4268c8a32187d607182d61d08146014827209ba10e3aa81ea359a3d140dc58a0984edf0518edd35cd05a42a90526458e461298c523418e362e28d722f54d673598d7240d44db08790663b890567fe904e7b984da098551f05b88da4139ee6087951e28b82d5547c9fa08790663b890567fe904e7b980ee136a59d535c2667b9816e0b882de269a16d52bc21e0b853e727ea3b54f4ca862b2536f1fa891297aa1714dacdbe1a0a3da992536742488f94d2c49e4455237021a2550f1c9ba97283c544cc2d22ae80de0c5442f383842d447cc8233f417b3578179445c58618c86ad3f7cfee6458fdd443cc5e20941431fc8141425c94e8d7506f087859e98e4f9b419859a2e147df16687dd3e2e35a1464f7f23696493d7c8fe24196553bade2a74783e675c4ed7129a65d3acd0526458e132a18a35376cd6e99a4dcb2418acd340c21e9604cfb1679359328ce1a325ca868ed8c476218e412edceee3f24bb32a1a3b628fd0526458a373868c528014947954a63d23ec61683c47d7236a1b51dfc8da05b87470999ee62918a3e8a3471f1fa89123289e863198c6280b40df39f80dd1b7c8fe03c9ed918ec15a1c745a7912897607aa08110ac85621088a505ec6f241b416b05ea6d1059caaa29b82a221e40eb1df899d037c0ea3898aba03781661f589f68ed90563fda08e4dd816a84993510b6cbd21bf8fc241f416b3578d6e0c993f9059c0de03a8286389864a182a08e05982da05a894a2a9a66e7b4a6a505ac9f68ed90563fd90526458bde4138a861928c46320a2da3648dd68178bba2ec8bb62918e16384842a28d936e08b816910aca8627d893e81da19e1b6806a05a822608b81f6443831b3ab903505adee62ad903205a82d50b6c64a8e684e68238286389a5522aa85a624189f68ed905a42a90563fd9052645904e7b98a860a18e26192860a0f082da4db822e3678dd62ee93c23148e4638d8c822918f060b5816e4f942db2aa890627da3b641690aa41499162f78f5e2a1a07686781ea1b6806a0b2814631484a638d8d0610a8e163848bbe2ec8bb60c6a3a60cf416703aa08e03789f68ed90563fd8d5e35b82da05986ce97542db35b8d5e8238e260c98167) (ReplayFast.packedGroup 6 0x6d3e4ca6b78c426578f526d38e326cd4bb7216806a2578bb5937c0b6040621b0df8b8e02aa4dd07dc1d294b400b00281f5657e21a65a995e0fe9979933dade6bf83fa6ba621f887a4cb107a5f1749cb8e74964bb92e9ade1069b3592ec3f60fb9ae9929d0764116487093881625793d5920e44e886a47f34a8c7591edb420fd9bb58acdc028ac9bf1886e21a6d183f66ee621b109a219913deee8fde3f6913840e0f89b35913d96a0f7995d8fddeee6cb99620fd9b598f0cb1631e5eef8fda44e8f083de7bb4bb72ed81fd919c762041644f8fd9b2e6b784026cd63f7927a32f8cba3f66d183de6ee63f710483e66cd632f6cb9b6e0fe9b593f9c21e281859e2ee890203c8fe6811454b36785491e1c78681149837bd898187dc9aa48252570889255874dbe66f88cd26fa618386189d9820c2761868f1d805c15231788217fac7da8055f8b16199115efd7a638c97bd7bac63218d95e979de32e92055cb35ba165570c5f687d558b041800d55bc4aa071424b87481ea095825a3748249530c2261334acb7fa8ac950dca4e276476703c87654ddc2127be4fdf16791410afc2be5304a2b79f9f010b3cfde41442bf28a958a1888a2a56284aa0af956e0b395ca4dd859603b86b23ea9ffa09581ea79d95c227b82627ba821e0c2943579dca2a56284aa4dd859612f897e16f9d490b3ca2a56284aa0b390663ed86b216593750b3e3b627e93750afca2a562861a0af82ce18b94360c293765728a8627e8ac64198fb653095d3165a6810b3c2be28a958a18682ce0c295ca4dd8a8627e92172b1a18241942cf0b39435484c21e1659e750b3d37609d8a2a562861a087849e3c742bf0af95d20b38e7257242cf0af95d225f95c22a38a2a56289e22b190663ed93760b3859653042bf4dd8a2a562859e0af95c235ba5ce43f8fb60b3ca2a45095890afca2a562859e02b9436186921248582120b386260af95ca7e2a6290afc27a2a982120af82ce2528a0a9718c7e910884a394a1f956cc27656f4a2b28a8e825724a2b0c394364dd821e27ea3b64159ffa39da68a574430f4859212196a08257093760c395ca0c19e5e27e8a868ed90523fb99168fda186082a42a0ae8c7656c81463179aae23c8a2a9668e358fdc65a0c19e5e0869f020c39376048a43e0ae8aaa8fd60830c18aa682082cd8fdd5ca56c9e4e4159ffa27e81ea09680ee530430f09e9212485865a0c363db2aaa06e21e63d30cd832e158591f2cf991d8f1c292389867a1825d270d5a4d62f3589f749877662763c36cb9b5a0fa9ae18e9c68a0628e6a29a8a7222d89d20c0610b8428ac57e1def230a9f860f5638324c897624d46130cd8332184636f59a946e0b996918d9c49e12584a653f635f658819260e635b0f58b1613b633f36385258cec62e18c94a58c9c3fe70860c72bca0c578bde2e86a63172158c758c3ce4e99f61bb8c3a3e686e9cdd8c3dc4271d83e670a5e7703b89ee79da1158c1c01e13b62f30e9838e70462e372f837671b56371ce88d205ba365368c8de58d4c0f2cb8bfa7aa8d7a1398da1133c5ae30384cd0c3c30e2a7a2e1251c94643e60978258a358b8c2c2820e43e238c20a820418327c88e29b7988606046ab8b886a9869e1a62cb62bf2a189fa8b8a16d8aac95227662a344c80ad849c67e849425f0888592097628f8ce8e698a1cc662cb627f1b6a3257eee2be7eea38e6e3627b19083d57f2e71a2619fca2188a0e899550f543a7064f062472d8872d42ec8121dc86fd35dc95e25c90ba35d40cf26f855a03345d36ce9baa17185d26cd621f6ee83ea6d1621b0ff9b356cec5c61739b39033cc720db80ce27662171079b6d884e50a0cf61eb59488d259d61cf066996176ec02a006810176bddba76b84260fe99811c1c70607e44cf35084cd872cb420cf61b70dd833d86bc23e7a08a720c0619b1a28cca062a44d85bc5826446147160a3c1811ca02811613b196a3f5849c23e0629d2309e8301256c80225686f674898492f0ca2e2f047072ed870583fc1d207d60e7839a0f389d893983bc042009815d839ca1e2868939830ca92829c7da2308c4e9198ac97fae49a0705edf7b79fe9820c2aa97760772cf90461bf8fc23cf607324e83125955eef6ba83da6cd515f23693d143ddeee45749a719e829238990f51e1c992269878580fe6da0f55e7f0a48e2679f9fd1092ca02269824a1e1603709e9095801c9f62b36003281859e3775fff70f9c620e29c0d7fadae26b983b66be5f0309e82f97bbdeee7c084021019a157c0deee679841a92e5eef107842210299d1457deee4579986109a4b9457c4124575eef714999a1039c757b7dede0e8839a6e65edf6da83aa6d55edb0999ee69c3498b2a088f22b2488b42790b20999fb22b28ace289898a2225e8723fa7457a0cdbe39a4f230c2a245224c8da58d904e3c88891786c30a797591f1dd86fd644c62a81c590712da0ca8e84f8b3e285210b7c27618b82dd4d9c62e09d8a864d957037f7a649))) (q (q (ReplayFast.packedGroup 6 0x7fb91f9265c1824a985da9c4802600d8106265830a80790e21a289e6458915644f911218684b692a8d6e161862a84449e703c9852611862a0af8bba4864997009803604185da9c482462c880422bf818e43889e636389963ae91a6468918e03c8bba35b99213aec1163c68eda087827618b88d203c816e58d860288f81c63389311265cb222bf8d8e9c49162441915644f816e92a8d6e6a8418339e818123ed2e626591a5060d2a606092c617692d21868e1a1b998d23578d6e4bb92b5060d2ea06088f9290c6e64bb920523ed2ea4a985da23ea3ea4149916386861a2a192f123ed2a64ba86161708b1a01083d609188ca27c85da2b390663ed88fa3ae92f60918cae01080361208a4206348fb18988f93aecd3a34a9189290ccae2c380361a28eba4808a413aecaaa80d8e0e09e88ca27c8ace414991641382661b986ee25386ea05882ea93190162898a2238f8e423578c4226182aa3ae52f709188ca2bb9bba3499bb14bcce3e35786e64b98d6e4b692ef084a6cd4bac5da09192a64c392ea3ea8fe283391cd4bad30e3f7914d4b5e5ca4be52af04087c14a9c5da4a892a64a591ef27d824623691b61ba8a862b090563fd8fe2833926e44985a28ca8cbe08689aa47b8dbe7d6920a4a152a746d912603b85da4a885a200d802604092a62c38afe39e830a807929e2fe85be2ef98dd4a9d1b617692a2091917a05b91264a0ca06168a4c948cca0e97252031a1a1ad438ca0a97245db1768e724808e762a1912609188da85690663b8802600d810246d80ee43891ee0038e6e4a7893612c8a1e071a5fa05b9179480ce721768e764a5430f7e3830d470c9e27a8513b6ea9b3a6df4f9709da7250cec33a76b4a430db8489176ca421768e724534a4317682462a1897e44f8a4241499163848e6e4554efb2aa8879290e4c28d2912e22e88d68e29155176ce1a1868a42087862e04582768208f1256f8f9664585da39c897e4be8a8e3be4a43290913a39c919544ec9fa2a1a3b6414991639b8a364684fdb09da15d290cb1a2bf8e6e31b913a39c8a42369868a39b91c243e9fb23f69e624834fdb27b8da6091823e97c9d22287816224da3b646292c623392de03c8fd9470ca8e1868e1a3908a3696b82be462a5f22878935462c6e61bb8aaa21a513b290858239ca2be2a399123e9991628d8e6e4c24a432908e6e39c92fe4bea5b2186a3b64198fb6471859684b4a43284a5c9091c2462908e724bd4a43091913a82592821b9859e290918a47092320c2a01e4808d9e971a601470c81a0914a4344ea0964a0859e0918f5a48c881b3898a9e0a19095091c81a44ea0964a082464bd859e4bb89fa1b98a868ed905241999163ed8a4248c99127e692023578d6e04792ea2959345290d13a389a59a2a992ea8d5a08e480481b09192f64bba0964a0a2a246242474bb92f244e918a47092323898da6825928227e8a868ed904e4149ee63fb82864258aa62aa92ea4b5a08e48082461609e5a8e78a1e29092ae4a99ea21bd8e3220652f34bb91c248c8e26369a59a7f48e6e32092f244e89fa825928229e8ac641690aa2aa92d623ba269470cda644ea0964a089fa98f918a8eda2be41992023b8823e97c868628792ae748816223f961e470663f44ea0964a0827618b95bd980d2ea97fd20a35b90c6645a5cd966c29242560973a092ee39d92f6966a09697d8e824bb8e764bda59a825828697f81ea0ae82c22aaa0ed97fce764bd92ea3a092ee572c9f657264cf0d18525825ce824bb923239d92f639f92f22a1a095887e21e93365fb36ba5f308fa61d966c0de0c19189878ca6227660eb087a599837cee67ef60432aa82c57afc08e0d157f306597f13f6c73a1bd87da8788fda2234eb783aa0dd0c7c31e2e48eb5435d86a0e19c11152c54a3ea50d303c8bba240a04243490d67af87d21e165eb0dd9d5187fe62e87f65df29d883687e65d729b8869967de7e82a4a3b062a5f920ac9ea35b882928cc1621899f01159c5b215949af28c89ae28ea2fd804ca02804625b05b88d21ce821e896a045966ca0203ca23d960db1e0ea9ad9647c05e647424700d8046091a61d95dc65615c655372c83a2726652f8bc988140dc9fa0889035932c0ee09da019342cb5a3428c6d1e7c84a1e75b4f093805603f4aef2bb9b4e0fea4ca310a4ce7bd9bad942c9da157a715929cb8a2f4a4a641e5f6b0229f6a87e65030c8811a0288e95420c5c213b4c170e58c1540bc0729224c172e387760178b4681d9046315a4d92bbcc42932a4ce6579b4e0fe83e66d6a5363d49bb66f08aee6aa8c166e384f26de81d26e3806a2578b461b2908225c902e3f250831db9bb235dcd3a12f4c176f08dd2305806a2d1897235d8fce3148aea2f2d0822f24aef0fe8f526f0a5366ed850a13f9b8e6de8aee305c7621dd8bdb04498412bbcdd20fe83e66d68b462bb8c522f68bca0e48b8a6c4844a6ef4aef3508b461b68c160c8907a3d98aee9408b8a6ea84526ef497301a8971) (ReplayFast.packedGroup 6 0x23086fa26f89d67f48e923208d16344935e1ef86f64ada00e47e46fb0918182389a59a29e89f62b1904e0998f6219e8aba3e288c21f68b223718afe36390563fd90526458fee0a48b1a0c081628f1a09a1178c7a3648e92333a5c2901888e1cf87421bea1964a146fb27d920a8678d6e41886fa3758bd241e907640ea4ee3238c127354f8b47f91368d592d93d8ce262ae8182371811d3b4c1823b4811645d8246011802600d804246591063d8a08e4594f632a189f62368ac24158ff61b9a00e799918e35792ed3c8c4d616c8f893b4c1162069175368c0ee46b4a271b986ee2c68afe31b8869263c8de3688a25060c18239b898e3b482464c288de04592462c68afe22592de24c8c6a313a0ee3c6c15268b4ed339c8181222c88a476499b0ed83aa618498f26681822638e6e3b44f134198ee206f4ed339d8aba24c8036010818e09188da0458b1a2bf8c6a3908da63898f126a68ed246892e22a080e93b4c8da3c695ae22486263b44f1b31391853c4c8da05b9186468917a4ff84b6320888a95f4e432bf8b1a31a922e45d925205b8c4e6a6498f060899a2ae81161b980261ba803639b8932390898e48a8a1e4ab4e432bf8b1a39b8c6a2ae893209188da390a5ae6f94e430c18e4239b8a8609192724a781528294e4339b8246236915e414905a3fb991642aa1964b88da61a89fd138fca1e1f24a274278e45266c182225811609186e61bb894e2bf88da39b9252263922a4f4904e4159ee67fe9122266917605b821e39da2fe488826a28b8aaa12d8a762b2814641a8879266ca1e97e91ea40d91ad263caba04582461d889364488762236802600d80f2562489738986ee25382868be418306081162069261180c0ee55b4183091811649881824c345db087816e23688969c0418345882862368e264258a7a2aaa15a4b990521f68fd5045c602091818217681164c3931223588cf2a193f122fcd6e4be477f231a2dd1bdc6e644d912e44f88be35b86f678c4183180818209181161df930a455899a98a477f09188ce235818244c89f604582760b486ea0108036801904e41490567b999163fd818e2638e3e05b88921dfa2fe7b68dbe694821a26a8a2624d9f5a290a05d38fc8d6801899b4139ee63e5498f8a28f9644448cf04588ce2ef91cd233c116060914e0918f96045914e281818217686e62c88afe3c58ff63f8898e3578d8e8628f564b188ce266498f3c690123c58fe23fd8f122f782e64b78aaa28182d2091804200d8e3e375898e268818e05b88de2669a9e6a89dda4b187b68e08a2660aa22e4be4e3f1b98d6e4d192f92f1ce3e2ee8bc64754e3f4b28bbe46f41173a08115290cd6e44f48fb35b92fd060c182180ce7e04545577469cf21009c390b7dd0e739840270b41830458e82091818246591a223589f675341831768afe2c38bfa04582de85581821a386e60098036040a34224d918a5a5855696b9e35155e5be3f490710b7cb1a2bf8c6d060c1160c19fe1045ca42155811606092a609182de23e82d218b90be1b986ea2858e3e976915618080da2b687c138fe12a0b992e212d906e44d48fb0b78556045818217688fa38fa01e84a91864688b1a2c88afe4388d8e31a918e35ba25138fc18223e8a1615585da1b986ea2b69de61ef48fb15585da3a442df15581164a9824623e816e0b79ee63e8a5da7e282bd23eca42155811606092a60098046010803623e82be459920e0c2a12a44484b647f859e99148fb290855604581824a986e6367858638f91a24c2830a84a92e29718a9223e92fd38fc5da4a981820458a4218a8586367a2c63ea8ff67fe8e423c88e3e48289de4b54f231618a9e80d830a3948f61390c6e61ba919628591063518e422504db312d85861ab4b8718586b1290c1164a98556060861a38686e698a98d24148d5e35b991643a8e124bf455709192a60608116290855627d8b862368ace41390527b999163c88a0e44f8a7e36c4b8715592a6045859e09189f6236914a2b345570608eba290855628392fa4a9914e045859e2a38db22e190fd42fc1821558a0e4be92a6453919648491cd155d2a645381161678246010803636fa5f298791960c5818e18b816e69185566934a4304581824a98a423ae920e453a59642f48fb23e8db142fca0638fcd9e1b99f8a3ea8ff67fb920a35790ea4be4a4304592a609189f642f88da2b390526458e1a1868a8636c8e3e3578a4143aca0e8ea50bf7e28fb27ec88da8015017295a3313c8cdbe987a5f208690224414ebb1b980261ba8036285892a4ab4e43036a20923ed0ea482411717692a6045930e060916248c930279890663ed861a42f8596477411717691624a985da060824648c93022a388fa43990fe7b98fb604591a60c2a01e85b921923eca9e1868e1a1b986ee3908c423ae88fa24888693aec30a3c8a12a4c4a3fa4b949e746589970b992dd060c99617681823a449974a985da265912e4b48a0643892b69cd8d6e973918243c830a8078ff6)) (q (ReplayFast.packedGroup 6 0x2e3979e1d88dd22f54ae32528ca65e5808a2e38cea2f48bce1d88dd28b0979d0d6c35a5cd44cb132894a2b8434b252834a2b8cb562d28b522d0978a5e5979e5e48ca65c684065dd8d2237c9e2d0d2c34a3cf8f2a132e1b601980625cd971a0d6c2aa5d0434b5e1853a0dd894a0d28f663c984ca858835a5e48ae286d806e016978a1ea9709132c3762528002029a1b6872970a2d597921ea97890d2d7825e1853a271857a272834a15c83762998a62254895618284ee5de8ef21718aea132494f01c894e25581224e94b4710783ea5e54a2726c8a75221cd2e3478d324428a2622199e6764819a69e48772aa8875221ca2634c8d1e34b910a2219a766778422712a52a064887d221ca2634c8d1e34b910a22199321089a5e94a81ae60548872898d323448d1e333888606699e9221c88606699a211699b20fc998694a81a25fe48872218c122e48c924238fc606690f62d9a52a7bd83465fe99da0138b45289cd323478d2e4429136443840a45e8a26069992945ecd2e94a917a64f819e21f517b94a81a606d97ed455d042324513734c8d1e34b910a101841644d9a660669c8544fde120699a8d44dcd2e94a8d1e06a800e0699825444d92e06899bd443da2e0699941442c46643f90ea94a910a443911144bc3de68551135fd83e6603510f44383e606d99bd443c1b668b510b43f84160f881b274c50ff43f910a66c83fa674510b10983fe73750ff6799cee0fd9d6943ad0ea10184160f89c3543ad0ea66683da67150eb0f9840a66050bf23f89065a750bb252a6e1428d6525969132517509f23d89065a6509b3fd9ffa83d50972b6893900fc02a00f80420489f053dacf3e3da84c917bc5f217b507365299d940ecace2a18c4540cc2928c6501335b9e893f5c1627484fd31dd8701033c9d60334f8b19e9e7d3aec05e81d46df28086dd390ca8e3ae425f281825d194ca92194481b28088192d1cb4642e4d0b2a091c1307c0423904b4f3078d0925ccb4e25c413f04f90a13d8e11a0374ed3088a6e93aec9ea82d429b0a69ed1390c03e8c84dd72a59cf9368c2762a1861a9184bc712d8f821ab8a2e3ec9fb28e84ad30d9857129ec24e03f4a432aa8aa67c8472b0228ca6218a4461ca463b2a88639289dc4a1059991265c9962899c4a0e29c81289c37e0dc9d8d265dcca72883a270548cb76a853e775488b22288ca79e83b60ec9889232c88a61f9c9a0ee9cb1222c88a23283860e298dd232c88a62a8396754488b0e083920e398bd1dfc88a1df9ffe0e08392713488b222a5520e683aa729488b7039c0a0ed9c191dfc3720dfa5e90bdca7627282f51bdc8f223a93c5194c8c67fa424b7f989d67f44247332a3a5060c68a332818a8e98e4a8a341172358889037c6520458896045824a06088ca037a5f606086f609288ca04580de1598f8a00d82d2010818e091877e39f8931232c6f60928996060481b234a25d194c652045824a06086f60b988964b746f72068115194c652092a2a2060465347b8181045c11609181821948e8239f9122491925223589f62a18ac24158ff61bd923e35ba30a46b46f7045824609286523a09122491821e2a1a5ca283909a48a4653045922209282d20608246010803606386528a89245194d2220b49122167a25a48a8eba49488de02b8ada2b48a26390424b06081161949122281824a4918ed209e8a9e0c286f6488859e89090e247a923e3679f668eb46f7045824a1948e8249146533b48652191c30619182920bea00a79f4653206824a3b48182453929616786524838d9e1bd92fa35b920a43199162258ea64b746f72a98e269664653060824a206914e4a5859e3b4823e19aa0ae19481ea81382124be4653194a5ca26e84d617f845e15d465337180262c88afe36384d6933424b3b4824a060811619486f6448922a7e3a47247a488f367822240c46f70c186f51d0dfb614589791cfc4fe14089851bdde6a26fa5ca191a41a7d8865200d80260418aba0608dc60918b0e2bf873e12e844630086f62f189362368346642473f00980360418dc62c38afe0db8c021bd834641246f747191aa8d59109194c74235786e643a8246236873e19486f61d0864606089f61b98ace4158ff67fe888e4818d4625083067978bae91d488f35b81811bdc74206086f6290474348c873e191818209180260c1874244f888e44d88c285a81ea81a82ba9bfa049223e42a07a88da85a47437e3818209187424818d9e1648a86236a3711d0c3060609f8e27d824629f9e62859905207a8fee90a82ba3e281461f688c2443473f0608116448923248f9f8e8d591e91bdcd5e1b990e9092ced2060811609186f6488912209281820458da22a1859e27d86e62b1a10a41581ea3fd9ffa3d58ba687d923d092d222448859e48a88ca92f90567fe8fe23fd873a27d80f21b78782095a20e257923e2a982491bec66a7e546f7389a59a2a988962c881823718afe3638e269668a7a27d8ac63d890563fd8aba09186e61ba8f8a) (ReplayFast.packedGroup 4 0x5e2887a5e5979e374895e20596dd1e8c44202ca3e1110c34a5d6844214587a1110d7365cc8a7a5df834a5d68a66297894a27089c627289b2949a52a7bd8b7a5e4978a5e78e0a2578dd255283925da844a22d84425bb830205b949929ec34a5d6850e1e8d79e9498b725e58e325e044cb01fa641114c762044434b0d284ca12f84ca34a84511e7c7763ae434b132834a5df86c65d044532d19781113ca6629382c90d2d782114834a5da8a62271a6190d6c776546434b0d2894a0d68b562d28b425e297965e48ca61ea8a7a5c6435b0d2835a11384cb11497810d6d7820d6845310097750d6c376132835a5e2806e5cca2125e684520d2472714182c90d6c35a5c68b523cd903e0d2837625287261e7970a1ea87a286c97928b088462e3979e5e58dd22f38cd233b979a11497751e7c79e0d24b530d2807e29ed70a1e7c19206a973211397751c9c35a5c683765e3872601f879d1c9d78e5c68f3640f8a5e2528a4e29e97922e38b521d88ffe1c94b532f48bd63338cea3378dd25e5979a5e78ae32da9f5129ec94a1ea879f06b97090d6cf3640f8f323b28376252808a1e7978e2b897921eaa2465c2876201680a629e83591e7c08a252879e21297922dd8726))))) (q (q (ReplayFast.packedGroup 2 0x5e7970a27089c626c9ef614283465e2977e2d9979238287ca37483be0d647a30d2975a2998a4e1e8979294d82c91e8d7360d2975a7bd978a25789c226c84422eb87ca5c2894a54344430d2975a0ca8a5e25289c629389b229e977e110894e5c687a25cda52694a9ef62dc8b7a5e48e0a) (ReplayFast.packedGroup 1 0xd2c35a5dd9782110834a5d6a49e1049795110c35a5dd978210397190d6c34a5d68a66293835a1458f520b2435b110979e1e8834a5d6808e)) (ReplayFast.packedGroup 0 0x35b01e8101)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,18969802313220),(3,27952979976),(4,7929694120066585),(8,2182033196957318681),(15,15138186663556),(20,14112633700895),(43,21506589215),(51,15833713954455),(52,31455794829),(55,105667),(58,8813011056762399),(67,17140310936708),(68,102537),(69,7780090289729),(71,17213213999287),(73,17209452206731),(77,4512023838823888015),(79,27702433451),(80,7224499296082059),(82,14109127228953),(83,7330672357187644),(89,16245362606747),(90,7296518382493316),(93,3735817413582200452),(94,6857169507879002189),(96,54345370),(121,12252775786643),(125,21043878585877),(138,93843),(140,25543392915),(145,64593567),(146,31992922271),(149,19248976242696),(151,19257708261908),(153,211791),(155,2217886949581218223244),(156,2092913033848825864),(162,23932512403),(163,3501489495608204420),(165,6838640511356036),(166,15146520508043),(174,42018956),(175,32260022326),(179,47404325441),(181,19657937923086),(182,529875341137587553456132),(183,7330466882428970),(184,19662099983374),(185,16265550367),(188,21516594318),(189,4511354096107732634),(195,16518620176438),(198,4994006703525626914),(199,7335878853892539431),(201,16383072345223),(206,31720032396),(207,20079519484420),(209,59853444),(210,55399466),(211,20210784423430),(212,21516454481445),(213,20217226874374),(214,43324038),(215,20217230544390),(219,30917873286),(241,3982512197751321),(242,20492646372874),(245,31455794826),(266,8390194910039181),(267,51068574273),(275,55388300),(276,70217),(292,16522764386865),(305,21035958691349),(306,16315023723145),(307,1108914338275098898450),(308,21043475932690),(310,11771244670369302),(314,6592073953781907),(315,16655125669522),(338,2962884457302622745110),(341,8385998045109290),(344,13081444705446),(345,25953136288),(361,1968278275934209978902),(372,13079559566899),(374,7572182285849),(379,7755020111804075),(383,25550480554),(384,9575655501214222),(388,17205419656858),(398,14872049166469),(399,56000813633),(401,50689695),(404,87072333),(411,54359735),(424,49454834256),(426,1750639673706313776),(429,14592988457017),(439,6675601830422),(440,55932556),(445,15420027607576),(446,17205015953050),(447,11406618723912196),(448,11406619797654020),(449,1804400570150429700),(454,15766344014484),(455,1140123200426475392943258),(456,16315023724741),(457,16865846703244),(458,4277589541349825160),(459,15696547383940),(460,17074704732902),(463,15146924730021),(464,15147331848357),(465,14539608926469646),(471,8671741968469127),(473,9576824807895564),(474,2183055401591517705),(479,8175442374248489),(481,3030313724353089384968),(482,49421799504),(486,4439754863674731657),(487,7225763712521),(490,31328406153),(497,15970888681608),(500,219929),(501,27836912305),(503,13237654560997929),(504,3417358926102041),(505,14539545317008946),(509,16592989691590),(511,2310066133485564827277),(513,11771248832978463),(514,42966744112),(515,8495682663063216),(518,5438644695572),(519,6363416684563564556),(520,11688643994617868),(522,2183548465449037879),(523,8316179862050872),(526,8812407777757850),(534,22280833894933),(540,16245767637132),(541,16245767640204),(543,14315832778760),(545,32407649932),(546,8175442374234153),(547,3811435706829984263705),(548,14789418527),(549,53839547),(552,8812545619080335),(559,7895894081202784),(562,2180145022585570094631),(563,15192072251),(568,6838846670842509),(574,8458844034624112),(592,19257708261896),(593,99926616),(595,14521590422153),(598,3608518558708175368),(600,11970670340647492),(601,42979328574),(602,11970670340647444),(604,22280832846357),(605,32805067465),(606,15147331848340),(607,127701),(608,16796599274132),(609,16797136160916),(610,92324429),(611,15195479583),(613,4186670920545378345),(614,3176313734648058376),(615,8739484290003465),(617,7755020652082847),(619,1989206343643592788557334),(633,7895344335090272),(649,17209454072986),(650,16930541748383),(652,21516549647),(653,51032406075),(654,27832172703),(655,14183769096735),(656,30659676804),(658,7754883076794508),(674,11971017158466116),(683,3418940146990614),(687,2039433621913493545),(688,24202299093072),(689,47270115416),(690,3419217034484748),(691,47270113360),(692,8671255282675350),(696,32946380525),(699,44646509),(723,62773993),(733,16864779537037),(737,21998972203056),(743,32125832838),(744,15903245291158),(745,9859947972275208),(746,4265083063259679),(748,15192076347),(749,8050397425685),(752,43114330139),(753,2039044390766276127),(754,7282046833182427208),(758,26885519368),(759,213845),(769,33349030600),(770,8742243837465118),(771,2217832871891193919138),(773,7504533933577),(775,27553502854),(779,16455553885338),(780,1118119977939388874266),(785,24274378209340),(796,52260007),(797,63036108),(799,30254932128),(805,8398297149500),(806,1145039672863351646028962),(807,8531211577296034),(808,7434745706555),(809,31865277069),(813,62486199),(815,3419217036333593),(830,3357090002279887414),(831,25303962918960),(832,9859947973849620),(834,7984500742729),(845,31327617201),(849,25854790888985),(854,17212950832818),(857,3753197116437044233),(860,8326479622664),(861,54886577),(872,3417359195594783),(874,8777913827689634),(876,11267329308785719),(882,47274312280),(885,7931148401453197),(886,3139700709853865488469),(889,83919422),(894,8777770875838624),(900,51032408635),(910,51033200700),(911,8776878598490248),(912,8330916694072),(913,49421802576),(931,62232689),(933,7009925527627107332),(934,31858448013),(935,59853453),(936,203559),(937,51033184833),(938,4265295659414038),(939,207637),(940,47408529979),(941,32808988850),(943,221977),(946,207625),(948,7590545883695443481),(949,4265088844609609),(950,217873),(951,26128591910971),(952,221969),(953,16318114931866),(954,8601228253128764),(955,204565),(956,20217230544935),(957,26129663820347),(958,16245364197516),(959,4263987179180569),(961,6801875431088164),(962,3418732770896904),(963,8741145542751927),(964,24268716382216),(966,8317824282959949),(967,1173121463805031446),(968,4476100042879233684),(970,201509),(974,17074301002407),(976,64347881),(979,166699),(980,64309901),(981,28641167508),(982,4474699529753),(983,8458018991940160),(984,31734471363),(985,199475),(986,20287561690163),(987,1173121464878773270),(988,193377),(990,211767),(991,3718016174550978624),(992,2290839871045146),(994,33066663567),(995,204601),(996,211771),(997,19664389029401),(998,47410610729),(999,8459658733853248),(1005,222017),(1006,219989),(1008,201541),(1011,207685),(1012,5840366359381545476),(1013,25543126031),(1014,3418733585133087),(1015,42981425689),(1016,215881),(1017,4265084138569241),(1018,219977),(1019,213837),(1020,1118157802926763438128),(1021,215929),(1024,219981),(1025,4186670913416106544),(1026,109353531),(1027,7568867561991580686),(1028,23380884757065),(1029,63290039),(1030,16317309628629),(1032,19662509981206),(1033,215893),(1034,4088820294521356),(1035,37558921),(1036,25550480543),(1037,19254487044633),(1038,4299928140554300),(1039,208745),(1040,188199),(1041,39487557129),(1042,8174891275718697),(1047,22005416228920),(1048,13218598908457),(1050,33751685860),(1051,4261783720181273),(1052,2254039801739206746124),(1053,199463),(1056,16654587995195),(1057,25146766479),(1058,15594727956),(1060,11300861594058266),(1061,16520779501729),(1062,28947159208473),(1063,7895344994361928),(1064,2291438540496316174400),(1066,217969),(1067,1466518283259347250729497),(1069,6838365632402564),(1070,33610372250),(1071,8458294943588940),(1074,8670227165942407),(1075,30784706186),(1076,4265433106771993),(1077,2996169743511343652),(1078,6203462874583560),(1079,15147331818117),(1080,59091651),(1082,16240656586801),(1083,4511953470081047194),(1085,31721605260),(1087,16241463466032),(1088,13081847623334),(1092,3752986010194548745),(1093,11267322863706143),(1095,25320875139120),(1099,8313147048089100),(1100,21640823327),(1102,6697285622725691),(1103,8317824551385137),(1104,83919416),(1106,92570168),(1109,10387101273607246),(1110,12426134022531080),(1111,92324431),(1113,1681505132091699915806),(1114,6556962062936210),(1122,31730014915),(1140,8458008239550985),(1154,25854794574392),(1157,3419218112707644),(1165,27423743629),(1173,7591817206378556953),(1175,12531010440324),(1181,55999240769),(1183,8354461990884038),(1184,4261368982942222),(1186,22073471694875),(1188,13378461434423868),(1211,64072388),(1234,22006489968159),(1241,13036189215),(1242,8812753788169878),(1243,8812683998370458),(1245,64073941),(1262,3681982498312568344),(1268,92324432),(1273,92324377),(1279,64609467),(1293,16934710119574),(1323,19662099984910),(1328,567764141196850637844503),(1333,28391902051359),(1347,28506630153),(1351,1750498386058690073),(1356,1750498385244466196),(1359,15902035250318),(1360,31858448010),(1384,16592720464012),(1388,6674126224921),(1389,64593595),(1390,65380027),(1391,6674118882329),(1392,7755020110751403),(1393,65395899),(1394,16265816596),(1396,21998972457497),(1404,13039860767),(1454,32400839881),(1469,8848419869525154),(1472,8530454177738402),(1476,9575657382100488),(1479,27969757192),(1519,16795918457392),(1522,49903274),(1532,5639138527419912),(1540,6203463699599374),(1544,29175936695),(1547,7085755747341444),(1558,4476030499710358112),(1563,14311925762056),(1564,16265806361),(1566,2183725627356782640),(1569,195425),(1575,1921998196476869644842),(1586,4401715046295822344),(1588,8400046965308),(1601,3982512200382520),(1603,2092913038010362900),(1604,21998972203063),(1605,213885),(1607,22279223282185),(1623,31720030348),(1635,7049665919332873),(1650,12791635783689),(1659,13768875061257),(1660,4257037736536470041),(1747,4758338403678032390),(1844,2180901626505864466473),(1864,25543126158),(1865,2165675699789123078),(1900,8315629300930608),(1901,22962928651278),(1902,71305),(1911,4259575140955775544),(1914,15192074811),(1915,13288006049952),(1926,30248877718),(1931,17075376610004),(1934,2199422119911302156368),(1937,157491313198883474298312919668832),(1938,47409307725),(1939,47270107673),(1940,47274312217),(1941,55999251021),(1943,25543392918),(1944,92324437),(1945,25854794034713),(1947,8742592823282888),(1948,25543124622),(1949,4265293525315097),(1952,33616919735),(1953,9576824807895566),(1955,16383207117454),(1956,4263983551901215),(1957,27836912270),(1958,24274380306492),(1959,7118946850904203),(1961,13353362459780),(1962,8847113526539938),(1963,2125489689979423114394),(1964,16937399975099),(1965,15489719176334),(1966,16935246204054),(1967,59853461),(1968,193345),(1969,55918746),(1970,8811239533256331),(1971,17075374762163),(1973,8742245437333544),(1975,8175442373722153),(1976,24459379257),(1977,211743),(1978,4330223838588333599),(1979,23666966669),(1980,53310635),(1981,101029),(1982,32805857940),(1983,4331810036084480154),(1984,25543392910),(1985,3970004592727493764),(1986,33618242231),(1987,17074705257188),(1988,28506688165),(1989,16524543891627),(1990,32274499755),(1991,199467),(1993,8670227165945479),(1994,32677944036),(1995,27432946341),(1996,33604335282),(1997,8847524773337740),(1998,27417448068),(1999,8354393808803994),(2000,7755017959060618),(2001,32274502821),(2002,17205419664531),(2003,15973171958408),(2004,32275028708),(2005,4474699542047),(2007,195405),(2008,25146769567),(2010,8811239544534157),(2011,8812407777735821),(2012,16934037429895),(2013,24266715723320),(2014,20285677914628),(2015,24266715721776),(2016,8282786502117537),(2017,8812409121240235),(2018,22006489970231),(2020,19735533101081),(2022,26128994566715),(2023,25550483114),(2024,8777776389260450),(2025,16662251275426),(2026,2272793920412710432418),(2027,2033040460780343672345),(2028,220001),(2030,13081442861121),(2031,32274502889),(2032,7426232457638476860),(2033,17005177570466),(2034,8601302889474189),(2035,16796599294612),(2036,33080047263),(2037,16524545215688),(2038,64087739),(2039,17279518606498),(2041,25140739734),(2043,13237654554444343),(2044,7507624615810182),(2045,32808217236),(2046,215833),(2048,13237654830219801),(2051,25854785908249),(2052,19251257945108),(2053,44581296708),(2054,1587239527471389704),(2055,48054431),(2056,14311925781017),(2057,14311930237465),(2058,16524007018663),(2059,1107159247597303021520026),(2060,22347262216708),(2062,59076255),(2063,4295673070036801190),(2064,27556656268),(2065,19251266073110),(2066,29712021162),(2067,8326479884820),(2068,27417449609),(2069,65658039),(2070,7516092999688821260),(2072,19731230257200),(2073,32274499747),(2074,29577003156),(2075,29581197452),(2076,2217381489511067848768),(2078,29712021170),(2079,32126883466),(2081,15145839962245),(2082,33348763840),(2083,95927),(2084,8318657663940236),(2086,17075506610363),(2087,17072545429175),(2088,8811239547181722),(2090,13081841052814),(2091,25146769038),(2092,9861875204631560),(2094,49114783),(2095,195393),(2096,7778340739596),(2097,63036135),(2098,24266715197488),(2100,164633),(2101,812829790063401643028),(2102,5786777945588392982),(2103,8460567147816090),(2104,19257704591894),(2105,2300951271014707333256),(2106,3664682877730329),(2107,53577357),(2108,2217796525470205970568),(2110,49114778),(2111,18973426985476),(2112,16934034287763),(2113,19318913398840),(2115,29576997004),(2117,19662107328025),(2119,3416945931858969),(2120,4265427729658390),(2121,54357663),(2124,32274502853),(2125,5588619561984085017),(2126,14250877730458),(2127,16241455587917),(2128,37032582),(2129,9857680237408788),(2130,16797136165048),(2131,24603604110),(2132,48053902),(2133,50675350),(2134,24202299088921),(2140,16383207119558),(2141,30917873295),(2142,24602290323),(2143,47270109209),(2144,1163698193149439382459524),(2145,6836922120737924),(2146,17075377129621),(2147,8457044164375576),(2148,3419218117953556),(2150,54632095),(2152,32400841358),(2153,605607847986775398770361498),(2154,32946379498),(2158,16241463478332),(2159,27971127435),(2160,5912387943877872681),(2161,14321487286926),(2163,6203463415652367),(2164,4295746327947567696),(2165,8330640372232),(2166,27971654798),(2167,17075374246100),(2168,17281662946454),(2169,3970500136136675973),(2170,4042487016464622144),(2171,26882675334),(2172,7894097436113465),(2174,8811239546362500),(2175,4510438477393366148),(2176,33618519735),(2177,16245767606917),(2179,25854794035223),(2180,2003119425784651268),(2181,8315627931721765),(2182,2021313873752902159),(2183,31720032416),(2184,33616916127),(2185,26895258246),(2186,9857681042977288),(2188,7473130776860726),(2189,65642167),(2190,7587727005259697160),(2194,16589230019214),(2195,30241010828),(2197,27417975428),(2198,5438651252249),(2200,4300479372765716),(2201,15695473642125),(2202,25303962918977),(2203,49903267),(2204,17005708940430),(2205,2217796525469534095496),(2206,16106311734922),(2207,539329297475363698656260),(2208,27971654854),(2209,2236405857767107429538),(2210,38401764895),(2211,8812473800799374),(2212,8741764418586772),(2213,4186670233081126953),(2214,28507736741),(2215,7754675695720045),(2216,16265806367),(2217,160533),(2218,16937662909590),(2219,3699788616697973892),(2220,4403832715783238252),(2221,6836922119429764),(2222,1792762621682012202116),(2223,6674528890393),(2226,25915982639152),(2227,8318997345902640),(2228,16383207118025),(2229,8706511870202504),(2230,33080048827),(2232,3752846776486359593),(2233,193311),(2234,8318657663932555),(2235,30253357703),(2236,5851883828957705),(2237,4403021346264126598),(2239,19664381686806),(2240,17211460253338),(2241,16655125669509),(2243,8424211453392010),(2244,15100150462819336),(2245,32274489997),(2247,31863166629),(2249,3176526765560449037),(2251,31721608352),(2252,65659575),(2253,50689719),(2254,6556808893976607),(2255,4476101144938629268),(2257,16589365548230),(2258,47270111824),(2259,24268725296136),(2260,9575656576799246),(2261,8328098115097),(2262,6556824223163530),(2263,6203463430070287),(2264,43850377),(2265,63012913),(2266,32274470565),(2267,2291726911609541541952),(2269,16383071587487),(2270,3500820990655270020),(2271,8811239545842317),(2273,195359),(2275,12116119813689),(2276,19257704591892),(2277,55939717),(2278,49903282),(2280,47274312284),(2284,8330916687892),(2285,92324440),(2286,26195163918416),(2287,37740656728),(2288,32677152972),(2289,49108127),(2290,20218437193225),(2291,30117245525),(2292,25549696675),(2293,8671395412546198),(2294,16245362606220),(2295,23666968716),(2296,39129734),(2297,31719973413),(2298,92324425),(2299,16930541491855),(2300,8326479900180),(2301,23666966668),(2303,28506649177),(2304,11759150178277902),(2306,27425327757),(2307,29569924756),(2308,16798347274957),(2309,7332188635868808),(2310,13081841319566),(2311,8847524773337796),(2312,6274935718704688),(2313,19662508932622),(2315,24821163379204),(2316,47270115353),(2317,55999242317),(2318,26128994564155),(2319,29578575500),(2320,15147331820165),(2322,28642218644),(2323,46224544),(2324,2198916836179791387780),(2325,29577003148),(2326,8330242453017),(2327,7895334386683935),(2329,18423023689),(2330,189281),(2331,15147331832453),(2332,8328094969369),(2334,15965777612813),(2335,62232753),(2336,27425062925),(2337,1003025373788354626460169),(2338,37556868),(2339,8601641915870372),(2340,7330466070831164),(2341,5992634760854028),(2342,181009),(2343,62212749),(2344,62212745),(2345,1035020967602978573833),(2347,15966583986280),(2348,15966585571432),(2349,4401716974616345136),(2350,22860087309),(2356,14177456166025),(2357,185127),(2358,5318195439232651304),(2359,39654020),(2360,12407864320630286),(2361,16520348738088),(2362,20217629527567),(2364,3500680253165605508),(2365,20218434833935),(2366,6489131755068493864),(2367,6489096157701104168),(2368,7009926146103710212),(2369,20218434833929),(2370,3898512427517291654),(2371,26746785123855),(2372,30917873289),(2373,16378902418055),(2374,31320526470),(2375,16039725567108),(2376,18224093612548),(2377,59853449),(2378,61164169),(2379,2996169743513440806),(2380,3418733988048944),(2381,61164173),(2382,61688452),(2383,61688461),(2384,25009408653),(2385,16792291459725),(2386,6556063871077508),(2387,43848324),(2389,8809174864835733),(2390,22005416229947),(2391,53549703),(2392,32944540872),(2393,8601228251555948),(2394,16312470165133),(2395,4402316901569611917),(2396,1116585389422719347036292),(2397,8668643136982166),(2398,30254925972),(2400,4185192351450550822),(2401,8668436978551967),(2402,17140733544596),(2403,29046966420),(2404,33476151444),(2407,16930541747862),(2408,20080727443972),(2409,4087718094599728),(2410,95922),(2413,8317829131065424),(2414,4258306848361576504),(2417,59091652),(2418,56732355),(2419,26128992731707),(2420,20080727443977),(2421,8318658068973723),(2423,4511354648412101252),(2424,64078549),(2425,4089161203611704),(2427,45665790484),(2429,55932576),(2431,4265429346580024),(2433,7083486392946823),(2434,4402421487757457456),(2435,16929735394966),(2436,45673149013),(2437,8317004495751216),(2440,2254762350482360162346),(2441,13237654827074073),(2442,92336737),(2443,65631907),(2444,7929151747026992),(2445,15485525588016),(2446,2291046163693078),(2448,16315023723140),(2450,8812753788169890),(2451,55394369),(2452,51033203260),(2454,15145573099660),(2456,62494391),(2457,26198391443512),(2460,8600133716494996),(2461,28672284467277),(2462,55935647),(2467,8177644760797319),(2468,16270803533),(2469,16655125669531),(2470,32400841414),(2474,17074703671945),(2476,4331844943832257678),(2478,4440001703633321102),(2479,65874060),(2481,29581197460),(2485,27425319565),(2487,99654203),(2491,17075377134292),(2492,13081846038676),(2493,33349031657),(2494,16796194261652),(2495,27425315460),(2498,16589230017678),(2503,15417622183993),(2504,16383609769102),(2505,19664381686809),(2506,33737496202),(2507,3970570296568394890),(2508,7755017959060621),(2509,8323796319769),(2510,27425315465),(2514,65880212),(2516,17209452237963),(2517,60141781)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31622,get4 s31622 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31622 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cd9d255fad94665b895e65f579f2bd80d15e6cafa7ca57972bb9bfd5e4d5e235b95ed5e3caee6ee578b1fb9ef289e923d5e1c4066ba537b6ee937a6ba578367d9c5e1089dcd5dfcc5231796e1406d01a4f54dc32bea3c12b4cdc22b4577b3148c5e4f7566b3148c5e59a521b5de86ba486577b6e386c276f577703c80ee53a576b7528406717575b27289c69674de33678586378504362b819269c4c8f2e483564108c8d5d0cdd275957376c3837a6b94cfb1618cf93fccd9e1618ff10c7c31e3d247df12b87dd5cccb560cf47df166a2ca1f74ddf36785868b28ddd152c222152571b1a99ec2800570b03c99c9368c62e36852134849ba9324cb9232456ef47aa451424c68e424403f006803d3f4cb3e3f456df36fa575033c9ca03353a7119a3ed38ac6ea4e94d5b38a8d592b8cd0e2b84c1f00a8c1d256c762256482b2a388295b6c396929488f281888d5b5cb4288656cb234a0e95a5d8128d7819e5fc4c9b3708c9936dd82e1f34c9b2738db63265663861861158dcd8a904463b0858639530d4c217553a72bf8b224e9503b1ba86ee40e561f18b8f1d583c0ee60f4bc716086322f1504b31c904956bc682815a3d24ab55ab7f6958b4ab93fd55bc902808552303b859609846130a48672184a2b9540deaa869549b36b85b6382548b252901a7bf48cb2329cb54fcc32e0cc84754f5cee631b53a732786ee8dd80dd4dec42265a535f243a1714d1cb5a80a52fb12d84aa55552f736f868696151cf1a282ff0bf823203791cd0bfc68a091818a27582fd4bcdaaa6eb895e6f052db4b69fd14bac68a12152e31a284814b6c67a275a0a94b5db066da839660e52cb20d885229d52b77a6a3b54abccca0379fa54a9c3a67104a3728da0be956529f160a10685152972efa0e226aa625268c9a288e456b36d8569497c0f280652479ac893148fca6a29b860548cddce1029c5d484c6c2484522f2958a6a21b522306a9b55486c6ce6ea52131b49d59318cc628a14f733dc9fed42bcb662de8e0940ec8b60374fdf1fa8cca89c93fd28acda639a464b1b39b5904dca2a52292125988fde58381365b58e765b78a864f5a4324159ffa3fd904e3de89f6192a39a82384c256a8d9e35190ae5484fdf4f5903a5b781365b58a8690c905239b99163f7503b04d96d62a18a2a5229212598a62a414991639f8fdf28d96d928aca2a5838fde48696613f7c1365b58fde5b789f628a960e3868e7e5b6861e314890640e4fdf3f78e765984fdf4888a2b19e8fde85583062758a293f7d6621888fdd04dce8204d9661488d60e486c61a3f7520f12da0c93f7c1365b593d62a18fde5b78e6e5b6920e6414fdf484948a09e81825b281365b5915e4198fb63f793d504dd212522868a09e8a9e0c2a03a04d9e1a39c9f0256a960e26f89ca27596de05881722b78e7a7e2a30e22e96da3eb8e6a12d8eda9caa482070413719e8e2609e8a9e0c29e1a0929f022728135484d21248695a9484d2125b592225b6922e5838cb63208cca04596c948bd2125b592225b6862e36884ae548522348496d68a88e6e5b752134848e7a5b6521339c96de48493d5486d3d648896de48692125b652234888e6e5b652234f5858218c8bc639c96d5486e2a239e96d5484c4b641b960e008a231483c5965484b3b4118b8e2cea4d9481d2064839c721099995483c41e1089a11481da32722841a78751cb2a6a0a146ec32a0cb87c641291ba23f91c947fc37e72b51fb47e91fe100840668651ff92d9d7147edc7e716840e66742df0b791fe0fa91f947fd1fe71b52030fa9ce147fc2de0f79c4947edd0e0f69d6147bd1ee47e83ea1009b2d47edae20f79add47bdaea6cd83da6d651eb1ba86ee22980dd477e1ba47791ea0f7841270d51eb71483fa70851df86ea3e61079db1476d1da47799ce1049a01477c4261039d55476dd4a67d8416773512f1389f493c2c21e3c24c9f32c80de32750ff43f91da47783e244b51df4769d1610399c5476c41210583e666e51d704aa549474caee6e751cf8ad828d43acaee6d143ef43a83ee47384228c951cf66183f266c51c736b8571470c48e06d819e35951bf6fc9bde1db9be546acaf287751a314d9b7d465c2861824cc33308dba4ff518f463a5826c3518f4639b9a0dd9af9463c37e0e49ae545ec0f2506513b241a34e7944d4b3878d4a39a5137146916a0b0802e4974d2324188f254a45d344e85d234885ca6cc510f4749351356c4e6356510b44283a60ec9c4d442dd520e79c610fbd0ea7149cee0fb99e5424cf8e7b8859615f937940cc27618b90921a94fff08f867e8ae47832808fe27fea22a1e04fc719e90313e3cf8e4ce9ee24d54f8f3e394aa16495013e3c5827b894c53d1cd1a39a4f372a8a0a13aeca1e1f04d231749b792d4cb526204d1309da11d2f3d88638d4b532d49cc109bc26e31d4b530eb9c112d1d7e65fa8dd25f34a7b10597dd1e8c38a93a472316a8f8e3d1407f25289c226ca6421c8807e1f344432e48ef1) (ReplayFast.packedGroup 6 0x81b50bf3879f09427d0be427571f03b971d427d09e5af88ea5b85ebb168a20e8384ed318da28a3b48f157a8ccea75944b324084b17a6c3926c15e8b4e691324c6585308482b9486c636486582727ea3be40d560f583985260c83ba6be473b05b8739507d8265075e7f03b81bd79ecf9e54a5e6b3e793dd614d60e0e8839e6144d87361898314a8982148515b27e821e456a431796cd7e7f6498313f898178dc5b21484ad32b4970178cc4167585e1b1b499cd12cc4b28d45e038788e693dfc8fe3df5d973349d95779c3362c0832a2c98d8e1475dab03b84b244e592324687c53cdc94a3cd575b19e975915ad3fe10fa3c5137c4de15a473f7bd873d192c6ca1924fdf0928fde8f14a032a18a015e2c7f25e24a2f1648a2d418c596418590b2cd992138ac8626424b2b2ca8e2944de06a44d51bb22e91b9693c18a037a2b538bce2e8c057778f7954243d52136e3921214e9b115bdcaee6f356cb236965d28dca5a82445d725f9399133ca8628d4227175899208984ce25154c312a94c156adac6762895e7694d7b369958a35e95a956bc95e6d84c4729f8c523119e614adca864ad49472a18945434ca1e52685b61a0a3d22fb96f616d90d133fe34a91a8cfd434d5ae35ea201251c94690e500f27e8582400d14a8ed42cf0b38989373c8fe23c9645235ca8638488d68ee43830ed83826c74a03311a6291c6caa21c649ff693977676a48277d7882526bd00243e463f18f91411cec73a27f8ab608b8d9e26b900d268c0f2280859e2684ab31ce88d22ac8a06087816e89696ca4038dce26b49a3240905e4348bba2688fa9776e2268795dd702f9eb56a8e60e93c9aa1771c9227ea5dbf9719db2889463f18f8fa576cc0b602f9eb926aca061678ef697f90fa26aa31176be0d22505713237971160fccca99888a5563e48265e542f05b942d418d062162958d5fdd7f64a4560f60e9b6a0eb9ae1488d83e4889965406c94a406528b64592913f7c46e9064f1f0588fdd28bcd9e84d496731484a22598f1e28b9289535c596583482b1618829429d39a02b9319400d0028054f1b4ca80ae5024ea723794d5385d0a63414d9b23d8c563c64d97087961d316e6de7d78651258d83a6d887766da41f316791423ea9ffa3fd8fa66458bde2818d6e2a3a04e48292928838e3a3a9896207c8d9a3658e168118c5a89f57ef06981b25fb593306b993176ac0f64e75d534188f8d4a4ca8e4a45d4f2bb985569bc0ee03d93cd267c99e4d55113444819206b9a6d73cd8ea73c59432bc9d4d156c55a650493b2158939753cb0631e4fd30178fd1745c8c623c967573cde0e63b877677f593764d9cf27455d27044a1422879d1b02f87bd73ec3e26834a4b2aa8a4964ddcfa64d5d1769c819a7585cfb67481a6683489b226813d73cc1b20659a856ced7625e984065c95a1b6ce82b9653d94e682895e6865cef67481ae7585ce30c182b9735e4e623f87d65455c0b92e99690dcdc0a0dc9c9d732c8f253b5b3b0b2827a0c559c76719d6675283be62b50d74359c4262b83ae759581b6069b3a62b50cb43298416a6da9a4105cb36a383e669a5b3b6ce9d61672d9ca6d65ca71d88939432d96a0649a49381c0b6432479b37b8e06937879a0445c9b296a5d5702c3727029c41720ca567cd5c6321e92450c9c9360c98939714e2e277143f373f9dce0fc9c5d427c90242758f363ca52e72b58f363c837a8bc9c5d63cd86a0dd98d563ad8f2780877a63a58f31db877263c5c237089e1d70ed86a63d83f26255c177059e1170dc50a1b182b9706c2aa5e34b537068b51708dc720fc9d11706dc1a0df839661a5c1b71c98f20de9cc1108de1271b84226835c1774383f271b4c2f0a88c2e1ff5c0f3178135702c37a62b5bc33d59e6e261504341099d16cec1a269c5b372d99f0d6ccc3165e342f386182f16cbe1860c047ff0ac87fe666599f06d81aa683581b66798ee0699819672d9ca6925adf0aa8dd5355c5fa35584ed6a8d0b615b4097021809621e5a7b0639a7a7c95a9f27199996a6da9a60081966065a9b06781aa64d5a7b030818d699c1b66ec5a5f0bb83155ced7e25f4895e5ce5a4f5dd9339672c19e610592f0d8992d671d9c663c83b277259c70ee83b663559bb1029e1d1e5c0ba01c8795435d0d661a83ba71c50d70e8839e63c4373435839e0dc988166cdaea1029bb9667c1b60679a8517bc5ee9cb51572e49156941599b0ac82a229d59970cc9eaa9ca598730a9fbd660d53a241953565fc06e884596f1ed8111000cb8e2f4907a41f90763f0835600086fd652c07a953594776e815d650c55e2764797937810a1e587b2942593f01ca51d42fc8f242f592f08a804964ac08a9bf5923334a4f9642cb6e89953bb4ee931d637c76224b588b01c82c9621c07a922550f257950d604c0ee604587f76ea051611c27a06053bb4ee93cd60ad17a4c780f64c5517b03b9179609e45e554581303c9511587c27658757f735ba6654c9d3da4c982e650157f3)) (q (ReplayFast.packedGroup 6 0x1049a2668e895e654507356a842641c518b46297020fe8eea5d09d495c0dcf67368dd273a56ff0fe9ce95b3c1564c256bb982994e1059ad6781895e78a56630ada37d540de1271b840a758549309383a694880fd4dededa6ee9aea1029b59375cc362cb40270098dd505ac02605a417700981752b4c0262b4536b0099701434c02643453130099aa14c3c026771530b009992d4c0c02666552ff009a1810bcc0260bc52e70099b2d4b7c0265404c9b0098c99184c0261844c630098c6136ac02636a4fff0098ffd4b4c0268ae52c7009a1854a8c0268bd528b009a1fd303c0263035287009a6491c7c0261c75273009936949bc02680b48e300988e142dc02642d429700982950a3c0260a35263009a2ad494c0267e8522b0099ff1483c0267f151ff0099fdd47ac0267c151e70099ea546dc0267aa51af0099ead2cbc0262cb404b0098049469c3de988518b7669da675551872c0a065460c41e46098e20dd988d460c3a60de9cb545dd0ae7af51674599c8a0fa9d35459c41e0fe9c31458d1620ea91fd458dc120e49c5d342ddca5989c71108c422342841e1099991453d14e71c99ba759514f45384021079d99453dc8a1049c4d448dd564489d99449dd9a759842667851230e49ca9441d4920b996fd438dc7e7248412716509b2bc8af60f5802a0db503b10784266624f630ce843e43d40c300989ca03082967b280493bfcda63a44ed72719f6d384c1560568dcb009a186797413b04ea041342dc861069a2d2fdc08e0208bcf65593792cadbb210999712c8cc520af4b1b2c88b1a23188da5b84b2323788f624196cd2c6d6f223c96d12c3dcea670840e7444aff0a29a4d264caee6f942f77bc84669ca82f51aaca8625984a226486a9279d20e372491f47988fb36f832e0cd868608f857522fce2698b46ef0aa86eb0cc832a8f746e70c29f5a79080df2a7830a9034047295a41d010c0260cca37900de48e3ada3060d140270108b2a1bba5ca28390e200d802622f89e62a1804649b91263bf91b5011c0261bb90e222f8036279a62a4198ee20c5a5ca283804202b984a44140431bb90e20098ed500dc6ee7d290e200980de1baa69a3a4402701086ee7d280262c68b0e2bf803697290e27cd88fa4538a0e27992c67c9810631b8bf661680f2646404322f86ee1b99f36010910644c89f64bba5f6357889644840431bba5ca7cd891e4158ff622f89f61b98026011804200d92ee3579e662258b22459982245d4b2322f89f61bb9f3624786e64bb8d5e22590562c8909a44ca5f646b4b231bba5ca28388be27d86e646091324bba5f6357889648a491f98a88bf7d286ee1b9a5ca2a990e245889de283930e4b48a8608492ee35788be4a8a3b641490666458ee27e69262843a5f605183161d98b2a12d931122fc6e61bb92ee35782127d290e24c3a5ca2778aa6009804299e91a62259262843a5f6014815d225c61e25146ef1bb80de2478afe0098b1a22586ee2c68afe31b8f61225cc6a83b90391bbdf4a03786ee22588be2f38e124a8928649c8d6e342926e5ae8b213b5df4a3a44e132f388be2c88b2a0b39f4a4b9a2a24614bcf7c98b237d288963a448bf7d288963a49f262f3489722588fa7d2930e22f8b222bf8d8e0378b1a2c38e127c98c6e462890a7914e132258bcf23e9f4a4c388be2c88afe36380262c680424b7815e31e815268e48fb3148c5e4c29f264b748972c68afe39f8c6e7d280de47a918a22588ba24288fa31493124bf92528d28e1a187928a41448fb2a19f4a38493124bf925223ea34a3868bcd384df4a384930277a9261384ca8627d8ac241499163848ed648a5da73749da547ace7e2c68afe31b8042009815e40e491f24791e97d7df2a47745b316c84ed7d6c27a0c2a24d7cdc27a7cd80dd279df4a279930d612c0de1bb86ea9c281622ae802600d81061b9831646080f223f9f2680981be612918634988166155f4b39b8b1a2bf8c6e0098afe7d2903b0d190397d2e0ee39d80262bf83463d880de1b99f4a0c581660605f4b2c68afe31b903a83ba21e00980460108036225a5497cdc30684e5f2b1b4a21d40ec33a40e90f57c9c0de24491eb32c91e97c8c7ee3b988693dcc9f63dca62936cc62a36c5f0f8e5a44a89546671999f9d7c2df768ed5ee30b2815a8c35e4302091cd331ccc64d75e3f43c8ef578ec61a3655e371309e35598c37673050332a1861a40c4dd70f3966131fcc7e084a5c60ae884a3755da30c29d1f19e8fdd3eccfa23ec82667eca4e1338c48e3388ce51e9c4120f99d127478dd273f478f1e387a62765d9f23788d25955d977659d8e7668cd67675d977658cea3379da1765dd967644ce778e8ce633c9e41338cce233d9e3d655d956107841a65e595765584266bf59b31b286ce66c9edb7b684028855edb6b884126bf5ed3658996a100995566cd9b2192523348c9d4932ed1de43d812a0f5a72a32ea055702e4ba9259c0940ec43e10e90392afcc522af5e6b79a94097b0ca52) (ReplayFast.packedGroup 6 0x9649bc14c1c32e4c252af74083fa77852932c0832a2c78c7a477506309e830a7b14f8f75490924188f8d486c34a48683de0fe97b5486d7a60f997dd485e20692251c315286ad418d0624ed51538f78d2a0ce510b08a80492c9cb268cf5107035804943bc0d27bc8af695c43f30fc90ee709841e74150ef0fa83fa7194fdf188861e57795ee50f95d62ac937d3f6c11277098d6774950e6b24f9f359975e3b3d7661049761359cd66100841e5ed4d675f7840a5e949777bc99991b8c6e225d992606c9a4125dc1a68734643190887e35989766054c33190800e25d8c32605484f3b39d91190c6422134f1b87b988a0414f0708282020124eff13585bd3b4d86610098a9384ced23bf8e126184eff102841261a4ed3630987610098f53b3c41e7124e1310798ad377cdde7b4840e5e14ddf7b49b5a1069ae1010c2020828041375da2e10499dd306cc1a04683c9361c1220318049359cc32470887d339d0463d2903e2e38b3e1dd879e84f8bd1338d7b229d4c3347097ed2e5cb963754b3b18895d12b3d5ee579913250f4a3b6ec99721069af5284ca9a1d887ea243956e2809dda0414a0302c9dd5136d7123b39ee609984d927cc07642d4977069819a5fe46430688641213cd6606d99311c6d10a1c683ae70f480b21390ed11fc47e120471b0ee91091b8db6665c819669446c748393fd198da3e60c81a26bd447f154847d197d10604d465b3b98b6e31e46573bfa2d9083c9fa54740cb083894a48a82f203292fd191c47288846434708d6606499dd177c3d60a492e5166cb727d4456b341a46a2b345137658ce233b8ce50b6cb3e1db8b8a0b6429b144932a1a2859a4ec85124ca827a17786420c282e20b393de2aa86464e58e263a48da63e29fd282a9e72272823a0a6928a15a815a2ce9ee1191c5de144932a0c282e24ec82ce4f78aaa1279152191862a20282bd191c2ce4f7849e2a185de969921635789e227c93fa25d93c9190c59a4ec85de144932a454a01e3f786360af939631d977a18a9df5166c5124ca91521a38e821988306166863709e8e1281045df144932a18786224e586464ec459b39d9e69144c5120b88e8216645a70e39c9d166d3b214482e216985de4e5861a09d8e72502859a30c8d5e35ba5e24fe459b1669351177c5a64ec85120b88e7282386768e6940a0af8de6130822e1618d9e83645a74ec862e18c994e4e5451314485a64e5865e1778e7650245df386861e09da62a44c8a02634904e6ea8aee3578d6e3e486360f093fa0af85de0849e35169c68e2ae8e765029e6a98a91322aa905297da06a2f7a6124fe45132a18aba0b493b20c5a2a23c68da625f93fa144939638980ea56d93ed144de6241499164138f927b9827618b861a3f690223868da240c94c2973430f2848d850b8c2e2144830e52782be1a393061958e765c18f9e5b8a33658e8e1a18786424a496fa08490be169871a1b4928629c9ec5190d40208790fa1f4a0e255345a708490be1c692864ab936a388836615145135538642500949e16982e2125858a1968aaa1b1963a144a4551b1c61e48645130b88496500858a1968aaa1698a3a14486d24769d4a10683f63c1a36a736451316982e21b1864a187963a16ea10e1b8970614285125be8d6e47e4a3b0b886ce500858a0b884961699e19196c5a60b896e231d977e0549a0265e86c6679464316982e24c1830619682fe0829ce1169c2e24c18dde19085a60c18a3a7f982fe384940226f89d201c808a24c8b1a55387c25c745a7527822e5008ed25c1954e0b8868e3e796e21648d9e03ba12235c96be16996f93b4ce760b84ddf0b8865e0b8963a18795ba52786366ea82aa1b394023b48ddd56ec2e24c1827a0c1a13a38496f231696e1377ce765c14d47796871a7f38ba726e9589151e03e11e44938b9a4250b8d68a124854652782e22e9963a18b861612f86827564ba782382e1202c27a849822a3ff820a686815a24c8b1a12f9d61151c54658e82e209ea1265bc930631696e22aa822a3ff820a0569a19151e0ba0b8d68a188968a0b8949e202963a19c940212782be160827a4c186b23e98fee060a3c63f196f20f384c21519706369856a3e286524b996e20568aaa0b28b3b01d9a99151c22216086b23ea9ffa8118ff63e88f7a3678a063778d468388ba62ce8545202c2be5a2861618a82e2527849e1a284be75642e30af822e5a282e25bc95ba654961e202963a3e89ee63c7a42556ec2e25bc82be08b968a5b8961e58e82e656e9705587c49e185961d654c49e5a242e30af822e5a28632127816e0b89ee63e8880b5a286322024b871278b85653e08e0af43db0d2994e0f783da5d8594f5e983ea5d7592f453885692b591b1f189263a4588f187963d16cc28609f85b1616c0820a99f6e87e584b12995554d3d34e52f8592554582344c9421163c58e16294095d0d96210499795c0de8a4e4499f69b899d5bfddce3749e1d5aed6ba5bf9d995aec3de1049d3541cd6ba41c840e))) (q (q (ReplayFast.packedGroup 6 0x461834e14887322d39fbe37c8c2a122856a702902e21881223ae852a1d48f0515ac6d215a434f04b86d21b2834e16ac56a46345234639ef692887c50f2c35231d83776e79b2214883ca0dda52a6bf435334882e223d9525001c6d2001835215acb7215943530d4800604b84ba1b486ca46385aa15a8b6e2cc843e10e864a8c58c761a3caaa810a4560a09541192dbea6949af66c6997e6f545ab00184ba7c686d200184ba15a435300184ba1b48b5a0d4856615adc0a8c5809d159c1da0d1435300184ba661434f12ea0c67f5409f6cf9bb20fa9af5013da7a1224007013800604b86be1b486ca027431f3818101042d7ce0e49771027def60ca84ba0d480863a78f5294d8af62cc85222bb843e9bf812a0348aaa159a06a13f8f06027810a6c39b926e59b9a6e99b766e88b8e1b6853e3508c120c7410b7bd810a6ed9b1e6f69bf66e19bfa0d386da3048b92350831d042c3926c4810a6c98cd20af43537bd82ba8f68bf613f83461588b6611283525de858a2c8444b1129b9d14cc3d62bd8b1600d45230d49b9d112db8e10999650f2db9e6c8838e61543536c883926fc41db02380860ae400701386d200185163d482b9001c6ca1b4804e001812e12e86be12381da2fd84fe0d185622d98352484834e2328e326e9434f0d381090d4d4c60af8c528ac434f14e91a1076def614881da6e79bce6ee9bde6c89c026ab853a2579ef618792ee52e856653641db7bd8c52317952a07695467b592f26fb842618797ea538885281a40d72bd8aaa03541db2a8873d001cdc6013812e1af86d21b2848e1a380065e3864a6c4921210f843a16a9bbe692a50e3e1400737180064749b9e6c3843e10e84266e89a4665980aa94d9b9a33497f1001c006042853a14d9b7e6f3850238c9bd1042db166c69b2214c8aee1099b0a6568e9e90284fe2bd8852035e06a0344007371868e16a8f8641d9f1e0019b22109995a3d48e326ca40070d38ef200180aa2b98b9203590ea0f285ca5bd40d710f843a696404f04b86be1b486ca1a39f2a10f843a0138dc631580d604281da6bb9b0268f9ada14e872293d41db1a3841e6f3844a6c8410b04b86be1b486ca123868e6c492120d49ae9035c6ca1b48c5604b80d61b2812e1b4918e65b8f4d013c6d20138bcd035d8f24608c19013df2a0138e8210e843e04b84ba1b4815a15a80d6076810a0c98f4d076c7623d3884a9aa81da6bf9a566ff9bde6c89bf22cf997d076c1da6c09a3e6b69afa93da4d664241db1079bb66c49bbe6928cd25b540d77ca843a1b4804e3a0843e04b84ba0768c060358f4e212a68e0c94f4f6bd9be61079bb1301c12e7ca833210e812a013815a3d386d215a81da2aa843e12e91e63018d0a9cb4f4f27289c22559105301c83e20d800e1f1a1d244340d726d89be03541db0568aaa04a843a0cc812e12e86d2301a6f6034a06a3d38d0a20f978a20d81da012982e905a6053d3c9ca255a6060124d0b0a18e2629d4c576b99b9e1079b8d15ac12e12e86d21b28c5615a9162342a6aa714456b1b286d212e812e315856a6b9841e7789cb69aa837e734456b1b286d212e812e315856a463a6aa6bd456b10783aa0dd9cd29aa9ccd013df2a15a804d315d8f24609ae6306dada0e3983115ac12e12e86d21b2918e2f38c069bfa396020a291013ce8212e868e0139e7a555404f1b486ca1af9f2a3a08bce10e9f02507a6fe022804e10f812e1238c1a27d8c526bf9b226959bfe6f7856a2cfa211306d52e2f38c569bfa73a6e7808267c9355112c53a0d4c35216a42db70582da0fe841e70b42db74c83ea721412f3068e820b68446112843212e86d2432994a753995e2bb9a560688086264815e04b9245306c8020b6844611284321af86d24329ef6652978e5e596f643a9d4e6578aee6959bde172a5366fc8c1a3d3991d432c2da10c9f293ced85e0fe98750d8c2ba3cea0410b6c6d210c82da0d8a4a27024f3b01d91e50d8c6d20d882da11190c90b6e49e0d8844a12e86d21b29b8e6ef974e6ba9346200886621588626ec9bae0b69bb63ce8df27ef8c2261685290b6c06e0ea82d94d1c4ba31d436312e8c761b286d2547a49e4d1832e219815a498a06a00b836245a53471b48432547a49e8d893de11284ba55b8c7621588625538c723ae934653095ba0a680ee44355bb56e83ea6c08cde6bd55bb6d28cde6cf556f10c951e92784ba1af86ca084954e5e69e2e5f2a48d553d51e020832e12e96ce31d551f10c86d270282ba543cb727af54c391e9b4265d83ea9279af940ed03a5e0549f68d9e261069c8d502c8e203751674599c21500c3de678503b40e9a021069c654fec03a007815d4fbc3fa70153df60d83ea60c53cb42da10201253b312787653c6c0b23c6435f0b0a6d60b1431f0c7835d0b6ccde0b651771429175009c332009473b23487394c2caa64c2464b1929b8d361c32e3614b970cc8b954e5c3363548b2d4d4c086218815d30bc2b230b532b1679719259c622259530b) (ReplayFast.packedGroup 6 0x10d843a04aa6fe4b98aaa0c583a50b6c5060fa80da34c8d2a34e8e7a2f384ba33382da0eb833210d843a10c812a9bfa1a24b9831619843af0b684ba34e8bce39e8d2a141a21e0c583f2853a256011a3310b6c3ea0368d3a34c87c62f38e7a34a8016056808229e848a10e84460b691661de8b820eb83fe2d44b8354488f254143f334a84ba4588e6e0fc448b39e84ba0c58bce34685068538c562bc868a0db91821224a7b34a85060b08a52887843a10c8d1a34e8d2a34c83ea0368cce22b86621a29f01198c7c63d386622e08a7a6924b8340e841e46f45072f38a7234a82a20a1a21e0348af68cc8c550fac4ba2f38e7a34a8d1a0faa14261f8072044802e00c80b62aa8b820e983161a292d10e9cd2a88783a61414b8339b8d2a34e84ba29b8a7221a811e1c38c55141c43634c8d2a3468bce0b0a73238986063d19f6a1418b810fac3ea10d843a3ce918304a82a20c5a28e4b6a72940ec41e6959b225b59bf13ced832610841e61543eb70e8f3a10783ea6294bcf39e8bce12e827a34a915210ea14e4588e6e3e39039458c4ba44dce6e16f510f32c818a22c492b01e8112040892a2859d19441c1920689a0d43ac9ce0c7435f3178bb50adc2b681a8aaa902a0490adc28613f82b695585fe011835d432e6be7cc4bcf12e8d2a0c58bcd0fccf8e0fc507f0aca5dd3e1c3320f486c52b3c6221878acd3d1c6760a18e2e1b14a7b2d498ea29e4ef31888bf5374c84a64a4b270cd8b25315ce6e12e8f8e16f8d2a34c8dd210e8432315903a7bda5261e7cf463bc9cae772a5ba635879e7704f476809a7e06498e13bcc4265ff99a667f8c1667e4c57374843a10d843e12e8dd23a7812a39e8c5674892da275a72a3d14dd30fc8e9e04b43ff10e844645983fe0e593ed348c43610e9d2133dc43a0ce4c570c58c55306c8f20728eda4168989301c11227f800d2fdcf7e87a4b9373294f92bbcaee56343ff7079c8a0e5987504bcb9204b83fe1099cfd04bd9b60fe812d2e4dd0668083f67734b4f41f8fc2054991d2d1de1e1e79e052c8d42e55f4ae72b999ed169d8ae1699d491ccdd5e62b9d661e79c9d106c7326ce840e106975d2b9d70a6634a7b506816e5424a4f5029f59266c0b201248172998e0647946b7087896515bc6da01a8fd29408fbd042def604245372998a4e0b14393252834a4868ca62b9410b2c884fe145850a27089b214d87ca9288a7a26c8b22142851613f85362718e0a1ad8b9204284260ff97d25f897c65f6834a2058dd210c952e0e4976d042cb22142851613f8a7a14d899a5f7810a2d384320d245372d98eb5042cb2214297ce13f97c25dc853627189ca15b851626c8e0a2d197e604294c52e4cb22145899a5cb972638c972929ec99a2c8950e29e97265ca84125c84a7b2e48a7a5e94b9310384265ed4b4f0fe83f65ca4b23113899b02186b627089b294d99461f246b72998a4e2d382ca94d899a21580862d389222498a66298894a25589c62728a4e26c8b22486812a0b08e9e2bd8b7a03486120c5a27a18184f21358e0a2fd8b925ce97a65f197da1ad83b65524bf727189b238297b65f38b465f983b66124b9310497bd2d3ca5e293950e21ea53626c899a249850a2978a4e543887a0aa815613f85162d38b22023892225589c227189ca1f28e0a4c4853277ba0992d3c99a249921a2c8c00612f4b0f0d28ae72b997260f797212b9c3f60f897a5266c9c226c87c294a87bd25ed356554814a50947331cc9b39232cb0e0fd83e275947d739f8c751cfd9c25009a111ccd72210097151c8d1fa92b8dd21b386d31b4976a106840e70f46d367399f610099891b2dd621069c49192dd0e73e9d6117ac34a0f797ad16ec3be266442b39f842915acc7a2a98ee510ac0068f79f5e17a8c7621582de218a1aa308a0c615a8ae20f6985a16e9e2e95ea44a25e9e6e26d89ba92c842a39a85561b086ba0b89ede93945bb7d785ea001a3de86a8c220f6856a6168c762da86be16e82a205686d61939135155ccf6337855517ac00617a9f5e8f78e7e15a83da19286d614a8e52616464b00185ea951a3dd155c5561929d6d1afc56a4f5464b0fa9c5517ac6ce179c00691345ab17a85e67db456b2198c75148c15a05580490f2cd2a88743a75d5973e107974d0ddd09e8718b190d3ccea337949d04bddce0ff99f5001c6be1b484ba00188ba3a083a610f843a148834e04b9ef621c80463a78aaa2bd886a0348a6e955a0690d3c8ba2c69e8e427412f12e834e0dd82be04b86ca0e985221b48bce04a833205690b65b743771b286d21488c5604b84ba0018e820d383ca0dd86be12392121079aee14e9ad9148c3a612e80063a0834e0f2812e1b486ca30a9fbe16a43a712e80063a0834e0f2812e1af86d21b28aee0dd85aa15a9c0a0e9902e2d384890e9d8f24f797360e98c190f2c2e273583510d3cc523a0800604b84ba1b486ca0f288de24189020d395121f595350d3c6ca1b484ba04b80063a083ca22e86be0dda0c6)) (q (ReplayFast.packedGroup 6 0x7838cee758464f462864e1e991a65bf464f3ba84120f79d39179dce60fd99dd16ec8ca1cf40d73a780d690245b35d584125d345af17985ae00185b2138937a3a6a56a8e645b317985ae00185b21ae8e9e13c850a2bda6f203445b304a86d694fa27916bc0068fd8006162868e1f5458b1629bba6db840e65e458b16284265d0458b6d6841665a44bb47984ba3c144f73478d0e1d78c61078c1e292784e1078c4e27bd84e213f87d62aa82ba843a6be29282ca1b08d26078859a5e69e8213b44e300184f6138a3de43d8c2a40e87d62daa1aa4e58e8a46a8aa21c944e313d842a16282a213887d62da884230a8e9a31b939617e8e8a42e91a9138c58a0ac83061b386c20a8842a04a84f60018f9e2f585fa16b815a82892ca13886664a285b293480ba12185ba0c48e7e660a4e623782e116ecf421df45b316b8006162842a3e78bd60ac812a17e84f60aa84e20a892ca7da86ce0cd8e1216c85ba39d9ece1c6914d16ece12199815a0aa83060c481b6985877216e982e3aea2921f145bb60a805254445b335483369638d8a2e945af0018f9e16282b20a8842a2f585fa7da8a760f482aa0c183121b084f6354a73a38485ba1938b5e4e58b962e6848622686661c88f5616c80ee1bd85ad1c8dece13d464f13d858a0c480063e782b20a8842a2f585fa7daa73a16e8e120f487fe29d86c20c186ce453871a16c87c6648889a83c89ba9ae45bb0018df23a28df68398be516cc99e507913260a458b00184f610a937a35480061f58b6a219903a95a82c237ea18913dc42a3ce87d62aa8e820018c2a40e858a2988a6a17ea72a4388c1e39d8e7e13da04290f826e7ef86d264b872276e85ba25e458b1628f3a1f58aaa0018e9a139909e16c864d427c6ce951458b3ce903a30a87d62aa8006106883a7e184d642780063ce903a1f5a0421b386d22aaa43e3a08722440805239d9552501858a57351033ce87d63a08e7625e932e1629439438ce9a17e9f6d193c6d6178864e923509f5689fbd40eca722998a5a17d9f853d4cf5295945b313da06a0b080d22c585b13f7de5e7c09d1e27593a53ced9b23ce4fdb389a7293d4d0e2107840a75c4f3b00191de43d8f3a178a56d3cec00647790f604a8f9e7bc80d29ca8b16923864e66686d52b8cb3e2b84ef327e95313b3dd165994d332948aaa4914d2b82f9f99348d9ae6898ce66034d1b0a18aaa4b74c572aaa65a21e45af4c993e244c932107fdd5e0179abe982824e07fa2a616b46931a7869275f99d675d9d7a6b0a48662c4c0f6b398e677e9df677ca4866814bef04b843e28a8e91009c29219c912e00986092f9e27642786651c6c5ba1c64bcf12595452d4c48e2d491de43d8bd68d983120c184a60b884962f380525084bd704a9ef29ca99992f3c4962f3a36655583120c198220b84bcf12390f6477a73a38481b61998bce9bf808a2b6a0e52f3c48e43d91de9ce8e121278bce2d4879e2f5849e125a366555831279e4bd704a8be62fb93026668c3e3039ef12f3e07203c82992d3cb4e102841271e49770a8860625d4b834b192d12d4cd663b34b4f78984027234aef96aa7311d0c9ba1d04ae31dd8b8e2d38bd50fbc13204883ed2b3cb6a483a1aa7e186767ac4a7b2da8e9a2b886c524ac0b202e847681f848515dd0b615d484f04b84bd1e7c32a0cc91dd199d50221384121009c85198c6ca6774507767967a240964912ec156810444b2aaa085030c0c20759fe5030ce2619e9fe60309f010f2e516040412f34a812d0adca9e843412f39e812e10c84360b684ba0ad83ca0c5844a198856213f8505198c50a141c5665e782b9112c4d6440a07a142a0690adc4ba3158af614183160ad913639b8f8e11242b704b84360b69ef60348d3a0ad45070b68c562d98af604b843210e843e7bd84ba4588e6e4b68f8e03483d676e879d0fcc31639b85be3e39b8d0f2c23e348412f346812d0ebc5b6471412f39e83ca04b9c1a0b6812e3d480860f28e6e0b69ef64bb8d3234e832a12e978e0c585061f183ae08a84890ebc2da7bd84ba4588f8e3f6412f0f284ba39b83ae12e8202082812e6cc43cb34c8d3a0b69ef60f287c624a83f20b69ef634c8d3a1f1807a12e832a141c31676ea48a09e83ff1a292e50fcc2da7bd8d3234e87c639b82da7bd84ba0fc80460ffa3321428f8e47443f361f8aed0f2c4ba0b68d3a39b83ea0ca83ca080820a0fc8fde04bc2da0ca84ba122812e0aa91cd0fcc16a5bb43cb12e8e6e0f283f2199822a39e811e29c82da0ca808612284ba39e811e2958ace0b0448b09e8ffd0fcce6e34e84ba39e83f28668f8e16f8ef24ab43f30fa82da0f2808639b84ba34e9ef60ca83f20ff93fa48d96ee3f743ff2aaa6c621a43f30fa8e7a12e8e6e2b343eb19d97c90f2c4ba39b83af0eb812f3e385be04b43af9afa3310e9c2b23b99f6e1ff42db39e8bce12e85060b6808a0e983ae0c583f285383ca23e9a4d0f2c3a608a83f10ebc3ca0e9cbce0b6808a12e8e7a1418332) (ReplayFast.packedGroup 6 0x2228c820fb840e1048b950fbd1262c78426630987a72a8ae2762437706988760dd41a706983ee78c9a0d0fbc42637541a70189d921039a2d034c0d239f82e239d988e0fb40d303480061a48721034ce7e0b880d206983ef3148061069c692001a1f247640d30e185ae7bc80d230d8c3a069438f0e383fa0f79d550eeda1210591250eadf46308859a0e18e7639a874278b438f736841274143871b085ad0dec7f29d4428f8f7885647741430a0814108cc2320cb8d860a342db4bd9169094d03a438410704b90f6477812a32b8e7a3f68e7e8158106094868a0fc425332b812a3f6a05639f8e7a39a89d674883f1041ccae04b91de43d812a3f68e6e3e782da39e84663528e6a36e825234f8dd232b812a3f6846639a89ba352a0561178e7e39b812e0d68af615182864b2889a04183f10d6cd8e862a58d094cb5e9588d8e0849f0d092c12a3f681a76a78e69041ce267f49a9e0924063069830e75a80627898d16041a365069c062789830e75a9e120699a8e06d98f602c835a065c46e47741070c39d6a1e7806278984a6065846e47790fe0489bba0c182a20aa810678486921b081b67739df663d994a266a4d27318cb214ea17a0af41070189e2622781220c1a4d2345869263d829a0419dcd065c30e75a84a60189e265f79a8e06781a606598f66ee9e1268580720c482a20aa907e6b58e0e34586920a682e27738252325428b09f8049018c28a63d830e75a819e6a381aa68580620e19cc67bda5360de92350e1c28a63d830e75a81aa685819e6a3812201880860d18af24c1a175000cb3e000428b0c3806294a9e1e01e9d6a0a283462cca48a6a3838673187a23d2903e044876293f438765280610dec8022d1428b0c39d6a0de828a2b398f50a2c0620de9d6a6529cc60e282890dec37a6a39d6a0659a150dec0620de98f60e1838e75a88c243f438f018837a63d83861119cc60e39dce0189c3621343872f380860ee83867879cc6031a51a08a8d850ded886018428b94d9e1d018dc760188b420a2837a63d80b20ea8cf643d43ab5f7993e787837e0ea8796731437b0e7837a2f9428b5f780622d08bfe47790f60fb9bba17b98f61e7899a01c82aa9ce82a20ac8bd641f85fa0a2a4d22428f1917bcc7a73180622ff90f675a8b4271d805a17ba3c932ed99a17e8bd531ec0622ff8c6b11791dd17bcf3e3ca85ee318c84a303c08a8954bff0018d762d0c30e0188b4263d902e43d4be775a84467314b432d08bcf0c39d692d0c1b678440636a3830e75a806206798f517bd73278141070939ad60aa9bb9018c30e0188c822f3810602e8072477812a5f7815e214883612185ee0a882a5041cbce2d0806201c830e4778106249a7391e5c7967734bcf0c3913e75a4b430c39d6a2d49bb9018da8e2f990f6018800634d40630ce90f671d9e1e018837e2f340630ce90f610c9c767878b4268580628849cc52f9da8e685819a7844bcf10c9cc5257c95e15b4b132d793952b3c3ba0e79e1e94d9c75230c3862304a7b01ea5122bc8345230c45e731488739ba09902acb8e02a853e3da835512ec4ba924436b145836a8f78c2a86a841a1ba8e6e30a8b6a31e8aaa8628d4e2b344bb198840210399910dac36a14584ba31da1aa0f68842308966113dc9520f6833230a8b2d0dac51612e83da221836a13d48873088c2659844f71458d2612e82de0f68d1e2da8c7a218884239e96623538b2e00ca14246e436b0208b1265084f637a82aa0da44f72c28b6a86244bb0cc8c2a29e436b2c284ba0da84f521fd99a47b482b2c684be0b746cf50c882a51e469b72c9a7114ccb5e4c0939618142db04b8e6e1a682da1b3867614c852a3bfa3991b3d1de0b6812a3f68f9e1e78bd67bc8cba59885268d6802e00792624fe469b1a6800643d469b1a4a54616b46931b385ad169cbd64de4573666937914cc2aa4de42db0b690f503ec0fa0c3c00621340fb0c39ef643f90727bc80fa2fc8efa07fc136703815284f8bce67940fb2d9834600690fe14c83d62c18bfe3a18e8a36b852e81f9ef27bd9072476830e94a8dc634b95a22218642117857227488a607f88c259393aa53d80fa21f41ff1a48c0e1a685a607f98ad2e9c6221aa4b973489a31230d67e59c88c204d499b01c81222664b1f5fe99da6788ce66684aa32c08b1e31a879d267c9ba8b548cb2da9f1917ccd5a2cb45b30cc92910a9e73a2aa82a60b0828616b85b210d80d22bd8e9a949937916cc07204aa73a2aa82c20a18332498884e24a42a716b884e23285f20a9a73a16c8aaa04a85ee19d9ef117ce73a2108e9a17ca49e598973e5d184025d348cb04a83323c180b202e812a9ce892a232848516cc5b25d1497b04a8fda97748cb23284fe96a48cb2aa85ae4de8842343a3665d18d09107c41e70f47a7103980d1dfc41210997f91d7c3be94d9d991cfdce60fe9d611c9c4120fe9ab11c8d1de43f8e9e94d8b7a193471b0f798a51bdc12269e46bb6ae83de6b1468f1a38cf27a8468f)))) (q (q (q (ReplayFast.packedGroup 6 0x50642b70ad854251f98724c746d7112863e5a645430ad85421b58722371861a09ea1521c68a563c687421a188fa1c993c604b951260484aa62b47430018e911c9c0061868e1a6348d6e357827a08a87264f082124bb9a1a00f808a2e0472798a90663ed859e2e14723193a1520588dc61c68e2657f9382236859e3ec91411c6c006822a2211b5d59e61c93611b0d14a4f945431ae93c60c695fe0018fc619e92be4ae827a37184e638b8cc282681f22cb89ba9d596b50c6c0064f1822228192c24ae8d9e161861a97f862a7e2932a4a796b63e88faa3578d6a35881ea2a98f7a3fd9ffa6868a2e1508de22509fca0398b8e074806207e8c4a0c646bb161914a98a42b70ad86ba030947a45f81f1030c0de07a9f5a020830a2a7a01e1b0959a47da5ee030902678f955d1b0c0de07a9f5a020830a167a3fe2a7a3f24ac940a030862657e861a4a746bb8ff93c24c78d6e037830a07aa5ee2f7a01e4319fee4d842b71ae828638990ba08482862a582b695e82c220f9add1aed06251090620849ff6357861a39e94821f794191a4cc5e018464f001964a19396aa4ef86925ac859e1ae9476037830a07aa01e565a3f208496a51aec00659286925ac864e5aa93be2a792aa9cd95f60a18e7a5ab862207c8c525a986ab0188a0a40646931938e725aa464f001964a4ef93e64198fb62ce950917bc27a88888a285445af08788da7e4a2fd169db7256b9aa5163dd6262b8772757456b63298ad151c07201e90f507cc62207c453b0a1a695147cdc22da856a9bb451b2aa82c9140c00653c94162069339138c27a4b944bf0a191ad11dc0063b388f25b243ef7fe8faa2ce43ab0ea94be39c83ed10ac75633143ef00183aa52f8f8e16f94aa0fb82be12d842a529828638984be5e8a63223d88de52c91ca52d442b00183aa52f933252a83ee0af84b63e385be531861a41b9b8e0c2940d0fbc3aa39e94bd0eac00652a83aa503a2a25318e6e0fb442727e821e2ab43ef00182be52a83aa5038aba18884a231486aa01886268ce8c760fa8656014843e6d643ab00194aa0fb83aa529867225f94ba2ae8e6e19582be32084b62418cfd0fec00616f43ef00194aa4248006531a62a4198fb645094a90eac00652a83aa531a62a4198fb63e38b850eac97e52e89e239b8bb20af43870e185290e3e3e2922823a74843877bda609093c24e6d682aa6af43776afa60a074850274f436b47790fe62b80a205899ca0aa9abe9829b4e1439d490c9c50e118850a13c9d727379d3e6af81d22574313087a045078c1e22de83120018e9243f9f46388859a28a83461a2831607643130789ef6145a36a2aa82ca0598c55078e3de23290f5006ca5629c82c5001c01a13885ae1a480060784307319a18a14741e3146851e0aa836a43d401b39d801903ed9c60e396ba0ef83f1006c5ae0c48e7e7bd801a0c181e20c9a36a001838681e923e389887a44b80fa0ca8cca3e1a6b20d081690c9c01a0e185fd0c1c6923a78b7a2bea536021a49e0068e7e16b9ef60c182aa4bb8f220dd83aa00183fa0fb864e4d3a6fe44c83264c543fb552984a31495a90fbc4a63149d550ead4220b8913255543773a78afa7bd8b7a4bb801a16b82aa3c882b20a183061a4a536021a49e39f80060e18e265f2a6fe0ea83ee0b880520dd43ef1269dde5e8a5dd0eac01a39f80063a78afa7bd8b7a4bb85ae0aa8f221a48af294da49e12583aa314858e0af43ab448875e94498c10ddc2be0a694a28d594950c9d34e014859250341ff20c9ef243f41e339f81fe395800607890fe11b801a00181e243f85f60e184fe0b28aaa294a6ba24c837507fc01a00181e243f85fa17d838614084f213f832a39a89ba0f486c62df898207f40fb24c80f907fd0720b28aaa07f413b3a6813a550418743d91de3e785a5034df468da8c223098b0e29d401b00680d22dc87d62aaa49e5439ef629286920788d260ea8eb5034c42a001801a1f59542307836a1a481e2147401b001801a39f85ae0ac80d22f5812a81f89562528f9e042808690290ee47589360618325034c01a16b82aa034814b0fb80626ad83e66af40d31a485ae0c18e7e03483fa0188c52317814a39d8722528414b0a691320528e765ba43fb0e186920e3801a0fe824e18786921b58e765c043fb47783f2652847a11d8122332a4d10fcc3f21c698c10fcc3fa10498910fbc7261ae401b1a4801900dc77e630401b39d800643d838616b90fe0fb9ef60c1879e00680d239f83f200d8c826cd8cca222953a224942100dc5462bd8b062c58c3a00d43f343f9ef2118845e0fc83750fbc07a040835b76e8929006c006006802a00590fe43da53a0f540fb2c681a5006ccce03480061e790fe43d9ef27bd83860fba5260d1801a02383d681fa72a2c18b1603e851200da0e62aa809500dd36a39a803626e835903ee6f637c80f90fbd0f67bd90fe7bc8cce2bd8b660d083d604081320dd88ba0fc84620fb80624108cee0ee43f334c9c610fbc486) (ReplayFast.packedGroup 6 0xb480e608382b50b4c0220a1820e0609481083c0e60e180c3001802239e8e2639c9da20a18a9e0a696c652080c219380125a7a0a227195b5030c0e639e80220a69da25208e725b1859e127816e030a06252b40c339e80220399da252086326534023030802239c817636980e612882d208384ae16093827f4897e320890633f93c112bc0c239c81760398a861889905008c0e639c8176128820e008931e045c5824f9862283240c300880c252180e600882d251082863898116333871a31486221b380623cd8c75030c00633380c20c28e91030c0060b48cce74796064e08e9209e8cce0398a9e0308c5218886a90b4c2d212b81767d680de0c2808247382d212b81760c28e72039912a4b38c7e03044af039820e18a84cd0b4c0e6083862a0b484ce05d42d3039802212d820e18a8e724c794862818db23fc8fa635799169788ef651e420f04582d2557820e05d93623ac9e510b4c0060838176045802250c867a4d89e5241690aa2418cce1a88655083c116008943247d86e5008c2d203984b6008820e08b863212b817639c93ce44585864ee8fa298e9ee63a993829098f1e19344af039820e18c8ba5083c0220459361008c00603984b60458cce00881762419e52083905a42a8bc655786764478655008c0e612d811639c84ae008960656982761608f81008c0e612d811641b802255744af08780e625980e612d84ae281859e2ae82e622f821e0458cce18986325f2959247c862231481f2835806256681ea2328d4512bce720398116569844718c86b5045c0e6045844612b8baa9cd933d12bc0e6045844602ba2a205d84ae193866e82388de2b6971e533466f823938112bcdbe12b95b64e044af03986221118116039859e19b84ae823922607c95f919bd05e03944af039a2a205d8fa63ea99167fe8d0207a9ff6357a651111c66e12b830a11144af4c78116039859e12b905e3ea8ff67fe9296506466f03981160ad8dc6333a01e4c7859e089817612b866e5108e1a31f947a30297f512bc0e6186a08e51042270018aba3a44117045822611181762a180e68e8905264584ae510861a3b744af0458226039844619b8719089ce7280e9485045c0e60458e724f3a08e58184a278e411736f852e03981761d7822612b8cb632080e656d811619344af4e080e605d93e64139ee6099897e57e89062018e0e1f54227368862e09d861a386903212b95b27f09ee63e48226408475f0018cce3a4420f18b820d111e15205880e6333879605da1261938fb224d827a42184b6111875e1e844471ac9d6215e84464bd4807815a236320880619347e708b863225947df1889b591f5c62231147a34e08176849a14e19381622b988da071a49a85f479705d88da849864d1d7c61a03947474f380e61659519181c3e601840e7181827a0608006039874605d8f5e24d8c051d1c60609e81821d180e62a181751d1c00618189fe53a80e605d8f7e39b965a4e7a15a32f905641995767fe8ee2854a39205881ea06f87238cc81469af460700180e60c5800603981761c887461818dce4f490525918e6e596a5f699d964d181c00603981761c887462a18e260a1945e2aa8052810936e0b0864e3df8e2657c80ea18989c63b586064b284fe3d34747001872203981765958f5e4f4905a42a8e463a48c825714723001945e57580e605d872239b965a428a62a4139ee68a295768cc8a5629c82c27b181ea572964d1c8c006039817657596563d788cd198d00a41440e700180e65918662517939e39c801259640e7001939e198945e03987ea243a1da0588cca4d789ce56d95d639c965a4a094e9130ca8e37640e7001864e39e9656198945e4e78e72596898e3228c863208c5205b8506200926649a87221d795d63d193fe32d86762cc963636495768e6964e1649e6687584c239090c203987461f9a27d1d7c61e3e5a38638e472742fa6be4a147230018d5e35ba5e2593466339c86611b5c61e0184663001830a31f964e59680de07a939e8079576164a3f1150c62227944df150838613745430018dc60e181760ada09a273a69a0b394710e1e2a205dc006594854251f866256786324f183865b081761529349198c17682395fd150c00605d95fe0b483865b09652137c2860ebc1820ad4387001965205d95fe0a18e2636986760fa8e6e4ff846e8e68bee0b886221288c525e99a720188c768da8252202866206699d10c6caaa828864d05dc00605d947e594861a18b93c60c58f5a6ea85821a0959d05dc0065948e1a09e82d24af831a08aa1524f183865b08542167817608286d50e1c006594831a85492be1a1823e08a861a09e897e16d83ae5ad8e6e13782e212d8ffe2b484460828d820e1431b56780064f182225948582644831a3ea96c27fe897e5ada3ce54895111c6c2b6521871a39c947d1c6c64e1c894820ad94861c6943225fa08e51e944227888d51c8c0062ae931e0c5812e506811245e90d91c6c2b6521864e39c947e2a188da4c78cbe)) (q (ReplayFast.packedGroup 6 0x2ed815a2168fbe3f28fce3d98eee3cc81f607e833e74f81ce03b85e201298ae02d80be02e80b204487ba2768e5612140330c3800694d81861e780320148e0214a40533308bf900ccf423d140070a980063478b5a0a8830e00c97a61af40330018d1e2b9400700182a60a8830e00c8052091807e0d481562b997a67378fda7db43530c3a49e9ce9d0e7379d1270a83a20d4407f215893a1eca73a0d283c9014c0320a982b20aa82a20c380de2b58ada01f8052606899e7d383a61bd407f85081121d483a620a927e2189efd00cc07e39e803101fcd260c38c0a315981900cc2a600c807e044403300ca1410e9c9c22528ca61ef407f0e9807234982a240ba14276e83161d480b64b987be218807e396878d0e9c0723438d260a889b240ba14276e81120c59e8e00c83a64b940070a982a2091807200189b22b5902e8509dba044831600c8a1e1ec92e61d08d0e7a383a739483a5001c24604482460c3a49e0f082a60018d262b683da0f2c0720c78da61d040070a982b20a883ca001874a49f87be21887fd001c30e927824601c83c200188621ef83da43a40070f282460a982b20a88006850875220a927e1ffc07e7bf400792783c200143cb343824601c830e0f083c9091c2a6014830e09180521ff981a2f38c570488862022815d1ffc2b20a888563498ada89d948a329424726e8ad628383163298bce2158d2609140530088e2a0148bce21590950a9c30e6d682a66109a660eccd262b942a70c382a67bb439f38987fd0e6c39e0e692a662b439b0ec839a61a439f6359c5e0e79d49312ce12453877671a4c371dd9d5d302c0520604c076ec9bae1db9bb52ffdd62759876e75740533478051035c0d60ae45670a082860f58af61594bf73368cd27594bef63e9e0a1dd9e212f9d88272e87767304bcf1f19cf20084bc71dd8021269d8465d689a52f0d0f67c5a3dd2ecc61a32846a718886a52eac1ea0b24b9708280720ae4b9335790d12e1c8be8f1867a09e844a3078f8a1774b7b09e8e268f190ba30f8a5226ea7564834b6b7dfa17d2d1c74a00842b731482b51a9cf6e2f086a5285ca1600840cb037830a7d68a9e2528a0a3948e5a04980c920aca161ef480f04b880d001c00620a488700188852d0c0062fb4b3f0018c05141c0061414b330018bf52c9c0062e44b230018b212c7c0068db4b170018f8d2c0c0063bf4afb0019919195c0061954ae7001a3652b8c0065e44ad30019a5d2b3c00659a4aaf001a09d2a5c0067ba4a5b0018f0d047c00604740130018011294c0068264a2f001929927fc00649e49e700194f9263c00646c4983001928d0c5c0060c5496700194ed257c006597492b0019461242c00659b48d70019579233c00659948c30019671228c00659e489f00194f1226c00657748930019465222c00655f484f0019675211c006578483b00193a920cc006560481b001967d201c0065a147d700194fd1e8c006505479700194f51d1c0064e8471b00193b51bec0064eb46cf00193391adc00657b46b300194c91aac00655646a300195d91a4c0064df466f00195e5193c006487462b001946916fc00651b4587001943d137c0065a444cf001968d0e1c0065a0436700195e90c1c006561403b00e8a5a2998a7204b83062189ef68f782867e1430704b9ef600e8286061403b00183867bd803a211884e43d403b0e19ef600e812e43d841a20e403b04b83867bd9c822db803a389977500ece6e8f783ce00e86ea7208a622958ee634391fe3878e5280f8366355800630785be0c143877bd8386218812e47784af04a8fd90e1c00621883860eb884e3e743af252810a7c4438720f885e29d424709189310adc622018420f4949499060c7c600841772c0832a2c94117001943e1679319041c2921be40e79128021030c7ea8b48021014cd2673c4023045810609e802203080520398e6e06082b6581411703980220418e7a05d827a045a2be4f990663b8820e39b8182569864e85488da0588602546420f04180e609e80c20eb4117041827a00880c20398e6e06082b64f34107030931e014944200880e61868e7a05d89fa2518e6e5218d6e51e8aa6030931e03980221c68e7a05d805251089fa18689463578ca231082127be89b69a6a6720414023045802203980c2520827a0eb96c5045c02203980c2520827a014960239c811618a82be0a681821e589365c79515045c0e639c81760088052580829a27e9f0a1659515030c05200880e60309602045817636884aa5454117030802203980525808e725b1a7360a640c303980c239e936605d40c301493820878e7a05d89fa01480e64f990567fe95225334053030805239b8e2603986220a184de05d849e0b396a22aa936e193915e4198fb61d186b1014c0e6030817600881165208386014a64e0834387008969e039831b31d82d31888691083c022045948208396c636980e60a18e2603081760b38a865a780ea0c6411700880e6030817682e849e0af81160a6420f) (ReplayFast.packedGroup 6 0x7d802275780627598b3662b805648d8472200892275b80e26478afa2e28fce3718bc9017c0b6737832262b80ce757805e1b6807e002a53607d80227598086015879e1a680a204680f620089226478fbe3a581ce0558afa60b8e3d03dc0b6737869a04698ae02899ca0c880ce757807e002805a94d9d6695782aa05280f603f80fa3a783262bc847e0db40ff01f80b662b80a273780ce757805e002a53607d9d660da80fe15b812207484f274f40f762b9d5e01786da7598ec23b18e963f083763f440cf7bd800902dc07e002a53601580b6318884a374869a0678205029c00a01f97a60eb80a5016c05a00280ce03d9ef67599c9e01881963059d5d03dc00a94d807d033c062065800a015807e067869a31880a794d80b5016c07e0028056374a40a200a53601f80b61cc400b0188e12477800a1298496102819e698846e2d38c121179c120298c8d002ce123e78056053816a2e6805a002839a03d80ce008a3d637b855e0fe405b477814e0939abe05a807e0158dd27578e1201887ae00880f2016835e3d4405b2e68b5e37f8c01002cf9e477814e0939abe05a8e12710805a01f805637481aa3cb8f323bb8fce0cf81ee74fa0fe03c80221e4800907bcb9a01f8b1230f8cba07b433f6af9d5e0188f523178859093c07e0aa81ef11799c9002c0627108b4a0169d5e3e79abe06a8f2e3cc8eee3f386fe002880295781ed002c0627108b4a0169232048800a52441ef156a51906ac0629689c4105ac062477807e053846275b80563749c422d28e1201681f645390d690b9909053c07e01591de374814e00881f634b8031053ce1272780a60dc80627108b4a016807e01591de3749d5e04a8762053815e0209abe05a89721c08f5297494923c98f3248c90763d98eca13e80fe74f81ee06185c21348aea0d5416b0189c422d2805a80c414f01f8056477812a3e7883605a405701f981a05381aa0aa80620938e1247781b611b9abe7109d6e11780562d283727279f7a941424f01fa5367bd8bcd06ad84206d9b59053c14e1d8807e606806275898ee19984960f99d0e11b9e161179cbe8f28f4a40f990a94d9e0d053c07e6068062008824e0f981aa5f598ee1999bb274392360aa846e2009ad2785845e1199cbe8f28f3e3f09ef60119dfe25d885a05341ab018824e0f9849606a807e60681b6234970e3848206625984211b98fa117846630498826398c924238ea2110853e633a53632e883e2f3424f06a981a01f858e62b8c0e03c803a0a641ab1298902758416b3f68571048c24e75240c73898286202407f05a80c601f8d260489a9a06aa3de2dca3f61ba859a1d0a0c647f8ad228a41ab30a813211b83d61198655048c8ba2b6a63606a9969031da9a43f846601f858a2b69a9a43f846e04c8fda28a845e1d08122018816a01f8d2e03183960ee416b01f98ae600816a10183e2018986a6258d268da40b702d8ae50a9c12a7d08bd615942070188e120f9a40a62540b71258bce081970e02d8d260188e120f98086625812a11799ca0a88fda41f42071258bce06780b6349806210283e60a9820648d8c69081c926117820600842a76a09a8a1a69a621dda40a076c92600840e32fd9d6e33b9e2102dc0c602d8d2634e80e24de81da20d81863e782473899999076c0b634e80e20318d264de91de018914e38481863e78dd20f4839e648802231287761029d5d038ce7a03180b603881da212892600898426ed87766eb40e303180b634e81da212892600880e207dd8ae30d9d65038c0b634580c6076884a24980222fb8be620d88523498cce07d80e25c3989632e82a22bb40e30188c120388c8d081dd121dd9d0907dc0b63498605076c0c602180b634980623458d3a333a40a076876206581f672783e672541f707d9d6675b8b365b641f70f9819e8959a69076c0227cb892e2f98bee2208c12455819762b83e662540c702d8d2634e8062065802205a8d3a34980620ee877607681aa0319a09076c0c6757419701883ba2cd8cce1d881222e38bd241e9076411816b62b841660041236209c9e06a99a9031def643d40b704b8bce606807e022812202d93520ca8b7e34f80c67cba29a28387ce36d89d21d4827e08181e64a88d5232740c700e8bcd02dc12e606807e001819634f407f01f999e73b407f62b98ee06c9801019c2ba01f807692282ba02d807e01d80661ba9ec204486e21ed87b2031858a34989321d0a0423698815031de9689287423698e0a36085162f0407f01f80b70ae850a377407f01f9696119a3f501fc2ba01f90fe543a3dd01fc2ba08296961ba81320108dca01f84fe377407f7ee801614d9696031802e00a80661ba8562488816a2c58da669e8a1e2cc8e6e24d8b3d019e24e0a182820ae9776076950e0d190ce43f40530c38ae65e9403300180320c38ae694d8d66710403300c830e2b99b5900cc2aa00180620c38ae694d879e7109abe47781862d2806604a85c200c8af22d78b624c28f52985a60a7038c5e))) (q (q (ReplayFast.packedGroup 6 0x493868a17440b70328a4d014c0b60838366187805102dc0b604c418b0518ba904cc20e0d98c762b386d502dc04e09e820e0d980b6187800a036822e2aa804e09e8a2e04c81420ff41330138a2e0589a4e05c817e062820202988a203781460a682e227ea3b62368f1102dcaaa013827a083836628b81327d682ca0a682e207a821227e838602d86f21879f428a78ca104ccaaa09e833e055815a04c82f1083c20e82e804d08bc20a112420f0af804e61188a20a6820e39c82e22a188da32f87d5083c04e19e8a2e03aca4e1d0404f01380ea1d0411b2d188a903acda608b804e0b8811a03a836608382be3448299083c22e36980ea0d983122288cca046827601382e22a18a2e88d8a6a388829a27e821e90c904e4159ee63f882d605888b622b83561f589b61cd8b4622ea1c22eb820d0c4c11a09d804e0b88a8616b829903ac04e0b8822e2a1811a38995b603a88a108bc29a01382e24f9822e0c590663ed8e260fa8442450a38e379422f046804e0b8822e18b829a27e821e4f990567fe9522538422f01382e204684260a6404f013849239c84de11c82be046848608b83662a5829a2a68d9e8458f163fd9ffa0c48a167eb920a0e1422f1218a9a28b8e72137811a11c82be08b8e2619d8cc25f2a39a0a683d244b84e62cb96360e18d6e2a3990e07aa10e148a2ee228873a28581a20e683720f88b660fea291121ce7212184dd124ce722ae8b1d11cce7201384de11c84870a685a21f544730138472823836511cc11a39c804e137829a281827611c88a205ba01a036847f187800911cce722ae8b1e04682761378a0624387ea332a1da22981624978b45119ca92816445f27a84c1110c4362d042f70cc85dd04cc1320bd41e70799bb506dc1b66ec442b3b4800902dc9e202d431b200831907fc83607f43f30fc80090decaaa0de441f17a97d5050c15605044171d88935102c76228844071d8872d008c7ce00843e31ef80210f5c7c200843cb1c580210f0c91a00843bb1c280210ebc71200843a72fc80210e7cbe2008439b1c380210e5cbea008437728380210dcc752008436f1d380210c7ca1e008419f4298691013c04e823804e04682be18c8676188849e0c39d59013ce72046804e0af831e7d586320a6964215291160dca1d6799819e124404f046829a39c836e18b9642493924a00480ae585804e07c9631013c94a2828212971a75618e8376307930620f804d0dbc11a0a6821e39c836e590859e0dc86a50ddc21258d87250dccd5e35ba5e258c436f046861a9cd92fa365411b16f83720b88e72528829a0db831e0af835e04691410dcc29a0db82be40385bd0dbc29a0dc919e0db802236f8376525930e523831a16f437716f837239c94a246681f10dcc36e00883760b8874227ea08e5158b92251436f36f836e525897e0dc87410ddc5be186a08e515437316f876276f835d0dbc0f21d885be823945626a861a5288e720c58bd90dac0da0d7c62200243571d5953d0d4ca6a29b813e182423708d84e90d2c9c29c841a32488021066c1a2601819a60741a306881ae64e41936a59a1e06499010d1c68e018433f0098bd50c9c06a1c1432319285e610383de66f431f0af829a160859213742a31299005042e52a270810a0d2894e22a80220a8849e0f785065f542a32998a625ea97ae1db8ce1093def27d083ae21a4207627876e1de989907ddd2e74a877262840a31f1802207d820602898b9081c76e1de98b507dc7c60089d8e62f8772761403700d800907bc4026bc41e76be84026da41cf11a9f3106ddaf61009b6506ac2de92c876e2ff92027114197185800900dc0361df87a505ada226029a2a053c7c62f1414b1cfa5b5048c916008411b0369dad044c622187866d03fd25236a85f103ee51647940f74778c223098b062bd84f629d40e3477a3de3088c262c18af613d887d01fc1861e790f6477807e038802619c8fde0ac89a5009c27a04a815a4b1867200992d223885fa07940e30c5937901fd37a0388e7201f800a47790f63e78bd60a88e7a83ea5aa2d484fa2c5841e20b40e339c91de43d8f9e2f582aa03d407f47790f63e78bd60f4879e15180e2286807e3608daa0c7407f9ce82a20aa852a149879a32e807e20f9d25038d1de43d8f9e2f582aa03880f714a8b0214940e347790f61518f9e1e7812a2a78bd60f482a22b68fda19d8cc27da912e14c804a02f882a04440cf0a1860d02dca7e86440a73c191e9028dd821dd9d8d01fc85220d8cba0b0405f2d59f79015d8ee4419a85013cad60558212037999a3f68e4e47f8e4a394842a013400b0c3800a01f8056329894a38a88620228c7616c805e0288d1e1ca40a33498009017cb6e29087524798659016c7ca00840570158bce0028b5a016800a01f80a602897a60179b59029c00a01f970e0179841028c1b669997d6017c2a21af405b3478009015c00a349807e8c5800b01f80560028086029805a672805e0ac82a225e405b02d807e002805a94d80ce) (ReplayFast.packedGroup 6 0x1ad80b603a804e39e801605d858609ea01e08981ea0aa95ca05f8845089c0b605d8586854816209e86b603a804e39e801698a90663b882721a887221ad80b603a804e39e801605d858623ca152058a62a4198ee208942732aa82ca051822623f88da226826b2d1a699089c13279f86b105dc6b602d80ea0138e7a005a62a4148bde44c82f204c81763208caa176889905dc13205d90160b0417709a8a7256f86267a040b705d80161ad86aa02d85860b986a239e804e2ad8132164827228581a2089427339e804e916813105dc1321ad81761aa42270858272039884502dc1321648d9e19380de02d81ea8ec884505fcaa608482c905dca068ed90563fd8a86803a47279d884635781170dd937503accce089811603a8176005a2a20c6961905dc0ea045822604c81765868c5202b8fe60a6817e237960905fcb46048983d05dc226333831903ac226333811603a80fd045c22603a8dbe04c8aaa05d9172516811631484b60c482d60a78c1e0b28a6e09f817e2ee80f22408d060af90b105fcaaa28581a221b817e0eb80490a7c132045829d0b5d16e45c813205586220d781f2268944e28582d676c92290c4c1325168a060458243150801505dc226333817602b874212d8aaa04c821e0bd80f209042f728581a22b7429f07aa04e084944d0a6c22604c80ea0a694d205d94110a6c4b60a68bbe385417703a831604c821e08984b605d80f23f982431368a1258a417728581a205d81ea0aa829e090831208482f50c4caaa21b8a5e86f831236f83d627c89d90c4e1be0dc8f05090c17607a83ba024839a05f82f609089c20db91fe0de8f050bdc13248e9de6496857a81342432aa8cce09087f221d93d627289522989271090cdbe4f2417f0e68dbe090837287889da254927105dcaaa0898dbe30782d605d82f60b2844e292827e0eb804a42d817d0bdc6223148006018422703a81321ad8586087822600582e61a882720bd81322ac8a1222642f728582d62b88eaa1ac42d70eea58d09cc1ea084813208786b628188462b88a8e97b827240780f27b982d62918c5289842d704c821e9c982d622681622d19eb5089ccce08942f307aa5ee084884503accce14b891e1a180e90b8d5f22369bb21a59b65046c7ea04642bf1f48fea1e1421735b893e3679e668758e4243080da1da86f222387360f5409b9108216437a46e0f280990a6cff67fe9295067c04e0e9822d04cc1324e6869206780ca4d6822a0a693862aa801644682be8a8931a09ea1520b282db266835d04cc13208342bf067801607a8212572938d0a6c19e00582ce1a4419f04c816f39e804d04cc69233381320c6938504cc29a4c686923338c5218882be4d68dbe08a816e0058ba68a886264e6897e4e39e628638132416416f1a48622018835e4c68aaa4468e72067816e0b6894a58d8a0a4379db247993d50b6d39a1a486224e38d6e38e8ada43e8fba117416f4e68692188835e446899a21885229718a024e39e2e4e28d6e05b9a910afc6921f993190a6d11a1a4829a0058e7229380b64e686261a1938e35b8cfa188a5e50a6c69212d827a2aa911a2ae8906032935a85481622a1822a2b281460b2820a122427709e8315098cb4622c81bb32c804d062ca862af417f0dc89d9032c62205f80ca17586ba005417f00589fa088858205f80ca2a9827a1b7837625f82124dd82ca9638d5e05186f20ee818a5868a864f992b623c881d062cf72005417f005817e403931905fc17e00587e27a4939905fc97e032413342a817d032c132032417f311a26a3838c8228a4133160857e4cd40cb00580ca403938d032c016127a531005c016537402b04b804d005c02a03280160fea152058827a19b939216580ee12a9846588811209d95d1005c02a062817e005402b032963e19b94520c580ad005c02a00580ca58f866e4e484aa49084e2854862604c9569062c18a040801e0828b9601c807a9af831645a82da191a151062c0ca19b939216580ee12a98aa04b8741032c66e4e4859603b80ca514821e25f962e27b83ee09840cb09e8da619b939216580ee12a80ca55a823e39ba15201381620a68faa3eb82767fe8eda588825612c81ba2d181ea0c7814650d82c9032c27a19b939216580ee12a984639b962201380ca2378aaa2ce8faa3eb9ffa3b6825606281c90a6c66e2ce939109dcfaa3eb9ffa3b6825607181ba07a88c6051851a584422f0f08b460f8420f39b804d032c0ca0c6961104cc58247040ff0c69445032c9fa1608542013405303b859606e86ae0588626748404f013868a013813285480fe03282e20a689fa014820e22e88f2236822e58996d22ec835e310921508bd846013420f0138132854816203282e20a6a17e4198ee2014849e0da81c504cc0ca0b8829a014900e0af40ff032804e09e88be8f18e2604c98463308e2e0f386565d6846e39587420c082f608e8f0603f8b860d08c2e31d8f6104cdd1e01340cb013830a0379f5a0209da2473804e0cd8332)) (q (ReplayFast.packedGroup 6 0x82820207082020829e5e0aa9d2206d9d2210e81d2748833a4619a4d074c32a69341cf28a8741003cb1a24c800d071c9020f541c304b81b71bb9a4d066c4224818f620d341935eb97b633597b9062c182008a29a412417b19d801105dc82638d414f2b780022408a1504ccd7a004410f2df840503fc19a06440ab01c9f3a919409f26f89d20f8406b23a88fe2334003000806a027400301a9b3e6ec800226483f6928997294d80aa218a47d02adbe2613814e6f5406b01a80aa013812e000406b01a8a3902accce01a8b2a8da9be501ac00210e9a52000843210f9bea5d49b1a01a8c2a3a6812e10d85c231d9f467ef88ca6f182526f8a2966fb9b8235080a901adbe63d3a5366f88cd200a40036d98052000806a47b937a06d88fe04380fe7c6410f00081b64de806a2d68b6e0798c061db81ed01ac00201480e601991ee4de84a606d849e0cc8e9a0138b26279828600e8866236871e22740030148066927806a00080626f99b9e1a7810e03989e69278906236a536013880e227410f927a5367bd91bd000c066000a5367bd841230140ff12780cf39e89e5000c06600080cd039ca9e2858add033e5361049bb5000c052019a49e2eb8cee032a44e7bd84621049bae6ec9b12204800101ac4f2019a49e03980ca01a850a9d280ce073a541033db8a0189b4603380eb173801101ac4120399bb66de9bb22cd850e1429aaa0749ef66aa9bae4bc88120c94053913806a01480e794d8065037c4d6004406b014937a30a8d1e7ef40531259b6a01492d66c1837e6b8a4a203780526da9b060df9ae21439b726d68e326db4053037805213c80ea0398052037806a31c8a7a7bd8962016831e0fe406b1709aa66d481d214b84c63dd9ef61438eae6d885a601a81f9014c0e60cb9b5a037960e02e80fe15385526d480b601485c600483ce37780720a5823601240ff02e97469448b0a03f813213b801e0778ba204383f904cd74691385f617e8dde4de9f6e65040ff9448b062bc80ba2e7832e1b180eb6d49b5a004a44e171845a6d740e7037850a58380ba8f840df03a80de6da9b560ef80e660e40df7b780de927806503ac0ea0e09b9a0e29b0d03adb6a7a69b55039d94a7b740df03784126e783b66fc40cb14480c9037db8e0ed9bb5032cd3e01340b717485fe00440536f29aee0e89b5d005c3a60134013004836a037401302d8012083813200580ca01483aa03784b644e816285480de12d8132005890679490663b881ca05190567fe89fa014831650482ba087a0b1014c01203980ea4198ee201440eb4f98131014c13203780ea03f88f2236827a27e84aa16580ca3ed8ebe548825608681ea01481460b28aaa558a12658240ff27e84aa165a17e2da905641986267fe8ee254886020868fd503acaba004897e04c80de165831603f85b603a94d6114831d03fc0ca04c95663c2942903ac59636b85b6535974a03a40df03786a204c80b600586b203b80fe03781521a840ff1258c1903ace062e58101037c0de02d8015037c1321ac80ee27e830e125a3b64198ee2037845206288fe1d998ba01381463498035037c13227e8aba8ed905a42a90663b886b2125830e03b801203286aa0c780de01389061e281ca2eb81460789499037c0de05880120c7813227ea3b64198ee21ac84960c380ee0e981da00ea1a20f8818222683722368102072807a1b240df004831e04c89fa8ed90663b886b212580ee76a81c601388da0e9803a08b8899032c0ca39e801603a813227e80de8ed40eb08980c9039ce7200540df4159ffa40d86b1032c04e04c80b600580ca2a183c61ac40b739c801304c80b6037801203f84460134013037817602d80128a88e7a005401303a91e2037813202d817601381c200495623f9817a03981f255941c302d80de05da2a200540df03780ff04c80b605d859e2818e7a4008015037c17602d81321678a0603a804e03f942a05e80de090417b04c80b603a817616781ea813821255940ff013817602d813203284b69168a16070829e04c80b605d80ca01384b69168a1607080fe05e88f6237944651287ea2d1a28105ec17602d813203284b69168a16070916e2a781f251392560399efa9638ffa43c817a51140ff013813202d817691680ca12d8a1607081a203f41c32a7859e7d6830a03781462b781ea22e825e3c09ffa3b68faa0708a321ab417703a80b6496957203281761b9945905dc0b603a957205d80b603a9572089ce7a0324177013844604c40eb05d822658680b604c825a0059e4e414991603a842e8cc417702d825a005a2a204c80b605d825a0058a0608994468ed9052645842e047426b2d183c28d142270898016096ce7a03ac0ea01342272ae80b605d831608980ea01381da09a825a516962a04b82e1096c0b661c8131089caba04c831602d89fa03ca3ea4159ffa08982ba07a8256096859e0879459089e3ea4198ee205193b105dc0b604c88fa1a18a4e00589fa8ed90663ed91422ce859e53940b7) (ReplayFast.packedGroup 6 0xc89020bd80e27bd9f8100cc2be1fb8aaa02381e6666814d006c0f60438aaa0a3827e0ef8b5a0ea82ea0b883120c684a6015808e073803200686824204033043814a015808e241811200c9935052c10e03d83be0c4814a02389b227083922c3841e25381c5052c0f60438b5a0ea83120c68aaa015808e0a3837a09f827a05280c285c89021d68522079414b06380b211f40f7015808e03d90fe080887503dc10e1298aaa015808e05580f60cb81920a9807d015c056043c02a043807e00ea5360a440570528056074830e0efa53601f41d301583be240808e21c83ba1ea830e129808e43d803619081ae11b99e633599e9015c05607481fe2d682e20ba830e2c3839d07fc30e43f4057015830e03de53647740570c38b5a0c482ea07f82be2108866218890202380c6015833603d8a260e3a52a27083d5052c08e129830e5eb83b60b7814a0ca8b660b882ea0e743b70c3808e0ef83b606943bf2d683810edc08e0c3a53619942ef0bb800d091ca160f84013091801107bccce07b41e733381e5078c1e200443b33339ca5093c5c2093410b3338109074ccce07440cf3338931013c0ce013426b09a804d073ccce07343530d480110a9c5c20a943970e5804d08bc22e01340333338031044c5c204443af203804d0eaccce41a43a72de80110e8c9a6004439f34680110e6d5c20044027009801100ec03a013438f16a8011041c106004438b5d680110e1c012221804d061c5c206143833339f190dfcf86004436f1708bd50dadd1e0044367443804d0d8d0ca004435b7cc80110d5c3ea004423708d80110d3d152013433f33385990ceccce7d1433746580110cbc5c281f432722f80110c6ccce7d4431333391850bfe5aa00442fb56d80110bcd12e00442eb333a0c50b8ccce5e642d73338acd0b1cc9a01342c318480110afccce7ef426f333826d0abe1a2013429f17095410a6ccce8da42972ab80110a4d5a2013428f333a0dd0a1c5c245a42838f1801109de5560044273013871e004425f1fd804d096e33201342572968011090c5c29cc423b294801108ce5f600442278238011087e0fa004421b82b8011082c5c23a642031709ef107fd1b600441fb3898011076cd2e01341c3349804d068cd160134167343804d050ccae013413b319804d043cd1e01340d31828011031c286004409719a8011023c30e0598aaa0318096034a0420b2808e00e887a07f831619c800d023c13a0c3816603190f62aa80d20b2808e02584161fa984621e8142043413b0c3816603190f62aa80d20b2809607687420c78da645d40d3059830e03190f67bd8a35025c30e05980c643d8aaa06880d229b8a360258b7e1018ada61440d30598ada81040c73498aaa0c381661ba80c62b6a24e91581c20a0813a0d89776166a515031cd261d08d262aa81660c380d20a3841a031977604e9f863078316394800d034cda601384a65e6a0c61ba8b72034a36a4da958a09e853a004831690841670c3885607e818695081fa215830e08681862128166082879e20d921a6668e4e0808e52148847a08a8a79086c1fa0c3885601fa5428cb420b07e81c1080c30e0d688524b2a732399a51507ec1fa0808452068420308082860c388561e788362148e26289820a0f4821a0a18cc219da39a294926e13c90ad086c9c64b2420b0a18e26215830e48692c9081c0b291942030c3885601f41fb0a188560c381fa3e78e264b241fb0a1815a055830e215879e20d81fa07886720038b820bf8afe2558cba0fa41fb07e8ada0c541fb94d88520a182c207a830e21281fa24481da2588052127850107ec04e1298286215830e8cb974612b92c9070c1c200241f731486d507bdfbe84c8181010c00a02883de01041e712ea36a0c841e319c82924fc92e5066c8727bd8199075c39e01341b77d8801106cd85209d817d050caa60c582c504bc3c201340ff19e801103acfc600440b715a98c1020c30e020409334e804d020d8aa02498da06c80825ff40430108181024d8aa0ec98aa6388412635408363598aa10a841292798e1015c4be004404308181f5006dce67589d4212f80e9003d846020812e02480b67d689322c6808201081b608e827a8f8800e00682fa01580fe44482ae172801289b83520829e9e029401b7d682ea115801a07340b701082aa238833602d4083010809205082aa02088e208c847a32b8aa1050c0428f790fe2dc809206d89ca09e80660ab9f3d010c1b608e80420c383322388a4e02481b627489be05080760e3414330c98de24c8d2634b90f67bd8059024c1b608e823e07589ca024833618d82ea3c1837a3558141077c3ce00441c31878011024c1b627589d227289be09e81c20be82aa0c2830e1bb81de02492fe0de814230e803a1d0a13245d90f5077c27a07082fa0c382aa2aa81b608f89ca077837a050a2ea86f8c3a34980c639392ea4268c6d077c27a07082fa0c386ee06d823a3c141d30ca91860ce41c306d82ea18d833202d41b77979d22))))) (q (q (ReplayFast.packedGroup 6 0x8c7803e27e80062a18ac64159ffa036a73a2509072201405b006868a0039846083827a00a803e27e80062a18ac64159ffa05b81fa0da83560e180ea0d4838a07681c232e89ba27390ba43da29a01690720368942201407b006802a00f89fa2a18ac64139ee605b8316000812e01ea28a07e83560e181c204f89c6019937a59880d501ec01a00f89fa0018a862b190523fb892a194889101dc8d640d896501cc31e005949901bc3960758b2d012c12e0984007001816e00a849e012831608c86166d6404b006816e00181b200a8aa6252827a0e881421a28242065848201c801305c815d001c622006801200f820e01b93e64198fb6012800654b406f006816e00196e5012d5d200f4007127830e0b4815200199d1004c35e006804a036803e167801238689aa18f8135007e15240b801e922404b00f859e1b0801a00f816e0c580ae371919207c865d004c03e1678dc6004806e0a080fe00a804a0fe86d1012c01a012a31e476406f06d80de08680960bb8361004d8460a0801a04f836a0e28011009e64200940532d1836500fc20e006806e014803e1d188f201d8d5e4bb93761bc807a027407700680521c6803e9a4874501bc01a00f80521d18a8223c871a27d8ac2414a67620e4053014803e0b3801a4d04053014820e006803e4f88f9a98a40530b3803f0838076020806e05b9146014801a2a9894a36f868617ba1527dc800e9af803e910910901dc01a014808208f806e05b94064f686fa45193f635b808a3bd90e643e8dbe1a1a1520998fba0588a8a40486f201d93ea2319db690087363209e01022c05209e8082025800e08d821a05b86fa45181060b6a6bd020c05202080fe006816e4f68a925019372367a71e01b86fa97f93f60229375020c01a05b93da2a494064dc8d9e9c7806e1be8052003808297f93f67be808b3578d2a6444083006805205b94064dc8d9e9c793da1be91460e993f635b8082482406f05b94061be89ba01b83764fd808a4dca71e367a5fe08e408b014827a023800e02282ca26f830205b86fa451822a0b6408b05b806e0dd93f62779406295825a006816e35b93da1be808a4dc408f023867e014408f189816e01b83764fd89de501937205b86fa1278d6e3fc406f014827a05b840a2a9808e0b2806e1be409f26e816e08e408f05b8212102408b7fb808349d90c501ec9ae9b7407708b812e2d18396075825e0b18075014c16e0c5807a00a805101ec16e0c5802a12787dd014c0521b340778aa8b2d01bc35e013c01a02a40430108629012c50a13c8361010c01a01088cd011c31e06740430b984cd007c01e01e80769af825a0fe828500ec01a0c884ba8c781a500bc01a00a80522598662262402711481020dc83e1006c30e023802e00ea1be009801a04e829e0df802e059801b023802e0068041009c08e00b801a009804305080c9009c02e00e801a0238026028a4a200b83da0d3800618780c607e9f6d009c02e05b808e12780260ca83321e789820b7816623f88da03089fd009c49e2aa802e00e816e006808e01181822f38042103861e0318272012802623f88d22134027023801a0098169012c02e00e8aaa023801a0118bce18780c609c81821278496227804e1e888d20204047127849600b816e2798046023802e00ea1be01b80b2063827a012a48a01bc08e00b803a86f8aaa05b808a21b8a4a64d9ec201d861e01b408b011849e125808e00b803a86f815a22788da02781e2022409f023802e00ea1be2aa861e0019c9a199806209383e6743408b1e8808328f800101bc1e20c5405f01e807212e404b01d8449011c08e00b803a2aa87ea011886e05682060ab4047023802e06e80c100bc08e129805e00b89023149d9100bc08e017804600b9ef6199402f006805e00b804633a9ef6453402f012808e006805e032802e04a832e011808a031846e046846a118883e217879e0d184a676497b672a9d7a0e68a762379d46398853e15d8622222404b01780467bd91dd011c08e006805e0328046726804a07d8e5e034404b017808e129801a028a20601180ca1e7802e04a832e11a806e0bc804901bc08e00680a202f809d017c02e129801a023886202880a602f809e02384a6006802e21880a202980ba02c80820a689020a89c4a7609a762659ca201b805e93a40a700b808e129801a21880a201c808204a8312012802e255808208282520bf408300b808e129801a21880a201c88660c4808206a83da0b7a4b2155809e0dc8e4e049828a7db409f006808e09183e20c7875d020c02e02384a60068862028807221088660c4833a0cf810a03e9f2100bc4a6006808e02081e600ba3de16e833e2dc8cde67aa52606b98c500bc08e2aa80820798902006838230a8b6e07b826e86f922e292809e01d9ec208080a600b80be0b082460c540a72aa86ea0294083006808e066405703b8081006c30e00640330bb8315006c10e03d83be0068b0e94d83d9006c10e03d8b5a0ea83be0af8aaa023801a) (ReplayFast.packedGroup 6 0x3805a01280568b3400300a8001001c002001800a048805a01180620058616022400b016830e0018002008804e0119d91001c006009805a0028e720c9801e0d5813201f81de0d08081009c05a009800a25f8e72206832600b801e04c807e360806641c402f0028e7201681fa031801e05e827601f402701680260228009009c00200b8aba009808500bc00200c80720028aba369802d00cc00226290523fb802605180321bc806e20840330aa82b2051800a962803200d806e015830e56a4037000800a369805e0be88c100cc002051898a4148026357808d002c0020058046016800900bc2fa01e400b00080220158011000c00a000401f07e84420d540070168005000c00e000805a015804a004c30e8b3400300b80162a18042000801e00d9826004401f014802e007897e00fa34a4198ee2004807603b8162072a15205183160ae400300b801e005897e00fa34a4148bde2788a8607a896a00b801e0058da625f803e8d290567fe8d5e2a181ea004806a000831e5268e0a00d857a024400300b801207a801e03c801a804915a000822200e8032854803501ac97e00f801e8d2905a42a8bae01a40930888ef1023c046119408b36982f9021c07a000400707d8005006c01a0ec8005020c01a057407b001801a033407776a800501ccd9a001406f001801a0b5406b1e28005019c01a8a6405f8308005016c01a3a38005015c4a600140531268005013c4a2001404b3148005011cc4e0014043006896500fc01a04d403b006892900dc01a235402f00688cd00ac8e6001402723b8005008c8f6001401f2418005005c75e00140130068745003c00600688f62418e8e24088de22e800a233895e2a780e62858e7207d87460c2890a03181fa24a821e2ad88d6164821604d809a42e817e1fe815d002c01a0018e8e0ad400700f800e357800a27e8896001816e004831608c4007006800a00f89fa8ed9052004800e35780060059e5624a4017002803e27e800e3578896006800a00f89fa8ed904e7b98006007862657c94ae0588016257802a012401f006800a00f89fa8ed90520038d5e007801a002803e27ea3b64159ffa05b80120c5800e357800642281ea9d2835a037801601d401f7958135004c20e004401700f800a27e8a862b190520038d5e79540130028012798800e35780160079e49005c00a0049e624159ffa3fd8015007c0120029e624159ffa3fd88f2005c01a00f800e35780060058909004c01a00f800a001816e004847685f90523fb801e230865204d401f05b800e25281b2362801a09e800e0c3851e3a7807d004c01a00f800a27e800e3578006004890a2a18ac64158ff67fe80177ae8965004c03e002800e357800605b898a4158ff600481b22019e668498831004c01a003800600f801203680f203b812e2d1825e0058b7625b8d7e008898e01b401700183d60dd8795004c146002898a4198ee223c81be0728162005848e00280120124017002814626290663b888f206f81620138049002c01a001816e233800e357803e0548a92317820e1338042002801611d884e90d87da31690c605d9e6638381060c1400b006800605b88ce3178152002800e357804e40a81b22064017001816e083804204b8051002c20e001816e133803e002a71e27983fa015400b05b82260448009003c00600f816e003802e20689e603b8016009822608384ce0078d6e04498fd009c01a005803e003800605b89e603b802e20688ce0c5804201c8452256401705b800e001830600f89e603b802e206801635c84cd005c01a00e830e05b800e00189e600b831e005802622e8476062804613283ad009c01a003800605b89e6125830e2338152317802e00d805a0178026764405b006830e61f81c26794037003800605b89e6125830e00f80ee00d403b006800e001816e27984960c3803e03b806a114803762e81c202d402f00f803600b80f204540370068aa615ea14900bc2120068aa6001816e00388ce00f89867be86f20dd806a1e08ffa805400f003802b114802a004c01a00f80f205b800601a89fa2a18ac64198ee200480367a1802e62e4037006816e001806a00f80f2004800a100840e61b81be00bd8de058816e0c581a2070834a00d83f2384812a0db80860784013002800260e81c21049855003c01a001816e083800e11d88f209a8a6a004811e2354013006820e001800e23c890a00f89fa2a18ac64158ff6803811604d400f006803e27e80062a18ac64148fee004802e611800e2358652222400f006802e1a2800e083803e27e80062a18ac64198ee2414991605b8296854811e058a6be0519e7e9b7896500bc16e0c5800204b8012083800600e8b2200b825500ec01a05b831600081c2024803a01992364de403b6959a4a1049a41004c01a01e98461a2814200a805a000803a004813e0924013006803a0b792e20218011016c07a1a2800e083814200a852e016808a020847a29e847d022c1c2061408311f801a9bea29a)) (ReplayFast.packedGroup 1 0x5a012805600280060008011002c0060068009001c006005805a015804a003807a0c39d91005c30e)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z581:=zu 11 0 [9,27,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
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
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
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
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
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
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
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
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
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
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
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
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1661:=zu 31 1 [30,15,63] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1670:=zu 31 1 [27,15,63] (by decide)
  have Z1671:=zu 31 1 [23,15,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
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
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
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
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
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
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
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
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2477:=zu 47 1 [45,63,15] (by decide)
  have Z2480:=zu 47 1 [43,63,15] (by decide)
  have Z2481:=zu 47 1 [39,63,15] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  intro h8 h16 h22 h62 h64 h76 h78 h84 h87 h90 h94 h126 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31622 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 37 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u22 Z1106 22),(R (zp true [11,47,55] [] 0 0 (by decide)) u76 76),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1943,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z1943,Z1943⟩,⟨(R Z2678 u84 84),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(m.conC 6 (by decide)),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1342 90),(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u8 Z2068 8),(zp false [3,30,39] [] 0 0 (by decide)),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2865 u64 64),(zp false [20,27,39] [] 0 0 (by decide)),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [26,38] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1514 u94 94),(zp true [28,35,55] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk43.2.1.1.2.2.1,(zp false [5,27,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u128 Z3096 128),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R Z776 u111 111),(zp true [41,59] [32] 0 1 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1755,(zp true [41,55,59] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 44 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u87 Z1179 87),(zp true [14,28,35] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1979,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z1979,Z1979⟩,⟨Z2734,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z244,(R (zp true [11,47] [16] 0 0 (by decide)) u76 76),Z244,Z244⟩,⟨Z1383,(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),Z1383,Z1383⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [5,6,53] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk49.2.2.2.1.1,(zp false [23,24,39] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [28,47] [16] 1 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u87 Z1600 87),(zp true [28,55,59] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk45.1.2.1.2.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R (R u62 Z3182 62) u64 64),(zp false [51,53,54] [] 0 0 (by decide)),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R u90 Z929 90),(R (R (zp true [11,19,37] [] 0 0 (by decide)) u76 76) u84 84),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨bk43.1.1.2.2.2.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 51 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u87 Z1198 87),(zp true [14,35,55] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1996,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z1996,Z1996⟩,⟨Z2787,(zp false [17,39,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z344,(zp true [14,35] [32] 0 1 (by decide)),Z344,Z344⟩,⟨Z1419,(zp true [26,31,41] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨Z2205,(zp false [5,17,20] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨(R u90 Z2987 90),(zp false [23,33,39] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [31,38] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u127 (R u87 Z1616 87) 127),(zp true [31,41,55] [] 0 0 (by decide)),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨bk45.2.2.1.1.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(R u128 (R u127 (zu 63 1 [62,47,31] (by decide)) 127) 128)⟩,⟨⟨Z994,(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),Z994,Z994⟩,⟨Z1859,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1859,Z1859⟩,⟨Z2574,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z2574,Z2574⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 59 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1254,(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),Z1254,Z1254⟩,⟨Z2051,(zp false [3,23,53] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u127 (R u87 Z2831 87) 127),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (zp true [19,38] [32] 0 1 (by decide)) u84 84),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1466,(zp true [26,41,55] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(zp true [35,47] [32] 0 0 (by decide)),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u128 Z1661 128),(zp true [35,47,59] [] 0 0 (by decide)),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R Z2457 u16 16),(zp false [9,23,30] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 3 0 (by decide))⟩,⟨⟨Z1042,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1042,Z1042⟩,⟨Z1885,(zp false [24,53] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨Z2647,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),Z2647,Z2647⟩,(zb 33 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 38 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1110 22),(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1955,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1955,Z1955⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (zp true [11,26] [32] 0 1 (by decide)) u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1349 90),(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2078,(zp false [3,39,54] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨(R u128 Z2871 128),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [26,55] [16] 1 0 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1518,(zp true [28,37,47] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u62 bk45.2.2.2.1.2.2 62),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.2.2.1.2.2 62),(R u62 bk45.2.2.2.1.2.2 62)⟩⟩,⟨⟨(R u78 Z819 78),(zp true [55,59] [32] 0 1 (by decide)),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1770,(zp false [3,39] [40] 1 0 (by decide)),Z1770,Z1770⟩,⟨bk113.1.1.2.1.1,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 47 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u87 Z1183 87),(zp true [14,28,47] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1984,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z1984,Z1984⟩,⟨(R u62 (R u22 Z2749 22) 62),(zp false [17,23,53] [] 0 0 (by decide)),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R (zp true [11,55] [16] 1 0 (by decide)) u76 76),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1391,(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),Z1391,Z1391⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,9,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk113.2.2.2.1.2.1,(zp false [23,27,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z581,(zp true [28,55] [32] 0 1 (by decide)),Z581,Z581⟩,⟨Z1604,(zp true [31,35,47] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk109.1.2.2.2.1,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u128 (R u127 (zu 62 1 [63,60,30] (by decide)) 127) 128)⟩,⟨⟨(R Z958 u23 23),(R (R (zp true [11,19,55] [] 0 0 (by decide)) u76 76) u84 84),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u22 Z1212 22),(zp true [14,41,47] [] 0 0 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2020,(zp false [3,20,23] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R Z2810 u23 23),(zp false [17,53,57] [] 0 0 (by decide)),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z354 8),(zp true [14,47] [16] 0 0 (by decide)),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1423,(zp true [26,35,37] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk43.1.2.2.2.1.1,(zp false [5,17,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2999,(zp false [23,39,53] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [31,47] [32] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1626,(zp true [31,55,59] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,(R u128 (R (zl 63 1 [61,59,55,47,31] (by decide)) u126 126) 128)⟩,⟨⟨Z998,(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),Z998,Z998⟩,⟨Z1869,(zp false [20,51] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 59 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1279 u26 26),(R (zp true [19,28,37] [] 0 0 (by decide)) u84 84),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u8 Z2056 8),(zp false [3,24,39] [] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2841,(zp false [18,51,53] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [19,55] [16] 1 0 (by decide)) u84 84),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1477,(zp true [26,55,59] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3067,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨Z724,(zp true [35,59] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R u128 Z1671 128),(zp true [37,38,55] [] 0 0 (by decide)),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u128 Z2477 128),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),(R u128 Z2477 128),(R u128 Z2477 128)⟩,(zb 7 1 (by decide))⟩,⟨⟨(R u87 Z1083 87),(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1889,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1889,Z1889⟩,⟨Z2651,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z2651,Z2651⟩,(zb 34 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 41 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u22 Z1114 22),(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1966,(zp false [3,6,39] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,20,23] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2086,(zp false [3,51,57] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z2879,(zp false [20,30,53] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [28,31] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u62 (R u22 Z1534 22) 62),(zp true [28,38,47] [] 0 0 (by decide)),(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R Z2294 u76 76),(zp false [5,33,39] [] 0 0 (by decide)),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u127 bk109.2.2.2.2.2.1 127),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u127 bk109.2.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.2.1 127)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1778,(zp false [5,23] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 10 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u87 Z1187 87),(zp true [14,31,37] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1988,(zp false [3,17,23] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨Z2763,(zp false [17,27,51] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z300,(R (zp true [11,59] [32] 0 1 (by decide)) u76 76),Z300,Z300⟩,⟨Z1407,(zp true [26,28,37] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨Z2176,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,⟨(R u62 Z2947 62),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [28,59] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u127 Z1608 127),(zp true [31,37,41] [] 0 0 (by decide)),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨bk109.1.2.2.1.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(R u127 (zu 62 1 [60,58,54] (by decide)) 127)⟩,⟨⟨(R u87 Z979 87),(R (zp true [11,26,35] [] 0 0 (by decide)) u76 76),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1837,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1837,Z1837⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 21 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 55 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u22 Z1216 22),(zp true [14,55,59] [] 0 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2038,(zp false [3,20,51] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2819,(zp false [18,23,39] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R u8 Z360 8),(zp true [14,55] [32] 0 1 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1433,(zp true [26,35,55] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk43.1.2.1.2.2.2,(zp false [5,18,23] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk107.2.2.2.2.1.1,(zp false [23,53,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z699 78),(zp true [31,59] [32] 0 1 (by decide)),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1647 u64 64),(zp true [35,37,59] [] 0 0 (by decide)),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk109.2.1.2.2.1,(zp false [6,51,57] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨Z1002,(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),Z1002,Z1002⟩,⟨Z1876,(zp false [23,27] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [15,27,54] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨(R u8 Z148 8),(m.conC 1 (by decide)),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u90 Z1286 90),(R (zp true [19,28,55] [] 0 0 (by decide)) u84 84),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2060,(zp false [3,27,53] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2847,(zp false [20,23,33] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [26,28] [16] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1503,(zp true [28,31,41] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk43.2.1.2.1.2.2,(zp false [5,23,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R Z3077 u64 64),(zp false [27,39,53] [] 0 0 (by decide)),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(zp true [37,55] [32] 0 1 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [37,47,55] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 7 5 (by decide))⟩,⟨⟨(R u22 Z1098 22),(R (zp true [11,37,59] [] 0 0 (by decide)) u76 76),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨bk45.1.2.1.1.2.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2660,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z2660,Z2660⟩,(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 42 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u87 Z1175 87),(zp true [14,26,35] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1972,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1972,Z1972⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [11,37] [16] 1 0 (by decide)) u76 76),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1361,(R (zp true [19,38,41] [] 0 0 (by decide)) u84 84),Z1361,Z1361⟩,⟨(R Z2099 u72 72),(zp false [5,6,23] [] 0 0 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u128 Z2884 128),(zp false [20,39,53] [] 0 0 (by decide)),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [28,38] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1578,(zp true [28,41,55] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk45.1.2.2.1.1,(zp false [5,51,53] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u62 Z3176 62),(zp false [33,39,57] [] 0 0 (by decide)),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [11,19,26] [] 0 0 (by decide)) u76 76) u84 84),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1782,(zp false [6,20] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨Z2522,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 48 4 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u87 Z1193 87),(zp true [14,35,37] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1992,(zp false [3,17,51] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨(R Z2783 u86 86),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u87 Z340 87),(zp true [14,28] [16] 1 0 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1411,(zp true [26,28,59] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨Z2201,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z2201,Z2201⟩,⟨(R u62 Z2963 62),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [31,37] [32] 0 1 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R u87 Z1612 87),(zp true [31,38,41] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk109.2.1.2.1.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(R u128 (R u127 (zu 63 1 [62,59,47] (by decide)) 127) 128)⟩,⟨⟨Z990,(R (zp true [11,26,47] [] 0 0 (by decide)) u76 76),Z990,Z990⟩,⟨Z1850,(zp false [18,53] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 55 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u8 Z1220 8),(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2047 u111 111),(zp false [3,23,30] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u87 Z2823 87),(zp false [18,27,51] [] 0 0 (by decide)),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u8 Z369 8),(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u90 Z1440 90),(zp true [26,37,55] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u127 bk107.2.2.2.1.1 127),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u127 bk107.2.2.2.1.1 127),(R u127 bk107.2.2.2.1.1 127)⟩⟩,⟨⟨(R u78 Z712 78),(zp true [35,41] [16] 1 0 (by decide)),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R (R Z1651 u16 16) u64 64),(zp true [35,38,59] [] 0 0 (by decide)),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,20,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 0 5 (by decide))⟩,⟨⟨Z1006,(R (zp true [11,31,55] [] 0 0 (by decide)) u76 76),Z1006,Z1006⟩,⟨Z1881,(zp false [23,51] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨Z2633,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),Z2633,Z2633⟩,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 61 2 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1335 90),(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u8 Z2064 8),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2856,(zp false [20,23,54] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨Z474,(zp true [26,35] [16] 0 0 (by decide)),Z474,Z474⟩,⟨Z1507,(zp true [28,35,37] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk43.2.1.2.2.2.1,(zp false [5,24,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u128 Z3089 128),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R Z772 u111 111),(zp true [38,55] [32] 0 1 (by decide)),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1731,(zp true [38,47,55] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.1.2.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 9 4 (by decide))⟩,⟨⟨(R u22 Z1102 22),(R (zp true [11,38,59] [] 0 0 (by decide)) u76 76),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨bk109.1.1.2.1.2,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2671,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z2671,Z2671⟩,(zb 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 38 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u22 Z1107 22),(R (zp true [11,47,59] [] 0 0 (by decide)) u76 76),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1944,(zp false [3,5,30] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨(R Z2679 u84 84),(zp false [17,18,20] [] 0 0 (by decide)),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u90 Z1343 90),(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u8 Z2069 8),(zp false [3,33,39] [] 0 0 (by decide)),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2866 u64 64),(zp false [20,27,53] [] 0 0 (by decide)),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [26,41] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1515 u94 94),(zp true [28,35,59] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk43.2.2.1.1.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3098,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z806 78),(zp true [47,55] [16] 1 0 (by decide)),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1756,(zp true [47,55,59] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 44 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u87 Z1180 87),(zp true [14,28,37] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1981,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Z1981,Z1981⟩,⟨(R u62 Z2736 62),(zp false [17,23,33] [] 0 0 (by decide)),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z247,(R (zp true [11,47] [16] 1 0 (by decide)) u76 76),Z247,Z247⟩,⟨Z1384,(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),Z1384,Z1384⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2916,(zp false [23,24,53] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R Z559 u76 76),(zp true [28,47] [32] 0 1 (by decide)),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1601,(zp true [31,35,37] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R (R u62 Z3184 62) u64 64),(zp false [51,53,57] [] 0 0 (by decide)),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R (zp true [11,19,38] [] 0 0 (by decide)) u76 76) u84 84),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1807,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1807,Z1807⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 51 5 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u87 Z1199 87),(zp true [14,35,59] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2006,(zp false [3,18,39] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2790,(zp false [17,39,53] [] 0 0 (by decide)),Z2790,Z2790⟩⟩,⟨⟨(R u87 Z345 87),(zp true [14,37] [32] 0 1 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1420,(zp true [26,31,47] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨Z2206,(zp false [5,17,23] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R u90 Z2988 90),(zp false [23,33,51] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [31,41] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u127 Z1617 127),(zp true [31,41,59] [] 0 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,(R u128 (zu 63 1 [59,55,47] (by decide)) 128)⟩,⟨⟨Z995,(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),Z995,Z995⟩,⟨Z1862,(zp false [20,30] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨Z2575,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 59 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1275 u26 26),(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u8 Z2053 8),(zp false [3,23,54] [] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u87 Z2832 87),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (zp true [19,41] [32] 0 1 (by decide)) u84 84),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1467,(zp true [26,41,59] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3052,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),(zp true [35,47] [32] 0 1 (by decide)),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1668,(zp true [35,55,59] [] 0 0 (by decide)),Z1668,Z1668⟩,⟨(R (R Z2458 u16 16) u64 64),(zp false [9,23,53] [] 0 0 (by decide)),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(zb 3 1 (by decide))⟩,⟨⟨(R u22 Z1051 22),(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1886,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z1886,Z1886⟩,⟨Z2648,(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩,(zb 33 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 38 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u22 Z1111 22),(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1962,(zp false [3,6,23] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,18,39] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (zp true [11,28] [16] 0 0 (by decide)) u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1353 90),(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2080,(zp false [3,39,57] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R u128 Z2874 128),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u90 Z505 90),(zp true [26,55] [32] 0 1 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u22 Z1521 22),(zp true [28,37,55] [] 0 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u62 bk45.2.2.2.1.2.1 62),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.2.2.1.2.1 62),(R u62 bk45.2.2.2.1.2.1 62)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R (zp true [11,14,19] [] 0 0 (by decide)) u76 76) u84 84),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1772,(zp false [5,17] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 47 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u87 Z1184 87),(zp true [14,28,55] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1985,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z1985,Z1985⟩,⟨(R u22 Z2750 22),(zp false [17,23,54] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u78 Z282 78),(R (zp true [11,55] [32] 0 1 (by decide)) u76 76),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1392,(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),Z1392,Z1392⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk113.2.2.2.2.2.2,(zp false [23,27,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z586 u16 16),(zp true [28,59] [16] 0 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u127 Z1605 127),(zp true [31,35,55] [] 0 0 (by decide)),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨bk109.2.1.1.1.1,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R u128 (R u127 (zu 62 1 [63,58,54] (by decide)) 127) 128)⟩,⟨⟨(R Z959 u23 23),(R (R (zp true [11,19,59] [] 0 0 (by decide)) u76 76) u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 54 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u22 (R u8 Z1213 8) 22),(zp true [14,41,55] [] 0 0 (by decide)),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2021,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2021,Z2021⟩,⟨(R (R Z2813 u23 23) u63 63),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩,⟨⟨(R u8 Z356 8),(zp true [14,47] [32] 0 1 (by decide)),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1430,(zp true [26,35,38] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk43.1.2.2.1.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk43.2.2.2.2.1.1,(zp false [23,39,54] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [31,47] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1627,(zp true [35,37,38] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk109.2.2.1.1.1,(zp false [6,30,39] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 0 0 (by decide))⟩,⟨⟨Z999,(R (zp true [11,28,55] [] 0 0 (by decide)) u76 76),Z999,Z999⟩,⟨Z1870,(zp false [20,53] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 59 4 (by decide)),Z139,Z139⟩,⟨(R u90 Z1281 90),(R (zp true [19,28,38] [] 0 0 (by decide)) u84 84),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2057,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z2057,Z2057⟩,⟨Z2843,(zp false [18,53,57] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1489,(zp true [28,31,35] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,23,30] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3073 u64 64),(zp false [27,30,53] [] 0 0 (by decide)),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(zp true [37,38] [32] 0 1 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1672 u94 94),(zp true [37,41,47] [] 0 0 (by decide)),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u128 Z2480 128),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R u128 Z2480 128),(R u128 Z2480 128)⟩,(zb 7 2 (by decide))⟩,⟨⟨(R Z1093 u86 86),(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1890,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z1890,Z1890⟩,⟨Z2652,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z2652,Z2652⟩,(zb 34 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 41 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u22 Z1115 22),(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1967,(zp false [3,6,53] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2087,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z2087,Z2087⟩,⟨(R u128 Z2880 128),(zp false [20,33,39] [] 0 0 (by decide)),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [28,35] [16] 0 0 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1572,(zp true [28,38,55] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.1.2.2.2.1,(zp false [5,33,53] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u127 bk109.2.2.2.2.1 127),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R u127 bk109.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.1 127)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1779,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1779,Z1779⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 47 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u87 Z1188 87),(zp true [14,31,38] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1989,(zp false [3,17,27] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨Z2772,(zp false [17,27,53] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z302 8),(zp true [14,26] [16] 1 0 (by decide)),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1408,(zp true [26,28,41] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨Z2177,(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩,⟨(R u62 Z2952 62),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [31,35] [16] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1609 87),(zp true [31,37,47] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(R u127 (zu 62 1 [60,54,30] (by decide)) 127)⟩,⟨⟨(R u87 Z980 87),(R (zp true [11,26,37] [] 0 0 (by decide)) u76 76),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1840,(zp false [17,53] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 55 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u22 (R u8 Z1217 8) 22),(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R Z2043 u111 111),(zp false [3,20,53] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u87 Z2820 87),(zp false [18,23,51] [] 0 0 (by decide)),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u8 Z363 8),(zp true [14,59] [32] 0 1 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1434 u26 26),(zp true [26,35,59] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk43.1.2.1.2.2.1,(zp false [5,18,27] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u127 bk107.2.2.2.2.1.2 127),(zp false [23,53,57] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.1.2 127),(R u127 bk107.2.2.2.2.1.2 127)⟩⟩,⟨⟨(R u78 Z702 78),(zp true [35,37] [32] 0 1 (by decide)),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1648 u16 16) u64 64),(zp true [35,38,41] [] 0 0 (by decide)),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 0 3 (by decide))⟩,⟨⟨Z1003,(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),Z1003,Z1003⟩,⟨Z1878,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1878,Z1878⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨(R u8 Z152 8),(zb 61 0 (by decide)),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u90 Z1287 90),(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2061,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z2061,Z2061⟩,⟨Z2850,(zp false [20,23,39] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z455,(zp true [26,28] [16] 1 0 (by decide)),Z455,Z455⟩,⟨Z1504,(zp true [28,31,47] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,23,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3078 u64 64),(zp false [27,51,53] [] 0 0 (by decide)),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z750,(zp true [37,59] [32] 0 1 (by decide)),Z750,Z750⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [37,47,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 9 0 (by decide))⟩,⟨⟨(R u22 Z1099 22),(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1913,(zp false [51,53] [40] 1 0 (by decide)),Z1913,Z1913⟩,⟨Z2662,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z2662,Z2662⟩,(zb 35 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 42 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u87 Z1176 87),(zp true [14,26,55] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1973,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1973,Z1973⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1362,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Z1362,Z1362⟩,⟨(R Z2100 u72 72),(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2885,(zp false [20,51,53] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [28,41] [16] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1584,(zp true [28,41,59] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk45.1.2.2.1.2.1,(zp false [5,53,54] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R (R u62 Z3179 62) u64 64),(zp false [39,51,53] [] 0 0 (by decide)),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,19,28] [] 0 0 (by decide)) u76 76) u84 84),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1784,(zp false [9,20] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 48 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u87 Z1195 87),(zp true [14,35,38] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1993,(zp false [3,17,53] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨(R (R Z2784 u86 86) u126 126),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z341,(zp true [14,28] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1412,(zp true [26,31,35] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨Z2202,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z2202,Z2202⟩,⟨(R Z2970 u26 26),(zp false [23,30,33] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [31,38] [16] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u127 (R u87 Z1613 87) 127),(zp true [31,38,47] [] 0 0 (by decide)),(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [6,23,39] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R u128 (R u127 (zu 63 1 [62,59,31] (by decide)) 127) 128)⟩,⟨⟨Z991,(R (zp true [11,26,55] [] 0 0 (by decide)) u76 76),Z991,Z991⟩,⟨Z1853,(zp false [20,23] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.1.1.1,(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 24 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 56 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u8 Z1221 8),(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2048 u111 111),(zp false [3,23,33] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u127 Z2827 127),(zp false [18,27,53] [] 0 0 (by decide)),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u8 Z372 8),(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u90 Z1443 90),(zp true [26,38,41] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,20,27] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.1.2.2.2,(zp false [24,30,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z715 78),(zp true [35,41] [32] 0 1 (by decide)),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1657,(zp true [35,41,47] [] 0 0 (by decide)),Z1657,Z1657⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(m.conC 5 (by decide))⟩,⟨⟨Z1007,(R (zp true [11,31,59] [] 0 0 (by decide)) u76 76),Z1007,Z1007⟩,⟨Z1882,(zp false [23,53] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨Z2639,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z2639,Z2639⟩,(zb 31 5 (by decide))⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 61 3 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u90 Z1336 90),(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u8 Z2065 8),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2859,(zp false [20,23,57] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [26,35] [16] 1 0 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1509,(zp true [28,35,38] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u128 Z3090 128),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R Z773 u111 111),(zp true [38,59] [32] 0 1 (by decide)),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1742,(zp true [38,55,59] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 11 0 (by decide))⟩,⟨⟨(R u22 Z1103 22),(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,5,20] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2675,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),Z2675,Z2675⟩,(zb 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 38 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u22 Z1108 22),(R (zp true [11,55,59] [] 0 0 (by decide)) u76 76),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1949,(zp false [3,5,39] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R Z2680 u84 84),(zp false [17,18,23] [] 0 0 (by decide)),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R (zp true [11,19] [32] 0 1 (by decide)) u76 76) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1347 90),(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2076,(zp false [3,39,51] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2867,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [26,47] [16] 1 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1516 u94 94),(zp true [28,37,38] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3102,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z807 78),(zp true [47,55] [32] 0 1 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1768,(zp false [3,20] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1181 87),(zp true [14,28,38] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1982,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z1982,Z1982⟩,⟨(R u62 (R u22 Z2743 22) 62),(zp false [17,23,39] [] 0 0 (by decide)),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩⟩,⟨⟨(R u8 Z251 8),(R (zp true [11,47] [32] 0 0 (by decide)) u76 76),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1385,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1385,Z1385⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,9,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z573,(zp true [28,55] [16] 0 0 (by decide)),Z573,Z573⟩,⟨(R u127 Z1602 127),(zp true [31,35,38] [] 0 0 (by decide)),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 Z2312 45),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 (R u127 (zu 62 1 [63,60,58] (by decide)) 127) 128)⟩,⟨⟨Z936,(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u84 84),Z936,Z936⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 54 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u87 Z1200 87),(zp true [14,37,41] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2017,(zp false [3,18,51] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2793,(zp false [17,51,53] [] 0 0 (by decide)),Z2793,Z2793⟩⟩,⟨⟨(R u87 Z346 87),(zp true [14,38] [32] 0 1 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1421,(zp true [26,31,55] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk43.1.2.2.2.1.2,(zp false [5,17,27] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u90 Z2992 90),(zp false [23,33,53] [] 0 0 (by decide)),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [31,47] [16] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u127 (R u87 Z1618 87) 127),(zp true [31,47,55] [] 0 0 (by decide)),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨bk45.2.1.2.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R u128 (zu 63 1 [59,55,31] (by decide)) 128)⟩,⟨⟨Z996,(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),Z996,Z996⟩,⟨Z1863,(zp false [20,33] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 27 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 59 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1276 u26 26),(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2054,(zp false [3,23,57] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u127 (R u87 Z2833 87) 127),(zp false [18,39,51] [] 0 0 (by decide)),(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1468,(zp true [26,47,55] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.1.2.2.1.1,(zp false [5,23,24] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3056,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3056,Z3056⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(zp true [35,55] [32] 0 1 (by decide)),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R u128 Z1669 128),(zp true [37,38,41] [] 0 0 (by decide)),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(zb 3 4 (by decide))⟩,⟨⟨(R Z1068 u23 23),(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1887,(zp false [27,53] [40] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2649,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),Z2649,Z2649⟩,(zb 33 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 38 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u22 Z1112 22),(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1964,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1964,Z1964⟩,⟨bk49.2.2.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [11,28] [16] 1 0 (by decide)) u76 76),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2081,(zp false [3,51,53] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨(R u128 Z2875 128),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z512,(zp true [26,59] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R u62 Z1523 62),(zp true [28,37,59] [] 0 0 (by decide)),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1774,(zp false [5,20] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 47 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u87 Z1185 87),(zp true [14,28,59] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1986,(zp false [3,17,18] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R u62 (R u22 Z2752 22) 62),(zp false [17,23,57] [] 0 0 (by decide)),(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩⟩,⟨⟨(R u78 Z291 78),(R (zp true [11,59] [16] 0 0 (by decide)) u76 76),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1394,(zp true [26,28,31] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2155,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,⟨Z2942,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z587 u16 16),(zp true [28,59] [16] 1 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1606 87),(zp true [31,35,59] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk109.1.2.2.1.2,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R u128 (R u127 (zu 62 1 [63,58,30] (by decide)) 127) 128)⟩,⟨⟨Z960,(R (zp true [11,26,28] [] 0 0 (by decide)) u76 76),Z960,Z960⟩,⟨bk107.1.1.2.2.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 54 5 (by decide)),Z87,Z87⟩,⟨(R u22 Z1214 22),(zp true [14,41,59] [] 0 0 (by decide)),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2026,(zp false [3,20,33] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2816,(zp false [18,23,27] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z357 8),(zp true [14,55] [16] 0 0 (by decide)),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1431,(zp true [26,35,41] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk43.1.2.2.1.2.2,(zp false [5,17,53] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨bk43.2.2.2.1.2.2,(zp false [23,51,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [31,55] [16] 1 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1630,(zp true [35,37,47] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk109.2.1.2.2.2.2,(zp false [6,39,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(m.conC 0 (by decide))⟩,⟨⟨Z1000,(R (zp true [11,28,59] [] 0 0 (by decide)) u76 76),Z1000,Z1000⟩,⟨Z1873,(zp false [20,54] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.1.2.1.1,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 30 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 59 5 (by decide)),Z141,Z141⟩,⟨(R u90 Z1283 90),(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u8 Z2058 8),(zp false [3,27,39] [] 0 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2844,(zp false [20,23,27] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [19,59] [16] 0 0 (by decide)) u84 84),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1490,(zp true [28,31,37] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [5,23,33] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R Z3074 u64 64),(zp false [27,33,53] [] 0 0 (by decide)),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(zp true [37,41] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [37,41,55] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u128 Z2481 128),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩,(zb 7 3 (by decide))⟩,⟨⟨(R u22 Z1096 22),(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨bk45.1.1.2.2.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2653,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z2653,Z2653⟩,(zb 35 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 41 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u22 Z1118 22),(zp true [14,26,28] [] 0 0 (by decide)),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z1968,(zp false [3,6,57] [] 0 0 (by decide)),Z1968,Z1968⟩,⟨bk113.2.2.1.1.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [11,35] [16] 1 0 (by decide)) u76 76),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R (R u90 Z1359 90) u94 94),(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2092,(zp false [5,6,17] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨(R u128 Z2881 128),(zp false [20,33,51] [] 0 0 (by decide)),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [28,35] [32] 0 1 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1573,(zp true [28,38,59] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk45.2.1.1.1.1,(zp false [5,39,51] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1780,(zp false [5,53] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.1.1.1.1,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 48 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u87 Z1189 87),(zp true [14,31,47] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1990,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1990,Z1990⟩,⟨(R Z2781 u126 126),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u8 Z305 8),(zp true [14,26] [32] 0 1 (by decide)),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1409,(zp true [26,28,47] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨Z2178,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2178,Z2178⟩,⟨(R u62 Z2957 62),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨Z618,(zp true [31,35] [16] 1 0 (by decide)),Z618,Z618⟩,⟨Z1610,(zp true [31,37,55] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk109.1.2.1.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(R u127 (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) 127)⟩,⟨⟨(R u87 Z981 87),(R (zp true [11,26,38] [] 0 0 (by decide)) u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1841,(zp false [18,20] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 55 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u8 Z1218 8),(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2044 u111 111),(zp false [3,23,27] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 Z2821 127),(zp false [18,23,53] [] 0 0 (by decide)),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u8 Z365 8),(R (zp true [19,26] [32] 0 1 (by decide)) u84 84),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1435 u26 26),(zp true [26,37,41] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk107.2.2.2.1.2.2,(zp false [24,27,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u78 Z708 78),(zp true [35,38] [16] 0 0 (by decide)),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(zp true [35,38,47] [] 0 0 (by decide)),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zb 0 4 (by decide))⟩,⟨⟨Z1004,(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),Z1004,Z1004⟩,⟨Z1879,(zp false [23,33] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨Z2626,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),Z2626,Z2626⟩,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨(R u8 Z154 8),(zb 61 1 (by decide)),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1292,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),Z1292,Z1292⟩,⟨(R u8 Z2062 8),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2852,(zp false [20,23,51] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z459,(zp true [26,28] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1505,(zp true [28,31,55] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,23,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u128 Z3079 128),(zp false [27,53,54] [] 0 0 (by decide)),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z755,(zp true [38,41] [32] 0 1 (by decide)),Z755,Z755⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [37,55,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 9 1 (by decide))⟩,⟨⟨(R u22 Z1100 22),(R (zp true [11,38,47] [] 0 0 (by decide)) u76 76),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨bk109.1.1.2.1.1,(zp false [53,57] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2666,(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),Z2666,Z2666⟩,(zb 35 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 42 4 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u87 Z1177 87),(zp true [14,26,59] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1975,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1975,Z1975⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,20,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1365,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),Z1365,Z1365⟩,⟨(R Z2101 u72 72),(zp false [5,6,30] [] 0 0 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u128 Z2886 128),(zp false [20,53,57] [] 0 0 (by decide)),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [28,41] [16] 1 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R Z1594 u23 23) u63 63),(zp true [28,47,55] [] 0 0 (by decide)),(R (R Z1594 u23 23) u63 63),(R (R Z1594 u23 23) u63 63)⟩,⟨bk45.1.2.1.2.2.2,(zp false [5,53,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R (R u62 Z3180 62) u64 64),(zp false [39,51,54] [] 0 0 (by decide)),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨Z883,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u76 76) u84 84),Z883,Z883⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.1,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 51 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u87 Z1196 87),(zp true [14,35,41] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1994,(zp false [3,18,23] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨(R (R Z2785 u86 86) u126 126),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z342 87),(zp true [14,31] [32] 0 1 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1413,(zp true [26,31,37] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨Z2203,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2203,Z2203⟩,⟨(R u90 Z2976 90),(zp false [23,30,53] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [31,38] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u127 Z1614 127),(zp true [31,38,55] [] 0 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2329,(zp false [6,23,53] [] 0 0 (by decide)),Z2329,Z2329⟩,(R u128 (R u127 (zu 63 1 [62,55,47] (by decide)) 127) 128)⟩,⟨⟨Z992,(R (zp true [11,26,59] [] 0 0 (by decide)) u76 76),Z992,Z992⟩,⟨Z1856,(zp false [20,24] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 57 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u87 Z1236 87),(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2049,(zp false [3,23,39] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u127 (R u87 Z2828 87) 127),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (zp true [19,35] [16] 1 0 (by decide)) u84 84),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u90 Z1452 90),(zp true [26,38,55] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u127 bk107.2.2.2.2.2.2 127),(zp false [24,39,53] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.2 127),(R u127 bk107.2.2.2.2.2.2 127)⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),(zp true [35,47] [16] 0 0 (by decide)),(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨(R u128 Z1658 128),(zp true [35,41,55] [] 0 0 (by decide)),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨Z2435,(zp false [9,20,53] [] 0 0 (by decide)),Z2435,Z2435⟩,(m.conC 10 (by decide))⟩,⟨⟨Z1008,(R (zp true [11,35,37] [] 0 0 (by decide)) u76 76),Z1008,Z1008⟩,⟨Z1883,(zp false [23,54] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨Z2645,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),Z2645,Z2645⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 61 4 (by decide)),Z161,Z161⟩,⟨(R u90 Z1337 90),(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2066,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2066,Z2066⟩,⟨(R Z2861 u64 64),(zp false [20,24,53] [] 0 0 (by decide)),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [26,35] [32] 0 1 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1510,(zp true [28,35,41] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk43.2.1.2.2.1.2,(zp false [5,27,33] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u128 Z3091 128),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R Z774 u111 111),(zp true [41,47] [32] 0 1 (by decide)),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1748,(zp true [41,47,55] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 11 1 (by decide))⟩,⟨⟨(R u22 Z1104 22),(R (zp true [11,41,55] [] 0 0 (by decide)) u76 76),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2676 u84 84),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R Z2676 u84 84),(R Z2676 u84 84)⟩,(zb 37 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 38 2 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨(R u22 Z1109 22),(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1950,(zp false [3,5,53] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨Z2681,(zp false [17,18,27] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (zp true [11,26] [16] 0 0 (by decide)) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u90 Z1348 90),(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2077,(zp false [3,39,53] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨(R u128 Z2868 128),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [26,47] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1517 u94 94),(zp true [28,37,41] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3105,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z813,(zp true [47,59] [32] 0 1 (by decide)),Z813,Z813⟩,⟨Z1769,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1769,Z1769⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 47 0 (by decide)),Z35,Z35⟩,⟨(R u87 Z1182 87),(zp true [14,28,41] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1983,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z1983,Z1983⟩,⟨(R u62 Z2748 62),(zp false [17,23,51] [] 0 0 (by decide)),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u8 Z260 8),(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1388,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1388,Z1388⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk113.2.2.2.2.1.1,(zp false [23,27,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z579,(zp true [28,55] [16] 1 0 (by decide)),Z579,Z579⟩,⟨(R u87 Z1603 87),(zp true [31,35,41] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R u128 (R u127 (zu 62 1 [63,60,54] (by decide)) 127) 128)⟩,⟨⟨(R Z957 u23 23),(R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u84 84),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 54 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1201,(zp true [14,37,55] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2018,(zp false [3,18,53] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R (R Z2809 u23 23) u63 63),(zp false [17,53,54] [] 0 0 (by decide)),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R Z348 u72 72),(zp true [14,41] [32] 0 1 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1422,(zp true [26,31,59] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk43.2.1.1.1.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R Z2993 u126 126),(zp false [23,39,51] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [31,47] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1625,(zp true [31,47,59] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,(R u128 (zu 63 1 [55,47,31] (by decide)) 128)⟩,⟨⟨Z997,(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),Z997,Z997⟩,⟨Z1867,(zp false [20,39] [40] 1 0 (by decide)),Z1867,Z1867⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 8 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1278 u26 26),(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2055,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2055,Z2055⟩,⟨Z2840,(zp false [18,39,53] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨Z406,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),Z406,Z406⟩,⟨Z1471,(zp true [26,47,59] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,23,27] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3061,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3061,Z3061⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),(zp true [35,59] [16] 1 0 (by decide)),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨(R u128 Z1670 128),(zp true [37,38,47] [] 0 0 (by decide)),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(zb 7 0 (by decide))⟩,⟨⟨(R u87 Z1082 87),(R (zp true [11,35,59] [] 0 0 (by decide)) u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1888,(zp false [27,53] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2650,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z2650,Z2650⟩,(zb 33 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 41 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u22 Z1113 22),(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1965,(zp false [3,6,30] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨bk113.2.2.1.2.1,(zp false [17,18,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.2.1.1,(R (zp true [11,28] [32] 0 0 (by decide)) u76 76),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2083,(zp false [3,51,54] [] 0 0 (by decide)),Z2083,Z2083⟩,⟨(R u128 Z2877 128),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [28,31] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u62 (R u22 Z1528 22) 62),(zp true [28,38,41] [] 0 0 (by decide)),(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨bk107.2.1.1.2.2.2,(zp false [5,30,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u127 bk109.2.2.2.2.2.2 127),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u127 bk109.2.2.2.2.2.2 127),(R u127 bk109.2.2.2.2.2.2 127)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1775,(zp false [5,23] [40] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 47 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u87 Z1186 87),(zp true [14,31,35] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1987,(zp false [3,17,20] [] 0 0 (by decide)),Z1987,Z1987⟩,⟨(R u62 (R u22 Z2754 22) 62),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (zp true [11,59] [32] 0 0 (by decide)) u76 76),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1395,(zp true [26,28,35] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨Z2175,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,⟨Z2946,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z588 u16 16),(zp true [28,59] [32] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u127 (R u87 Z1607 87) 127),(zp true [31,37,38] [] 0 0 (by decide)),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨bk109.1.2.1.2.2.2,(zp false [6,17,23] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R u128 (R u127 (zu 62 1 [63,54,30] (by decide)) 127) 128)⟩,⟨⟨(R Z962 u23 23),(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨bk107.1.2.1.1.1,(zp false [17,23] [40] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 21 1 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 55 0 (by decide)),Z88,Z88⟩,⟨(R u22 (R u8 Z1215 8) 22),(zp true [14,47,55] [] 0 0 (by decide)),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2032,(zp false [3,20,39] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u87 Z2817 87),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u8 Z359 8),(zp true [14,55] [16] 1 0 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1432,(zp true [26,35,47] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk43.1.2.2.1.1,(zp false [5,17,57] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [23,51,54] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z698 78),(zp true [31,55] [32] 0 1 (by decide)),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1636,(zp true [35,37,55] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [6,39,57] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(m.conC 1 (by decide))⟩,⟨⟨Z1001,(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),Z1001,Z1001⟩,⟨Z1875,(zp false [20,57] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨(R u8 Z146 8),(m.conC 0 (by decide)),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u90 Z1284 90),(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u8 Z2059 8),(zp false [3,27,51] [] 0 0 (by decide)),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2846,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z2846,Z2846⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [19,59] [32] 0 1 (by decide)) u84 84),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1491,(zp true [28,31,38] [] 0 0 (by decide)),Z1491,Z1491⟩,⟨Z2242,(zp false [5,23,39] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R Z3075 u64 64),(zp false [27,39,51] [] 0 0 (by decide)),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [37,47] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [37,41,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R Z2483 u111 111),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R Z2483 u111 111),(R Z2483 u111 111)⟩,(zb 7 4 (by decide))⟩,⟨⟨(R u22 Z1097 22),(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨bk45.1.1.2.2.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2654,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z2654,Z2654⟩,(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 41 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u22 Z1119 22),(zp true [14,26,31] [] 0 0 (by decide)),(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z1969,(zp false [3,9,39] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨bk113.2.2.2.1.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1360,(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),Z1360,Z1360⟩,⟨(R Z2097 u72 72),(zp false [5,6,20] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u128 Z2883 128),(zp false [20,39,51] [] 0 0 (by decide)),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [28,37] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1575,(zp true [28,41,47] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,39,53] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [30,39,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,14,59] [] 0 0 (by decide)) u76 76),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1781,(zp false [5,57] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨(R u113 Z2521 113),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 48 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u87 Z1190 87),(zp true [14,31,55] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1991,(zp false [3,17,39] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨(R (R Z2782 u86 86) u126 126),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u8 Z309 8),(zp true [14,28] [16] 0 0 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1410,(zp true [26,28,55] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨Z2195,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z2195,Z2195⟩,⟨(R u62 Z2958 62),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [31,35] [32] 0 1 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨(R u127 Z1611 127),(zp true [31,37,59] [] 0 0 (by decide)),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨bk109.1.2.1.1.2,(zp false [6,20,39] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R u128 (R u127 (zu 63 1 [62,59,55] (by decide)) 127) 128)⟩,⟨⟨(R Z986 u84 84),(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1849,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1849,Z1849⟩,⟨bk113.1.2.2.2.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(m.conC 9 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1219,(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),Z1219,Z1219⟩,⟨(R Z2046 u111 111),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 (R u87 Z2822 87) 127),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨(R u8 Z366 8),(R (zp true [19,28] [32] 0 1 (by decide)) u84 84),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1437 u26 26),(zp true [26,37,47] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2225 43),(zp false [5,18,53] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z710 78),(zp true [35,38] [32] 0 1 (by decide)),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(zp true [35,38,55] [] 0 0 (by decide)),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(m.conC 4 (by decide))⟩,⟨⟨Z1005,(R (zp true [11,31,47] [] 0 0 (by decide)) u76 76),Z1005,Z1005⟩,⟨Z1880,(zp false [23,39] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨Z2628,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z2628,Z2628⟩,(zb 31 3 (by decide))⟩⟩,⟨⟨⟨(R u8 Z158 8),(m.conC 7 (by decide)),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1306,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Z1306,Z1306⟩,⟨Z2063,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2063,Z2063⟩,⟨Z2853,(zp false [20,23,53] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨Z463,(zp true [26,31] [32] 0 1 (by decide)),Z463,Z463⟩,⟨Z1506,(zp true [28,31,59] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk43.2.1.2.1.1,(zp false [5,23,57] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3087,(zp false [27,53,57] [] 0 0 (by decide)),Z3087,Z3087⟩⟩,⟨⟨Z758,(zp true [38,47] [32] 0 1 (by decide)),Z758,Z758⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [38,41,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u49 Z2505 49),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 9 3 (by decide))⟩,⟨⟨(R u22 Z1101 22),(R (zp true [11,38,55] [] 0 0 (by decide)) u76 76),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨bk109.1.1.2.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2668,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z2668,Z2668⟩,(zb 36 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 44 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u87 Z1178 87),(zp true [14,28,31] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1976,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),Z1976,Z1976⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,23,27] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1371,(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),Z1371,Z1371⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,6,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2889,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z2889,Z2889⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [28,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1599,(zp true [28,47,59] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R (R u62 Z3181 62) u64 64),(zp false [39,53,54] [] 0 0 (by decide)),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R Z907 u26 26),(R (R (zp true [11,19,35] [] 0 0 (by decide)) u76 76) u84 84),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨bk43.1.1.2.2.2.2,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 51 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u87 Z1197 87),(zp true [14,35,47] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1995,(zp false [3,18,27] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨(R (R Z2786 u86 86) u126 126),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z343 87),(zp true [14,35] [16] 0 0 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1418,(zp true [26,31,38] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨Z2204,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Z2204,Z2204⟩,⟨(R u90 Z2982 90),(zp false [23,30,57] [] 0 0 (by decide)),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [31,38] [32] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1615 87),(zp true [31,41,47] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk45.2.2.1.1.2.1,(zp false [6,27,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(R u128 (R u127 (zu 63 1 [62,55,31] (by decide)) 127) 128)⟩,⟨⟨Z993,(R (zp true [11,28,31] [] 0 0 (by decide)) u76 76),Z993,Z993⟩,⟨Z1858,(zp false [20,27] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨bk113.1.2.1.2.1,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2050,(zp false [3,23,51] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u127 Z2830 127),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R Z1464 u76 76) u84 84),(zp true [26,41,47] [] 0 0 (by decide)),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,20,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u127 bk107.2.2.2.2.2.1 127),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R u127 bk107.2.2.2.2.2.1 127),(R u127 bk107.2.2.2.2.2.1 127)⟩⟩,⟨⟨(R u78 Z719 78),(zp true [35,47] [16] 1 0 (by decide)),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u128 Z1660 128),(zp true [35,47,55] [] 0 0 (by decide)),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R Z2456 u64 64),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1009,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z1009,Z1009⟩,⟨Z1884,(zp false [23,57] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨Z2646,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z2646,Z2646⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 61 5 (by decide)),Z165,Z165⟩,⟨(R u90 Z1341 90),(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u8 Z2067 8),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2864 u64 64),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [26,37] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1513 u94 94),(zp true [28,35,47] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,27,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3092,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3092,Z3092⟩⟩,⟨⟨(R Z775 u111 111),(zp true [41,55] [32] 0 1 (by decide)),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1754,(zp true [41,47,59] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 11 2 (by decide))⟩,⟨⟨(R u22 Z1105 22),(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1939,(zp false [3,5,27] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R Z2677 u84 84),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(zb 37 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
