import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s29583 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 7583703081) (lf 954868685662224448) (lf 7583703081) (lf 7583703081)) (node (lf 1712209) (lf 7231763262812585050120) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 8781397866791225835556) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1006739467) (lf 131954482970736) (lf 1006739467) (lf 1006739467)) (node (lf 4362543159) (lf 900825486644019264) (lf 4362543159) (lf 4362543159)) (node (lf 991321) (lf 8560117987306438590472) (lf 991321) (lf 991321)) (node (lf 13872496542763149099064) (lf 7674692304856976687146) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1261056275651919880) (lf 94568603516958) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1441187618913452080) (lf 9372081009808703979598) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315693605) (lf 936852081955274764) (lf 7315693605) (lf 7315693605)) (node (lf 3514795) (lf 8707746009480191049784) (lf 3514795) (lf 3514795))) (node (node (lf 31339370061863) (lf 1144001175227400222) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912455614661) (lf 846773492539424816) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129722662989) (lf 936839992696242214) (lf 62129722662989) (lf 62129722662989)) (lf 3522881))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 12416606357) (lf 1135019267827138636) (lf 12416606357) (lf 12416606357)) (node (lf 14027432137) (lf 1044923083607834632) (lf 14027432137) (lf 14027432137)) (node (lf 8892402629997261095088) (lf 1153022670682914852) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13892706443) (lf 918839888039215168) (lf 13892706443) (lf 13892706443)) (node (lf 8254890035) (lf 9298113881832055013440) (lf 8254890035) (lf 8254890035)) (node (lf 1663131) (lf 1153029265873731592) (lf 1663131) (lf 1663131)) (node (lf 68727329235005) (lf 7674674293757002055728) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12617728148) (lf 954857689606422558) (lf 12617728148) (lf 12617728148)) (node (lf 9445602263833815416992) (lf 950362884595482632) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047274535) (lf 140753058463756) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 9002893916859104002108) (lf 3375385) (lf 3375385))) (node (node (lf 89464347826477860678565896) (lf 100063611633704) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560226109437932765320) (lf 950362887816708152) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590573) (lf 936846589766008882) (lf 139104127590573) (lf 139104127590573)) (lf 3490125))) (node (node (node (lf 13221666949) (lf 878307491057238046) (lf 13221666949) (lf 13221666949)) (node (lf 846777896962130068) (lf 7379562420672666271798) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1098997070630109380) (lf 6789149491433807593480) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13724918087124272316500) (lf 8560054953404329705510) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1225023082331226120) (lf 1144021520621748288) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 2072765) (lf 8855392028460266979400) (lf 2072765) (lf 2072765)) (node (lf 17181573280) (lf 855761998686830604) (lf 17181573280) (lf 17181573280)) (node (lf 115457101795695841518534718) (lf 8781587024572645507120) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1581217) (lf 7600923336363444011038) (lf 1581217) (lf 1581217)) (node (lf 117111478853765) (lf 134154579509260) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642313) (lf 6789194530728616263694) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 1153029269497610302) (lf 3309861) (lf 3309861))) (node (node (lf 8707709976289488486564) (lf 1135017065582231592) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551710789) (lf 1071972722542493758) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192090831) (lf 140750106132540) (lf 132507192090831) (lf 132507192090831)) (lf 3359067))) (node (node (node (lf 11208417415) (lf 1144021518340046878) (lf 11208417415) (lf 11208417415)) (node (lf 105015777091735) (lf 9371864823832450269238) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777863) (lf 6936768480020026228744) (lf 1777863) (lf 1777863)) (node (lf 8523800691) (lf 8560145025396877279270) (lf 8523800691) (lf 8523800691))) (node (node (lf 1745045) (lf 1080977171206242382) (lf 1745045) (lf 1745045)) (node (lf 12953575583) (lf 954875279242330188) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 1044928579017981964) (lf 1990887) (lf 1990887)) (node (lf 17249067201) (lf 8707718984583891894322) (lf 17249067201) (lf 17249067201))) (node (node (lf 15369347237) (lf 918821193455861790) (lf 15369347237) (lf 15369347237)) (node (lf 15503843527) (lf 1062965521677123622) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 8560226076996030562318) (lf 7449976939) (lf 7449976939)) (node (lf 3195187) (lf 8781695128555888640080) (lf 3195187) (lf 3195187))) (node (node (lf 11476983951) (lf 1135039055815114792) (lf 11476983951) (lf 11476983951)) (node (lf 1062963875027697860) (lf 87970057125896) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856946281) (lf 1098992669026058320) (lf 62129856946281) (lf 62129856946281)) (lf 3244397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174686381) (lf 1144019870012129344) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434569) (lf 7674512142180183867400) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192074417) (lf 1153014974101405732) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11476787339) (lf 864791194952532022) (lf 11476787339) (lf 11476787339)) (node (lf 8120639543) (lf 7822338327135587500096) (lf 8120639543) (lf 8120639543)) (node (lf 761931) (lf 1153022668803866632) (lf 761931) (lf 761931)) (node (lf 1040507) (lf 7674701312056231444522) (lf 1040507) (lf 1040507))) (node (node (lf 1261056277933621256) (lf 918821190502776862) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 141300197744801) (lf 1135023662652391508) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906709733) (lf 936853181466918924) (lf 15906709733) (lf 15906709733)) (node (lf 3195149) (lf 8781587028970692018232) (lf 3195149) (lf 3195149))) (node (node (lf 57728185999399) (lf 109962706092072) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614601) (lf 936845485086998576) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429734148749317144652) (lf 1098971778305130538) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3260741))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 12013838485) (lf 113261241368654) (lf 12013838485) (lf 12013838485)) (node (lf 696403) (lf 6125057697579801018376) (lf 696403) (lf 696403)) (node (lf 7852679219) (lf 1153024869706203172) (lf 7852679219) (lf 7852679219))) (node (node (lf 927828394254614662) (lf 954870336271843392) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3422904347) (lf 9372026958916594040896) (lf 3422904347) (lf 3422904347)) (node (lf 8389369941) (lf 9002947931467330224136) (lf 8389369941) (lf 8389369941)) (node (lf 141304224768245) (lf 1153022671488221232) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 10551960982613777399830) (lf 1144008873956327454) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 936823495659749384) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 846764700405825550) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 8781587031169715273788) (lf 3490073) (lf 3490073))) (node (node (lf 15772000427) (lf 918839882200645672) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 950363987596787772) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167084) (lf 882806692772347960) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3457359))) (node (node (node (lf 1006706695) (lf 918841536971112478) (lf 1006706695) (lf 1006706695)) (node (lf 1098981675520786580) (lf 8855301946572114755638) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 974937) (lf 8560036922513145774088) (lf 974937) (lf 974937)) (node (lf 16980549875) (lf 8560081975002093977638) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 1080973872671359048) (lf 10134659219) (lf 10134659219)) (node (lf 4362592287) (lf 1080973869785677896) (lf 4362592287) (lf 4362592287)) (node (lf 827427) (lf 140747017928716) (lf 827427) (lf 827427)) (node (lf 141304358953151) (lf 8781695110963702595632) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 417827) (lf 9298023791147809767454) (lf 417827) (lf 417827)) (node (lf 7822338331541218279556) (lf 950362884998135822) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751488355205487820840) (lf 1153018271159943182) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227943) (lf 1153035866567475262) (lf 3227943) (lf 3227943))) (node (node (lf 1062952877965025444) (lf 1080976068271767592) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 44535388872717) (lf 1044951125180874820) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 1062953976402378814) (lf 16175194343) (lf 16175194343)) (lf 3318163))) (node (node (node (lf 4899020805) (lf 109964249595944) (lf 4899020805) (lf 4899020805)) (node (lf 105015642841255) (lf 954863184614424630) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 8560081958509419560968) (lf 2023635) (lf 2023635)) (node (lf 16577880247) (lf 8781587019075087368230) (lf 16577880247) (lf 16577880247))) (node (node (lf 450583) (lf 1144027568137027662) (lf 450583) (lf 450583)) (node (lf 17114325175) (lf 9298239989218691383372) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 936845484885409804) (lf 1925315) (lf 1925315)) (node (lf 17248952513) (lf 1153049059901898802) (lf 17248952513) (lf 17248952513))) (node (node (lf 10847144912192706764834) (lf 8855364983772758523934) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729259987013) (lf 950360687853895722) (lf 57729259987013) (lf 57729259987013)) (node (lf 109412288176133265261412394) (lf 1153049057485979662) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424567) (lf 1153055658985029712) (lf 3424567) (lf 3424567))) (node (node (lf 16040419471) (lf 1144052852273938472) (lf 16040419471) (lf 16040419471)) (node (lf 129756332400836) (lf 846751500762972168) (lf 129756332400836) (lf 129756332400836)) (node (lf 62129856913457) (lf 1071986464424575084) (lf 62129856913457) (lf 62129856913457)) (lf 3211631)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 1080973873275338824) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 747685508200841224) (lf 5436448841) (lf 5436448841)) (node (lf 141303419347153) (lf 8707655926492527198244) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5167489035) (lf 927848737836482614) (lf 5167489035) (lf 5167489035)) (node (lf 8120639529) (lf 9371864829330008408128) (lf 8120639529) (lf 8120639529)) (node (lf 1007691) (lf 8707709954294892953608) (lf 1007691) (lf 1007691)) (node (lf 16980599027) (lf 1153029268155433002) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269907) (lf 86869471985694) (lf 1269907) (lf 1269907)) (node (lf 141300197728433) (lf 1144046255204139120) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443613413) (lf 140750239547404) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 1153051259327840312) (lf 3326221) (lf 3326221))) (node (node (lf 57727649128485) (lf 11543707688) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906181) (lf 1071972721602969648) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873069) (lf 855780696961564720) (lf 132507057873069) (lf 132507057873069)) (lf 3375433))) (node (node (node (lf 4630618117) (lf 107215269134371) (lf 4630618117) (lf 4630618117)) (node (lf 12685090965) (lf 116559776251988) (lf 12685090965) (lf 12685090965)) (node (lf 1728659) (lf 6936714436824497684488) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 8560226089090658467876) (lf 16577880243) (lf 16577880243))) (node (node (lf 3288457225) (lf 1080971125838446656) (lf 3288457225) (lf 3288457225)) (node (lf 173731159212093) (lf 7600977402648716738632) (lf 173731159212093) (lf 173731159212093)) (node (lf 778271) (lf 1153049057083326472) (lf 778271) (lf 778271)) (node (lf 1153060609606910140) (lf 1153024870511509552) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 720663361889681550) (lf 7600878300367170224158) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 46734412161093) (lf 116010288283660) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 1062937482520002574) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 9003056046445689634876) (lf 3440927) (lf 3440927))) (node (node (lf 103915460059301) (lf 105561169854504) (lf 103915460059301) (lf 103915460059301)) (node (lf 7181295691) (lf 1062965523153518652) (lf 7181295691) (lf 7181295691)) (node (lf 9298240007367613317292) (lf 1098979474886524984) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3424597))) (node (node (node (lf 4765048839) (lf 1080971123556745246) (lf 4765048839) (lf 4765048839)) (node (lf 34638307680295) (lf 8855337975369133785142) (lf 34638307680295) (lf 34638307680295)) (node (lf 679959) (lf 1153012773199069192) (lf 679959) (lf 679959)) (node (lf 16980549845) (lf 7010591501604692099110) (lf 16980549845) (lf 16980549845))) (node (node (lf 1220629) (lf 1144024269602144328) (lf 1220629) (lf 1220629)) (node (lf 69823350956063) (lf 1144024264971583560) (lf 69823350956063) (lf 69823350956063)) (node (lf 876611) (lf 103364830920716) (lf 876611) (lf 876611)) (node (lf 1153061709118619838) (lf 1153052358302613552) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1466531) (lf 7822320294045380313118) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 17181179987) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 1153022669206519822) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162411) (lf 1153055657777070142) (lf 3162411) (lf 3162411))) (node (node (lf 16040468651) (lf 1080977167783411752) (lf 16040468651) (lf 16040468651)) (node (lf 59929625468941) (lf 1044951125986181200) (lf 59929625468941) (lf 59929625468941)) (node (lf 140203773485263) (lf 936856485370658884) (lf 140203773485263) (lf 140203773485263)) (lf 3309923))) (node (node (node (lf 4899282953) (lf 131954482479144) (lf 4899282953) (lf 4899282953)) (node (lf 7010591510958326464662) (lf 9372026953419035902006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023575) (lf 7674647250169005228040) (lf 2023575) (lf 2023575)) (node (lf 1144050111280365750) (lf 7674638261661448142890) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12282159251) (lf 1144030866671910996) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 9372081008709192351820) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 140749434142732) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 8707709980683172020280) (lf 3219847) (lf 3219847))) (node (node (lf 12282290311) (lf 8855392005370522796062) (lf 12282290311) (lf 12282290311)) (node (lf 44535120437257) (lf 950373881993625642) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 8707709960891962720276) (lf 15906726059) (lf 15906726059)) (node (lf 3244349) (lf 1153052362060709992) (lf 3244349) (lf 3244349))) (node (node (lf 16040583311) (lf 954863188104085558) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929432590) (lf 140746615259144) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722499121) (lf 6272640672762163413028) (lf 62129722499121) (lf 62129722499121)) (lf 3441009)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 133602945163411) (lf 927853684967718988) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178595533) (lf 846764700003172360) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419314353) (lf 7674674287159932289060) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5301723147) (lf 1135014320695902262) (lf 5301723147) (lf 5301723147)) (node (lf 4228358187) (lf 9298086860234290741312) (lf 4228358187) (lf 4228358187)) (node (lf 1728715) (lf 9002866866674037407752) (lf 1728715) (lf 1728715)) (node (lf 1144052860663513322) (lf 1153049059365027882) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 12684894357) (lf 864785697058848798) (lf 12684894357) (lf 12684894357)) (node (lf 141300197630113) (lf 87970057805832) (lf 141300197630113) (lf 141300197630113)) (node (lf 16443547813) (lf 1071971067906097164) (lf 16443547813) (lf 16443547813)) (node (lf 3522833) (lf 8707718990081450033212) (lf 3522833) (lf 3522833))) (node (node (lf 31339370061833) (lf 900819985864507432) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107132035209) (lf 950362887414054962) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057823917) (lf 1062946279820984368) (lf 132507057823917) (lf 132507057823917)) (lf 3539273))) (node (node (node (lf 10000343173) (lf 107213927727134) (lf 10000343173) (lf 10000343173)) (node (lf 16443187349) (lf 1144046258291196016) (lf 16443187349) (lf 16443187349)) (node (lf 102762974726248130400632900) (lf 8781388844198808289288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306159701) (lf 8781695104366632828964) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5435924489) (lf 1135014321366990912) (lf 5435924489) (lf 5435924489)) (node (lf 12953559213) (lf 9371864833728054919240) (lf 12953559213) (lf 12953559213)) (node (lf 17248690337) (lf 765690004797243404) (lf 17248690337) (lf 17248690337)) (node (lf 14093884496544902529118) (lf 8560172052492199690288) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 855771350710796430) (lf 9297978755151535980574) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115943859833552900) (lf 116011630624780) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 7010510423617259749390) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 1153051259596275772) (lf 3178789) (lf 3178789))) (node (node (lf 130304007577765) (lf 927851479636181032) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772278987) (lf 936853181668393022) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574799) (lf 1044938478381236284) (lf 69826572574799) (lf 69826572574799)) (lf 3408215))) (node (node (node (lf 13355786375) (lf 1135014319085289502) (lf 13355786375) (lf 13355786375)) (node (lf 101717107957927) (lf 7822338321638029361206) (lf 101717107957927) (lf 101717107957927)) (node (lf 581655) (lf 8560054936911655288840) (lf 581655) (lf 581655)) (node (lf 8121147507) (lf 8781478932684030279718) (lf 8121147507) (lf 8121147507))) (node (node (lf 1220755) (lf 112163273244748) (lf 1220755) (lf 1220755)) (node (lf 69823216672799) (lf 927853681478058060) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990885) (lf 140748494503948) (lf 1990885) (lf 1990885)) (node (lf 141304359002353) (lf 8781478939281100046386) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10773348921001831055364) (lf 9371846796239801221150) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217785703672605851654) (lf 950352991003951142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542600) (lf 7674701296663068655630) (lf 128108541542600) (lf 128108541542600)) (node (lf 3309867) (lf 1153049061109858372) (lf 3309867) (lf 3309867))) (node (node (lf 12819243151) (lf 116556286296104) (lf 12819243151) (lf 12819243151)) (node (lf 100344827939109294114947084) (lf 1099005866588143720) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911055) (lf 140750643003460) (lf 16040911055) (lf 16040911055)) (lf 3342697))) (node (node (node (lf 109960357789828) (lf 107214598930486) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651826838) (lf 7527172407557188288576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 6936804508817045258248) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466164280) (lf 7674674290458467172394) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 819742003734659206) (lf 1144046259834699888) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738222010417) (lf 1080977168320561230) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852597349) (lf 936849882931986444) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 8707718987882426777656) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663461) (lf 1080950780041494558) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135164195684672269221896) (lf 1098994318964588586) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15772246187) (lf 936838893184614436) (lf 15772246187) (lf 15772246187)) (lf 3408193)) (node (node (lf 1071961176328683662) (lf 1144014372453990454) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 936862535504150670) (lf 6493893499862860808200) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13577312605488242360368) (lf 7010510435711887654948) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3178869))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 7583834161) (lf 1080969475228827712) (lf 7583834161) (lf 7583834161)) (node (lf 44535523156041) (lf 7674485120582419595272) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107185) (lf 1153012775078117412) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2885787659) (lf 11543707683) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023607) (lf 9298059838636526469184) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777877) (lf 8707691939896383438856) (lf 1777877) (lf 1777877)) (node (lf 2056315) (lf 8560136020396645777450) (lf 2056315) (lf 2056315))) (node (node (lf 1261056277933637652) (lf 819741997224230942) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 106115691389089) (lf 1080980466855444564) (lf 106115691389089) (lf 106115691389089)) (node (lf 7852564549) (lf 1044938474622779404) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 1153029269094957112) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663433) (lf 9372080983420424912926) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147973) (lf 950362887279837232) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930637) (lf 1044926383753330726) (lf 68727060930637) (lf 68727060930637)) (lf 3547567))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 16443187379) (lf 1144026467081896012) (lf 16443187379) (lf 16443187379)) (node (lf 16174948557) (lf 1062937482117349384) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107209818288) (lf 7674692301558441803812) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10671480967) (lf 918841539252813888) (lf 10671480967) (lf 10671480967)) (node (lf 4093992987) (lf 9371900858127027437632) (lf 4093992987) (lf 4093992987)) (node (lf 2056347) (lf 8560226073697495678984) (lf 2056347) (lf 2056347)) (node (lf 14020088513050675347548) (lf 8560118009296671146032) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12617777300) (lf 1080958479173025822) (lf 12617777300) (lf 12617777300)) (node (lf 1597507) (lf 950367282642059272) (lf 1597507) (lf 1597507)) (node (lf 7449927719) (lf 738678309348737038) (lf 7449927719) (lf 7449927719)) (node (lf 3408153) (lf 1153029269363392572) (lf 3408153) (lf 3408153))) (node (node (lf 1400875) (lf 1135007169977434152) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 950367285863284792) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307497500845) (lf 1098976176351641650) (lf 130307497500845) (lf 130307497500845)) (lf 3359055))) (node (node (node (lf 13221798021) (lf 900809546275553310) (lf 13221798021) (lf 13221798021)) (node (lf 1098981675520901284) (lf 7527136373262611120182) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 972894631594852500) (lf 6936723444023752441864) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13724936101522781798484) (lf 1153014974235623462) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1225023082331209736) (lf 918844288233209928) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 16980091053) (lf 954873080219074632) (lf 16980091053) (lf 16980091053)) (node (lf 140751985574048) (lf 936826793187459084) (lf 140751985574048) (lf 140751985574048)) (node (lf 141304358985967) (lf 9002947953457562779696) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 303139) (lf 7822284265248361283614) (lf 303139) (lf 303139)) (node (lf 125907571875973) (lf 17181597708) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642281) (lf 6936768483318561112078) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 8560226103384309628990) (lf 3326245) (lf 3326245))) (node (node (lf 1062946280693907620) (lf 1144024264971190312) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 42336231399437) (lf 140750239719486) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194347) (lf 882809991307231294) (lf 16175194347) (lf 16175194347)) (lf 3391835))) (node (node (node (lf 13356032135) (lf 107214597963816) (lf 13356032135) (lf 13356032135)) (node (lf 135802505339063) (lf 927841586850152502) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023641) (lf 7010555456314998652936) (lf 2023641) (lf 2023641)) (node (lf 8523800679) (lf 1153025969352065062) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295408773) (lf 1080977173353726030) (lf 14295408773) (lf 14295408773)) (node (lf 17114341567) (lf 9298113888429124780108) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 828759092217905164) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 1153025970157371442) (lf 17249050865) (lf 17249050865))) (node (node (lf 1026915284114751620) (lf 9298077834343338311710) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893165191) (lf 1098994318696153126) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 8707800029585975410702) (lf 7315742763) (lf 7315742763)) (node (lf 3227955) (lf 1153049061915164752) (lf 3227955) (lf 3227955))) (node (node (lf 16040419495) (lf 1144046255204073512) (lf 16040419495) (lf 16040419495)) (node (lf 114362968260804) (lf 765686706262343688) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856946257) (lf 1062977066146562152) (lf 62129856946257) (lf 62129856946257)) (lf 3260781)))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (node (lf 16174817457) (lf 918844286689706056) (lf 16174817457) (lf 16174817457)) (node (lf 5436465225) (lf 8559955857719852957704) (lf 5436465225) (lf 5436465225)) (node (lf 141303419363505) (lf 6789194542823244169252) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13624270987) (lf 878307492667850806) (lf 13624270987) (lf 13624270987)) (node (lf 4362543145) (lf 8855355995265201438784) (lf 4362543145) (lf 4362543145)) (node (lf 680011) (lf 7010609499510527197192) (lf 680011) (lf 680011)) (node (lf 1007731) (lf 8707718980185845383210) (lf 1007731) (lf 1007731))) (node (node (lf 1269787) (lf 927828389891735582) (lf 1269787) (lf 1269787)) (node (lf 106115557171377) (lf 1144030862041350228) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443580645) (lf 1044939574134423564) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 1153035866164822072) (lf 3244301) (lf 3244301))) (node (node (lf 57727112241161) (lf 112161729380392) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013061) (lf 950373882396278832) (lf 119311039013061) (lf 119311039013061)) (node (lf 13429788191944845590604) (lf 801737501433020464) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3293509))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 16443138213) (lf 1135020367338766414) (lf 16443138213) (lf 16443138213)) (node (lf 1745107) (lf 6272631650169745866760) (lf 1745107) (lf 1745107)) (node (lf 16577896691) (lf 7674701308757696561188) (lf 16577896691) (lf 16577896691))) (node (node (lf 1006739465) (lf 1080969471201902627) (lf 1006739465) (lf 1006739465)) (node (lf 11585104751533024952346) (lf 1135012667536113728) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 8389369933) (lf 1153035862943596552) (lf 8389369933) (lf 8389369933)) (node (lf 141304224768237) (lf 7231970450385677025328) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10551960982613777399822) (lf 7084369466302363254814) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 1098994316682887176) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 855771899660582926) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 1153035866433257532) (lf 3522841) (lf 3522841))) (node (node (lf 1053936882281627786) (lf 927847081589604392) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302231115) (lf 950367286131720252) (lf 5302231115) (lf 5302231115)) (node (lf 8855504637150434525356) (lf 936849888300892216) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3539279))) (node (node (node (lf 2617319431) (lf 927848736225869854) (lf 2617319431) (lf 2617319431)) (node (lf 1499191) (lf 864791192066850870) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 8707610875103090622472) (lf 729111) (lf 729111)) (node (lf 16443662549) (lf 1153018272770555942) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013707411) (lf 1080973874818842696) (lf 12013707411) (lf 12013707411)) (node (lf 8523358271) (lf 9298239987019668127816) (lf 8523358271) (lf 8523358271)) (node (lf 876647) (lf 90170691190796) (lf 876647) (lf 876647)) (node (lf 141304358887615) (lf 1153049059767681072) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1351843) (lf 9371810767442782191646) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 950352989795991572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807456308923179341512744) (lf 7674647253467540111374) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309863) (lf 1153049060707205182) (lf 3309863) (lf 3309863))) (node (node (lf 11879669927) (lf 112158239719464) (lf 11879669927) (lf 11879669927)) (node (lf 59928820162573) (lf 1062965523690389572) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735759) (lf 1071961175657136190) (lf 140203907735759) (lf 140203907735759)) (lf 3514795))) (node (node (node (lf 4899020805) (lf 113262784528424) (lf 4899020805) (lf 4899020805)) (node (lf 105015642841239) (lf 9371900852629469298742) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728663) (lf 1153018270757289992) (lf 1728663) (lf 1728663)) (node (lf 17114783975) (lf 1153035864956862502) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080563219) (lf 1080980471888609364) (lf 2080563219) (lf 2080563219)) (node (lf 140200551833759) (lf 9372026965513663807564) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925283) (lf 140749299908620) (lf 1925283) (lf 1925283)) (node (lf 1157564759124345024) (lf 1153051258925187122) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 10847144904496058220550) (lf 927828392710619166) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874311) (lf 950362886877184042) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 792721505279934484) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 8781713156148537688168) (lf 3391803) (lf 3391803))) (node (node (lf 12819161231) (lf 900819992575541302) (lf 12819161231) (lf 12819161231)) (node (lf 100949364644900102929465414) (lf 855758700151930888) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856716849) (lf 1099008062188847212) (lf 62129856716849) (lf 62129856716849)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 11289920813158002606098) (lf 109962706485320) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7583965261) (lf 765699906710355976) (lf 7583965261) (lf 7583965261)) (node (lf 141303419347121) (lf 1153018272636338212) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1207006482449645572) (lf 1080963977066709046) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12953526455) (lf 7822347334334842257472) (lf 12953526455) (lf 12953526455)) (node (lf 614427) (lf 1153024867827154952) (lf 614427) (lf 614427)) (node (lf 16980599019) (lf 8560226092389193351210) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269899) (lf 1134993975837786142) (lf 1269899) (lf 1269899)) (node (lf 106115288670369) (lf 9372081028500401651824) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676933) (lf 936856480001851404) (lf 15906676933) (lf 15906676933)) (node (lf 3375377) (lf 1153052358839484472) (lf 3375377) (lf 3375377))) (node (node (lf 31338833158153) (lf 138550008840232) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502109321) (lf 1098994319367241776) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639725) (lf 882802294725836848) (lf 139104127639725) (lf 139104127639725)) (lf 3408201))) (node (node (node (lf 2483200005) (lf 89620801191966) (lf 2483200005) (lf 2483200005)) (node (lf 16443220153) (lf 1144030865128407124) (lf 16443220153) (lf 16443220153)) (node (lf 1744981) (lf 7010501413119470108680) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 8707800041680603316260) (lf 16846315699) (lf 16846315699))) (node (node (lf 5435940873) (lf 105564055994432) (lf 5435940873) (lf 5435940873)) (node (lf 12953559213) (lf 7822338331533634011208) (lf 12953559213) (lf 12953559213)) (node (lf 17248755921) (lf 1153051256106614792) (lf 17248755921) (lf 17248755921)) (node (lf 1139548161054703804) (lf 7674701315354766327856) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 855771900802187414) (lf 7822239229252087496734) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 46734143692805) (lf 116010422517772) (lf 46734143692805) (lf 46734143692805)) (node (lf 16577781927) (lf 1071944681774759950) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 1153049060572987452) (lf 3473695) (lf 3473695))) (node (node (lf 130303739125925) (lf 1135012667535654952) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893214411) (lf 1071972722408276028) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 140749837697080) (lf 1957999) (lf 1957999)) (lf 3473749))) (node (node (node (lf 9597689991) (lf 89620801847326) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407855638) (lf 900819989085880374) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974943) (lf 6789167505832317108232) (lf 974943) (lf 974943)) (node (lf 16443547861) (lf 7674674288259443916838) (lf 16443547861) (lf 16443547861))) (node (node (lf 5704425491) (lf 927853686511222860) (lf 5704425491) (lf 5704425491)) (node (lf 4228309023) (lf 9372081006510169096264) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 104464342564876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153061709118554302) (lf 1153055656837546032) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1351717) (lf 8855337962174994251806) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 17181179999) (lf 5302198343) (lf 5302198343)) (node (lf 1080992019110461640) (lf 7674692289463813898254) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195179) (lf 8560226106682844512324) (lf 3195179) (lf 3195179))) (node (node (lf 12819243175) (lf 113257751363624) (lf 12819243175) (lf 12819243175)) (node (lf 100344827939109294114947140) (lf 1062965524495695952) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718443) (lf 1044942876427747396) (lf 17114718443) (lf 17114718443)) (lf 3342691))) (node (node (node (lf 4899282953) (lf 13087211560) (lf 4899282953) (lf 4899282953)) (node (lf 9076653869361651925158) (lf 1135007169977974838) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004269683425430) (lf 8560090965708674318344) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 66528440295481) (lf 1153018273038991402) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10671546503) (lf 131952335061104) (lf 10671546503) (lf 10671546503)) (node (lf 35738356260921) (lf 954876378753957966) (lf 35738356260921) (lf 35738356260921)) (node (lf 8929278100447367282850) (lf 846777889042399244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3252619) (lf 1153024871048380472) (lf 3252619) (lf 3252619))) (node (node (lf 15503646887) (lf 954849990474891294) (lf 15503646887) (lf 15503646887)) (node (lf 57729259970569) (lf 1044951123436044330) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846282987) (lf 1153029266679037972) (lf 16846282987) (lf 16846282987)) (node (lf 3277117) (lf 1153055660595642472) (lf 3277117) (lf 3277117))) (node (node (lf 1071961176731369638) (lf 1080963977670688822) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644899552838074382) (lf 720654014831771656) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454063665) (lf 6494001601647080685604) (lf 62129454063665) (lf 62129454063665)) (lf 3457393)))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 1089971177395601554) (lf 954875282731991116) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14027448521) (lf 855771899257929736) (lf 14027448521) (lf 14027448521)) (node (lf 132506789224625) (lf 8560118002699601379364) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080497671) (lf 1144021519950659638) (lf 2080497671) (lf 2080497671)) (node (lf 4228358171) (lf 9371873836529263165504) (lf 4228358171) (lf 4228358171)) (node (lf 2056403) (lf 1153025967338799112) (lf 2056403) (lf 2056403)) (node (lf 2072701) (lf 7674647272159237783600) (lf 2072701) (lf 2072701))) (node (node (lf 10738679956) (lf 900814494077878302) (lf 10738679956) (lf 10738679956)) (node (lf 7121298999747529801888) (lf 950352988990685192) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15369543845) (lf 1062977062656868364) (lf 15369543845) (lf 15369543845)) (node (lf 3178773) (lf 1153025970828460092) (lf 3178773) (lf 3178773))) (node (node (lf 57728186064937) (lf 918834384642424872) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668906121) (lf 950367285460631602) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104396091597) (lf 1071953479075741744) (lf 139104396091597) (lf 139104396091597)) (lf 3375437))) (node (node (node (lf 11074084997) (lf 819744752982736926) (lf 11074084997) (lf 11074084997)) (node (lf 12684927125) (lf 138550008840312) (lf 12684927125) (lf 12684927125)) (node (lf 102762089264516544363790356) (lf 1153011673687425032) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867093) (lf 1153049058962374692) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5436219405) (lf 1144019866924613667) (lf 5436219405) (lf 5436219405)) (node (lf 16980123837) (lf 8855365006862502707272) (lf 16980123837) (lf 16980123837)) (node (lf 17181638864) (lf 792711602964119564) (lf 17181638864) (lf 17181638864)) (node (lf 14093884496544902398014) (lf 1153029268558086192) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12953329823) (lf 9371765731446508404766) (lf 12953329823) (lf 12953329823)) (node (lf 117111747322053) (lf 116012436029452) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642343) (lf 7674593210272011567118) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 1153052359107919932) (lf 3195173) (lf 3195173))) (node (node (lf 130304812916909) (lf 954873077803057192) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 950373883335802942) (lf 13893197963) (lf 13893197963)) (node (lf 13503521126143666995278) (lf 1062952876890751036) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3424599))) (node (node (node (lf 10134610055) (lf 1144001175226703902) (lf 10134610055) (lf 10134610055)) (node (lf 101717107957911) (lf 8855355989767643299894) (lf 101717107957911) (lf 101717107957911)) (node (lf 974871) (lf 1153014972222357512) (lf 974871) (lf 974871)) (node (lf 8523817079) (lf 8560136018197622521894) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295408787) (lf 1135019269370642508) (lf 14295408787) (lf 14295408787)) (node (lf 12953575607) (lf 9298086866831360507980) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 936839987327189004) (lf 1876163) (lf 1876163)) (node (lf 17249067261) (lf 8707709977384637136946) (lf 17249067261) (lf 17249067261))) (node (node (lf 10773348921001831055364) (lf 7600977379558972555294) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893181639) (lf 950362886608748582) (lf 13893181639) (lf 13893181639)) (node (lf 131957033582792) (lf 8560145012202737745934) (lf 131957033582792) (lf 131957033582792)) (node (lf 3178801) (lf 1153051260133146692) (lf 3178801) (lf 3178801))) (node (node (lf 16040583345) (lf 1135023662652096552) (lf 16040583345) (lf 16040583345)) (node (lf 100344827939109294114897932) (lf 1071986467847127148) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718415) (lf 1044949473497514064) (lf 17114718415) (lf 17114718415)) (lf 3457387))) (node (node (node (lf 109960357789828) (lf 109962706837576) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653868811560468630) (lf 7600959383852160712768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729173) (lf 7010591485112017682440) (lf 729173) (lf 729173)) (node (lf 13872496543863466033208) (lf 8707691958588081111082) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825393685) (lf 138551552344184) (lf 3825393685) (lf 3825393685)) (node (lf 1441187619047702584) (lf 9298239990318203011150) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 1044936275599491084) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 8781505964177399201848) (lf 3350935) (lf 3350935))) (node (node (lf 31338833174565) (lf 9298239963929923944478) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527523827993837576) (lf 140751649718314) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9224444023324234301610) (lf 1044925284241702948) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440961)) (node (node (lf 1450033) (lf 900825490133680192) (lf 1450033) (lf 1450033)) (node (lf 1071971074416656526) (lf 6789041405042750504968) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577312604388730732592) (lf 7674593222366639472676) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3228021))))) (node (node (node (node (node (lf 90119) (lf 3408249) (lf 90119) (lf 90119)) (node (lf 1369155863667154984) (lf 105564659974208) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62127843434573) (lf 1152999579059339272) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419363561) (lf 7674611236765148987428) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2885804043) (lf 11543707715) (lf 2885804043) (lf 2885804043)) (node (lf 3825655849) (lf 9371846814931498893376) (lf 3825655849) (lf 3825655849)) (node (lf 14564368585) (lf 8781478916191355863048) (lf 14564368585) (lf 14564368585)) (node (lf 8523849851) (lf 8707709972986590625834) (lf 8523849851) (lf 8523849851))) (node (node (lf 10330573028832359645192) (lf 864777994169024542) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 141300197744825) (lf 9298239993616737894484) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564517) (lf 1062952873400696844) (lf 7852564517) (lf 7852564517)) (node (lf 3383707) (lf 8560226100085774745656) (lf 3383707) (lf 3383707))) (node (node (lf 57727649128487) (lf 100067101294632) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 846773493344731184) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792429645) (lf 792727003643379754) (lf 68726792429645) (lf 68726792429645)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12685041829) (lf 954876382243618894) (lf 12685041829) (lf 12685041829)) (node (lf 16174948553) (lf 1071944681372106760) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464106941382832) (lf 8560136017098110894116) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 13892706439) (lf 927847087293972544) (lf 13892706439) (lf 13892706439)) (node (lf 8254890027) (lf 1080969471739166784) (lf 8254890027) (lf 8254890027)) (node (lf 137453047988378) (lf 8707800026287440527368) (lf 137453047988378) (lf 137453047988378)) (node (lf 14020088513050675216444) (lf 8707691961886615994416) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1302559) (lf 94568604172318) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 936823494854443016) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 792721504877281294) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 8560226102284798001212) (lf 3424537) (lf 3424537))) (node (node (lf 1342130965958639626) (lf 1144014369366392872) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8560262142083443769480) (lf 1062965522885083192) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104127393965) (lf 846777895753318456) (lf 139104127393965) (lf 139104127393965)) (lf 3408207))) (node (node (node (lf 882795696851320965) (lf 900827138461597726) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1098981675520901268) (lf 7600923349557583544374) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1098997070630109332) (lf 7010510420318724866056) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13724936103172250566740) (lf 6789194543922755797030) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1204243) (lf 927851487487967304) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 9298113886230101524552) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1044913185854963724) (lf 843877) (lf 843877)) (node (lf 141304358985919) (lf 1153035865627951152) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 319523) (lf 8855301933377975222302) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 950352989393338382) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129453998121) (lf 7010555459613533536270) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162407) (lf 8707800055974254477374) (lf 3162407) (lf 3162407))) (node (node (lf 1062952877965025450) (lf 927853678659469352) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 59928551710733) (lf 140750239817790) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203907735783) (lf 936853186835775550) (lf 140203907735783) (lf 140203907735783)) (lf 3440987))) (node (node (node (lf 7305658333200028598407) (lf 105564055535656) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101717107859607) (lf 9371873831031705026614) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777815) (lf 7231916385199915925512) (lf 1777815) (lf 1777815)) (node (lf 8523800631) (lf 8560226090190170095654) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 113262784872526) (lf 1237015) (lf 1237015)) (node (lf 140200686117023) (lf 9371900864724097204300) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892515) (lf 846773490995822604) (lf 1892515) (lf 1892515)) (node (lf 141304224686273) (lf 8560226096787239862322) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1368103) (lf 9371864810638310735902) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 950356289807319082) (lf 15503777927) (lf 15503777927)) (node (lf 7449960491) (lf 8781587005880947834894) (lf 7449960491) (lf 7449960491)) (node (lf 3309875) (lf 8781713142954398154832) (lf 3309875) (lf 3309875))) (node (node (lf 12819193999) (lf 138546787581992) (lf 12819193999) (lf 12819193999)) (node (lf 129756332400842) (lf 792708304429219848) (lf 129756332400842) (lf 129756332400842)) (node (lf 62129856946225) (lf 1071984265401319528) (lf 62129856946225) (lf 62129856946225)) (lf 3309933)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 132504104607917) (lf 927851485944463432) (lf 132504104607917) (lf 132504104607917)) (node (lf 7583965263) (lf 1153002877594271752) (lf 7583965263) (lf 7583965263)) (node (lf 141303419347177) (lf 7674638258362913259556) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624500363) (lf 900827140072210486) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023593) (lf 918839885153534016) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007699) (lf 7674692286165279014920) (lf 1007699) (lf 1007699)) (node (lf 1007723) (lf 1153025969620500522) (lf 1007723) (lf 1007723))) (node (node (lf 253979) (lf 954849988058611742) (lf 253979) (lf 253979)) (node (lf 141300197728441) (lf 9372081013107238862932) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241477) (lf 1062953972912341004) (lf 15638241477) (lf 15638241477)) (node (lf 3260685) (lf 1153049060304551992) (lf 3260685) (lf 3260685))) (node (node (lf 31339370061861) (lf 116559775957032) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035269) (lf 1044951123838697520) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429788193594314358860) (lf 828759099197292592) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 16443138197) (lf 1144027566593523790) (lf 16443138197) (lf 16443138197)) (node (lf 1728707) (lf 6493992579054663139336) (lf 1728707) (lf 1728707)) (node (lf 16443662515) (lf 8560145024297365651492) (lf 16443662515) (lf 16443662515))) (node (node (lf 3288457229) (lf 1080969474624847936) (lf 3288457229) (lf 3288457229)) (node (lf 1548349) (lf 1144019866925072448) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 8781695088973470040072) (lf 778319) (lf 778319)) (node (lf 141304224719085) (lf 7674692308155511570480) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10551960982613777367054) (lf 7379517371482252951582) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1663171) (lf 140751649439752) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 936836692953399310) (lf 16577847527) (lf 16577847527)) (node (lf 3359007) (lf 8707908141265799938108) (lf 3359007) (lf 3359007))) (node (node (lf 97318390292645) (lf 954868679756480552) (lf 97318390292645) (lf 97318390292645)) (node (lf 7181279307) (lf 950373883201585212) (lf 7181279307) (lf 7181279307)) (node (lf 9298240007368015970476) (lf 1044936279357980728) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3375445))) (node (node (node (lf 2617368583) (lf 954870333990141982) (lf 2617368583) (lf 2617368583)) (node (lf 31339772796967) (lf 9298023804341949300790) (lf 31339772796967) (lf 31339772796967)) (node (lf 680007) (lf 8781397851398063046664) (lf 680007) (lf 680007)) (node (lf 139104664461525) (lf 1153019372282200102) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12013723795) (lf 109964249989192) (lf 12013723795) (lf 12013723795)) (node (lf 35738356211743) (lf 9372026963314640552008) (lf 35738356211743) (lf 35738356211743)) (node (lf 942183) (lf 96767761055756) (lf 942183) (lf 942183)) (node (lf 140204310388927) (lf 8781713125362212110384) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1368227) (lf 7527172388865490616350) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 116009886548010) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751456828358694338600) (lf 6936804512115580141582) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457321) (lf 1153051259730493502) (lf 3457321) (lf 3457321))) (node (node (lf 12819243179) (lf 1135019264605519912) (lf 12819243179) (lf 12819243179)) (node (lf 51132458639373) (lf 1098994320709419076) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114734831) (lf 1098982773421408318) (lf 17114734831) (lf 17114734831)) (lf 3162467))) (node (node (node (lf 335881) (lf 131948911853603) (lf 335881) (lf 335881)) (node (lf 135802505322675) (lf 1080963974181027894) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023623) (lf 6789203534629336137736) (lf 2023623) (lf 2023623)) (node (lf 17114783927) (lf 8781695105466144456742) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691241495) (lf 116561319755860) (lf 3691241495) (lf 3691241495)) (node (lf 17114325151) (lf 1135019264605880396) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 936846584397053964) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 1153052358436831282) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120682653817520134) (lf 9298086841542593069086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 950363986388828202) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 7674638249566820237332) (lf 16846266603) (lf 16846266603)) (node (lf 3178813) (lf 1153051262549065832) (lf 3178813) (lf 3178813))) (node (node (lf 16040583335) (lf 918834391085056054) (lf 16040583335) (lf 16040583335)) (node (lf 100948774286038799349235726) (lf 936823494652559368) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695761) (lf 1099009161700474990) (lf 62129722695761) (lf 62129722695761)) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 12282388627) (lf 1135017068803883080) (lf 12282388627) (lf 12282388627)) (node (lf 7583965257) (lf 792721504474628104) (lf 7583965257) (lf 7583965257)) (node (lf 132507057660081) (lf 1153019372147982372) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1171471) (lf 1080971125167358006) (lf 1171471) (lf 1171471)) (node (lf 12886417590) (lf 8855365002464456196160) (lf 12886417590) (lf 12886417590)) (node (lf 1007643) (lf 7674701293364533772296) (lf 1007643) (lf 1007643)) (node (lf 17114816755) (lf 8707800044979138199594) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671579283) (lf 1144001175226744862) (lf 10671579283) (lf 10671579283)) (node (lf 141300197695665) (lf 1144052852273938552) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676901) (lf 140750642249740) (lf 15906676901) (lf 15906676901)) (node (lf 3440913) (lf 1153055657374416952) (lf 3440913) (lf 3440913))) (node (node (lf 57728185999397) (lf 139649520484392) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 140751649767472) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 936845490254381104) (lf 130307900154029) (lf 130307900154029)) (lf 3424585))) (node (node (node (lf 4630683653) (lf 107212987236382) (lf 4630683653) (lf 4630683653)) (node (lf 12416491669) (lf 131952939040880) (lf 12416491669) (lf 12416491669)) (node (lf 64327672045589) (lf 7674584199774221926408) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 8781587017975575740452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5436219407) (lf 107215269593152) (lf 5436219407) (lf 5436219407)) (node (lf 1581245) (lf 918844283200045128) (lf 1581245) (lf 1581245)) (node (lf 14564335777) (lf 1153055654153191432) (lf 14564335777) (lf 14564335777)) (node (lf 1153060609204256956) (lf 1153025970023153712) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 855771900802187406) (lf 8855256897381701435422) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 97926681079912863791333380) (lf 116010825220108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 7674584203072756809742) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 8781713131959281877052) (lf 3490079) (lf 3490079))) (node (node (lf 130304812884139) (lf 1144019866924613672) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772262603) (lf 1098994320172548156) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574827) (lf 855787294031331388) (lf 69826572574827) (lf 69826572574827)) (lf 3490133))) (node (node (node (lf 10134560903) (lf 107212987891742) (lf 10134560903) (lf 10134560903)) (node (lf 93696104730989123407757334) (lf 9298059833138968330294) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778263) (lf 6936741458422261956616) (lf 778263) (lf 778263)) (node (lf 1135041812513980628) (lf 8560118003799113007142) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5704425477) (lf 1080976071694614604) (lf 5704425477) (lf 5704425477)) (node (lf 8523341879) (lf 7822347340931912024140) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 114359947362316) (lf 1892581) (lf 1892581)) (node (lf 1153061708850118846) (lf 7674674294856513683506) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1315073083908046852) (lf 900806794946347038) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 6912811079) (lf 950352990869733412) (lf 6912811079) (lf 6912811079)) (node (lf 131957033582820) (lf 8707709957593427836942) (lf 131957033582820) (lf 131957033582820)) (node (lf 3244331) (lf 1153035866970128452) (lf 3244331) (lf 3244331))) (node (node (lf 11879637135) (lf 1135020364117164072) (lf 11879637135) (lf 11879637135)) (node (lf 100344237589254090412032012) (lf 1062977069569114216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203773452495) (lf 1062957274937262148) (lf 140203773452495) (lf 140203773452495)) (lf 3178857))) (node (node (node (lf 9195012228) (lf 138549404860456) (lf 9195012228) (lf 9195012228)) (node (lf 9076653869361651925142) (lf 1144014369366933558) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 9002812823478508863496) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 8707664936990316838954) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282224791) (lf 131954482544752) (lf 12282224791) (lf 12282224791)) (node (lf 35738356260913) (lf 9298113889528636407886) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876069) (lf 855785088431357964) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 7674701319752812838968) (lf 3285391) (lf 3285391))) (node (node (lf 15503515783) (lf 9298113863140357341214) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874249) (lf 1062965521945559082) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 792723705108496420) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 1153052362329145452) (lf 3350935) (lf 3350935))) (node (node (lf 1071953479747289230) (lf 100067101835318) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405532717199) (lf 6051171642093026263048) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577312605488510992464) (lf 6789149506826970382372) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 12685090995) (lf 1080976072298594380) (lf 12685090995) (lf 12685090995)) (node (lf 132505178595529) (lf 882793497022201864) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419117745) (lf 8707691955289546227748) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5301854223) (lf 900825489529700416) (lf 5301854223) (lf 5301854223)) (node (lf 8254906429) (lf 8855392024062220468288) (lf 8254906429) (lf 8254906429)) (node (lf 1728667) (lf 7674728314962298044424) (lf 1728667) (lf 1728667)) (node (lf 68727732084797) (lf 1153019372953288752) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 103364831690900) (lf 918828892587393054) (lf 103364831690900) (lf 103364831690900)) (node (lf 9445602264933595545760) (lf 950356287525617672) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892455) (lf 1071984262045827084) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 7674728343549600366652) (lf 3277077) (lf 3277077))) (node (node (lf 57727649128457) (lf 954863182198259752) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769540) (lf 1062965522482430002) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104396091565) (lf 1098975076840013872) (lf 139104396091565) (lf 139104396091565)) (lf 3391821))) (node (node (node (lf 13221568645) (lf 878301993499017246) (lf 13221568645) (lf 13221568645)) (node (lf 16443220133) (lf 139649520484472) (lf 16443220133) (lf 16443220133)) (node (lf 102762974726248130400632852) (lf 6272640657369000624136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306045013) (lf 8781713118765142343716) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5436219401) (lf 1144019869408149568) (lf 5436219401) (lf 5436219401)) (node (lf 1548461) (lf 927851482454802504) (lf 1548461) (lf 1548461)) (node (lf 14497218720) (lf 828740400519954444) (lf 14497218720) (lf 14497218720)) (node (lf 14093884496544365527102) (lf 8560226095687728234544) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1319071) (lf 7379562407478526738462) (lf 1319071) (lf 1319071)) (node (lf 125907840344261) (lf 127557509644300) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243913) (lf 7674611224670521081870) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227941) (lf 1153055657642852412) (lf 3227941) (lf 3227941))) (node (node (lf 130304812884133) (lf 1080973869248479272) (lf 130304812884133) (lf 130304812884133)) (node (lf 8634004080183119200394) (lf 1044951124778221630) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503584176538450182222) (lf 1071960076145508412) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3490135))) (node (node (node (lf 11208351879) (lf 1144003926154002462) (lf 11208351879) (lf 11208351879)) (node (lf 135802102669491) (lf 918834387595395126) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038938879508502) (lf 6567833598545164107784) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147495) (lf 8707709970787567370278) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220741) (lf 1144026468625399884) (lf 1220741) (lf 1220741)) (node (lf 106115691372703) (lf 9371873843126332932172) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876131) (lf 1044926379994693644) (lf 1876131) (lf 1876131)) (node (lf 141304359002305) (lf 1153024870645727282) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1315106069256880132) (lf 7822338308443889827870) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15503794375) (lf 950367284655325222) (lf 15503794375) (lf 15503794375)) (node (lf 131957033566408) (lf 1153025967741452302) (lf 131957033566408) (lf 131957033566408)) (node (lf 3211569) (lf 1153055658179723332) (lf 3211569) (lf 3211569))) (node (node (lf 16040468623) (lf 1144030862041055272) (lf 16040468623) (lf 16040468623)) (node (lf 130305886871749) (lf 140753327775852) (lf 130305886871749) (lf 130305886871749)) (node (lf 9372026984762366017742) (lf 1062963872007028816) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3178861))) (node (node (node (lf 13422895238) (lf 109964250415176) (lf 13422895238) (lf 13422895238)) (node (lf 1515577) (lf 7822320312737077985344) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 7231952413996934955016) (lf 8120901705) (lf 8120901705)) (node (lf 113643491687329514818043960) (lf 8781478934883053535274) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3825377289) (lf 139651063988344) (lf 3825377289) (lf 3825377289)) (node (lf 1441187619047702576) (lf 1135020364117508174) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 1062950674377408524) (lf 7852630117) (lf 7852630117)) (node (lf 3416479) (lf 1153025970560024632) (lf 3416479) (lf 3416479))) (node (node (lf 22542605918217) (lf 9372026940224896368670) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 950357389721616432) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941613) (lf 1062939682751217700) (lf 1941613) (lf 1941613)) (lf 3473729)) (node (node (lf 4362477609) (lf 918839888643194944) (lf 4362477609) (lf 4362477609)) (node (lf 1071971074416623758) (lf 6936615357632695353352) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507192107241) (lf 8560036937906308562980) (lf 132507192107241) (lf 132507192107241)) (lf 3277173))))) (node (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 12953460909) (lf 1135012670757371968) (lf 12953460909) (lf 12953460909)) (node (lf 5436465229) (lf 6789068426640514777096) (lf 5436465229) (lf 5436465229)) (node (lf 132507192074449) (lf 8560054952304818077732) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403045515) (lf 139651064365182) (lf 10403045515) (lf 10403045515)) (node (lf 66524279136297) (lf 7600977398250670227520) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777865) (lf 9002839845076273135624) (lf 1777865) (lf 1777865)) (node (lf 1024123) (lf 1153024870108856362) (lf 1024123) (lf 1024123))) (node (node (lf 1261056277933637640) (lf 900806791724859422) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 141300197744817) (lf 9372026969911710318676) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778560549) (lf 140750105313292) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 8707800052675719594040) (lf 3178765) (lf 3178765))) (node (node (lf 31338833174537) (lf 105564659515432) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035271) (lf 950367285326413872) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429788193594314408036) (lf 936842191719497770) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3227973))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 16443220147) (lf 1080977171810222158) (lf 16443220147) (lf 16443220147)) (node (lf 1080978823360118984) (lf 140748226887688) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9445818463007429755056) (lf 8707709969688055742500) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13892837519) (lf 927848738507571264) (lf 13892837519) (lf 13892837519)) (node (lf 4228276267) (lf 9298239982621621616704) (lf 4228276267) (lf 4228276267)) (node (lf 6241820749) (lf 8781587002582412951560) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050138345532) (lf 8781478938181588418608) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10551960965571011592206) (lf 1135001674701570078) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 950373879711924232) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 828750301896310798) (lf 16577798375) (lf 16577798375)) (node (lf 3473689) (lf 8707800054874742849596) (lf 3473689) (lf 3473689))) (node (node (lf 11611234443) (lf 900825483422728232) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443753096) (lf 1098994319904112696) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9298240007368016167116) (lf 855785095008075832) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3440975))) (node (node (node (lf 1105927) (lf 918823944785068062) (lf 1105927) (lf 1105927)) (node (lf 1098981675118133396) (lf 7822284278442500816950) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1098995421161226388) (lf 7674593206973476683784) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664576213) (lf 7674638259462424887334) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3422724115) (lf 954873085252239432) (lf 3422724115) (lf 3422724115)) (node (lf 4362592311) (lf 9371900862525073948744) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 1071934784021839884) (lf 876645) (lf 876645)) (node (lf 141304358953199) (lf 8707908134668730171440) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 352291) (lf 864777997927317534) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 950357387439915022) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500509225) (lf 7674638246268285353998) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211559) (lf 8781587032269226901566) (lf 3211559) (lf 3211559))) (node (node (lf 1062952877763674276) (lf 954875276826345512) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928820162629) (lf 950373883738456132) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192058063) (lf 1044939577892864062) (lf 132507192058063) (lf 132507192058063)) (lf 3539291))) (node (node (node (lf 1122313) (lf 107215269134376) (lf 1122313) (lf 1122313)) (node (lf 135802102669479) (lf 8855392018564662329398) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728711) (lf 7674638242969750470664) (lf 1728711) (lf 1728711)) (node (lf 17114783987) (lf 8707800042780114944038) (lf 17114783987) (lf 17114783987))) (node (node (lf 253975) (lf 1135020368882270286) (lf 253975) (lf 253975)) (node (lf 12819292319) (lf 1080976068808933452) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 855780690384781324) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 1153035865762168882) (lf 17249050817) (lf 17249050817))) (node (node (lf 10846928731713944436742) (lf 7822347315643144585246) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1646665) (lf 950357389318963242) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 1153035863346249742) (lf 7181262891) (lf 7181262891)) (node (lf 3408183) (lf 1153052360450097232) (lf 3408183) (lf 3408183))) (node (node (lf 16040583339) (lf 139646433427496) (lf 16040583339) (lf 16040583339)) (node (lf 129756131049668) (lf 828737101985054728) (lf 129756131049668) (lf 129756131049668)) (node (lf 62129856913489) (lf 140753058922600) (lf 62129856913489) (lf 62129856913489)) (lf 3342701)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 131954281685164) (lf 954873083708735560) (lf 131954281685164) (lf 131954281685164)) (node (lf 62127843418185) (lf 738678308946083848) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057856689) (lf 8560081973902582349860) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 909820593553129611) (lf 918841538581725238) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 8120705081) (lf 9298077853035035983936) (lf 8120705081) (lf 8120705081)) (node (lf 679963) (lf 8560136001704948105224) (lf 679963) (lf 679963)) (node (lf 17114833147) (lf 7674728333653995716650) (lf 17114833147) (lf 17114833147))) (node (node (lf 1302683) (lf 1080950779504033822) (lf 1302683) (lf 1302683)) (node (lf 106115557105825) (lf 1135039055815180400) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638241445) (lf 1071961172301299724) (lf 15638241445) (lf 15638241445)) (node (lf 3293453) (lf 8781713129760258621496) (lf 3293453) (lf 3293453))) (node (node (lf 26940786647049) (lf 131952938975272) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 1062965522348212272) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104396091627) (lf 846773497706807344) (lf 139104396091627) (lf 139104396091627)) (lf 3293511))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 12685090981) (lf 1080980470345105492) (lf 12685090981) (lf 12685090981)) (node (lf 1990867) (lf 6789140484234552836104) (lf 1990867) (lf 1990867)) (node (lf 16846348531) (lf 1153025969217847332) (lf 16846348531) (lf 16846348531))) (node (node (lf 5435940877) (lf 1080969471201927232) (lf 5435940877) (lf 5435940877)) (node (lf 8389140541) (lf 9372081002112122585152) (lf 8389140541) (lf 8389140541)) (node (lf 1040479) (lf 9003056017858387312648) (lf 1040479) (lf 1040479)) (node (lf 1153060609606975676) (lf 8707709976285125509168) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 86441664369572064459407374) (lf 7527091324072197799966) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 116009885581324) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1044923084010487822) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 8781695117560772362300) (lf 3408159) (lf 3408159))) (node (node (lf 130304007577771) (lf 1080969471201902632) (lf 130304007577771) (lf 130304007577771)) (node (lf 5167996939) (lf 1044951124644003900) (lf 5167996939) (lf 5167996939)) (node (lf 9298226494919463764140) (lf 1071957877122252856) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3391829))) (node (node (node (lf 2617434119) (lf 1080953531370700830) (lf 2617434119) (lf 2617434119)) (node (lf 34638441930791) (lf 9371810780636921724982) (lf 34638441930791) (lf 34638441930791)) (node (lf 974931) (lf 9002758780282980319240) (lf 974931) (lf 974931)) (node (lf 16980549861) (lf 6936804525309719674918) (lf 16980549861) (lf 16980549861))) (node (node (lf 7748434236364146507923) (lf 1135017070347386952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 1135017065582624840) (lf 69823350956087) (lf 69823350956087)) (node (lf 942187) (lf 101165807632396) (lf 942187) (lf 942187)) (node (lf 1153061709118619886) (lf 1153051258790969392) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1400995) (lf 7600959365160463040542) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 116010289201200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789404873) (lf 7674674275065304383502) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522857) (lf 1153052359242137662) (lf 3522857) (lf 3522857))) (node (node (lf 11879669903) (lf 1144026463994478632) (lf 11879669903) (lf 11879669903)) (node (lf 59928551661581) (lf 140751649931332) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194319) (lf 140750240350270) (lf 16175194319) (lf 16175194319)) (lf 3195235))) (node (node (node (lf 598025) (lf 131948912074792) (lf 598025) (lf 598025)) (node (lf 135801968418983) (lf 9298239977124063477814) (lf 135801968418983) (lf 135801968418983)) (node (lf 1630359) (lf 6936777487219280986120) (lf 1630359) (lf 1630359)) (node (lf 16577781943) (lf 1153049059096592422) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671546515) (lf 1135023667417153620) (lf 10671546515) (lf 10671546515)) (node (lf 1144019871287656606) (lf 1144026463994839116) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990819) (lf 1044932977064558604) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 7674692312553558081592) (lf 3187075) (lf 3187075))) (node (node (lf 10847144912192639614982) (lf 9371873817837565493278) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 950367284923760682) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 1153018271562596372) (lf 15906726091) (lf 15906726091)) (node (lf 3195197) (lf 9003083092232709718120) (lf 3195197) (lf 3195197))) (node (node (lf 16040386703) (lf 927841590339813430) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465358) (lf 1071931485486940168) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695729) (lf 140753864228980) (lf 62129722695729) (lf 62129722695729)) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 16308953267) (lf 1144024268058640456) (lf 16308953267) (lf 16308953267)) (node (lf 14027448525) (lf 828750301493657608) (lf 14027448525) (lf 14027448525)) (node (lf 141303419314385) (lf 6936804524210208047140) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2080497675) (lf 107214598504502) (lf 2080497675) (lf 2080497675)) (node (lf 4228358195) (lf 927847084408291392) (lf 4228358195) (lf 4228358195)) (node (lf 104576584825608356753915930) (lf 8560145008904202862600) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816747) (lf 1153035865225297962) (lf 17114816747) (lf 17114816747))) (node (node (lf 10805797013) (lf 819749700785061918) (lf 10805797013) (lf 10805797013)) (node (lf 141300197695649) (lf 116007603634184) (lf 141300197695649) (lf 141300197695649)) (node (lf 16443547845) (lf 1044949469739221004) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 7674701321951836094524) (lf 3457297) (lf 3457297))) (node (node (lf 57727112224777) (lf 864791188308672552) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668971721) (lf 950360688390766642) (lf 128107668971721) (lf 128107668971721)) (node (lf 139104396091621) (lf 1044931881311469616) (lf 139104396091621) (lf 139104396091621)) (lf 3457353))) (node (node (node (lf 4630814725) (lf 94568940027934) (lf 4630814725) (lf 4630814725)) (node (lf 16443187365) (lf 1135039059036438640) (lf 16443187365) (lf 16443187365)) (node (lf 64327135043605) (lf 8560027915313891016712) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1153035864822644772) (lf 2007157) (lf 2007157))) (node (node (lf 3288440841) (lf 1135012670153392192) (lf 3288440841) (lf 3288440841)) (node (lf 16980123837) (lf 9298077857433082495048) (lf 16980123837) (lf 16980123837)) (node (lf 17248755873) (lf 87970459795468) (lf 17248755873) (lf 17248755873)) (node (lf 2089087) (lf 7674728336952530599984) (lf 2089087) (lf 2089087))) (node (node (lf 855771900802154638) (lf 819742001653530654) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 97926681115941660810297348) (lf 116011093688332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 1153011674090078222) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 9003074060844199149628) (lf 3522847) (lf 3522847))) (node (node (lf 103915728511141) (lf 918844280247222312) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980235) (lf 140751649865788) (lf 13758980235) (lf 13758980235)) (node (lf 62129856929871) (lf 936852087324147772) (lf 62129856929871) (lf 62129856929871)) (lf 3359063))) (node (node (node (lf 11208302727) (lf 1134996726899245086) (lf 11208302727) (lf 11208302727)) (node (lf 105015777091763) (lf 9371846809433940754486) (lf 105015777091763) (lf 105015777091763)) (node (lf 974919) (lf 7674611221371986198536) (lf 974919) (lf 974919)) (node (lf 2023543) (lf 8707691956389057855526) (lf 2023543) (lf 2023543))) (node (node (lf 1243039678052057092) (lf 1080976073842098252) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8523341855) (lf 8855365009061525962828) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 936838887815544844) (lf 1925349) (lf 1925349)) (node (lf 1148555360443678910) (lf 8707691962986127622194) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1315106069458231330) (lf 9298059819944828796958) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 4899528711) (lf 950356289404665892) (lf 4899528711) (lf 4899528711)) (node (lf 1080992019110461640) (lf 1153024868229808142) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260715) (lf 9003056050843736145988) (lf 3260715) (lf 3260715))) (node (node (lf 16040468647) (lf 1080980466318344232) (lf 16040468647) (lf 16040468647)) (node (lf 100344827885064449117683724) (lf 1071984268823871592) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718439) (lf 1071964474192019524) (lf 17114718439) (lf 17114718439)) (lf 3211625))) (node (node (node (lf 109960357789828) (lf 139651063988264) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076626847213796245654) (lf 9372080996614564446262) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 1153019370268934152) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543863466164312) (lf 1153019372550635562) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282159239) (lf 1135039060579942512) (lf 12282159239) (lf 12282159239)) (node (lf 35738356228145) (lf 9371900865823608832078) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315726437) (lf 882806686598234124) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 8560145035292481929272) (lf 3293443) (lf 3293443))) (node (node (lf 1035927981061849222) (lf 9371900839435329765406) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485877828) (lf 1071972721200316458) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943787) (lf 855774099891798052) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 1153055660864077932) (lf 3375425) (lf 3375425))) (node (node (lf 1071961176731336846) (lf 1135007173199233078) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1071971074416656582) (lf 6272532570977943535624) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13577312605488510795824) (lf 6936723459416915230756) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3539313)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 12416606373) (lf 112161729740876) (lf 12416606373) (lf 12416606373)) (node (lf 16174948559) (lf 936836692550746120) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107210014896) (lf 8781478931584518651940) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671480971) (lf 900827140743299136) (lf 10671480971) (lf 10671480971)) (node (lf 4094058539) (lf 954868682172563520) (lf 4094058539) (lf 4094058539)) (node (lf 2056395) (lf 8560172030501967134728) (lf 2056395) (lf 2056395)) (node (lf 68727329366077) (lf 7010591507102250238000) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12617777306) (lf 927836091842150430) (lf 12617777306) (lf 12617777306)) (node (lf 9445602264933595480224) (lf 950357387037261832) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449944167) (lf 1099005860212703244) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 8707746011679214305340) (lf 3293461) (lf 3293461))) (node (node (lf 57728185999369) (lf 1080963973643681832) (lf 57728185999369) (lf 57728185999369)) (node (lf 7969930299079227113608) (lf 1098994319501459506) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057627309) (lf 140749300826160) (lf 132507057627309) (lf 132507057627309)) (lf 3457357))) (node (node (node (lf 11074183301) (lf 864780749256523806) (lf 11074183301) (lf 11074183301)) (node (lf 16443023509) (lf 1144052855360962684) (lf 16443023509) (lf 16443023509)) (node (lf 134704470204565) (lf 6494001586253917896712) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936103172250681444) (lf 1153055656032239652) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1225023082331226124) (lf 1144019866924638272) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 16980091053) (lf 9298086864632337252424) (lf 16980091053) (lf 16980091053)) (node (lf 17181638816) (lf 846754799297871884) (lf 17181638816) (lf 17181638816)) (node (lf 14093884494345342271550) (lf 8707800048277673082928) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12953329823) (lf 7527136360068471586846) (lf 12953329823) (lf 12953329823)) (node (lf 112713432342661) (lf 129756532932620) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129454227529) (lf 1153014972625010702) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260709) (lf 7674728344649111994430) (lf 3260709) (lf 3260709))) (node (node (lf 846773498580123812) (lf 109959216431144) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1679437) (lf 1062965523287736382) (lf 1679437) (lf 1679437)) (node (lf 140203907735787) (lf 1098981673909780540) (lf 140203907735787) (lf 140203907735787)) (lf 3539287))) (node (node (node (lf 13355835527) (lf 1144001175226966046) (lf 13355835527) (lf 13355835527)) (node (lf 105015777091751) (lf 9298077847537477845046) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777875) (lf 6789194527430081380360) (lf 1777875) (lf 1777875)) (node (lf 8121147447) (lf 7674701309857208188966) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408773) (lf 954876383787122766) (lf 14295408773) (lf 14295408773)) (node (lf 140200686117047) (lf 8855392030659290234956) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925351) (lf 936842186350477324) (lf 1925351) (lf 1925351)) (node (lf 17249067249) (lf 7674701316454277955634) (lf 17249067249) (lf 17249067249))) (node (node (lf 11611185285) (lf 8855355976573503766558) (lf 11611185285) (lf 11611185285)) (node (lf 13490512007) (lf 950373881725190182) (lf 13490512007) (lf 13490512007)) (node (lf 1925227) (lf 7674728318260832927758) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 8707908152260916215888) (lf 3162419) (lf 3162419))) (node (node (lf 12819194023) (lf 131949449314344) (lf 12819194023) (lf 12819194023)) (node (lf 130306155323589) (lf 639585914816921608) (lf 130306155323589) (lf 130306155323589)) (node (lf 1974385) (lf 1071971071261786192) (lf 1974385) (lf 1974385)) (lf 3195245))) (node (node (node (lf 13422895236) (lf 113262785298510) (lf 13422895236) (lf 13422895236)) (node (lf 35737953558569) (lf 8855337980866691924032) (lf 35737953558569) (lf 35737953558569)) (node (lf 729161) (lf 7674674271766769500168) (lf 729161) (lf 729161)) (node (lf 13872496543862660726840) (lf 1153022671085568042) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1261038683465875464) (lf 1144052856904466556) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1441187619047669808) (lf 1144027563506466894) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 140749836845068) (lf 7315693637) (lf 7315693637)) (node (lf 3482023) (lf 7674728341350577111096) (lf 3482023) (lf 3482023))) (node (node (lf 57727112241189) (lf 1134993975838441502) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485861384) (lf 950360688256548912) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129722712141) (lf 792724804620124198) (lf 62129722712141) (lf 62129722712141)) (lf 3506497)) (node (node (lf 62126769446953) (lf 927847087897952320) (lf 62126769446953) (lf 62126769446953)) (node (lf 1071970524325265550) (lf 7010402333927667777544) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419363565) (lf 8707610890496253411364) (lf 141303419363565) (lf 141303419363565)) (lf 3309941))))))
set_option maxRecDepth 524288 in
private def p29583 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x319c0d88c8d05f216ac6548ca50d3e262c0b084fd05621dcc37a87e30ec50ce61838c67036232342d58ca9194a1a7c4c5816109fa2fb464e832500620f3c7e9833506ce0ce437a87e30b1a177c2f78f7b194614942ab4339993a0c945f68031194a0f3c2d58ca909fa0c1c63381b1191a0be434f898b02c20ce4604822918e218a47e9833506ce0fa43fe863f052e19d464a8c1f194632ac2ac83090a5626a40c08c469fa716ac65481b1191a329434f84fd060e319c3c386f30fc21d8e3b1858c8f131e247e7c7eb0ff90ce61e78031064a1a7c27e843705620ce47e98770931716ac6548fcd037a327401f8c09086e3f5a3eacfdd18111e160f68c948ec7177c2f78f7b1fee328a112c7fb0de61dc415841bd860e319c0d88c8d05f216ac654814b02c6143c28a8ca3194a17bc0cd869f131e261c4c986e50c4d06c61178c7f044a31c411d8c090b5632a40a58bed005a06c47e68c9d064a140c21b81bd06721d8c1e78ca50a2a15c40b1800d03551d8e5f681b11f9a32742d58ca9047630240168437044a31c40638c571316020c11d8c09044a31c406385ab195218a40a4822f18fe1d443af81a504263f3c2b2824d192a329c0f68c46837b031c31481490f0a1e2437786f50ebe1ff48018212836308ec604822518e2031c2d58ca90c5205241178c7f060e06c40de815f02c2315c6528563010613f40d287510eaa1bbc37987dd0ff21d8c1098fcf049a325462387d5077e0f3c64e8329069e10cc801c2890c811f56652858903da3dea2d5c7d50b553f0e0f28fc2a003204c3ae47d58faa08ac6388fff860e319c14b8c9503ca3f123eac23d0faa32327fec6ef0ea206927fdcca70fcf07c460146fb8df61f9a7fcc8110e893fde29285549fd305ac0268c029fcb17fc65547498de61d223e9c4d30df61f4a7edc5a71fb315b42b784a48b531d1c4098752860f0c1c7f283070b523f3e14c82a718e20894646498b8dde1c6c06b45a98396315a183c307195216ac4c58c95060e32a414b85a893170c1c654823d191a07343eacc5704563f622d5c23d191916a61158c70860f311c4c58c091fb63f3c63f86370b56093c64a85a919463f3464e84371fae183c6558307041d1dbe7f787068b533f6c7f48c711f9e31fc1278c95044a32340a2852103121dbc34d869f194a32ac28a86130b52157c2b88c5703b2300c0428fc10e8e1bc43a981a48edf3fa463882251f9e31fc33a84f9131630240c485210ede15341b38fed0c8a1fec37987710fa93fd619480430a360d2a7f9c1d918051f567e787d49fdb10cc21b8c9d1fd70ca4021851b06991dbe7e78fe918e21f5c378876f044a1f5664682b1050231fa2d5cc47131630247ed8fcf18fe3f3464e83250a0600d421b85ab194619d429081891fd6191434d8fed0e8a1bbc3c287d5067215241df85df0b0616b46524fed98fe0624290871f828a05a237cc6f90e3d3fae0c48521028a1fe4377874502d116ae4c58c091fb63f3464e84370c6e16ac7ebcbed193a2c9c65283e9079e111c50d45ab9fb63f3464e850f1fd231c40a5822502c62fb47f5800d0a063fb462b80831fae0efc2d58ff189be15527f7c8110ea13fb62b881aa9fd732345f68c9d0c6e183c30c8ca507d21a7c1e786b514413fa60a2898b18123f6c7e78c7f018e18a412682130ebe1bbc3c287f91f9a32741928503006a10dc32083370cea0d9c6518cab0c32156a4c5cfdb029600fc4c58ca50a2a058a7f3c29f18ad3f960e98c9493172fb47f28c57007e3f6c7e6857d1fb6052c64e83e9079e058c7ed8fcf18fe143c651898b0312072c6234fe59fba08ec6464fe388ca09e27f0cfa102413f6e7ed8c9d0a3606e465281b7191a2fb40d68c5702be3f7414f8c71045632a427e8ca90d3e302401680830ac62c9c7f087e58b16024c3f2870f8f921c3a7f0c329077e0d2c1a78fdf890a11127eec2291fb13f6e5f681ad18ae020c0dc8ca5036e323427f83cf1fae3f6614f8c709faf00c4192822904563024654843701260ce47eac70b1fa720043c34fd18106024a7e7c21f045e31c4646829f052e315c0e68c949f9b052c021851b02c53f2e3f08fc990021cf27e3c501006605727e2cbed1f8702b460145b1890612f22d6c5ad09ae16c27e0c147009a05aa7dfc7131f7b20943964fbb92f2027457c4fb9932215145094fb793c2277c31d89d69f6b0af40af80dd04913ece316850b0ca93ec617f8faf900e20243bd4701896e12d4367849f07ed185e30b890712aa150c4a946ff9016203437f87010f2e1ca41be845902093eb63fa87969f57088410e81228c2f185c4888541121d185e2a2854712f1157630b855b8aba13542ad4fa98856120c2394fa7830a05e461b4fa5882e0ecc1fc4fa3821e04c2708ce11078e3832317c391070611ca1d3c473094a18bc27986970ce10e861d38461074115d6194843f0a2e0d3a2b9c5750ae612927d0c111022600927cfc8190f5d0f561d583d488ab116c22a86ba9f3b106c7cdc35b07f93e661ad841b07f13e5e21084ba9f2b30fc62f818918d13e4e258848101ce0a3c0968f91820e3e3e39688250e413e36258810d0d1204ac7c5c6bb1f131cd43e5882c9f0f158c2c34f858b2616842794f8389020a2433d4f818bce178c7964f7f821e04ca7bec0ed02513dee6538ca50bca319a7bcc14302b1) (ReplayFast.packedGroup 6 0x50c395c1af194a2fb4280802f02ba1ce440887450e1b009c61a81cb039a311c64a817b0d411c1e7f787388de31f243c546099ff21ce227ac14302b90d3e1ae83a4819b158c0418ffd09e903162b1858a809f1c1c0138c350286088c654850504423024019815d0e821f243c5873f0fd61c7439e88010e161f8410e8c8d009e05445938bed0e56311c386817f19461824378821b001e008c06280cd01ae10cc21b8c9d069e14341a6862f0dfb149c279434f89ae1bf41df834e8de3009c61a8223195214141108c0900662c9c12d825d0ab60d9c31786f08e57013c0e981cb192a0a6462b470d8442302410e8027186a050c1118ca90a0a00cc0ae873910221d14027870d0e56148c0e88ca68e57009c61a8143039e3fa2386cbed0ea21d146468027186a050c62b8083034a132c14c8fc11fe6325237ec55f004e30d428280930106315c2b886fc8b0f17842c34707809e085c655831505291c0e1af80248c13009c61a85050bbe18243078ca7194a1a7c2c3404f82a2009c61a8143164e319c02781790322311c65182590a5605dc00b80610436088411184d90c62302465480330a0a05743a085590f920d9c317878b0de33274298c325086e0cda027cc67009e09640a885310eb6005c02e821b1806087426c8c8d0de21ce440887510e06315c0ef872b192a1c34383453198ce013c0138c35028614c42958ca719461cac10e85e909f6315c0ab8c8d0e0e1ce464a881103d61d446018703810a1c0a3adc04f04b205440bb472b9946319c02781e303be329c64a85e9043a3234383c6f105ea1cec80082048e07009c61a8143034a159414c8785194d013e02788110e721bc60138c35036a088c6544577804e30d421ac02f17d906d60a1850502ad013e623827d042205440138c3502861d143a88221043a088c6048c8d195200cc0aa873d10021f840da8c57054a0a641518c950aee013c34d8cab086a190e65385678a4615943834435860a3f9436586ea809f009c61a81430066055439f87eb0ffa14145948b250de2069426584cf0ace05a40b5863f0c86013c32f843504a6125c3b388190f851bc60418bec8aef009c61a85050286329434f85630e061d6a0dac027186a050c646803302aa1cf440087e10a0a06d42bb85710de21d6a0dac027186a050c6338c8d0066055439e88010ee21c2c39d88130eba2fb40568c03011206ac39581c903d2325465382f50a4608140b585e9000a328c28481b48eb732946538f7b0b0f15842c3472b9f86319a0dac027186a00cc0f281ab192a06d45f68c8d05ea0ac404982050d360efc2ef85a689eb1ce40138c35005e32540a184f5188e05740aa850102f2329463381bb0e370a64646470d8bbe1552384c48508e513d639c8027186a00bc64a870919460a9c638852b029a009c61a814302ba13d428085050a0e32946548c9d0c5a0ca427985910aa91c2639c8027186a00bc0a184fb02b9018e03181768aeb01042ba4707828e1d143a8816b0e0b00140d24703834a02143f346fd994a1a7c2c546f98532325237ac7550e923f02379c565194d1bc634f8ca48ddb1bb400444c98d42013464a84c902d51bbe0a2816902d609440268c9503ca300a264c52309911a860a2824f02d2059c291804d194e07a460141b190021f82013c1b1191a009c63f821f18e20a7c7ff8c568d3b20443af45f5820e16ae381872a8993079c6534307893e0f92112c64301ae1be43ff41bd852e3252013c1b1191a16ac654830718ce09f417c8bed044a009c26384c909f2140c6518c9d00863f340d98c57010606943a886ef0e0e1c6c3b687d517da020c28a8c8d19520c1c63380d1005a0914158809305321a6c05683bf192a32ac60f8c030bea18342d34027844a16ac654830718ce32ac01381bd19461834593830718ce16ac6548027007e30240218c9d086e06f465182250a2a1a740c08309188d1a7601f804302be111c4c641bd833619d40af8990804f06c46468225037a06cc62b8fdd004d0c262958554804f2fb411281bd0366315c04181470a2a06c464685ab1952009c655869b060e319c17c827d1812091401682990546325418481a50ea21bbc383871b0eb6024c1df80ad183e300c2fa85a70bbe1834102819b194517d65f68c09005a052c59384e90bea10cc21b834f193917d627484e701ae031410d826b04da12dc7f0833980be11ca184cc9517da302401681b1191a020c2d58ca9004e32ac350869d0d36089428a857d060e319c17c8b29164a132c267855f0aca159c65384970bfe1b2c3e087c30b4e1c1437e83bf0fda209c04986bd0e121c2c37886f30fae1fec19c8641183e0a4418489b486730c1c6338fed0c760d9c58885f503361532013c2250a2a2fb41838c670362323417c85ab19520ce401381bd036608a462b8c09028e020c01682b10eda1dc43b986ef0de61bd43a887fb0e1a069404984cf077e190c2198437193a1636194834e804f08941838c670362323417c85ab1952009c021803f193a3024192843705621dc437987870ff60cdc32283670cea328c655860d0ab50ce613e81b10b5631c419c81bd007e091219cc225036232340d98fe6844b0ce40218329060e319c0d88c8d05f216ac6548ca50d3e262c0b084fd0b1a0efc1a78ff5086612143b1822918e218a411286428ec72c9c222458d860e)) (q (ReplayFast.packedGroup 6 0x1cb439888251012200c39087bb0cfe0db408350378d42261416982e31b9d3ffe4c282d902163df439a86891ffd40d63508feda03a11941708f7e9fa72c9440147b7904a1edc22e47e38cce19ac27946a1930a26444c382830d4204f44808fed13260b343f18fd29fdb26144c386a1027a24047f68985130e1a8409e8901059a0a544c882830cbe3bf47e9872d104a1ddc40182fb1f060ab431b86af0d1e0bba819c4950ffd40c631b867aa05f10947fec48709751a864c28991130e0a0c7fe8901052a1a846d9902f0dbe0bba3f1c72d055e1f8a7f6c6db1fd93ff64c28991130e0a0c087829501d212046d9902f0dbe1b8c4ca8993059e1a147fe8800a05f261c4c7820f040636323c0c7830f0120063bb872105f6040c1568800a05b0b0408e502b90561ea63fa87a8a0531b8437389951fd2264a813c68f0da140960378106a0471944357502180de32227f4c4b105b23fa21b6c36d08b9407e34486baa03b1b9c25f501b8a82160c79650198db612fa80bc47d0a8219fa80ac13d05cd2c9e0878b26a02701bc027501180de307a173c0f505ce3dfa807c2db0639403634886aea017115c1be5009994e2402803c6850ffd401621184baa00701bc0805001895e199416a86ba9fd31a147f48f7c9fff1f2c41687fe9ffb2094411898a8e6f1e0c39b4ffb89461aba3b4c8090ed13fce40487249fdb26543448fd31fd33e243ff4fe781b6009237cc6f902511f9e16787e713151bbe37788229fcb0b947bf4fdd8d2e1a54279477f8e6a1dfc17e4fd7885611127e9c0ed0f153f166d382f91b213f0e21584409ef70b043574ca99f1e040a653c0e70f153296176807f8b9a1b5203ec07d001601fa638c2ed0da1311e3bb8c4698af080c2e6898e988f0abc17e4c358ba6175c2794c0980de0de2594c5cd0d9d171634382af0d4916fe2df85c509e52c9e16e80f502651cf623d84290e791dfe3e5877e8e8b1d143d74b25904a208a4c5c4af0cca0b3c35d480181a204723ffc4af0cca0b6435d47fd80ea0e8a3fdc6bb0fcf208c3f1c8250eee0bea3eac35b07491ec640c88168f1712c4164810d02511e161bf87738f5e1dc640c87928ec320243d84751895e1a1432186bb102e1d1640c88268e7b10f4081872b8f5e2064391471b8d0e1a92386c09d01811c163e587348df30bec379c72d0ddf20943bb46a1859a0a0c6d346438d0a1a920acc03702b115de24284428acf0cec2214535851e120408345338a6a14cc2394063829a14d403144c98db21b5221ac1a909e506f640681698f961ca20aec69d0e71056e2848554819b142c2aa404f82ba000e64a804f18e20a9c62b80cd03c2000c7e28c66819b057464a804f18e20a9c62b800318ce009c61a8143188e09440bc815b180607a46538523019a05a20adc00318ce009c61a8c4702f2013c638815d192a09440a1804d019a059a001c15d192a013c6388027186a050c0de8ca90a0a18a4153829718ae32340e781cb03a2300c6238ca7009a0944291816f0e8a1d1c40888130e721d841098003018e056c604817b046231fa0dec15d192a013c63881bd10261cec1538c570396311c14b8c8d046631fc0138c3502f615da0dec747086a31fc11981bc886b057464a804f18e21c3421a41bd991a013c638815d037910d61538c5682bb10d40ae8c56886b10d40138c35039a077c6338179188d057621a8027186a050c0ae88010eaa1bcc6338179188e07b40f5877282bb132439e8027186a050c0ae44c9886a013c6388027186a1414654829f191a159c633818d0991159e21a8027186a074c623817b099308cc63f4435804e30d40a18435188e077c0f681eb18ae329c601875b0eaa200439e8576886b10d462b8027186a15dc3a98739180620440f88642886b013c63881e7194e148c37780cd8e561d12027c027186a050c0278c7f019a319c0c684350e7220443a286f9188e1a8464a856718ae07942648c028acf1a8464a86f9188e10d439c8811009e31fc0138c35019a319c0c685670ea63fea350c6f9188e10d439c88110ea21d140278c7f004e30d40668c67031a050c12786a102d2059c62b84cb0e091be621a873910221d440138c35019a319c0a18bed015a300c0f781e1194e315c2b286f8886b013c63f8027186a0334633818d0aed033606681cd18ae10d40138c3503a607643b88c468de7076c3798027186a050c0ec871a8df3020c0d240cd819a10d60278c7f004e30d40bd8c47032a328c21a83091949033664a86f918ae0a6464680cd009e31fc60f830f130e0a3c4c8472b90221ce42bb46f98aee1ce440887450df10c263078509061110d60138c350a02013c63f814302f6311c0ea8c030396315c2b18085034a1d54400873d02bb10d40ae471b8ebe300a37cc04f0e1a31fa066c0cd009e31fc0138c3502861be43958c568df3013c63f8027186a1be438d8c468df332340e986f88ee7329c601875b8aca1d7a2bbc027186a050c2bb40cd8ee6311c3ad8c5703a603323b9c75b18ae013c63f8027186a1c6e0bd871b03b21dc66018753809a050c3a9816b098a132c0ab87070ebd1d4e0a187450e8e204440987390ea6055c263875e8e373254066871a8aef15dc0aa40cd804e30d40a181bb194a03345f6476d80b611ca3b3c46108c61c023b1c7eb0ee51d7e04281a48eb7013c63f8027186a) (ReplayFast.packedGroup 6 0x125e3e384968f831f1424b47bf8f82125a3dec7c3092d11763df845c8f771eec22e47b98f7a11723c7c7b908b90d663c783589403196c4ffc689021a40224fec52102db05140b649fb81da04a625881288d7f12bc35f49198cbe3e0a2bbc42b0aed1d6e0a3875a868f0ca41a3434d86520d3231ac42f0c69033e21880ce82c7052c0b14177829a05da223c42b088d110e2158442877b0cb41de434986520d221a5c329069506ae0a781aa8437054410d4823890e423a3d7c13b164d1e5e16f90488e53121c7cb4701882241b237bc36d140a0a444fe806d140601f43948c270e520a440368a0313f604f448c80e70dee421425d8cab0cae196c230840b14121c044ff4729852201b450189fb0a8e120437186df140e2824257865b0d0a19fc40188051016203441288190fea1f2c41187970e521ae462b90a70b6627fc20f84bd0b62118450083f7085212a431d84a10f5d280e240848720aa40bc2128a070dbe12f484e8a09214e196c82549fd940a0db4501854313fa083c036820120b631ac7658487073212ea4feca0506da280c2a18291041e01b410089fd00fa156c63449fd8902121c8568807101a20243e587f10e52429c84784bd13fa10042fd85f90b06423485550a7827a429c08350ad8d0219fc84e865b2157281c36d8a08a153003405450a781ce2462852c33106f1428e093849307d942861d983e4a13f3f4c33d509d8c762804222c42b0889426e2858655102f13842aa47af8f5e205c21e80d1023a0ab438d44458c6e03842225099a126163c35850978c9216fa1bdc54706f5410621580e12081163e2c787e2a12b149c2ac50938b2e193c35a509186b611ca847c421097942362dc89ff0f0f106c25e41b183621e1a845c81f0f431f2c3d050878f6a207a3b8c35307aa0de43b8879c8883143c2ab437b885601cc2408291210e116c22b81070e4e1ca43fa87cb0f2e20341bd8681065e18dc22050898fea115c3cb837c9203039c4805087885612041488547210a19fc22c880b101a1fd43e587970e520dec07f832f01a2110a842c481052201cc2a39083820e06f433f504f8962413a840cff3020d1bbe37782fea0ff03447eb472d88961cb283ec77705f91a4e349869109e541ee25186b28f2b20243ca47258e4a20243bd82faa07f12bc81f50798db21a3c594503f8d1240fa83bc6e3097d41d633f880320e7209425788230d7541c6412882320031a2480047018b961c02143c28720df197c33f467d8a7219f2836c54700e20cc41bf506b85da04ca834d0570f2110ee214843aa07b12c481e472d89620bfc3bb877b104a202439688070252116c33f50678a86151c508506586a60df23d1c5fb100e20243f846f7880212c4817841f08461bdc4fd89ff13fa1e4404e8353075620943d146f7a05e107c4fd8c5713fd002600487c90ded418e0738102a0c301b40834f7d89620b647be505f833e30ea82ecfad0e4d264e33f85b91326202a3dac7cb0f691c663c18718a0b70db403e905980da31aa626cff30e2930e66568c3902fe31323d1c7a307d9415e41287a2821300e403a40ff8212112c07f50558dc640ba7cacff30ef5159e215856698af151c23e807106a6102c1be49958f020c024c9c5f90fe71fd43f949918a8619fa4c7c77705fd2626724819f1f29261e20e8f9a92031a1c32d90088e6b0a3c37946f989621be2264c67b04e709cc40b436d931205041b68735132a19b44c48991130e04f448082c901ce0a3c3c5872d104a1ddc17d82ff055e315c1018993131e0ba426446f38592039c17d86f30f1541362ed8f9ca08f1ec43bc47359312050439a500985ae3e2e2578f8a8e6b264432d84af1312261c34482cb0d7620b43e58735027a40227f3c98d0cf51fee25787fa81c7038c7f3498993120ad44c4836d208e41344ca90538dc24146149831ca09b41344c9868713120db45938901021a12c44c8865b05ae1aec41687cb0e6a413e0738128a09b26241b68b2712021b9c073904d2092265416b8dcea09b26241b68b27120204342588991058a0b7c09489950e6a196c34487cb105a1aea7ffc4a91ffd412e0de867a84e72064402427184e211c41394fff8d0a196c21484790c763ffa805d00b0ced3e2e7c58128a09319b4822504793120b6c1b650458dba409a821c4290c7610f2820c651088926264c889872082240414780e705921e2c39688250eee26244c9901f855e0bea4c4c9910902410448080e7130e0a3c3c5872d104a1c84083901f090e01bc4c4501fa082240407389870f161cd43e5882d059212c44c89019203d4106173836ca07f196c16587faa07b04a481bc6f305fd40a637782fca03f265432d901e9fff10f43d787b510321f2c4028827103e19dc35c85e10d453f7e7d0811a931b3e7c40246a18cb61d421b6c6a1056a1a840a0836c930b10ac7ef436d930a0db448080ed09621a844c6811d02163ffc8149037132926364c289910512120432f80d1131a040c0de8f8286db1a8409d836d132a3f967f286e12077119425f476b90321daa81cc429066210e281ac8050cf50db61b689930d0a043c4c889850cbe04744c68f83100620944119000931b0db44c989910c7603844c6436d8d4205041b645d38ba61f8a1b6c6a11322261432f901d0dce40d423a848716a62d44480898901da0a24169810d1efa))) (q (q (ReplayFast.packedGroup 6 0x46c601f80430885175e3f184f30bae1b3a2b9c7c71fe615ca8d7c7330f521cc425891ae86ff12042a0806f020e41741bf51af813a0d4c3dd848b07d946b62408102a243120489c4573890215cc48c50f7895643da248c49107d515ce2b98102a1ef1a142c184830b6210041d590d3104e1e743d883d321ee1a8a1ecc3ab0b720f6489086b8a3573e1435850318cbe120487e810d0e6227ec3e380d1206146a6342867b1fa61ae28d3c3031b3d46961dd8024a3470ff41fd846f094204e22b3c4850acd46862b783bca33f043c08f46d18fc61b522e9c6d10ba61b4a8cec7750e8536166c58d8f053e36128cdc4fb1ef24666304816aa32f1e3419a519581de3dfa8c9c10f023946462d286b0a31f16941f3518d87560fba88bc59d0d61412688b873081e703cc824518b8b061a1c35344c3890e10942615189866237628c3c6e11bdd461608883bd0949460e8a5812ea3030b8c18f4ca985a627ee0768ca913f543be1a990eea2ff197c7f3517d8d2e1b5a8bdcfc90e1545e632f865b14ed45de2ce81c8a2eb039c654904ea2e701042c650ef80de43ba1c3c397070e11ca8b8c5290a4e11ca85bd0b7020945be1fc81f107ed45b60748102a2d70cc421d5087a10e190a84fc685213e1aea8b4c41f09813f9e23c863b09523f9a8b3c42309811f4e3e98742a2cb121c25f5163923245867e99000996f32dc5f980b71a4915de1a080df0aed450e8a1839ca2bf3fbc0a3459b8b360f828aec63b0cf5456e7c790fca2b31ec43975157801a01da8aac3c30f7d454e0448024a2a3050437b514f8c2a12ea8a6c41f0b9e18928a5d0d707e1452634290bca28f039c5005061852241828a2c41907f5425e84b86cea28700f42c6514180e2030289fc09d07e144f650885cb141944ee31d90b4a27301bc2a090ba940f039c3328a06a26f196c33d46dd8dba1a3c15d86aea26b0b8c3685133801a3f82898c06d225a0a44406912f82d2041a896c2910a861a02895c09d024d1e363c68742a2533aec21b8d6e8ba317542e884f2a24f144c1a54f5b86623d6a892c09d211d448e00580a8a2431e84416498d931a19da3c7c7b10f1d447e34387bea23b19943dd8828a237145c1a351198e6e203a88bc7c70cf544561ad83f68b2f1f1c3ca83768b1f165c2c7511387561efa888c4a107c9443e28b834ca21b027409540a3869a144c1f2409f813e028c012510b858241ea884c0710a8e402a883c54706d944161f880b10bf1440e3329008a203146c2c650ff9bb636040bf8d789f6709047d98248a1fb0b4c08689faa1f716e41f883ef08b2124c09350f98b661b5a87bc32f0c6e3f0a87ac2eb02651e1619884a70f0a10ea7f3cfe7087943ce84386a28f7312bc07486650f7220b435c50f187d640ac35c50ef81ce027408090ed9fe61f32875c425090e12f2874c353013a1f34873c79506f9439611c82330239438e19780d10885438622c8106a1bf127c1f350dd8cda0bac36b5031a0623f5a638c68f18e1281e0868a06a1b7014c03b50d38d0a196c86950d98da21b3c16285b3025a0fbc86bc7a90e65435622d867aa1a716e435c50d18a720e8a395c72b01fd433e33482170c69433624886b8a067125435d4f7d9f7a2c948198f7ca197120c82050c98db61a3c863c66d05d21b423c1c65b0f05431624184ba8b8313cc1dc85c107ed1f263e487d6a1871ea41f750c18d0a42fe32d86b8a17b1ffc7e98918a17742740de906ea17300e403b50b78b5620ba7c6c5db07f51dce1bf8773087103c60788f8c8f9b1cc43d387cca16b42740de8918a1673ef4858c2d7215f043482750ad8d1241fe32d86ba8ae718dc83f43f58ae60fd41de506f851241ba855c4852081429e16086b2a1470edc1f1509d81d20a24083508f86a60fb2846c03d069141b62a0900a8fa303dc3e8505b8b9e0fea825c0e10ca941260778024a06b196c804c6850d753f1e2c185f69f4f11947d14f9780ce04027c6c215019d3e2e28b834a9f071bfc33f4c57931a10e2593c5b314130ecc1fb473d88f618ec254843d0e7a3e7c22d9034940f1a241698f8a940b0eac1f64a0389260fb2480c4fb1ef120962238ff50491206634786d28f8b00243e2415d82ba0522409c50d06950dde33b845706ed204634786ce90130eac1f5480780820d2a3fac3a90afa0f923f5c50d068d1f7e01c803d08851f6e02c84728fb30d7427947d181e200923e7c3d307d6415c3cd47cd895a428a37fc47f0dfd1f2e08689008e0311dc380478385ae3e320acc50702b1161e27b85868ebf05143af421383063e9a0d2c1431f8d04ae258812a82cf05140b341498292084a0b5c14502d505be0a2816e828f051c0d24335864a0cd219bc325066d055e0a1815687db12b41f6443d885210f221cc42908711aee25786ba825f12c409741278962049a096c4b102591af625786bc8d7312bc35c46c1895e1b021f9c4ad07e50fc625683f087d712b41f543ef895a0fba0aac14302a91d3e3c1874e8f731f2c3dc47c390261f0a39dc8130e751f2640987de8ad31fd42b4479f8fea1e7a38bc7f50e2d1d363fa874c8f7720243dd47c79012201a3dec8190f791e7640c879c8f7f20943df47758eea1f623c6c7750f190d663e483588e3b1fac38e44d39022134a376c8110dd915a63ed856889a71f3426947c58fa2134a3e1c7cf09a5) (ReplayFast.packedGroup 6 0x26141d752c78a221952962c2890cbe1f1c3b4891904a618dc1088244a5870d8c1ff52c188220d4c94752bf80fa328262bc547094e0cc462b52bd853239fa95dc0a500492b160378ac4a57301bc52a52b78782209c81a4f9b883a3e6a923d24700fd4ad62c884f29fc7118c7f140f1822203c2959c2db06354ac6105831ea55f09f4956c2e3063920961608824a557196c53852a9856a0472953cf850ded4a9615e86f6a547144c8b952a186623d5203cc05700f10f063d88f9f095611e431d84390782264a8bed1d922fa169a223c06f13790f061e086a2875f3fd422343ad829609021abc3a907f10d5621d80d501a6264c3dd8439075a0ebc1ab83550c7a18e43e2482581c21944412529f9f7a42ba94ec57d0c6e1aca94dc2730cf14a6607389fe9db73b6c1a45297855e1bca3eac48708361f5294acdb509723c5a6d3cda709723bd2396c10d05921cb4944529383fa0db2948c7c30fd14a3e1d5809d024e435c1f647a38f4619fa946cc350dad4a1e9438ecea4ef49dc6c65185a30a36924fdc2af2316411c18046f985a21be424a87fa8baf0af436d868f0d623dec2c985a10c92175a3ffc0e9020627ec3908495164a1ffa945ced31b3a12e47615289821a0b2481e52879b3212e475f4dbba4f236ea942c65b05a20bfc81e8777092a41ca941d07f092a413a940c5810afe1f0a93fc2cb0dde493293ecd8f24f73ac425c8eaca4f33ce425c8f26a4ef3a8425c8ea8a4eb0b2407390af1f1e14d2939c483248149c6240828f0cfd49761e78eb6a107120484151859dde12e477950278db6409a78cc2730d453b5e1d5835324b939ee7788e7b053e3b5a5edcb8f17aa17a45ed4ee1857a3b6e06e81229d17044c08f4e759cea3a2c770829f1e3139d676d8e85052e39d276dc2a705323b6a00ec01d0862461262bc47918ad49be0eb81d30dad33fe7818f11079e33fa936c1cd039609e2935c1130776023a934c151029a09da8f0c2c923c1499e1d2839f24cb14342c64ee79d2e3b9c14f8f2a932710a425387bc8d03196c4c946798cf211243405263881e15043c25261964a493292fc65b0b721afc815918c98af315c340511f821a447a736c4791cd920f612482410c5a086a41dc83b107a009292dc85710b20092638c4bf08c631c281dc2cb055e496a09bd03b026d3e6e2e78f9aa4bb196c34485b921e1496e32d84a70c761d423c3c4870f0d49662c18922a4af18dc92ac48324a703847eb47b7895e2c943db848d20fd45ae253916aa3c30b1c165893aa353196c8d4518b8956462a830c48120c142d624090b4a25b120489650bb890242ea3c2c4770f09472e0ca91e0a13b13ec8e5506f890241ba1acc48121390c9e1938358887f145c21f51c98a4a472287ac0f521e905660a18158a4a33ef48274fff895e3ffa927c48308853f9609f8fe4a49b1a24165907e892316e424886bca4971dfc09551a587fa0fec1b191a4a4931fcc2fd52478cd6199c7ee85bf0da51c26215870887eb129404583f48993196c26486428f9f0eac3e75245849209043168654a4870ca4920c0e1088548fe157918a9f8b3f1417982f51b1948f61719044a477160c31d8f76a473209c91bc7b10d450f6620283d8910f120c7e1488190fe221c2dc8880987f0acc1904c39987e30e40c581971c0148b634c84a4a1e711dc23e88ec9cdb18ec8794e399ebe3af42f28f60995b128c3584c3f995a39b40be8e38842730fc91682131bfa063c624523588b604a2886c2d72219166e194832d0b3548ce3479231865a10b408784a4a45f167415f86b4a45b30fc6348e0f02fa3922915c0f908e548a60dc86b4a44f228c19888a8a44b0a3c8d65223a3b2169c2b686cea1e712a4879843c9f8f104c7e3443f887e0d3235dc6890d75473e39b882f0d794586240916120dd17268e782428b8717242e184f28af715ec2795221845e47a290fc19106d94876287921b8076058a909c60f041d47fe0d481a7242647fc0bb52198c1a056a90bc39500f9485690a8a7705a6260a90ac2d705aa24e2909c4e302ea0092908c05700e9483e02b805303e94836169894aa4171d6c38384f4a41314ac903c05702ed48162b18146a107039c841515f8aca457a901c05300e9480630491f4a3ff006c27951fd920a0b5c4da51fb85920b2c48a51ef809647ba8fcc3750a9547de2b28146a3eb01348f751f380ae00928f8c04d02d547be291816aa3db177c8ec51eb8b2a13ca8f4c2350241479e0738126a3cb014c05451e3805e05528f0c191032e317a8efc243087e09028eec02f1ef1476e1c78ff4a3b315ac2d345c78b8e0d841fb51d7872a143401e834c8b2f11f42a08596a3ab00f42868395069546ee6f48d9b0bde3792822d04508c646ea8e9d1d31c3637f40c38c36a3a7474c0bd81931891474e640817d1ca946ee0a0901ca0cf0d9c2a94d838a26145c35a4c3f987e06440c2819d185130fe6c1819702fe30fa6c1d1bb185935ee6108d8302fa35ea7dcc36d20ce3ee451a51d18492473e065821aa39b10dc4ec51cb82fe055a8e4c5fd02b5471e34786b08ffb14e400d801306521ff28e2c01900361f8a3fec87110e615043fe8868a3873f2427a51c1853e3a328dfc417097546f60a5814f1c1146ee0c58df2a373120c25f51b78a4e19c28dac13b233d32962318ca4a3671b4c36a866b1fb9)) (q (ReplayFast.packedGroup 6 0x155226ac4d5137926ee27684e9065a48b2380c4db09c6154a1e0c0710822151c3c2431189ba13942aa42e38962043434383c08417082c4dd814105c64074373848700fa48f48bc42e385c6050418891650bbe01f42ad91490a86379a188c9dd01ce0b8c0a086e106220c543808487097a28044f48543052201b46d68399182d1c062ef83bf1db6156c580865b13b61c044e08543052236b24edc9db052236ba4eec14113ba459458949dd81ce0b8c0a086e115f60c347a88487097a28044f482010a8601b44ee8d969ea309f42ef83bf00fa156c76d8b010cb636bc38089c1040201b460a4daf93b62b14586c54321052c06586870115a52bee37082e302822bec2438787097a100415a831b058a2c0414889e91ea2275257dc6e105c605041df82b51db60c6c57d89c1082608041489276960305048a38b009b53010c8804b01858a039c580809d24ee349c096918703e21cc46d787c70bd241ba57dc0e715f60cc46d482891402461e16d8a7695f7451c58647018a820cc46e942e385c6050438082bb203a1b9c243807d15f646042238c2695f7130430a86b10d1e45e2380c0e705c607ec0a09187160a278403690610e4e3eb438b87011596121c3c384bd15f61004386518782821ba48758b1380fa46048a442e382822c4c15d901d0dce121c18f807d05c645e68a39179230301b46135179a272270a589d12d228e2c4a8a4c9c1227301bc613512d8dc2050415a9180a23301cc6584b1382822c4c4f490bd8dd243ac036904380fa309a81acd83068d0d5634482d720fe209c4148f9f06a91f1606987c49fe3050415d86e70641135e26b8ff0a06719ec4018fbd164a40cc82750078732156a7dbc11104353c468e882429377495c4dd49ff8cde19a47c249dd873230524ddc20b090627740a091b9203a1b8437489bb04fa0a4c8bc848101ce19ec4018fbd226227fc87e89a49bab120c7eb8f8b249d27764ee80e1028246e4188812293bb03846ea8483028240748dc86e10dd226ec4ee82b9063604741628f109ea3027492f4f1182164944401912d1232268a4eec0e713b93c261c787df069537560a082b5256527765008a3e9377451c5894305860a3d441818dee860b0c5c1828dcc8e131794784448986be1c221edc14b029e06fa1ebc3d709120f6a2e4c919223243f219bc46308ca09da105d2cb066e3e0c0a0863b0416160c2ef80d10b92375413e829313ba1b8425f916508ea156c96d89ba9bab160c0a082b50bbe3c443708dd522ca156a788c2b51e22081c31d8fb68b93050431d820b0bbe034434d83bf0b5a172413e82350526277437084bf22ca11d42ad807d1376150c71d8cb1031e081c76549bb937644e44ce49dd93ba0b5c82149dd8c762774535806d0a8642ea2e4c20b0bbe0efc34d85ad0572139c0a0863701a2401c3708321063a4b7c16f85c8a00f177c1df869b0b5a0ae41038f11828218ec18d82c5200e3c4481a9063905a1c148585007a00e410e81a88291fe6120483150078c76401c20992769fa73f4c80b500ba49220727dbc7cb1465204e1c688129bd705c413d4d9d8bf61fcc3934337a5963e0c19b8141230e12ac105858325d237ac19b81410416160c0688def062a36747db9007840227726f5c3370282082c2c18deb04160cdc15a80d120161b84803500b828237ba803c5df077e1a6c2d681410b0612ac96682c5247236c47db8f118522277219bc1410416177c34d83bf0aea4b7484d823f066d37563709165063a3c447b682df0a82150c1448998866f160c0688dd51afa378c2a08543066e3ede3438e6c9e1f11e48214ea59d4a3c3c2f58f069f0703849654e3f88fa1504207900a866f00dc28383370de21d047bc4ac18ae2169a4dec4df0b4d082e06884ab0d360504070820b04fa4aac24089bd0c763edc1498a670cbe38fc37084c122ca10047c18ac09c7f197c0738b07200e0b6441492e70f8e1da496449bd8416038485e92ab056a09f40a080d1077e08d414991490dc2459471f855b1db63dcc7ae807d196a065c1b989bc9f07151c0398f82a557050437490eb01c201f4955863b184e4ab6037806d13754aae3748141217a37ba105c0e1217a050434d820b05723c5495586e122ca0c7416f8def0c763edc5338ac101ce197c84252ab81c2050410582b91e2a4b8410590bd25560a440a082b925aa3c56374820d0641082e07090bd0282082c15a92b70dc20c7416f89f3255a0a2478a52b781c2082c95b52ad8c7628ba955c1411b6142f60a082b504724ab40708239056a18dc0a092e5217a4ada8a4d2ab1fce2c1c8a48a66a17b42f410392b305224b5a85ed0bd25d7081c95952b789621a1c51c810d256d4ba616b9238a5cf1c843918b251f3e40d48218b06a17b043485e52e58472082e15a81410dd2082a91cc68524714b8e2c18deaa55b1b8495652b785ae28e495b8a2ea5c318ec3e58b06a17b12042588687255619ec40283c114ce42f458352ab8cbe4aaa96fc1b90b594b7627392c6a5b7150c7b652d981ce44aa96bc99f140e278a845c4ab07b6422c35152d58f96278a969c26d04d611ca968c237075d3aa67548f130bd23c3291cd23920694b3e8ac86a289cf136427385a6a59b081c18d52cb856a0504091420b84160c8288fc4b1223d4b268378105031609523ffc2d90ffd261678c867a875f) (ReplayFast.packedGroup 6 0x1e7493a8067051e4a2437982ad140204341718481088e121c82a81fd017a02dc4f186db0d1e12ec7bd86b1083618dc32786490afa19ec33c83d70cae115c29c832f0d9e4a3c1d1856b11c2238c3ec444786aa0a3c073878b0e621f1c93a92890de60ab4500810d05c612040fe80bd00de270c36d868f1ef618dc33d865708ae1b3c947913d1626111a2dec41b06b6121c8a187d486ab0b8c073810d06aa0a2416090cb0b7a1b6c34786af0d6219242df85f9090e12ec200841b21922914444888b0756027486c866b254d17e636d868f0d5e18dc1448413090243245208a470a8201bc19884a70ee516fe16086db0d1e1abc324864f0d6217e43b383ab013a4b0420390d90b7e19b482a8a488ecf1a3c54a88a5114e42622fcc5cb149222c4456866d117916f61aa829101ce28044da4355821a0b8c073848106aa1b6c3478f7b0c6e17e42e48767090e12ec200841b0b7a0274947812708ae41223b3c481130a44c44d345f98db61a3c7bd863705821ac407384810b9217e4083806f0b7e41548648a488bf3120439085ab1f7a203c857867b058a195c81345bf913e227484b8a7e8b7b43245224355821a0b8c07384810582432c1aa8a011546104c25385bd07560274947812708ae1cbc39887330f3a1f1c7f987a90cfe19ec8d6918d086e17841e945bd81ce280455188bf117616fc4da841301ce280424090612262080403687670e4e18f431c90830afe1fcc32e87c30bf21fa42de45bf8a8626d21aac0e706aa41545008aa886ab043407383bf06aa1b8c81a8a0115462a142df83310822376425a8f5486ab22ac4578aa9153a0d5453f45bfa0aa1b8c54284bb2582107c54d42e385c622dc557828f01ce0b24379878b251249d4156872f0e621e747cf87c71fe646b42df8ac5840607f44f04abf84062b2a2dfc0d1021a0efc91c85cb0b7e2b142538d9d086e02dc03780bd07aa2afa6cec4a701ce120433d843908ae0cc455f80bd251d16fe91c925524e6120c8188daf1baa192c19492b9002219b409084a30b7d2abe45b82e315330a3c0739289140229360fe89e8916f276c1714767a0c2150c6ce46d58ef60bfa361c66d05d21b5a227c28f0902196c168903286ff0274602407f8dbe01fa171c0e705c604341bf8a99013a049c3988ff320c226ca1bfc0e714022abc227810d15420dfc5419239154e104c4d990610a86080439087271f7a1fcc09385f9012a16cc7ce46779f7e02fa1bfc0e7258210441988a990b962a9c1bf82911365113e0738a01155e043445b88b9090210ac92a848301c218dc2e48a4d0cda113c2bb92390d862a9c54c841307560274947812706a2115c39887331f521f1c3d4871701ee19dc1f785390b6617a406082e900ce1b547ef84b90749113e2418a8306f626ca1aac331094e10a408680e7090212c432d835485c7113c84587670956039c0868687089a38fc171872f0e46049c8308095209a26aa71fc0e709561a1c086844d152638fc3988ff320c226b271fc10d01ce049c04a904c8ecf1d9c1489091135a18ec17188050f26269c0378e3f135d424607384ab0d0e043422685cb13551d9e07384810ece172c848863b14fa2a7403784110a824226083908321121c9a848c0e7090242441718723020e418403789a6a12329f44c28a9c8ecf039c2558687021a11342408a9314f60b8c0378723020d172e36f85cb083e45a43b384baa1171a1c84584870956039c0868a01089a2a8c54d82e308361cbc25d81270dd602547cd508b81ce12045008aa3150a18ec1718411100a1e4c88489b4917b1744367444f917a495493986530c96113c14882890dee0af413e832f065218dc0708483085612ac073810d0d0e42442bb844d2116222452285d10836440488a508b81ce12ac0868687089a422c2c191de889b12c4226508b8cda1a1c08684ab01ce1a8c40a881d1f7a1fcc8578127058a02748ef8413211602b40908fc7094643e28efd239115a1b0c54a50918d0e0af4939832924aa192c329863701c212ac1df8ff51f16477c008800f0242086c251866d0b7e4a3416290af0e5e1ec44d785830d4516fe2df86df0d9d22f60738a01089e0a444da444f889e495493986f7065e0ca431b8483085612ac07384810962043434385c9117a15f42c190910aee48e44568a490d862a54226c3ab013a101c9478127089a49163de872ea1230af49398483077e3fd40e4820914fe0dec4d748bd8956039c3518815103e3ef40b48127020e02cc055908a889f495431b844f0b0649cc19492550c96194c31b80e10906039c0868a010b9222f45278aa901e242442bb8425136a41843908fbd024e025404e8a9b0b864692848ca8506f626d2361c66d21220d6c20d80f70fa212ec7d083bb094a1b0c1fb52398dbe40ba4c2c48100de150408381bd0cf1113e34384ab01ce12044c286a3089e196c40a881f1f7a447c0b4810d024e0ea41d58107012a2a6c0378f99150948b633682e90da9474632f82830cf5461e1d58992a1330b0484c50978b1e425a8bcc0e11b5d4526124851124891a9631d86a4a1331b6484c9078a203128409050978d1e0b0436c9093212e3dea7a8c64f0c9230d26d7c6531fad36b67de8b2525052c4e34786d9222d2c0635886af0c8e3e1257dc11309492776251812089131f4424449db851e4a5a4dec4db09c6)))) (q (q (q (ReplayFast.packedGroup 6 0x3ca603792748c5f149c317855a9e4b3ca47c08f250bc23c9a794cf291e5e17b479a535d80da11ec7c890aea6b7064c0c38df6a3070d4c205809d23054d6601c9202a6af14048ee535588fa102c3ca8ff320ca19cc81243f58d1e043c09e90190db6117c23184650d9e0fd47d153538b7210343428fc70fda4d4682b8b2510121ae622b86b8a69f1ba42614c3f840e30fa958c2e125614d363749166a697081c1905349882e4b9a9a3c1c50476070a9a2c13d097d0bae175934381ea4c4a9a0c0e90512040a99fc2810fcd4cf632d828f0ff54cee09e8c70a46b0a3c81f51b185a248d483e4fc58fbe37526c7d1b11f8a363c6d246f58dea1d7a2bdc42d085e126424d857a8c8b140c3224789871a0d1a322c4370a621e2432243878c360e1c2ad42258c52031c112406180c605dc03084729f973f2c27a532f872a4cba900d2011ef1484e0dd9212a2af00548ab5339802a003403a4d73806600dc6b953378c5618c4123439b873601f21cbc3970ab54cd60bd8f78800b05ac00281469b973d1c6e584b91e9d468e17685db014e468a999cf510d814cc6140901ea2db0a048b6532f8a1a1562812c47f20494cb60379042a6570ae48da50458dd245a2172c2e52089045608a8130a6530efc21983311db63072993c6e322d11cae395916a8eff04343bf4f7582fa063c72544d58bd217bc7ba415b89aa056a992c913121e160c48453238f62462a990c4cd02914c7e98f8ecb0bce3b1298fc5eb0bd23d8a20cc3b308323c8298ec0e30e05112e225845906f940d62429034a637043c07092a8a633116c8394f8985a21a1435e8f89209d414631d844e85bb0b7482853178dc246e2866ce0b1c3606146fa502b821e04d2360c68f0db61aba12ac66504a912564ee86b0892719b436b43ef87e20fbc22b90cc87e704f4875412b825a04ac22c845b092612541f9902b0d814c560a084bea62704f47bf501f858e407a6f4c5b91bd14c4608682c902554c3e16b82c9153531c636d8c70a2d711dc8b551ff829a47fa2b9c2890ae5441620691048ffb0cac3fe5131890244c28d7c40b235d44ee23c913a8ee3100c3b8523f895648fa986c36107fd189631283df0c3d4c2e22b86c0a61327747bd46ed812e1bb28f3c09d021a479a983cf471e8a17847a145d98bb20ffa839d0730eed48d67de8b250d7a1afc24a9234a60b0cb419483e6a6071a143535301998602dc6a352ff80de26fa248c6bf08ae124206ac06d25fd01ae03580d502014bfe14281069407415c7de809d025a04ac22c8a02a5fb039c096524b8cda0ba49259032a53b03740904b0196024a741e952fb8862086a979c55125e54be60558c9aa5ef119413d52f583fa2732979c54f09e54bc614182cd05fd4bbe1db808ea5db16940e352e981ce0a3c944467b851a19ea96ad2d502410eb60a883aca5cf0ecc1fd52e581ce4892970c431085e086a96dc20313e545161d99144a5af01b44f152bb81424aea83dc5a520f6048296ac4a107cd4b262368064a5831f4413c40f181b203c2836c06f20d9440688083e2a0470b0407089dd20454ae6148828913354ade4d1854314dd4ace24f86c29947328c718817d1cc94aae174926f04f126364c6843ca54f45c42aa42878a860a1a946c5130b194a0e8a38aa8a4bf00ac2808f78887f010421f52519b3e0be46e050758cb641d2925c151029a09ea924c1dd0d85409e80c8463204d477e06891749b1f0bcc17b8d8e9bd703dc6f551b19f8a36d28aecd830b19450e1618e8aa27b14342aa512586a6100c1bc511780ba05da886c5130a223f0a884c4a1023d43e60738f91024d1db602f876ca07b192c8674ac588f2457254cc63b06ed29368a389db021a2a645628a770506293481e40a381460f8a562ca9913b60a3c1648ca71f7a1ddc17f82f1052a2b1436f8db295330a3c4ed8a9921f2039c94450f98cda276c174807f158940f616680ed207943567df80c08cef19dc09550a38e4214d284cc2bd0245425e21184bca12312a4845c63b0b89420e086910ca09b141c27a50499f2a0c0281bc20305fd40d61a087df236201123bfc77f025140ce61a86c2a0630344787c4a91e1d3f7e0c8830089130cec2b390a309113ec625485c49f3b0a3c8ba4577840602749254345868a221a244c5770912038a790c59f07c926564ca880e9c7f1b7c8b34deb8cda37aa6d7c44b21a936762ed86c286ef103c1bb4d9383fa0bfa692c20324fd2c4e1988b0086ef129c198854106ed2c0623c84a708712abe3479098948f33ac63580ab1a9122b604e83ab11591cb60ff8543051a1cb2522c513068d0dde23e837694830b0c58949858582048a471c3311e41238625585c48417082c17148bf8c6e15e245ec64f0c9213ca45dcd9309723ada3b9c3ab013a1dca1abc09506ad22de08682c9206e04aa457c487083612ea456c12d21ae1dca455c66d05d201fa1bbc4390f663e7c7d6880506ed19ee2a186788af33ec433d43bd8af20ef244ec2030601222620383d48ddb026c3764451813a0eac25584b1021a0b24343812b089a1cbc22887bc8fd30cbc93947d981a204823b9c40707d91d9e20883ab2249096e12d84728e07120c7eb45f9890e0d6c20d839e8b7f0cac38144478dc6445a1ebc69316010d5669284b91a8d0b8e1aa828f01ce4a2410180e706aa1e2c39887c70e5e) (ReplayFast.packedGroup 6 0x28342068dcb0b66427c4f58c7105da03a432f82c7142a371417f8dcf0af212cc3bd863b0ae6283a510d02b01ea288450584172345372e07a90d30dee080c815840d05da372c163936313d5372e6c890291b9540ae86986f701ea285c5098f7f84064372510c0f51efe28542c185df077e16b486986f70826080c5104f7f877e03d486986f714260a3c105891b07ea349450b40f5a0e2208c24390d30dee1e1c25e80f52032080c7bf8a1f21ba288a7bfc6f704063dfc51490dd14593dfe37b84011efe28f41058929021e4dd2814c1dd03b640aa7bfcf7f025b039c04e82d107de04b27bfcf7f0eee080c16582ff051e0a0449282e713e93dfe2dc868926a103d62ef88230b5a121c25e84010f0e1bdc10180f520523dfc37b8a2b229627dc173892705c628ea8a5c203097a100414082ff0eee1dec5018927021e28ec7f980e9244a034408d5029890e208c3c380f50dee40a48a58a3f1476082c4939363058e27da8a5c2cf05a227dc1738926a053121c411878701ea1bdc10185df0b5a12f42008f7f8b062886107928681eb1bdc1018a21143203d450f8a4d123a4d8c4f682c70cbe03a4240828f0af20bfc31d877b0ae6286a07aca210dee080c51186850b720abc8d8891d20520b141678f7f01ea27b2814d0290d7941c686990eb1046121c50e914b12460b9c838866aa2970b8c51a5071821e1bdc51a865f090203a4140914b203228e416790711001452e51a86f7146e4dcc51790fb8c762b149a48804a1a743dc8a550c3a1a60eac2dc83d926a620ac05690c2a1ef46d4243901d104643ec493891d21d64c542558787124a248c92c86e1123e24a487b90d30d0a2484413863b246d43ee243901d104646b451090eb262a1e1c25e8a1f143a1b8450c84011446027486983ef10561ea487d51ad890e43ac98a820b0f0e12f43708a3d146a28a420083ef2161452e509914b12363f9408787af142e27ac800828901d220a47f992a92359452e50980e722961b845008a16a297039c8a58a151426082c505934d142246e4507863b22620db28a5ca13140248f450b512b86a616e404e914b2255123e8d787bb091e44aa801c47f20054dbe1a9936ea1db0274205835301ce43b4812539988fe01bc8745397924624942a0891aa72b248c82a891a9e5f006400f80a91e5d4e4e0688122a553034495453919caa0644722538fa6b6310a3b8c3310ee14e360869174a71701041a4538981d2409206ac0e901a9107620e9114a70f142c32a84e189c215629c2c33100fa327a9c1c06d021a43e29c0c35308b94dfe160919f827a467a298c0350a61449e01e9126a6fb37bc6f386751b654cce1b38076844b10dc01a8224a113039c240828f0a8210540379088939f273c99992e912c9273e0fe89cea52b4a5478d537780de0a3c20a854105fe1dec3ca8ff30897112c8125333827a043c999937515e14d263d88fb0a6671a6c178828f09024d24572863b09524ccc4b28fb1103e206c0b487b50f8e4b3421c8daf0cf22ae41b98534a6934d2434d813d266625929a4c69b05e229344b292cd157201bc92b90b505ce29827d7c4790c76407c7d791d0a667276c57852cd890e0fcc37593448f8b03a42b9406b88f6039c037806b01820df40808097013614fc3e243ef8e6e20bc39987a9013a16e41f74455904e1cbc34484550f154376147927ea17342e408d509fa1ea128c86e4c4785a242cc623502d8506407a5ebc479172718ec32d909e94e317942f78bd694df2e0c34f8b928d231a448674a6d9f2a03fa159c2b32599299e0fd831a94a3105c1f149f38dce13024cfc1fd018124d609f901c912b02542ed934891270cc4892466b926a2944333866b133e29bc3478893112a1b6c16086b11f0a27ca528ca7126ee24d4238899f14de224c44a810f027a29267d1902d01ba036404f4935a6fe292449a810f26f929264cf8a6f14ce29b431b82c114a22924449889526654dfe4cf8a6f14ce29b431b82c114a229244498895027a24d4999c44f14e21a3c36d93330d9d4a16073828f2509299e4cf8a6f05821b045388a511492299c087893514da418e831924c94cf4df409e8a6712694df64cf8a6f26eb0b0408f4a67933e29bc16086c126ea29c236acff30da9267e533813d133e24d29bcc0e705164d724cfca5114924a5c145899e94cf29b45288a490d36293449a810f26f2299c31d8fb1103e1ed478780d1023a0af44f9537994a2292434d8a4d126a4dce0878a5b81c2046a528d37914e24dcc52d81410dc2208c9968a50a6f7050437082b5063d4dce8da937312694de68da9377926a4dd60738a0114d94c5e0a09316a36b0ad48da5373841629b29b8d10907cd4a9e28792a69f8305440a68270800b148c2b2800489973fe47f78fc109961d7a651d3711bf6062c651537182a6065c651536f85a2039c45646bf8cb61afa6afcc0306e6357a9b6c5090b4d1a86254863b0d41403e373900e8d0310343405027858a409c48b936d22a21bdc14986e706394db616590c91251409e16382c522a2409c16a8928a6d70a0c3f3477f85921dfa9b4cdc90bc2372a9b3d17b01254d962b1808301261dbe3b78146a6c7043c87a5361946a29344914a8b951625141058aa4999b33340558c14a6bf489c44f4fd59faa024a7c0c2ed1efd021e043810f01513cbe0a6814f03e9)) (q (ReplayFast.packedGroup 6 0x23042dc8689217e20a43ca882b0f521fcc191889f105a1c1420687bb08b2014408682d7013a04ba028c073116a23042dc8689217e20a43ca882b0f521fcc191889f108204f491892cd05ce208c445805111451eee40483f111460274411813d10810c8e206847d0a820d4c4f5405185aa196c206883106520c8c76b889f22ca1aa4443805111511da636f80730026006c817889f00ee102c03787691146108c655476980e61b7c817889f08160d4c35e88410d7f32949a246bd821a039c947463d80de233a31cc09d0d12103431c4569911e15a446e444d81ce113231cc737105e1ccc3d485b905ae4c2c1f845b7859614ea2cdcfad224915a6074911d200114ee34485b90d790946037889480e7239429d88e900e6229c194828f0ad2212c919813d11ce4d8c448865f24e609422b4c073114e0a3c2b4929711cd15a603988a70a7623a436d868f0e6a0b8c156887f2322234a29dc53b1096039c50088e48a77239403988a705964054448828101d214ec240813d021e200229dc073114e2c9492688e487df0cc465043b1865249ca193c4230b35094687d88de80e701cc425813b26360ec447388e511be18ec27684db0caa0c9c4488023043603a4144801309c6006c435817700ea01b463a8c4f04a24d7464c82e1109501ce193889101da23940398a0111d101ce1d888e711ca0ca493988df0c7613b426d86550282004c271801b0dc24594462886b0ab201ec2a38073195d0ec61d8923d11d10ec619388910dce4c5423286bf140e212a193c29311ca0ad43d7884b064e239c29d83ef076114ee47282df07631f2c47443278282403a154c49b08e50956073939884a7166495a4051a15a20a43e38479050e10a43b4882b104e1a2425780e905122464837825504a61eec31e86390a7601440b587470e961f0c9408327076216dc2b482a9132527de24387c493d74414832491f815a2f8245fc2b91e29046e9c5811a912b0d4c19883ab224a41a41f648378296054470a814b1c520a7c8de406b80fe4dfc03547b788ca1afe17093128b6b03a441b444b859e03a481287b70e410b361b3932c80d7112c0a086bf00d601fc37b88bf123e1bdc166828113d6082c503889520aa1b8c2da85cb20f2118c8028a1921da282a44ac64914721b6c3948a1100de43b47c98895144d27ae4f58a3520aa284a4f5c0ed0502456c812491f8cd641544f5806f24ea27d245fc6f70bbe22fc105891f25b627b4844928513d627e44c7c6db0e51247e37b828301da080c94448bf840620e44fa48859f2a409241cc0ed05024a2241bc06f08fe0a0436ac6d5020d1afe225806b00fe245c35f81410dee20dc4919121124920de037828108fe03a40838721164a20e441b9001155e24a235fc6bf1249220e10182cf0922263a35fc44b00d601fc0a089170512120432f93950dee080c24689290db61a3c1609027117e3dea246c28924fd112e03f806b01ea0d9c23f806f0896249448b80e906b242ec32f85ab272e1b8c9938b5316a24e0448f444b81ea0d9c99680f50dce1b8c36d86f708961234335908913e912360738f7d0502283a225ca3d13f2448451c406b80fe01ac8649015147a432422589290b6a1b8c2468a388b6b082c51186f70e523ca450b444b8dce050407a89f721ee3ee41b6855b00e601f4658406b80d601fa1e0c06f0a82105480b880b101a3eb40b4844a80d7287437b83c10d7e27dc07a90cb05a2039c34492992162280485984570cc2198c39b8883110a28d451887910e261c844178415040601ac2da86bc943b1afc07a83670dce4cb24fbc0f506ce1b8c9964927a1da28a235fc3c102821bdc16880e721962804518937906d90f061e0813d124a0f040a086f706d70a3c1b543c1895e0b9c07a847f124a1afc241892108521a2449386e3264e459c48f891d00de0eac2538331224a0f043c880d10f7e042c08d43c187820db2493c2e70d12249407a847f06ce4e5c160902720ea09f4147900f0ded1afe17389250cb603d480e90770dee248c147901724c2200a348c17b1d45192651a820b14390b763248690856f0adc16e455d89723aca1a8c65b051e3f4c35f407f80fe28fc51d865b2532249c1a8901513ed01fe1a889f70cda0ba403f8a3714764d0c49383ef091b1bdc22ec20325d10fbe0a082b520a50dae949927e86d31574610435186a2249c0748a3b0512280487e82d3147e1cc41f78ff320490d4651086f7027a28ec14484810cbe03a407a9025224201bc39085ab146e42ec592836b06d211741a98a2b083e0d421b4c48d16a2262c1b4436b895e2d4c1b4c6df147d0d462d8836706a20dac1b48c1f1ba2423401e90db1f49288651d865f01d204fc07a908506d9285633692aa941f1c848124a0d8662302243dd0b320f9124659290570b72103424843efa53e1ddc50a80f522a20fbc1478a3a87df0bfc1019239146d04ae2dc83ef013a04aa07ac0f5142615ce07a8573142221ec36f8e3f1416082c25f8ca5123521ee07a8a170ae6284486986f714260a3c240887b0846459c84b85b10dc611945078a15172629341629313123521ee86986f701ea284c1478a0b10f6285443ec2af207d21ee07a8a130416246c0878573142221ec43e907708ca29222b9c0f50ae6246c86986f704064ba45094573a1a61bdc07a82032056284c14784811442) (ReplayFast.packedGroup 6 0x84c06890ef10d10c8e108812d00a21b941058013003611640a0934d00ee44e446142b3858a0aca16dc2db0a820c9a16dc32311950846028812d076213b426d82db0caa08441a886e1228e23c431d88fe87e323ac31d88f686a30ec40a083290026006c6ec91650e02379c03d8c27255a0dcc182c63b119d0b6e02886e7247a0144096814122ca1c046f3914711f21504468421180a204b4105814109d213b401184e31bde1b842ee8ded0422368c10d829305b60acc4404211856a36fc19484e90042084414b829f060a37346c48db1048606ac0d982db26e24ae2096c351025a014419484e309b611640a083b1269a2114426884900de20d42ac854727090d46128812c85770aec372813b2561094602886e90f6e4d12096c051085a05040968fe5021e3fb44dd412d80a20ec403984e909da138c26d8851109a04b442c86550c76094442287010a823dcc37085dd10c216e47b742518282208c1f9412d90a201440a086e722ca1c040a086e722ca21142a08013003620d403d911880a316dc096825100a201cc1a883f1013a4c4439b882f249a043416484ad06520cac243857708ba23e4336848124ea039c7ce806701a20e7c9278401084212e447588d70852129c1d584970d0643622bbc8230416117446b43f186a216dc096825100a2121c1f882e71046214410183f32032437443043f39092214427484ed09b60ec442c86550b4e213431d92e287e3094424383510b6e04b40288329065604f44288203051e49fc43083f1097226f41ce43f18e524324424885109d213b426d83b110b219542d3923b10990d462db812d04a2014403983f106520cac04e93110e623ef439b87c70eee20bc92683510cd623e432f8283205a121c47b86db0d1e120493a8f7b00ce18dc33e83a286a302749888fbd0eee043416485770416080c15792f106a10fc62db812d04a2014400980230042006c1f8866b107604f44118203111e0a3c93f89fb0d790fc62db812d04a20144194865f05060b1c1f98851021e04f441188d7090203a44008b25249a1a8493984ab07e223aa1f9c05104a204b41638283206e1dec3e38ff306520cac243906f07e60d6235fc20305060bfa35ec0130046008400d883b113648cc44c46a190a223e491988f68b6f116412843f187e2422a22cc32900260cac00d8487084a1da21f9c06721a10fc61398ac486a30ca41968899111e463c43c412d80a209441a8905500e623d4206820307e21b6c47e82cb025a124442a8777027a0bfc1738281112d0fc60288251090e1164476934510aa0dfe164937910e50d46028825100e6116447688fb09520d4440a88211f7a1e046538855027a0b9c998889686a323ec157868706520cb4353857d06a21af421083e086a304f41f9882311ea462c46c43278a8e21c2191c54310d109461288051064e0c8c1bf8351027a01cc46688fd06a610242db85b9105220ac7f987a907e202547d182e701ca225c1f6c28120490d461bf813d00e60b9c1f682cb0b720a3c1a8888311190fb6468889b04060b1c9bb437f919623d447c865b08fa01cc1a9813d05ce19ac141844a86470c9c128805100e60c8c42888f511f24934416870521050c8e193805100e60c8c46688fd10aa0d4c20485b70b7220ac3d4913e86470c9c028807306fe2114430924d0b7220a441587950f521fcc191437f80a20944193807307da11f41bf43eda0c62342193c25100a20c9c46688cb07da48cc22e884487db233424083b1119e231c4ed863b1f62211440d813d26c61f1c8e8888c864f094402887010026006c03b8327027a0b9c176806f1842306c163866b0a82225a193c013003601dc380807309da008426d80a9064e0ec4879865506fe215442c8851109a01bc2a0863b195d0dfe65387330e2e039c08682c9081601bc04e918324ea43a406085e911e90c9e009801b00ee1c0436d832700de0dfa193c85510a201bc2a08cb084a30144039802100360c9c128857301520fb431ec69b148201aa1f6c4ed09b60ec432a90f30026006c03b832907da21542b4840b00de039c04e84231abe43a21f6c013003601dc36f828f07da276c426806f0c7632d22b9c6df0d7d0fb6009801b00ee0ca4477863d21da216409e8e3f183a0cc446d425180e60d4c00984e909da008c010801b04a21b8c1d8869924621a8435e8573055e236c1f6925a8d7b236447d845110a91a86194832d0d4115ce39a885910c215cc42642518652004c196801b00ee0944350c42307c5094603982510ad20a3c35e84030d411af687688488d430d4c194806f0d7a32841989273109915a61a988d910aa0fb620186bc84a311fc039813d05ce4d1426091b908ca10047d1809507da236412888ec87db11fc1a984ad0d420fb424583ab0ad11a8614787a70f523fcc415924d2712226a2b9c2cb0d410c9e02888cd0ae6211410588c3064e276c4674573919a04f4173888d058e15cc36f82ed1b9d15ce141813d021e10b44dd86e31b6615cc872922e8ed301d41cf405180a2219c03688b50522006c00980750f86138c26d8769027a4d8c4588555052a150c64040518f86219c45a8329085a138c26d8051021e04f41f989bb20ee227c2ac83270dc6120c2a392271eb11f0e43388b500e6210404e87bb89020a449c14459890a490a097c63b115101464588073116a))) (q (q (ReplayFast.packedGroup 6 0x1ce47fc820f16de070c5ac81ef16e614840bf822723e22d12113c0d7007a480a0e1c1c301ad087627d817f0a42152a107c03303de2dcc27d84f50e821bc406b815d0a6107be06b842b23ae2dbc283803700fa0d9c1cc84f516e21d04378833507922cba0aec36700f9035e1028b1b01ae00ac2ef821d16ea14040ae8b73032e05543a1877516f6182c30e8b7716e2147c8fc415d88be186430d84ba81af2dec0ae8b1b0056035c0aa8b710e723fe40f780b3168907be0ee81d516ee47bc5ac415d89722d3206bcb1b08ce117c0cb817d16e62d642ad852b044d01fe0ae81ef16f601fc1078b1b032e035c5b94227a27a0e7a107c07f16f607bc0ae820f0c26186430e8b7302fe089c5ac81c3807a484203fc1ef02ba070c1078b7b02ba184c03f8b74837714341cf40d78c32083a03fc1bb00fe035c34f8b6a844f2dbc5ba8b730932119c22f8b71073a0f841b783c7141507be0ae800103de2da210ec45f0c26453a0f7c313169906ee5bc815d00022da45bd83150dee08cc5b582af00d5064624e812082bb00045b48b65037605741198b7882bb2d940ae81bb058201fa0aec505037600045b480d7043a08c40c88179031e2d9c5a58b7316b22c6c3148033018e482427a824b02b9035e282800116d2055c39f871d04622d2c01980d7043a2d9a06bcb6904622d2c5bd830d0dee0ab406380d70de618ec492813d169906ee0dd921f16e506ee0dd8b5902f20db20e1c69b00d506ee5b5800116d20db40c78b1b2412097c5b682f505261bda003c4b916f50006003800106322d32000c1bb16d600045ac81d316da0bcc24e849b08d6075409c8b4508ce12640eb83ff16ee11a493781c3120a25044a581950b722dcc5bd86191289070e04e930e837706ec58d8b2f000e00045ac81d501562d120ddc00700022d640a6827d093a126c24c842d085610c4234846b00ae06ec0ca8b7303aa475c904808f16de28540e9802516da04e413a8039044e2d2c5bc843706122dbc597849908562dd41f383cf15ca0b5c4ae41bb800e00045ac81d7165e053424c842b169a0c3c08c8b4b03762dcc29591d7242615ec5b783e716ea142c1e781c3138d06ee0008b59000e075c5bb802f085613ec480851f0e861dd40dd8b750bc207bc2a4828f135906ee0dd820f0c262dea0f7c02f12021d0c3ba86fb0a3e13ec21585e10ac2152c2a4858906ce19d41df833116f2446c5b741c3886e2de2003cb65031a00045ac8b2f000e07bc2958b2f029a054c217842d0856475c1b68b6f03861424129855706ce0e642a383c916e108165b28b2f03df02dc58d400796e6001c5b2416d86e626fa003cb2f09f600bc0c681550e761d743a1877500022d640568b4503de2ddc2f4851f0a920a3c1024001800209345b3842f04964bea000c0070e723fe4000817b0e3e059c291804d16ee07c45a241498d3e01fa025c0ab016e2d140ec8b64800f05ec003400182f600043a3873b000f478c597400196da093c0bd842b000e1a7439c800113fa05b45b984c5266a00dc0158b6f23ae2c6a000c17b08560004025933512022c6c2838b7323ae2dba003cb6d049e05ec38f8b6d049e05ec266827916ce0524003816684f311a413e846b02ca09e4970431986322dea426c1610485212e40b8a90908b0f3c5e3483b87962f2a41ac42b094920c623b9038904b098413182a8902f273c5774809882232723e4ccf90f9233f2400ca8306622a823e4c3c719ed16a62b291ef0b52051a37ec6690df91f0e6d785348f6f18ec589458789ee147c2c387c90a95191601a86448a8f00dc2a3476989024d02281c141117d089628182248cfb42ac4124021804219f2298c5030a611af634d8a4c877b0ba46f5408d811a0ef2350c4a7160111f623e906c8d3303a4962469188f2263233ec01f226516de161907a8aef0384968456982e609e22a3c507232e056224bce1b031637d21f9d1291da506160c283f31312066c0cc8c4887e706146208e45033a39520c2c3f3092e060c0c28c80892f0fcc62f818b1d450fce0c08189030e31a2193c3f3064e43340c081891c1d0fce1f99391031a065472443f39bea37cc0cd8dfc864f05e40bf8690864746ec19185e50bd2378a191cd990bc2365a190c949128618ec4a3430b89b2205a182c48726290b9631d91a884a33f0c11f844284230c14463412b881a04aa0bbc19b032a30b2096c06f112501ce036899e80a301cc096817711ea0144108825110aa0b9447e85b909d2138c2ee8935027e121c38088cd0652004c00d8dd71bca0dcc03b8c2484a304b40bb88f504220144039810d02821b9c260916508022334073923d225623f2108c051028204b403980130042006c0bb8211104623341288fe510aa01dc054806f013a2fca128c073025a05dc47a80510282084441188cd081213a4276842d11fa1a644dd923102162154073912a842304b447a8051076223b40a088fb00e613a427184db11b2169c2c182110dc223f42ee8de8842323d42c1832922ca3d6c466417780a2050409680730dd20944817934d0ad22332096c05100e604b410883230dd20504260840109da136c1d8865508b21204271801b06160ad41908123046a15641498fab02ee0c9a185c6e902821304200820d0c360fcc185937c87e7048c06890ef01e90d46073935c864f004c00d8077048e) (ReplayFast.packedGroup 6 0xd12118c231117d2316651804e917f08cc38146ef87561bba2e9c96b06a62552187c30f0ba5229e0368c168ddf100c84742cf859e1bba44dc41520252266036828b020d225e215910d1fb5225623f872491270b1c392489188ee100c44a488f8b9e220a446c4ad22252136327884c90f70b4443d488b9aee12e47154883882e282221ed087087922061a9840320ae28123eec6df2009012e02587dc90ff168c8f5487986622552435c20303fa277a42cc4172141164e40885930fc521162ed8051186920ee16389388e4b0a04392916c8f5f108c79040c180de102c060461f8c4212e430f47979ad635bc25c8d6c8dbb10148c646af8a86418422d92708beb17d43cc45c988ae439a2dac48d12cd130e3b390d72105123632d84130b061a1425590c285db01bc87c42e1893e1aba15dc0b71b190ade1ff8050827f3e4497e4133856e04cc370813e856f04cc15d895d15ca0adc54486e915c22b7c3d78a5922c2150c4e342b7856e2b8c41d8ae4826704cc09fca89056e2b8c15782ec826f02e464d41338576257409f84c1091a0aec4ae813f05c204dc0539165084d04c60998131040607646cf448d8576257409e82bb12ba130c559844b821e4d14232806f1f46309c02990b88577286c42c8a8905762b7c0a08207138e08046cf806d05762b7c42c8a890dc22b94570865b05222c3215dc2bb15aa0adc57185cb15ca1f2c57042bb90b22a2437482bb060a2aca15dc09d01ce12c423f806f08160d4c3e68ae126aa123a15bc2b712ba1724572914715c10ade57085c915ca120432d82b7091a2b7c3719055156601bc15d8a89108a296485d82cf089614e42da835303f6453456a42bb856e123415d8ade856f0a3c1448a8914b21b9c09f82b6891b1724572865b07822acc243893515122114101848d14b117264358fe50f2e25745708a590b9218dc36e486b951221641fa895c85db21644ae886b15ca0bb409e901514b20b1c6da82bd143521ae344887910d6296243cd36b15c121ae422883b15c52166570885908ba2b7a42cc28f01ce276c6538ae30e623fcc82a90251565211680a895d108a080c56f905515663ca45704845a50a2b8241dc2cb055e1a2499e8ae08ddf262c14086ee8ff707f4145806d05fa1fec3bd845b089242023dcc17f188109467fa8250891743c424587b88a770b5c29d483182824d32403cc931c52065c799478987961f22338c62b0ce1138626c84e08eeb118423185368ebb0cac19683f700a11c7625388308de7141c90045c38b9e01442e146f1895a461a10cc21904f51b468b8855884eb11ac23482748d3b07ec05e80b126011a6603789068d2f128c8c846298746109a0c7c18f03260664707418f9d46063c70d45898dd6130228ccff30d3203443b441b189fe14640d8858a8aaf0a3c14089f48a97221c40387028a934124083454788fe1e547f990e106f1146627f8031066913362668997051226c2266c281051e2682262c4fb032e3de2216c08302fa16a21f0c26108e50c662878554854f322c62a82a718dd0c3e34a8697186a1b420ddc1bb0ab50c2678d83091db90c360a6814f03e50c261538e86847b08f462142f5a21a169a13ccef90bc23bea12fd10d0c3e14342858fc2849f0ba478d423d9cb6065c6fb423b8b06402c91f4205840a21145e9422f8a023f2c2c4422784921ab48a441b38a1a1e220d5c38f2119058e2b881b30a2a058c00681aa844b1a7c5ec4205879220ea0f7c60123b1070e28284f482ab05545c1407f80fe2ec20dbc1870b5105b634f8b2082ab0a7c5be41498516290a03fc29f1739012e7f79204800f00ec03a400180022d54025803b165e001c5b29203015a2d12025c007040900ce0c0824d132d001e0008b5500fe06dc5b58b2f000e2c6c019822916ce0a5c0258b6c80ff00045aa849d00fe035e11f823d024101fe003803300022d5401f8b791636119c22f8fcd046a058c5b78b690a1e2dcc1d18675033e05b2019c00116aa12740198b69045e0482019cb4b000e03f458d400780022d5424c842b01ae2da45978007169600cc90d921d1f9a145428c8b7316de0f9c5ba8b790cea10dc1e78ae0806700045aa807f000f4d640008b55093600cc11f8b79000e486c11d851516d61acc0a48b74800f00045aa8033047e2de406b803b0296127424d8499085a10ac21881b70372023c5b586b316ea009434f8057000e2d645ba8b2f16d200045aa849908d211ac5b783e7079e08a413b8b67049a297a019c00116aa12740198b4b168a035c5b4800116aa127424c842b08ce11ac90d921d1f9a14645b98b6f16f210dc33a89d903122d640eb83ff03a62bcc09c809d12e5035e0008b55046e2de411a8b4b01ae486c7e68515045e087c5b78b7516d62d9c34f822481af00045aa823500ff1274019c1b70241001e6d48feb071e0f92000c0d703de2dcc0008b4b00724d649088b4516b205fc290804d23324272000cb4d00022d1401981ef16e6001c5ac817f0a4201348cc8154800f035c03e81ef08ce117c908803d000e0e72000c1c316f201fc0008b6902a6089c5a6824f00022da406b8b6f00fe014c0f78b73093610bc216846708d201d40ec831300fa00441b38b2f03ba075410485370dae2d640bf8547079e2dd45bd8f850dd5093e11981be841f00f494641c3806607bc5b984fb09ea)) (q (ReplayFast.packedGroup 6 0x3ec3c74127955a2a8c093894a93172a94941894485e30bc45ba470da3ce3efc386487b827a208c5be41bda4d247cc51b4105837a04122a4c2ad057a2da229ac4830fbe2fca178c2bd145e080c5b2887b0db60bc403382ad13160da4101828f0a9222743bd87c71fe61abc29a845b1b5e2b1431b92551219262e101898b0efe25fa4c5c203051e152444e877b0f8e3fcc4c54bf380aa01da5c1c2bd0c912d9609e8b8305e121ee15a887b16c92f665bd8b5085571a241554bd3834e49aa244c42109112f2e875807c978f249450f8b9388a228a25c1cb7d06ce0af407a405580aa01647d44b7d821e2df400d90b896fb043c85c9157001600640298a3a96f71204147909121f6207c22d912e8e1b1034386453b821a14ea5bcc5db25660fda5bbc10d08990a16148828514952dd615a92a4933f267c3524b27964e2ab25b9d3691b8d2dc66c88cd3016e306a527c2bb03b2305c66780ab1a4d0aee60b82bb199d0b5616a920d149d2dbe16b894285ab0b5c16a42f1856a0bc495246ff882a150403786ff202d18e631c90b085ab0b5449547c58f8a1dec81648a78516229a5b5d04711392b8631d8132932b24944ca8a1e85e32cbc51782f10972046409e82bd055a080c44d8369051e22743bc87b10efe462c848891b123a159c49043698efe2492178cb6b021e2cbc34d82f115c21bac87a8a2f057a0ab407a855706ce22741b4877b0a823fcc9c489f496d728bc5978ae1057a0ab41018b6b104603d43bf939706d12dae15e869b0b5a2dac6118b6d80de03d25b5c583123a1af450f4a2f95c20af41568a2f027a2da64918735146928be597869b05e22b843758b69021e43d43358281057a296c51a8faf145d2da6597869b15c20af49b047f5885212a43fa4369882a0da25b3c89d26461de2324c6491245280e2068a0286d301bc1b48c1e87c3098c1f047f18fe217ea574c97b04162ba25b2c2c10dd51dfe073877e96b30edc3d74643902a190a586c5ff0eb91fd608682d7095e1a14156904f21661cbc40a87bd0fea4c0a093c2ad085218ec254871b102a3ef488f83a9021a039c093809523ce416c54d4771894e1dc2570c2bd15c221ee36f8b0d10f62d4615e8a3c90f721ec5978685161a0ab499f82bd202a27d25a5d01514a521ee586887b057a249243dc2ad057a4a4c43d4b0d9696043c5a886df165e2c3415e8a5b051e28cc87d909108b6207c0b4902501e92d5634282cb26792d4e2558132887b11e431d84a908792d4609e8b4b857a2d2a5a6c0b501762f7a5a5c6df168b2c3449482ad0e692cbe15e806a965302e465d4b279296082c5484b1b827a4c4c23284bc8d4b12a43524b13827a3e9c25e4b0d855a48d22a4c481051e039c2a44b01950210445464ae580de270a571cae31a691326254863b08f21322571c0ab19ad2b8637486f695bf2b7c6b280b9198d2b7e05980ab1a3115662ac8cdf016632e22acc0ab017234f2133c3670ab1099694e80a2822b099413340ef81de045256ac10f05dd29660a781e52365163e2c788108b2716842c94a2794b23062478ca2711e12ace23892c8954301bc60c4a898d1e464252cccd1015634a23edc0550fb529360578d4c8d6301c4541431da1be1ac216fc2df063929265ad8ba1049a2e6215bc4ed065a211415b4a4394864e3c7274a43948605f49ad8e16948730c40bd8c78948301bc4db4a3f81060cd211ec23d147e05fc0c58c30947f3894647817d1cb50946241825091e323c46724a3b81e63e8a09cc0f3027128de3e88276943b220c23091be867302a450e8338945715dc6d44a27944e2fa40568bfc944f02c405b8cbe94430c1403e4a1d80b602a2002cfef000927e60b889f894370d9c21342b786560ada1a5c367069528662928318942b00dc50a4a17942245ec8ee4a159f9241323b7c5650ede28460178fd0941f186c8034a0b8076480a502c3950ab5181e1cc860693fb0e347fa46078c0e27aa133c26708e527ee02b800693f303c4012421d82fe08748ce9356866b00c419a49eb8a4a110219acfd50669271e20f80a88c13182492f48d19e46234468349bba0520ffa442c959246a255234cc06d0d310bee0748281110a0bea40bc22b04ed1be610588170cb6039c14786f890f3258443c897285b30b64095499f8c764a6a4cad23f22b2329a4c6c1fd121d262e3578912880b10144bb498989564c0a4aec93f0b06252249ac63711c11e963d2848b0596246603689148f4b0b2424546f18de20b5c1648aa88de32514165897c8d7304349224405923226021f5c3ab0b7210141f5453b8d121bc4413853a87d712bc3de87a5104e1ae41f541838306380a2b4c66f0ad11b762dc86dc891701bc03689a68813102423f86650b720d4c245491f882e2c9a48cc98312fa259454c8958920308d46b748ff8ab21882478cc610156350a468c3cf1e710a0e32f82830af119ee468909683ff07fc14689950cf5231e463873291d33d2c7a184b91b8d161e2f08586909b1d748d242bf857e2132262c2bd2539008601584c4802b005401048e786ce4ca223ec41508f92396101937688ab0b5c22a48df85924de212ac40b04a9237665b8ccd0162247a2e0c66f0b8116fe2df83a491a7027433b48d18412167c30f45c188da19a42e048c78f521bba45fc0ad18091a062a186808ca7199c59443458ca6) (ReplayFast.packedGroup 6 0x309a143c105050e24444bc806d04020ab403e855b0c2e32c418a8c68855b050441183050f0e2584370896b26a62602143c10504fa0a1c4ef899516050a1e13e8105028203a414389d9140e43f423d89e70e621b847f9916525fe041a143c10502820a1c21e82ad026601b40868687089a281c5798b0b0f0e1b8482142ad84fa2652143c10504fa050477082b9023e208c250806d0146105c4ca8af304021c32082c27d020a0a1c49c893302821cf40689098850f0414335820b0606034414389a3256e297c10082ac850f082c335827d050e1cf44ce82010a860ab6156814113210c0e0a09098850f039c4cd81330c7644c2082c27d060603a42408141213203441898287122601b408243138cbe09f41898fe712e2208c18bc6ff12a10c4e13e831312e2243c4af863b22c6315c4be89530dc20c12189c43d0902197c13e8313121a220409943138d0e197c13e863b158a458c40287b10d464c942c1854312ca01b437084bf09822884509430384fa043416984810606477c84c430385a60c5c181831321fa344423c87311fe602dc1ac4a13872e32c24cac2d306a12646411855a911f14ac0c14885a3823b8a3a6c74d0e4d11e68d38eb48307223c4428f7503050b9623c82e49317270487689d49103080444048bf9d6a326c05b8d10911f221461d817918a122166358f751c2522062a1858308261e8a43dc65b0d0a18ec78c8ac4855b0ab418b83131d950ab61568de6907b24ec1058a6085bf03ec14982de886b07240e2816108690a1e4bd893912fe0a1c489480f840245023fac2a90dad0ade26d82b68fd705440a582428f9f03ec11f92288db317847604245852a09122c7c6d90b1d1e6e07d8f108f1f03ec41e41ab9e1206aa3a7c0fb1b751cd607d92788d8303ec8c243c188060f02142c28b0509192607d90928a3303ec99b444781f6111a123c0fb048d091607d8244849303ec124424381f6090a120c0fb0481112e07d86c0875b03ec1d6436981f61462113c0fb044d0bc607d8fb2858303ec94a42bd81f649f20d8c3cf03610ad607d927a813f029c028809e855b0c546cb42338522264209bc13702360142118c74f101d046e2ed922c81f70b0411882b5057a1bdc03582f101f60ab411983692372459407a8a31146a01bc198811b13290da615682f101f60af415a86f7046604f451a820306d108ce0358233027a46e48b2844b01e908ce324828f16cd08c615e82b505e20b0411980fb0b9640bc11891b901ea01ac37b844b145228c4228806f0662046c492444b8d7a112c39a8920846308cc2e582bd056a2cbc11886f704162e4a118c119027a0bc481782bd056a03ec48d878f090608c47e289250dee0a3c810478f85e20ad415e902f027a2cbc48d892512421cd437b43c18662129c1e0473580de2dea160c0fb05e21cd415a82c1057a1f3c8b2879b0f1e2ada3e7c2f104660af407d84bf08ca3e0448e478f95da3ca45474735856a0b043c780fb055a0af439a879b8dee276c50f473595da1cd4547478f81f604f415e891c8ee31a1c5bb471b91021e6a313c7eb148a189a37cc4770ee11a965e78bdd079e2d0a2fac47f0bea4492339c8bf17e115266508bf1079e32ca247c17f18a10f061a987ce84670ad4119411b827a043c5be811b183908ce952823316a20af411980fb05e20ab41e08549143e01ac5e38925132a42cc94c8b830f22115c20f90c5091e28c4301c47f00de10448524549827a2df4613806f14250f0607d82f1090e22bc9a28bc7165d08ce16082f1046646e409e82bd168908ce15e828f01f60bc415686f9078248d42a4892905e204f45be8db3184e08cc0378def0c762b1a2a4c98315a604f422543c1855a03ec37c82bd05e2121c9a2806b16aa24a216ac8870e060cbc0688673224903ee15a80fa84e74d1409e810f08ca41aa09bc2e9061d03ee07d92a4826318ec2548ac504e61c6a07dc137026203ec15682d504060af41b442d580de11fc14783c0826f04c41788729055a0b0415e82d5057a0bc4394891a826303ec178934508ca043c09e813081f70bc439486a501f604dc2a48a7f128a180c54a82551549180e17885c88a9304dc3528548826f0bc435280fb08461ca417882ad057a1bdc2e5813725261dfa16ac2d513b6284a16ac735159d04de862891b00de01ac09b840b00fa32aa09bc96b16f6259a07dc6a501f60ab415e8b691315049e8f082d481f70bc43949005024e11844478b2f08464314301806f01f604da301c2f108461ca430181d900fa301465580af17e1180e17884230e5201f43c740fb8d0a0af4156848f01f61fd453e448f96aa284a09bc95915a2276c5424127965e0bc421190c50e52123c03e8603026e21ec442806f024e32ac5ec840b15ed04de7a481371a21123e59782f108464314394848f0f9a21ec0378885024e2f644bb89db16152216156868505962dbc3fa80fa8f9b1f34688487b855a221443d8a84910b0b24442487b927a1fd45b74603943a180c42c47cd9e9202ec75a478f99562fc405d8c6a8d4b04f443d82f1057a2db46134673a0ba03fa247c2f1237e1184447425586a6102c256848101ce027487682550f9a19cc24745c98bb62872257c06f082a32aa1e0c415113a0f042a085c90ef510f62548b5281f712bc4a3893d12862504240865b087a1324352842906a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ce1738273027a2492173c06b055e09cc49282e700d60b7c34282730aae1f9c4fa42df84e6093c51e427386d60a3c2d6824f00d603ec94b90911252199440f810f0f6a40c408e424f8b620b7c37b824f0dbe09cc03586ff13b6248a37fc06b0b6216b416f86f7051e1b861578b6b212116c616f86f7049e1b7c139806b124a28d4260c2030d7109ce03580fb021e04f49b180f5023a034413989f5055e0b1c44a427380d616b4787876110364242127c27305be1bdc1278925051e01ac2d6863b01f60abc3439091133e3bcc79e8821046e1e041b68fdf1c51093e16f86f700d6093c2ab9296849f0b7c37b806b01f60abc164824e85bf1b840a080fb255e05043709165262e16c407a8fe501f60b7c49284c1143e3b6c8c444c1898203d420b892685bf1b840a082df098203d47f286ff122e082c4f6841704aa27ba37fc06b262e16c4370931508c6050407d917f01a2047425191348dcf03ec09146dd9f7a329a35cc2af0efd17ce6d6872125c916b62d886b901ea04f436e86f70d7203d42f9806b12360a3c2d6923910fa19922d6c6b901ea1b742f9891b0dee01ac34d848312461b9c25d8729080216b448e8583055e1cd2373c6dd0dee17cc49186b901ea246c035869b01f612e437386ff0b5a247420982af1e4d1bfe48d833b24e51b9e2be8583123a0cec1f446dd8d72050407a46d9851e21f235cc48306f60db2332c13d125117ce2f98f830ded0c4e07d83128be7276c03545b180d616c451985e912421f2c51845eba1661c822f4c0fb233d16c62d886f702823f9437080f514622484260820b0266105c12a8a248b6301ac07d82af0b62248409e810f01ea04749b1847f01a2224c4f845b180d6276c5184503851e40da18dc1fb06360d42204ccb102fa39ba202c5e10bc63d8a1ecd31f1da23dc42f98f6686fb05cc13b436986d23af476385e31d910da61b485ed0bce3b321b4c6d91d7d0d4671c85eb0be23daa18dc5e90be63d9218bc317015a02d467c43179a9e02ec65e4315876a0f92181c69520790b667fd811e84671a4c8d54207a01a1e6a082c4810465028e0518105040e3fc2166cb1504162bc215cd0d525f9028e08280a30572050497542b39f8227e496042ad852236bc83042878c7612a47cf87b11e1e10e435180d1065e15f496a40a3a656041428180a30cd6050415c828714e624dc1568a750566294c037847f082a4a6485984570f220df42a289a08567208c3c38a5d14c64d4c39e812a855b05043709165059a294a143c0a3101e0a1c53b914712710a1e0828503014619ac40782ad050e0414281866b101e050415c812301a20acc7ff80e10f9624ca159c93b14ae039c12a900314ca1c8c20b8f9f0b623c3c53542ad820a140c051866b101e05044118287907a0c0c0688fff01c204cc105893281474cac051828705661b8418a428781460414281814105720acc370828709020a2432f811f0246042c0688ca906a225ea143c1050a06050415c88230f0e2ba41438983040e0c6c1628368850f082c57882d915b5028e05181050a06050415c82b30dc20ab414383170d0a281c4b0895512f212ac8008583104e3e7c3d886a30c6e49544148972862f050415c93930dfd0a1e15681050a06050415c8289050e0c5c08e810b1fd2156c03e86170d32320218bc4810512197c082850301a245fc3ff80e1062e25c2143c2ad05661b8405181050a0605041ec828708090f661058aeb22422ae2156c2b30dc2028c082850302820ae43c384090d721994342820706360b14881882b0f52281c4b0897912d612ac2c186dd055a02b41ec46b995de2bfc4c085b589561dc2204c1410f0e028c082850305121204204830301a245fc3ff80e1026616d44b8440985120acc37080a3060603448bf80e10266082c4bb42b382821ae2051c2b90282048c068811f0942042c41181050a061b9c37082b30d0e1bfc7f4895512f210244b58ee101c2105c05146ff81d2260456890fd1f1e400a159c2b90282048c06880e9020a0a2424082b3040e0c6c15d82c500ce42dc88142b38572050409180d10512120432f88230dce1b8408f810b020a140c37f82b322e91bfe4be86ff12b120a69c9916a901f050415c86e10dcd1cf61628a668dcf04149a546e5948e19ce33980b1016e3322321c64302411ae60828c3e8c87167c888447980da244a18ac31514e50da63448368889b12c435c90ae887b032423943978492032c1214369a0fe0da4414431fa166190a182c07d2406042481a42939c763c340c98cb0841b10544074105a656041209dce9d053e39ca082c13b020a1b9415c859d195a1ad40a090e48277041409d8141203a27cc3738487072e288430b8699196104ee09d8105028240743738487144246041828c27228e2b9209dd23d020b083415c810502761ba4958420d85260414106827d1226050482286e922ca262a106c293020a083415c827d089a0504822934f0dd220c48dc831f058a10f4488891517ae2432226c20d225910f60868687087a039c85787311fe640944db844d13710a4e0a0829286b3039c8308f8f02510a4e85e8105a6560a4c08243518dfe255a18ac97f140e2c52189c0e1024504160828141050f038484c4105820a09f4189828713ca25fc4ca8b08862709f453489a1126e0d4416282d714ea081c9bd4305a5fe) (ReplayFast.packedGroup 6 0xfdc24c84a1042a049c04480fb029e057c00d807b01920ca203dc07b08c646dc3158631212a13a4067810924cd01ee23984b7090e01ec5b84215883e073c2e780890fc607840f280a5029e16740af801b0762085413d46d188c211bc233835b0da11f8e28a87e290830ff423084ba907b0b7c4d9482b8b4a0fa2414cbd50949209e23192f68d3b1a745a6440388063d52410ce9519be0f3c747432b86561b5a0c6c18d18d1206605a80af17c90da60598368901f4c0405e8b288fff14a42c9419d831e06740cb8e0a8ffb19b413d419d833a063a3f3c689059d0da634e9301015633a21a8c2af1e55031627f80c486370da418d85ef06a11f8e28786208fa314dc14947cf834e023a3dac0fb02411ebe07d8f168f5303ec5d6478781f637023b8c0fb24a101ae8a1806a8ec32f4c0354013802601aa321c64300d51d763e7806a8e8b2d64035473d951201aa33dc67b00d5164e2c9806a857f0afc03545538aa601aa39ac7af00d51316262806a84a7094c0354701a68e01aa20cc41900d516de2db806a888f111c03543f187e201aa37fcee100d50f6e1ed806a8dfb47fc03546f7a2ee01aa36ecfb500d50ade15b806a8b2b165403541b9837201aa0afc15f00d506b60d6806a835f06bc03541a9835201aa0d3c1a700d516462c8806a84130824035459f8b3e01aa0e4c1c900d5168e2d1806a8b43168403545998b3201aa0b0c16100d506fe0df806a8b4b16940354233846601aa35fc689089910d621a806a8d2f01bc565469381c63f5a2d6c0d9013f027c2d6428d851a49fa348d2ed00d5047607d811c8a670b7c4a243d78dbe14ca002cff90009004e00983d68467004c11942b380260aca21ac0130869199600992ba837b004c0de4489802612222ebc01314b1163e009858e8ba3004c4fc45c1802646ca2d7c013146d16b60098a3a8273004c09c459d802617022c9c01310fd154e00985928a67004c923430f80260c3a279c0130df9094e009825289db004c45e40f3802603ca274c0132639138e00992f289b7004c81944658026492a22cc0131ea1103e0098aae87e3004c4ff43db8026175a1d8c0130fa10e9e00985d086ff004c34940e38026038a196c0130fc50cae0098fdc8653004c7f042db80263e82161c013074d0ade0098f848527004c279402580260092127c29110f508461498211032a065c6444211a0be38820e3c53304ed070607d8e82826b1674035412f8d2e01aa08cc11901470f6c0354051838201aa011c0fb027a464a00dc013029e454a009c3b100a2028c009801b115e01dc26d84e3026a154c011812f056e084403781c719620b0c47d4211814601444578023042223320e3c12f026a0adc20a806f025e01440518013003622bc03b813501f6008c27484db1956324c20b869f0b4e32ca097c0510146004c00d88af00ee136c27181350aa613b4011865506523dcc65a8f5d06e60b6c46640a380a2028c097841f161904be05184db004613a412785a681474c1409a80a306fe1c02051c0a3004604d498280fb09da136c32a80510b7a04bc0e388cb119a233c2c18211055e3cda0e3d305026a008c0978329065623ec47788f70a820cc420781c71ea50cae05180fb06520abc195858320363c7c19888ec865703ec27684db0046195419488eb056e238a097c4db00a216f405180fb09da008c32a88db0656236446b88c30a820abc79840a38046028c16f88b881470b7c051812f1169028e051824f05be228a051c3bf01460dfc16f832c86ff136c02889bd0b790cb645a88a9113e2a6445840a380a2172c20f875d0b66116405186e9116a22a4460889f21821d143db40a388b2014420f83bf09da136c0118655065213a47ae8f69078e3ddc2d780a326bd0cae57088d88587008c2a08210856f008c1f888f4838f374c25c8f58826b04d4028402380a2008c09ac41f038d008e01182df056e04d447e88c108ba23e209ac02305be04d48a388b4826b008c8a3837f11d9008e16f8023056e21544208861249a0b2c417878110aa01ac2d68849026a0b0c281885085870144196832b0dc6107c8b78f48826b014420084130eba173c4284023827a008c028832d0656029c4dd402380d6136c27182b70046014409e93270aa6043c161811d2462004c196832b0036405405383ff026a3e8c03b81e703da119425f86ab038208d40c2887710e6218c3fe916089e3043c07a402380a2004c196802309e2027c7cc42b7a47a014400984f109c6136c00d85cb0db622bc2a980770bb60adc09b881903b20b140f58295030a219c438886911ca21ca2d8c0fb154116b62d293048aaf1a148e7447d8dba1c821b6d1e322f62842173c0fb03890b7e051806a84e70b0c03541c5838a01aa127c05106520cb452841c78b9e1d720a0c4a108420f8a096c1c700d5047e16386be81eb03ec08f406b80d609cc37b814101ea0b9c2d6863b09520db4068812d0cb6441c348412d85ce16b4035836d01a23c3c3d98fad05be09cc37b814101ea093c23e8a3910624114511812d145911f617385ad00d60db40688f0f1f3e20143d98fad0c7609cc37b814108fa03d21b6c27325961bda173c2730dee0b9c49280e7049e28f40a080f506d703ec85987212726400a173c273236a1bda16fc2730dee050423f80f484e709cc16f82d100d61a1415787fb06d9)) (q (ReplayFast.packedGroup 6 0x9d424e8499086207ac04781bd0df11b4601f829f034611a4235827704ea127424c843103d6023c0de871a806700cc3688000806701fc0b082df0c9208a411a803f01f6058c5d88b8f174a2e7417c86fd00662d8237ec42f08621bf238dcb1f01622d1a37ccb2101622d22368c649045208d436846ef93f60e8a368c0fb05be0a14348c691174101fe324822901f60d9c0d681b9000201fc2fcc6d1175617e459b46d18da21ba614f8b9a8da317e434c46bb88d211ac13b8bcd17462e6c5ae8bc90d3e093433a8a728d330a7c5994691853e2e5a33dc67b03fa080454e467b935a080c4eb464981f60642321c623079e189e5e6869f1755188e59b869f168117e627f83cf147d174e04780248ba310842e7c49907c516ee0ba853682ef067c0bb45ab82f648022cdc7db00e9161677881891cb9152e01f81228a6b14d470e817f1cad108e23584670862108a29ac189032a37fc2f08e0080f301e401d812c88eb02348d0805085f70b1c17d44558b0615842c292910b75111e53682fe88070a2c17f8777164a1dec7f9840308b61aea201c0670516041c22486ba85b30b2441d427384e60b62127c4a9049d0fbe139869087ab00dc826435181421d8218fc1510c5a0a4a16ac47f05a9099607d8264855705342e8413f880e0cc409f80b701621c6c1ea425f866211dc3db82158f66166c3d9879f0f5a415c19884a7111202ac37741c58662100a0d5c8c725f904fe44880ad0df104a607382d11b5a428a043c1c5205e01f404385e902ca04fc34c812912262424483864920460d1c1f7890c82530714817807d025104fe168813f0356027497e8fbd0eee08541458d92842b04fc0d581c5205e17a40b2809d05a208547c989bf26de272a09fc1c5205e01f42f4816501f6107c25d847504be0b4407382ab042a324c655831f05f202d409f431f8d6e4a140bc841113950aae16881c500da17e464d81d90c45097e0e2841f09761184817807d010e17a42e783f7093e082422385f9122506ae0e2902f00fa17a40b282090bf2242c4e9820b138904a610485f8810f071409490c5083e40bc0b2848301f6495493980e122f23e2c0d581210016021c10486e48253097c16881c5205e1b6418f81650556116c224845706a201bc094435182ca03ec0998411115a2bcc20f835082530b4407d8643066210441bc87910f263ef47cf812922d6042c3ec42aba532097e0e2902f0db20c7c2f4816512c21044104825f12e621e415584550ba6107c3138f5488ab11fc2088a0d0f222c941659008855711fc208845b08ae28343cc85ab1132244212fc1c50bd240bc36c820904be195c29a85f91221097e0e285e90db205944b090c5083e25ac1d5902f0ba6120c2558209063e104434290f10b66097c2a5863705960abc3a841c58bd21ba4371867b05961b4407d90b308aa043440a876b0e6a0abc6238989055607ec2be81a303891cd685987210dc6039c94c844911322792374c6e30cf60b2c368897f0d120abc3fd89108da3082c147887d24fe07f448946b184a6082421a44e389c606fa33dc5e902ca19ec09986e30d6225844b1828f05962f5a358d14702ca19ec34ec643026519ee3718165021e19ec57689610d0a0b4415787fb139519ee08786e302ca1b644b19257089d190e46f89ca8c47107c2e788408bf307f482c431f8bd205944aa8ab50956171c56192550c6e0abc18f45c791be26fa087c10f027a296a2dfc17f1889138e309812c899b13bc32a8246884701940124165884605942438483099a3fac20cc59f07d105962df816501f6108c321859f07d21334070823504521d1420c9097027a20c410481c509c6475c8f2867b03ce09c4142831689c7108c2cf83e9099a03ec32180e11fd6036411a823f0296010439a83b5093e1d1484b813d200a1f7441884e28b7f108c2cf83e9099a03ec32180e11fd6052c3a282f101b208d411f822900821cd41da849f212e04f480287dd106208240e285c709c716fc27190cf050a0bbc0938cf518f602e46d345c78fba475c02b867b03ce09c414281271ca1133607d859f04120722142c285099916765b08b630d3e2d6a112c49b093220a41128bae862f0c5c6718d41015e3a8200dc053003514c65418a8f100226cc358880889d3086402788190d3a2fe21b4c78d0a6108661b4880e80f7173c20f807b10820fec1dd84a107fa0d841b191451f361ba40a78219098a138401242f181ba036401242198dc6053c10484c50432009427480d9044e0bc431044e981c63752270c0f1052908663f1816311fd085634c8a4104164bfa0bcc9c3120e4a144df4109934e10444d440a78112053c00d83b1043101ee03d81cf03c2079405280890b9e107c07d814f014e033c2cc859d0212094c1b085c70a6e1284306812109763f8c11088268213107c2cc859d021211bc10b827a821310bc2e78179083e16642ce859f01f60fdc25081210212038c95185f909c2453425b8473098a0ec20bcc41f0b3216740bc8253042e209c25e417986c214dc3069168819f03ec0e440c9982230540bc8c0e814f01ec0e780fb03920b7c03d81cf014e07840f2841f026a032430690c5115e13849c382950f35032616f85cb024e107c16f8295064e133467a8e9f01763bd203dc1cf014e079405285cf083e172c3f181630c46188437488590da2) (ReplayFast.packedGroup 6 0x3ec795464181f63cca303c0fb1925179e07d8d568b9b03ec75843b7876e2bea2c7d1fb23f9161607d8db6837f03ec0df44d182264bba267c151048d132e20688d287cf0f9c0ca859c81df03bc0ec9194898f03ec96a43c1934e26a44d683c11355122e2f489c686fb1a5432941c98b9a163c1048f2e83030ba4245416b84420ef2069c6552096110a05ac0fb06f900b616f86ea800f1a6407d81c91e6a00b47578f27016a355405e8c9100a6001c0f48050805b03ec0e48f350da203ec68286a51cba072479a80af01563c9c6488181035a181c79681db005a161410f8e74805b03ec0e48f350c0e3cb42908e85010201340a284cb0dea05ac3fc84c709a2133c3a58e75045208ac6b88f37005a00242f3867501a619020c0c0fb0392060479a46d183ba3552359c49f214d1a9607d81c903ae3cd20e4c0fb0d323c9c0e48d050d4a02e45058c908d4b03ec68286991e4e02bc6aa44e185be138234cc4010e9d07260e481b7819e03ec0db41c981f6355468286a5039202ac64841c981f6072450780fb025a07247138f2d0d6605fc34c46b381f604b40e481cb01f6389c79684fb1a0a00bc35946bb86ce10fa359d2011cb91a9607d8d551a0a02bc7934699839639722f3c21f1de116fe23485e6892f03ec6dc42cd859a260a19ac0fb0669005607d80148333066424b419d833a16fa24bd1d3092e1ee46174497832e125a2f7cc8318fa0f3c5f345e586e63a6226ac4d51ee23db42f28eca89ab135476785e10bde3b42348c4dd09d6169c10d464d8daa4c6417f46479c8e392c25c8d7e8c8701bc386462783d21b92311cbdb14e22e342f08b908bf3191c32682928bdb36a44118fea83d735ec61c85e103d635f21e4c7c907921e2478045e788ce10bc3e84199a3a606540cc43e787ce39640bf8e1e8ba334bc69985e11a6109e613c8ef68b7f32048e58c2e8b3b16742f685e71c79167671985e11c6915ee0d484f28a6b0cb436b44ff806213fc1e787e48a3303ec68344cd84ae0bba245c3b10ff911ae1d8827a88bf1d340d044418a0a141c7ab4423977a2f042f08bbe87cf178429a421b8296053c02841ed848e146410d419f83da067a091cd0f1a16178468640df81be048a1e3c665258600921ccc2dd056d0df636d91c6866b1b8c35a43338916021c0368ae484ef1994426427584ae09640fc424d9dde2934679418b831637c2112c151099908161028e4102fa3162102c19702fe30f20f6c1ed1cc205f464b41ed832e16fa0f5c19702fe312a0cfc19f1c5906de0e7812c833f37e40c58c32833738ec701818b187506660c4819f1851064607d8cf283030744096416d9ce20a7c74d415580da1c320a4cc7302430a7c62c40c581f6471a047c49d0fb60b6a03cc1cf084500a624e80fb024200cc03e803f085600cc7f580290372023c24c83e7026601fc0a58431084e199424c81b9085600cc7f583e7005204cc03f808f084e052c23383ff03ae074403c408f885612641f3813300fe1874352407f840a2ce459f83c7167500a60dc802880f3127424c8078805300a4114864880f3023c211402981f6055424c842b00663fac1f3849b0052072c00080fb0c9208fc359816d030201e411f82df0396000403f8031079e03145d08b2103322ed4019863b176e05242958619088105265d78373156900a607d81490c9206b4000823f005205b634c8b368053126c0d6800100fe126421580331fd60f9c359802902da06063748baa82db11a4235827700620f3c0628a4914bd00a60d6842b00663fac03f80010bf2020c321859d02da00a431380c5030206dc5d04181805212740d6800100660dcc1b880c5044a2eb45d9861b13d505263248499085600cc7f583e7093603ec11f86b300fe03ec0c0823f085600cc7f582df035a00042fc8333066205240628698829311a4235827717422e645ad824d0292266a062cfd10e221bec062829f0d3e2e7a0c0c23f00ce0344234846b04ee10ac0198feb16722eac5cd8bcd16ba2e8c35d869f049a0b7c29c819914aa0f2c3c2407f893a4882019c0fb006612748f44033806608a40c8403380fe058c0008691037a10ac0198da900fe052c217859308d211ac1be4155835a2ec40cd8b9c80ff10ac0198da9093210841f240338ba203ec3248235047e0b7c03f8155006607ac0c08b8714de06641e78b3083370a7c0004199951e0a2c4e641818ba203ec3248235047e08a403f8155006607ac2be8161029612742178399066a066c0cc8181044a1674295829302da07b40d4857a82db05b459541eda41207b413a4335873200cc16f8649047e03ec2e883350c8626a219ac39906ce174407d8649046a08fc03f8155006607ac2be82f905ee2eac5d484ff0e02190c3118335010207945a443998ba203ec3248235047e01fc0aa803303d60b7c1cc82f917562cdc1e792f4873315f454789b30336066422f8b3917922c8c1cc820488bf0f1c1e78b3b167a0e6458b41eb85be2e845bf8ba3174e1a7c59a83cf25ea2a3a0aac649045208fc11a80fb09361acc0b180010d221924114823502aa11a42358277037b0b7c14241558936192407d823f0d66052c21782b708ce117c29586ee80671924114823508d211ac019827504ee05540ef800082ab1924114807f01f60554324822901f608d4019803f0da2068c234846b04ee))) (q (q (ReplayFast.packedGroup 6 0xb7c4a3459985be24aa298c2df1285107e16f8948883b0b7c4a542ef85be0bba199c2df1559094616f8a4a849f0b7c552410985be2a72050c2df155101ee325829280ef01dc104807b05cd01de050807700f6183c0df40a1883e01dc30685fd10820284052814b097611841fb84a105e21ed203bc0770412453203bc6130b5a059403b87d51fea1b8c2be825105be043c2e5841f02ca0ccc0278411109604cc04385311602093c0844077883e05942cc8077218a16f403e40778b32107c0b286130bfe028c2d8803b00ee261c2de841d00a60eec071832880ef01dc86d836307f916c630985ad80f606fa1a7c775069d00ce21580331fd50cce16f83328ae708dc40b45678742043a112c4dd029608922aec823021d145622580b50db61444187440f8ace043a175c4b919610b8e2ae8d908507445408741ff8b620726428804e82f30b9c0df85150b4d043e0bc81ff0ae607fc0e481791086043c2078956821f07240ff81790b72172c08741ff85062b2424085b905c619ac16381c912a605e4011933b01a207fc56542e3850607244a982eb02f107260e4828305c62b2c2dc89db15910b8e14181c911920f6c0bc41c982f2172c42a81650b720724171845113b62ad2171c5b902f2172c42a809d26221ccc38b8165156e101c03989c0839305e42e58125039202d20bcc2df050605e45668165157216b41718ad0850717a414144c19f2a1da223ac6fd08e90a0e2dc86170406130416385c712aa120408f82830ef218dc3d8844b24aa255c84889508983130430b85e91259185e2dc82030982185c41c8a528c2f11742dc45c78b7205e42e385ad82f217a44ac44c182f213042d685b9098205e42e3cad10e5a270a2d6d01512b113062dc85ad0982276c30b813d098216e414785ad0b8e22743bd87c71fe61abc48346178b5a16e426085df26c60a3c2e386870626254430b899e8b93160c00345c7855e16e2260c4c105d62552260c5b9098216b686485ad12ae17249b145ad8bbe049435e45038afa04b2167c1dd03d239c414c874c82f316e433181790a060b3c2e38ac28a0716e4926882f0f020b2c28181798b721bac926882d0e0a19840bc80871192329c4a986ff00d616b401146eb8b72021c564466382f20c4a167c2cf12a919862f482df0d6e1f1437581790b1216e433184170d7a198408746bd8b722b3c4ab8abf25d1198e3318acf12ae082c55b466385be05e435b87c50dd646e42dc866112aa253481d89508cc316e435e88610f0d115640a86630cc211544c448618b720abc56747c5810e16e2392c2af0ca517ce05b874482f304f42dc8179010e254c8a38ac882f316e40bc8f7f12a905e607385b90d6e42cc10192990e42112444c81788b9304f44ab42cf8b72080c34482cf169516e616f85b914f217a449e82e3150116e616f85e9127a17cc1d985c9082e3e3404a85b91501172616f85c902ca17cc39286eb14391c9616f85c9150a2a0c2f4893d0b66155e85882d70aad172616f85f30bd224f40738a810b92280454245c98db61722370c6db0e7917ce16f85e9127a2154540809d0b731eec4d343038606136e3f184da888b16941f242e585a217ca087c955021e215414785e912a20b944ac844511563ebc4964445821e17a414789510dc2254a172c08705ca16e44a941ff855e1c92087c2df051e1204241869b10aa07fc08786eb268a25644a985b9088a46a2087c10f010e25620ffc10f01c21c0c31b8483055e1f1449688ab12a607fc4834855957a0b7c2f4894f14f6082c558816508ba2aea428c4b90c0d16ee36d84ba87db03a41f6429585be0a521b2c3650b751bf60d381be83c7078c028401d803a48aa1fac519056a02dc303428585be1bf44d1899710a2215448183f513420a144d280871a4a19aa42ac8511336082c4d0485193420b7c2f48903132e059433582030dfa268c9429089134a263c4cc46fd85be265c428866b04060a1414a89a1055e4ba437e813d1205214616f8997010e269491c86df052a0a144cc807d2041212625087b48f933bfc78383cf0f91190625180f48bbb001c32085e10f1914b629685dc81f703ec880483b81f6234218ec0fb06391a4607d869081bf03ec06f424d81f6093210dc0fb043508f607d823c906f03ec8ae447581f611d22a5c0fb0a951ac607d86b089c703ec271412f81f604ba37bc0fb0ded20c607d8e8a854f03ec153482981f63612051c0fb0145209e07d9108802703ec009423381f608ca103c0fb040d206607d8a42850f03ec143443581f610d2170c0fb05c1203e07d88f0901303ec984480781f6289a39ec0fb0e79200607d8806861303ec18447fd81f620da3fdc0fb26e11fe607d8f248fcb03ec473449581f61252350c0fb0d411f8e07d89dc8fbb03ec6c747d981f639ea3e8c0fb1dcd1ee607d8d82865303ec19447b781f6340a3d9c0fb1e451e7e07d8eaa8f3303ec78e46b581f61ad23c9c0fb1aa51e3607d8f3a8f1303ec6de478581f638a2096c0fb0259014607d80508ed703ec5c0476181f62eda3a8c0fb191d1d3e07d8dbe8e9b03ec756474581f6340239ac0fb17d11c6e07d8e228e2303ec646470181f6306237ec0fb1b491be607d8ce48ddf03ec63046e981f632fa36ac0fb1d011b4607d8e868d4b03ec5fe469981f6353234ac0fb18f119d607d8b848ca7) (ReplayFast.packedGroup 6 0x11ae39485a5025e11ac18e448f8c6e113c10588410e521694097831d219611ae262910e88b3109439e846b08b2082c46a445988b21082235c8f307b5109642783db12f214cc147897d131a49fa210c5530189102650a87548337066c2048197091d0f9e0e48806872f109408742b78c6e112a159c421021d02e668892f91ab902ce0598beb015e2ffa059c0b301723302137cd591a1202ac64a40b1856609bc05880b7198109be5f580ad17fd04e61bf8138843b03dc1944139856e429a03ec5f10bc63a9a00dc07d070a0e4c1c7846b0eca475401e90ab0b1a20dc00d8295007a47543b2846b071e0e4c1c290ab0b1a20dc00d864f214e1a3c24f849b221613741b38067022a209412d9339240604e41fc80cf025a07ec10481d10dde0874378858f0ff2097414b8ee484bb16740bf8e670bc239a210ecf4511d2342472f8e2b260e087212dc25d04b5006e32782430492429c24d84d90f364b4c1cb868f093e0d9c2cd826f0dc6034403384bd027a033c09681fb003607441fc86ef0b0e4c1c2c783e70f9238c22c3c8550de223a42238587032a38aa377c6ef0dd21bdc2038af88b0f1a6c7a288e90b0e3d1a235c20f2156449a1d0ce191ca639e43a98d4e86eb0c5c33781bc851319ac1408289049d0dc61d0810f06e20dd42358c6686eb0dbc1ba8c6486e30e840878ebd18d20dc475c47659b5228ac33e4763962225f493a80a08e9721ec60d471187be4a3237bc96115ce1c3456c434f869e0992377c6e910aa1bbc203895f250a2102377cad7041625a2374c413081a2b64420895b250a1f52340cd1317da345c1d088788c531ca4087461189020a4434045f38836043a2f6c2e31d69151e0d481be85ef301425c8c0283573fcc2a390e301fd030604e876721da06ac3d582f70e3203022ebc0770dbe2bfa0cecc771d3a02dc678407391323134039418f905e0abc43a412b8cc6171c09585b0831b27442e589e1139211444874177833a05dc0c7818d186d1496294852507f90b4e16382d30b8d14b6157891289bf0a4c0e3c66f038d121e178832888d73adc1b98ebc801300243a58765264205ba231c0b301721ba21d1c71107461e4a1e3c4150e220e8c20a8792874702cc0558744866f0e8c08742df915e043a15dc2bb017a1d3405c86f8817b02f42f942bb8dde1c4405d87348567318c67380ab1a890506067851110e103260f281be80af015c07a823f019e032405186e700720b6c15d8141179621c4273851105660b7c0169164856703d40898271077a0ba43368fab05650b7e03e80c882830f7c0a0807c80af032405182bb047e033c2d283db00ad0aee2c884bc80af03d411f86f70dce038406480a300720b6c02c805300ae06fc06785710afa12742518827200e0aec35684ed047208b48b284bf0bb20c9c19b8775109616cc3ee82de85773dec25987db07e20a5412186310f35032607a811301461b9c17880f5094608fc0df80cf0bd223740f081e903ca2dc406484d90a221424109858f092609c614a879a8193028c07a800b047e06fc24e84a311ba07945b881e90bd2078408986e7019212fc2eb8463024e0acc110846a819306fc46e81e516e202940f481e1019e15c4051827106721b5c243858f0f4a0322138c463238a12f443081270c220fc42d3423f81ea12742f480a30dce152c11f822905b6058411a852d078e0aec46e81e100be016c3db876308e623740f284df16e209c436f81268a5b14b42c8c48700f914b625e80f5093a028c2a582db0fb612fc373823f02c201f4875841b09be483c173856b0d8e14b226fc163221606a4213d1c500590f1e17386e70a9603d40b080e10bda08d405182db0452127441382bb11ba017c02d805d0f6e1d8c25e8473078e18448e280a510c24a9c31443c78222044c26f85910b2a15ac1e3842706320e8a3dbc4bf0ec70cdc0de45218a4205fc8cd47578eae09223afc413081a2712302c60514311d5e12e8246823b128c08e42b1856221fc66e42b1835a33840dc8d1b0f6e1d7c3aa875710fa1d243b18299053e33146858cef009a076c115821f1a3a347c67d852323ea1a7c0b7827f056121fe3db81ad19c2074c14c8d0a90fb06b467087b7053221f23afc5630f6e1d7c14c8cc510fb0764685487b9a5602ac669487986e6043a3d4c00117760a643d448778b4a033a439c0d10c6e16da438c0cf158206fa434c0d10f69219e0dc83e882d70acc0b582f085671bfc159435b86b6043a33cc10b0f69195e243810e8af302d42be844b0c6e1b6c2bc82ff0cae1dec3be88110f8e1fcc2d986790bee150420088659ffa043a431c1e903ba06fa430c59f0b4a00b23e4cf0502f639921e4c3c90f910f06019807e85bf0b7c1e044cd85be133233dc2df0cf5215616f8a8a848b0b7c122412785be049a2c7c2df0b1d214616f8b2690970b7c56a46f185be1bc2421c2df12b91e9616f87a486430b7c190458985be1622420c2df109520fe16f88a490730b7c41f482f85be2192416c2df1165208e16f8a90902f0b7c4d447d585be2a1a3e2c2df127d1e0616f8a8c8ed30b7c450472d85be2a5a382c2df15251bae16f8a948d7b0b7c54d466385be26aa330c2df1281185e16f8a9e8c270b7c55345ff85be2aaa2fec2df151d172e16f89ae8b8f0b7c48245bd85be26b22dcc2df136116c616f89b48b5b)) (q (ReplayFast.packedGroup 6 0x53c44283088b0f4af477e4585917e0a5c0ce45799a9602ac676455d8cae120c1a6407d9d4a01f43848ea08333096c0cc455b8dc611522a9c35b0be610d40ee88828aa306f414a812705de3bd2299c65706b6041a267c07700e5131601c9332895f12ec2578656893312f400284150cad10c62188499093a1f3c012405183ce0142242c6570bd2116404384bb12de082c2eb440f82ca1f54043845915b90f8e39a80af0d490e765f180af17ed09be36d8810844b0f8c2078224816702cc137420f9cfa0a7c76c41b184ca043a0abc39d02ad00160d884851b0e001402b8533041e1ce47f784c521fe075c6ef86e70eb64d6469644c5899e0e4c244420f890a35e410783d51ba100160d88d870b0a0a642628d951b8a00140ed8dde800b12146bc820f1ba206c40ac87391b0e00140e98d80898b12140d881fb037d083e24281b1037e13143ac870f041e0efc2428d790362361c5088cd4898b06c46c3858519aa020c0a38565053213146ef420f841e4754299cc1f036212146bc8d8700ae33540558d2d03aa360421681dd1bbd083e02b84850362361c2c2812d19aa14cc14c8dc50626083c60f80ab03b234b2299cddb041201cc299855c8a9f0a243ed810e8a6712146bc84fb0a8a06c42428d791b0e04b466a85130a660efc50b4533869600f4808452d868e195a262c1db1b8912160d885850dce08a424241b1898a06c2267c20900ad06c666a85851af200bc02b81cf035e07440e58209039a34b46ee8ddf1b0201cc6e280ab0a0215842f08297183e376c6d081b10b5636aa0d8c58504460e4c6f083450d3e06c46e844c5835a015a247c165102d122632b84bc890b361c14f8da088fb1f6c9994477872e01ca18dc31b0c4201ca235c15d06b6480c03a83f909321f6a232c8ab00e5116636f8455872e2192228c3910036043a227c0e10f6905ae174866d02d510fe1ad85f316f10f8e32b82b307c610fc19f80248893080c21285430fe111061d383f6887f0cf433680f705120aa4239842f08c910d61d980bc886700f41a444258f8e3fcc357441b8c7a0b142bc807285d701c420a82eb009d0e9631e8072873f0bbc36686c908410bb6104807285a31dec7f9886901fd093e32682ff089241ca084c35b07f9041e0879265071d040e13186690cde1fac15f813880e717a403940bd86b60fe2039c107049e01cc14885ca80e702f4083824f01ce120416886130d0e215403986eb23ce0954397873105663fcc08180d1050e03ec19d810880e701cc42a80bd021a093c24084170766176c7c683f7012a0bb41ad410785a2041c58782d1017a0434164835913c1085623b8214863b14b42e341ed8eae07b209dc13b0b9904fe253813e825f04bc18e439d89f611021cac9cf10450cd609a833486cf052c267434786ce0d1a1a6c36706990d261b3834887270d9c2ad410f874a043a1c8c39d021d0e3e1cf810e86830d04087438d871a043a1c5c38f021d0cee19d810e867f0cfc08743898722043a1c2c389021d0e0e1c2810e87030e0c08743798702043a1afc54f021d0cf619e810e86870d0c087435d8aa2043a1a2c395021d0c161c5810e86070e4c08742fb890a043a144c35f021d09961ae810e814f19a405341fd85ae1afa0c6c21b086904c60298304825303841a28302820f02f415789db10d61dfa05ec1290a6602f433589790cbe0b444bd828905f6407c098810f0ef627dc4b840bd85a225ec42780bd021e01cc336810712e212244af84ab0a6625e492a86370b8a207c40d81690f8e0ab448741078a6625e4168897b16f601b448740bd817a041c4b8412985a225ec1578532820f25e4241837b121d02f6037853305a225ec5bd897880e70b442278073084a25ea039c0bd05a210fc03940a1a1661eb2039c10f020e113c05e80a106f210cc168802d00e6105c1d98a1d0b663e24085826480e70de4050844f020e414423d80e71f762be4205807313bd041e16880a1017a113c0168b0f0e521a5c09440bd820e01bc08781fd01420b4448789e313c206341578c47083602f2212c4250141041e0508107051e2c440508107051e0b445878459014207f44e4886d10de42cc2ab9299055e114422a44598142041c1478978820f02841bc8459020e257c05082d112f60de481d8978820f11ec083445981420de423d897d020f039c23e810683fb02840fe806d05160de423d82d108b225ec4be86850de2193222cc0a111be0de221fc02d0e510de61bc80a181420b4430985330f96093a1bcc2d1087e0de45838b050cf6311a1bcc0e705a249cc92a802d065e18dc8628401194e1cbc39887b10f2a1164394810f00de11fc3b1837908ae4a6222cc46b15ce2384587443f85a225ec4be84258db225e218ec5a5063a1ca43da843f0d690b461688459084a039c12790610b95116616884250e423ef422c90b10141116616886e110a90b961b085d885a30b44172844fa5ae1d8a172c2d1084a432c1728b0311be277a172c0e705ca11ac439844e85a31b6c1688459101111ae1058a01139d11661688f7b0d1e109435a85a501a211ac86584590516277a22cc42505a21ad42d28f7b0d1e11ac378845888d70b9410589ce88b32c0c23d938c85a3109422c848f21962c4458182d1085211ac57384a7098a22bc57c83ab0d7d13165738b03021e446c198806f257d) (ReplayFast.packedGroup 6 0x151417540d7806602b406d85170d76008c09686e7029e12e410481cb039a073c0e8815d0b82035a06dc03324aa04b40a780ad01b607340e881a702b612e42e0922d09b209c20adc0330dfe0d3426c84dd0dce05ac13840db815a0824019812d039607340e780db097203d4885802c81b717a40ae80d7872602e40cd858e815b00cc067407d8bc21e2202ec62507b201ca021c2db0ba5005e00b80db065100ce0568da90a36010c1a582fb006601f44fe91db0be60e5c189840101c2008c929864b045615dc0a584b901ae1f8c02e81ad02b621140c2c30f0d9e07640e98ab282b70c2417781d903a603dc559857280bb01cc372876d00ba06140ad858f07ea067409588bf053e080c0f28e7282b719b442281bd1d51035e0a5832880fb02b46d4851b00860d2c17d857701c21d94019814b00fa035c087815385120ca206bc4bb24a6192c0a5921100ea480c3ed80d70b860824310814b06ea094a06bc02d0cda1b1c36481bd062e06b40fc407d8a36010c0568da906960bec25d92530c9608ac2bb80e10eca00cc0a583450702181406b807d035a186418c83290fc601cc01686c30a4e1db40de824d0fb2012c10785590bc60a7c76a40d78c1a056a03ec4bb0c0a052c06b8473043a06f403e807306be063206bc14b08e2149c35892a6815b010c28d855d01ae08d4056834d046e04a614a862902ca16dc3da84e1002a00b4250822481af04a40a982b30b4a111488880d70d65054e09482b30676146c021855d02ca00cc0a5832f0bd206440a985bd107a171c23d8687021a08fc11885b90cc60a1c39792d8847f171c0b280730b1e16c4095855706b6247a0a9c32f0296010c094833b0066146c2ae81910bd218a4159816500e6054c05d822f80e600b4118823e817701b410082910a861204117845b017508fe03682010b5a1c343964231886a0ecc1ad920308820c2c087422f80da0804148854308be41820c8c5e90c520acc0b281910342052c036828b009601d490187db062e06e41f283b5012506860b280730406244c97489e48323059403982030bd20acc15781910366068418082fd05920706147891083671ae448641a18ef21ec47cf82af0d0e12a4353857d22221ed4068847b08750646157806d05161b040259203032202bc34c412982ca0e4c28d8043069a0684328822b02ca01cc0ae841500d20484037816500e6052c025802718e61d4463481bd05f2105c14b8201202a04a4095412182ca01cc20a815d0a8a15044f285b9047e01bc15781c880d305740b28073077e07ec0dc81ad10b204842f480690a82274c321891080d3057415881490ea2001c0e0806926c905260ae806f029104862a2807118e604843a841a18a36010c92a834c81770684118867e815b08dc11a8fd681270cb4016404b8d2a02ec05681ad18a60a7c63680bb015a2f9c0dc8c83035a314c2b18093190e1a5434f808309fe31f427e804b0b160efc6d48229075d012e05d80ad0372320c0d68c5317ce020c02540ad8176082434a8093190e30bc2828073015a320c34f822f190a15842f085e3190231fc5f3802f09ea1d0c37d858b077e17bc0d9881300821c0a117c61b017502b634a8093190e30bc28280bb035e314c5f3802f09ea1ce47f780ad0d1e1762056c0bb035e314c6178093190e14145f3802f09ea1ce47f78083017607740a385651909024e1b780ad19062f9c04986e7079631fc25c8c88812708bc62980bb035a30bc14687410e1e2f9c017809289c71874039436f845e314c05d8be7035a30bc017828d0e821c3c1b78575077e024a1b7c28d0e821c3c1178c53017606b46178be7005e02b42f78093812602040e78bfa851b08bc62980bb035a30bc5f3802f015a320c28084f4845f02b40d1812d0c261a52056c0bb037202ec05681af18a502b634a866b017630bc5f38083051a320430780ad0b2a15ac2b6856f190a0dbc0e98c4123ee1c1c117436f8cbe1a52117c0730c5a020c29191f70eaa1d643a4870f1422104c63f822f1f6e20d40d98696845f02ec34a824b02de013414c85f117f502b605d860f185e2f9c04181a30a2208bc05685a7190a0efc3b7428d985e2f9c0178511045e13ec27a8c2f17ce020c0d187390e823fbc3878a11077e322427185a70abe051a117c64d01761a5411781ad0c26314a117cc83051a3204617822f18a60fbc644836f0bc2321405d868f0d290dbe1468c8109ee1a6c05d80731f0e18743f0836f1f9215d40d28c06845f320c6448c2f01762f9c017863d0bbe18743058c7f190a0f2c2b0822e8c7b0a3464080bb00e617840e88c848be3076463d428d991217c41468073017631fc20a865709761ab464185e3190a186e0e880ac851b02ec0fd861b0ab618f40b2807718fe10442058add138a1f541468ad88c2708ac33540bb98be184c05d436f98fe320463e836f0acd1a5e1ea8c7c815b1a5462980ad0d1f076c32f466b853e31b232fc29918f5184e64485f18972305a056cc5f17ce17c417381e9015917c63098bfb03d206fc0f885f0815b02b45fd464d8d5a3222309cc5f015a2f9a05dcbe7017631fa2f8cc7b0d2a058c14c8c528bb32fec629875b19090c262d583088007000c1d180b30b9b0a642ac45cb9d360a5c75945c5811a468417345ab8b5622122cec151029e0c242ce85ab85320a5c73b459d82a2)))) (q (q (q (ReplayFast.packedGroup 6 0x432c03d40f383ee07d40d383b105dd01ee000803300ca036c8ea852900f6151c0df9173034e04742748b1b031d038e8ea888e81b700cc000801700ca1554997816501b643142c6809f0305036e00080650066155403ec60d019d01ee0a781be80ef0004032807709ca086c18882672432115203bc00100ca00cc2a3832d04de01dc03e807b0a560a4c2aa86df06f901f61c98165069501ee00080650066151c196826f00ee0d141c08115000201942ae80330a8e0cb40f981f70a6a1fd40d3849f00b603cc1fb80a880ef00cc2a3832d007a033c08e83d722fa0e4c19f405f803621c200bc07d02d607cc0008017061a00cc2a38065031a069c0fb807b00ee017c0c590cb10e1017e18d813500bd01de19680790a6a0d9407187e280bf120c03b813101520aec02f80db021d01ee03e816b03e6000400b8065061a07dc0d380330a8e063403d87e30a6a062c1a3858d00160614438865708a20d6c054418b8002017418d407b80fa05ac00080170636019418681f70066151c02b818d00824a8c08b83dd24060d3c03c8198802f063403e816b03e6069c0fb830d000201940198547032201ec1c0818b0856015c19d8341002e009413b805b0b8a067429384f3032e0b0c08b8fd6833b016c7d4418b80020d1415d838100ca064401980cf031e4a8c43b859f141202a402d818b05521b5c0ccc033019e4a8c00088610b1e1f320c5c32d09e646dc049818a831f000415d8065032200cc067864910920fdc054800b0eda163419684f3236e21840c5407b8066033c0c6807d02d607cc0d381f70002019403d8347031e167c294906680f70004032807d02d607dc0f981a7031a0644019830d0a8e03847eb87b50942065c05483f70a5201ea0cbc42b00b61db48b8832d09e619c20c8c4610712120c0c7c347069a2824891418d82d6000458d418b8c6216120b5c5e900fa05ac01981bf034e151c08e8033037e053c0008065007a475c1a6858d063616fc18188770b3e12ec04987db090d061603b80a882d7047401e80330dfa000403285470146005c012816b00360d2c438805508b2495432586b10cde0bba0b5c0a30066033c000806510ee167c862809300a904760008033022b06fc0f284e880fb00cc000809f00fa03be0ef81be81bf14ac0d8409f807a06fc0f084e880fb01f401981bf03c2000490880b280bb218402e407d8bd201f40b9819c80fb0b140a6800100ca00cc2a3858f00f30cb419540658a26143418d400181ae0e341cb807300ca000425c8079064601e400084b901be20c403280d7072e01cc2f982b3071a0de418284010066027c08a807d058a163c1699019050a063c249816b0239027e011901501de01042ba809f09de09c208ac07d16e607642e88115016a089417783e125a6090c2ba8240822b0c7404e866313a6276c4ea407980ca00cc03c803300ca033a028c1db00a1037e03280d7071a0e2c01980df030a084c0ed8114830b075c0f14115842608f40cf81d10315037e06b839700e6000425c8065071a0e2c01981eb00ca035c1cb8073071a0de41c583050066037c311819081bf00cc03281cb0259000606b838d06f20e2c18280330002037c0cd81150421037e0328033019e035c182934500ca0e5c039838d0066037c09681cd030a163c0244185a45a03e414281bd05a609e2095c31d021a163c09584cb055e275207cd22d0529037e032803300f3074409640018002035c182806500664d14067806501ae0e5c039838d00f2126c234926f03a6075c2c784228003019406b839700e60e341c580330402063406f81d30396075c21180010532177206fc0d700660e2c1c6819a80f3019406b838b006619240968041029e069c03c40658a26035c1598379060a037c2f4806525461c4437387b50016004400784b9030a0c3c09b80f908e6199c1cf8fb7258e09120c2c0650e2200342f480d70be6002c05482b325461b9c25c80df071a0de41c58305006606143da85e9032e02e442583e125a609020cbc2c5024e163c184825b042106160d786e480cb035c1598513072e0c1403281a92082169a032c03301ae0c141c58379071a0acc1cb80df068208fc2f48513037e432c22780e10b4e065c251811309d6121c0c28113090e019416281270b1e0c24155819880cb06fc03281d303aa02e2032c1bf00ca34447a78c9b1cc638bc2168e8c80cb0764425821d00c908fe25c831281bf144c06f42318bce02ac28c4225893a03d207bc0f708e619b4016420f855e172203ec49700fa001a102cd37187602ac66c41ef8c96494a024cf4b1e9e17847a6402b9c12316c74c8d3f1c8600ac0248520833b0b4c14241978a2607ba0c5c299040a30ac0c58e06832305dc08ac115052906365c68b57032e2c7206fc42b22e61922009c0130baa108206dc077063a036c04382af13d1036e24785b10986198a06bc03301ae144c1ef83470696004406f84b900821ed425080db10c618048ec8a1b05ca004a06dc0d70a260f7c1a580410f6a12841a380df097200f4008800d001617a40c6848b072601cc1a5834701be00f42f4803301b60d1c865834b007a004443881d90b8201bc2c78c9a831b12e424186e50c2a06bc0398a1b05ca0ffc833801308da0bd4911855f01b6163c05c81d302b614f40378c5b180a1bd4628415b9a4235a40558cb081b7) (ReplayFast.packedGroup 6 0x2c6c2a983ef00e601ec04580a5834220f2045c06d009e012c206829105161cb2042caf502aa25d203dc05b002e07ec104800d001e006c0ec81cf00ba0cec19e8629006604b40008b1b10c216542be9203012a020c40c807b055e14c43dd86168107020c0d985bc81070c4429a86870fc6034473689110d7216e203dc01704120034007801b03b2073c02d805d006604b42ca857d2406000458d8629067a195c1f788190622218404986d70d061f8c15780d11cda08ba02ec073082a00040ae901280b7005c00d81cf001a00cc02d805d0695016e00b801b039e07640068209000200cc32b807b163612ec9018085021e041c215805b0152020c096405b8a1a016c3178554810710ac089808b0105021623382890152044c045812d094a3f6435582f52519020e25286ab112d01ee00d800106b60fdc24f865709760ee4052800d00ea043c299850d0036005c0ec800d04120c44332853509c219f401640599c6e39ac6b387531d2d00762d480850106330a00dc00d0002006c1fe83fb02124b9c230836307760d241a584dd0a2e1a4a00dc0011626006c007800d002e08240398001006600740fc81af00f60164502804f013e05f4571409f9a7602ac66d405984ba23147a187f91ec238c43e48bd11ebe0a5c2028ee5000a12dc03a805904b60a5203dc00f003a07e400b81af034e006c006820900e6000403d809f260e485c059409f829e0b1c2c78285030219b436183b124da08843f1407b801e005c104807303f6000401986630b8e02743868d3b1a6a35946b1860923dd007600d800f002e082403981fb000200cc16281cd003a027c331807b0b8d027e00e8017039a006c007820900e60004019809f1c6a34d46fd8e050a4601343ad87550e9205bc12580a71c62150c2d6809d0e59029e1c98345009e061c053401d802e073400d800f000200cc00e809f1c6a34d46fd8e050a4601343ad87550e9205bc125827f014f0a5470c409f8036003c00680170412000404f850d07260e042ae8345009e05f40c980a6813f00cc0008017001e006c0e6820900e6231404f8545032a05fc32b8383014f2d7c72983e10529027e007800100363d847328d610f923a4c291804d0eb61d543a4816f04960a5200ec01703f6007400b81cd058a006c007820900e607ec000803300f6027c3bb8491122a0ba414a81bd0741027e16281c105fd01ee501809d0e2602fc69d8d351aca34f421682b88037003c0068017041201cc0fd8001082a042400d81f9058a2c4c03bc00100e6105432b84bb081a104c01980770cc220fc33187d5021a0cf41f78359045d01de20680610ebe242c1f786b913a9018614582ff0eee1dec7de8425194e25aa00dc001002e073458d8017039a06bc0d4814f041201cc20a800102121034209801b0cc2198c3ea833d06764444183806d01ce1c143da853508f6034435e85eb0201006e0008017041201cc20a8109081a07ec00d801d92164ba44e9401b802e07340d781a9029e00041048073082a04242068413001e07ec00d895b067a4444183806d05161ed429a80d112de0b2c223401b882a0b240598345024602bc69c8d5b031222da007c01b002e0754104800f0396003400e806102e2053416d82ab09a2113c2c64061802e072c019805d8a2604b200ed21100e610540008063003a195c286810e803b000403984150aba1554087401b802e00041048073001e105400692110cae037a007c0170396074c0ea800d00024844001400d802e08240398001007a00340ea81d3039602cc00784150826103419f8341021204cc00d89c4801f013c2e683a2801b01842868041007a0034005801704120004019800f09ae0e4c2aa838907020cfc1a08527097616ec02e86490fc621242f4917107ee00742c780a9016607341308065844e04b202ec00100c2005c104839306820cfc1c0804100e60194209813300ba006a032c001007a01b4027400f8066000400b820900c2010401e800f00e6019444d8389005a12ea030c03d002e0824039800100c2226c19f4061802e00041048073007a018444d834080c3010400b80330002082403980610fc61b9c01e800f00220034005807700f612dc05186db068e027a051c5130a2e429a04fc5e90b1e082403981b1021e0d6c3af80a90aa202cc0e6807d873204b203dc7b90a5a12ea03bc07300ca226c016886480cb1f8c36182950f1d0186020803d118a1054209833f068204cc00d835b00bb21241fb401b881a104c3ea85e911be256a00bc0010066005c03b801b007a027c109401b80ee005c0198547003601740b98061052a05da030c077002e006c019854700ba05d403a405d89ca0004032803304260c9c3ba85bf00ba14dc23e826480bb19bc14a401b80ee005c019801b064e0a540198077002e006c109800100ca151c030842f037e01740fb8053014d01760198077002e0c9c109800106360194174805d0b1a0d2c17d838307c1018605182928037000403280330a8e0534149801b0cd2445c90384e8803700cc000801700ee01ec03980650a8e0534149842f0636157403080ef00f20f64016886106fe1ab400d863504b205da03dc00100ee0c6c2cf80650b1a0d2c17d80330a8e05340f7829280ef00cc03b807b02ca0e4c3148861019d01ee06d80170066038c03e8033002e01dc06d80e3005a)) (q (ReplayFast.packedGroup 6 0x2ce03c847680e711dc03c808f0126021c23b84010bd201cc05280a709c625dc4c1813f01ae0af2039c0b308ee01bc05b80d708ca003c23b8093011e021c2f480730599035e157808e816f11dc200878702ba0722059c47700de023c04980870bd202cc1d280b7126e24e403c825f126501e60708078816f11dc037808f01260fb414080e91fe617d43bd832f066249cc1d285e9203e25d2059c98112760a3c07490b50bea18dc1978331110e25da049c47706a6023c04e80930ee61eac39b93108127003c0478087108211dc87682550502119452e408f801e11dc2f484cf011e1f143ea82550f01023e2f484cf011e1984105872c811f17a423b808f0ece11fc2d6801f09060dec2e3408f8f561cdc8f387a70f2a11dc1a985e908fe01bc30191250fd214c203dc29b111901e624180d7088501ce007806f02460e9424a898112ca25dc068828f0e55007e00787c50a62129c1988215087218dc0948320802f119453140158416107a007c01700f60054007803300f2007c20a8073004e0dc405b868080e7057400fc00f002a00cc1f485a300f6195c0c08566801f0054007801702e202cc0a7817d00e6003401e886303a2007c2d1855d0976024c04787b502fe0e0c07d8179086210f207dc07302fe05f401e8015016600340e8801f0b4615740a7800f02e2005c25d809300f6063c2a74073802a05f407d803901660fa42d185cf034e053c007801702e205fc314865700e6121a0bfc15d02fb02cc00b807b002a05fc006817d0acd05fe00a886303a213a2059c01700f6005409681bf0b46063420a818b0ace06240c280b302fe0a640c3418b802e105432b818b002a003c0b88181001a00f403a801900e6063e2178845005906060c58015001e005c0b88180831b062c09685a3002a003c00b8171031a057432b818f0303173c0c080fa831f057432b818b002a003c00b8171031200f403a87a900e506360df807b002a06342b38189030a000a0c6c17d002d062e00b862902ba05f20c4c00d0066076c0f381be830f15641ce418583ba0032025c28b00da012a0bcc6fd004901ee00b8171002a05e4007807b073605541a285cf07d203ec2848181807201cc03a417f8746118c1f1407b802e05fc00a80ef01b6195c03d850d02ed05fe0aa801682fb005444d4179802e0554314401785da005400b4177820200320b8c5a5002a05c4415807902eb04b40b9c1d1001905c62d28015003d05be32b839080c708440cd833703a6018c12c85aa81070a2419b40738bbe020a00bc01700e501de2ef80768037177c00d405f8bbe017a07bc5df01ed024e2ef809282d7177c50d4165890a01ca0adc45900e505562ef8392829b0d740394149881e01ca0a0c55b00e504d62ef81408263175c039412f8bbe21c2095c5df02f104a619a8072824f177c3484087810e01ca091c13500e504862ef8896823b187c03941158bbe1622066c5df019904062ef8ff681f3177c0dd40ef8bbe0c2a071c5df1fb5037e2ef936c81b7177c18840bf8bbe4b7a058c5df09cd02be2ef92dc815b177c84d40a78dc601ca052c6df00e500b62ef802c8107006404987da802b0acc0ae80148063352475d8e130c8e1bcc768402f80a642a4999401582ca0acc2008015014a00bc041806f10c617a41df803118762fc41b68c5b03ca073c2c788be8107025403980710a8a080410687190fee31ac2fd81cf0a0500c691680f9037a012a017c0a5002a00bc0b282b3072601cc00082050dca020c0d781cd03a2437c369402f80620294056801502ca01cc2f484170566000420083bf040a01a4053807117e2328417b802f07aa02049b340a78ce61b941df858f025601bc05c836d039a316a052c0ad0bd2105c0b28001097212cc07a87fb106212742d18595014e00c602b80010ff606bc00a82b3077e01bc0188c13183a02941ea87410e1e1ce47f78807077e0a64508875b0e96076c5f7403197ee30045fa803117bd02b6000812f0b4a12e43fd40ab824e0bbc05840a78152109c19c406984620f9a00ac0690002131c0dc81630b46493c3248015014e12e409784b50296059415983930242057c24380ab045619540a4862b0eda203a055c06f18d2327c6578c0b086e19ea034c165056602ac1c982b3045201a2055c2b302ca0e4c05582e7014e12e40b280730c4e1352055c22902c6029c25c812f02ca0acc2008393024205241fa40a780021fec0dc8056814b303c69180ab1995022e0a681510ffa0a7c7268c7719e210b477640318062284428391c30e15020e1df815b010614fc2a28a171a2a0dcc5f840839d22179462d407b87d21ffc1c740798066219a03bc319072614a402ec657071d007e05683e88037149c2aa40178832167c056400f8b2a0c52006c0010066005c0fd8209001a003c00d81d9039e016c02e8657067a154c58d9203025a165403d81b1021e11bc2368467051202a400f83b700f2164c319827b024e01dc76f87af053e3a2203dc05b0066005c00d81cf025a16542be81fb041200340ec805d2406000458d86290aa60cf419d865707de0254039838100f609f4188909b10c2024c09487f504420394041808b045e44c43dd8320811701cc45b808b055e01b4153408b92da11e4206804e810708240fd8083014901ee00b8209001a006c0ec81cf00b6017401992030002) (ReplayFast.packedGroup 6 0x8c2858155015a040417d800d2481008e01e8239046e0a54011802d026a1b9c3f184b905d21b0c924801b03a2000a011c2950472088c11b803d0dce006c01181350fc6431c024858f014a073c0e680b8814b04b43e88511016212d400080d28093066c0628800807b08e42c8803d04460124016866d0529012614a82370b22057425d84bf0716012201ec03d0472192201ec237052a166c11c8223007a1b9c024c1350fc64904057812d03a2073405286c3005a012414b8eed1dd603ec774411f82d60992062c1cb03a616aa044c5f30505008670985f30cae06fc0449345015207840f480531c963b44635818323de1d1c39d80211d960e340ac8eba818304a400d8d8b1d3612e474e40a582fe12e40cf40859da23b0425c8d9a80ef17cc0d8405582520a2c036824e80770314210857d0b66021a00bc01700ee00ec0948281010a015405280a70a2a120420d4085802e00ec99d802301820344260811e802f00ec09487e7002d01de01d828101da04a4944400580ee0012030c0850009017e0308004801f0014007805e81ef03dc00241eb841e0012024c049000902ee05d800483c7109400241d5889200120e4c00f069505ae002800f02d5071625780048383126400241bb801e0d1a0dbc00f08a105560aa8004820f003c08341b3801e1d920d8c00f0a6504d6002800f026906ae3088004834f003c23a412f800a003c097412b801e04ac00241a1878e00120cfc5dd0009067600782cc824f00140078126823f047c002419987d60012082c1050009065e3868004832b18e40024193913a00120c8c00f10a1063e00788430009063629d8004824300140078120831712340024115822a0012066c0cd000904060808004831308ec00240ef81de0012071c005001e038a0c3ca990009060600792a281bf003c06f800482ff1fe4002408d801e02320bec00f2519036e06d800482f30ddc00240bf800a003c05f40b1801e02c400240af801e02bc0024177a4c600120b8c7a3000902b6056800482df3f1c0024165a47e00120adc59700090536002800f23d905260079172828344c4002413f801e15d2099c543000904c610080048253080c00241238b02001208ec57f000903ee2f0800481f3160c00240e9801e208a06bc00f102d03060078aec816f003c09940b3801e1f12053c00f12c102960078846813b003c3c04093801e1da2047c4130009021e2fb800480f710540024079801e17f2016c02d000901ce2fd800480ab003c4b1403b801e00ec52e800f202a25840078aed21961a7201dc5e9000a003c101803b00aa4ba44b14055801e001410190dd2192210201dc005001e080c974892e8037001400780790036015420a8401027a195c2dd807306b6176c0068283021205bc1dc829501be01ec043803b03ca076409540878cce0cb406987ea80f7143c0db403b80761b5a03cc0050036015420a813d087e01ce002800f081a104c3ea895b08ba2b6201dc49f0505006e002801b082a100432b802d0975006e0028055082a04f4039835b00aa003c0028401082a195c228813d00e6006c02e80f902ed006e00284150802006c01d803910920a0c43180bc8037001420a840108d6480c00d80bd0a1614243594073801e001420684130faa080c374405b801e1f148a3878080ab001420a8401091100be15685c6803f05740274017801e2102002c00f00e6001400b801f005e082c12a83950282021c2fe402f801e007c0028073005e021c3c085ff09860502017c00f003e005c2f4800500e621044288b150182050200fc00500e616d40078017000a01cc04e8841010e1e0c3c0401780e6001404e80170bd2133c0ad80a5081601bc655802f1acd00160078073002e17a400287c512c2021c1ca83a502b602944b1840b0e49001600b85e9000a16b4240801f0976029c20f80a500aa107200fc0730bd2195c241801e80ab001404785e90b5a01cc34284ab0902015429884290b8e0a4489b8bd7099201ec4014055801e005c25e8005011e01cc2038079009e1a1425587df00aa1a8c40a93510b66016c93940558bd2001403c80170b5a023c85a859900e6101c02782ed090220e42be85c702ba01d41488055235216cc08e920f029a15ea047c69b0bd2495c1904079800a17a403685c6800b17a404380791232021c03c85e9000a05044c18981011e2dec4bb408f810e01e42f480050282260c4c0828f24ae238440f881b02d21f1c3e14005802e17a4043807913020a3c0398407000a01bc04780a7096e260c12f897703560b5440d8934811f003c8628cab12ee10cc0e24079801e01cc20380170bd20e940ad80a500de43143298cab08660714157897480e7003c00b85e9099e01cc330895b010e05944b7841100de02948628cab12ce10cc9504073801e005c26780730e5a2b64043816502622bfc2088653074a0abc57e4073801e133c10581491e521f5200bc073011e021c23b85e9099e01bc00b896f074a02944b6896b00f219b45bd82af12ce1d8430384830fbe11f203cc08f099e01cc00b85e9010e25bc4b583a512da11dc0378931227601e44b34017811e021c03980930416133c57f83a515fa4a5c14080168127003c039808f010e17a42678add12b60e9456d89db15b101ce007808f010e11dc2f4809300e6259403783a512c625840598b7b0265))) (q (q (ReplayFast.packedGroup 6 0x760098017011e04a40198015802a33a2007c013002e000c04781290372058c019874d17123adc6748e71079a0f0c16482a50899000e001801d001e03840c0400f800600742898849001e0fec05e83f90ad605340e481bb08c20d8400885f91fad003e007818500050076096800f02e6000a007c0170026000c0478129001e0b2475980510019003e0098017011e04a428981bf001e319c10c81e90019000e0098017011e04a40018eb7003a06fc00b8013011e04a402d82c91d65016e0098017007a04a40478ce907860f342b88e0d006e050c283832517121d34258810d01920f546a387390e7e1bb47e780eb0f161cbc3de82a10d161a3474d84d30416147431f8ec30a220c7a00ec0cf0007005c047805b014206bc04d804f0ab2000c0ed81d302122b7c04f80710039000e00b808f0005026e00980a1005e076c0eb82c9002e023c6ac8e2b1e7e397c04d80370a4247247a1402f82ba0422003c02f000d02860098017011e028416480a51e7d028600982c9014202960e6812c8143005c04780799e8a0f3c684405b8026005c04781d9012a04a425882c9021a4c4479f8bb90f5e19dc39783cd07860f3c3de8f45054a06bc744403d802e023c00b801303d6004c157801300b6029400b805b0e8a00f43cc81af012201e405040a582521d32050c05b01421b5201ec69b0079028600980170d36051c0b2855f0aca207409587f303f605ba03cc0130eaa3f24094874d03720f5438d405b8026000405080a50252029c25c805b056a1ecc0d781b90da21e142048078814f005c00981290cae17cc0508001055e062429c80a7070a03d4009801702ca205434382af097e04a42f484ab0d36042c24e86e7007202a40d792110b3601d490181f90d9203dc17740a9802e1e7c3b5867522aa1be2053c8310cae17a404180a9100d029600982af00de05740ff40a1802e004c2d9812902de1fbc3d8816480f3004c00b82af0a321e3404891f680b70abc009402f802e1d141e78798802b005c92e8ebe8027005c00a820b00250056017805b0666432400b801500f217cc02d8333005e046c25c806f0cda367424d84b3014a1f9430b84a30bfe03e40908c2280f3016c199802f002a10fc03bc06f014d00be00b8077005e18dc009825100b60ccc41690fd0e5e3e7c38e86170906034a03bc02f04a2005c31b805b0666004c09280150cae17cc2dd85ff014212ac87e8687259d00be128802f0bfe02b405780d100260494076801521fa1cc47f9925501ba01e403b847b1f2d02be00b801500260494255805b066612c438180790852043487e86870e5e1ef41d485db011102b6009825122b611fc06a85b8805f016c22583328027016c00985e90321004e00b85e90b5a004c241865700f2061c0bc82b7083d004e00b80150b5a20e401780b508961b6c2dd85a10c6e17cc009817900f100be00b85ad1072005420f818f09561a1c05683210d46207c40d81690f8e00ba056c017095649048bc92550c960cbc31b83a7011e1a8c40f881b0f42056c05683d2802b016c05785e9032202e405880b7002a20e420f818f018a14c4069d24122f2495432588450019031600b84ab075612b4214863b0d0e39b435180d1102a19e43df40b98bd202bc2d685ff0e5a16d400b40b7802e195c24185e9015e02cc20f81870a6102ce10580168163005c1058660802b005c05880170bd202bc00a85fe8163082c2da872c815f17a400b80af1072082c41640af80b60f6c0c840ad87520222053c017011e007a049c10f00020cda02dc05b027a024c05385f30159028600b818f01f2082c2ff40938d6e024c01680a10b2212ea056c0ad002e024c02d813d0416107c0c58660815b02cc2d640a782ba028600b809300b604f435b80a700de00b40e280ad096a000419880a0814f02bc05380b10be602ce0ca872c8163024c35b802d038902be053805b027a16b2056c4b900023282053c0170126016c09e86b7041600b420f81c5031612d400086610be6061c050d24100f1024e02d813d219601e404985ad0cb6171c04ec01708f6023c1488133020a04c40368171100a202c406879d1f3e1c5c0b480c301fe0f141e780d10fc61a82049c017013a016c09e90cb00f2129c214808f0416024c2dc813100da013c0ae835b05ae07f41ab82b8813b016c25c813d219601e404e85ad014217cc33085c7026206aa050c06f002e05dc0bc80d10c6e202204ec0170002016c25c813d219601e410580930be601bc198815d1941016e2f486b7013a016c0168017041646e425f841f0a62061c32b405b813a1adc02d8657005a12fa02dc05b013a1adc0b5811480b716b402d80e706d5027600b90cb09e203d44c2807902161a240688429094e066404e85ad0e5a016c050916a813b005c86584f100f2129c21480f502161a240cc898501a2082c330805b00de05da049c0170b5a06343964079802e185c105853080b717cc24440178bd2005c03c805b01d101e600b8093013a0f6c03c4017802e0276056809d0d360abc057813d0036029c14781930d821de401187b124aa424405b40af813a04a435c40ad8bd202741578313016e1a6c09481c10d721004053828f0c761b04011874e813b17a4059809d015a039c0a080d6815b18dc31d9255016d02963ed84c50dcd012608b80e2807b144c0a6800c8047) (ReplayFast.packedGroup 6 0x6c01380e70166007407580cd0e621ccc13e8ff30fe61b74865900300e6021c0be80210a7213e428f854d0fae1cec0ab888a804f001400d857d0db6009c4c0811d1229009e04f811b0d1201544884025800a1b6c029809b1301001e00280070972000436d80230c82030485380530136260405282390049001e0028007036605d2003c0050036008c0e08117004e1aa434180030db6221c028800700a6026c14d898112de25dc25680b9085202bc2c781230f81009e00280270006429c252813f011a041a013c0050856126c03f80a30291008e0028023013e006c01382bd0f2e007c029809b052e00a4762859d1d3a000428a924f12ee088c1f94029800a026c029801b0db6260442f885b219625dc2c7811d0176027403c8089034a197432c87d2804f0014011802700521ab40d781b906ce091c37387b50c9212e425b81130222000c0f68339052a0e6412d852f04e900a600280290fc6429a014c0050046009c14a86db046e088c014802d89722612014c0050c6e006c096814f035207440e584ed001a19bc028827b00a6026c2c780e502822602013c023004e00140d7830904462022013c4950009008e002809f00360eb428a802324ee1b040128f0b0b0e00040d78108804b001400d86c1013e369c029809b053a0a6c86589771302245421480af024601b408e809d0e2a114c061808f0f81008e00283ad0152029428a90cb004218dc36e8249037a058416e821d0ad204e2010c91101d61cbc7cf89d901da01844f380f713a5007e04f801b0bd90076073813101520332007cec51cd638dc0e681d902f60162002c00500f601bc0078001003d003e00e800500de01ec010815d009e12e465080c5001d008600e800500de120c92781170242001403d815d009e12e407d401d800a01bc0e08001003a49cc007401d800a0574071400f8bd200e4059805c800b17a40128021003a009c0528061001e02e425680ad000a019c04f801b0cae0474091877b0e2a00fc02080c305360a7405b87c101a610a401c401d803a008603080b300e20014033809f032d00162f48025005a006c036804f0972000402580230042001432b860701f62cb46508c3b196a06bc0148063181a1424024402d8bd2027c03084890002009403680f9015203d43738be10e02307458c80230216034405e8887020a03fc01e829d01aa1c8a012c02f0166016a010c0050cae151c010809301be033a010c289004a0084233846d000a1bf432b80610bd20ce405540218512119c010800500c2069c093809f003617a4012812505c61b2c362800d094a0b6c022811700ad009600286fd024e03c41788025025e0d0c0224021800a195c25d809f00421b92014c03706d2070a002c0330052001404f801b010600b40de92768107195c0149345000a027c0308115025631aa019c65700524d140028033013e008c14a802d022a3aec769827d013e035c0748900805b052c0b081368053001404f801b005a0af40149277014e0b8c17481bc805300b4002801b013e17a415e829505d20b8c10f809b052e043c62e40058066052c0028029010608d428780ef005a136c14a40838296195c2b38083097203d42a582da805300140148657017e04360a5829507c2057c11a8152817f02fc2f4803301f6002c04d810e800b043400280bf006617a403080fb022a04ae0878195016601c2086c02d000b17a405f80330296001408684b901ea1b9c2a5812b04520b6c1de8124821b04340998109014e002a099c2e9037a0422095c0c105d206f45274005800a159a094c2a505461efc1ea87ed0e72457c0434107820e001c14c80508183372466980c91b8501862f9800280270304009405580aa004a02fc05f002500f601e80608097012c0094125807a0b64009412383c6004a08ec1d50025046e86e8012822b00f40ce410f807a11e200bc3c9002d043641d8016821333fc00b407f80fe005a083c821002d041622380128203180c00b40fb8a92005a07cc8a7002503de0c6801681db1c7400b40eb994e004a074c03d0c89038e3f2801681c31dc400940d7a4fe004a06ac993002d033694480128197384400b40c9879e005a048c091002d03161988016817b0f0c00b40b98756005a05bc3d1002d02c61e68016815f129c00b40ad807a215a054c28b0025029e1798012814b0a3c00940a18502004a04fc1290025026e1648012811f0f1400b40898246005a03cc11d002d01c601e8afc80bb00f4584405b807a2792029c2cb002501061808012807f0bfc0094039807a25d2017c03d1225009e01e897e801f00f44b6400b802e3d3468883cf1e81000e2f48013002e01dc1ad808f02520b7c0018849011202f48b781dd059e0b8a001c0770cae0d6c01c800b004e00f4009800b00ee0b7c32b835b0252000c029846b005e11a4363800f036e03dc4898983242a100a007c6c700ee02f4007802c807301dc1ad803f0072010402e403f80ee195c1ad8075004f0384083401d802600f4094898321ba25fa007c5252392033435940038026005c094808f0006003c0198015002e004c001800f011e007401983c1035a208401382c900a1009e0ec8017007e052c04781db02120ff4426846108da032c23e802703420a7c2bc401d802e004c0078003011e00740198849059201440ec81db07f5014600b80791e7d)) (q (ReplayFast.packedGroup 5 0x76c864800901a21d7406e8239025a004c00583f1014a02a42d789e712220d440ca89d28027006c00c80db00ea00ac0458068801f001400d80090002000c0e687d103a607640ed880902063dec13980d10eba037424d84b50486166c13e826100d2002c1c3808b0055002600280030002027c00d81510012037406c8221045208b406882070d6a0b847bd800b04da09ac13481af0732126c0ec800f03b60e1c1b28042801300140a883db000a432c0a8800300020bbc12b821703b607640e68809001a08ac32782330012029405489d913ce244421480af032a07f44e983a9261900267108f031e26354473f85071ae6482a001c0150012000c0098005101208ac0df4015800a0024001809f0026006c3cb80010db60bbc125825704d2432c93b8647014a02a407e801503e2007402681670e8e1cec00f8021036606fa010c09f003622ea00ec09f00360d5200ac2c5013e006c0fa80950572001a004c0050006027c0098015003600040d181df003a191c17784cd049649dc0f381e521960294054800d010a148c38f87470e76002445d801f8036027c3cb83d5003e4734945401f800a027c356822b019612e46ba4009800a006c04f927701521e5c75d8809006a08ac0184003813e004c00a801b0f2e0004162801f03460074177824b03be079c0f28647001a051400180211d3a3aec6a480c7064a00d40268009010233aa010c02d0009000e0a2809f0036000c74d8d471d6e031c0268325006a002404c809700be242a00fc09f00360af409d8829097205b200ac00502a2053c1b3821b0d5a04ea009c09f002605440a781191051004e00280d1013e006c000800b014202a4009822d08964a2c17782690452191c37e82f1008e059c3a3873b036a38346ba84b91c25004e002809f00360af4068800b04fa0004009829f003a0bbc86580dd05ba0afc0a4801f0042000c0e08b8b1ce2023408b84a50d560052010c005013e12e4259806b169e20a41d881a909bd007e002801d05de09f476280e1172a39cc11984b503ca077c0f380f3038d007600286db0842079c739400b800a0004162809f003600fc08287770efa01b47de87f301d6001c36d803a800f027c48a811b1221000604f801b0046000415e801f014e0a5c93b82211d3a172c25c8d8a8003027c00d8007003a0b047a48bc3178a00047a0800b1a22032405880bd035e06e40488e8d025238ba00ec005000e167428a802301a2027c00d80530136163c054806d01fe1c8c3938f9f0e2e030c8658977130202bc23d843b01920472003c00500361b6c003857d03720074012811d0b1d007600286ad0afa1b6c01180d1013e) (q (ReplayFast.packedGroup 3 0x115c3c8810100c10006002800100121b6c00181db001a073417782c5013e006c01f87771f7a03ac00580d1001e098c00382d1093a1b9c25b84b907c2013c03b859b04ca0434008807c800f01b4003400b80020b1404f803f0eee3ef4075800b020a01b4419400f800a432c03281b90dce12e400b4009800a000c000800905de076c0ec81cd03a602d41ed81b90022004a004c00505ba0024001800f0c9e005400c82410372125200cc005003600240008003039a1f4486482c5013e09f401f87771f7a03ac00c88530236217200cc00503b208cc37388490c9212d4172811f07c10056002800f0002000c0e981cd03b2) (ReplayFast.packedGroup 0 0x2f4800500121b6c8658001014a02a44ec89e71222065494c90b313a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29583 : (runProg 6 (evenMask 217) (s29583,get4 s29583 0) p29583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6627 := (m.poolC false [30, 63] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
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
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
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
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h29 h64 h70 h76 h78 h84 h87 h90 h112 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29583 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u8 Z1220 8),(R Z5467 u22 22),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2049,Z6741,Z2049,Z2049⟩,⟨Z2869,Z7408,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z195 1),(R Z4356 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u12 Z1419 12),(R Z5758 u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6843,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R Z3078 u64 64),Z7599,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5193 u22 22) u84 84),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5852,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R Z7003 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3337,Z7750,Z3337,Z3337⟩⟩,⟨⟨Z994,(R Z5311 u124 124),Z994,Z994⟩,⟨Z1864,Z6457,Z1864,Z1864⟩,⟨Z2746,(R Z7314 u16 16),Z2746,Z2746⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1336 90),(R Z5486 u22 22),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u112 Z2086 112),(R Z6774 u16 16),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨Z2889,(R Z7452 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u87 Z342 87),Z4558,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u29 Z1473 29),Z5777,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),(R Z6868 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3177,Z7646,Z3177,Z3177⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R Z5216 u22 22),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1677,Z5994,Z1677,Z1677⟩,⟨(R u49 Z2579 49),(R (R Z7030 u64 64) u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3432,Z7780,Z3432,Z3432⟩⟩,⟨⟨Z1015,(R (R Z5360 u84 84) u124 124),Z1015,Z1015⟩,⟨Z1886,Z6534,Z1886,Z1886⟩,⟨Z2778,(R Z7347 u16 16),Z2778,Z2778⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4216,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1354 90),Z5663,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R Z2202 u110 110),Z6796,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2970 u26 26),Z7496,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4588,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5803,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u112 (R (R Z2485 u110 110) u111 111) 112),(R Z6893 u70 70),(R u112 (R (R Z2485 u110 110) u111 111) 112),(R u112 (R (R Z2485 u110 110) u111 111) 112)⟩,⟨Z3237,Z7675,Z3237,Z3237⟩⟩,⟨⟨(R u112 (R u78 Z819 78) 112),Z5270,(R u112 (R u78 Z819 78) 112),(R u112 (R u78 Z819 78) 112)⟩,⟨Z1772,(R Z6094 u70 70),Z1772,Z1772⟩,⟨Z2645,Z7108,Z2645,Z2645⟩,⟨Z3495,(R Z7802 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z1143,(R Z5388 u84 84),Z1143,Z1143⟩,⟨Z1949,Z6618,Z1949,Z1949⟩,⟨Z2816,(R (R Z7369 u16 16) u64 64),Z2816,Z2816⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4252,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1392,Z5686,Z1392,Z1392⟩,⟨(R u107 Z2228 107),Z6820,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3011 43),Z7541,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4658,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u87 Z1606 87),(R Z5825 u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2512 113),(R Z6966 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u112 Z3300 112),Z7708,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨(R u90 Z927 90),(R Z5289 u124 124),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u107 Z1827 107),Z6386,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),Z7158,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3555,Z7834,Z3555,Z3555⟩⟩,⟨⟨(R u87 Z1186 87),(R Z5413 u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1990 u110 110),(R (R Z6715 u16 16) u70 70),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2841,(R Z7386 u16 16),Z2841,Z2841⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1231 87),(R Z5472 u22 22),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2055,Z6758,Z2055,Z2055⟩,⟨Z2873,(R Z7422 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z232 65),Z4474,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u12 Z1423 12),Z5762,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2299 45),(R Z6847 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7606,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5200 u84 84),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1661,(R Z5860 u124 124),Z1661,Z1661⟩,⟨(R u113 Z2549 113),(R Z7010 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3373,Z7756,Z3373,Z3373⟩⟩,⟨⟨Z998,(R (R Z5318 u22 22) u84 84),Z998,Z998⟩,⟨Z1870,Z6469,Z1870,Z1870⟩,⟨(R Z2757 u22 22),(R Z7330 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1341 90),(R (R Z5491 u22 22) u124 124),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6779,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2902 49),(R Z7460 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z348 u72 72),Z4568,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u29 Z1483 29),Z5785,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),Z6872,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3185,(R Z7651 u64 64),Z3185,Z3185⟩⟩,⟨⟨(R Z747 u16 16),(R Z5221 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6007,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7059 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3437,Z7784,Z3437,Z3437⟩⟩,⟨⟨(R u87 Z1072 87),(R Z5374 u84 84),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1890,Z6570,Z1890,Z1890⟩,⟨Z2782,(R Z7355 u16 16),Z2782,Z2782⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4224,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1359 90),Z5668,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u43 Z2213 43),Z6801,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2979 90),Z7507,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4606,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1575 29),(R Z5811 u124 124),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u49 Z2494 49),(R (R Z6900 u64 64) u70 70),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3244,Z7679,Z3244,Z3244⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5275,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1779,Z6134,Z1779,Z1779⟩,⟨Z2650,(R Z7117 u64 64),Z2650,Z2650⟩,⟨Z3501,(R Z7807 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R Z1147 u70 70),(R Z5393 u84 84),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1956,Z6634,Z1956,Z1956⟩,⟨(R u87 Z2820 87),(R Z7373 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3756⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z4280 u84 84),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1397,(R Z5695 u124 124),Z1397,Z1397⟩,⟨(R u107 Z2233 107),Z6824,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3041 107),Z7554,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4672,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u87 Z1616 87),Z5833,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2516 113),(R Z6976 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u112 Z3310 112),(R Z7726 u64 64),(R u112 Z3310 112),(R u112 Z3310 112)⟩⟩,⟨⟨(R Z958 u23 23),Z5294,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1840,Z6410,Z1840,Z1840⟩,⟨Z2705,(R Z7166 u64 64),Z2705,Z2705⟩,⟨Z3575,(R Z7842 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u87 Z1190 87),(R Z5417 u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z6722 u70 70),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2847,(R Z7392 u16 16),Z2847,Z2847⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1254,(R Z5477 u22 22),Z1254,Z1254⟩,⟨(R u8 Z2062 8),(R Z6765 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2880,Z7430,Z2880,Z2880⟩⟩,⟨⟨(R u8 Z251 8),Z4488,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u12 Z1433 12),Z5767,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 Z2309 45),Z6852,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3137 109),(R Z7617 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5205 u84 84) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1666,(R Z5870 u124 124),Z1666,Z1666⟩,⟨(R u113 Z2553 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3380,(R Z7765 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z1002,(R (R (R Z5324 u22 22) u84 84) u124 124),Z1002,Z1002⟩,⟨Z1877,Z6482,Z1877,Z1877⟩,⟨Z2764,(R Z7335 u16 16),Z2764,Z2764⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3934,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1345 90),(R (R Z5496 u22 22) u124 124),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6784,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2934 113),Z7474,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4576,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5789,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6877 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3208 u110 110),(R Z7659 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z772 u111 111),Z5251,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1742,(R Z6054 u70 70),Z1742,Z1742⟩,⟨(R u113 Z2614 113),(R Z7064 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3463,Z7789,Z3463,Z3463⟩⟩,⟨⟨Z1126,(R (R Z5379 u84 84) u124 124),Z1126,Z1126⟩,⟨(R u45 Z1904 45),Z6586,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2786,(R Z7360 u16 16),Z2786,Z2786⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4240,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1371,Z5676,Z1371,Z1371⟩,⟨(R u43 Z2218 43),(R Z6805 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u90 Z2991 90),Z7523,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z459,Z4620,Z459,Z459⟩,⟨Z1582,(R Z5815 u124 124),Z1582,Z1582⟩,⟨(R u49 Z2500 49),(R (R Z6923 u16 16) u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3260 u111 111),(R Z7686 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5279,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,(R (R Z6289 u16 16) u64 64),Z1784,Z1784⟩,⟨Z2666,(R Z7136 u64 64),Z2666,Z2666⟩,⟨Z3517,(R Z7817 u64 64),Z3517,Z3517⟩⟩,⟨⟨(R u87 Z1178 87),(R Z5399 u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1963,Z6654,Z1963,Z1963⟩,⟨Z2827,(R Z7377 u16 16),Z2827,Z2827⟩,Z3773⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4300 u84 84),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1407,Z5704,Z1407,Z1407⟩,⟨(R u107 Z2240 107),Z6833,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3047 u124 124),Z7572,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u107 Z554 107),Z4692,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1625,Z5837,Z1625,Z1625⟩,⟨(R u113 Z2520 113),(R (R Z6991 u64 64) u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3320,Z7737,Z3320,Z3320⟩⟩,⟨⟨(R u87 Z979 87),Z5299,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1850,Z6426,Z1850,Z1850⟩,⟨(R u113 Z2714 113),Z7261,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3601,(R Z7847 u64 64),Z3601,Z3601⟩⟩,⟨⟨(R u87 Z1194 87),(R Z5448 u22 22),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2021,(R (R Z6730 u64 64) u70 70),Z2021,Z2021⟩,⟨Z2856,Z7398,Z2856,Z2856⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1296,(R Z5481 u22 22),Z1296,Z1296⟩,⟨Z2078,(R Z6770 u16 16),Z2078,Z2078⟩,⟨Z2884,Z7447,Z2884,Z2884⟩⟩,⟨⟨(R u8 Z304 8),Z4508,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u29 Z1468 29),Z5772,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6861,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3153 u93 93),(R Z7626 u64 64),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u78 Z709 78),(R Z5212 u22 22),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1671,(R Z5967 u16 16),Z1671,Z1671⟩,⟨(R u113 Z2557 113),(R Z7024 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3399,Z7772,Z3399,Z3399⟩⟩,⟨⟨Z1006,(R Z5354 u84 84),Z1006,Z1006⟩,⟨Z1882,Z6498,Z1882,Z1882⟩,⟨Z2773,(R Z7339 u16 16),Z2773,Z2773⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4196 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1349 90),(R Z5505 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2176,Z6790,Z2176,Z2176⟩,⟨Z2949,Z7480,Z2949,Z2949⟩⟩,⟨⟨(R u8 Z366 8),Z4584,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u78 Z1559 78),Z5795,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u112 Z2481 112),(R Z6888 u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R Z3232 u64 64),Z7668,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z776 u111 111),Z5256,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1756,(R Z6074 u70 70),Z1756,Z1756⟩,⟨Z2628,Z7087,Z2628,Z2628⟩,⟨Z3488,(R Z7793 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z1134,(R Z5383 u84 84),Z1134,Z1134⟩,⟨(R u109 Z1930 109),Z6605,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2795,(R Z7365 u16 16),Z2795,Z2795⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4248,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1388,Z5681,Z1388,Z1388⟩,⟨(R u43 Z2223 43),Z6813,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3002 43),Z7528,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4640 u124 124),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1591,(R Z5820 u124 124),Z1591,Z1591⟩,⟨(R u113 Z2508 113),(R (R Z6945 u64 64) u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3292,Z7694,Z3292,Z3292⟩⟩,⟨⟨(R Z906 u22 22),Z5284,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1807,Z6350,Z1807,Z1807⟩,⟨(R (R Z2678 u84 84) u124 124),Z7146,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3524,(R Z7826 u64 64),Z3524,Z3524⟩⟩,⟨⟨(R u87 Z1182 87),(R (R Z5405 u84 84) u124 124),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1967,Z6682,Z1967,Z1967⟩,⟨(R u87 Z2832 87),(R (R Z7382 u16 16) u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4324 u22 22),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1411,Z5753,Z1411,Z1411⟩,⟨(R u43 Z2245 43),Z6839,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3074 u64 64),Z7591,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z559 u76 76),Z4720,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1636,(R Z5847 u124 124),Z1636,Z1636⟩,⟨(R u49 Z2524 49),(R Z6995 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,Z7744,Z3326,Z3326⟩⟩,⟨⟨Z990,(R Z5307 u124 124),Z990,Z990⟩,⟨Z1859,Z6442,Z1859,Z1859⟩,⟨(R u113 Z2726 113),(R Z7301 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3615⟩,⟨⟨(R u87 Z1200 87),(R Z5453 u22 22),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2044 u111 111),Z6736,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R Z2865 u64 64),Z7403,(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u8 Z1221 8),(R Z5469 u22 22),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2050,Z6742,Z2050,Z2050⟩,⟨Z2870,(R Z7410 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4357 u22 22) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1420,Z5759,Z1420,Z1420⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6844,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3105,Z7600,Z3105,Z3105⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5196 u84 84),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1657,(R Z5857 u124 124),Z1657,Z1657⟩,⟨(R u49 Z2530 49),(R Z7004 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3339,(R Z7753 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z995,Z5312,Z995,Z995⟩,⟨Z1866,Z6458,Z1866,Z1866⟩,⟨Z2748,(R Z7315 u16 16),Z2748,Z2748⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1337 90),(R Z5487 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u112 Z2089 112),(R Z6775 u16 16),(R u112 Z2089 112),(R u112 Z2089 112)⟩,⟨Z2890,Z7455,Z2890,Z2890⟩⟩,⟨⟨(R u87 Z343 87),Z4560,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u29 Z1474 29),Z5778,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2327 109),Z6869,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3179 u64 64),Z7647,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u110 110),(R Z5218 u22 22),(R (R u78 (R Z723 u70 70) 78) u110 110),(R (R u78 (R Z723 u70 70) 78) u110 110)⟩,⟨Z1678,Z6002,Z1678,Z1678⟩,⟨(R u49 Z2588 49),(R Z7053 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3433,(R Z7781 u64 64),Z3433,Z3433⟩⟩,⟨⟨Z1042,(R Z5361 u84 84),Z1042,Z1042⟩,⟨Z1887,Z6542,Z1887,Z1887⟩,⟨Z2779,(R Z7351 u16 16),Z2779,Z2779⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4218,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1355 90),Z5664,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R Z2203 u110 110),Z6797,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z2971 u26 26),(R Z7500 u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4592,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u78 Z1565 78),(R Z5804 u124 124),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u112 (R Z2486 u111 111) 112),(R Z6895 u70 70),(R u112 (R Z2486 u111 111) 112),(R u112 (R Z2486 u111 111) 112)⟩,⟨Z3239,Z7676,Z3239,Z3239⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5271,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1773,(R (R Z6098 u64 64) u70 70),Z1773,Z1773⟩,⟨Z2646,Z7109,Z2646,Z2646⟩,⟨Z3496,Z7803,Z3496,Z3496⟩⟩,⟨⟨(R Z1144 u70 70),(R Z5389 u84 84),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1950,(R Z6625 u64 64),Z1950,Z1950⟩,⟨(R u87 Z2817 87),(R Z7370 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4268 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1393,(R Z5690 u124 124),Z1393,Z1393⟩,⟨(R u107 Z2229 107),Z6821,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3016 43),(R Z7545 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u90 Z505 90),Z4660,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u87 Z1607 87),Z5826,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2513 113),(R Z6972 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u112 Z3304 112),(R Z7711 u64 64),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R Z932 u84 84),Z5290,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1828 107),Z6394,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2688 49),Z7159,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3557,(R Z7836 u64 64),Z3557,Z3557⟩⟩,⟨⟨(R u87 Z1187 87),(R Z5414 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z6718 u70 70),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2843,(R Z7388 u16 16),Z2843,Z2843⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1236 87),(R Z5473 u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u8 Z2056 8),Z6759,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2875,Z7424,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z233 65),Z4476,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u12 Z1430 12),Z5764,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2306 45),Z6848,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7608,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z618,(R Z5201 u84 84),Z618,Z618⟩,⟨Z1662,(R Z5861 u124 124),Z1662,Z1662⟩,⟨(R u113 Z2550 113),(R Z7011 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3375,(R Z7758 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z999,(R (R Z5319 u22 22) u84 84),Z999,Z999⟩,⟨Z1874,Z6470,Z1874,Z1874⟩,⟨(R Z2759 u22 22),(R Z7332 u16 16),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1342 90),(R Z5492 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6780,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2921 113),Z7462,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4573,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1490 29),(R Z5786 u124 124),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u45 Z2337 45),(R Z6873 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3186,Z7653,Z3186,Z3186⟩⟩,⟨⟨(R Z748 u16 16),Z5248,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6022,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7060 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3439,(R Z7786 u64 64),Z3439,Z3439⟩⟩,⟨⟨(R Z1093 u93 93),(R Z5375 u84 84),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u45 Z1892 45),Z6574,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2783,(R Z7356 u16 16),Z2783,Z2783⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4228,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1360,(R Z5669 u124 124),Z1360,Z1360⟩,⟨(R u43 Z2214 43),Z6802,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u90 Z2982 90),(R Z7511 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u65 Z440 65),Z4608,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1576 29),Z5812,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u49 Z2495 49),(R (R Z6917 u16 16) u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3246,(R Z7681 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5276,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1780,Z6182,Z1780,Z1780⟩,⟨Z2651,Z7122,Z2651,Z2651⟩,⟨Z3505,(R Z7811 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u87 Z1175 87),(R (R Z5394 u84 84) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1959,Z6638,Z1959,Z1959⟩,⟨Z2821,(R Z7374 u16 16),Z2821,Z2821⟩,Z3763⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4288 u84 84),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1398,Z5697,Z1398,Z1398⟩,⟨(R u107 Z2234 107),(R Z6828 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3042 107),(R Z7556 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z525 43),Z4680,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1617,Z5834,Z1617,Z1617⟩,⟨(R u113 Z2517 113),(R (R Z6981 u64 64) u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3312 u124 124),(R Z7729 u64 64),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R Z959 u23 23),(R Z5295 u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1843,Z6414,Z1843,Z1843⟩,⟨(R u113 Z2708 113),(R Z7176 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3591,Z7843,Z3591,Z3591⟩⟩,⟨⟨(R u87 Z1191 87),(R Z5445 u22 22),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2017,(R Z6723 u70 70),Z2017,Z2017⟩,⟨Z2850,(R Z7393 u16 16),Z2850,Z2850⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1278 u26 26),(R (R Z5478 u22 22) u124 124),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2065 8),(R Z6766 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2881,(R Z7433 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4498,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1440 90),Z5768,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2310 45),(R Z6855 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3139 109),Z7618,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5206 u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1668,Z5871,Z1668,Z1668⟩,⟨(R u113 Z2554 113),(R Z7016 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3392,(R Z7767 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z1003,(R (R Z5325 u22 22) u84 84),Z1003,Z1003⟩,⟨Z1878,Z6486,Z1878,Z1878⟩,⟨Z2769,(R Z7336 u16 16),Z2769,Z2769⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4190 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1346 90),(R Z5498 u22 22),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2155,Z6785,Z2155,Z2155⟩,⟨(R u113 Z2937 113),Z7475,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4578 u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u90 Z1556 90),Z5790,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u112 Z2478 112),(R Z6880 u64 64),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨(R Z3209 u110 110),Z7661,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z773 u111 111),Z5252,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1746,(R Z6058 u70 70),Z1746,Z1746⟩,⟨(R u113 Z2616 113),(R Z7065 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3464,(R Z7790 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z1128,(R Z5380 u84 84),Z1128,Z1128⟩,⟨(R u109 Z1918 109),Z6590,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2787,(R (R Z7361 u16 16) u64 64),Z2787,Z2787⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4242 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1383,(R Z5677 u124 124),Z1383,Z1383⟩,⟨(R u43 Z2220 43),Z6808,(R u43 Z2220 43),(R u43 Z2220 43)⟩,⟨(R u90 Z2992 90),Z7525,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u12 Z463 12),Z4624,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u29 Z1584 29),Z5816,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u49 Z2505 49),(R (R Z6924 u16 16) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3261 u111 111),(R Z7687 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z883,Z5281,Z883,Z883⟩,⟨(R u43 Z1789 43),(R (R Z6291 u16 16) u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2675 u124 124),Z7139,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3519,Z7818,Z3519,Z3519⟩⟩,⟨⟨(R u87 Z1179 87),(R (R Z5400 u84 84) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1964,Z6658,Z1964,Z1964⟩,⟨(R u87 Z2828 87),(R Z7378 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3774⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4304 u84 84) u124 124),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1408,(R Z5705 u124 124),Z1408,Z1408⟩,⟨(R (R u107 Z2241 107) u111 111),Z6834,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3061,(R Z7577 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u107 Z556 107),(R Z4710 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1626,(R Z5840 u124 124),Z1626,Z1626⟩,⟨(R u113 Z2521 113),(R Z6992 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3322,(R Z7740 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u87 Z980 87),(R Z5300 u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1853,Z6430,Z1853,Z1853⟩,⟨(R u113 Z2718 113),(R Z7277 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3602,(R Z7848 u64 64),Z3602,Z3602⟩⟩,⟨⟨(R u87 Z1196 87),(R Z5450 u22 22),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2022,(R Z6732 u16 16),Z2022,Z2022⟩,⟨Z2859,Z7399,Z2859,Z2859⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1306 u93 93),(R Z5482 u22 22),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u112 Z2080 112),(R Z6771 u16 16),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2885,Z7448,Z2885,Z2885⟩⟩,⟨⟨(R u8 Z305 8),Z4512,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u29 Z1469 29),Z5773,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),(R Z6862 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3158,Z7637,Z3158,Z3158⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),(R Z5213 u22 22),(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨Z1672,Z5978,Z1672,Z1672⟩,⟨(R u113 Z2558 113),(R Z7027 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3412,(R Z7775 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z1007,(R Z5355 u84 84),Z1007,Z1007⟩,⟨Z1883,Z6506,Z1883,Z1883⟩,⟨Z2774,(R Z7340 u16 16),Z2774,Z2774⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4206,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1350 90),(R (R Z5506 u22 22) u124 124),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2177,(R Z6792 u64 64),Z2177,Z2177⟩,⟨Z2958,(R Z7482 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u8 Z369 8),Z4585,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u78 Z1561 78),Z5798,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R Z6889 u70 70),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,⟨(R Z3234 u64 64),(R Z7672 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z806 78),Z5257,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1768,(R Z6078 u70 70),Z1768,Z1768⟩,⟨Z2633,Z7089,Z2633,Z2633⟩,⟨Z3489,(R Z7795 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z1136,(R Z5384 u84 84),Z1136,Z1136⟩,⟨(R u109 Z1931 109),Z6606,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2810 u23 23),(R Z7366 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4249,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1389,Z5683,Z1389,Z1389⟩,⟨(R u43 Z2224 43),(R Z6817 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3005 43),Z7534,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u78 Z492 78),Z4644,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u87 Z1603 87),Z5821,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2509 113),(R Z6953 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u112 Z3293 112),Z7701,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R Z907 u26 26),Z5285,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1815 107),Z6366,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7147,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3545,(R Z7829 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R u87 Z1183 87),(R Z5406 u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1969,Z6690,Z1969,Z1969⟩,⟨(R u87 Z2833 87),(R Z7383 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3806⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4334 u22 22),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1412,Z5754,Z1412,Z1412⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6840,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R Z3075 u64 64),Z7593,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4724 u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5848,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6996 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3328,Z7745,Z3328,Z3328⟩⟩,⟨⟨Z991,Z5308,Z991,Z991⟩,⟨Z1861,(R Z6446 u64 64),Z1861,Z1861⟩,⟨Z2731,(R Z7302 u16 16),Z2731,Z2731⟩,Z3616⟩,⟨⟨Z1201,(R Z5464 u22 22),Z1201,Z1201⟩,⟨(R Z2046 u111 111),Z6738,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2866 u64 64),Z7405,(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3859,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5470 u22 22) u124 124),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2052,(R Z6747 u64 64),Z2052,Z2052⟩,⟨Z2871,Z7417,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4359 u22 22) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u12 Z1421 12),Z5760,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u107 Z2270 107),Z6845,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3108 45),Z7601,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u12 Z589 12),(R Z5198 u84 84),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1658,Z5858,Z1658,Z1658⟩,⟨(R u49 Z2531 49),(R Z7005 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3341,Z7754,Z3341,Z3341⟩⟩,⟨⟨Z996,(R (R Z5315 u22 22) u84 84),Z996,Z996⟩,⟨Z1867,Z6459,Z1867,Z1867⟩,⟨Z2751,(R Z7320 u16 16),Z2751,Z2751⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1338 90),(R Z5488 u22 22),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u112 Z2092 112),(R Z6776 u16 16),(R u112 Z2092 112),(R u112 Z2092 112)⟩,⟨Z2891,Z7456,Z2891,Z2891⟩⟩,⟨⟨(R u87 Z345 87),Z4562,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u29 Z1475 29),(R Z5783 u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6870,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R Z3181 u64 64),Z7648,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z724,(R (R Z5219 u22 22) u124 124),Z724,Z724⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6005,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2602 113),(R Z7056 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3434,Z7782,Z3434,Z3434⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z5362 u84 84),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1888,Z6554,Z1888,Z1888⟩,⟨Z2780,(R Z7353 u16 16),Z2780,Z2780⟩,Z3682⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4220,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u90 Z1356 90),Z5665,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R Z2204 u110 110),Z6798,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z2972 u26 26),Z7502,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z406,Z4596,Z406,Z406⟩,⟨Z1572,Z5805,Z1572,Z1572⟩,⟨(R u49 Z2490 49),(R Z6896 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3241,(R Z7677 u64 64),Z3241,Z3241⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5273,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1774,Z6118,Z1774,Z1774⟩,⟨Z2647,Z7110,Z2647,Z2647⟩,⟨Z3498,Z7804,Z3498,Z3498⟩⟩,⟨⟨(R Z1145 u70 70),(R Z5390 u84 84),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1953,(R Z6627 u64 64),Z1953,Z1953⟩,⟨Z2818,(R Z7371 u16 16),Z2818,Z2818⟩,Z3737⟩⟩,⟨⟨⟨Z139,(R Z4274 u84 84),Z139,Z139⟩,⟨Z1394,Z5692,Z1394,Z1394⟩,⟨(R u107 Z2230 107),Z6822,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3018 43),Z7552,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z512,(R Z4664 u124 124),Z512,Z512⟩,⟨Z1608,Z5827,Z1608,Z1608⟩,⟨(R u113 Z2514 113),(R Z6973 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3305,Z7718,Z3305,Z3305⟩⟩,⟨⟨Z936,Z5291,Z936,Z936⟩,⟨(R u107 Z1830 107),Z6402,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2694 49),Z7160,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3560,Z7837,Z3560,Z3560⟩⟩,⟨⟨(R u87 Z1188 87),(R (R Z5415 u84 84) u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z6719 u70 70),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2844,(R Z7389 u16 16),Z2844,Z2844⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1242,(R Z5474 u22 22),Z1242,Z1242⟩,⟨(R u8 Z2059 8),(R Z6763 u64 64),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2877,Z7428,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z239 65),Z4480,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1431,(R Z5765 u124 124),Z1431,Z1431⟩,⟨(R u45 Z2307 45),Z6850,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7611 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5202 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1664,Z5862,Z1664,Z1664⟩,⟨(R u113 Z2551 113),(R Z7012 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3376,(R Z7762 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z1000,(R (R Z5321 u22 22) u84 84),Z1000,Z1000⟩,⟨Z1875,Z6474,Z1875,Z1875⟩,⟨(R Z2760 u22 22),(R Z7333 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1343 90),(R Z5493 u22 22),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6781,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2928 113),Z7463,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4574,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1519,(R Z5787 u124 124),Z1519,Z1519⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6875,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3195,Z7654,Z3195,Z3195⟩⟩,⟨⟨(R Z749 u16 16),Z5249,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2612 113),(R Z7062 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3460,Z7787,Z3460,Z3460⟩⟩,⟨⟨Z1122,(R Z5376 u84 84),Z1122,Z1122⟩,⟨(R u45 Z1898 45),Z6578,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2784,(R Z7357 u16 16),Z2784,Z2784⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4232,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1362,Z5670,Z1362,Z1362⟩,⟨(R u43 Z2216 43),Z6803,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2989,(R Z7521 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z446 65),(R Z4612 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1578,Z5813,Z1578,Z1578⟩,⟨(R u49 Z2496 49),(R (R Z6920 u16 16) u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3255,Z7682,Z3255,Z3255⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5277,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1781,(R Z6242 u16 16),Z1781,Z1781⟩,⟨Z2652,Z7128,Z2652,Z2652⟩,⟨Z3512,(R Z7814 u64 64),Z3512,Z3512⟩⟩,⟨⟨(R u87 Z1176 87),(R Z5395 u84 84),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1961,Z6646,Z1961,Z1961⟩,⟨(R u87 Z2822 87),(R Z7375 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3765⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z4297 u84 84),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1399,(R Z5702 u124 124),Z1399,Z1399⟩,⟨(R u107 Z2238 107),Z6829,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3044 107),Z7558,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4684 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1618 87),(R Z5835 u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2518 113),(R Z6986 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3317,(R Z7731 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z960,Z5296,Z960,Z960⟩,⟨Z1847,Z6418,Z1847,Z1847⟩,⟨(R u113 Z2712 113),Z7232,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3598,(R Z7845 u64 64),Z3598,Z3598⟩⟩,⟨⟨(R u87 Z1192 87),(R Z5446 u22 22),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2018,(R Z6725 u70 70),Z2018,Z2018⟩,⟨Z2852,(R Z7395 u16 16),Z2852,Z2852⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1283 90),(R Z5479 u22 22),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u8 Z2068 8),(R Z6767 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2882,(R Z7443 u64 64),Z2882,Z2882⟩⟩,⟨⟨Z300,Z4500,Z300,Z300⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5770,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2311 45),Z6857,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3143 109),Z7619,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z657 109),(R Z5207 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1669,(R Z5872 u124 124),Z1669,Z1669⟩,⟨(R u113 Z2555 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3394,(R Z7768 u64 64),Z3394,Z3394⟩⟩,⟨⟨Z1004,(R (R Z5326 u22 22) u84 84),Z1004,Z1004⟩,⟨Z1879,(R Z6490 u64 64),Z1879,Z1879⟩,⟨Z2770,(R Z7337 u16 16),Z2770,Z2770⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4192 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1347 90),(R (R Z5503 u22 22) u124 124),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2174,Z6787,Z2174,Z2174⟩,⟨Z2942,Z7476,Z2942,Z2942⟩⟩,⟨⟨(R u8 Z363 8),(R Z4580 u124 124),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5793 u124 124),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u112 Z2479 112),(R Z6883 u64 64),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨(R Z3210 u110 110),(R Z7666 u64 64),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R Z774 u111 111),Z5254,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1754,(R Z6062 u70 70),Z1754,Z1754⟩,⟨(R u113 Z2617 113),Z7076,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3465,Z7791,Z3465,Z3465⟩⟩,⟨⟨Z1130,(R Z5381 u84 84),Z1130,Z1130⟩,⟨(R u109 Z1924 109),Z6594,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2789,(R Z7362 u16 16),Z2789,Z2789⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4244 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1385,Z5678,Z1385,Z1385⟩,⟨(R u43 Z2221 43),Z6809,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2993 u124 124),Z7526,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z474 12),Z4634,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u29 Z1585 29),Z5817,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2506 113),(R (R Z6926 u16 16) u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3262 u111 111),Z7691,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z5282 u124 124),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u43 Z1792 43),Z6298,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7141,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3521,(R Z7822 u64 64),Z3521,Z3521⟩⟩,⟨⟨(R u87 Z1180 87),(R Z5401 u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1965,Z6674,Z1965,Z1965⟩,⟨Z2830,(R Z7379 u16 16),Z2830,Z2830⟩,Z3793⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4306 u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1409,(R Z5706 u124 124),Z1409,Z1409⟩,⟨Z2242,Z6837,Z2242,Z2242⟩,⟨Z3067,Z7584,Z3067,Z3067⟩⟩,⟨⟨(R u107 Z557 107),(R Z4712 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1627,Z5841,Z1627,Z1627⟩,⟨Z2522,(R Z6993 u70 70),Z2522,Z2522⟩,⟨Z3324,Z7742,Z3324,Z3324⟩⟩,⟨⟨(R u87 Z981 87),Z5301,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1856,Z6434,Z1856,Z1856⟩,⟨(R u113 Z2719 113),(R Z7295 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3613,(R Z7850 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u87 Z1197 87),(R (R Z5451 u22 22) u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2038,Z6733,Z2038,Z2038⟩,⟨(R Z2861 u64 64),Z7401,(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1334 90),(R Z5484 u22 22),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2081,(R Z6772 u16 16),Z2081,Z2081⟩,⟨Z2886,Z7449,Z2886,Z2886⟩⟩,⟨⟨(R u8 Z309 8),Z4554,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u29 Z1470 29),Z5775,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z6863,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3165,(R Z7642 u64 64),Z3165,Z3165⟩⟩,⟨⟨(R (R u78 Z720 78) u110 110),(R Z5214 u22 22),(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1674,Z5982,Z1674,Z1674⟩,⟨Z2575,(R Z7028 u70 70),Z2575,Z2575⟩,⟨Z3417,Z7776,Z3417,Z3417⟩⟩,⟨⟨Z1008,(R Z5357 u84 84),Z1008,Z1008⟩,⟨Z1884,Z6518,Z1884,Z1884⟩,⟨Z2775,(R Z7341 u16 16),Z2775,Z2775⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4208,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1351 90),(R (R Z5507 u22 22) u124 124),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2178,Z6793,Z2178,Z2178⟩,⟨Z2960,Z7483,Z2960,Z2960⟩⟩,⟨⟨(R u8 Z372 8),Z4586,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5799 u124 124),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),(R Z6891 u70 70),(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩,⟨(R Z3235 u64 64),Z7673,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z807 78) 112),Z5268,(R u112 (R u78 Z807 78) 112),(R u112 (R u78 Z807 78) 112)⟩,⟨Z1769,(R Z6082 u70 70),Z1769,Z1769⟩,⟨Z2634,Z7101,Z2634,Z2634⟩,⟨Z3491,(R Z7796 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z1139,(R Z5386 u84 84),Z1139,Z1139⟩,⟨Z1939,Z6610,Z1939,Z1939⟩,⟨(R Z2813 u23 23),(R Z7367 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4250,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1390,(R Z5684 u124 124),Z1390,Z1390⟩,⟨(R u43 Z2225 43),Z6818,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3007 43),Z7535,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4648,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1604,Z5822,Z1604,Z1604⟩,⟨(R u113 Z2510 113),(R Z6954 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3294,(R Z7704 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z5286,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u107 Z1818 107),Z6374,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7151 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3546,(R Z7832 u64 64),Z3546,Z3546⟩⟩,⟨⟨(R u87 Z1184 87),(R Z5407 u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1975,(R Z6698 u64 64),Z1975,Z1975⟩,⟨Z2834,(R Z7384 u16 16),Z2834,Z2834⟩,Z3810⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4336 u22 22),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1413,Z5755,Z1413,Z1413⟩,⟨(R u43 Z2250 43),Z6841,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3076,Z7594,Z3076,Z3076⟩⟩,⟨⟨(R u12 Z579 12),(R Z4728 u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5850 u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R Z6997 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3331,(R Z7747 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z992,Z5309,Z992,Z992⟩,⟨Z1862,Z6450,Z1862,Z1862⟩,⟨Z2734,(R Z7303 u16 16),Z2734,Z2734⟩,Z3617⟩,⟨⟨(R u8 Z1218 8),(R Z5465 u22 22),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2047 u111 111),Z6739,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2867,Z7406,Z2867,Z2867⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1229 87),(R Z5471 u22 22),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u8 Z2053 8),Z6754,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2872,Z7418,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z231 65),(R Z4368 u22 22),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1422,Z5761,Z1422,Z1422⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6846,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7604 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5199 u84 84),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1660,Z5859,Z1660,Z1660⟩,⟨(R u49 Z2532 49),(R (R Z7008 u64 64) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3372,Z7755,Z3372,Z3372⟩⟩,⟨⟨Z997,(R (R Z5317 u22 22) u84 84),Z997,Z997⟩,⟨Z1869,Z6466,Z1869,Z1869⟩,⟨(R Z2756 u22 22),(R Z7326 u16 16),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3635⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨(R u90 Z1340 90),(R Z5490 u22 22),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2098 u72 72),(R (R Z6778 u16 16) u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2892,Z7457,Z2892,Z2892⟩⟩,⟨⟨(R u87 Z346 87),Z4564,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u29 Z1477 29),Z5784,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z6871,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3182 u64 64),Z7649,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z5220 u22 22),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6006,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2603 113),(R Z7058 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3436,Z7783,Z3436,Z3436⟩⟩,⟨⟨(R u87 Z1071 87),(R Z5373 u84 84),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1889,Z6562,Z1889,Z1889⟩,⟨Z2781,(R Z7354 u16 16),Z2781,Z2781⟩,Z3683⟩⟩,⟨⟨⟨Z88,Z4222,Z88,Z88⟩,⟨(R u90 Z1358 90),Z5666,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R Z2206 u110 110),Z6800,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2978,Z7506,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z414 1),Z4600,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1573 29),Z5806,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u49 Z2491 49),(R Z6898 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3242,Z7678,Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5274 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1778,Z6126,Z1778,Z1778⟩,⟨Z2648,Z7112,Z2648,Z2648⟩,⟨Z3500,Z7805,Z3500,Z3500⟩⟩,⟨⟨(R Z1146 u70 70),(R Z5391 u84 84),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1955,Z6630,Z1955,Z1955⟩,⟨Z2819,(R Z7372 u16 16),Z2819,Z2819⟩,Z3741⟩⟩,⟨⟨⟨Z141,(R Z4276 u84 84),Z141,Z141⟩,⟨Z1395,Z5694,Z1395,Z1395⟩,⟨(R u107 Z2232 107),Z6823,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3037 107),Z7553,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4668,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u87 Z1615 87),(R Z5832 u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2515 113),(R Z6974 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u112 Z3306 112),(R Z7722 u64 64),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨(R Z957 u23 23),Z5292,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1837,Z6406,Z1837,Z1837⟩,⟨(R u49 Z2700 49),(R Z7162 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3574,(R Z7841 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u87 Z1189 87),(R (R Z5416 u84 84) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z6721 u70 70),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2846,(R (R Z7391 u16 16) u64 64),Z2846,Z2846⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5475 u22 22),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2061,(R Z6764 u16 16),Z2061,Z2061⟩,⟨Z2879,Z7429,Z2879,Z2879⟩⟩,⟨⟨(R Z244 u70 70),Z4484,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u12 Z1432 12),Z5766,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2308 45),Z6851,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3134 109),Z7612,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5204 u84 84),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1665,(R Z5869 u124 124),Z1665,Z1665⟩,⟨(R u113 Z2552 113),(R Z7013 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3378,Z7763,Z3378,Z3378⟩⟩,⟨⟨Z1001,(R (R Z5323 u22 22) u84 84),Z1001,Z1001⟩,⟨Z1876,Z6478,Z1876,Z1876⟩,⟨Z2762,(R Z7334 u16 16),Z2762,Z2762⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1344 90),(R Z5495 u22 22),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6783,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2930 113),(R Z7467 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4575,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u29 Z1523 29),Z5788,(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6876,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3207 u110 110),Z7656,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z750,Z5250,Z750,Z750⟩,⟨Z1731,(R Z6050 u70 70),Z1731,Z1731⟩,⟨(R u113 Z2613 113),(R Z7063 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3462,Z7788,Z3462,Z3462⟩⟩,⟨⟨Z1125,(R Z5378 u84 84),Z1125,Z1125⟩,⟨(R u45 Z1899 45),Z6582,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2785,(R Z7359 u16 16),Z2785,Z2785⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4238,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1365,Z5671,Z1365,Z1365⟩,⟨(R u43 Z2217 43),Z6804,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u90 Z2990 90),Z7522,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z455,Z4616,Z455,Z455⟩,⟨Z1579,(R Z5814 u124 124),Z1579,Z1579⟩,⟨(R u49 Z2499 49),(R (R Z6922 u16 16) u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3258 u111 111),(R Z7684 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5278,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1782,(R Z6246 u16 16),Z1782,Z1782⟩,⟨Z2660,Z7131,Z2660,Z2660⟩,⟨Z3515,(R Z7816 u64 64),Z3515,Z3515⟩⟩,⟨⟨(R u87 Z1177 87),(R Z5396 u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1962,(R Z6650 u64 64),Z1962,Z1962⟩,⟨(R u87 Z2823 87),(R (R Z7376 u16 16) u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3767⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4299 u84 84),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1401,Z5703,Z1401,Z1401⟩,⟨(R u107 Z2239 107),Z6830,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3045 107),(R Z7560 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4688,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1621 u93 93),(R Z5836 u124 124),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2519 113),(R Z6987 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3318,Z7735,Z3318,Z3318⟩⟩,⟨⟨(R Z962 u23 23),Z5297,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1849,Z6422,Z1849,Z1849⟩,⟨(R u113 Z2713 113),(R Z7237 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3599,Z7846,Z3599,Z3599⟩⟩,⟨⟨(R u87 Z1193 87),(R Z5447 u22 22),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2020,(R Z6728 u70 70),Z2020,Z2020⟩,⟨Z2853,(R (R Z7397 u16 16) u64 64),Z2853,Z2853⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1284 90),(R Z5480 u22 22),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u112 Z2077 112),(R Z6769 u16 16),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨Z2883,Z7444,Z2883,Z2883⟩⟩,⟨⟨(R u8 Z302 8),(R Z4504 u124 124),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u29 Z1467 29),(R Z5771 u124 124),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u45 Z2312 45),Z6858,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3145 109),(R Z7622 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u78 Z698 78),(R Z5210 u22 22),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1670,(R Z5954 u70 70),Z1670,Z1670⟩,⟨(R u113 Z2556 113),(R Z7022 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3395,Z7770,Z3395,Z3395⟩⟩,⟨⟨Z1005,(R Z5353 u84 84),Z1005,Z1005⟩,⟨Z1880,Z6494,Z1880,Z1880⟩,⟨Z2771,(R Z7338 u16 16),Z2771,Z2771⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4194 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1348 90),(R Z5504 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2175,Z6788,Z2175,Z2175⟩,⟨Z2946,(R Z7478 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z365 8),Z4582,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1558 90),Z5794,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u112 Z2480 112),(R (R Z6885 u16 16) u70 70),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3211,Z7667,Z3211,Z3211⟩⟩,⟨⟨(R Z775 u111 111),(R Z5255 u124 124),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1755,(R Z6066 u70 70),Z1755,Z1755⟩,⟨Z2626,(R Z7081 u64 64),Z2626,Z2626⟩,⟨Z3467,Z7792,Z3467,Z3467⟩⟩,⟨⟨Z1132,(R Z5382 u84 84),Z1132,Z1132⟩,⟨(R u109 Z1925 109),(R Z6598 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2790,(R Z7364 u16 16),Z2790,Z2790⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4246,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1387,Z5679,Z1387,Z1387⟩,⟨(R u43 Z2222 43),Z6812,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2999,Z7527,Z2999,Z2999⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4636,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u29 Z1588 29),Z5819,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2507 113),(R Z6940 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3263 u111 111),Z7693,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z5283,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u43 Z1793 43),Z6302,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R Z2677 u84 84),(R Z7144 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3522,Z7825,Z3522,Z3522⟩⟩,⟨⟨(R u87 Z1181 87),(R Z5404 u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1966,Z6678,Z1966,Z1966⟩,⟨(R u87 Z2831 87),(R Z7380 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4312 u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1410,Z5707,Z1410,Z1410⟩,⟨(R u43 Z2244 43),(R Z6838 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3073 u64 64),(R Z7587 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4716,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1630,Z5842,Z1630,Z1630⟩,⟨(R u49 Z2523 49),(R Z6994 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3325,Z7743,Z3325,Z3325⟩⟩,⟨⟨(R Z986 u84 84),Z5302,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1858,Z6438,Z1858,Z1858⟩,⟨(R u113 Z2720 113),(R Z7299 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3614,(R Z7851 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u87 Z1199 87),(R Z5452 u22 22),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2043 u111 111),Z6735,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2864 u64 64),Z7402,(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1335 90),(R (R Z5485 u22 22) u124 124),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u112 Z2083 112),(R Z6773 u16 16),(R u112 Z2083 112),(R u112 Z2083 112)⟩,⟨Z2888,Z7450,Z2888,Z2888⟩⟩,⟨⟨(R u87 Z340 87),Z4556,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u29 Z1471 29),(R Z5776 u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2325 109),Z6864,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3176,Z7644,Z3176,Z3176⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u110 110),(R Z5215 u22 22),(R (R u78 (R Z721 u70 70) 78) u110 110),(R (R u78 (R Z721 u70 70) 78) u110 110)⟩,⟨Z1675,Z5986,Z1675,Z1675⟩,⟨(R u49 Z2576 49),(R Z7029 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3418,Z7778,Z3418,Z3418⟩⟩,⟨⟨Z1009,(R Z5359 u84 84),Z1009,Z1009⟩,⟨Z1885,Z6526,Z1885,Z1885⟩,⟨Z2776,(R (R Z7342 u16 16) u64 64),Z2776,Z2776⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4214,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1353 90),(R Z5508 u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2201,Z6794,Z2201,Z2201⟩,⟨(R Z2968 u26 26),(R Z7488 u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4587,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u90 Z1563 90),Z5800,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u112 (R (R Z2484 u110 110) u111 111) 112),(R Z6892 u70 70),(R u112 (R (R Z2484 u110 110) u111 111) 112),(R u112 (R (R Z2484 u110 110) u111 111) 112)⟩,⟨(R Z3236 u64 64),Z7674,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u112 Z813 112),Z5269,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1770,(R Z6086 u70 70),Z1770,Z1770⟩,⟨Z2640,(R Z7106 u64 64),Z2640,Z2640⟩,⟨Z3493,Z7797,Z3493,Z3493⟩⟩,⟨⟨(R Z1142 u70 70),(R (R Z5387 u84 84) u124 124),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1943,Z6614,Z1943,Z1943⟩,⟨Z2815,(R Z7368 u16 16),Z2815,Z2815⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4251,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1391,Z5685,Z1391,Z1391⟩,⟨(R u107 Z2226 107),Z6819,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3009 43),Z7540,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z503 78),Z4652,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1605,Z5824,Z1605,Z1605⟩,⟨(R u113 Z2511 113),(R Z6965 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u112 Z3298 112),Z7706,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u90 Z926 90),Z5288,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u107 Z1819 107),Z6378,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2681,Z7152,Z2681,Z2681⟩,⟨Z3553,Z7833,Z3553,Z3553⟩⟩,⟨⟨(R u87 Z1185 87),(R (R Z5412 u84 84) u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1981,(R Z6713 u70 70),Z1981,Z1981⟩,⟨Z2840,(R Z7385 u16 16),Z2840,Z2840⟩,Z3811⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4344 u22 22),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1418,Z5757,Z1418,Z1418⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6842,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R Z3077 u64 64),(R Z7596 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4732,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5851 u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z7000 u64 64) u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3335,Z7748,Z3335,Z3335⟩⟩,⟨⟨Z993,(R Z5310 u124 124),Z993,Z993⟩,⟨Z1863,Z6454,Z1863,Z1863⟩,⟨Z2737,(R Z7308 u16 16),Z2737,Z2737⟩,Z3618⟩,⟨⟨Z1219,(R Z5466 u22 22),Z1219,Z1219⟩,⟨(R Z2048 u111 111),Z6740,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2868,Z7407,Z2868,Z2868⟩,Z3848⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29583 ok29583)
