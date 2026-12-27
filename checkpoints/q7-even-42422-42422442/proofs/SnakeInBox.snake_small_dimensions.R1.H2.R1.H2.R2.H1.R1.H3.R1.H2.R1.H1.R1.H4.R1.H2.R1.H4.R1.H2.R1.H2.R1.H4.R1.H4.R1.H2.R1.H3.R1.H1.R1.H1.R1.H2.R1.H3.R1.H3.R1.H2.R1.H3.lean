import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s16744 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109958679560256) (lf 57349) (lf 57349)) (lf 10773348927598900822020) (lf 114912724033677) (lf 3359007)) (node (node (lf 79791760605864921497911300) (lf 116010423418930) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62126769446929) (lf 1777815) (lf 3228021)) (node (node (lf 26939175837705) (lf 738678308946083848) (lf 26939175837705) (lf 26939175837705)) (lf 11511056563710617616424) (lf 1990887) (lf 837753097467166744)) (node (node (lf 10268893319) (lf 1044925284241702948) (lf 10268893319) (lf 10268893319)) (lf 117111478853765) (lf 16040911055) (lf 1409064))) (node (node (node (lf 1335435) (lf 116009215262728) (lf 1335435) (lf 1335435)) (lf 1035927981061849222) (lf 936862535504150670) (lf 3309867)) (node (node (lf 2885804043) (lf 1044951123167608870) (lf 2885804043) (lf 2885804043)) (lf 133603213631667) (lf 1777817) (lf 1335324)) (node (node (lf 88520417976457) (lf 7674611221371986198536) (lf 88520417976457) (lf 88520417976457)) (lf 855786745484361882) (lf 16443580645) (lf 837753097870065688)) (node (node (lf 88520954912905) (lf 1071953479075741744) (lf 88520954912905) (lf 88520954912905)) (lf 15503777927) (lf 68727329415253) (lf 7516717096))) (node (node (node (lf 9463472261) (lf 950363984375562252) (lf 9463472261) (lf 9463472261)) (lf 57728185999397) (lf 53331750363153) (lf 3375425)) (node (node (lf 95117487743115) (lf 950373882396278832) (lf 95117487743115) (lf 95117487743115)) (lf 3557072917) (lf 6510321749) (lf 1597552)) (node (node (lf 3422724115) (lf 720654015100207116) (lf 3422724115) (lf 3422724115)) (lf 1423172670513905692) (lf 16040927463) (lf 12482723868)) (node (node (lf 1946329101) (lf 7231916400593078714404) (lf 1946329101) (lf 1946329101)) (lf 119310502109321) (lf 2056379) (lf 13422362688))) (node (node (node (lf 10134560903) (lf 950349691261059092) (lf 10134560903) (lf 10134560903)) (lf 1053936882281627786) (lf 1744981) (lf 3318163)) (node (node (lf 113809185431687) (lf 950367286265937982) (lf 113809185431687) (lf 113809185431687)) (lf 34638441930791) (lf 1585320401457348696) (lf 79171279978512)) (node (node (lf 117110136283283) (lf 6493992582353198022670) (lf 117110136283283) (lf 117110136283283)) (lf 35738356228145) (lf 1958123) (lf 954865381221548060)) (node (node (lf 10805821592) (lf 8560226092389193351210) (lf 10805821592) (lf 10805821592)) (lf 13893197963) (lf 3350935) (lf 98962489475124)))) (node (node (node (node (lf 155659) (lf 113257214492736) (lf 155659) (lf 155659)) (lf 1026915284114751620) (lf 121509793800333) (lf 3195173)) (node (node (lf 84122371432581) (lf 134154579869812) (lf 84122371432581) (lf 84122371432581)) (lf 1450156) (lf 118761350283414) (lf 3187075)) (node (node (lf 10035389090457605750796) (lf 936836692550746120) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 4228341803) (lf 1925315) (lf 837753097467265048)) (node (node (lf 10671546503) (lf 1044926383753330726) (lf 10671546503) (lf 10671546503)) (lf 8412670172896167502018) (lf 62129856716849) (lf 12482723880))) (node (node (node (lf 7158066364012550996100) (lf 950357387037261832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 22542605918217) (lf 1712209) (lf 3309873)) (node (node (lf 13624270987) (lf 950357389318963242) (lf 13624270987) (lf 13624270987)) (lf 8929061901273685835922) (lf 104576584825608356753915930) (lf 10939531292)) (node (node (lf 114909770817677) (lf 7674638242969750470664) (lf 114909770817677) (lf 114909770817677)) (lf 1126002723126591642) (lf 1876165) (lf 10603446300)) (node (node (lf 972865490711134356) (lf 127554087092280) (lf 972865490711134356) (lf 972865490711134356)) (lf 44535120437257) (lf 16443662517) (lf 954873083708735560))) (node (node (node (lf 10000375941) (lf 1071972719187050508) (lf 10000375941) (lf 10000375941)) (lf 57727649128457) (lf 114912858284177) (lf 3227973)) (node (node (lf 112711552868493) (lf 116010422566962) (lf 112711552868493) (lf 112711552868493)) (lf 99517816152213) (lf 6241820749) (lf 112163272884288)) (node (node (lf 12013723795) (lf 792721504743063564) (lf 12013723795) (lf 12013723795)) (lf 35738356244511) (lf 16040911015) (lf 13825064988)) (node (node (lf 10551960982613777399830) (lf 1044925280483213348) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 128107668906121) (lf 8389566557) (lf 786496))) (node (node (node (lf 11208351879) (lf 950357387842568212) (lf 11208351879) (lf 11208351879)) (lf 95119232770189) (lf 102762089264516544363790356) (lf 3473761)) (node (node (lf 711647915559436422) (lf 1044951125986181200) (lf 711647915559436422) (lf 711647915559436422)) (lf 104465887019174) (lf 876645) (lf 810727102059282448)) (node (node (lf 117110136283269) (lf 792721505279934484) (lf 117110136283269) (lf 117110136283269)) (lf 1614019) (lf 16846282987) (lf 927853678659469340)) (node (node (lf 319523) (lf 1044931877552980016) (lf 319523) (lf 319523)) (lf 42336231399437) (lf 3244301) (lf 918834384642506806)))) (node (node (node (node (lf 1138821) (lf 7600977402648716738632) (lf 1138821) (lf 1138821)) (lf 10846928731713944436742) (lf 100949364644900102929465414) (lf 3326245)) (node (node (lf 684626317392527492) (lf 950363985986175012) (lf 684626317392527492) (lf 684626317392527492)) (lf 92484965266054652776169490) (lf 6510288969) (lf 3506557)) (node (node (lf 97316511015053) (lf 738665109437841416) (lf 97316511015053) (lf 97316511015053)) (lf 34638576115755) (lf 1876069) (lf 10201071640)) (node (node (lf 1253401) (lf 93469226237994) (lf 1253401) (lf 1253401)) (lf 8412670172895966150788) (lf 13577312605488242360368) (lf 98960341893160))) (node (node (node (lf 2483101701) (lf 1071972718918615048) (lf 2483101701) (lf 2483101701)) (lf 57727649128487) (lf 62127843434569) (lf 3178809)) (node (node (lf 1155085) (lf 950373881993625642) (lf 1155085) (lf 1155085)) (lf 3557187621) (lf 1810587) (lf 89620801388574)) (node (node (lf 114910844559497) (lf 1044909887320424456) (lf 114910844559497) (lf 114910844559497)) (lf 8389140539) (lf 15369543845) (lf 102258474024988)) (node (node (lf 2080612379) (lf 1044949473497514064) (lf 2080612379) (lf 2080612379)) (lf 110514274869385) (lf 16443416757) (lf 12080611380))) (node (node (node (lf 13221666949) (lf 950349690858405902) (lf 13221666949) (lf 13221666949)) (lf 1342130966965346338) (lf 114912791167120) (lf 3391821)) (node (node (lf 918828891447050372) (lf 1044951123972915250) (lf 918828891447050372) (lf 918828891447050372)) (lf 99517749035156) (lf 8389369885) (lf 13087244384)) (node (node (lf 46731190542357) (lf 1098966279404814348) (lf 46731190542357) (lf 46731190542357)) (lf 1432179320012849182) (lf 62129453998121) (lf 1015836)) (node (node (lf 105014166282383) (lf 7674638259462424887334) (lf 105014166282383) (lf 105014166282383)) (lf 8560262138234951729288) (lf 1958079) (lf 13691224140))) (node (node (node (lf 7305658333200028598407) (lf 950373880517230612) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686309) (lf 8117540287063797563540) (lf 3228003)) (node (node (lf 927828394254614662) (lf 6051162634893771505672) (lf 927828394254614662) (lf 927828394254614662)) (lf 31339772813337) (lf 942183) (lf 927820693310537744)) (node (node (lf 954862087049461892) (lf 738671706507608084) (lf 954862087049461892) (lf 954862087049461892)) (lf 46734412161093) (lf 15772246187) (lf 116556554731548)) (node (node (lf 1368227) (lf 8560172052492199690288) (lf 1368227) (lf 1368227)) (lf 12248998395249496195084) (lf 3162383) (lf 918836583665762362)))) (node (node (node (node (lf 1138823) (lf 116007604314120) (lf 1138823) (lf 1138823)) (lf 10847144912192639614982) (lf 131405666967695) (lf 3162411)) (node (node (lf 900803498022609028) (lf 950357389050527782) (lf 900803498022609028) (lf 900803498022609028)) (lf 133602945179827) (lf 1777877) (lf 89620398440472)) (node (node (lf 114908697059465) (lf 747672308692598792) (lf 114908697059465) (lf 114908697059465)) (lf 105015911211163) (lf 7852564549) (lf 810731504132325400)) (node (node (lf 10330573028832560988168) (lf 96767761121328) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 15503794375) (lf 16443662515) (lf 109955995140136))) (node (node (node (lf 4630618117) (lf 950352989259120652) (lf 4630618117) (lf 4630618117)) (lf 31339370061861) (lf 62127843418185) (lf 3244349)) (node (node (lf 9887797105876965343236) (lf 950357389721616432) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 3825639445) (lf 2056395) (lf 1335360)) (node (node (lf 7674638247921714299016) (lf 7674728314962298044424) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4362510365) (lf 7986864231) (lf 116559775957020)) (node (node (lf 12550660251) (lf 747687701855387684) (lf 12550660251) (lf 12550660251)) (lf 119311039013061) (lf 16376463576) (lf 12214829110))) (node (node (node (lf 1006706695) (lf 116008006647822) (lf 1006706695) (lf 1006706695)) (lf 102815948431499) (lf 1745107) (lf 3424599)) (node (node (lf 9961376916589078724614) (lf 116012436029496) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 134152566636692) (lf 778319) (lf 927820693310242832)) (node (node (lf 83418980840616371454885892) (lf 7674638245168773726220) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819292319) (lf 15638257865) (lf 98964368424988)) (node (node (lf 855771900802154638) (lf 8560226090190170095654) (lf 855771900802154638) (lf 855771900802154638)) (lf 13893214411) (lf 3187075) (lf 1015920))) (node (node (node (lf 40134926016521) (lf 116009483894820) (lf 40134926016521) (lf 40134926016521)) (lf 1450033) (lf 729111) (lf 3408241)) (node (node (lf 44531361898509) (lf 720654014831771656) (lf 44531361898509) (lf 44531361898509)) (lf 35737953542185) (lf 1925349) (lf 79172354179088)) (node (node (lf 3691192343) (lf 747687708834709540) (lf 3691192343) (lf 3691192343)) (lf 117111747322053) (lf 15705342124) (lf 10603986974)) (node (node (lf 10773132748219717271556) (lf 8560172060188781084734) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 13758980293) (lf 3375385) (lf 918836586081779770))))) (node (node (node (node (node (lf 90117) (lf 927853678659469376) (lf 90117) (lf 90117)) (lf 99517413499013) (lf 14832771277) (lf 3473695)) (node (node (lf 84122371432583) (lf 14161281080) (lf 84122371432583) (lf 84122371432583)) (lf 1369129474381381648) (lf 1728711) (lf 3277173)) (node (node (lf 44531361882121) (lf 747685508200841224) (lf 44531361882121) (lf 44531361882121)) (lf 11511056563710617616408) (lf 1892547) (lf 83567178907672)) (node (node (lf 12282175639) (lf 792724804620124198) (lf 12282175639) (lf 12282175639)) (lf 125908377247941) (lf 131407344877774) (lf 116559775957032))) (node (node (node (lf 1597579) (lf 950350789967396872) (lf 1597579) (lf 1597579)) (lf 1035927981061849222) (lf 1071971074416656526) (lf 3326251)) (node (node (lf 9597722763) (lf 1071972720931880998) (lf 9597722763) (lf 9597722763)) (lf 133603213598867) (lf 761931) (lf 1597468)) (node (node (lf 97316510998665) (lf 8560054936911655288840) (lf 97316510998665) (lf 97316510998665)) (lf 1126004372998078634) (lf 15638241477) (lf 837753101896597528)) (node (node (lf 119307817394313) (lf 1098975076840013872) (lf 119307817394313) (lf 119307817394313)) (lf 8486430125394151096454) (lf 68727329169461) (lf 8322023464))) (node (node (node (lf 10000343173) (lf 950367282910494732) (lf 10000343173) (lf 10000343173)) (lf 57727112224777) (lf 62127843385361) (lf 3506497)) (node (node (lf 112709673787531) (lf 1044951123838697520) (lf 112709673787531) (lf 112709673787531)) (lf 7852171301) (lf 6510321741) (lf 1597564)) (node (node (lf 3422740499) (lf 6493893502061884063756) (lf 3422740499) (lf 3422740499)) (lf 1423205656265392156) (lf 15638257863) (lf 524316)) (node (node (lf 10478164980977407000588) (lf 7674638258362913259556) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 128106595131529) (lf 16846315707) (lf 13690830912))) (node (node (node (lf 11208302727) (lf 950350790772703252) (lf 11208302727) (lf 11208302727)) (lf 1053944578863022218) (lf 64327403610181) (lf 3375457)) (node (node (lf 113810124972175) (lf 1044951124778221630) (lf 113810124972175) (lf 113810124972175)) (lf 34638307680295) (lf 1585320401457348688) (lf 9664200720)) (node (node (lf 99516071190661) (lf 7231916388498450808846) (lf 99516071190661) (lf 99516071190661)) (lf 4362543153) (lf 2056427) (lf 113254932676636)) (node (node (lf 10805821584) (lf 7674647272159237783600) (lf 10805821584) (lf 10805821584)) (lf 15772246155) (lf 3227913) (lf 98964368523316)))) (node (node (node (node (lf 548883) (lf 116556554731584) (lf 548883) (lf 548883)) (lf 1026919682161262724) (lf 13758931085) (lf 3227941)) (node (node (lf 110510650499205) (lf 950350791846445092) (lf 110510650499205) (lf 110510650499205)) (lf 11879678096) (lf 6510288981) (lf 3219847)) (node (node (lf 10035389090457605750792) (lf 1044923083607834632) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3959840811) (lf 1925283) (lf 83567179005976)) (node (node (lf 12282224791) (lf 1071947981517602854) (lf 12282224791) (lf 12282224791)) (lf 7822338331541218279556) (lf 62129454063665) (lf 524328))) (node (node (node (lf 1089541) (lf 116007603994632) (lf 1089541) (lf 1089541)) (lf 57727112241189) (lf 53331750412365) (lf 3162419)) (node (node (lf 11476885643) (lf 116009885696042) (lf 11476885643) (lf 11476885643)) (lf 1482805) (lf 1810643) (lf 13087014940)) (node (node (lf 114910844559501) (lf 8560081958509419560968) (lf 114910844559501) (lf 114910844559501)) (lf 9224227823600260169882) (lf 1876133) (lf 327708)) (node (node (lf 972861642219094152) (lf 130852622024760) (lf 972861642219094152) (lf 972861642219094152)) (lf 57729259970569) (lf 134706483601589) (lf 100067638165556))) (node (node (node (lf 11074117765) (lf 1098994316951322636) (lf 11074117765) (lf 11074117765)) (lf 57728185999369) (lf 114912724066449) (lf 3260741)) (node (node (lf 112711552835717) (lf 950363986925699122) (lf 112711552835717) (lf 112711552835717)) (lf 134702322573477) (lf 8389369941) (lf 113260637044800)) (node (node (lf 7748434236364146507923) (lf 87970325921804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738356211743) (lf 15503777959) (lf 14227767324)) (node (node (lf 10551960982613777399822) (lf 1098968476816965668) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8560262142083443769540) (lf 1711436586065756252) (lf 917568))) (node (node (node (lf 13355835527) (lf 116008409301012) (lf 13355835527) (lf 13355835527)) (lf 11611234469) (lf 102762974726248130400632852) (lf 3490145)) (node (node (lf 927820697673220230) (lf 1071972723750453328) (lf 927820697673220230) (lf 927820697673220230)) (lf 104465887019158) (lf 942181) (lf 819734305340571664)) (node (node (lf 810731505810817156) (lf 87970862792724) (lf 810731505810817156) (lf 810731505810817156)) (lf 1630403) (lf 16040943819) (lf 954875276826345500)) (node (node (lf 352291) (lf 1098975073886732336) (lf 352291) (lf 352291)) (lf 44535388872717) (lf 3260685) (lf 100063880151094)))) (node (node (node (node (lf 1204357) (lf 918844281589432392) (lf 1204357) (lf 1204357)) (lf 10847144912192706764834) (lf 100949364644900102929432590) (lf 3162407)) (node (node (lf 900799099506311300) (lf 1044951123033391140) (lf 900799099506311300) (lf 900799099506311300)) (lf 92487031319406406334308386) (lf 6510288921) (lf 3383707)) (node (node (lf 114908697059469) (lf 7674584199774221926408) (lf 114908697059469) (lf 114908697059469)) (lf 105015911276715) (lf 7852597349) (lf 10201333784)) (node (node (lf 31337759285257) (lf 855777398426681386) (lf 31337759285257) (lf 31337759285257)) (lf 1630279) (lf 1657386792259289136) (lf 954862082686615592))) (node (node (node (lf 4630585349) (lf 950340894631034892) (lf 4630585349) (lf 4630585349)) (lf 31338833174537) (lf 62128917192783) (lf 3211577)) (node (node (lf 42333143932939) (lf 1044951123436044330) (lf 42333143932939) (lf 42333143932939)) (lf 3557187605) (lf 1728715) (lf 13086752808)) (node (node (lf 114910844690577) (lf 7231979435594699227144) (lf 114910844690577) (lf 114910844690577)) (lf 3959857181) (lf 1892455) (lf 4295295004)) (node (node (lf 3959676955) (lf 1071971071261786192) (lf 3959676955) (lf 3959676955)) (lf 128107132035271) (lf 1103514964915290292) (lf 102266795671606))) (node (node (node (lf 13221798021) (lf 950350790370050062) (lf 13221798021) (lf 13221798021)) (lf 1342130965958639626) (lf 114912656949392) (lf 3359055)) (node (node (lf 918828891648401540) (lf 1071972721737187378) (lf 918828891648401540) (lf 918828891648401540)) (lf 134152566751396) (lf 14832804045) (lf 79167521783824)) (node (node (lf 46732801155093) (lf 6493992581253686394892) (lf 46732801155093) (lf 46732801155093)) (lf 105015911309471) (lf 13282160193960349040680) (lf 819754091852234780)) (node (node (lf 105014031999119) (lf 8560081975002093977638) (lf 105014031999119) (lf 105014031999119)) (lf 8560262142083443769480) (lf 16846282943) (lf 14228095060))) (node (node (node (lf 1122313) (lf 1044951121959649300) (lf 1122313) (lf 1122313)) (lf 11879686285) (lf 9003002018649834406036) (lf 3342691)) (node (node (lf 1187857) (lf 6493884492663606050824) (lf 1187857) (lf 1187857)) (lf 35737953558569) (lf 942187) (lf 79171280175120)) (node (node (lf 954862087250813060) (lf 9002749779680795328532) (lf 954862087250813060) (lf 954862087250813060)) (lf 97926681079912863791333380) (lf 15772262573) (lf 98966650126366)) (node (node (lf 1400995) (lf 8560226095687728234544) (lf 1400995) (lf 1400995)) (lf 12249052440094493458444) (lf 3522833) (lf 954865381221597242)))) (node (node (node (node (lf 1204359) (lf 116010422886450) (lf 1204359) (lf 1204359)) (lf 100066766635142) (lf 131405532717199) (lf 3195179)) (node (node (lf 1138699) (lf 116009617260582) (lf 1138699) (lf 1138699)) (lf 102816485367955) (lf 14564368537) (lf 89620398735384)) (node (node (lf 97317584773263) (lf 7674593206973476683784) (lf 97317584773263) (lf 97317584773263)) (lf 138001528610987) (lf 7852564517) (lf 819738699360550936)) (node (node (lf 88520954929301) (lf 882802294725836848) (lf 88520954929301) (lf 88520954929301)) (lf 13490512007) (lf 16846315699) (lf 112155286831144))) (node (node (node (lf 2483200005) (lf 950356287794053132) (lf 2483200005) (lf 2483200005)) (lf 26940786647049) (lf 62128917192781) (lf 3277117)) (node (node (lf 9887797112474236461066) (lf 116010288349232) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 7852204085) (lf 1663131) (lf 1597504)) (node (node (lf 7674638256168252850316) (lf 8560226073697495678984) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8389140533) (lf 7449927751) (lf 11543642140)) (node (node (lf 12550627475) (lf 7674593222366639472676) (lf 12550627475) (lf 12550627475)) (lf 128107132035269) (lf 8389615731) (lf 12482773050))) (node (node (node (lf 2617319431) (lf 950363984509779982) (lf 2617319431) (lf 2617319431)) (lf 129205167038635) (lf 1728707) (lf 3391835)) (node (node (lf 9961593089371192508422) (lf 127557509644344) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1499191) (lf 778271) (lf 79171279880208)) (node (node (lf 83418980840616371656237060) (lf 8781442889593360089100) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 105015844192414) (lf 128108541542600) (lf 837769590141796380)) (node (node (lf 855771350710796430) (lf 7674638261661448142890) (lf 855771350710796430) (lf 855771350710796430)) (lf 15772262603) (lf 3219847) (lf 837768491032854580))) (node (node (node (lf 40134926082057) (lf 116009618112550) (lf 40134926082057) (lf 40134926082057)) (lf 35737416572945) (lf 103367511432038938879508502) (lf 3457393)) (node (node (lf 26939175854089) (lf 6493893499862860808200) (lf 26939175854089) (lf 26939175854089)) (lf 31339638497305) (lf 1990885) (lf 83565568294936)) (node (node (lf 3691241495) (lf 792723705108496420) (lf 3691241495) (lf 3691241495)) (lf 125907840344261) (lf 128658162942124) (lf 10604216350)) (node (node (lf 10773348927599102173218) (lf 8560226103384309628990) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 112713566560397) (lf 3424537) (lf 102262903668794))))) (node (node (node (node (node (lf 90119) (lf 112156629106752) (lf 90119) (lf 90119)) (lf 125906229502117) (lf 14027432077) (lf 3522847)) (node (node (lf 110510650499207) (lf 116011631378500) (lf 110510650499207) (lf 110510650499207)) (lf 1369155863667154984) (lf 1728663) (lf 3252619)) (node (node (lf 44533509398541) (lf 792721504474628104) (lf 44533509398541) (lf 44533509398541)) (lf 1531963) (lf 1892515) (lf 954846689523630104)) (node (node (lf 10671546515) (lf 91270202982438) (lf 10671546515) (lf 10671546515)) (lf 117111747289221) (lf 62129856913489) (lf 12080021544))) (node (node (node (lf 1335443) (lf 950352988990685192) (lf 1335443) (lf 1335443)) (lf 26940786663461) (lf 1071971074416623758) (lf 3178801)) (node (node (lf 11476770955) (lf 1098994318696153126) (lf 11476770955) (lf 11476770955)) (lf 8929043885775664726162) (lf 761883) (lf 100066497314844)) (node (node (lf 114908697043081) (lf 792708304966385672) (lf 114908697043081) (lf 114908697043081)) (lf 1126004372998078618) (lf 15638241445) (lf 954846689523925016)) (node (node (lf 720660063086346376) (lf 855781796473192498) (lf 720660063086346376) (lf 720660063086346376)) (lf 1646665) (lf 13724936101522781798452) (lf 112158508154920))) (node (node (node (lf 11074084997) (lf 950373879980359692) (lf 11074084997) (lf 11074084997)) (lf 31339370061833) (lf 62128917192721) (lf 3547567)) (node (node (lf 112711552835723) (lf 1071972721602969648) (lf 112711552835723) (lf 112711552835723)) (lf 7852171285) (lf 8389402717) (lf 100066497396790)) (node (node (lf 10134659219) (lf 7674485122781442850828) (lf 10134659219) (lf 10134659219)) (lf 1564735) (lf 15638257831) (lf 13422362652)) (node (node (lf 1302559) (lf 8560081973902582349860) (lf 1302559) (lf 1302559)) (lf 128107668971721) (lf 16846250171) (lf 13825065024))) (node (node (node (lf 13355786375) (lf 950352989795991572) (lf 13355786375) (lf 13355786375)) (lf 97318390292645) (lf 64327135043605) (lf 3408225)) (node (node (lf 113810124955787) (lf 1071972722542493758) (lf 113810124955787) (lf 113810124955787)) (lf 105015642841255) (lf 1585320401457315920) (lf 116557896908816)) (node (node (lf 117108257235077) (lf 7674638246268285353998) (lf 117108257235077) (lf 117108257235077)) (lf 1441187619047669808) (lf 1925323) (lf 116553870213148)) (node (node (lf 10805772432) (lf 882802288551723056) (lf 10805772432) (lf 10805772432)) (lf 8634004080183119200394) (lf 3293449) (lf 98964368785460)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7516979264) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 8412526040113556504708) (lf 14832738445) (lf 3260709)) (node (node (lf 110511187370117) (lf 950352990869733412) (lf 110511187370117) (lf 110511187370117)) (lf 1450128) (lf 5973385289) (lf 3391869)) (node (node (lf 10035389090457605734408) (lf 6125057697579801018376) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3959775259) (lf 1990819) (lf 83571205537816)) (node (node (lf 12282159239) (lf 792727003643379754) (lf 12282159239) (lf 12282159239)) (lf 8412634141899923931268) (lf 1657386792662138960) (lf 1015848))) (node (node (node (lf 872488965) (lf 950363984107126792) (lf 872488965) (lf 872488965)) (lf 31339370061863) (lf 62127843434573) (lf 3227955)) (node (node (lf 13624500363) (lf 950363986388828202) (lf 13624500363) (lf 13624500363)) (lf 31339638579237) (lf 1810635) (lf 13087244316)) (node (node (lf 97317584773257) (lf 7674647250169005228040) (lf 97317584773257) (lf 97317584773257)) (lf 4362559541) (lf 16443547845) (lf 98959536488476)) (node (node (lf 972865490711134344) (lf 936853186835775550) (lf 972865490711134344) (lf 972865490711134344)) (lf 57729796874249) (lf 16443547861) (lf 102266661453876))) (node (node (node (lf 13221601413) (lf 950340894765252622) (lf 13221601413) (lf 13221601413)) (lf 1400875) (lf 114912791199944) (lf 3293509)) (node (node (lf 918813498284261508) (lf 950367285460631602) (lf 918813498284261508) (lf 918813498284261508)) (lf 134702322573461) (lf 6241820701) (lf 10939531328)) (node (node (lf 1220629) (lf 936836692819181580) (lf 1220629) (lf 1220629)) (lf 34638576148511) (lf 1071984270166769830) (lf 786460)) (node (node (lf 88521357615247) (lf 8560226089090658467876) (lf 88521357615247) (lf 88521357615247)) (lf 7969930299079227113608) (lf 2056431) (lf 1015872))) (node (node (node (lf 11208417415) (lf 950363984912433172) (lf 11208417415) (lf 11208417415)) (lf 11611234445) (lf 134704470204565) (lf 3514795)) (node (node (lf 927828394321764490) (lf 5239505895649074839560) (lf 927828394321764490) (lf 927828394321764490)) (lf 100617260679318) (lf 827427) (lf 837748703850086416)) (node (node (lf 954846693886673028) (lf 936836693356052500) (lf 954846693886673028) (lf 954846693886673028)) (lf 1663171) (lf 16040943787) (lf 112156629106716)) (node (node (lf 417827) (lf 7674701315354766327856) (lf 417827) (lf 417827)) (lf 51132458639373) (lf 3293453) (lf 918834387863830582)))) (node (node (node (node (lf 1335429) (lf 927851480844189768) (lf 1335429) (lf 1335429)) (lf 10847144904496058220550) (lf 131405666967751) (lf 3211559)) (node (node (lf 900803497552822404) (lf 950352991003951142) (lf 900803497552822404) (lf 900803497552822404)) (lf 92487031319405306755432466) (lf 5973286937) (lf 89619861569552)) (node (node (lf 88520417992841) (lf 8560027915313891016712) (lf 88520417992841) (lf 88520417992841)) (lf 105015911276699) (lf 7047258181) (lf 10201563160)) (node (node (lf 10330573011789929414664) (lf 936842191719497770) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 5302198343) (lf 1990771) (lf 837769590141796392))) (node (node (node (lf 1409392645) (lf 116009215295500) (lf 1409392645) (lf 1409392645)) (lf 57728185999399) (lf 62127843434513) (lf 3277113)) (node (node (lf 42333143965709) (lf 1071972721200316458) (lf 42333143965709) (lf 42333143965709)) (lf 64324987412501) (lf 2056403) (lf 13087719478)) (node (node (lf 6493974569610265067656) (lf 7674701293364533772296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8389091381) (lf 7449944167) (lf 116553870016540)) (node (node (lf 10671579283) (lf 1098992669026058320) (lf 10671579283) (lf 10671579283)) (lf 114912455614601) (lf 2007273) (lf 12214337590))) (node (node (node (lf 7231862348606289805445) (lf 950352989393338382) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736881380117200906) (lf 1728595) (lf 3457359)) (node (node (lf 1171471) (lf 116011227922488) (lf 1171471) (lf 1171471)) (lf 134152566751380) (lf 14832795852) (lf 94567663894544)) (node (node (lf 46732801187861) (lf 738667308461096972) (lf 46732801187861) (lf 46732801187861)) (lf 12819325111) (lf 108807456308923179341512744) (lf 837768490630152220)) (node (node (lf 855771900802187414) (lf 936839987327336486) (lf 855771900802187414) (lf 855771900802187414)) (lf 8560262142083443753096) (lf 16779165886) (lf 917600))) (node (node (node (lf 22541666230281) (lf 1071972719723921428) (lf 22541666230281) (lf 22541666230281)) (lf 11611185293) (lf 9002984002601856041108) (lf 3342697)) (node (node (lf 9346855575561) (lf 630578718380752904) (lf 9346855575561) (lf 9346855575561)) (lf 35737953558553) (lf 106994141370981130044981282) (lf 79172353916944)) (node (node (lf 1237015) (lf 7674638249566820237332) (lf 1237015) (lf 1237015)) (lf 97926681115941660810297348) (lf 15369609389) (lf 100066161770526)) (node (node (lf 1466531) (lf 9002947953457562779696) (lf 1466531) (lf 1466531)) (lf 12249052440094493409292) (lf 3178773) (lf 900822188377571386)))) (node (node (node (node (lf 1335431) (lf 950336496316022792) (lf 1335431) (lf 1335431)) (lf 126456052375714) (lf 131405532684431) (lf 3244331)) (node (node (lf 1006739467) (lf 950367284655325222) (lf 1006739467) (lf 1006739467)) (lf 133603213615283) (lf 1777865) (lf 89620801110044)) (node (node (lf 114909770817679) (lf 8560036922513145774088) (lf 114909770817679) (lf 114909770817679)) (lf 102816351084699) (lf 6778560549) (lf 819738701508034584)) (node (node (lf 84122774184073) (lf 936845490254381104) (lf 84122774184073) (lf 84122774184073)) (lf 15503843527) (lf 1126034063570387122) (lf 116553870213160))) (node (node (node (lf 4630683653) (lf 950357387305697292) (lf 4630683653) (lf 4630683653)) (lf 57727649128485) (lf 53331750395921) (lf 3162431)) (node (node (lf 9887797112474035109892) (lf 950363986791481392) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 31339638464533) (lf 2056347) (lf 13826023502)) (node (node (lf 7674638256168252850312) (lf 8781587002582412951560) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8389140509) (lf 7449927719) (lf 12080021532)) (node (node (lf 12550627467) (lf 8560036937906308562980) (lf 12550627467) (lf 12550627467)) (lf 114912455598217) (lf 2056435) (lf 12483035194))) (node (node (node (lf 2617368583) (lf 950373880114577422) (lf 2617368583) (lf 2617368583)) (lf 837764100167843978) (lf 1990867) (lf 3440987)) (node (node (lf 87420906365067) (lf 130856044576824) (lf 87420906365067) (lf 87420906365067)) (lf 34638441930803) (lf 12986944728738600517712) (lf 9664004112)) (node (node (lf 99516071190675) (lf 792721504877281294) (lf 99516071190675) (lf 99516071190675)) (lf 4362592313) (lf 1925227) (lf 954863182198259740)) (node (node (lf 88521357598865) (lf 7674728333653995716650) (lf 88521357598865) (lf 88521357598865)) (lf 13758980235) (lf 3252619) (lf 837768495059386420))) (node (node (node (lf 79790579942186610048679940) (lf 116009886548010) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 62126769446953) (lf 1777875) (lf 3482023)) (node (node (lf 44531361898505) (lf 7674485120582419595272) (lf 44531361898505) (lf 44531361898505)) (lf 35737953443865) (lf 1876131) (lf 810731499300290584)) (node (node (lf 10268893331) (lf 90170691354660) (lf 10268893331) (lf 10268893331)) (lf 112713432342661) (lf 1957999) (lf 810734802667208734)) (node (lf 10773348921001831055364) (lf 13758980237) (lf 3490073) (lf 927851479636181056))))) (node (node (node (node (node (lf 155655) (lf 113256140750912) (lf 155655) (lf 155655)) (lf 1026919682631049378) (lf 14832738501) (lf 3178789)) (node (node (lf 110511187370119) (lf 127557510103144) (lf 110511187370119) (lf 110511187370119)) (lf 1369155862660448272) (lf 1630359) (lf 3449251)) (node (node (lf 44533509398537) (lf 87970057486344) (lf 44533509398537) (lf 44533509398537)) (lf 4228341811) (lf 1990891) (lf 86871619387416)) (node (node (lf 12282159251) (lf 936839992696242214) (lf 12282159251) (lf 12282159251)) (lf 125908377182341) (lf 62129856913457) (lf 12214255656))) (node (node (node (lf 1597587) (lf 950356287525617672) (lf 1597587) (lf 1597587)) (lf 31338833174565) (lf 1071970524325265550) (lf 3211569)) (node (node (lf 11476787339) (lf 950356289807319082) (lf 11476787339) (lf 11476787339)) (lf 8929061900174174208146) (lf 1007691) (lf 107214597963804)) (node (node (lf 97317584773261) (lf 7231916385199915925512) (lf 97317584773261) (lf 97317584773261)) (lf 1126004372998013082) (lf 2007269) (lf 83571206127640)) (node (node (lf 7969714099905612644488) (lf 114359947362360) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 57729796874309) (lf 13724904574675183108148) (lf 1409088))) (node (node (node (lf 13221568645) (lf 1044951121422778380) (lf 13221568645) (lf 13221568645)) (lf 57728186064937) (lf 114912858316945) (lf 3178821)) (node (node (lf 95117487743109) (lf 1098994319367241776) (lf 95117487743109) (lf 95117487743109)) (lf 64324987297813) (lf 6510321693) (lf 102265520652346)) (node (node (lf 12013707411) (lf 747685508469276684) (lf 12013707411) (lf 12013707411)) (lf 35738356244535) (lf 16040911047) (lf 13690830876)) (node (node (lf 10551960965571011592206) (lf 936838887815708708) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 128107132035209) (lf 8389615733) (lf 14227767360))) (node (node (node (lf 10134610055) (lf 950356288330924052) (lf 10134610055) (lf 10134610055)) (lf 11879686315) (lf 102762974726248130400632900) (lf 3440993)) (node (node (lf 113810124955783) (lf 1098994320306765886) (lf 113810124955783) (lf 113810124955783)) (lf 100617327796375) (lf 843877) (lf 9664692240)) (node (node (lf 117110136316053) (lf 738678309751390228) (lf 117110136316053) (lf 117110136316053)) (lf 565315) (lf 1925291) (lf 6442975260)) (node (node (lf 303139) (lf 936845484885475376) (lf 303139) (lf 303139)) (lf 1679437) (lf 3178765) (lf 837769590544482358)))) (node (node (node (node (lf 1106053) (lf 8322285632) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 8117504253868195217548) (lf 3309861)) (node (node (lf 110511187435657) (lf 950357388916310052) (lf 110511187435657) (lf 110511187435657)) (lf 1466419) (lf 5973385241) (lf 3416479)) (node (node (lf 88520417992845) (lf 6493992579054663139336) (lf 88520417992845) (lf 88520417992845)) (lf 8254873643) (lf 8929278100447367282850) (lf 100065759117336)) (node (node (lf 6715326495144419672198) (lf 801734202898137130) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8412670170696942895236) (lf 1657386792661942320) (lf 837768490630152232))) (node (node (node (lf 1409359877) (lf 950373879711924232) (lf 1409359877) (lf 1409359877)) (lf 26940786663433) (lf 53331750412361) (lf 3277107)) (node (node (lf 7453250302387237781643) (lf 950367284923760682) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 31339638579221) (lf 2056413) (lf 13087522846)) (node (node (lf 114909770817673) (lf 936823494652919816) (lf 114909770817673) (lf 114909770817673)) (lf 4362559517) (lf 16443547813) (lf 100059182333980)) (node (node (lf 972865490711117960) (lf 936856485370658884) (lf 972865490711117960) (lf 972865490711117960)) (lf 128106595147973) (lf 16443547829) (lf 12080119860))) (node (node (node (lf 11074183301) (lf 116009215311886) (lf 11074183301) (lf 11074183301)) (lf 1342104577679573002) (lf 114912791199888) (lf 3342661)) (node (node (lf 918828891648401546) (lf 950373882530496562) (lf 918828891648401546) (lf 918828891648401546)) (lf 134702322458773) (lf 8389369933) (lf 13087146048)) (node (node (lf 29139004497941) (lf 1044923083876270092) (lf 29139004497941) (lf 29139004497941)) (lf 1432179870104240182) (lf 1908841) (lf 917532)) (node (node (lf 105014166282395) (lf 792724797640802342) (lf 105014166282395) (lf 105014166282395)) (lf 8560226109437932765320) (lf 2056383) (lf 113263388508236))) (node (node (node (lf 13356032135) (lf 950367283447365652) (lf 13356032135) (lf 13356032135)) (lf 97318390243469) (lf 9003002018649834406084) (lf 3539297)) (node (node (lf 927828394321764486) (lf 720652915320127496) (lf 927828394321764486) (lf 927828394321764486)) (lf 104465886920854) (lf 876647) (lf 900799095143661584)) (node (node (lf 954862087250813074) (lf 1044923084413141012) (lf 954862087250813074) (lf 954862087250813074)) (lf 1613893) (lf 16846250155) (lf 113256140750876)) (node (node (lf 1351843) (lf 7674728336952530599984) (lf 1351843) (lf 1351843)) (lf 12249052440094493458500) (lf 3326221) (lf 100063880413238)))) (node (node (node (node (lf 1597573) (lf 927853679867445324) (lf 1597573) (lf 1597573)) (lf 88859811120682653817520134) (lf 114912858267791) (lf 3227943)) (node (node (lf 900803498022609030) (lf 950356289538883622) (lf 900803498022609030) (lf 900803498022609030)) (lf 102816619602099) (lf 14564368585) (lf 13087408144)) (node (node (lf 97316511015049) (lf 6494001586253917896712) (lf 97316511015049) (lf 97316511015049)) (lf 138001528610995) (lf 7047258149) (lf 810731500105793560)) (node (node (lf 10330573028832560988180) (lf 801737501433020464) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 13893181639) (lf 7852679219) (lf 102258876825640))) (node (node (node (lf 2483134469) (lf 950350790235832332) (lf 2483134469) (lf 2483134469)) (lf 57727112241161) (lf 53331750395977) (lf 3178813)) (node (node (lf 9887580933094851559428) (lf 1098994318964588586) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 3825639461) (lf 1728667) (lf 13087752250)) (node (node (lf 7674566190327676371080) (lf 8560145008904202862600) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8389091357) (lf 7047274535) (lf 1409052)) (node (node (lf 10671579275) (lf 6494001601647080685604) (lf 10671579275) (lf 10671579275)) (lf 128106595147913) (lf 1908953) (lf 12214730806))) (node (node (node (lf 1105927) (lf 950357387439915022) (lf 1105927) (lf 1105927)) (lf 10994736881380117200906) (lf 696403) (lf 3391829)) (node (node (lf 43432789811215) (lf 116011630624824) (lf 43432789811215) (lf 43432789811215)) (lf 1098977826827436180) (lf 794719) (lf 9663905808)) (node (node (lf 83417800140907063963435012) (lf 7231916387398939181068) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819325087) (lf 13282128667113555558440) (lf 98960341893148)) (node (node (lf 855771900802187406) (lf 1044926379994841126) (lf 855771900802187406) (lf 855771900802187406)) (lf 5302231115) (lf 3162371) (lf 1015904))) (node (node (node (lf 40133852274697) (lf 1098994317488193556) (lf 40133852274697) (lf 40133852274697)) (lf 792728653582860428) (lf 9003002017000365523092) (lf 3285391)) (node (node (lf 26939175854093) (lf 7674476113383164837896) (lf 26939175854093) (lf 26939175854093)) (lf 31339772715033) (lf 1892581) (lf 79173159223312)) (node (node (lf 2080579607) (lf 1098959680723943444) (lf 2080579607) (lf 2080579607)) (lf 97926681115943859833552900) (lf 15705342156) (lf 10603724830)) (node (node (lf 1351717) (lf 7674728344649111994430) (lf 1351717) (lf 1351717)) (lf 14027432139) (lf 3277077) (lf 7600977394952135344186)))) (node (node (node (node (lf 1204363) (lf 950340894362599432) (lf 1204363) (lf 1204363)) (lf 126455045701766) (lf 1071971074416656582) (lf 3260715)) (node (node (lf 2885787659) (lf 950373881725190182) (lf 2885787659) (lf 2885787659)) (lf 102816619585683) (lf 14564270233) (lf 11544059932)) (node (node (lf 114910844559503) (lf 7231889363602151653384) (lf 114910844559503) (lf 114910844559503)) (lf 138001260109995) (lf 1908965) (lf 819738703387082776)) (node (node (lf 88520954929289) (lf 1044931881311469616) (lf 88520954929289) (lf 88520954929289)) (lf 13893165191) (lf 2007157) (lf 6442975272))) (node (node (node (lf 4630814725) (lf 116007872430092) (lf 4630814725) (lf 4630814725)) (lf 31338833158153) (lf 62128917192777) (lf 3350935)) (node (node (lf 9887797112474236461060) (lf 950367285326413872) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 64325255864357) (lf 1126020867216195738) (lf 1597536)) (node (node (lf 7674638256168252833928) (lf 9002947931467330224136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8389042205) (lf 6912794663) (lf 12214255644)) (node (node (lf 1946378253) (lf 792723698129174564) (lf 1946378253) (lf 1946378253)) (lf 128107668906181) (lf 2056427) (lf 12483264570))) (node (node (node (lf 9597689991) (lf 116009215361044) (lf 9597689991) (lf 9597689991)) (lf 1053944578930204834) (lf 1728659) (lf 3490139)) (node (node (lf 113809185431691) (lf 134154579509304) (lf 113809185431691) (lf 113809185431691)) (lf 31339772796967) (lf 12986944728738600517712) (lf 900799095143464976)) (node (node (lf 117108257235091) (lf 936836692953399310) (lf 117108257235091) (lf 117108257235091)) (lf 4362592305) (lf 7449960491) (lf 102258876825628)) (node (node (lf 88521290481808) (lf 8560172049193664806954) (lf 88521290481808) (lf 88521290481808)) (lf 15772278987) (lf 3285391) (lf 954862082686713908))) (node (node (node (lf 79791760533807327459983364) (lf 116010289201200) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62125695639569) (lf 1777863) (lf 3506545)) (node (node (lf 44533509398543) (lf 7674512142180183867400) (lf 44533509398543) (lf 44533509398543)) (lf 94298575369917379513745432) (lf 1925351) (lf 819738698689249304)) (node (node (lf 10671562903) (lf 936838893184614436) (lf 10671562903) (lf 10671562903)) (lf 125908377215173) (lf 16040943823) (lf 819742001921966110)) (node (lf 88255274414891845003001860) (lf 14027432133) (lf 3391773) (lf 954873077803057216))))))
set_option maxRecDepth 524288 in
private def p16744 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x444146421985c20862533c1f505ca087252fc55d03be244c0f38255061224d417285dc946f046c51b4a1983ea0b941548a190a02299a513c1e7044e084a512c6130c320862500ca3d0c0d1e4600780e88c9b1984326478f94c6181a39cc1c10e7110361fe840d097d1cb63c8878f065e1cb249cc0a504b908661848251049e13bc0028218925b0e6c014437586ce11941ba45dd83ea13fc283822300360aa22edc93d126a175e2af8a008a2307d400c801f0446140415443918a4e077c489802b007e00ec01b893911fe23dc1b4846d072113ae0f3851b058607ea188c53d0abe175a171c09d01ee02da158c6190c26094412784ef000a0852110c09f03be244c49a81e704420c2412742218c0e077c489803703ce18742ee862d0442246c17182b103f10b8e30e85dd0c5a088448d861b0bb6185430381df122600dc49a82ab03be244c0f38a5f127e0c444fe84e704260b6c171892d03ea16644ff8a268623077c48982b1844e24ba110c6470c0e077c4898037126a29ac49d8545056224b411082ab09d60c4428889390b32147c1b3855b074a0dd423085b28623077c48983110a2324fc15f892e8623148c15581df0622244a275c2ab03be244c288851b0a3a24fc49c83118b3216cc2368a24844315140f881df1226079c41782010a22147449c855b077e0b9c03682208563181c0ef8913006e079c18882b1040213ac14982dd125d0ac60ef82b1122529ae30381df122600dc28b89fd048224ba52cc06f044128ee2a584888ad701442b54793837a06ec014478380d2088a341c1eb06120d7c52545d783d6184c30c8215000a094a006c5d7001919ce07b82828c9306ec192463983d20b7c149462b8c261a2431282828bbf14ac2bc45d986d20e4620583908a270d9c28c846506ed13b620383f9097d081e344862a83bf24bc103893f0ce60a2449481ef105e0d8c53688f70bbe13a427584ed0a26146449d893900a628b4530826b1242027c12986190c3a17642ee85e70bea18b40ef88ff059224b4185829305b60b7c53c891a83bf23dc04f852b127e19cc1448929029a070401a8a4b016e02f418480f301ee0f9c0ef89348bbf20bc14489290ce6081c49f8a3b009e23fc029893908ca1e4c49d8a6d11ee07041b3802b002e14ac1b181ef0f0608b448d8a790a8a156c1d283750c92192c53585dd0bbe24b431c868305ca0d042d389350b2a0c24287856712411e0e02780530f06080c3964793809e014c123879304061e0a3c9ca3f0f2528ee103893f0a560a2449483630ce607bc4178a3b041609ac49081eb14ee0b2449685970616296430e85dd0c5a0a4c16d82df123629e449d82470f1529e62a2822100da01bc2db848894ef29b447b8a3b04d6248404f81eb0a56081c49f828912520d8c33988ff038200d45258309126a29dc12986190bb2179c2fa80bd016e0f9c07980f703bf242447e857711ee23fc01a81c10ce614240ef846108ca0e4449c41df83a2056c0c881de94ef24d453ac55f14e7174449e4a7186d20e42537c06f091129b60258275147707bc51d4783947e1e0a535c59714d3192c2ef86830b4d299613f878a840f2994135820694a701a410f46378d16189a104c5451275081e532852f0ce60a2449481ef040e082416782cb0022012c47f892f125a23dc0e0836303da29a41a086370bb2294c315891b05be293a534c1ef060a0972532c52f0ce60a2449481ef124207ac532820704120b3c165804b11fe24bc49688f706c60c2c5254a6780320882532c9210a5e07bc5328305061624b41658a2f0026082a532c27511ee24840f58673051224a453282cf11fe24bc1b18a4a94cb2484297867303de082c3c2827511ee013c47f81c10056027c0f58673051224a452c8a4b0c3209ec2ec85e7016d298e344861294c307bc0298531041519ce339893f14bf0aec4974673855607bc297820b009e23fc15c892e8c2f177430b45e18c4613d627a85e10ce529761b5806b083a151c1d14a5b8aee158e2b18565097d296652c827511ed296604f824e94af185452ac68b0c35294e0078011043e13fc1304a518c56176431b8340949f05041484a4d83821cda317c5df0c5d291e0f78a469497070404f8341049e28f431b4a4983de0822523c04b04110a261388288948b28f42f34a4386d2014c298838c94830da40298531071d28fe24c8474947b1a2430c4a3b8a56082251cc127121128de0e881de8bdb19842f64a35806a07041b4809f03d60c2c0a082550c3217642f385f5017a05641f38461072128ce2f48a318d0a1922517c599054d28b60f780530a620822515c6850c1519c62ee867109e928a62b6826081df1a4c30040ed81da00640774a279226289616088fe944702b425f4a21814e287e2b38262943b08c41128914877f0efc1d78488943715b42c148419082122250cc3130552141c13145c38b8a170c2874a0b9416076c1eac1b700510f3e1ea847f079d15ae1b4846d0a5a0e422b4c56b0ad212fa50bc49f0355285633286578d1e195a509c1b7015d28463478664941f0f842134a0d8ada098a191c6010d2617e20d7c4a1035906960d7848103490c8619184bd0641282e0c281b503b5282626d81b11405281e0dc81d494070d2c5014a0589ae122c26084e0940705ec0e44a0183d60c2412849ff828e0a924fec1e703f9) (q (ReplayFast.packedGroup 6 0xa960fa82a493ff07d44ff4a15830606ba3c2c3530f0928460f88a7887df0f5c1f7493f8082024249ec59f0b7124ee1db848892731194463482f89ae0bdc417492f8a4a156a48dc18303550d4626b835091ff05fc33544e189ae138247ec4db02ee0722316c6850c5923de22f848888d3115c234436585e609f41b2478786aa1e1a302c4c70362136c302469383e628a233ec2251331191622b814d08d517ce32285f28ca71a4c329411188b2044233dc67d0cf520be0bc86808f0f0a5c110447388b211ca0b0c16902c200a23c2c18b0c6f06e40ed461b8c3618dc1414783893606a2346c41901d9195633e86548cd70d5c503447382ce11ca321c29705a91376248843f09b9190622e84be8c03124422084de86a3131c1a844798c82190c349866d0c0219ac23c81c88c0b0d440bb866f039219143024681898e124c1a881970c7b199c2fdc6870bf518ce342868089d713ac30046198832160a2dec5bf0b7a143a309c45d0b7a1672305c459147d17fe2e083570ba917f622c84d308e511be22c846e864719b433540998646065a04bc097001e026223cc47909c1152e2d485af0a1d13ee25081a889d71a4c33143fd894209721c8c18b052e0baa1b0c3530316281a1a8c49309c10d3e347868c8623115c245846b05632854502428b94221a3212ec1830351095e34785fe8443060c1754219837a0f8c25f4209836e07520fec03f03f90446269837908e103a60f8854b14b1034e33685fc8037077c104891b0222181c34486190c2624bc48981e701a6248400d82191269006e49781df1226006c49482390412034c48d81110c0e1a24490831114e5034e069822111f9034e104891b01a6095c08886070d12184c49781df1226006c494823903ce1e1c02e8921042a03a429e8a731269082606981110c0e1a2430c81f503be244c0f38209126a0b942ee851104ba098c47e8921144a24f42a4821c84bb01a410d420981d2248412e82db0222181c34486190411097649781df1226006c494823906c2034c12b81110c121a2c319830081d324bc00d892906c2077c4898239044223f412e80a511ee03dc08880e90505097606981f5143d088606981f5144103a631b860881a7077c489801b125224bc15b80d3126a0c1411c80e912360b843c240e981d22484110892f03be244c00d892904720444304868b0c4e034c49a8361050603cc18286070d1218f40fa854914360d3c16d8223001e0064034806f11fa108407b83d9019a23da110c1df1226006c49480e912420444304868b0c4e24bc069893506c208e41428283056e18cc30386890c260c7c18e81f5105e24f42c385671276147c2bb840d11ee03dc47e82211236071416d830084430b8429e8a26838b15143c140e9925e006c49480d3126a0d8418281df122608e40fa81e70442044430386090d121a2c30c863d0562189c127891b0506026c050854901e623f4034822301d20b6c0e283508443077c489830503ce24f42af82510c3a1a143058111925e077c489801b125208e415b839081a70c1449781df1226006c494823903ce0c4c49082b70722181c34486190ba224f42af8250803724bc0ef8913056e077c489801b11ee00dc06984eb03ce04441828313124207e404f86070d12186453a82548223034c1c886070d12184c11081111241088606984eb044207d40ef891303ce097412f801f014e141c1548a1911fa0b6c48d805d0421044627580d30722181c344861903be244c11081e70516242408d88fd144a29ca067c0ab097d006e0fa8221019e24e4490801b02220884145401b81a6033c12b83910c0e1a2430c84eb044207d40ef891303ce23f4050878712360b9452f8a25127a15241118583003601bc154842109f60ff42bd40d389d624bc0ef8913044e090448d82ff1275033e41784eb062e0c5420682211472033c00880d28bb7127424444eb926a0884497835d0f4d0afe25085b884af24bc0ef8913057a0afc47f8257127d0bfe0fa82e50a8a0872110c22104ce248212bc1f5145d0886110891b125e077c48982b7044e0e4430386890c321e1c47e81e704ae094c04f8a6b11ed095e4978a7509d5088649781df122607d40f38257048224ec2a28a7914ce23f449a80a10441095e49781df12260adc2ed81910722181c30486890d16186431982ff041307d40ef891303ce082410e801b00d214042a482a911fa24f418280a10abe095a512c55f14ed0bfe49781df12260adc16d82e505fe0d7449a45db84ce2484512891b146e01a4104c209125e077c48982b70722181c344861903ea087c10d854905ca176a53cc54514a5082649781f503be244c1208209043d28de47e826712420284512891b125e077c48981e7056e29e451b83910c0e1a2430c82530abe24f42a48a668723077c48981e7072128de0ef891303ce28da53cc92f03be244c512891b04ce24840f38241127615145338a37926a0886184824f0c321a241108a78944b099c490892f03be244c11384eb146e23f415b878780ba079c3c3821509ce13bc0fd8a0114ed1e1e0f386130c2a1a2434586070c3607ec2748a7689d7077c489822703ce24d417082b7144a1a24303839189d607e41c8893e8f0b1e1c3c282970f1128de51b890894f7019c244463b8cee18ea517c147059a28ba53cc27311ed29de050825294d7) (ReplayFast.packedGroup 6 0x11f424281a88cb307d40f882ec8993148c538445788ae132432c46a78d4e1a940144aff85b20b442cc82a88aab08f42aa416f82f205ba218c43308612a460218a90955b0904556446d8a5a11b2068c0a501a1129e0c584a683fb079c0fe459b8a0e14042c1859b0ba90836167820c95fb0a74309456989ba10fc334867b0b2502a625f80a90ad1247622d836b0f23128424444e58f222bf427289bd0476247218cc319097d2bf63c8892b138a08a44e94afb893211c257cc18b05dd11b6236838e8397136427581ca8bb3013429485d894cf0b2c2dc44f98a8a1494533426189f2098249fc1f503e60ca2091c123127d13e627c8a4895ef14945234a0194022ac257ac54504392bce2cb829495e308f43c04ae3806e2b8a577c52515db01145244aeb8c1e179403e4ae98bca183a573c3c701252b9601b809d15c72a0c1004ae18a8a2b7e031822295bb152410e4adb80d2086a569c03503822b4a56cc063043d2b5e031821a95ab018c562c545043d161e07a805900f90a162c38284889b0e94226478f8f1e2b123ffc4910ffd2a0e54180b695a717b405b4ad183821caa567c05b157d2b360318acb8a92087a564c2e1042503b607980ec958f157c12945558a2e161c29a855503f52b1602e8abe9587018c014400b852a002c27a4ac180ba085255fc53d04292af62af8a54957715cc2874ab980ba14dc10a4ab7814e283255ac1b1098e070a54fc5b1153d1e8e39987a3066e1e5a050c0a114ab29541414ab38a922882558c03703f12abe053806901e12ab611e824312492aae24e84a1012918662b085490c31295652a82529553027c1294813829e0bec32f481188762042218c42d0862204a408c433087e2042553c5610aed2a56030819d15292a961e18523008e0e3a54fc4a102ce17f454f8474954712742dc4a8989222a22550c069151518e62cb8638953f060c54ec5b903562a6e023852307860e3254cc5670a5609ac2bd40d184d2012c0684a8d951a27244de823312292a365468227047e2472546c9310452275a48bc67b0cd11e463c8823d0462092448647918f22090c11589168f232a3448740cd8f22033254bc90b131208a44c04a9580860252549c011003e05b2548c1a101212a3e2f9866e84bf15b412f4a8d846e26da26fc01f02e1039e261843b09bd039607380e500511426027805308e1140e28185090b052a2e11185490ba92a2626284de87cb121c0c4842107c200a2088c49702210f562b283e483af01240268470836b06d40ec81d703120f5253fc04b14fd2a1e24984e08aab155431f8610950b265c185898c944f06e40eb45218a42289a0dac1b5030a07522d1c5a3062111ae260846a8d0f0624343409982a2123c0d8817b0132289a2dfc5bf0ba92a0e51585e8878b287c13b420d809e14bc10643b3878a0ecc2444a818a86122253fc52b04ea08320cbc179032d29f612d850e94ab295431342f1928223e4080895c82e7111426c416f829e0bc2009c173002605ba32ac1510cbd104e32a841294f3029c01445df8ace177a178c2f1032d24fe031893e8a4313ac502434d8a82148428741b3869a06cc33180ef144d29de2b880ad04c129d62938a738ac2143a535c5c10649299e524800f043d297e100864f0c2129662c0857f0a1d0e8e1d184888d1f17042ea468b872e107a21bc4c1091610dc1b8868a88d71a3c2354a538a520e3a527c47f090e06aa525c53114e1195632a8668947f0d340d98a26894f0d640ea43f387e6129c2e54a3986b21752301c6550c0519162cf8644946f0a642ce431f863e12fa349c0a70d2515a62b4841b07c928d61ee840e87b70f6c25f4187831a061a517c4c709c206c40e3c66301de071a50ec4690d1f195c33284e08d1711a432b866509bd1a261d5858c8d0f061401446858a9e16e21cac39508251a0652182d88cef006c0ef82d285d30a5c174467587b210821fbc3f7097d19b6021804708e11986032848887070e0c2374187830e00a2159c2b31469197e26b868088f3135c23c465d83d6292a188c4c10621180626b860083fb14740fe44e5845e287226dc1ed149d072e26d81ca842307a410844e389ae1392149c1ed05250a560f68294852307b4148421583d20852109c1e90425094e0f58252849f07ac127425583d60952128c1eb04a10dce1b3837286ef0d9c1bb41fb83ce07ea100c1e7040111ae22b846a88cf115c23344d989ae138a0e3c4db038d104e26c84128823136420841ff83ce07fa0fcc1e703f1196e336865a8bc71a142f146098d16182223dc68708f5196634786588ca31a3c328463f8c7e19d2327c63f0c9d179633085e48c6b19dc31a45f78cee17da006c689001917c634485f089531974254465b8cbe12a232cc65b095111ee32c847a945314dc10bc1e9042d137626b84dc944f05ec0e4c4db0391137e26b84de9407136c5014513807a144a0e2c1f1038928960f58a24944307c45294a1f83e6288250cc549143528360f98a0c841b07bc106420b83de082a1c4c36907110e3e1b4838e8b3b11742ce414b88be052a111c1f10445087e0f8821e843b07c410e421b83e2086a23bc45908ed11c622c847088eb116423a43e586da0f921c5c36907150e361b4838c87470dac1d1426383e6098a12fc1f304bd09860f982609227077c48942a783ea0a9a154c1f50551))) (q (q (ReplayFast.packedGroup 6 0x5b234bc1b914d5131626286ba8d271aec36082810d2d003601d800c8bbf0d5c3494587806a2d0a220c0a30881071e26381c68b0300b42c3446b891611aa18fc48f063d0ad613585de82830ad40a043758a320dd21c1c4d3070515fe2bf8580887b06f45114109887a042230dc55f0c360942357c9c9046e26e22eecb550bba1abc4bc45dd845e08b42ee438187020df426a438589a60e1235ac6b50d6e270c11889cc8d6f08ac11289f28d6b27644e8823d13751abe11c89848447146411146ad8d5e1ab459d822d046a2712357c6af139e08e412089d28d5f26e44db824713791ab6112822b14dd075625f848503a91aae2af830b04a1072e26381ca88ef0b24165847688d7054423546a396a2289a013c0270d7d13ae1238241121d1316361833d0d4505ae24e83d0804f009c35586b6804f2d5c26286ae802f0da400b80270932134c237816b09d5140e1ae865489d7134c57d44c5898a1af4281892d0d761a8c35a86c1141210cc27546ab96b21aea268c1ff1349131626286ab09a21b42262c4c5098e1ab25acc32f0d4505ae2d8816a96af140c2ff49d78b62126c4eb4a8f896a122203bca8f00ed2ce62978b388f0703dc47744f582ce1e0a0f4c1e90a7a13d2537c22713d1275e0b384748ed7059c5a640a981521a3a1d1ca6f074516662cc876a924b262412089788bbb249448c8225122100ce01985dc939f275c11e89ce91fb124c0b7451382f223f203fc19100fd0dd601e837488e3144c01e846508e12bce16d82a882830504579447188e2056a5aac98312f608a44824b53894e12f451c4b5183ca078c0bf863681330d2c17a8098969f1a1c2444897917622e416f8896863f0544234431d863a0c7a5a6c5b10bf92d2e25081aa88e716c42394b379502156a2bdc52f0af5177628a85dc961306e42e08357064d27762788216924327741d5892095d3147c2bb4a6982fa057427d4a5f87ba03aa51ac1f503e60caa4ffc94901ea24124e5ca330179264e0c1817f06b50e461a98390877f2a041df8499071d176e2ed855a92ef00fc52f83728b5b16b416289ca91ff021c046878f80521e4c58441dd83ba23fa2cec50f0b8616a414e859c8b670ff450a804302e1124627b85450b6616e21f9c17103550f6e1ed850e858f01bc10f41d7892210fc2c9867f0646075a062c0c5019600a2111c46514d20dd20ffc3070616264a074c54501d2088c0f3c06d091105663c781fe816703e44a4400d858e079c28c820108ca0d9c303860d0c1e00342fb864d02b202cc28941fd806607f404041978a2e07fa0b2c22703fd057e17a81968187023c24f84d306f204442258165079a057c1f980c31469055e0a081568ed70b344ff444180221102261c4c10986131c3b541c78362071c26c4441814e2cda0fecae903f9072e0d881ca82131104547810892e325c44bb4b49849e295c1094b47808a1494105457b859e15ea5a2c059005a03d40404aa1814e098a349c1b90b8217fc349832695172a2c550818903b511ce24d8472968707040ac4ac9845a2b225a0c019043d2cfe01a81c1016d2cf604e80b8967726fc4e48231137125de4bd897d048e26024b8c971047a08e44d44971933e09044cc43a394760e8a220c4c3087a136203bc44100ed17761d583728b5b25dc161897085d7131c270418d831a0baa2b8c1830cb1159626284d8870716b424c838288cf122c233451187f21592056c571015907b617283130a221774131400b83da002a1f2c18507c92ce616585990b652cde586827689d713ac26c463d8c7a0652553c5270b6525164a2810112c9200622f845d054917e62cf8310894b17e42fd80ef0cce12923fec3d9154d10be3fe842f10011ff621f87fc91fb01d459b44a5950e129447e45fd893217f259bc2f703312cd61ee80ae966711142714b3196621bbc22288009663110421f86f4960b07d45824b2f810e285a320c3d9084511c62fb864a88cf13042334385870a11c22c0c3d90b02190203bc0770215190628785c30c8110be21f842e8ffb10cc3fe4b2d86661eea0d3c17d02ba069a404c3450ba910be2178808965714a45384b29809e05c2593c66301de2824387446d80a211b20ebc43f09c5052e0ae814a82cb127c0b281d6964b245c2c84b238b12269a590c20304ed2c7e1178ace963b17444d64b1b83ea07cc19047e1866e1fca33ac33f0fc10126024816c888f111c33a4b0f866e1eea53dc06b14f506ee02f8028829706ec0a5478d94a6103a134cb0f0dcd098613e878c814b012c052826904c12c663ee8604962f0cf42844b158a2e0802336c51d04011426198874083af0e0433681d70a1201523eec34b0f71105620a84888eb31d643ee4b13867a0cc43aa434986921efa588c33d0f620ce43a84759865e1d623eac2810fa924b61aa868e87e70dac496434f8ca20d3c1f94b0f85021f62525c07b0331272e16089ca884f12cc21344ff89ee13fa254c053149511ee23d84a88af7013c10544fd89fa142c2bd44a3843608740368a3a815b02b413143f583de07cc13b43f187e2128c1fa45658a5215942bb4b0d8a56082a523c5670aed13fe27f857684df14bc1378a4696170b941544b0984b20c9a583c52f04152a9e1cf84268b7f149c55385bf0aed288e2e08a23064d2c160f782d096070304063802882970a6c0be814a9603) (ReplayFast.packedGroup 6 0x24c0d0805f10fe03dc42741278072027c43a88670abe094c30e8621146217b41b980b9074a03cc07b809300be2132091c1ef0092146401c8001013e149425b84b505920ca4091830b11a6157c129861d0c4228c42f6837301720e94079809703422202091c5190072027c25984830ff2048c1d283c706e6107c323864f0fee28f42f782550172157c21a88ea824713fc2ad40a387ce12a2000c001111a29b4051412185ba0c1c52884da82272c7c117862a8147028c45381130002223409082030f4e0d8c455412188b2117c090816d0242028c4538839000222340f784b70966116c22f8865038222ac1b1870303261ccc412887d045a225403180290122045405741219072048443281c10146229c22c848508fa22ac0d583630eca1ccc12388b3154a22bc23285b5116d048629b8001111a044c05188a711560d8c25a84b705920ca441282450f45044e000888d08b2117c59481131072028c45388ab06c6219415c81c10ead044e0008a7f1119033622c845f1651028e000888d04e2028c4128001111a121423e8113041a21941378839038222ac0d58193019a1bea089c8b702260004446804f08fa292429285b882270004446845910ca28b44578465022622cc57b87391071044e4328001111a28b445784650146209422c848308fa153c1d583d10f510336119824b112a13e445940a3800222341388001111a11f45768aef00fb14bc2dc405b8a3e156a024c541014500ae22d845f03e2018c01484b70966048c0488117015d00064558001112a01f445383630472012401586090c4e016c14140a388ba116c28f8a7280b7229c02d8a1110a9016e07980f701f603fc41c8825116201040318ae6805701f44538239056e00ac0fc4049805621f4000889500b62094031807d114e08e415b88b30a2e07ec30785ed03e2116c22c845f0146011c02483bd1656176401488b107ce20e404d81050171028e02d882500fa229c45981f7115e028c13b8af08147010409089a510ca028c1d283a71162101422940a380fa229c11c82b70a2e07ec307864d000222540f8845d08b615541ba88b5116e152453a405b916601f4453823903ee11643c0805b04ee0eac2ec88ae80fb000444a807d116a15240f8845d08b611f42b0850f0a3e149c2dc40818ac2160a03ec2b70002225403e88b30a8a2b6410f828d104a003c02b80f3006208fc0fc860f0bca21f40408133024e0e9445884e7075222ba03ec87d051a14d4120812d026601f42c288b080fb145c15b88250062065c308863f0aa5016e01882b7047207e430785e5000222542aa805b116a2acc42a405b80b203ec0404049808e1164529403b88fa16e2000c2b70002089c22c803b0c1e1794024851d0a36145c45788b7116617645528839104a00dc02d8557010201f41d2819308da2192024c0010092028c35e887c8147089c01d860f0bca0594457803f02e220e42c082df115207d402481bb104a016c08980a30002229c107887d03a21014066404990fa05c441c80490082089c01d8165115e00fc42a8159116a160416f88a908ba0b6c22f82a503ea181c53181f708b6269416c8ac10a6615842a5404980760594457803f10aa01740b888390c1e17944128049042e03ec14688a6842f089c15e82ad00f90126113845908be03cc15e807d10ca0644024420f904a22bc241847d11620f341d481070dbd044e079811301020ea4458417180760594457803f0c1a18d4000822702e20b6c180417190fa085c0fb817108be117410788a9054a0b64021845912e505c60fb8227000200ec0b288af007e085c306820f115218ec22e845f02e2160443282db03820aa4182834106c60e2c43e4581844e000401d8165115e00fc3068635060321f418083630717229c35e885502b2174445a417188b2117c02182cd02e1083e10784b7096a116422f8485051e0b7c176832907162194021816d0a6f068443e438b88be05340e08aff0ea5085e01d8165115e00fc30785e50bda0004113882500b6155c040887d104a0ea44588557016200fc0fb8459042e04cc35e86e510aa0dc459e421784ee1e020b2c6110c7e183c2f28001044e116422f8165107200dc2c082170c2a209210bc459154a22cc29b838b042e139e25984590956139a1c5c459077a0ffc1c5461580b6155c15e807d10ca06440b6455781ea155a2c0c001044e011c028882510ca016c0c982bd0b02155e080885510fa1af445344e78f1a0e2a156c1910da2219210bc3a50aad059622c85d8807700ec1138459042d0006113820f08b2121417782ad000218543048165042f147445785d9156220e20b2c0010c2a1824242820f05de0ab401dc165005700ac018803b104a21944d2887c8003121410782ef055a22b4170822708b226dc1038607000228a410b88b309ce059401f8031115e2a944124001844e1164000805b02ca065c412851d11662a9445742ad85560ab440088a8936f22b41708485041e0bbc11384b7096a117422f82b7064e0aa4454830705220a4c00389dc8377010422d845f014606ea4d2c45908be25ce0d0816c8da3116422f80488d8721b40c9882c8d83219c0c98826857b08a401882bd03262bac0b246bf867a1f4235ec11b03a2078a2d6c5ad05720adc15d89728d7713a412a431b8abe2b3c52b825286330c6c18c46b7828e)) (q (ReplayFast.packedGroup 6 0x12444982311571017604e80f700ba2b0417180b9050e19cc10880d901b614fc50483d7085a180c208407f8a922d04506405b800e00040f9856d00b6002c46d886b08ba116c0e08737040a143c2a4807f1135016e22e845b0a821494287400b8016001c000856d03e6117422d805b0a92143c102852f15ba190c12f405b8016001c000856d03e6117422d80a30a1e0814292805b0f01028e2a0805b00161e04003826b0001016e11682471141002e00380010ada07cc13c82d9001606ec29985490d5a016c168800700020aac18282970626028c0ac8861111622440e082e10e5d028e303860d14c618ec0938ac9014621b2093c86301470d8c0e0834080b709e4003800103e615b416c800b03761524356853300ae0aac55b805b02b2181c3078a630bda028c56082e30382218a051c84d06c60704399405b95a22182005c45d08b60d32003c00b03ea001c23e805b059601242dc405b800e093413c80b105b209dc2b085270af1015e01b803510c100ce23e8a668017001c0f5809f049a09e4058845d08b621a40e0800b119e041459f85ed0c5215840198277040a07bc28780490a92234444c858b04620a1a019c69f009223442c5873a801707ac1558869000e1a0c46581c1006a027c058800b167e17a4518824d00ae028c22583e707fe233402d88d1006620a4097888080b7150402d40a3849a09e405188d1009207bc13b84fc814728ac15580a3162a223a051c56108ba116c0f7852b0a1e152444c807f84621caa02bc56104f2117422d86d50d2a09dc10280490a1e1b4c468854904622262005c0f301ee215c44081d10d19001e0fb81eb013e093415584b7096a115422c80071036234c4348329158e00d40e081bf0c42187c186830f0bda18ec05e83e70952233446482d507d20fb41b1859f0cb60d0c34885ca800f07dc04f84590596001c43588dd11be00d40e08ac70c4217b405e83e7024e12a446b40078016001c43a88a3038208b43954007801607dc1b182cb013e093422c8ac70c4228f42f6862500fe015c43188a5114200d40e08007014602f202bc1f706c6027c5638a3d0c4a01fc30e861703f6080c12682ab08ba117c29e822d163e084c55e8abf05b603cc082805705520c1432e887302862b9c43841fb949a21ac1b187a683ef093413c80b104ee07dc526886083ef002c15581eb03ee027c4698899111e2b1c1128a0083ef00dc0fb860702b207e4112889a83ef027c22e845f14c628f456388dd114608e4554824f09de0c145798212801707ac005836310d623241b188dd038200d41b1809f049a09e40588459158e18842f680bd07ce07dc16584a911be049c46b41f784ee1cda091c51b0401002e0f5809f00161514091887510e62b1c51e862500fe21aa091c09f05561a0c0fb830503f62b1c0918a3d11a2189403f88c883f7117422f81fa83ef0aac32e400b83d60aac00581f7060a19720fdc8d3161623920fbc09f0246234c56386210bda2cfc0808ad91051048e0e082ab0d0600d404f824d08ba116422f82a905ca23544728ac70c3a188451e8a2b0bda18940ac8b3f017a01fc448810107ce238c165882d0952239c09188e0801707ac22e845f10d207dc154800b05ca0c2443641f783d621a414b821c8017027c43a8ac7147a189430e8a2b03d621a412682ab08b221ac0ac807f10c221cc16588770016001c552886e83d7027c12684b7096a0a3c1858329037e21ac16a836303d621d45638a3d0c4a01fc2da887283d70c2c25b84b5049a0a3c19481bf10d62c1416a809f037614cc2a0854910e6218c12382df169106fe15581c10e62027c127865d0c4209ec56941bb88ba116c53a40a3814622720cbc2311125056601b823903f101fe123828480170d8c242847d0356002c32e881e8017040412287090c36064c43a400783de012400081230a3200e41b3809f055614940f5845908be0564005882b10d62374080804f0592157c56388c90c3a0c2c2cb862d0bc619c414a8533000e156c1d2807f02d9002e091800103de01240ac809f0016050c0808197059221d41b18abc832f048c0f780490002056400581430202027c25b84b506520d8c29281ef08ba116c2428abd11a60c2c52a855d0a1e151417688a305be1e520a1c001096e12d440f82c9065220a41858788801707bc02485190072027c155852508aa091411688191062207c411855f158e0b242a283630c3a188c30f88290c5a28c4319863b0616165c2ad85a506820a5400585a7074a17242e381bf028614ec29c846306e60fa423d41598b3e119423e8485029a06ac04f82ab08b20b540e086830e6a1c140ac882b11ba04040b8cac7148a2cfa0acc459048a1b0c11682f710460b943ae41238246049e232845903821d2a091c1ef00922bbc138851906ce000404f81eb02460f9c1f58127118a219c460855f05920f1c45c805b0616165c29985e104a9049e0ac804502e20b24093887082e3000404f8ad5158e187430b86230abe07ac0b884f10b2e232444c88cf06c608b41e38a55042a03cc02b809282e319c40f48533113e05961e3805a82b307bc02488eb024f0f1c27f805a824707bc0248aef04e2011428c803906de000404f80b1055612cc25581270592048c20783c700b615140ac85e90bce18b451e8ac711ba234c451830b0c71056605c80f3012e) (ReplayFast.packedGroup 6 0x16c40b3876b13ae02d40d2401796220a2c00b83d7024e2a7c3b5805b02ea0ba419e81b1098e1f7423c81c901de198c26c81890f6e10ec3f641898fb20d9421d87a4824f005c1eb82e9024e0cf438a83490c09049e0c681b1098e0cf409387270e3e0d2c23c83650e19049e19e8b18802f005c180405b893216c40b3805b13ad02d654d85b880b71dac54e401780b6049c14d833d0932116416e85ff16120f5c035848902fe005a035c06b083a06fa00bc26905ba03540f280170fa202d437341858b860f6a00bc357140e06240dc85c1146a17fc00b818483ef10cc20984d8830b0e0c26981d50afe297a093c301051606140ee81f706be098409342e394362c22130c343067a1ee41a886670bf623f43d840278842009a0fbc3d703ee077417141f78bfe15f435f833d0fb20cf41a886690cf616c424c843b04c21a142c841d986fe11d20c2c05b030a077414d876b03b106160c2834d0516076424c8b4d029a0bac22c818b050e07da175c30d09260fb2145c05b0535061602d82eb030a126414d4185861e0d5c14580270372170451a85ff06be2c240f68a1b0b36151c14d8459091206240c28687054a05841c2430f819203741ee825914250a2e071828b07150bae02d829b0b8206e422c84d3097e29dc584429f853e0b4a163c4b703b50af62628028854324f4235429f8c8a0b42143c48914760b1a110c575157507de1ac8af882bf0d5c0dc832a81330ecc1d140778a02101202dc05b067a1f6202dc3d70132016c0fb81e300ee11840af83fd0b66051c110835503b101de180878700ed07de02d83d701320c040bf848b099a1384334867b0cde17cc25083570bfe1a8c2be80d5050e0a7c22285910216153c03985b903ee2d2a14fc33d0dcd0a1e140827d0db90826140827d0dc1026602d83d701320c020fbc14d0bf1076619c82868133077425084610132057c0c1835504420bbc14f82a109220af20afc48b099a138433180ef02be06c450187ab067e1ee20afc77300d21dea04cc78703ba01de24584cd09c2198c077833d0ef628243dc406982aa168a02dc2e305d601a402d81f680d3016c0a8848f00d20d4418786670bf6057c19e877e80d302643bc405b83ca01dc1f9818b06b22d4c25381d9041212dc06a8069083a122424e832f067a09a43fd87f500b61bb2034c0eb00d20bba1f9c151091e0fca03bc1e506ae17fc1b08a07144e05d4208841902a20cf43eb865f05ea0d7403b89ac88230d5c5038189144e06fc58444058a0e160a1b8c5590b050bae175837105c50fce18683ed86a2199c2fd832f02be1eca1b8c151091e0dc41eb83510cce17ec0af833d0f710f5e19e87d68717038c223437186020d7e1ac818b0c6e17fc0718081066b1524177430d865e1ef2175c33506be1c1c186848b164e0baa186c1b10e3a0d2c186435f866a049c0c6834d865e0cf43914335866a07dc0a8848f0ef20d4433385fb02be1dd20fbc33503ee0ce419e877c83ef0cbc0c681f6866b0c3c1a183350133026419e87ee86870ce419e87e4866b0cbc0c687bc861f05dc2818604831b0d540c6430d8e1e148438943078876163a180c32f03ed049e19c812685d30cf43bd42e3867a1c5216ec3570d450426282850b0b0502d605a8108836706cc59942d7895e12e4207429b85361d2a03ec52500f90af610f8ad9001e0fca156c06b01e1032e0658b2085371f4c19e87c68517121c31b40a986ae17040dc8487090602a431b422b84562462143c28b050d0a3e199879685172c4c3ac41278e320cf437e40db824e036c38142878fb61f8c19b8756850b12b425880ae85070a6c324427b88720dc41f8423b84f6255411d88f484f708e412288f084bf05dc40942538022137a127c279020e03ec4a2423d847a24944c2423d847a26a41138980847b08ac11a897c844b24041158902831b0ba449682970a92063210bc4450b25085651d8ad88427084c4be82c112d5084e15b82b912cd063610e818d043d07fe26881ff0612263a108c181165d083e269849908dd0836106823f048a2712106c9e9047627220fdc43b0b1907de19e87be838f03540e3401380261adc16941ed86ae1a5a0f5c2cb160d06fe05380ea837706ec07f810711f106ee48280fd12b9065e4ce8909020225320acc2711459054e04f82290635053e24c8488828712741e6412782aa053c392407f824e01fc19b85c10f5a01fc19f8127824e1cf419a807e824f17043a040db82a61d9206cc28b0b9501fe3a887b10b820ccc3df40778f6e1114375405b80ee131c300400b83a204740f1400780b6002c003800103e6117422d84830ace01fc06d82d103da153406c40db801612d42ea40d98a1e028e29382d880ff016c2da82d880bb0c1450f405b800e015e15a80008017015c005886a80af001c00081f300b6015c55980490016070444d872b044a065a02bc1c100ba015c02d8007000207cc02482d903761524445823d1141015e02e805b00ae001c000856d03e60aac22e845b01460b8c2f485eb145618ec558888b0a9201fc28783050a4e0d0416b835f03da2242051c56d03e60aac22e845b10a2214c0fc854900fe183428783050c76149c1a082d706be07b442d405d801615f402d8057000e00040f980a3044a0aac0fc86090c4e183c2f6860714c617c402e88588147214417185e90c2e)))) (q (q (q (ReplayFast.packedGroup 6 0x6de0db8b3484eb0ac42334029805209d200cc01904e90e361e28274818b031413a4011802209d20eec1dd04e9088611082748197032c13a438b888209d21a5c34b04e90e1e2b982748407080c13a427384e609d2136c26d04e90996132827484cf099c13a437f8aea09d2102c20504e909de13b82748183030413a40c7818e09d212cc25904e90326064827486e30e343e54029898a00a2062c4c50189039626280e483bb13140ee40bf898a02fa1b4c4c5169d0886262822086b313142ce434b898a2c0a0c3c4c5030d0cd62628792836b13140da432d898a2962192c4c50a950c3e26285c2860f13145054301898a143a17bc9eb058626fa178c3a50ab5009645f893910cd005601280150042007434c85710d4d0bae00b869c85d31ae400b86a085c7005c35242dd87ea09d2166c4c503e629e2151c2eb0e790666249817706960bd4252819885430e9c49b428f89861362145c5af00fa0b6206cc48b0982036213ac3e50e6d096e396825b002e0a3a061c0c3031309d421681890edd09d640280170ed9030e21980c30876005c3b44269886610ec3e7426186fe1e2a12dc733065a1cc20fdc9990492241a073c49507d9036606c80e68053170c3c98029064a0a8c14541f792762cda011c2351305006625d84b104ea103a008c0230032004400f81dc83db10cc22286d883bb2c6c3c741d5892605dc31e8a86837f16ac57e4195887607ec48b856482eb09fc0b0415f951e1752035c163034a011402182d880cf0e0c0ca80f300ce05fc0af82dd0bfe053c0358b0882bf06541c1806701e60b74178801702be05d42ff817f123a052c0f68b090bbe0a740df80e514b2058c10180a2837f128450d81bf0a82017c2dc82cd1695065603382f1032a0c040bf84c7002e077416e85ff029e1bd406a857d083a0e4c0fb86f0832b019c250817f05e2005c180891d06ae077416e85c102be17fc0ca86e50dee01a4374814b03da2c242ef826104b6285c0b182cd01ca0dc42dc4195802e104c03382f1060212840bf84c7123a077416e815f0bfe1bdc3778b3101aa15f452e84e1067e122433186e908be117432983950de22964072818580fa16bc0b182d882eb005c3e387af00d21f320b7c1670b62275c3b58680818710ec21986cb0186200a0b0c4dd087e1544592407f90f2089c43d4067802e05bc174835100ce124c0b0406780ce07941b0817480cf019c0b7801705d2124c0b0835080cf05d43c280e300ce01fc51c835903160cd4171417582de005c59641618cce17ec0b0416f80ce0baa0b0c16f0f69050e00b87e11015049e00b84310fcd019e1f28383161209640f6829d0b820e440dc835715160c1400b815f05d20d44334867b024e079416e85ff0cd6019c0df806b083615f42408175083207543da8143053616c4269818508ea058436786c90d260c1a0c2c3690d0e0e1c52c414386a2199c2fd86650cae124c00b815104d219540ca836f00e6050c5988b1d05c2261a093c38307ca0e4417483f3030a0c1400b815f0bfe15f415084990b620d44334867b0d661e84093879b0d0a07ea150c17906a219a433d86670bf6124c00b882f05ee05340cc8b4d0f961f0c183824903f506161f2838305d20c1400b815f072207b414e85ff07e61f1c0bc8151105e0d440a8865508d6167c2be86690cf6005c3d0818507b607ec21b854f15461e620c2c0170d660d4424986670bf605440ca857d030a0a842a08220830b005c3d083510cca195c13486690cf611fc24e838b085e1a243cc4127893216c422c81b9061e17f4093818502c20e845a74431866e1faa178c33705e10e0e00b87cd002e2c3a0c2c5b108b2134c1c18afd03090f9600b87a682430abc0904027804e0f92197c02d065d04861ae8120883f0bc43a8441389161ffa0fac57d101214820afc1f503e6057c36344118b5228da202c4c50b790ff6123822d1311076624b81d887e7005c3da43ed85ee292a1a3c81d000e209a017c02f068d0f760c182ec817f196456180be87b71fa417b879a87af123c0a88194877f005c3a043b3802e1cf21d1c0170e8d0e3600b874e870b03fc08288ec8207040c4a1437f802e1caa1b6c0170e8909ae1358a2c86d705dc2498a2e86cb0d9435440ab8ba602aa06bc81101ad0d9600b86cc804f0dac1b680268313005c40340478786011c2ad84e7152a0622036c5250a8a2b14037806c815712fc18c80ab14190d7e1d2845286ab1b8c00b86d6814303ec050434d80c2198219ec04506720f1c2288093067a1ff20edc17f03b50c7e3e480170e9901b603685da8347027c1a1414f88b2053a0cfc1a3033e1222067c31f0e9d02fe0c382ec8177033c39440038176000c05f4349874a0e321a3c19302ad0cf602f833c86730f1c19c404180c60102092c3bb14850106020812515cd09c6295827115d90d0e01c89cb06e50cf608c809286731504497432f813a03d405b420984121f54406827f0f3d082637c82090de50cae3a18741068e1cfa18fc74305021b5a186c56f1541035e21888150872205a067c6d701ae1d22056c567015a033c1314301802e1eea145c5c305150bc600b87cc85d7005c3d742e9802e1c42145ca7d064d088e01e822282bf17040af4269899a0c7a130cb1b11fd07262808490831313dc1df416985e227fc07d8782824f05a41c240b58942) (ReplayFast.packedGroup 6 0x12a40f7845d0442014c13585d9005e2984298847d006615245338001096e12d4194802d000e20fc090884680670094530802f08b2176425b804f04d6000425a848500660ca4176803d0412001c082883e8067009402783c300662982027c02508b212a40f7845d04420ffc241847d0ab20f4a01ac57b0b7100be0ac8024805b22e4433883b118a157c159402580ae121403e8025059200b417682db05120814167804f0556032c0f7824d00ea00bc46f88c90b2e29b418580350526012431788dd0c3e1aaa03ac8c71172165c1858a6d052620ec317809f0c3e00ee12a855d0aed00be03e8025059200b416782ab05b6013c0f7847d06c600ec53685b9049a121417684b70966117c024854511a628842af80af017e00ba01dc36308b2117c18582910c6205b40c88302805b0ad40008a6d005900d6241847d07a20f2c06680631522220a016c1ef019601f401282cf05920a24016848308fa2bd41e884ff15bd00be4148857048a0282016c03b009200b41e3802f107e235c46f88c91136237404f83670a32165c2af81e90c462b1a017c075005e00d441b4075896a12dc1268329007b22e444b830b024e1d6a01ac4b5096e09341948363005e226444e889f06160fac3f8402f86c608b43c5402d805a20fc45d889b1056237404f822f063500b6017802d107900be25a84b7049a0ca4185802f002e0d8c44b875a805f1e5c3f3889705be0914411402d917220a444c88d302020d8c089402580fa0094242803d142e00d416582ab096e12d4068802d04de000419488bb10ce22e441386c106161c84384801705e601d401740d1856a12dc03e8025090a00f450b8035059612d40008329051222ec43388b910761b0418581c10e0100f601a807d004a0b2c15584b7096a09c445d8867117e22e401e82b514da0004194883b061607043af873105fa0bcc0ab8075852217d201aca6d096a12dc03e802505960ad41948001006a001c22c8485107a20fc419830b06c61fcc3af879702a20824123872105da211c0438ac4806b01f400384b7096a12cc24284ab142e00d4016883f10660fb4122836303261c2a01ac4b5096e01f401282cb065200042428a17000e12cc2558a6d107a20fc41983ed061609140c98708804b29b4012402d81960342012c07d01960e940f7845d08be120c242847d006a0f440128289068e036c0168833108620ec1ba80491532191c424800114c628f42af8b1f0d56094441b883d0bae0c1415482e5108100b606d82ab08b2001c0168867117e0dd40e0864b0c9e17dc2f7858702b6002459f80750e69036e4258007118d009603e80db0512009206dc279028100d603e83a504e2036c01a80250283068c003884a806b11643b280350ec20cc43b8403588b21d941388035000e0d8c41f4035860a11643b282ab1076231c43388bf06ea00d4323864b040e17dc0a0815b11720a5c45d82f50eb9036e03e8271096e12d422c801701b6068c15a879d02860ca414b8209107607044334209800e20fc123822d108e2b8441b41a3804a001c41984651085033625b84b308be021408c80af057901f623e80cd008a01f410540db90ee070442540cd88fa120c1e885b5019a036c22c81a307660fcc3ef40db88fa120c1e885b5019a036c1ca81a3834621dc15c88de83470aec162886a81b703342428a1703c203342428a17056a000406d84b7096a117422f832706520d4c15240db802e117422c845f054e096c06d83f70fbe0e4c0a8830b10d1036e00b84590666036c39082fb10d5033e3a7827d0e85032e06580cd08b211740658aa7019e116444288890536217a065c0cf051207bc22e8221056a100c22583a50906121423e80cb041213ec2ac81a307a1082622c845f090a11f40b682cf035a0cf415f4121848e0412067c1ef08ba0884201844b090611f406783db0ab20f42067c403089607940c881e314da0a240f7845d04420ad41f3845902422a9c10480cf002e019c33a880e8413219c45f88c710760b140e084708243078c0f281ef096e12cc22c845f08fa032c2ac82110b720af459c80af03a2082443388b9107622ec45e81c1024108261048067019d068e0f2888508b2117c022833d02da221c42f851514da22141f38835056a00040e081a2880712cc2558a6d081d0fde1d9871687eb092c27543ef85b20fba18bc317062a10321f7c5ad054507b61f781ed086a1dba1f9c88510be119444443ef83da1b6a1cac3b30ead0b360c388f705790abe21583ee82f314341f940bb81e602ea073c17901cd00be157802e849f00fc336409781e6025a0ddc5090ea104161b187a281ff25444da8105134503f602f82cc81670e540598941020a2572059c0ff016503ee0dd899d12be03ec48440f981fa077c12780f887e70c9457e40f981f223ea081c33b054503f607e8102852328f41038291052600242798254870b0cd4194424f870a093c0ef43ed903a12fa1c2c24f0709011e2918046812b0e9404a43e5955616e21edc1a103c90e4620285d4820f08e449540f981fe03e447940fd81fa0e42081c945020e040a1e2ca8313f909261068249048626fa14dc46505350e8620183f6849309241064395933a253407b895e83f307e440384350de507e622284330de100c601881f887271d5400b87da8723093c4a280f512b10ac62c9891709c5)) (q (ReplayFast.packedGroup 6 0xaa4142843c826b04d4116898b0b12261a09acb231355012e01180e900c609dc5a3804505ba046414e807505e2150c036834d009607b415e8335141e2cd42264095812a21ea07ec02300c609dc022806d033a2a0207dc2dd0a3e15042b08613060103a64828041120608b448340a5925a0412031c06300820ad42ee406380c60294063c0990cfa25f2052c063013201044c24099808202644c1823912f10266116822712f5018e020807500c621ec43f8095845a220a03ac5b70045018e0118b47008a0104031806d00ea097416483dc80eb008c0228b470a4a018c036804b05e21404540834d033a01d404c406d869a0252031c023014a0114292829d016603f4036814500c501b60118b47008a029414e80b301fa01b40a480998b6a0b52036c0230a4a018e0fb8022809705740be81a88083008c56a80230a8a2884011813500c601040368525009615141b882f104fe06fc16380c103e20262036c023008221fc036404180461514020897b133208fc56c89048083008c2a28041018e2b6403140c79422008a020c02301f6147c13b854503e201041b882f104fe0b1c0df80c1018e026609e80e9013104f64108245110503ee0118545142209b409a81650165018e07d813c804725c401181fb133e26641258905008a060c0318a6d161a252415582b515ae263404f804505b60f940f5857b132e2a144b482910bce2cfa0fdc02312e229b40fd8363048e09144a7890b008a018c3a181c1042a25ba0fdc971004626a40fd818314da252c15a8991013e018c0228acb13562b1c31085ed167e25ac10ac57b07c9008e01183fd135208c44c24023933e008c4cc4183830609fc1b8418392e201140318091012608ac43f8ad7030608520ffc1ff064204121aac1bb058e0bd21a3c2ad068d03ce1ec80f2814712a40518a7086a70adc4f3434f8942246a1a5c1d909110d1e0e382fa867b06fc0dd81008667040426482f481e706ec210409381e6024a196c0f306bd0c3e079830e812303cc048431b81e6113a075c0f301d5078e07981e2851b03cc14641e581e6079209fc13f06a904de09b8354827b04f41aa42df85be0d52163c2c706a9022e0458354810b02141aa408f811e0d52064c0c906a9047608e8354825304a41aa413382660d52087c10f06a9047e08f8354825704ac1aa411b82360d52096c12d06a9046608c8354825f04bc1aa413182620d52070c0e106a9038e071835481bb03741aa40c181820d52063c0c706a9020e0418354811302241aa40df81be0d5208ac11506a9045e08b83548187133c1a7407583e601d201ac0c3006900b6039802c8067153c01942198b8a0862108c48b0421039e03380e681270e94049430f874a1142186c3a507110c0e1d2838e82030f4c08042fb8796040217ac3cd02010bb61dd810085d70ef408042e586f20402171c37d02010b7e2258100858f1124080408b81160402162c3b502010ae61d8810085670ebc08042af86f60402156c55902010a9e1db8100854b0f2408042a18786040214ec3c702010a6e1dc810085270f040804085810a0402043c08702010236046810084e3125c08041d9873604020e3c399020106fe24e810083470ba4180416f8e36005c37f41578d36005c34c411185c61b1206bc2eb0d61030e06180d681cf039c13882a281cf039c0b3814b0936005c0d187770f6a05ec35c845913ae1dac05a847306e205bc1c0819303c612b4065843b038e055a073c1a3002e1ed43bb85c1037e098400b871106a2199c2fd86650ca218141a286b9098e039c4178101029a04440c985b10baa0764305832d06de0abc10441a3883e06340d14271867e107a137c483084d00be017821e81f303e409cc13906a909ae0a889e6817f014c19a80be84d30cd42b1815a84b724841d383ad123d09464f089df0752248a105c3cf0202094412d820b1251096e1d383ad124d09461e7810113e624ac1d489f0849b12141634249849226ec11989c6849308fc11489d4846f154413042358ec610cc3b3422b893e04020adc301061e056a014cb1b005108362da810784c2013e02783f5041a041c48a406f80de050a0b5c16b020108462608a1c841727bc1d589f284131d2400b87c4840b0f44080418984d206220fcc28114c9061e29381e682d316e409dc5af059e079a059c13b01660d5209ac13502d20d52074c481030e03a2091c2c3024507b62508993091107a61b188d883cf291c13b40d98b76168406c41bb872e04020d1c33f0545064e1d187c2812f0e9404b416d82c60af20adc29d070905662728260805b2a5c121802c800f11640038a4082af0af419a834b04b202ba047c08f02010546119824513a1050e1e7810082830f64093c68b020104863568260822700f400b81ba820b0efc3dd410186da1f0206dc38b055903460be815d0355033e5528b4d153503362e0830c819706041a681aa804b0094065404f8492013a065ca8d019608ac48840cb84861aba05fc4ed16550286067872a80fb00dc1e2407585520a9412c8203057901be037893513ee0eac4fd406f80de24cc1d689f880df0ea4150405789a611da012ca8d04820092027c931155a244201ec7c900ce1d0a01ac1ed002e07e2019c3f5049100be03781e6805b08dc4bc4025846a092c4864007804a11f402783c3006a009402783c308b2) (ReplayFast.packedGroup 6 0x4c2032c53100a602e400380650079011e130809703de014c0a580070b8204ac15e8531017201841ff804714f603e2023c37104fe01ec0238131888615444f9412b837a13b208fc53100a602e40f782bd030206b403d84f50605025e144809700c102fe0f2802280cb0dc4130844300f20ffc0ef406180ca0ffc064828900c204e2032c0530a62001c0f78065017204ac53d833480cb0984032811f023a008a032c061019204ac0dc828903c204fa030c0bf00a607bc095833500c201940a7412b800e170427640bf8b82014c298800703de0c0c04280be81ff17a42f38a2b147a1aec10040fd8286096c1284021804203aa00bc01715c503ee00b8ae481eb005c11a407d802e01f2050c0170141005600b801481df005c23840bb802e02ea074c017065d039e00b834281bb005c19540d9802e0d0205bc017016d000e00b8002818f005c3ae40258b6a0092062c1bf0911030e00b841f072a0cec3a140bd8886079401840b98456126c18140b3802e1d0a04cc1c7151d025e0f2804080f7023403d4093927e0d6203dc087057901ae0b18203041a0b62034c181010606ba033ca69057a058c04481a4807b06041a54017802e1f2401e80930f8d00f600b80670e22128400b87c9007a1ddc0d8807b0f8601a41518097140a198c07780670e2202643da8a3f0a4204141a2814b0b8201ac0f1808301120772035c1b100d20a8c502866301de005c3da8a3f020a14841a285c106e217542be80bd016601ac05c40bd8296131c02181dd0106021c0ba826080d717040a583451602032c0e081dd0622167c03540b9802e1ed441a84a3128e0b844a540b380d20a8c502866301de28fc082814b0cca095c17480b1156a0534062806109f5026620f80170f9201a415180670e220cdc3c3810480d301a420f4097802e00f43e480670e221ddc04b81e30132122c0d882e9002e28543e683710f6a0cfc0d98521054604141a281a7035e170400881a5030205b204cc01700ce12843884097802e019c38884a1002e1f2401e877700ce1c4403d87c3012e026406480170f9200f43e6833f05462814334867b0eee06c4033871106e202cc18883370b3e041415f818d0b82153c3da81f50b1902ce03380170e220dc4068803d0f92281433180ef0eee06c4263814d12362d2c3da8261030228fc2908105068a07042e085d503ba15f4101823b02c1026616f80170eee025c24580c90132050c17a82d70a9e06ec0e3808106e20ac413c81390baa03541a281ca8133005c3e6833f0546281433180ef0eee06c4174836f05c60abc1088275029a167c48d82bf16961ed415680d1030228fc2908405057a04141a28010812f02641158096813310fc1b84097812e0dbc04c409788520bd40dd8096813310a424580170422053448d87b502f628bc06a80f3012f0824219837080f7005c3e4807b012b10ec1b8407b802e1f24263803d09b2199432b82570eee06c426b80930f8e122c04a81c3062211a41f4807b08ad025600b80930f8e1ddc0e08371098e13643328257156a055432880170f9a03641f8827b0446030a03dc5c7083d019e00b8191063e019c26381e104c2008c3bb8371051a01ec3e1843b006204c4095809503aa0704477409583220c7c03381e106a2098400b877706e2008c146807b0f8610ec0bb82790cd219ec04a87c70caa092c2c94095863e024e073838280f7005c033877706d60354064809300e601ec16f81368127005c033877704be0a8c0bb83510cce17ec26381d507ae05345a687c6812310d4104403b866200ea03ac1c7020101b6182838c80c70ffc1a4404b888a0c7a018c9a70062181c51e806304c201d4048897f132a090411389b1130e2b3450889b3144a257a018c09112fe00c44d7804b049d018e130809112fe242411f89a680770cdc3a14031812201d4018803b008b102c13b403b812225fc018840b129a00dc03a8995013e0f9c022828d017217a451581230b6a26d2018c04515362424049852300ea02444bf8995008209cc4a6809f00c6257c0368a110062261c3038153147a26cc01d83091639024e048897f05860b044da856b12d90116022809185120102023c047019d01d6133804080db08a41218987142226c2031c0d501ea04da025c2b7134d01164d8897f04c209044d3404184c2008e0118041008a08bc1228984808b008c020898304662662011c02314da026402080c71309008e011851f01d2018c13b8045009621fc0368075012e0bc404984a100c22a0203ac063131a252404f887f004609dc5a382ab008a0b7428f82a5054e0a8414e899b016626741f5805f012201d456389a10a821584192830101fe16542448223033a25a203ac03900c6263404f861d0c4228c42f68373017a14640e089a30af625a2036c04b1292018c13b80230a3e03a403a829d00da267203ac063131a252404f887f01d2008c17880750a8203f44d0817112d101b6031898d013e008c5a382a113360fac01c80b90bd2179c5188a3d06e613a428c825513460b2c542404b804603a40318277168e011416e851f06e2010413f809500960ce42a0856100ea02cc17883250602017c153808f091203ec0a48299057a03740c7404b808202541b8827f004603a40318277008a0b7409a8119053a012c03a82f103fe01b42808a8101fa052412e8083057a))) (q (q (ReplayFast.packedGroup 6 0x1d40404031808a004c22185d1007e000400981f9006100fe0288529060500c601f8030808b030c2698001002611cc05e403f80220004105806f04ce000400880b9061203f201dc141012100ae0088001003b06fc17d4019850e0542008c41f00760dc4009804b0022006400981f90002279c15d802a8033006453680190a9e004c00e81f90546107c00083e71182270c4f389ef0b261474127803f12ee19e4306860f0cae18ec32680d906ee0d74265848d13da021414f402b8b6a27d200ec01905460004009840907f601140fc88c100ad00662a780010026107c008802b0546006413b80ad03f223044ac8593006e19e432b801d13de101c1fc8057811616d4169401d8002279c1f3851d049e25dc306860f0c76193406c837706ba132c24689ed003e0a7a00cc2a30002004c1f382b5000e006410182d7004209840f582c9003a015c13f897512b2276c2c989ef13ea119404f867f0a3203bc06380e701a61254289402b8022000400982ab015602b415a800700322d1c16b802b01f2065c0e881e2815b000400981f9138502ae000801303f20d4a054c2e90579024e049810481330634082409784320412045c31d0209021618b810480f71a3c082407781520412034c93f0209019e0a5810480cb0cd40824049837a0412023c5c1020900f6182826280570c9c08240218652041200fc3130209007614b810480030dfc000804100230a3400940018002004400981e503c6007425e85cf03b5007600981e5061e08ac0f1817f003a12dc0e78489070e17540e38582803b107c00981e303ca00ac0ed40118002004c0f1801106ae044a008c01303ca078c0bf824d03b612f42ea84a10829000600981e503c605fc0058001082e10642ea84b50f210006005801303ca078c0bf800f061e00042e080110041000600981e5061e08ac00e800b03c605fc000801f0c320bba010c22b00260074075803d03b2057a00ec01d0041000600981e5061e08ac0f181cd001605fc000801f8baa02641c8400181ba041400785cd00ee2adc01e801f05520e84000830b119500f6115801301d6011c0ec803d00920812029ca8105e1013618a81048027004c16f8371046e10a40268370809f01a4033404d8142107c2c9867f06462a2418f40298b6a0fba009c01306e20284130855103ae0c7a013c569063d004e0138013000e011401480c906fe0b7402684b5019a101409c81c7011e0a84149848900a615340c58ad6809b009c00983f9080e001c022802906e20dfc1c385d501420194026804e80cb0c64056401381920b5c01485d50192009c16e8065070e0dfc07b802905ae06fc06285b5041e01ec1808141012e0214055808f01160a9c0fb801306d2074c15a81b6815704e40e8813e810b014c1ad8085011e047c527841104a5025e03d82dd06ae014c1ac808f023e036c09c408580a603c4047813880cb032416b8143011e00a4013841f00a61754015c35700c900a6064802706fe0b7401580f307b206ec07080e301be014c115808f023e0404003804505c6101c2a08049071a02ac0144053812e0982015c2610056001c03d808080570324092812b06e2009c16e82771432107c35a815901ea021404783310676025c08282a30b8209641ab80ce804f014c08b80f300560424045808f022e04b41b885d1036a009c06bc31f08660822015c0530116023c0428073005601ec20f838706fe099c0598331067604141518b09125a056c06b836502ae0664088402b837e014c045808f010a0a8417282b9051202cc1c38267020607c456b8ad900560724166848915260b9c1684103883e15341748013064a040a029c13502860abc02980b304ce101c20f81bf020201d424181d906620cec08282a305d209a209ac2ad070e107c05982e906620cec110810502f20a8a095c053024b1504040411f8456023c17a40f7895612cc207401380260fba067c2830579006e124801a818b0d3453d813880f706fc1a3406384b20412029c08b05c6050a027c8c111861614462404d88ba0ab40d140359182217407b88448063078c018402f8bfe0412016c3610209003e130800f051a001c01a82eb05da013a007c00f006a0bac176804d000e098454b802d0449003e01a82ed053616e401a82df0a5a00bc538800f09fe087a017c03505be0a6c22c84ff005d01360038133006a0bb41758106806b001c026805302660ffc01a405387fe0cb2026c04d000e0ffc029852d061a16c410982a280a7001c02683ee806b14a401a404d80a214a4031404780be03aa01ac349009a079a013c1e10061001e5308289008e12a4013853100a60d241388007016a16c401a81e302fe01ea01ac047095214c4029834904e2001c0138a9f0946059c2d882d504c207bc0478b4b01a20afc0c082ed057a0dc405080c10272037c01a89e702a2006a013c0b304c203140138289017d031620f82fd05e605bc0c68b16804f09840138289012d009e023853100a612a41a48027024a011c25485b10a62014c1a482710b71009e20f837104c209f40138265066202e65848104804f0dc40f789e7031206ec0718027029d025e0f0802280f7031415985b8808f011c20f806580760412030c04b06e1011e023828d00c1011e04b80070b8204ac030804704c20dc413f814b023e07bc02982bd080201940d0807b019e) (ReplayFast.packedGroup 5 0x22006c517155a01f2004c005013a098415a856704ce153c121802b09ca23ec1638adb023a2abc01e802c800b09b415a82670192145c15a8267000a027407d807d04820bda002c00304ce159c00980190a2e00144b2812f12b9001601b826d056a099c0f98119014e27d41618123002e181c0028009040e017c006897500860af40a389e30b2e01b414a401993de04644b140038096000c1338567056a09b400c801312ae27040308517003a03ec4b181151335007615b89e48033153c15a8267020d000e1d3851500960114133826d000600644ad400380c20fac01c83731466000a00cc54f06de10a41d38085010206ec00e40138a520152000c057063e00fc01181e303ca004c06c80190002034c0dd817f09120a3445d4019851a279a009c261063e00fc009854f0496090400c80d7122500661308013049600ac2a7802303ca0be4151819105e600540f1817f063e00fc02b81a1011a021c00c80d3001e0b144eb80bd0cde17cc08580d5060e067c2e8826e803312840bf805b01460bec20f8031066201da009c02303ca098425082f90546078c0bf831f007e015c00980730342006402d828b017a19bc2f9810b021a03540588029033e00d414689f2806b014c153402991d200a401a4019807e003c4eb80bd0cd219ec05d40138046079413084a105f20a8c0c882f3002a078c0bf831f007e015c0d580d102c6059c05e86690cf6004c2be801901a600040dd80e504de122200cc26101b601e40678483051a006206dc28d1251036601184a103c900a6144802881af0004069800f037605aa011c261051a008a013c02706e10006000832c8147000405140d380020c6a067c00106650336000813a819300040c340c7800205a2062c00103cd030e06b8370817f00041ea40bd80020a3a05dc21706e102b60ca837080ef000403b40ab800216fa048c00114b5022e0008ae8810b000427f407582e60dc2037c0010ad5015e140837080ab00042bb405188720dc2025c58b06e101162c28370807f11141b8403b8b1e0dc2018c00109a900ae2a88370802716441b840118002064a003c20300a900061b880010026001c008844300750046000800700260a340fc80110c82259420f80b3005602ea008c013051a00040fc80070062050400882608063004c00380ed083e02cc015c331005d001e009828d002607e40188261017e00440438acb000d004600880010262004a003c261070e001c2a381bb0b05001e008802b000e1ab2018c045006200440008013007e02f41a78add051a048201fc011000200fa022c0110002004c003828903f2082a018c011000200c401fc1bf067a)) (q (ReplayFast.packedGroup 4 0x1c03d84cf002e041c15f8279026601bc13081430056009a00bc0b306760a8c19885b505a6007c026801704ee02fc09484bf03d2230200bc13305fe006c130401380c601240608021015e16641f1808b0b71003e25080a50516004c007808904060fbc130821b0049004e0c080831695003e1748067057a019403180c1050a02bc2598090800f019c2508047002e09bc00c8129001e04bc174801d0196001c009401d80ce1284023819b02c612241cf80128033019c25080470846109425d83e107be0e741cf80690126061415e40178236037c08a80e105d201ac15e4009802201440df8017011e030c1aa85110011005e00181e0801b00dc04f80ff016d000e18f80b30662003405c802f0afa004400180ac801b02cc0088095099e015c03a8669066219ec006803a8027019415e80df07c2018c0608285097d00362be802e80130b1c0934005800202ca001c0a104da0ad413380030a9e00144e1800f1382002448783ab058e00340ac8619155e0174017400d801e270448783ab12a6258407485e90bc600cc5a2400984ce001415a8003138604bc4bd400584da0014133800312b20024479812f12910026133800504da000c4ac800f12ae0eac12181fd00b2250c08e8948800b159c133854f000a0024009820a80130014133800d0136) (ReplayFast.packedGroup 3 0x41f00020104059808506620cec1518099000a000413982670512098410e800312fa252c0068990800702cc17e82f300fe08f40b780150116013c05a8031012d000605980010022000c003857d0ba2078418f80ad0a9e02ac15f400780060784059833b06620294004807b09420a8c003800b02360454087800f05160314050826115b609ac0ef400f894203340638677038a02841358260800f0044059833106760a8c03384a1014a011c267800f0342066c0b180130152001c16785b901422bd42a78071004e0762003c01101660cc402380a509420cec1518009001e004c0b380310342)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16744 : (runProg 6 (evenMask 217) (s16744,get4 s16744 0) p16744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [40, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [24] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h64 h78 h84 h87 h92 h118 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have good : Claims4 f s16744 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5757 u96 96) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z908 u22 22),Z1982,Z3460⟩,⟨⟨Z164,(R Z6250 u16 16),Z164,Z164⟩,Z1221,(R u107 Z2230 107),Z3845⟩,⟨⟨Z365,(R Z6764 u16 16),Z365,Z365⟩,(R Z1435 u60 60),(R u113 Z2512 113),(R Z4910 u78 78)⟩,⟨⟨(R u107 Z547 107),(R Z7302 u16 16),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1772,(R u127 Z2830 127),(R (R (R (R Z5313 u22 22) u23 23) u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5966 u16 16),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z986 u84 84),(R Z2044 u111 111),Z3524⟩,⟨⟨(R u1 Z206 1),Z6382,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1293,(R u124 (R u107 Z2278 107) 124),(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨Z390,Z6812,Z390,Z390⟩,(R Z1513 u94 94),(R u113 Z2550 113),(R Z5002 u96 96)⟩,⟨⟨Z602,(R Z7340 u16 16),Z602,Z602⟩,(R u107 Z1830 107),Z2952,(R (R (R Z5378 u84 84) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6070,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1004,Z2067,Z3614⟩,⟨⟨Z276,Z6470,Z276,Z276⟩,(R u30 Z1324 30),(R u45 Z2330 45),(R (R (R Z4408 u23 23) u87 87) u120 120)⟩,⟨⟨(R u1 Z414 1),(R Z6885 u16 16),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u30 (R Z1540 u22 22) 30),(R u113 Z2602 113),(R (R (R Z5104 u23 23) u78 78) u87 87)⟩,⟨⟨(R u30 Z688 30),Z7427,(R u30 Z688 30),(R u30 Z688 30)⟩,Z1878,(R u127 (R u109 Z3147 109) 127),(R (R (R Z5542 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6174,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1091 u87 87),Z2155,Z3756⟩,⟨⟨Z333,Z6602,Z333,Z333⟩,Z1365,(R (R Z2458 u16 16) u64 64),(R (R Z4794 u84 84) u112 112)⟩,⟨⟨Z495,Z7070,Z495,Z495⟩,Z1630,(R u118 (R u113 Z2708 113) 118),(R Z5142 u78 78)⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),Z7618,(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,(R u109 Z1931 109),Z3328,(R (R Z5612 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5770 u96 96) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z932 u84 84),Z1987,Z3489⟩,⟨⟨Z178,(R Z6286 u16 16),Z178,Z178⟩,(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R (R (R u107 Z2241 107) u111 111) u123 123),Z3866⟩,⟨⟨(R Z377 u16 16),(R Z6773 u16 16),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u30 Z1468 30),(R u113 Z2516 113),(R Z4941 u84 84)⟩,⟨⟨(R u107 Z556 107),(R Z7315 u16 16),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1778,Z2850,(R (R (R Z5329 u23 23) u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5986,(R u65 Z34 65),(R u65 Z34 65)⟩,Z992,Z2049,Z3550⟩,⟨⟨(R u65 Z233 65),Z6406,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1306,(R u45 Z2312 45),(R (R Z4170 u78 78) u112 112)⟩,⟨⟨Z394,Z6823,Z394,Z394⟩,(R Z1517 u94 94),(R u118 (R u113 Z2554 113) 118),(R (R (R Z5059 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z614 u92 92),(R (R Z7357 u16 16) u92 92),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1850,(R u124 Z2976 124),(R Z5475 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6090,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1008,Z2082,Z3635⟩,⟨⟨Z289,(R Z6494 u92 92),Z289,Z289⟩,Z1341,(R u45 Z2334 45),(R Z4560 u96 96)⟩,⟨⟨(R u65 Z446 65),(R Z6920 u16 16),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1575,(R u113 Z2614 113),(R (R (R Z5108 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z747 u16 16),(R Z7448 u92 92),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1883,(R u30 Z3177 30),(R (R (R (R Z5546 u23 23) u87 87) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6190,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1127,Z2177,Z3761⟩,⟨⟨(R Z347 u87 87),Z6654,(R Z347 u87 87),(R Z347 u87 87)⟩,(R (R Z1408 u92 92) u123 123),(R u49 Z2491 49),(R Z4828 u96 96)⟩,⟨⟨Z505,(R Z7176 u16 16),Z505,Z505⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2718 113),(R Z5165 u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7647 u92 92),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1950,Z3375,(R Z5664 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5789,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z957 u23 23),Z2017,Z3496⟩,⟨⟨(R Z188 u84 84),Z6318,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1275,(R u43 Z2247 43),Z3878⟩,⟨⟨Z382,(R Z6783 u92 92),Z382,Z382⟩,Z1477,Z2522,(R (R (R Z4969 u23 23) u87 87) u96 96)⟩,⟨⟨Z565,(R (R Z7322 u16 16) u92 92),Z565,Z565⟩,Z1782,(R Z2865 u64 64),(R (R Z5342 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6018,(R u1 Z38 1),(R u1 Z38 1)⟩,Z996,Z2055,Z3581⟩,⟨⟨Z247,Z6426,Z247,Z247⟩,(R u30 Z1312 30),(R u109 Z2317 109),(R Z4214 u96 96)⟩,⟨⟨Z398,(R Z6843 u92 92),Z398,Z398⟩,(R u30 Z1523 30),(R u113 Z2558 113),(R (R Z5077 u78 78) u84 84)⟩,⟨⟨(R u45 Z622 45),(R Z7383 u16 16),(R u45 Z622 45),(R u45 Z622 45)⟩,Z1867,(R u124 Z2988 124),(R (R (R Z5519 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6110,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1064 u22 22) u23 23),(R (R Z2100 u112 112) u120 120),Z3672⟩,⟨⟨(R Z298 u78 78),Z6514,(R Z298 u78 78),(R Z298 u78 78)⟩,(R (R Z1354 u92 92) u94 94),(R u45 Z2339 45),(R (R Z4704 u112 112) u126 126)⟩,⟨⟨Z472,(R Z6930 u16 16),Z472,Z472⟩,(R (R Z1598 u23 23) u63 63),Z2647,(R (R (R (R Z5113 u23 23) u78 78) u87 87) u126 126)⟩,⟨⟨Z758,Z7506,Z758,Z758⟩,Z1887,(R u128 (R u127 Z3246 127) 128),(R (R (R Z5564 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨Z139,Z6210,Z139,Z139⟩,(R u118 Z1134 118),Z2203,Z3769⟩,⟨⟨(R Z352 u87 87),Z6716,(R Z352 u87 87),(R Z352 u87 87)⟩,Z1416,(R u49 Z2496 49),(R Z4861 u96 96)⟩,⟨⟨(R Z510 u78 78),(R Z7192 u92 92),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1742,(R u113 Z2726 113),(R (R Z5181 u78 78) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7668,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1966 u54 54),Z3382,(R Z5709 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5875,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z962 u23 23),Z2032,Z3517⟩,⟨⟨(R Z193 u84 84),Z6358,(R Z193 u84 84),(R Z193 u84 84)⟩,Z1284,(R u124 (R u107 Z2271 107) 124),(R Z4050 u78 78)⟩,⟨⟨Z386,(R Z6796 u92 92),Z386,Z386⟩,Z1506,(R u49 Z2530 49),(R Z4989 u126 126)⟩,⟨⟨(R Z590 u16 16),(R (R Z7333 u16 16) u92 92),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u107 Z1818 107),(R u113 Z2928 113),(R (R Z5373 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6050,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1000,Z2061,Z3601⟩,⟨⟨(R Z270 u22 22),Z6450,(R Z270 u22 22),(R Z270 u22 22)⟩,(R u30 Z1319 30),(R u109 Z2325 109),(R (R (R Z4382 u23 23) u87 87) u96 96)⟩,⟨⟨Z402,Z6863,Z402,Z402⟩,(R u30 Z1531 30),(R u49 Z2586 49),(R (R Z5096 u22 22) u78 78)⟩,⟨⟨(R u109 Z660 109),(R Z7401 u92 92),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1874,(R u124 (R (R Z3102 u92 92) u123 123) 124),(R (R (R Z5530 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6130 u92 92),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,(R u109 (R u107 Z2129 107) 109),Z3719⟩,⟨⟨(R Z321 u23 23),(R Z6546 u92 92),(R Z321 u23 23),(R Z321 u23 23)⟩,(R (R Z1359 u92 92) u94 94),(R u45 (R u43 Z2393 43) 45),(R Z4761 u78 78)⟩,⟨⟨Z484,Z6976,Z484,Z484⟩,(R u127 Z1617 127),(R u124 Z2662 124),(R (R Z5125 u78 78) u126 126)⟩,⟨⟨(R Z775 u111 111),Z7552,(R Z775 u111 111),(R Z775 u111 111)⟩,(R u109 Z1918 109),Z3318,(R (R (R (R Z5582 u23 23) u87 87) u120 120) u126 126)⟩⟩,⟨⟨⟨Z160,(R Z6234 u16 16),Z160,Z160⟩,Z1201,(R u43 Z2214 43),Z3827⟩,⟨⟨Z357,(R Z6732 u16 16),Z357,Z357⟩,Z1424,(R u113 Z2507 113),(R (R Z4894 u112 112) u120 120)⟩,⟨⟨(R u43 Z522 43),(R Z7293 u16 16),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1768,(R (R (R u118 Z2782 118) u120 120) u126 126),(R (R (R Z5230 u23 23) u87 87) u112 112)⟩,⟨⟨(R Z904 u22 22),Z7798,(R Z904 u22 22),(R Z904 u22 22)⟩,(R u118 Z1975 118),Z3432,(R Z5728 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5761 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,Z926,(R u118 Z1983 118),Z3464⟩,⟨⟨Z172,(R (R Z6254 u16 16) u92 92),Z172,Z172⟩,(R (R Z1222 u22 22) u23 23),(R u107 Z2232 107),Z3847⟩,⟨⟨Z366,(R Z6765 u16 16),Z366,Z366⟩,(R Z1436 u60 60),(R u113 Z2513 113),(R (R Z4911 u78 78) u96 96)⟩,⟨⟨(R u107 Z548 107),(R Z7308 u16 16),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1774,(R (R Z2836 u87 87) u120 120),(R (R Z5321 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5974,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z988 u87 87),(R Z2046 u111 111),Z3525⟩,⟨⟨(R u65 Z221 65),Z6390,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1299,(R u45 Z2299 45),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨Z391,Z6813,Z391,Z391⟩,(R Z1514 u94 94),(R u113 Z2551 113),(R Z5010 u126 126)⟩,⟨⟨Z609,(R Z7341 u16 16),Z609,Z609⟩,Z1833,Z2965,(R (R (R Z5380 u84 84) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6074,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1005,Z2068,Z3618⟩,⟨⟨Z277,Z6474,Z277,Z277⟩,(R u30 Z1325 30),(R u45 Z2331 45),(R (R (R Z4416 u23 23) u87 87) u126 126)⟩,⟨⟨(R u1 Z420 1),Z6889,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u30 (R Z1545 u22 22) 30),(R u113 Z2604 113),(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96)⟩,⟨⟨(R Z693 u16 16),Z7428,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1879,(R u109 Z3150 109),(R (R (R Z5543 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6178,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1094 u87 87),Z2169,Z3758⟩,⟨⟨Z335,Z6610,Z335,Z335⟩,Z1371,(R (R Z2459 u16 16) u64 64),(R (R (R Z4816 u23 23) u87 87) u96 96)⟩,⟨⟨Z499,Z7111,Z499,Z499⟩,(R u30 Z1636 30),(R u118 (R u113 Z2712 113) 118),(R (R Z5150 u78 78) u96 96)⟩,⟨⟨(R (R (R Z827 u78 78) u96 96) u112 112),Z7637,(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,(R u109 Z1936 109),Z3353,(R (R Z5615 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5777 u96 96) u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z933 u84 84),(R u118 Z1988 118),Z3491⟩,⟨⟨Z180,Z6294,Z180,Z180⟩,(R (R (R Z1251 u87 87) u96 96) u120 120),(R u43 Z2243 43),Z3868⟩,⟨⟨(R Z378 u16 16),(R Z6774 u16 16),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u30 Z1471 30),(R u113 Z2517 113),(R (R Z4942 u84 84) u96 96)⟩,⟨⟨(R u107 Z557 107),(R Z7317 u16 16),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1779,Z2859,(R (R (R (R Z5330 u23 23) u84 84) u87 87) u96 96)⟩⟩,⟨⟨⟨Z35,(R Z5990 u92 92),Z35,Z35⟩,Z993,Z2051,Z3553⟩,⟨⟨(R u65 Z237 65),(R Z6410 u92 92),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1307,(R u109 Z2314 109),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z395,Z6824,Z395,Z395⟩,Z1518,(R u118 (R u113 Z2555 113) 118),(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87)⟩,⟨⟨(R Z615 u92 92),(R (R Z7359 u16 16) u92 92),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1853,Z2982,(R (R Z5509 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6094,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1009,Z2088,Z3637⟩,⟨⟨Z292,Z6502,Z292,Z292⟩,Z1342,(R u45 Z2335 45),(R Z4562 u96 96)⟩,⟨⟨Z455,(R (R Z6922 u16 16) u92 92),Z455,Z455⟩,Z1578,(R u113 Z2617 113),(R (R (R Z5109 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z748 u16 16),(R Z7451 u92 92),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1884,(R (R Z3179 u54 54) u64 64),(R (R (R (R Z5547 u23 23) u87 87) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6194 u92 92),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u118 Z1128 118),Z2178,Z3762⟩,⟨⟨(R Z349 u87 87),Z6662,(R Z349 u87 87),(R Z349 u87 87)⟩,(R (R Z1409 u92 92) u123 123),(R u49 Z2492 49),(R Z4847 u126 126)⟩,⟨⟨(R Z506 u78 78),(R (R Z7178 u16 16) u92 92),(R Z506 u78 78),(R Z506 u78 78)⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2719 113),(R Z5166 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7650 u92 92),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1956,Z3376,(R (R Z5670 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5791 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z958 u23 23),Z2021,Z3498⟩,⟨⟨(R Z190 u84 84),Z6330,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1276,(R u43 Z2249 43),Z3881⟩,⟨⟨Z383,Z6787,Z383,Z383⟩,Z1503,(R u49 Z2524 49),(R (R (R Z4974 u23 23) u87 87) u112 112)⟩,⟨⟨Z579,(R Z7324 u16 16),Z579,Z579⟩,Z1784,(R (R Z2866 u54 54) u64 64),(R Z5346 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6034,(R u1 Z39 1),(R u1 Z39 1)⟩,Z997,Z2057,Z3582⟩,⟨⟨Z256,Z6430,Z256,Z256⟩,(R u30 Z1313 30),(R u109 Z2322 109),(R (R Z4276 u84 84) u96 96)⟩,⟨⟨Z399,Z6856,Z399,Z399⟩,(R u30 Z1525 30),Z2575,(R (R (R Z5078 u78 78) u84 84) u96 96)⟩,⟨⟨(R u45 Z634 45),(R Z7385 u16 16),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1869,(R Z2997 u126 126),(R (R Z5521 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6114,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1065 u22 22) u23 23),(R (R Z2101 u112 112) u120 120),Z3680⟩,⟨⟨(R Z299 u78 78),Z6522,(R Z299 u78 78),(R Z299 u78 78)⟩,(R (R Z1355 u92 92) u94 94),(R u109 Z2360 109),(R (R Z4752 u78 78) u84 84)⟩,⟨⟨Z475,Z6934,Z475,Z475⟩,Z1610,(R Z2650 u60 60),(R Z5115 u78 78)⟩,⟨⟨Z767,Z7507,Z767,Z767⟩,Z1888,(R u127 Z3252 127),(R (R (R Z5575 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨Z141,Z6214,Z141,Z141⟩,(R u118 Z1137 118),Z2204,Z3774⟩,⟨⟨Z353,Z6719,Z353,Z353⟩,Z1418,(R u49 Z2499 49),(R (R Z4863 u96 96) u112 112)⟩,⟨⟨(R Z511 u78 78),Z7200,(R Z511 u78 78),(R Z511 u78 78)⟩,Z1754,(R u118 Z2770 118),(R (R Z5222 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7673,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1967 u54 54),Z3399,(R Z5711 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5911,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z983 u84 84) u87 87),Z2038,Z3519⟩,⟨⟨Z194,(R Z6362 u92 92),Z194,Z194⟩,Z1286,(R u107 Z2272 107),(R Z4082 u96 96)⟩,⟨⟨Z387,Z6800,Z387,Z387⟩,Z1507,(R u49 Z2531 49),(R Z4992 u96 96)⟩,⟨⟨Z592,(R Z7336 u16 16),Z592,Z592⟩,(R u107 Z1819 107),(R u113 Z2937 113),(R (R Z5374 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6054,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1001,Z2063,Z3602⟩,⟨⟨(R Z271 u22 22),(R Z6454 u92 92),(R Z271 u22 22),(R Z271 u22 22)⟩,(R u30 Z1320 30),(R u109 Z2326 109),(R (R (R Z4384 u23 23) u87 87) u96 96)⟩,⟨⟨Z403,Z6869,Z403,Z403⟩,(R u30 Z1532 30),(R u49 Z2587 49),(R (R (R Z5098 u22 22) u78 78) u120 120)⟩,⟨⟨(R u109 Z663 109),Z7405,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1875,(R u45 Z3111 45),(R (R (R Z5532 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6138,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1077,(R u109 (R u107 Z2139 107) 109),Z3735⟩,⟨⟨(R Z323 u23 23),(R Z6550 u92 92),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1360,(R u45 (R u43 Z2395 43) 45),(R (R Z4763 u78 78) u112 112)⟩,⟨⟨Z485,Z6979,Z485,Z485⟩,(R (R Z1619 u87 87) u96 96),(R (R Z2677 u84 84) u120 120),(R Z5127 u78 78)⟩,⟨⟨(R Z776 u111 111),Z7572,(R Z776 u111 111),(R Z776 u111 111)⟩,(R u109 Z1924 109),Z3320,(R Z5598 u96 96)⟩⟩,⟨⟨⟨Z161,(R Z6238 u16 16),Z161,Z161⟩,Z1218,(R u43 Z2225 43),Z3829⟩,⟨⟨Z359,Z6736,Z359,Z359⟩,Z1427,(R u113 Z2508 113),(R (R Z4905 u78 78) u84 84)⟩,⟨⟨(R u43 Z531 43),(R Z7295 u16 16),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1769,(R (R u118 Z2783 118) u120 120),(R (R (R Z5233 u23 23) u87 87) u126 126)⟩,⟨⟨(R Z905 u22 22),Z7803,(R Z905 u22 22),(R Z905 u22 22)⟩,Z1976,Z3434,(R (R Z5745 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5763 u96 96) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,Z927,(R u118 Z1985 118),Z3467⟩,⟨⟨Z174,(R Z6266 u16 16),Z174,Z174⟩,(R (R Z1223 u22 22) u23 23),(R u107 Z2234 107),Z3854⟩,⟨⟨Z369,(R Z6767 u16 16),Z369,Z369⟩,Z1466,(R u113 Z2514 113),(R Z4915 u78 78)⟩,⟨⟨(R u107 Z551 107),(R (R Z7310 u16 16) u92 92),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1775,Z2846,(R (R (R Z5327 u23 23) u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5978,(R u65 Z31 65),(R u65 Z31 65)⟩,Z990,(R Z2047 u111 111),Z3545⟩,⟨⟨(R u65 Z226 65),Z6394,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1304,(R u45 Z2301 45),(R Z4142 u78 78)⟩,⟨⟨Z392,(R Z6819 u92 92),Z392,Z392⟩,(R Z1515 u94 94),(R u113 Z2552 113),(R Z5015 u96 96)⟩,⟨⟨(R Z612 u92 92),(R Z7345 u16 16),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1837,(R Z2968 u60 60),(R (R Z5395 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6078,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1006,Z2069,Z3620⟩,⟨⟨Z283,Z6482,Z283,Z283⟩,(R u30 Z1326 30),(R u45 Z2332 45),(R Z4474 u96 96)⟩,⟨⟨(R u65 Z434 65),Z6895,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1572,(R u113 Z2605 113),(R (R (R Z5106 u23 23) u78 78) u87 87)⟩,⟨⟨Z724,Z7429,Z724,Z724⟩,Z1880,(R u109 Z3151 109),(R (R (R Z5544 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6182,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1122,Z2175,Z3759⟩,⟨⟨Z341,Z6618,Z341,Z341⟩,Z1397,(R (R Z2460 u16 16) u64 64),(R (R Z4820 u23 23) u87 87)⟩,⟨⟨Z500,Z7112,Z500,Z500⟩,(R (R Z1650 u16 16) u64 64),(R u118 (R u113 Z2713 113) 118),(R (R Z5151 u78 78) u96 96)⟩,⟨⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z7645 u92 92),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,Z1939,Z3357,(R (R Z5645 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5779 u96 96) u112 112) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,Z934,(R u118 Z1989 118),Z3493⟩,⟨⟨Z182,Z6298,Z182,Z182⟩,(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R u43 Z2244 43),Z3874⟩,⟨⟨(R Z379 u16 16),Z6779,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u30 Z1474 30),(R u113 Z2519 113),(R (R Z4950 u84 84) u126 126)⟩,⟨⟨(R u107 Z558 107),(R Z7320 u16 16),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1780,(R (R Z2861 u54 54) u64 64),(R (R (R (R Z5338 u23 23) u84 84) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5998,(R u1 Z36 1),(R u1 Z36 1)⟩,Z994,Z2052,Z3557⟩,⟨⟨(R u65 Z239 65),Z6418,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1309,(R u109 Z2315 109),(R (R Z4184 u78 78) u126 126)⟩,⟨⟨Z396,Z6833,Z396,Z396⟩,(R u30 Z1520 30),(R u113 Z2556 113),(R (R Z5075 u78 78) u84 84)⟩,⟨⟨(R Z616 u92 92),(R Z7371 u16 16),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1856,(R u124 Z2986 124),(R (R Z5510 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6102,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1042,(R (R Z2096 u112 112) u120 120),Z3639⟩,⟨⟨(R Z295 u78 78),Z6506,(R Z295 u78 78),(R Z295 u78 78)⟩,Z1343,(R u45 Z2336 45),(R (R Z4570 u96 96) u112 112)⟩,⟨⟨Z459,(R Z6926 u16 16),Z459,Z459⟩,Z1584,(R Z2626 u123 123),(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112)⟩,⟨⟨Z752,Z7474,Z752,Z752⟩,Z1885,(R u128 (R u127 Z3239 127) 128),(R (R (R (R Z5549 u23 23) u87 87) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6202,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u118 Z1131 118),Z2201,Z3763⟩,⟨⟨(R Z350 u87 87),Z6713,(R Z350 u87 87),(R Z350 u87 87)⟩,(R (R Z1410 u92 92) u123 123),(R u49 Z2494 49),(R Z4857 u126 126)⟩,⟨⟨(R Z507 u78 78),(R Z7182 u16 16),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2720 113),(R (R Z5167 u78 78) u112 112)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7661,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1961,Z3378,(R Z5685 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5797 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z959 u23 23),Z2028,Z3500⟩,⟨⟨(R Z191 u84 84),Z6350,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1279,(R u43 Z2251 43),(R Z3978 u78 78)⟩,⟨⟨Z384,Z6788,Z384,Z384⟩,Z1504,(R u49 Z2525 49),(R (R (R Z4977 u23 23) u87 87) u126 126)⟩,⟨⟨(R Z587 u16 16),(R Z7326 u16 16),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u43 Z1789 43),Z2893,(R Z5352 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6038 u16 16),(R u1 Z40 1),(R u1 Z40 1)⟩,Z998,Z2059,Z3585⟩,⟨⟨Z262,Z6438,Z262,Z262⟩,Z1317,(R u109 Z2323 109),(R (R Z4376 u23 23) u87 87)⟩,⟨⟨Z400,Z6857,Z400,Z400⟩,(R u30 Z1526 30),(R u49 Z2576 49),(R (R Z5082 u78 78) u84 84)⟩,⟨⟨(R u109 Z657 109),(R Z7386 u16 16),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1870,(R u128 (R u124 Z3089 124) 128),(R (R (R Z5522 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨Z87,Z6118,Z87,Z87⟩,(R Z1067 u22 22),Z2102,Z3684⟩,⟨⟨Z300,(R Z6538 u92 92),Z300,Z300⟩,(R (R Z1356 u92 92) u94 94),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R Z4753 u22 22) u78 78)⟩,⟨⟨Z478,(R Z6936 u92 92),Z478,Z478⟩,(R u127 Z1611 127),Z2651,(R Z5116 u78 78)⟩,⟨⟨(R Z773 u111 111),(R Z7525 u92 92),(R Z773 u111 111),(R Z773 u111 111)⟩,Z1889,(R u127 (R (R Z3263 u111 111) u123 123) 127),(R (R (R (R Z5577 u23 23) u87 87) u112 112) u120 120)⟩⟩,⟨⟨⟨Z158,Z6222,Z158,Z158⟩,(R u118 Z1140 118),Z2205,Z3800⟩,⟨⟨Z354,(R Z6721 u92 92),Z354,Z354⟩,Z1419,(R u49 Z2505 49),(R (R Z4864 u96 96) u120 120)⟩,⟨⟨Z512,Z7232,Z512,Z512⟩,Z1755,(R u118 Z2779 118),(R (R Z5223 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7676,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z1969 u54 54),Z3412,(R Z5723 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5954,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z984 u84 84) u87 87),Z2041,Z3521⟩,⟨⟨(R u1 Z195 1),Z6374,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1287,(R u124 (R u107 Z2276 107) 124),(R Z4122 u78 78)⟩,⟨⟨Z388,Z6801,Z388,Z388⟩,Z1509,(R u49 Z2532 49),(R Z4997 u112 112)⟩,⟨⟨Z593,(R Z7337 u16 16),Z593,Z593⟩,(R u107 Z1827 107),(R Z2942 u123 123),(R (R Z5376 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6058,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1002,Z2064,Z3606⟩,⟨⟨(R Z272 u22 22),Z6462,(R Z272 u22 22),(R Z272 u22 22)⟩,Z1321,(R u109 Z2327 109),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨Z404,Z6871,Z404,Z404⟩,(R u30 Z1535 30),(R u49 Z2588 49),(R (R (R Z5102 u23 23) u78 78) u87 87)⟩,⟨⟨(R u109 Z664 109),Z7406,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1876,(R u127 (R u109 Z3143 109) 127),(R (R (R Z5537 u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6146,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1089 u87 87),(R u109 (R u107 Z2140 107) 109),Z3737⟩,⟨⟨Z328,(R Z6558 u92 92),Z328,Z328⟩,Z1361,(R Z2456 u64 64),(R (R (R Z4785 u23 23) u84 84) u87 87)⟩,⟨⟨Z488,(R Z7056 u16 16),Z488,Z488⟩,(R u30 Z1626 30),Z2681,(R Z5132 u78 78)⟩,⟨⟨Z808,Z7612,Z808,Z808⟩,(R u109 Z1925 109),Z3322,(R Z5606 u126 126)⟩⟩,⟨⟨⟨Z162,(R Z6242 u16 16),Z162,Z162⟩,Z1219,(R u107 Z2226 107),Z3830⟩,⟨⟨Z360,Z6742,Z360,Z360⟩,Z1430,(R u113 Z2510 113),(R Z4908 u78 78)⟩,⟨⟨(R u107 Z542 107),(R (R Z7297 u16 16) u92 92),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1770,Z2787,(R Z5245 u126 126)⟩,⟨(R Z906 u22 22),(R u118 Z1979 118),Z3437,(R Z5754 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5769 u96 96) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z931 u84 84),(R u118 Z1986 118),Z3488⟩,⟨⟨Z176,(R Z6274 u16 16),Z176,Z176⟩,(R (R Z1224 u22 22) u23 23),(R u107 Z2239 107),Z3861⟩,⟨⟨Z372,(R (R Z6769 u16 16) u92 92),Z372,Z372⟩,(R u30 Z1467 30),(R u113 Z2515 113),(R (R Z4923 u23 23) u87 87)⟩,⟨⟨(R u107 Z554 107),(R Z7314 u16 16),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1777,Z2847,(R (R (R Z5328 u23 23) u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5982,(R u65 Z32 65),(R u65 Z32 65)⟩,Z991,(R Z2048 u111 111),Z3546⟩,⟨⟨(R u65 Z232 65),Z6402,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1305,(R u45 Z2309 45),(R Z4144 u78 78)⟩,⟨⟨Z393,Z6822,Z393,Z393⟩,(R Z1516 u94 94),(R u118 (R u113 Z2553 113) 118),(R (R Z5052 u120 120) u126 126)⟩,⟨⟨Z613,(R (R Z7356 u16 16) u92 92),Z613,Z613⟩,Z1849,(R Z2970 u60 60),(R (R (R (R Z5421 u22 22) u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6082,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1007,Z2079,Z3632⟩,⟨⟨Z285,Z6486,Z285,Z285⟩,Z1327,(R u45 Z2333 45),(R Z4514 u96 96)⟩,⟨⟨(R u65 Z440 65),(R Z6918 u16 16),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1573,(R u113 Z2613 113),(R (R (R Z5107 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z746 u16 16),(R Z7447 u92 92),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1882,(R u30 Z3165 30),(R (R (R Z5545 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6186,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u118 Z1125 118),Z2176,Z3760⟩,⟨⟨Z344,Z6622,Z344,Z344⟩,Z1400,(R u49 Z2490 49),(R (R (R Z4824 u23 23) u87 87) u126 126)⟩,⟨⟨Z501,(R Z7173 u16 16),Z501,Z501⟩,(R u49 (R u1 Z1688 1) 49),(R u118 (R u113 Z2714 113) 118),(R (R (R Z5152 u78 78) u96 96) u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7646 u92 92),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1943,Z3372,(R Z5653 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5781 u96 96) u112 112) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,Z1991,Z3495⟩,⟨⟨Z185,Z6306,Z185,Z185⟩,Z1254,(R u43 Z2246 43),Z3875⟩,⟨⟨Z381,Z6781,Z381,Z381⟩,(R u30 Z1475 30),(R u113 Z2521 113),(R (R Z4967 u23 23) u87 87)⟩,⟨⟨Z559,(R Z7321 u16 16),Z559,Z559⟩,Z1781,(R (R Z2864 u54 54) u64 64),(R Z5341 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6006,(R u1 Z37 1),(R u1 Z37 1)⟩,Z995,Z2054,Z3559⟩,⟨⟨Z244,Z6422,Z244,Z244⟩,Z1310,(R u109 Z2316 109),(R (R Z4200 u23 23) u87 87)⟩,⟨⟨Z397,(R Z6842 u92 92),Z397,Z397⟩,(R u30 Z1522 30),(R u113 Z2557 113),(R (R Z5076 u78 78) u84 84)⟩,⟨⟨(R Z617 u92 92),(R Z7377 u16 16),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1866,(R u124 Z2987 124),(R (R (R Z5511 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6106 u16 16),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1063 u22 22) u23 23),(R (R Z2099 u112 112) u120 120),Z3641⟩,⟨⟨(R Z297 u78 78),Z6510,(R Z297 u78 78),(R Z297 u78 78)⟩,Z1353,(R u45 Z2337 45),(R (R Z4576 u96 96) u120 120)⟩,⟨⟨Z471,(R Z6927 u16 16),Z471,Z471⟩,(R (R Z1594 u23 23) u63 63),Z2628,(R (R (R (R Z5111 u23 23) u78 78) u87 87) u120 120)⟩,⟨⟨Z753,(R Z7502 u92 92),Z753,Z753⟩,Z1886,(R u128 (R u127 Z3241 127) 128),(R (R Z5559 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6206,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1133,Z2202,Z3764⟩,⟨⟨(R Z351 u87 87),(R Z6715 u16 16),(R Z351 u87 87),(R Z351 u87 87)⟩,(R (R Z1411 u92 92) u123 123),(R u49 Z2495 49),(R Z4859 u96 96)⟩,⟨⟨(R Z508 u78 78),(R Z7183 u16 16),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1731,(R u113 Z2725 113),(R (R Z5173 u78 78) u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7667,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1964 u54 54),Z3380,(R (R Z5700 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5818 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,Z960,Z2029,Z3501⟩,⟨⟨(R Z192 u84 84),Z6354,(R Z192 u84 84),(R Z192 u84 84)⟩,Z1281,(R u107 Z2270 107),(R (R Z3996 u23 23) u87 87)⟩,⟨⟨Z385,Z6794,Z385,Z385⟩,Z1505,(R u49 Z2526 49),(R Z4981 u96 96)⟩,⟨⟨(R Z588 u16 16),(R Z7332 u16 16),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u107 Z1815 107),(R u49 Z2902 49),(R (R Z5363 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6046,(R u1 Z41 1),(R u1 Z41 1)⟩,Z999,Z2060,Z3598⟩,⟨⟨(R Z268 u22 22),Z6442,(R Z268 u22 22),(R Z268 u22 22)⟩,(R u30 Z1318 30),(R u109 Z2324 109),(R (R Z4380 u23 23) u87 87)⟩,⟨⟨Z401,Z6858,Z401,Z401⟩,(R u30 Z1529 30),(R u49 Z2579 49),(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87)⟩,⟨⟨(R u109 Z659 109),Z7399,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1873,(R u128 (R u124 Z3095 124) 128),(R (R (R Z5528 u23 23) u87 87) u120 120)⟩⟩,⟨⟨⟨Z88,Z6126,Z88,Z88⟩,(R Z1068 u23 23),(R u45 (R u43 Z2103 43) 45),Z3708⟩,⟨⟨Z309,(R Z6542 u92 92),Z309,Z309⟩,(R Z1358 u94 94),(R u45 (R u43 Z2383 43) 45),(R (R (R Z4754 u23 23) u78 78) u87 87)⟩,⟨⟨Z480,Z6975,Z480,Z480⟩,(R u127 Z1614 127),(R Z2652 u60 60),(R (R Z5117 u78 78) u96 96)⟩,⟨⟨(R Z774 u111 111),(R Z7526 u92 92),(R Z774 u111 111),(R Z774 u111 111)⟩,(R u45 Z1892 45),Z3317,(R (R (R (R Z5579 u23 23) u87 87) u112 112) u126 126)⟩⟩,⟨⟨⟨Z159,Z6226,Z159,Z159⟩,(R Z1142 u94 94),Z2206,Z3823⟩,⟨⟨Z356,Z6725,Z356,Z356⟩,Z1421,(R u113 Z2506 113),(R (R Z4866 u96 96) u126 126)⟩,⟨⟨(R u43 Z519 43),(R Z7255 u92 92),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1756,(R (R (R u118 Z2781 118) u120 120) u126 126),(R (R (R Z5225 u23 23) u87 87) u96 96)⟩,⟨⟨Z883,Z7797,Z883,Z883⟩,(R u118 Z1972 118),Z3417,Z5725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5962,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z985 u84 84) u87 87),(R Z2043 u111 111),Z3522⟩,⟨⟨(R u1 Z200 1),Z6378,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1292,(R u107 Z2277 107),(R (R Z4130 u22 22) u78 78)⟩,⟨⟨Z389,Z6811,Z389,Z389⟩,Z1510,(R u118 (R u113 Z2549 113) 118),(R Z5000 u126 126)⟩,⟨⟨Z596,(R Z7338 u16 16),Z596,Z596⟩,(R u107 Z1828 107),Z2946,(R (R (R Z5377 u84 84) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6062 u92 92),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1003,Z2066,Z3613⟩,⟨⟨(R Z273 u22 22),Z6466,(R Z273 u22 22),(R Z273 u22 22)⟩,Z1322,(R (R u109 Z2328 109) u111 111),(R (R (R Z4404 u23 23) u87 87) u112 112)⟩,⟨⟨Z405,Z6872,Z405,Z405⟩,(R u30 Z1538 30),(R u49 Z2591 49),(R (R (R Z5103 u23 23) u78 78) u87 87)⟩,⟨⟨(R u30 Z679 30),(R Z7424 u92 92),(R u30 Z679 30),(R u30 Z679 30)⟩,Z1877,(R u127 (R u109 Z3145 109) 127),(R (R (R Z5540 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6170 u16 16),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1090 u87 87),(R u109 (R u107 Z2141 107) 109),Z3739⟩,⟨⟨Z330,(R Z6562 u92 92),Z330,Z330⟩,Z1362,(R Z2457 u16 16),(R Z4790 u84 84)⟩,⟨⟨Z489,(R Z7062 u16 16),Z489,Z489⟩,(R u30 Z1627 30),(R u49 Z2694 49),(R (R Z5138 u78 78) u96 96)⟩,⟨⟨(R (R Z824 u78 78) u96 96),Z7613,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,(R u109 Z1930 109),Z3324,(R Z5611 u96 96)⟩⟩,⟨⟨⟨Z163,(R Z6246 u16 16),Z163,Z163⟩,Z1220,(R u107 Z2228 107),Z3831⟩,⟨⟨Z363,Z6758,Z363,Z363⟩,Z1434,(R u113 Z2511 113),(R Z4909 u78 78)⟩,⟨⟨(R u107 Z545 107),(R Z7301 u16 16),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1771,(R u127 Z2827 127),(R Z5256 u126 126)⟩,⟨Z907,(R u118 Z1981 118),Z3452,(R Z5755 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16744 ok16744)
