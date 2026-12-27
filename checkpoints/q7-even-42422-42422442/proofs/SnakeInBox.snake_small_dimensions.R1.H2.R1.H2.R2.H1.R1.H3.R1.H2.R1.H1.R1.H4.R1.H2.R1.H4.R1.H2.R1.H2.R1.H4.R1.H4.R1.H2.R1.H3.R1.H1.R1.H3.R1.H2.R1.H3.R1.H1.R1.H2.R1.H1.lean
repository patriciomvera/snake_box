import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s32899 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227961) (lf 8707800059272789360708) (lf 57349)) (node (lf 31339370061863) (lf 123155906297886) (lf 31339370061863) (lf 31339370061863)) (node (lf 1679437) (lf 14966423564) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 97866467393556) (lf 15638257831) (lf 15638257831))) (node (node (lf 756683911430455428) (lf 3285391) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695639569) (lf 131956428636256) (lf 62125695639569) (lf 62125695639569)) (node (lf 44535388905489) (lf 1540191) (lf 44535388905489) (lf 44535388905489)) (node (lf 1135039063399416012) (lf 104466222415934) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 44533509398541) (lf 17046683683) (lf 44533509398541) (lf 44533509398541)) (node (lf 138001394393267) (lf 1135020364117164060) (lf 138001394393267) (lf 138001394393267)) (node (lf 974919) (lf 846754804666581004) (lf 974919) (lf 974919)) (node (lf 16443662549) (lf 114360215797796) (lf 16443662549) (lf 16443662549))) (node (node (lf 1279038238836817932) (lf 138548129792016) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1663171) (lf 8265006138411358617658) (lf 1663171) (lf 1663171)) (node (lf 778319) (lf 114358605185036) (lf 778319) (lf 778319)) (node (lf 115457101795695841518534718) (lf 1062957271447273520) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3260741) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 105565196386356) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886871749) (lf 116012436684880) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789404873) (lf 8781713109969049321492) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 1134993975837704220) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353743) (lf 6272559592575707807752) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114734831) (lf 1099008062188847212) (lf 17114734831) (lf 17114734831))) (node (node (lf 936828446616682632) (lf 918841536971112478) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 139100906021045) (lf 7527082316872943042590) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510288969) (lf 882793497290637324) (lf 6510288969) (lf 6510288969)) (node (lf 8523800679) (lf 1098971775351783466) (lf 8523800679) (lf 8523800679))) (node (node (lf 8191210140627843104910) (lf 9297870661063897497616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412634141899923931268) (lf 8855365002464456196160) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8302034753247350751392) (lf 8560090969007209201678) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178761) (lf 1098981675117740082) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3490127) (lf 11074117765) (lf 11074117765)) (node (lf 2885984269) (lf 138550948364346) (lf 2885984269) (lf 2885984269)) (node (lf 8707854107422429315212) (lf 14161313828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 765703206855852070) (lf 7449976939) (lf 7449976939))) (node (node (lf 79174300680324) (lf 864780748316999696) (lf 79174300680324) (lf 79174300680324)) (node (lf 103915996881045) (lf 1008905279020367900) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855446076609906966672) (lf 747672308155727880) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129722695729) (lf 801730896981262372) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46732801187861) (lf 954870335869190202) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581247) (lf 9371864810638310735902) (lf 1581247) (lf 1581247)) (node (lf 1810635) (lf 846770197829599244) (lf 1810635) (lf 1810635)) (node (lf 17114816755) (lf 114360618450986) (lf 17114816755) (lf 17114816755))) (node (node (lf 417827) (lf 9371846788543219826704) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 8265069198701746569292) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 103364831641620) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 134153036005432) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040583335) (lf 139651399532616) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092566125297806) (lf 127558314950704) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930661) (lf 104464342564912) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 113810124972175) (lf 12885426211) (lf 113810124972175) (lf 113810124972175)) (node (lf 104465551376534) (lf 1135012667535654940) (lf 104465551376534) (lf 104465551376534)) (node (lf 134705007206597) (lf 8707664918298619166728) (lf 134705007206597) (lf 134705007206597)) (node (lf 132506990739664) (lf 855774093315080228) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10671546503) (lf 1135030262339436640) (lf 10671546503) (lf 10671546503)) (node (lf 1581121) (lf 8265006128515753967656) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 8707664920497642422284) (lf 8389402717) (lf 8389402717)) (node (lf 139104664527069) (lf 107756703383600) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1324080283297005574) (lf 13422362652) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 128107132035209) (lf 9372081028500401651824) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 8560054943508725055508) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 1044942878306795588) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 8707908152260916215888) (lf 1138821)) (node (lf 57728185999399) (lf 98967321215016) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162629) (lf 1062965520469164052) (lf 59928820162629) (lf 59928820162629)) (node (lf 1071984270166769830) (lf 1098959680723943444) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 900812294115631238) (lf 3457393) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11289920815357093109794) (lf 139654083887216) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 62128917192777) (lf 14161576004) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574827) (lf 129754989854828) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10035389090457605750792) (lf 107212987154460) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015911211163) (lf 1144030862041055260) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827033) (lf 6272559594774731063308) (lf 1827033) (lf 1827033)) (node (lf 134706483601589) (lf 103365233475622) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478164980977407000588) (lf 810727101253779472) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 8855446063959214129210) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827023) (lf 134149814779916) (lf 1827023) (lf 1827023)) (node (lf 1148555359906676926) (lf 1071971067906097200) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1409359877) (lf 3408201) (lf 1409359877) (lf 1409359877)) (node (lf 127554691580068) (lf 116560312827956) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912724033677) (lf 1826976) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608430249) (lf 134150351650836) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 864783491727163420) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178579145) (lf 765699906710355976) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718439) (lf 747687701318516772) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422724115) (lf 1135014319085289502) (lf 3422724115) (lf 3422724115)) (node (lf 138551351550138) (lf 8855247890182446678046) (lf 138551351550138) (lf 138551351550138)) (node (lf 15101272265) (lf 6272631652368769122316) (lf 15101272265) (lf 15101272265)) (node (lf 16376463576) (lf 8707664936990316838954) (lf 16376463576) (lf 16376463576))) (node (node (lf 123705863954577) (lf 9297915697060171284496) (lf 123705863954577) (lf 123705863954577)) (node (lf 5302198343) (lf 9298239982621621616704) (lf 5302198343) (lf 5302198343)) (node (lf 843877) (lf 1044938477173276686) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 8560172053591711318066) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 7315267621) (lf 113262583201856) (lf 7315267621) (lf 7315267621)) (node (lf 100949364644900102929465414) (lf 1062972119015325738) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 801734202898137130) (lf 16040960235) (lf 16040960235))) (node (node (lf 112159649513604) (lf 1335324) (lf 112159649513604) (lf 112159649513604)) (node (lf 846776247694688404) (lf 864793387331960860) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1745107) (lf 6567806576947399835656) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992432) (lf 1044925280483147812) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117110136283283) (lf 1135014321366990912) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114341567) (lf 8855392005370522796062) (lf 17114341567) (lf 17114341567)) (node (lf 2056415) (lf 9002776796880513089548) (lf 2056415) (lf 2056415)) (node (lf 16846250171) (lf 130853293113386) (lf 16846250171) (lf 16846250171))) (node (node (lf 1466531) (lf 9371864802941729341456) (lf 1466531) (lf 1466531)) (node (lf 99135754527523827993837576) (lf 9298167931624653324364) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990819) (lf 6272631656766815633428) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 12751192120) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740061023700435124228) (lf 3228003) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130854635782310) (lf 131955086458956) (lf 130854635782310) (lf 130854635782310)) (node (lf 44535523156041) (lf 1062965522482430002) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389501005) (lf 129753110380592) (lf 8389501005) (lf 8389501005))) (node (node (lf 10671480967) (lf 13691805772) (lf 10671480967) (lf 10671480967)) (node (lf 1531963) (lf 1008916274136809500) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406084) (lf 9127264264) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315699) (lf 11006312484) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080612379) (lf 9663905808) (lf 2080612379) (lf 2080612379)) (node (lf 175926222979120) (lf 9371900844932887904296) (lf 175926222979120) (lf 175926222979120)) (node (lf 6241820701) (lf 1098955282677432332) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054703836) (lf 134148203675696) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1384615) (lf 15033171996) (lf 1384615) (lf 1384615)) (node (lf 8560262138234951729288) (lf 950349690724188172) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443613413) (lf 81367618945044) (lf 16443613413) (lf 16443613413)) (node (lf 3227943) (lf 1071971073140834384) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 129756331606096) (lf 1138823)) (node (lf 57727649128485) (lf 112161460944936) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947140) (lf 116009483894820) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129453998121) (lf 1098981673104474132) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2885787659) (lf 3277173) (lf 2885787659) (lf 2885787659)) (node (lf 12148170899) (lf 837756396002066460) (lf 12148170899) (lf 12148170899)) (node (lf 101553901283135817486237712) (lf 5460866824533992112136) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13503584177088541573222) (lf 882809991307231294) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 114908697059469) (lf 116561319460892) (lf 114908697059469) (lf 114908697059469)) (node (lf 7010609527555859234970) (lf 1135039055815114780) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728663) (lf 8559955859918876213260) (lf 1728663) (lf 1728663)) (node (lf 16443547861) (lf 12617826342) (lf 16443547861) (lf 16443547861))) (node (node (lf 10551960982613777399830) (lf 918813493921284112) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 112713432342661) (lf 8265042170506912530496) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 765699907113009166) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3187075) (lf 15570108464) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 139650057355316) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 950357388916310052) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638241481) (lf 90170691354660) (lf 15638241481) (lf 15638241481))) (node (node (lf 15944059559941) (lf 3408255) (lf 15944059559941) (lf 15944059559941)) (node (lf 64325255864341) (lf 954855485616750620) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579089) (lf 1062937482117349384) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 765702099828031524) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 1135014319756378152) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244511) (lf 7822257243650597011486) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 846766899294666764) (lf 1007709) (lf 1007709)) (node (lf 8389615731) (lf 11408965674) (lf 8389615731) (lf 8389615731))) (node (node (lf 123156108132496) (lf 8855274904083629555728) (lf 123156108132496) (lf 123156108132496)) (node (lf 13490512007) (lf 9371864833728054919240) (lf 13490512007) (lf 13490512007)) (node (lf 1925349) (lf 7674728318260832927758) (lf 1925349) (lf 1925349)) (node (lf 3211535) (lf 8781695112063214223410) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 1351139265060618252) (lf 138551351017536) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 100949364644899552838074382) (lf 14965735472) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846282987) (lf 936842191719497770) (lf 16846282987) (lf 16846282987))) (node (node (lf 43432789811215) (lf 10603749406) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002857884217955877012) (lf 1080966172666970140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 103363220209672) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 11006246948) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 116560313360530) (lf 1135017070347386952) (lf 116560313360530) (lf 116560313360530)) (node (lf 17114325179) (lf 9372080983420424912926) (lf 17114325179) (lf 17114325179)) (node (lf 1728667) (lf 103363488645132) (lf 1728667) (lf 1728667)) (node (lf 1711436586065756268) (lf 882803388063301680) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 99517145063557) (lf 9298167898639304491024) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595147973) (lf 9298167936022699835476) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852597349) (lf 846766899831537684) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 1071984262045827128) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205152083120300036) (lf 3178857) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 4362477609) (lf 123159127523406) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412361) (lf 1728568) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127639757) (lf 97867272749106) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9346855575561) (lf 15033720928) (lf 9346855575561) (lf 9346855575561)) (node (lf 11585104749883086422042) (lf 927853678659469340) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9003002017000365523092) (lf 1062952875280138248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329415221) (lf 1062952877159186468) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3959676955) (lf 102264245534736) (lf 3959676955) (lf 3959676955)) (node (lf 106115624304800) (lf 8265006135112823734324) (lf 106115624304800) (lf 106115624304800)) (node (lf 15101305045) (lf 1044938477039058956) (lf 15101305045) (lf 15101305045)) (node (lf 9335178535360133824700) (lf 127555966140464) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15503532199) (lf 92369580261406) (lf 15503532199) (lf 15503532199)) (node (lf 5302231115) (lf 122604942196748) (lf 5302231115) (lf 5302231115)) (node (lf 16443547813) (lf 1071938082557001748) (lf 16443547813) (lf 16443547813)) (node (lf 3244331) (lf 15570796648) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 129757942218856) (lf 1204363)) (node (lf 31339370061833) (lf 131952670539816) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344827939107644646129676) (lf 14966587448) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282128667113555558440) (lf 107762072190996) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5033517067) (lf 3449251) (lf 5033517067) (lf 5033517067)) (node (lf 12550824083) (lf 927828389891653660) (lf 12550824083) (lf 12550824083)) (node (lf 114912858316945) (lf 846753704886501384) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194347) (lf 1071971071261786192) (lf 16175194347) (lf 16175194347))) (node (node (lf 114908697043081) (lf 878294296917508126) (lf 114908697043081) (lf 114908697043081)) (node (lf 9224218816401005428890) (lf 8855193846986918133790) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 999917878626533526) (lf 765699906978791436) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 139104664461493) (lf 103365501911082) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88521357615247) (lf 1143993478645252112) (lf 88521357615247) (lf 88521357615247)) (node (lf 117111747289221) (lf 8265060184905422045248) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457315920) (lf 10738581518) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3318163) (lf 16375513136) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578863022218) (lf 113262180548666) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707854109071898132676) (lf 1004407181514620964) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145129) (lf 1044925284241702948) (lf 16175145129) (lf 16175145129))) (node (node (lf 5167620109) (lf 1597475) (lf 5167620109) (lf 5167620109)) (node (lf 134702859460787) (lf 837768490630152220) (lf 134702859460787) (lf 134702859460787)) (node (lf 132506252353681) (lf 846766899026231304) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 7010528450110397169700) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139004465171) (lf 864793393975787578) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953575611) (lf 9298059819944828796958) (lf 12953575611) (lf 12953575611)) (node (lf 1007643) (lf 90169349013516) (lf 1007643) (lf 1007643)) (node (lf 17114833147) (lf 8707718980185845383210) (lf 17114833147) (lf 17114833147))) (node (node (lf 123158188531856) (lf 7527172381168909221904) (lf 123158188531856) (lf 123158188531856)) (node (lf 1646665) (lf 9371873840927309676616) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 765699907515662356) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 134152364916786) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (node (lf 16040419495) (lf 116561655005256) (lf 16040419495) (lf 16040419495)) (node (lf 131405532717199) (lf 122608297689136) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 11409817642) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431691) (lf 12482723875) (lf 113809185431691) (lf 113809185431691)) (node (lf 12752142502) (lf 927847081589604380) (lf 12752142502) (lf 12752142502)) (node (lf 102762974726248130400632852) (lf 1044909887320358920) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507124990184) (lf 8707664933691781955620) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 2080563219) (lf 1135019269370642508) (lf 2080563219) (lf 2080563219)) (node (lf 1564831) (lf 7379562412976084877352) (lf 1564831) (lf 1564831)) (node (lf 9224371956932425629850) (lf 1098955282677366796) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1711436585663037532) (lf 1098976173398310960) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1026919682362613922) (lf 11274616860) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 114912455598217) (lf 9372081013107238862932) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693637) (lf 90169885884436) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 16375513144) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92918464454789) (lf 3342697) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583834161) (lf 123159530176596) (lf 7583834161) (lf 7583834161)) (node (lf 53331750412305) (lf 129757338894444) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127590605) (lf 11946688562) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361898505) (lf 16107044931) (lf 44531361898505) (lf 44531361898505)) (node (lf 105016045559963) (lf 1135019264605519900) (lf 105016045559963) (lf 105016045559963)) (node (lf 729111) (lf 114358336749576) (lf 729111) (lf 729111)) (node (lf 13724904574675183108148) (lf 8707718976887310499876) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12550627475) (lf 113259361976336) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 9298167918430513791028) (lf 565315) (lf 565315)) (node (lf 16980353237) (lf 7674701295563557027852) (lf 16980353237) (lf 16980353237)) (node (lf 14093884496544902529118) (lf 1062953972912341040) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 26940786663461) (lf 109961766567966) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980235) (lf 1004407179904008204) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 846774596413046804) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 16376103028) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155655) (lf 3277113) (lf 114362363281476) (lf 155655)) (node (lf 26940786663433) (lf 131951999451166) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 103364025901076) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911047) (lf 103364025581588) (lf 16040911047) (lf 16040911047))) (node (node (lf 900799099506311300) (lf 3342703) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62126769446929) (lf 138553498501216) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192781) (lf 1827004) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135037413930598604) (lf 107764757299268) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 44533509398537) (lf 17046986878) (lf 44533509398537) (lf 44533509398537)) (node (lf 103916399583387) (lf 1144027563506122780) (lf 103916399583387) (lf 103916399583387)) (node (lf 581655) (lf 8707502790911056789516) (lf 581655) (lf 581655)) (node (lf 16443662517) (lf 9003074047650059616292) (lf 16443662517) (lf 16443662517))) (node (node (lf 10478164980977407000588) (lf 139647641436176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 9298059835337991585850) (lf 1613893) (lf 1613893)) (node (lf 1040479) (lf 9003074034455920082956) (lf 1040479) (lf 1040479)) (node (lf 140204578824383) (lf 13153894448) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 109963242962996) (lf 128104447402149) (lf 128104447402149)) (node (lf 112713566560397) (lf 122609506451536) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404841) (lf 9003074038853966594068) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 1144001175226662940) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085573265) (lf 666607514862911496) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 15839002732) (lf 16175194319) (lf 16175194319))) (node (node (lf 936836693155233932) (lf 954870333990141982) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 139101174472885) (lf 7600869293167915466782) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101272277) (lf 936836692819181580) (lf 15101272277) (lf 15101272277)) (node (lf 16376463576) (lf 11408900138) (lf 16376463576) (lf 16376463576))) (node (node (lf 8191210140627843072142) (lf 9371657637358869921808) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670170696942895236) (lf 9298086860234290741312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976714764448) (lf 8707664921597154050062) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211529) (lf 12617924658) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 13221601413) (lf 13221601413)) (node (lf 7315218469) (lf 139650460008506) (lf 7315218469) (lf 7315218469)) (node (lf 8707854109071898083468) (lf 14966620196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742795) (lf 91270202916902) (lf 7315742795) (lf 7315742795))) (node (node (lf 918813498284261508) (lf 878307490117713936) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702859460773) (lf 1080962874132037660) (lf 134702859460773) (lf 134702859460773)) (node (lf 8855446076609906933904) (lf 8560036922513145774088) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722499121) (lf 90163711967268) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10182836931262867980292) (lf 1080971125435793466) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953575583) (lf 8265069173412979130398) (lf 12953575583) (lf 12953575583)) (node (lf 2056413) (lf 7010528436916257636364) (lf 2056413) (lf 2056413)) (node (lf 17114816747) (lf 127554758180906) (lf 17114816747) (lf 17114816747))) (node (node (lf 1351843) (lf 7600977371862391160848) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 8855365009061525962828) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 855771900063236116) (lf 1925315) (lf 1925315)) (node (lf 3195157) (lf 1540152) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 16040386703) (lf 113263388508236) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125265038) (lf 134154579509296) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930637) (lf 107762877497392) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892722831) (lf 12886237248) (lf 13892722831) (lf 13892722831)) (node (lf 35737953542185) (lf 1144019866924613660) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510330671253) (lf 8781451894593591590920) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679219) (lf 1044925280483213348) (lf 7852679219) (lf 7852679219))) (node (node (lf 1302679) (lf 1135030264486920288) (lf 1302679) (lf 1302679)) (node (lf 35738356228145) (lf 8855301938875533361192) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510321693) (lf 97865930522636) (lf 6510321693) (lf 6510321693)) (node (lf 139104664527037) (lf 127550328602672) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1324114368224616482) (lf 13690830876) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 8560262142083443769540) (lf 1004384089891045384) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443580645) (lf 8707628896098669903892) (lf 16443580645) (lf 16443580645)) (node (lf 3326245) (lf 13154877508) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 8781695128555888640080) (lf 1204357)) (node (lf 57727112241161) (lf 102265856147496) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388872717) (lf 1062972117538930708) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 9932570644) (lf 1908841) (lf 1908841))) (node (node (lf 900812294115631236) (lf 3482023) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11289920812058490978322) (lf 139654889193596) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 53331750363153) (lf 15838576723) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574823) (lf 130854501482606) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10035389090457605734408) (lf 107214866432028) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 138001528610987) (lf 1080987063388209180) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777863) (lf 666609713886167052) (lf 1777863) (lf 1777863)) (node (lf 16980549861) (lf 11140464678) (lf 16980549861) (lf 16980549861))) (node (node (lf 1279072873654419468) (lf 837748699420655632) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 97926681115941660810297348) (lf 7527172407557188288576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2089183) (lf 720657313769357326) (lf 2089183) (lf 2089183)) (node (lf 140203706269886) (lf 13959299120) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 2483101701) (lf 3424585) (lf 2483101701) (lf 2483101701)) (node (lf 1044928033423917192) (lf 123157382692916) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306960662733) (lf 1004396186398179364) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145189) (lf 765702107344224292) (lf 16175145189) (lf 16175145189))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 900812289282998300) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912724066449) (lf 87970057420808) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040911055) (lf 7010510435711887654948) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 1144021518340046878) (lf 10134659219) (lf 10134659219)) (node (lf 138551150198964) (lf 9371756724247253647390) (lf 138551150198964) (lf 138551150198964)) (node (lf 1843417) (lf 738667307924226060) (lf 1843417) (lf 1843417)) (node (lf 1900760) (lf 97867943788586) (lf 1900760) (lf 1900760))) (node (node (lf 123708011454623) (lf 8264952072126085890064) (lf 123708011454623) (lf 123708011454623)) (node (lf 6912811079) (lf 7600977402648716738632) (lf 6912811079) (lf 6912811079)) (node (lf 942183) (lf 1062952875682791438) (lf 942183) (lf 942183)) (node (lf 3195149) (lf 8707746006181656166450) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315267597) (lf 116561118134336) (lf 7315267597) (lf 7315267597)) (node (lf 100948774286038799349235726) (lf 14161362986) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846266603) (lf 93469226237994) (lf 16846266603) (lf 16846266603))) (node (node (lf 112159850864772) (lf 1597468) (lf 112159850864772) (lf 112159850864772)) (node (lf 1098981675319574692) (lf 900822184887795740) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728707) (lf 765686707202113544) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510795824) (lf 1062939679261065252) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117110136283269) (lf 1144021520621748288) (lf 117110136283269) (lf 117110136283269)) (node (lf 140200686117023) (lf 9298113863140357341214) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826971) (lf 93467883945996) (lf 1826971) (lf 1826971)) (node (lf 9372081034555501134010) (lf 134151828045866) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 3557105701) (lf 8265069165716397735952) (lf 3557105701) (lf 3557105701)) (node (lf 99135754527527676485877768) (lf 9372026965513663807564) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1597603) (lf 738671705970737172) (lf 1597603) (lf 1597603)) (node (lf 3375389) (lf 13153894456) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79791760605864921497911300) (lf 3260771) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130853293572238) (lf 138552156323916) (lf 130853293572238) (lf 130853293572238)) (node (lf 53331750412365) (lf 1062972119552196658) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623630630988) (lf 130852622024752) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13892837519) (lf 13826023502) (lf 13892837519) (lf 13892837519)) (node (lf 34638576115755) (lf 1080973869248479260) (lf 34638576115755) (lf 34638576115755)) (node (lf 8117540287063797563540) (lf 882808890184990728) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1126034063570387122) (lf 882808892064038948) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 1946378259) (lf 86871082516496) (lf 1946378259) (lf 1946378259)) (node (lf 106115691421857) (lf 9298167911833444024360) (lf 106115691421857) (lf 106115691421857)) (node (lf 8389369933) (lf 9395699724) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054703804) (lf 458800) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11342766215) (lf 16107044892) (lf 11342766215) (lf 11342766215)) (node (lf 8560262142083443769480) (lf 1004392886252634124) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676933) (lf 882786895388868628) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 13960183888) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 130855843250256) (lf 1204359)) (node (lf 31338833158153) (lf 113260972589096) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344237589254090412032012) (lf 122606553661476) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282160193960349040712) (lf 12617678868) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5033271307) (lf 3309941) (lf 5033271307) (lf 5033271307)) (node (lf 16308936883) (lf 864777994168942620) (lf 16308936883) (lf 16308936883)) (node (lf 114912858317001) (lf 6051162634893771505672) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503521126143666995278) (lf 12751994942) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 88520417992841) (lf 123156241842204) (lf 88520417992841) (lf 88520417992841)) (node (lf 9224227824150620029098) (lf 1144046255204073500) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827015) (lf 8707529812508821061644) (lf 1827015) (lf 1827015)) (node (lf 16443547829) (lf 129753513033766) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551960982613777399822) (lf 927820693310242832) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377215173) (lf 8855337980866691924032) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 87970460073998) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 1071986461069115440) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 105565599039546) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121509793800333) (lf 116011094540324) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638241449) (lf 103365100175396) (lf 15638241449) (lf 15638241449))) (node (node (lf 1946296333) (lf 3473791) (lf 1946296333) (lf 1946296333)) (node (lf 64324987297813) (lf 1008898681950502940) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353737) (lf 10738532360) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 6567806592340562624548) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013756563) (lf 954862087988478004) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 7527136360068471586846) (lf 69823350956091) (lf 69823350956091)) (node (lf 761883) (lf 7010501415318493364236) (lf 761883) (lf 761883)) (node (lf 8389615723) (lf 936852087995236394) (lf 8389615723) (lf 8389615723))) (node (node (lf 123158188531870) (lf 9371783738148436525072) (lf 123158188531870) (lf 123158188531870)) (node (lf 15503843527) (lf 8265069196502723313736) (lf 15503843527) (lf 15503843527)) (node (lf 1990885) (lf 8707800029585975410702) (lf 1990885) (lf 1990885)) (node (lf 3244303) (lf 8781713126461723738162) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 1351139265060569100) (lf 139650862661696) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 131405666967755) (lf 14161510448) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 1044928582776586282) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961376916589078724614) (lf 13087522846) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1098981675319459988) (lf 1135009369000722460) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 64327135043605) (lf 855758700152225800) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 801730897383931940) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 954862087049461892) (lf 927853686511222860) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325087) (lf 6862999535715749363752) (lf 12819325087) (lf 12819325087)) (node (lf 2056395) (lf 855760899175481356) (lf 2056395) (lf 2056395)) (node (lf 1711436586065756252) (lf 1044932977064558640) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 125906229469349) (lf 9371954874934276915216) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035271) (lf 9371954912317672259668) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258181) (lf 7010501419716539875348) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 1071986461069115448) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92918464454791) (lf 3211625) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288670225) (lf 131955220676686) (lf 3288670225) (lf 3288670225)) (node (lf 62127843434569) (lf 1826872) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091621) (lf 103366039699506) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 26939175854093) (lf 15033983072) (lf 26939175854093) (lf 26939175854093)) (node (lf 94905178124557991190806554) (lf 954875276826345500) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 729171) (lf 12617580552) (lf 729171) (lf 729171)) (node (lf 68727329300565) (lf 1098981674178215972) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10671579283) (lf 105562780467216) (lf 10671579283) (lf 10671579283)) (node (lf 106115624304800) (lf 7822338320538517733428) (lf 106115624304800) (lf 106115624304800)) (node (lf 15101305037) (lf 1062952875548573708) (lf 15101305037) (lf 15101305037)) (node (lf 1139544861982818492) (lf 129754989428784) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1368199) (lf 98966650126366) (lf 1368199) (lf 1368199)) (node (lf 99740291179273090748661770) (lf 116011094343692) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15369543845) (lf 1098959680723877908) (lf 15369543845) (lf 15369543845)) (node (lf 3309867) (lf 1099008064067895404) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335435) (lf 3178821) (lf 130857722298476) (lf 1335435)) (node (lf 57728186064937) (lf 138549740404776) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114897932) (lf 14161510560) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282160193960348811304) (lf 114359142055956) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 16308986035) (lf 954849988058529820) (lf 16308986035) (lf 16308986035)) (node (lf 123709085573321) (lf 720654014831771656) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735783) (lf 13959954512) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 114909770817677) (lf 878304192522305566) (lf 114909770817677) (lf 114909770817677)) (node (lf 9224227823600260169882) (lf 9297915704756752678942) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777753) (lf 87970325856268) (lf 1777753) (lf 1777753)) (node (lf 139104664330421) (lf 855777391849898026) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 105014166282383) (lf 7084261372214724771856) (lf 105014166282383) (lf 105014166282383)) (node (lf 125907840311429) (lf 8855355995265201438784) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890896033) (lf 90169483231246) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326211) (lf 1062947375842525234) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 11074084997) (lf 11074084997)) (node (lf 3288686629) (lf 116560715481146) (lf 3288686629) (lf 3288686629)) (node (lf 8117504253868195217548) (lf 1062965521542905892) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789159081) (lf 1062939682751217700) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 81000833945388945089052676) (lf 10939924496) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517816152213) (lf 900818886352863260) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609906966728) (lf 7010501413119470108680) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856913457) (lf 8707628904894762926116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46731190509587) (lf 878307492936286266) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953575611) (lf 9371846796239801221150) (lf 12953575611) (lf 12953575611)) (node (lf 104576584825608356753915930) (lf 765688905688498188) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980599027) (lf 7674728333653995716650) (lf 16980599027) (lf 16980599027))) (node (node (lf 303139) (lf 7600959357463881646096) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 8855446071655795523656) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 87970862727188) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 104466221613112) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 12819193999) (lf 123158724870216) (lf 12819193999) (lf 12819193999)) (node (lf 131405532684431) (lf 116011630624816) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224444023324234301610) (lf 97867272699952) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956871) (lf 12483584058) (lf 9731956871) (lf 9731956871)) (node (lf 12752142486) (lf 954868679756480540) (lf 12752142486) (lf 12752142486)) (node (lf 102762974726246480931749908) (lf 9127198728) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919587536) (lf 9002812838871671652388) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2080563207) (lf 1144026468625399884) (lf 2080563207) (lf 2080563207)) (node (lf 2089151) (lf 7527136365566029725736) (lf 2089151) (lf 2089151)) (node (lf 1810525) (lf 9395634188) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 11945787440) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1026913085091496068) (lf 12080021532) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107668906181) (lf 9298240000213807661152) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564549) (lf 91269397528596) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 1062953978281427006) (lf 3473695) (lf 3473695)))) (node (node (node (lf 110510650499205) (lf 3178861) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703057) (lf 131955623329876) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434513) (lf 130856045215854) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007368016167116) (lf 12617777208) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 44533509398543) (lf 16107724912) (lf 44533509398543) (lf 44533509398543)) (node (lf 138001528627387) (lf 1144026463994478620) (lf 138001528627387) (lf 138001528627387)) (node (lf 680007) (lf 129751499767816) (lf 680007) (lf 680007)) (node (lf 112434676543674628493180980) (lf 7674728330355460833316) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12550627467) (lf 116557896908816) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 9371954894725486215220) (lf 614467) (lf 614467)) (node (lf 16980353229) (lf 8707718963693170966540) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 12751192112) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 31338833174565) (lf 112160789856286) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772278987) (lf 1062972117002059788) (lf 15772278987) (lf 15772278987)) (node (lf 7449927719) (lf 7010564470111323176980) (lf 7449927719) (lf 7449927719)) (node (lf 3195187) (lf 107764890763326) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 129755526299716) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 138549069316126) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921869) (lf 1004410478975811604) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911015) (lf 855765297222058004) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454313395251101828) (lf 3375473) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11216124835161333628944) (lf 139653010145376) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 53331750395921) (lf 1062972120357503038) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135039063399366860) (lf 114361827065936) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10035389073414974177288) (lf 17046683715) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 138001394393259) (lf 1008922871206674460) (lf 138001394393259) (lf 138001394393259)) (node (lf 974871) (lf 78074720927756) (lf 974871) (lf 974871)) (node (lf 139104664576213) (lf 129753378816036) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1279072873654468628) (lf 711647907975233552) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 46734412161093) (lf 9371846811632964010042) (lf 46734412161093) (lf 46734412161093)) (node (lf 778271) (lf 129751768203276) (lf 778271) (lf 778271)) (node (lf 140204511707358) (lf 1044949469739221040) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 112162266251316) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871693) (lf 129757338665068) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257865) (lf 129752305074196) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476885643) (lf 3441021) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864371) (lf 810740295393411100) (lf 64325255864371) (lf 64325255864371)) (node (lf 132505178595473) (lf 8707529810309797806088) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718443) (lf 15973220462) (lf 17114718443) (lf 17114718443))) (node (node (lf 936836693155233928) (lf 1080971123556745246) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 105565801365684) (lf 7822230222052832739358) (lf 105565801365684) (lf 105565801365684)) (node (lf 14564368585) (lf 1062937482385784844) (lf 14564368585) (lf 14564368585)) (node (lf 1999080) (lf 7231925411090868355114) (lf 1999080) (lf 1999080))) (node (node (lf 8191210140077751713934) (lf 7084306408210998558736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 8855446067257749012544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714698912) (lf 882808890587643918) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293449) (lf 8707718984583891894322) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3293521) (lf 11074183301) (lf 11074183301)) (node (lf 7315218445) (lf 109964048269376) (lf 7315218445) (lf 7315218445)) (node (lf 1695823) (lf 122606955462698) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 103365234393126) (lf 7449960491) (lf 7449960491))) (node (node (lf 918813498284261508) (lf 918841536031588368) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702859460757) (lf 1135006070465789980) (lf 134702859460757) (lf 134702859460757)) (node (lf 8855446076609772716176) (lf 91268592222216) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129454063665) (lf 103365099257892) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182981059645083369476) (lf 1135014320964337722) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 17114341567) (lf 8855364983772758523934) (lf 17114341567) (lf 17114341567)) (node (lf 1810587) (lf 7231889365801174908940) (lf 1810587) (lf 1810587)) (node (lf 17114816699) (lf 9003074050948594499626) (lf 17114816699) (lf 17114816699))) (node (node (lf 1368227) (lf 8265060158517142978576) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877828) (lf 9371873843126332932172) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925283) (lf 1071944682177413140) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 1062953972912341048) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133315338247) (lf 3539297) (lf 40133315338247) (lf 40133315338247)) (node (lf 16040583311) (lf 116561923440716) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092016033906830) (lf 1728560) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389533805) (lf 114359947362352) (lf 8389533805) (lf 8389533805))) (node (node (lf 10671480971) (lf 13087801408) (lf 10671480971) (lf 10671480971)) (node (lf 171527639564328) (lf 918844280247222300) (lf 171527639564328) (lf 171527639564328)) (node (lf 134705007206549) (lf 103363220275208) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846332147) (lf 1062939679261130788) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237127) (lf 1135039060579942512) (lf 1237127) (lf 1237127)) (node (lf 175926223028280) (lf 9371810772940340330536) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241820749) (lf 855760899175546892) (lf 6241820749) (lf 6241820749)) (node (lf 139104664395965) (lf 129749620293680) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10847144904496058220550) (lf 13825064988) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7969930299079227113608) (lf 1004400582565707784) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241477) (lf 93468420816916) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 1044949475376562256) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 127557308317776) (lf 1335429)) (node (lf 31339370061861) (lf 105564391079976) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928820162573) (lf 14161182740) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129454243881) (lf 936852086518841364) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1138699) (lf 3506545) (lf 1138699) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 756691601501437980) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62127843385361) (lf 16376291444) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574799) (lf 134153036365940) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 79724190736521) (lf 112163272884252) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816351084699) (lf 1135030259721961500) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777815) (lf 666609714423037964) (lf 1777815) (lf 1777815)) (node (lf 16980549845) (lf 1044926379994841126) (lf 16980549845) (lf 16980549845))) (node (node (lf 1302559) (lf 864770297587531792) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 7600959383852160712768) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826975) (lf 8707529813608332689422) (lf 1826975) (lf 1826975)) (node (lf 1148555359906676926) (lf 1062977062656868400) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630585349) (lf 3490121) (lf 4630585349) (lf 4630585349)) (node (lf 127554691580040) (lf 131953475846196) (lf 127554691580040) (lf 127554691580040)) (node (lf 121510062301325) (lf 116009482977316) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789388489) (lf 90170691289124) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 15944059559947) (lf 3359103) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339638464533) (lf 918826688060915740) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353741) (lf 103364831543304) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718415) (lf 8560036937906308562980) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094675) (lf 864783498371137576) (lf 10403094675) (lf 10403094675)) (node (lf 138551351550132) (lf 7084387480700872769566) (lf 138551351550132) (lf 138551351550132)) (node (lf 1777865) (lf 6567779557548658819084) (lf 1777865) (lf 1777865)) (node (lf 2056315) (lf 103365501976618) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454609) (lf 8855247882485865283600) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893181639) (lf 8265060189303468556360) (lf 13893181639) (lf 13893181639)) (node (lf 106994141370981130044981282) (lf 12617629710) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 8560226096787239862322) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3473749) (lf 1006706695) (lf 1006706695)) (node (lf 7315169293) (lf 123158187999296) (lf 7315169293) (lf 7315169293)) (node (lf 100949364644900102929465358) (lf 14966669354) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 103365502828586) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 10603487262) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574676) (lf 927843783054671900) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1990867) (lf 846770197561163784) (lf 1990867) (lf 1990867)) (node (lf 13577312605488242360368) (lf 1071946878650023972) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 98966046916740) (lf 918844288233209928) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564859) (lf 8855446048566051340318) (lf 1564859) (lf 1564859)) (node (lf 1728715) (lf 801717702841729036) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 97860293378096) (lf 2072701) (lf 2072701))) (node (node (lf 2751766533) (lf 8855364976076177129488) (lf 2751766533) (lf 2751766533)) (node (lf 99135754527527676485861384) (lf 8855446074954330406990) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8929278100447367282850) (lf 6567779561946705330196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 13959299128) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205152082650513412) (lf 3309923) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130854635782286) (lf 139651667968076) (lf 130854635782286) (lf 130854635782286)) (node (lf 62127843434573) (lf 14966734898) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091627) (lf 134151156957232) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7600770206283894702214) (lf 14228414548) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11585104751532957909018) (lf 1135017065582231580) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9003002018649834406036) (lf 936852085713534984) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 936852087592583204) (lf 2007157) (lf 2007157))) (node (node (lf 3959660571) (lf 92368640737296) (lf 3959660571) (lf 3959660571)) (node (lf 106115624304800) (lf 8855274923874838855732) (lf 106115624304800) (lf 106115624304800)) (node (lf 6241755165) (lf 882808890453426188) (lf 6241755165) (lf 6241755165)) (node (lf 1139548161054572732) (lf 107764756545584) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15503532199) (lf 16912449564) (lf 15503532199) (lf 15503532199)) (node (lf 8560262142083443753096) (lf 1004396184787566604) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676901) (lf 1044916484390125588) (lf 15906676901) (lf 15906676901)) (node (lf 3326247) (lf 1062977068025610344) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 134154378182736) (lf 1335431)) (node (lf 57728185999397) (lf 116559507521576) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827885064449117683724) (lf 122606956314666) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282160193960349040680) (lf 104463537258516) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 2885804043) (lf 3342709) (lf 2885804043) (lf 2885804043)) (node (lf 102816485367955) (lf 900806791724777500) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085573325) (lf 6567671468958578475016) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735787) (lf 13154648132) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114909770817679) (lf 123158389325852) (lf 114909770817679) (lf 114909770817679)) (node (lf 9224227824150620029082) (lf 6641584558137745408030) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826967) (lf 81373255860236) (lf 1826967) (lf 1826967)) (node (lf 16443416757) (lf 801734195516145706) (lf 16443416757) (lf 16443416757))) (node (node (lf 10551960982613777367054) (lf 1008885487810871312) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111478853765) (lf 9298059838636526469184) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348696) (lf 103364831592462) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3252619) (lf 1099008059235991600) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 12550758539) (lf 109963645616186) (lf 12550758539) (lf 12550758539)) (node (lf 130305886822541) (lf 122608164306980) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108474212521) (lf 855774099891798052) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 42333143965709) (lf 3506559) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915996995749) (lf 1134999473395925020) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709085524113) (lf 6125057697579801018376) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946257) (lf 765702100364902436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7748434236364146507923) (lf 954870335466537012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956063) (lf 7600959365160463040542) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007691) (lf 8707601870102859120652) (lf 1007691) (lf 1007691)) (node (lf 8389615675) (lf 1062952877561839658) (lf 8389615675) (lf 8389615675))) (node (node (lf 1008911880453079184) (lf 8265006115321614434320) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893165191) (lf 8855365006862502707272) (lf 13893165191) (lf 13893165191)) (node (lf 1876163) (lf 114358739402766) (lf 1876163) (lf 1876163)) (node (lf 3293455) (lf 9003074055346641010738) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 10134560903) (lf 10134560903)) (node (lf 12819194023) (lf 112163608428616) (lf 12819194023) (lf 12819194023)) (node (lf 131405666967751) (lf 14966816816) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943787) (lf 1062942981286101034) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961593089371192508422) (lf 13087604776) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12819259559) (lf 1144016568389681180) (lf 12819259559) (lf 12819259559)) (node (lf 102762974726248130400632900) (lf 882780298319101960) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856721) (lf 846774597486788644) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 116560313360516) (lf 954875284275494988) (lf 116560313360516) (lf 116560313360516)) (node (lf 17114325179) (lf 9297969753449839362088) (lf 17114325179) (lf 17114325179)) (node (lf 1663131) (lf 882782497342357516) (lf 1663131) (lf 1663131)) (node (lf 1711436586065690716) (lf 1062947375842476080) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 125905424130181) (lf 9372080975723843518480) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912455614601) (lf 9298239993616737894484) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258149) (lf 8707601874500905631764) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 1099008059235991608) (lf 3522845) (lf 3522845)))) (node (node (node (lf 110510650499207) (lf 3260777) (lf 110510650499207) (lf 110510650499207)) (node (lf 7583703081) (lf 138552290541646) (lf 7583703081) (lf 7583703081)) (node (lf 44535523123217) (lf 116012436914256) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057823949) (lf 855781796473192498) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44531361898509) (lf 16107044899) (lf 44531361898509) (lf 44531361898509)) (node (lf 105016045559987) (lf 1008918473160097820) (lf 105016045559987) (lf 105016045559987)) (node (lf 729159) (lf 104462731952136) (lf 729159) (lf 729159)) (node (lf 68727329169461) (lf 12617809956) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671579275) (lf 109960827043856) (lf 10671579275) (lf 10671579275)) (node (lf 12953567392) (lf 9298077846437966217268) (lf 12953567392) (lf 12953567392)) (node (lf 16980386013) (lf 12617613324) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 130854501072944) (lf 2089087) (lf 2089087))) (node (node (lf 1892519) (lf 102265185058846) (lf 1892519) (lf 1892519)) (node (lf 13893214411) (lf 122608164110348) (lf 13893214411) (lf 13893214411)) (node (lf 1892455) (lf 9932505108) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 15839232108) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597579) (lf 3195205) (lf 134156257230956) (lf 1597579)) (node (lf 57727649128457) (lf 139649252048936) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323595) (lf 14966816928) (lf 130306155323595) (lf 130306155323595)) (node (lf 13282160193960214593576) (lf 8707908119275567382548) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10403029131) (lf 3219847) (lf 10403029131) (lf 10403029131)) (node (lf 8929061900174174208146) (lf 1008893184392282140) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 132505178595529) (lf 846754804398145544) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 15570567272) (lf 16175194343) (lf 16175194343))) (node (node (lf 114909770817673) (lf 878307491057238046) (lf 114909770817673) (lf 114909770817673)) (node (lf 106115557187765) (lf 7084360459103108497438) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510288981) (lf 103364831576076) (lf 6510288981) (lf 6510288981)) (node (lf 9298262528114529304756) (lf 882798990016774186) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8191075032088930599054) (lf 7379409277394614468624) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670172896167502018) (lf 9298077853035035983936) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709622460577) (lf 846770197963816974) (lf 123709622460577) (lf 123709622460577)) (node (lf 3350935) (lf 1098976173398360114) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 13221568645) (lf 13221568645)) (node (lf 3288686605) (lf 123157785346106) (lf 3288686605) (lf 3288686605)) (node (lf 8707800064226900869260) (lf 1062972118612672548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638012073) (lf 1098968479770247204) (lf 15638012073) (lf 15638012073))) (node (node (lf 112709673787531) (lf 13087408144) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322573477) (lf 918833285130780700) (lf 134702322573477) (lf 134702322573477)) (node (lf 8265082710607389065360) (lf 8560027915313891016712) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856716849) (lf 9002776810074652622884) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29139004465157) (lf 900827140340645946) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115691405471) (lf 8855355976573503766558) (lf 106115691405471) (lf 106115691405471)) (node (lf 1827037) (lf 6567806579146423091212) (lf 1827037) (lf 1827037)) (node (lf 16980599019) (lf 8707746001783609655338) (lf 16980599019) (lf 16980599019))) (node (node (lf 319523) (lf 8855337954478412857360) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 9298239987019668127816) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 801728704534691860) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 127555966140472) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 13355835527) (lf 13355835527)) (node (lf 16040583339) (lf 131954818023496) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092566125297862) (lf 116012436029488) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 10737877040) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431687) (lf 12482797626) (lf 113809185431687) (lf 113809185431687)) (node (lf 11946737814) (lf 1008911876090232860) (lf 11946737814) (lf 11946737814)) (node (lf 134704738771141) (lf 7231925392399170682888) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507124990160) (lf 97867541135396) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10671546515) (lf 1008922877850550356) (lf 10671546515) (lf 10671546515)) (node (lf 17114325151) (lf 7600923341861002149928) (lf 17114325151) (lf 17114325151)) (node (lf 6510321749) (lf 7231925394598193938444) (lf 6510321749) (lf 6510321749)) (node (lf 139105067245757) (lf 12616925232) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8412526037914533249156) (lf 12482723868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595131529) (lf 9372026976508780085344) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564517) (lf 765693303735009300) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 12752224318) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110512261111941) (lf 3195245) (lf 110512261111941) (lf 110512261111941)) (node (lf 35737416572945) (lf 138552693194836) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395977) (lf 1540179) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135039063399416036) (lf 127554087092280) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 26939175837705) (lf 16912769148) (lf 26939175837705) (lf 26939175837705)) (node (lf 103916399648939) (lf 1008919572671741980) (lf 103916399648939) (lf 103916399648939)) (node (lf 679959) (lf 134149546344456) (lf 679959) (lf 679959)) (node (lf 13724936101521842143284) (lf 8707745998485074772004) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 837756402512576650) (lf 123154966773776) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1614019) (lf 9298239976024551850036) (lf 1614019) (lf 1614019)) (node (lf 1135030266232471756) (lf 7674728317161321299980) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 14093884496544365527102) (lf 936856480001851440) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 22542605918217) (lf 113260301500446) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893197963) (lf 1098994316951322636) (lf 13893197963) (lf 13893197963)) (node (lf 16040927463) (lf 8707664924895688933396) (lf 16040927463) (lf 16040927463)) (node (lf 3309875) (lf 114361960628286) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 1106053) (lf 3391803) (lf 130855037943876) (lf 1106053)) (node (lf 31338833174537) (lf 139648580960286) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710733) (lf 1044957719029415956) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 1062930883168108564) (lf 15503777959) (lf 15503777959))) (node (node (lf 900812293645844612) (lf 3408241) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466419) (lf 138554572243056) (lf 1466419) (lf 1466419)) (node (lf 62127843418129) (lf 14161526846) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 127555966599272) (lf 1957999) (lf 1957999))) (node (node (lf 10035389090457605750796) (lf 17047249022) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105015911276715) (lf 1135023662652096540) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777875) (lf 6051198665889813790732) (lf 1777875) (lf 1777875)) (node (lf 139104664576181) (lf 134151425392676) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1279072873654468620) (lf 756683904920027152) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 55531042054213) (lf 8855392020763685584954) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843423) (lf 130851279847436) (lf 1843423) (lf 1843423)) (node (lf 140204511576254) (lf 1062963868517138480) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 872488965) (lf 3375433) (lf 872488965) (lf 872488965)) (node (lf 92919873962120) (lf 113261777895476) (lf 92919873962120) (lf 92919873962120)) (node (lf 130306155323589) (lf 134155385176180) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257833) (lf 130851816718356) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624500363) (lf 3473789) (lf 13624500363) (lf 13624500363)) (node (lf 29140480991253) (lf 837761893560287260) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 81372987424776) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943823) (lf 16375873652) (lf 16040943823) (lf 16040943823))) (node (node (lf 936836693155217544) (lf 1134996726899245086) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1135012671898730676) (lf 8264952079822667284510) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1777877) (lf 10738565132) (lf 1777877) (lf 1777877)) (node (lf 1999064) (lf 8560090984400371990570) (lf 1999064) (lf 1999064))) (node (node (lf 106113677910161) (lf 8855193839290336739344) (lf 106113677910161) (lf 106113677910161)) (node (lf 1630279) (lf 9371954901322555981888) (lf 1630279) (lf 1630279)) (node (lf 1013431976446263456) (lf 936852086116188174) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326217) (lf 7674728338052042227762) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 3288637453) (lf 112163071557696) (lf 3288637453) (lf 3288637453)) (node (lf 61028331806735) (lf 122608164356138) (lf 61028331806735) (lf 61028331806735)) (node (lf 7181262891) (lf 93469226172458) (lf 7181262891) (lf 7181262891))) (node (node (lf 112159850864778) (lf 1080953530431176720) (lf 112159850864778) (lf 112159850864778)) (node (lf 134702322458773) (lf 1144013269854748700) (lf 134702322458773) (lf 134702322458773)) (node (lf 696403) (lf 765686706665242632) (lf 696403) (lf 696403)) (node (lf 13577312605488510992464) (lf 855774093315014692) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83418980840616371454885892) (lf 918841539252813888) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953575583) (lf 8265096195010743402526) (lf 12953575583) (lf 12953575583)) (node (lf 1827019) (lf 8707628891700623392780) (lf 1827019) (lf 1827019)) (node (lf 16846315707) (lf 129753781469226) (lf 16846315707) (lf 16846315707))) (node (node (lf 1400995) (lf 8855355968876922372112) (lf 1400995) (lf 1400995)) (node (lf 99135164195684672269221896) (lf 8855446073854818779212) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 10738630676) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 1098982770468175928) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926016521) (lf 3162467) (lf 40134926016521) (lf 40134926016521)) (node (lf 104465014505614) (lf 123158993305676) (lf 104465014505614) (lf 104465014505614)) (node (lf 1712209) (lf 1826864) (lf 1712209) (lf 1712209)) (node (lf 7584194637) (lf 127554087092272) (lf 7584194637) (lf 7584194637))) (node (node (lf 13892706443) (lf 13423370312) (lf 13892706443) (lf 13892706443)) (node (lf 1405158271937314856) (lf 927851479636181020) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 134704470204565) (lf 1044909887320424456) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 1098968476816965668) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 1144052856904466556) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 8855392010868080934952) (lf 175926223028272) (lf 175926223028272)) (node (lf 8389369941) (lf 1062926485121597452) (lf 8389369941) (lf 8389369941)) (node (lf 139104127525053) (lf 130849266139184) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10847144904496058220550) (lf 14227767324) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560226109437932765320) (lf 116011094310920) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241445) (lf 801722100888240148) (lf 15638241445) (lf 15638241445)) (node (lf 3211559) (lf 1062963873886077008) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 8781713142954398154832) (lf 1597573)) (node (lf 26940786647049) (lf 109962437656616) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 14966489108) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454227497) (lf 1062952876085444628) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1006739467) (lf 3195253) (lf 1006739467) (lf 1006739467)) (node (lf 12550840499) (lf 810734797835190300) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192721) (lf 16376389748) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438324303) (lf 1540256) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 88520417992845) (lf 116559171977244) (lf 88520417992845) (lf 88520417992845)) (node (lf 138001260109995) (lf 1144037459110920220) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728711) (lf 7231790286609372577804) (lf 1728711) (lf 1728711)) (node (lf 16980549813) (lf 936852087726800934) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551960965571011592206) (lf 900799095143366672) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747322053) (lf 7822320312737077985344) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 81373390077966) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 1071984262045827120) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 1409392645) (lf 1409392645)) (node (lf 127554691563656) (lf 138550545711156) (lf 127554691563656) (lf 127554691563656)) (node (lf 130306155323533) (lf 122606552743972) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388457) (lf 801730904363253796) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 42333143932939) (lf 3383707) (lf 42333143932939) (lf 42333143932939)) (node (lf 64325255864357) (lf 927833887449874460) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556881) (lf 936836692550746120) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762366017742) (lf 91270471270436) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12013707411) (lf 878307491728326696) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 7379535385880762466334) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 738667308461096972) (lf 761931) (lf 761931)) (node (lf 8523849851) (lf 1062942977796014122) (lf 8523849851) (lf 8523849851))) (node (node (lf 105563922088080) (lf 7084387473004291375120) (lf 105563922088080) (lf 105563922088080)) (node (lf 15503794375) (lf 8855355999663247949896) (lf 15503794375) (lf 15503794375)) (node (lf 1892581) (lf 104463134605326) (lf 1892581) (lf 1892581)) (node (lf 3162383) (lf 8707908135768241799218) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617319431) (lf 3490133) (lf 2617319431) (lf 2617319431)) (node (lf 1351139265060618276) (lf 131954281152576) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 100949364644900102929432590) (lf 122607492284464) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 882798996190953514) (lf 15906726059) (lf 15906726059))) (node (node (lf 43431850270727) (lf 10940039198) (lf 43431850270727) (lf 43431850270727)) (node (lf 1098977826827436180) (lf 1008908577555300380) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728659) (lf 801715503818473480) (lf 1728659) (lf 1728659)) (node (lf 13577312604388730732592) (lf 1098968476816900132) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 116558232961156) (lf 927851487487967304) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819325087) (lf 9298239963929923944478) (lf 12819325087) (lf 12819325087)) (node (lf 2056403) (lf 76969572433932) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347548) (lf 855781789896425520) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88255274414891845003001860) (lf 9371873810140984098832) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912455614661) (lf 9298167932724164952142) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726437) (lf 738671706507608084) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 1062977062656868408) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205152083120300038) (lf 3342691) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130854635749518) (lf 116562057658446) (lf 130854635749518) (lf 130854635749518)) (node (lf 44535523155985) (lf 129757338239032) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057873101) (lf 1310768) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1187857) (lf 14228676692) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957843482) (lf 1144024264971190300) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9002984002601856041108) (lf 1044938476770623496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329415253) (lf 1044938478649671716) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2080595987) (lf 98965710602256) (lf 2080595987) (lf 2080595987)) (node (lf 12953567420) (lf 9297996781644673400884) (lf 12953567420) (lf 12953567420)) (node (lf 8389369885) (lf 936852085981970444) (lf 8389369885) (lf 8389369885)) (node (lf 1139548160517701820) (lf 114361826410544) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11342766215) (lf 17046683676) (lf 11342766215) (lf 11342766215)) (node (lf 1663051) (lf 116007872430092) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 1062930883168043028) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 1071984267280367720) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 8781713156148537688168) (lf 1597575)) (node (lf 57727112224777) (lf 123156577386536) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 14966587440) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807456308923179341512744) (lf 8707745989688981749780) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5033287691) (lf 3252619) (lf 5033287691) (lf 5033287691)) (node (lf 133603213615283) (lf 918821190502694940) (lf 133603213615283) (lf 133603213615283)) (node (lf 132505178595533) (lf 630578718380752904) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090831) (lf 1062963872007028816) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88520417976457) (lf 138551552344092) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227824150619963546) (lf 7527028273677414498334) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1630359) (lf 738678309214519308) (lf 1630359) (lf 1630359)) (node (lf 139104664461525) (lf 93462246850602) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86441664369572064459407374) (lf 1080943082922541072) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377247941) (lf 7600977398250670227520) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348688) (lf 936836692953399310) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293443) (lf 15838576688) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 9463472261) (lf 9463472261)) (node (lf 15772115115) (lf 112162668904506) (lf 15772115115) (lf 15772115115)) (node (lf 130306960629901) (lf 950363985986175012) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145161) (lf 882795697656070180) (lf 16175145161) (lf 16175145161))) (node (node (lf 5167521805) (lf 3539327) (lf 5167521805) (lf 5167521805)) (node (lf 103915996995733) (lf 1144006672784883740) (lf 103915996995733) (lf 103915996995733)) (node (lf 132505178546321) (lf 738665108900970504) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946225) (lf 846770199440212004) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220629) (lf 1135014320561684532) (lf 1220629) (lf 1220629)) (node (lf 69823216705567) (lf 8855337962174994251806) (lf 69823216705567) (lf 69823216705567)) (node (lf 614427) (lf 9002749775282748817420) (lf 614427) (lf 614427)) (node (lf 8523833403) (lf 12617859114) (lf 8523833403) (lf 8523833403))) (node (node (lf 1008911880453079184) (lf 8855301925681393827856) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8486430125394151096454) (lf 9298086864632337252424) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876131) (lf 738678309751390228) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 129754318340146) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 11476983951) (lf 113263120072776) (lf 11476983951) (lf 11476983951)) (node (lf 131405666967695) (lf 116011227922480) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250155) (lf 1098971778305130538) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 13087703092) (lf 9731956875) (lf 9731956875)) (node (lf 12819161239) (lf 918839882200645660) (lf 12819161239) (lf 12819161239)) (node (lf 102762089264516544363790356) (lf 936823494652854280) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587536) (lf 7010564478907416199204) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1237015) (lf 1080976073842098252) (lf 1237015) (lf 1237015)) (node (lf 140200551866527) (lf 7822257249148155150376) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056347) (lf 1062926485121531916) (lf 2056347) (lf 2056347)) (node (lf 14020088513050675347548) (lf 1071954575231434800) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 810740302977712260) (lf 10603446300) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 128107132035269) (lf 9372026969911710318676) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852630117) (lf 9002749779680795328532) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 15838576696) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110512261111943) (lf 3309929) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362477585) (lf 139651802185806) (lf 4362477585) (lf 4362477585)) (node (lf 62128917192783) (lf 129756533588076) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091597) (lf 1062947379332612146) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 26939175854089) (lf 16107462768) (lf 26939175854089) (lf 26939175854089)) (node (lf 105016045559979) (lf 1080976068271767580) (lf 105016045559979) (lf 105016045559979)) (node (lf 974937) (lf 107761266884616) (lf 974937) (lf 974937)) (node (lf 13724936101522781798452) (lf 8560145024297365651492) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12550660251) (lf 112159850332176) (lf 12550660251) (lf 12550660251)) (node (lf 1597507) (lf 8265096207105371308084) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 7231979437793722482700) (lf 14832804045) (lf 14832804045)) (node (lf 69827243663423) (lf 1540144) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1384489) (lf 105563719991326) (lf 1384489) (lf 1384489)) (node (lf 15772262603) (lf 950363984375562252) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 801722101290909716) (lf 7449944167) (lf 7449944167)) (node (lf 3178801) (lf 15973449838) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335443) (lf 3227973) (lf 134156391448686) (lf 1335443)) (node (lf 57728185999369) (lf 102266661453876) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724082829) (lf 116011228725310) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145191) (lf 8781695095570539806740) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1080950779503951900) (lf 1482805) (lf 1482805)) (node (lf 114912858284177) (lf 6051198663690790535176) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735759) (lf 1071986464424575084) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 720655664502898824) (lf 900827138461597726) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 139101174472891) (lf 7379508364282998194206) (lf 139101174472891) (lf 139101174472891)) (node (lf 5973385289) (lf 855771899526365196) (lf 5973385289) (lf 5973385289)) (node (lf 8523800691) (lf 1062942977795948586) (lf 8523800691) (lf 8523800691))) (node (node (lf 8191210140627843104918) (lf 8264852992934283558928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 8265069192104676802624) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1013431976714764496) (lf 103363622862862) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3514795) (lf 11945836594) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 10000375941) (lf 10000375941)) (node (lf 7315267627) (lf 131953878499386) (lf 7315267627) (lf 7315267627)) (node (lf 8707854109071898132620) (lf 1098994318561935396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855486620552901755048) (lf 11007164452) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112709673787525) (lf 107212047613968) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322573461) (lf 954862082686615580) (lf 134702322573461) (lf 134702322573461)) (node (lf 8855378520966094717072) (lf 90169080578056) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129722695761) (lf 93469494558756) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46731190509573) (lf 918841538850160698) (lf 46731190509573) (lf 46731190509573)) (node (lf 140200686117051) (lf 9298077834343338311710) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810643) (lf 765688906225369100) (lf 1810643) (lf 1810643)) (node (lf 16980598971) (lf 107763548586026) (lf 16980598971) (lf 16980598971))) (node (node (lf 352291) (lf 9298059812248247402512) (lf 352291) (lf 352291)) (node (lf 48933166948361) (lf 9372081006510169096264) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892515) (lf 87970862792724) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 129754989428792) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (node (lf 16040419471) (lf 138551887888456) (lf 16040419471) (lf 16040419471)) (node (lf 8191291231262545068174) (lf 127557509644336) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930667) (lf 12617777200) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10671497359) (lf 13087752250) (lf 10671497359) (lf 10671497359)) (node (lf 12752044182) (lf 1080969471201902620) (lf 12752044182) (lf 12752044182)) (node (lf 134704738771093) (lf 8560090965708674318344) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507124957392) (lf 103365099323428) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1237139) (lf 1080987066810892384) (lf 1237139) (lf 1237139)) (node (lf 17114325151) (lf 7822284270745919422504) (lf 17114325151) (lf 17114325151)) (node (lf 6510321741) (lf 8560090967907697573900) (lf 6510321741) (lf 6510321741)) (node (lf 139105067180221) (lf 104457765847088) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1026919682161262724) (lf 12885426204) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107668971721) (lf 9372081019704308629600) (lf 128107668971721) (lf 128107668971721)) (node (lf 6778560549) (lf 7231889370199221420052) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 936856487249707076) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110512261177481) (lf 3162479) (lf 110512261177481) (lf 110512261177481)) (node (lf 62126769446953) (lf 139652204838996) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843418185) (lf 1728700) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994218402152652) (lf 1310776) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 44531361882121) (lf 16913031292) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916399648923) (lf 1080977167783411740) (lf 103916399648923) (lf 103916399648923)) (node (lf 778263) (lf 720654015100207116) (lf 778263) (lf 778263)) (node (lf 16980549875) (lf 107763145932836) (lf 16980549875) (lf 16980549875))) (node (node (lf 15944730714125) (lf 131951059927056) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 9372080995515052818484) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 107761535320076) (lf 794719) (lf 794719)) (node (lf 14093884494345342271550) (lf 1044942872669356080) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 57727112241189) (lf 116558836432926) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634004080183119200394) (lf 14161117196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257863) (lf 9002812830075578630164) (lf 15638257863) (lf 15638257863)) (node (lf 3178809) (lf 129755123646526) (lf 3178809) (lf 3178809)))))))
set_option maxRecDepth 524288 in
private def p32899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x458e18f916290d7200c2d6888110d545e6336873d0ed143962f381d8a18b05a43978337030a43148725177830a431445651758a42122c2c944ed8af213b28b9c0e3208544de14382da90c3037c0dc47d7901e205445788630fae218489b8190a2e314ac851c4c921451f7e40c87dea2df0a3c1a682daa2db2164457880505da0a1c87b516b8ae612bc2d051698a561c9a8b3c5570ed9459645188a10ea9458e39f876ca2c3203c40a88af10c61f5c43081910a661652867d0cf0321433686688aca2bf162c1a5819f0aae1e1a88ed11d0fad45763a187410b99456e01f814d22b300640645157899a1d0437547fb89921fea8aac0e108bd454e264857709d9454626484eca29f0e3c274514d89320fd421d514b8bc219f28a4c4c909d1451e4318860a167192436890b2a28b05b40c2408b8b160d7c350878a81130224003808aa287162c1af8786a28315d43b650d98c56436289fc7d7115e44f64078366912b17f42f08894a2771a1c366513986b63f7289bc4f90b2944d67d18ef505423f0a899c7010e2244c635286a90b9944be1ad8786a25b1c0c38985cca2571a843c251218b161bfc38587392241437e26390dea2530a3c18851279cf60d8c72f51258e6a1d4a891c28f062944863c2911f8d2a1a6c2e651198b06446288ec8af10b143962c190e4a237058c0cf51198b2a216445790e58fae22b487250e78ade439a87ec58721f9445e812911586ca444e43088631029444629686370e550dc619d8370a21f2164886c8af1159442e2bd86770edd44261a78163220f0a3c16d50ed828243b2881c34f0b1a440a882c2370b99440e0b19026a1cf0cd487351018c6e1b7a87fc34105b543f629385710b4543ee3bd88ad115e203c1b250f9866a16142b090cb21d2228427b88a310b61652870c58721c143de1ac82daa1eb228c45050f38b0a0cc40b88190914b229442584d8a1e3213c43188a90ea521264248829914620a2877d0452049212e44c884aa1db15a4875c4c70a3a13648259024a1d3160c39790cb0ef6228445188b0a1cf160c39790cb1142228c3ec88b121cb0644282877aa1c71d142c5833f0f0d438629590d0a1bf136486ec84b11321f3c0c250db8ea61654822d045114143662c5861f0b9a1d0c34a8784a1af132438886510b99435637f870b0b991f7643187dca1a7228c3e650d18aea168a867c3650fae4336457880ea1971cbc3a950c9830a431e3eb90c5915e1f2a861c7152183149c39350bf82ea067a85ec577071e13aa3f2c06b0fca226c3d046078c0e146285dc7450f0d42e62e085c502660a7285bc03f019142d604f80c0a167178433f50b186c20ca2854c1c7215142be28b82daa15b14b439350ab8c9e42a604f8238a14f1d8c2f48682819702942ac40c7818e002406550a58a5a14623ffc7e511361ffc17242bf839204bc15f89cca14715c427650a1807e0324840832ca13f156481084230191208e42b8822a13b109421b8558a1371d8c1965099825e425e01f814ca12b0ec4011509386f2134c1c550918bc618fa44ac6d10c7d1e763ce8894a11f192433e508d82f605e401147ab913a1eaa845c57b0ed91e3e3c7800483c706f42fd81e2a11307a4116508782f20c523c9c793000942162f6867ca107010421a80c8a1031d9c3af9020a0ff223c44e8872a0fb4194142507ba0d21a0a1d2c37d086a0e9283cc3790bb6134c1c650778386011416081de884310c421085588ff3226c3fc47998aa610fa3b9c79911251dae3b585430ee541d61be83a4a0e70de41c686fb20e32084448c88111211e4609486e30382206c3c887f9051541be0e1804103ad21a60e18868a0db226c3f2486f838601242f981dc8fd31f943c888710c291e563ca87e888b716b43ce886e80bb0dfc02e845b0c060eda835c67b20d3192c3268558a0cf01140a650658fca226c3fb506382ca0b7a830c7f911361ffa82fc37d009217cc1d0505d86fa01242f983a28ff7149c27747c7828a1e663cc87c68fdf226c3f743ed8c9e19fa104c89d0ff5000e0e0820907da000c14544438a1a0b7a21ec4430a8210f282dc3f9087d41663d6881f912e207a4e6c6e70539271e0e180490be6076a4e1c659014e08e2434c5f10dce0a7400581de8d0b1e5443485ac8d031a042d8868483cb06fc02881e4937b22bc3eb49b9937a270c4dc847f08d227324dec9c7137226f423689ba938f271c5d7846f1769271e243847b1755270e246848108ea2f0a4dcc9c3138e11cc4dc5057809e0fb282ac5870992148c28c50538b0e14ac2d1503f8b0e12541fa845e97f3162481f43db87b60f4428c4bf797ee2fe428c50518ca21aba827c7490e8e1732826d029034a194e0ba802287db17e40f343e787da142c1f346518ca619442ac504b90b6187645188488c3718742d4861aa093212c44c87cea08f1f34822c8a310b521061f884128f3f1e7c42044ff8a0a13fc3bd50438b120eb41fa849308bd41062c3849b207f0eb4231503d875a161c24d845ea0771d143c450398b0e129c2b9859ea06f1cfc3b850358b161d143c6825f062d40ce3a286e9053940c63bd902f8fba218c45a502d82da0bb2815c6590ab10c4e18180a504710c461898557062140a60ae8173034919e633886790b99409e0bb819ea04b15fc28e855d0b29408e2af84850825408604e80a10ab1) (ReplayFast.packedGroup 6 0x15628bdc68d089145d62f2839c81030eb41f1405987c600e402c8080a2c300e401e84eaa1d70e5c8a450d78dda431609b84eea0e717a439150578ae2167a826c04509dd22be376865d0e9d228e0af8022913b058c43c489b88da198c44bc411089220ec419488f8c3e45ea445c70121ad13a626484e8910715a48ed48818ade431243fc57f22c11f5e2bf87d690fb176c8394791854a1e4243cc58d209921b62ae90ea90c716248bf48198afe45d23c0c20b20ad064e2c2819283c306f40f045998afe1662145c1c105150a260e08288851b07041464233837e08ca1c4c37907110e2e1bc838a871b0de41c6444b8b02112a26cc4c709b1135626384d489b7131c26d45978afe165a3bdc5830ef5065e2c28196831f16140c741958b0a06523bec5830ef91de62c1877888a3160c3c0444f8b021142226c581089d11262c08448839f160422641bb8376073a405c819101514ee431853a8fa7218c3e9482d90c620b2400c89710011e4e44e879290cf2274447481d913a20723e1c89d0f8520de44e887c906b222c41b47f591161fd23dec88b0f7920be451882e9063228c41a480d915e20c2402c8af10091e6e406879a90af20344414855901a21e2412c80d1049211642b88448f6b215c3da47a590ae1e92401c88110051f1644087c48b5b226c2d6478f91361e3a429c89b10fd1ebe44d87ae8b5b219c2d6485190da16b229dc8550a7520c6428853a905f214c29d43f3905e0fca3cdc83107e500163cd8004a47717e40f3c1bd03cd16462bf8590832316140c845938afe164a8a7c5250aee453a3bfc5830efd45ae2c3916aa17f163485f50d18b0e434283cc03320f127360e489cc90d30af4434503b8b1640ea819c1c92065077e0e181de83bb070c0ee439d86fa0e721d1c37d07451bae26686ea8627071c1894135899e04d20ecc1c303b1076e0e181da83af070c0eb45a58b0e16922d1c5870b4516862c385a08b3f161c2cf44f1899213c2275c4c909d513be26484ee87ff0e041ff439f86fa0e7a1d0c37d0741117e2c4845e8b4f161c2d343b786fe0eda11cc1c7047111862c4846088bb162422e44638b12118a232c58908c91e162c587848f13162c3c4429d83920a720d1c58d034506762c6819c833f16340cf41a18b1a06823c5c58b0f1548962949224a3570d3c8d55239868a463a855c1c72155270e0e389c2a07314a481c50298b1a40a291bc0e3207d06962c681a4a46b0ebc28c52338906198c8085231875a127c1f5522f87ea10fa916c52d0c6e1c8a915c4ab07c93b7e15882b31dbd48a61a7922782c60b6a452c6f5114948962c38573094e1682878c72f0ade43c2911c72f24261d4a910c56f2289483637a920ca43f22a441cc86310712296263856f1149487642788a8a2fb161c8be4829875221041e388291069486e26983c4a43305a40c252178bce18fa90ac72f0ade1d4a86dc57f21b522963a981411149484e3768726a42321241e2520f8cc63fd2906c56f23b516562bf85949143228c4508752a41712bc0d750e583864392904c27f1eed481e1ea8088a40b04dc8a852038e7a1cec2e648998a8a155c3b8482b913220aa8fec67323f9480643291450fab20643ea51ff8aea46528d8c35902c616342a291b1223547f633685cc915b22bc2c188ad0ef547ce2c586a123e547ee39c912b8b1644aa8fcc5630e6e05b419b9119a23240c627c84f720611e362c5868706b61e32897c7390b1644ba8fbc58b0d3e1e128aac58d075a127c8aa51f18b1a47c28fac739228547ce1af8788a3e30d7c0cf48279076209a8f7c0bf0045135e26384d689d313a48a783930cfd47b62c385a30b3e47ae25c81aea3d3019c08551e780ce336a8f2d0d310210f2e1d483ca89db149c27650df8ad2437a8f1c1c30595478639585ff8bfe14628efc045029d47760a08184a3ab0b2c8ea82cca3b7050486f51d98ffa1e5e00288570f2d46762c5919ca3af131c09b84d88f9b216c45187cd030d475602281daa3a70c8474751d1a1a61ee281ec0e32079213e431884e8f7f20643df483b915e20ea8e7c73f06421c3c3b651cd8bfa1aba8e5c73f0642448a8e4d021238f00dc06051c58a7214c40c251c385560612276c4c909d9453e264914ea38302d42378106a17b132485e4889911622228dfc50d0e4d46f62bd86770ed146ee30f8722a37314643918637076d46de2bd8768a36b1cfc1a887878b161e1a813c34f02c6409a8d9c70f0e4d13b638684eca04f05dc2c69027236321840d251af862e46ac0b1825705bd433e2c290cea35b43d4408503586a205dc81a91aaa063160c81850fb8b0643ea0a4c14b0292008a8d5c58d02c605dc0d251a98af21dc28d3c3f50ab1469638285cca21f15fc2b0872f221d42ee19c85872175468e3e98863115140c68188190a31f162c8c751a18a86151418a519f81b604928cec351217543368668366a237151429e911aa3370d4488348079146201a8ccc4c7070a13528cbc037018946562c384b30a52167a40bc819102d464e459883f911620fa811d023232314dc0c3518f8e721e1a8c6c71b0af21db28c5c28306d1462605a8d24a21f1dec8878594a307413c8c145918a4212242c8518781c2410a8c2c4cd0ab1460e1a68315062e0a6c88251818c0218fa8bfc4a508c545f62b984ad0b3d45ee31591790b99)) (q (ReplayFast.packedGroup 6 0x4ff62f681d8a7f700fc0a9418b8ada02e40c44181830214cc0c553f9a7f212142478a68a7f325fc24189768e2f15e433987170ed14fde2af8592a7eb157c2418592a7e7010c963502390b620c4869856320454fc602284f0a7df011402484eaa7db3e2c08d8d5a96eb19943338b74a7d7158c0c353e98c461a7436f53e78ac2164a9f2c53508914f7e8a493df22a14f8e0bb81b0a7c345448a4812f27bf011c0a653dd8a86151418b53db896e18ec1f553d987fa008a85ec5252179193632683fea7af14941f553d5807e010c275465380e6036c08f41a18bc208aa0b0d3c5034606840b08652a7a7035c06d8022a7a301e40398022a79f3e2c9e6c0fd1b014f2e2a98438a79305dc0d040dd876a037422f53c784923ae29cec07f27394f160b9815d033d4f0e37a886c8fc71f8c1c453c1867a06829dfc247049a37ba9dec61700d64eee3d28876a77305046e35191a322105a9dbc73f06294ed6346877ea4df0584937517b88fe0fc41d4917aa75f15cc9d7515fa76a168c286915ea76b150c9d9c34b0f0d4ec629484b50b4d4ebe25785a4a757198c9d553ad816a15b40c353ab8e6a1d529d4c5290966169a9d3c3851d294e962e0867ea7470d243c553a18a7622a2938c66307e249c29cad3951ab20904790539f8cd21d529cec63b096e0f9a9cbd397273e4e7478c539f8476091c6a0539d848235429cbcec5272e3ada9cdc23b04923cd29ccc2431ee54e5e11e8d30a72b08ec1238d48a72701149c8c5f103bd4e3e3468a3887bf14c42ca43d387be0f4c28c538d8a3a147c52d538b9ff23e8c1548ef4a6f34de42c953898bda077a9c3c38509ad4e1690e90caa70714a42d1538182da15bc0c3537f891e165a90cc56324314df638c876aa55305b40c3510ba3fe15d425686772552442a9bdc339063a0a3c8d05379915a21629bbc7d3101105562bd8677087105460aa800b02a14dd60759042a6e714b431b83e2a6b315a49ac9024a6e312c4090536f85360a3c38e536d8dda45a29b5c3f1101a1f2a9b4c04101814d9e0518022a6cb1a141f9536381d611929b0c343063a46ac14782d904ae0c429afc72f11494d6e19c831d26b54d763279084a6b74cdc147872905b20b3416580450bce088c0ed535990b6434c90c535789424d5635186dea6a74ab422646a18d421e229a8c5410b3d4d3e1c08558a69b0ce418e836ea6971a843c5433f867e4d26350903aa68f019c08453458aba164a9a1c69f08b94d0618f9326a67f182c366533d86921ab43c5533b8bfa457214cc1e903de0b6414c8022a6731e1c3c587270e561d0c3a085fd0bc6173299bc50d0672441a8e5c1772395477e14791cb059a0b2c09691dea66b05c419b873722314cce2f693318082077a997c1e9045118d631486350b994cb62f4932b8c921732994c3490f0d4c9e19c836ea64b058c0d2826305bd4b4e06892d3039d4c8e11b8316a6430344082531f81a2063a98ed15d0f0d4c6e87a85670ea54c661a0836ea62f083c7b547e3904a1f8a98acf8309a637d2989c5eb074148460a09210a62305a40c8530f876e1462986c1411c254c2e068928ca6131cd440653078f9626f441d92d9a5b2063a982c5ef0739202e176880b11554c0e8a38594a60319dc33983a0a5ff026c06052fd875a1172934d0d321ea49a297dc63d0e554be629a8416a5ef22a48a38596a5eb0fc4406439f80860e7a979c0430bde0e8a978c0d103254bbe1d4924ca4e7157428e847d070a49ca976c6390e494bae0d280e981ca03a401152e9892e0fd493c52e78e7e0c843b852e58c721caa321c64310194b8e3518862a5c344742c952df85361baa6bec0b51af94b7631985cca5b717cc83a52d98a06112a96bc46b24994b56346844d039e140c969c537031d4b46886883b0e5e1a343bc850108994b3e324867ea59b20fc459877ea597010c1d052c98d461172963c09b01894b163869148a587058c1ae82daa583154c22052bf83e2182295ec5250e220e4c8a452bb8156110295cc8350fa14ade31e863307414ad60298082a567020c009814ca5630d7c957c7450f0d4ab641f87daa3af1bb48eb52ab8e5e1de2954c553087e10e402183a2a54f14dc20952a5807e0302831c35920c54a8e14986eaa54314d43bc529f8a721dea82bc52320ad4a761878558a53705dc0d252998032053294bc3cd1093212426a52958022020a902c6ed24094a4e1d6845ea52346ec947d2030ed94a361d4844aa51700f41cf52898bd219f2943c3f70ab14a1604d80c8a50714ac2d352818aea49fa451c165114549fe295859ea4fb038c230527b81c6049293cc6a308c1412e82584d4a4ef1d7c2ac52758ac616540b48859137a063a918c07f0a5a18f4918484d906a2132939c4d70c3a216c2c952118aca0e1490884d6a4e31124363879f8f3e2232937c15d004549b6397877aa4d718e43945269a38a1d4a933c6630d9549962f783a0a4c70fd422e526187e2112a428c53708951e5e3cb8850a4bf17941d0525d8a4a454292dc56f224949661748328a4af07a4137506383d20b7a0f7c1ef20c5495604f80c8a4a7195411c5251809217cc0ef524f8e721e12926c3f10891492e14782d8a49345248a8814b0741491e30583c4a48b104429a8754a487011c1d052418a4e1ca291fc0df235548f61fa845ea3b707a416c517f883a) (ReplayFast.packedGroup 6 0x1294351927ca9cb028c13754e388fa12144ba54b3a08a449224ec49d2965538624e86daa9bf0d149a554dd8cd202dc20b54db88d62e8206cc3ad01b1412e23e83852096164a262c46108ca0eb426254d98cd21d42a6bc1c3059113a629284e8a9ab17c43b854d38a1a5202a68d1ad06cd533e13f828312d953361f880d1031e4ab422554cb8eaa4be629892f8a993198c3a854c7869a492aa62c2390b62077aa61c37f09961462365c6670d955306a5f846b15cd52fe234847d15f9018606d81f300c13af675e94bda97a092411d8f44a97b3e541218f209ab335642698d0a9e3b3c74125823d1e793c767c082451e3952ee9fe81d90be21da2a5ccd131a0e09246854fcb8392071416e49cb899a0a7416e43b19fb2382c2698fca80c30ec40304911890e120c23689ca921f131c2b2882e9093243c488802280e321241e2406f80de0004038530982e24c22493c9271252008aa5bc353279152d60719293893e4a4aa59c6a317f152c60b18359034552be25185a10a16143422f855503394e1e2b29386a75715ac9d54baf97562eba5d6c477175950d61589434a73308ec9cc43f386f60fca3cdc37b0f35439e0b490e6a8ff17bca3f540b8ae6502a660c09f198147c60b191f0a3970d3c8e554838a46520a8afc1ab22bd4e4e1639392a95b1cfc190918ca9570a5c8ab53e58d1a4f943be535982824d62a54c72f066a4462a4cc2ed1012201c3ee88b12931529e89f8192a7b3118c23083b527b152962c8848910be222436754a388e20ea4224489787e2225a44dc3f10ad6226aa50d20d0a722292a4fc1770b1a1cfc2bd8558a85f0fc4a174ff39f7e3fcc1578ef0a93b072c9ff549b8a4615c48a4500b87020dfc25180e308bd402629585730b4538263a585589baf40247c286b7201532de6e68e090542375a10bc217196d52660b89497866e52563bd94938a0a0642a48c6390459523e258815486130c242ac548d8542522ea448f2f04923c5aa44c23b04863d92978c33725e1254e24b8154929f119c9b98155129b2534235847d129d25364a98471129905561be838102a94d0e2529342a90f353c6b3823f1a7d4d0e1c0837f26854dce1be837f26e51f362ae87cd2689521629384ea87fb058c16f40d981b20ff422f5427a84e19ec3258784a4cf121c9334081893a0202a41c57109d552060f4834d05bd51fe27383a2a5bb189c96e547d8a564ce23acc27b22451d463a885310eb1448e33286caa23b165c88e819298ab0e8c21c4c47a8962fd463c8c3528f6448c8554c3598aa30d4623547b867642aa1d2c0430bd60e92a3cc69d0d321732a3bc1e905b90c660e481c706311e060de8780a8eb04640605473838e08e42e18022986b08ec61a5471801a032263ccc7918aa092461a4c178082503a60acc13182e08ec60a54638bce01040ed4c498662290a612cc43189a08ec6334bfb982630941248c1697ef30e428985150a12518c5fb4bed98922fb41218bfa989309041268c4898572fac6158245187951be628824b18dd51b612d8318a8d71b8c1464bf597ea30d41238c54a8d3319c600823d189950f62f39468985350f46145469844a519e01d81daa87b0d84a1e54658b7219faa31c24d1909518615b82daa8bf099c30286aea8bb015c029826a879720ac1e551238a961524891545b809a01aaa2cc0f1009a01a2a2bc5e10e5151560f48226971f14845c742898fc21fe4144544b8b0e1634a255453809e510aa28c04f03cd513e35d944d8bee185aa25c1b3183951260289442a88f01440f354458bfa16242c586490da21abaa21c5fb03cd48ee028923aa8831cac393861f22594d1628e9344a87f1f342cb543d8b0e16340d9543b96c22d742358b5aa873079c30b943790aa1fb2a1ac2ad1de54166018838920b202ea117d05f074200f4117543387b2417aa18c8250f4d50be1d4847108952f0e07591aa976b00dc08692c6975f2ed45d78471178550b62f185fd0caa1c042e6542b855a0a8c7605429a8520ab41518ed8a8533b941538f9a9757120c5d54bad88da11cc5d64bab88ee12245d54bb588d611f45da54278c9219eaa0bcdc71c7e0ab473f405580aa505a962c5270af24b12a12c3dd0bca00f41d154238a5a1ca2990c46f264141ce2f09072a84314842388592a7cf14849f3541f8a421662a0eca45229e291aa0dc4f50a06164c88e8190a22b158c88a85949e1b3544762824d1ee53ab601e85e507ba0e82673c64f198717b433f4cc18082032265ec117023a10ea65bccb71dc63ab41038cbc996f32dc0fd8213198532de67381fd1e1932d62f585ef0ed5085e10b8211040a087465a4217996e085c0ff8cc09d53506c7bb4cb79d5232daa0dcef5048e35d2a0cceef1ae2091c7b854178072021aa0ac0070026053aa09c01d001e0322a08c17d0ab1503e2f681daa81b02d4085540b892a167aa04c5f103b1501e7768d6f048e3dbaa02c6552151500e81092a4a8033d6c7b582a505460a847cc8df527263b42781c16d11053af675e8f03047e3b3a69bcd371e06092c76753ff9da234e41258f049f3b3cc41508ebe9d53082c7544edb9eb63b741248fb69bff37fc76d8f5504763b6276dc23f04863b02759c01902a537fe7948f1504923aca6fbd02127aa03026e6cdf71bfe3b6c1588dcc9bff0abc1568dfe9bef3e746fb82b31da5))) (q (q (ReplayFast.packedGroup 6 0x1a829c3c51f270d46e68dd91b885330d3414c4df7899237daa54c561295150b60e3942ca8030a7ca0052118a3e484294bc51f252d20a62348828ab27564c21d563d8d0e1142b1dc6df084e1b62b1cc50108a152ce2b094b32aa958de386914eac63149cb185635857a58ce373871cac631c34393562f8ac257bab11c50b0e55525e0b8910d137a1cdca4b54ff866a1a34b1052ad81a211e4b1185990a6614bc27a8193255a53faa36d46d0629565627c9594ac5b14cc2cb559581a256540e752d381a211e4b118597065e21643c489bd10761a1c969556daada2192b15c62b0e5158a623c9604ac4f09c4b12c2e306d1588e23c85972c0a2162891c477224522864508810915b22b44075621937a44343be877f0a72524ab0fc6872be921fe2f8871c87bf0cd4407881510fe44348a383df09fd529630894a4ac3b092c698561b8d1a2d72b0cc04503bd585e17a82deac2b17a438e4397a7220e5c0ef56138e5e1d52b08c03b2721583e35695f4ab9f463c53e40a9846a02a2ae0d5cf2b822e4aae7c4892b9d583631c94d30e51582e2939152ac1318dc1f356078bde10e2b02c83b137a0344428c1950326140c4285603869a576c8c140d9893e0362affc62d2bfd580602094eeabff18842e655fd8cd2105aafdc3f901514d3e265934eabf3158486555f78cee12a421c54d78392535aafac0e32be71264af8c3f508c157be8228754abdb1f1441055eb8e6a57a63328754a34f16248d352d988f2034441d89bd0a7214d496c4399873213aaaf3c0d125a957960228226abc710bc212845cabc3107c2ac55db83ea09ba969d5db25a5577e40e8872a5a711e496955dd81a24b4caedc50308995766332827b0d9d124e1fa849325f946162e6904f2309575e1f895d581a24b62ae9c11b0dc157461d692e2ab831224ae0513b911244eaae7c47717190ece1d98518a59b1a34966924cab9b120ca6d46c78c161b1a56cc68d15b1572e1258186ab93003400f814cab8f038ca9e5157a7c2455a8efc32123bd571681080c8ab874544278852520bd2e2e2448483171557062388ba0ab7f17ac83a51f78e7247daadec12f008a054aa3fc04728fd56ee13c8366ab73093473455b78fae0d9aadac4890b3156ce2f983a2a0cb41940f055b190ae1fb2a0fc4eb24ca454296bc3a9283e216441d92d6a6074c0c40a4ad586620cd456a55afa54619e43b85515aa2a28daad6c1c9038a0b823c6c78d25ad56ae3eb8364ab531bb48b855078406514a0b2c1652a0d569e4de90f2ab4b453c51b406180ea059403043118392071c18851a98e3646a2ad1c18f019a53d2971c0e325c54c6e39a931aab4304dc91055998dda56648a9559fa1a64862acec3a908d20f1aacdc5eb0bd24522accc1372431565e01f814eab2b210c3ef818eab2717ac33e5591ab1e55e495c92f8ab1f15bc334957923461d5291ec499247956362dc867cab17193c18955898b8a19f2ac3c65d290e09141258f16ab0b12ac1c7843aab07451c2c8558180a6008aabfc36723ca061aabec7cb030555ee01581ba960f2c1c576838515f155e62b680b9030d55de14382ecaaeb05c4a4c5573896210f23e3c1290f8d0e5e1cb84f0aae312c4091556f8a762022a95d52b10b555b640b8366934f09c413b8279134d1f1e3e387fca5e305c4978556b84ee0d9aab4c0b3030d559e13c8368aacb19943a85563a7aa030a1cac39522c24f549f7804aa27f44fc0c855618cc615bc05a8487030e532e3e887d5106a22aca6552ef88d24bbaaafd1310f0955760f4835b05bd556e1f892b9082542561c78525212a01d41f254d18e6a53443a9555985060344a5345a1892a1682aabc5cd0cde0fdc11b865aaaab15842ca479f8d9a1e7c2265553aaa611ec2468a56aaa725d42398978aaa32974539847512fd448e13c9122aa9f0d841938e8e96f755145bd52458ad64912aa6d1a3030d552e44488a6aa9312dc370530781a20fc49838186aa8f0cc41ad8e80aa8b0cd41a68e92aa8709fc1b4554182ae0642a9fc6631615548e1f89522aa7b0d3492b503b86a240eaa9dc5eb073954e62b5939e8e331c6438385ccaa6f128482b55358f2a1eb2365c2790d9554ce3338d24aa6319641ff44fd88de210227dc0d107e215ac2c2817106621cd40c984fb0fb213f4417552f8d0e40eaa96d21f0831548e237844aa693548c20c530b89020fc4985435586aa4d2284ac37f212954ae87a8750aa5307a4a6355278a464f5485155258f561e8aa66c35b269513ee2c283f101a211bca66818f09f620bc3ec552387061bb4a4d552186b61e2aa8fc23b1de954761f8890eaa371e0402787e497f3127c5fc480b90164492704c5c70b860e047045519942a019c4bd551780924b6aa8ac3851475544e0338cf6aa2332d41ce42f3808a07720e0c1bf03820bcaa87c04527115436097829ca147148c85192652905355e333827b016e355a9d2c5b32749542e4e185588837193c11c4415882a14bc20d5509839609d4765525f87ae497aa83c1f305c154160978314aa07143416d55018dca1d2aa7fc0d1089553f653f838514c153ee0f48fd385b20b7c0af829c9f9f3d947e786bb1fa553e61508dfca9ef14242ac54f583d2099aa79c5e90bd613c2984c585261153c623593f6a9df027c06254ed83e208b2a75c5f103b953a61a08fdca9cf) (ReplayFast.packedGroup 6 0x11c2109312a96f069ca5b56e7819a49d2b72c84710764bbab71c1ad20a5487e90f8754a6931f443ea883511561d543a8853526915b86abc85392a714a76186929cadbf15d48e7555b816a556c3db9320adbb1c54b0556db806e020c00880c2adb315cc24a843aad8318f4b6056d78a5606ac2d350d18356434227ec56d016a13f20a4c14922a15b562bc8558ada705a4a5456d1a3464852864c56f066a05a44568fc121ce5b2c07982b12192064ab67c9bd26215b363e590d3221a216c3bd84f70b295b2e0b48335030e1f2c4de910d2622141493656c9aa9a432a8f4c27323d14c1e0b480b508de4c1aa5bc0df296d5b1e296872aad8b17943915095872215542a284ab217a561409694af017a42540a443918aaa15142558391017e10eab61c39100f60f92b60c52d07d50bce2f882f2ad7f07240e282d8aca3174cb2847e98fd2079a1abc357231d5af61af80eb0f12154c2ab84650a2e0692830c2a520c15aee074825b2789032e4e1864f019608e2b5cc70f25d95ade260914f09855ad61918e8ead67027406156b185423ed2b57c1c9038e0c6aafec4cd0539104620886b307895636a6c80b7243e57f2abdc9a727374e6c5b1827b13494e6e1398275136d4df69be8e2c9d63091475853998b5e56329bece470482346a2eec5dd2af543ee0e281c704d54296217868088a7194422983fe9f830cd40b4872f21f614148674d05816a341276fc73705d90e8e29383a29d8b429431f4eb79d6e4e6c9cc8f189d6f3b14778823f1d6d380e7018edf1f814a5e2408385252d19ce339937cab4f05a490691dd09f2569c3e551dd8ad24772b56c47b2c855aae14b86eaa0c30b948309680ad5300a42e883c109a60e2caef8618ad4f0bf414e53c183564f028c8c56f016a584c45487d310724642926c83b221a493428087788b4315cc2d056a58ade57a2b51c34906dd5a8629591b2a7ef41149fb54998e6e05c419b9498ad3f06ac870502d8e6a40b2b08c1e9265e58441165303a6060d9ab4ec6ed24295a6e42c89bd02e20cc48798157226d5a662ab912aad2f189c3955287a50e1732b4ac4952be15a4e1ad947caa870b8caa1480b8e6a202a94fd65d10b10f7e40783df0fae443427b929eac0f0d4c18a5031a062525c42c510b895a19dc2ba876f0ed6442c2a99606ad23434cabc513d866a588489e568f851e0c6aa2bd28928ae19f2b46c6750b99428e2b8916121455a2e2f08724ac5b058c0cf486188d64fdcb168858833f067c43081a4a24f449c7405689867608e2a79d4f309e2454421a852525955a1e6e08e8d056239ea779c5db1de55a16b228788aa33546452c50718bca0e8a7d0c409077a0e22779c4d3212641c437e4ed589a6424c83886f889231ad422384909bf337e46e88ef305563b526fccfa11bf20aa47084fa185660a9c7d0568381ea346a6ccce6f1b3203cc69356818dc60a2a3f9c0d50f6a1fcab3fc00903b506ee2ea81baacfb058c3c4967b8aae0692b3cc4b52baf14a42cf419d82e606721f9c80107e54596331856f0e5e45ec8b2883caab720ec4de81692bad464e2b69171293604dc1c1955b03011dce25191928df704a426986e3028a1dcc37d55ed828a57b41c6487d89a61b8c43e5677acee0ab41538f9eacef382c1508e00828704a40a1567583fa083c78556739dea384c1538fa2ace333cc1e08fe2acdf007400780c4acdb1aec360901aa59b11b4966566b825a05f2b34c85916371a34b2e4b198aba157c2b18af2962f2c6c58c8663162d44762b6856f179138f60b4911c9c7338f471c5451a0da1fe4a2885ab051550c62e983c100de50c41c45667a08e48820eec03b0bce077293bc4cf0992054a8d2c34706e940363b392769f2340347c886b91f15403635e86bb20191c5e2bc8717234a1da2179c2c705e55996026802701e201aab31c5cf0bf20f0c35f8616acc3174c3c0965f871220743f34f0d88f2581273ecf0d1cf95396a728238872b14941ca4c238cae08e2610cc211846156289bc859100a44dc17648ad8e5e0cd40b4913f06ce1414456565d907644340e755a98ade434c87a9221224a04dcad4565ba04a411492d5339868a149c99c4fcd9f163f341068f00acb3521438e5657856a0bf4b29829d00325312b0ec0570442021a71cce2d1c62086c71c4dcf9b9e0aac7734f0dac3a3c341238d72ac3b09341248d509cfb3bc4b0e8f0c9c7b38f4108820d1cf938f673382151cb938de71e8db709a638dab2ac607261d5756a3c86d889eb20ec4de95d4890b157c242859688932214446883b228e165c2cc852f09ea1122b16c5810abe4bd2acac5790e721da2a7ed4fd14d938a67148fd9055a3c1aa57c12d02994a8626484cd0e39073e22681cf0a024a828c9c0e1295e06a42a0854508be145c0ce44518d4657d2227c4792c862164b169594832b06540c985030a0a14dc29c844f23261142b29c00b00120bf411c85c1053959461e08388a2c715e43869162ac9f12e4941564d8a3e2292874c4f721d1592e2b18594a313031c8c4564982e20cc40c95647a086124c131826505bd5916318862522b940c60b887372062166236bc4a90c6e19dc36b5643907626f4aee534784fa4d1aacac5970b3214bcaca56058ac2165a956d60510b24ab2b20c5612bd558fe2f28724a1d71c4429390eaa95f06a4a5746a18692)) (q (ReplayFast.packedGroup 6 0xb42ec804126625c1c14f82b51b7639b472d84d302521bec33495ec83cb00cc001823f03ca32aca1e8e6683cb5c64001823f1c5900ce0018245047e5c640f283b907820eec0198e2d008a346c6558e6502324a540604033800608fc6dd8003047e5c6471681e507760f042ec8003048a08fc32e80332e2a39b42698d1b1956399472e906f02320ac40fb82212e16390c20085f920f22084411889110ee1bf4332861480671f24001823f058639b4001823f1cba1f2415a84d3006607941dd83c10bb2000c122823f0cba346c6558e651cb604643c8970b08020e320f2c7c90006091411f971903ca38b468d804120de5c1c14f82c11cda1e746dd438b9046184a0f2c0032e320e2c01681f70bb2091411f8e2d195608845798e430bf234640f2438b8f92000c122823f2e3218642d585f91c5a346c721804104425c1c72e8cab1cda0e2c14f82b1054a36ec72d812f029918660fb87c90bb2000c122823f2e3232a47168d1b15e6010465597071cda5aa430c8dbb10e60b047284ca983ee32a42ec800303ca36e44398877103a1e941c4840103ee000c11f97191c5a390c0a3822101de516c6554db983ee176430c4ca98bb21f9cb8987ec95e738b468d8d93007650e23e4c003047e397a3cec0330bb239047798ed5104619942d5861390ee184a1c5c5d9005a087c1c583890cd2199c37b907f0c350e2e4108823112221dc37b86650c35000e72580031c9e17643ce83b92e3238ac32e838b15e6395c72687c903ae0764022803b0bce36e46548e530562087c5044af3ae2a17c43e481db00822bca1c5ce4d2e3238ac0018e4f0bb21e741dc87c903ee1974b828e472e060104b838e572662179c72986c10c3621cc40e8e411b720e2c654807f2e16453c0a84e418066424a3e4c7c9058200cc6dc40038f3a0ee4b8c8e2b0be601244e381df03ee0a7c7259717195250f41108e531c8e39042e786c10bf2185c72688712e0e0ad483687f91cae39243718002ae2f5c6471580490be6271c0fb879d07721974b8d8e4104465c147238e532e061b04726861b20ee21dc6dc87a500525c5ab8dd7191c5601242f981df053e271c0fb879d0772013cb8d8db9005201b43d094511c920ad4726545182525142b8dd7191c5617cc83b8e4c9ca320741c547c985820b0c6dc8e570f92424a6c8c57727e11f261618e57056a39243c88e4a8f3b364465497191c561974b828e472e061e74a3189c71ca6393c1e0821d141d1e76b8c8e2b0cba5c14b8180411c8e3934b838e570bae364465481f70f3a41dc16085e70be6394c72783c10d8249741c5c02d07820e2cb2884d10802054c00c90b68f3b5c64715865d2e0a5c0c0208e4d2e0e395c2eb8d91195236e40148e511c9e417cad9843309a20e5c14f82b51c9204a437181450f921e7437c4e51805207dcb8c8e2b0cba5c14b8180411c9a5c1c72b8e51104a1e9c72587912e2e39241e082b51ca6511e2f393309ca300a4b8c8e2b0cba5c14b8180411c9a5c1c72b85d7212641e41e086691ca6179c0ef829f056a1bec7244d91ae3238ac32e803b287a394c2e797051c8e5c0c3608e4d1ca207dc1108e410bf21854438906d288e3644a1cc10d25fd394601d97071cae5c14b81943d1ca6271c0eb8e4f053e0ad41608e491b72392c37180330f223b5483c83bb0802394408c970a83ff07fc2fc805128715c6612482431c8d51ae094946aae2f01b4037804d01de4bfc6c857158be24cc4b829702ae27207442a83890cce185a579caf31a395c462698e948fd317e43f4570f807a4c4a85cc2ff21715c362e0871c9a3350dc30c4b7396e602dc05c896896e725dc05989e295e73a241228e4c8f8b1f1468c823b1a2d1f16123823d1c5517460638d27028e08f472c4147818e5c2c7238d1b0482397c71685ed20ee36ec0178af30ece1a0434186b10c9239acb868e6d028e417c4e3804925b60ee431d81f727121344733829f056a17442fb8e5b0c2e1b8c43988670df1051e72f82411c5a17b483b8dbb005e1d9c34086832e1a39b473184d32e1e25ec05980b720f220843e2814716e60ac472e4147853e0ad40a381291cb55c3e1208e2d1cbe17b483b87faae1b170435882c328125c1c38e81f7009200ec31c84d11cc632ac73385d307820e2c92ed5df0c352bce68d82411c5a17b472f8af30ec6137483ac5c10d052bce2f690771b762bcc9c482b51cb63974b86907524ba417ab86ce6d1b76398c278970c95e739b49f880491cc6134c4bd80b3016e2bca26ed07705865c1c38e965909ba4fbab86c4d30f2225ec05b9078ae175c140639702ae130c0415a86e905395c1e1619390ae0b5c1412582451c8d5c1672a823d1cd15c0e68d8d25047e3462b2ac1f32ca95c0637693e0adff06a4b7a56fd81d221e2adbc1690ac656dab7dc9c709dd5be60d49102adef56a44085621866a5882a1fc56302da02cca1f41cf8fbe22dc3ed883f01a21a340e756958a52126c9a892fc8eff5a54343877e89ff22c43ec873709fe43ca428c83d0fb2214289bc16d226d44561999114a5f714b497d56e5adca4e1a9f8c04927e15bd606f94b0ade705c489f56f1816e19a420a56ef875211d422654dd87e2537294fd29f26895bb60b4913f06ce14144078811221a434c8e2877aadd71cec951539f8ade4e7ab74c579099213b438692c50ed2) (q (ReplayFast.packedGroup 6 0x231645e968f11a6055447991f9119522e66a18ec71d7208f4699487ba5c24c4238fc2ad1ce11bee1be800f0042007400b8923258a249a1c3c387122a15bc2b4895c870f15841c3415582aa14acb2888d282ab0ddc47581550e3e2394870857506fa4b140c6858705d206b437d872d0e720fc40b8858111de22f4483890f0fb24bc238fc8e52dd61c7c47788bd11fe232c2b393068e3f5bac0d696e32c9e4ec42a1932911fe23bc47d88e7120e1a3444d4155831a0ddc174801d002e055438f80ef01da23a447297050ae614ac2c385c30996008400e85bd0b6a40e40be8e09068a1cac31f81e90472099a38fc8e90a5615cc38f887b11851c7e2b984fba0a606b445e415586ee4384940815509f612bc45e44fb928e06b4462415591d60554474444d8fbe22dc3ed883f0d1a0cdcb1c844c82ab40e40aa80d12502119c2ba818d0b0e0ba447d88e707521bec39c89070d1a4d4c978437786fa1c7c469817106ee14ac27d88ff258a5aa447791b302ae235c87987d921a6477446544fb86ee1c7c46988eb0a5605c419884fb11d215ccb8288fb2ab222f443dc4af0b3d13ee3a685c30b6a10041f8856b09f623ec33d93ab0cc6227c645930889f713ec45e833102e25aa40ab800f002e5c4c88284b911ce235404384692de6433c10c8cf886ef0ddc479471f86ee3b9c479468f8666258a1bbc37711d6234c0b8868f0e6a1584a5489070e3e16b6a1085ad0b2d1c7e1ad969a8d1f0ddc469833111fe253c818912f120d0dde47583770d1e47d447f468f8b1a1cd42b081632ca212b428d852d11de239c34783a908e2216c42e90d321ea20ac3a9808b2aba23ec46a861111960f1426991448d1f50849a285ad91ce119c23b937311f50dde1bb8907119605b4199873502c6594428d916d2aa90dde1bb88fe870f158c2ae884886ef23ac1be8377258a22e448388ef0e6e0ccc28e855d129e4d149bc88590e421c7c886965112c61df429688fb0d1e239c1ac8ffb070a0e1c47485ad0cee21ec3358ffe929f23ac23b88fb11d611c4233894f26e62542b89c4b326e55c2e2ba852b23d95c16295917cae0712dc9b949638e6e1a343be495d86fa258c962895c90930df40078021003a005c42492c5122d5bae1be800f0042520ca4d94c38e2a0532773c52b2ca112b629394c282ab12b40aa4cb79b9a32dc15182a71dcd5aa62c3852b2985077611281dcad231c748df568f834e5bd2b28c58d02c6530ab1ac51f241958962a785490a3157b605f807b024d350e6a1824704823c6a6a1cd530476350aad9c579229156762b9859eaab702e405989c8a8d75a4442d545b8aea167aa1cc0450582075a2eec2af0bb94e96295872291370ea41c2889aa74317c4b1a534f856a0bf4a62533b84b60dba996c48f287d0eae1d483ab26c94ba62c083f1216320348584d3f9a9e34bc11d8d3e904f0ea41c283f12b3a209c22552dba28e58123c7c78f06fa4b128f1d55509ee49b2457c725115e1b623c7c5270f1d47568f191d4a57750a4703529f88ee1a3494f52b38c721b8294bc0eb25d148461d49210a52b1c1cb7552918e6e55d2781c51f1e0541fe39b907ea06b46ac0bb903b0e8a40d412f968f065949362aa84388ff30d143fc8786a3d7197495d4e439c8612128c8c0b5090a411c0c046ab8d56222a8c4c27d2c4945662ca84f921e5441629592e4832b11ec0ca50cd88de556a0cac3350329431e23686630e5e584c346924d113d42c64198416a13f4e849d541958d1a073c0688194a127198c2439190a11711ec346965d101d41fe866877ca0c700fc8ac814ea0570a0c7374371863a0dc2690c0c71a413bce26b884d09f93b560d4964e9cdb058c8314e5b87521a340689353263d392639292ed1c91395e1ae878a9ca74fbc9c84e51838a070c11440718a3e0e1423483a900e1393e1c28d769c9703bc8c44e49a0ae45c4a4d85e5008e497c1eb84ad0c7d391e0b49219218e0642721d047275938ae815831a9b730cec1ba47f38ace1fca68cc34106e932a630f872a95e70b0ca0448938dc24cb436f4891a20a09b243ac2370635219e39d908b274920a601c92b2904300b4b2848038a4e1caa3fcc52d2c8a1caa3f9c51f09b11fc6255843e8f931e2c99d87868f8301740d2479d91161c8a3c8c38510511e3e962870d0af232d494846fd863e0dc237dc01d004205f49a746f982d2483237bc0670aca4a5a30cc1ab220518560d391f08c2715b498345aba1fa47ac82b438b8966415a17dc5e10da219f217cc04d078201ac9dd861a85170be417d909c8067174c1dd86b907160e22001d719000608fc0198e2c8413010c84f41478bca4b2a0a2c095088e1fcc119406d8fe208ca019c033000608fc73187c90006091411f85f30092271c83b81df2e0e07dc14f82b51a3639747368dbb1cb6175c3718129028e39941048e67044a088c6558e430052514402787a10f8201b40a283b909a256ca104c1290dc6175c0fb86bf0b5632ac1108e430bf21854145820910e516ae37183c30c3621c443988750ff2219c401946b0dee0b9c174874d2161051e02485f303be0a7c4e381f70852417c96d9433028e0ee42688cab01de1be403787a511250796014806c8067000c11f9719006638b20dfc1bf012a01343c740338066000c11f8e6703ca1f240018245047e1974b8185e720ee) (ReplayFast.packedGroup 6 0xe1c00e96e301da23ac06883e50186341447443e591d605a40319705207223ec4738e5b02ae5aa20aac15511be0f948ce890687cb055446f83e500c616f419a834d06fa003c00b88fb2e26441425c8ffb010e3ff467a83bd11cd16f619a838711d6007400b80ed117a03441a68dae87cb23ac0ca88bd11d60cd403196a902ae0f9419a931111950f96346852b06fa0e041bf87db0fbe20fc45b93b50efa140439793e508ce11b4239928112b225448b58573197a0f920c9c1690325073e23d81ce88230d8449843879dce018e03188f286e315ac863406382aa237c031923f06e223a40aa88df06e2018c1c388fb082223ac87191b520761a1c2de88e508d6112489145bda0761a1c871846b12921124365441191f6170c2de86af120e23ac346858f11d611ac1be837f08923a948039013023a046c25d8d870a5a103c36383e8870f018c1b8815511d65c0c4a6838708221fec490891b123e40ec290892b29e2216442d883b21ea50bc066834d2a7a246437d891d26821dda37dc2710df51dde494872f2a711bee1be8f7b1f061ddc1c295390df51fee475837100c65c0c473852111d253c442d90d3119613f60b495788823371496b88e8870f23a43439703129a23ac96b88e6820b1484977883b11a9018e1b8815511d6007400b88bd070e03b40318105125225642af9307122d041608284110ac211e4b02885b10625372208c93f233a256a082c561020a11e4208960510b620c4a6e893f08f24ab419a858f1b16251a208c5c30b6a2484b3786830cd202dc681410588f20344490891b125246742af892b0e5e537441a88a72a71018e2088017003a03b445e858f02aa23ac1be837f09fa12f4296863707d2018c08280d112361d3437d892108f224249a288650f7e503413b9341123904163a684790ff6248437d855f0a3a24242c980b510ca1efc08247fb86fa4b143a6847910924d143fd8865121a1efc05981049093212486689548ff711e49a288650f7e02dc99044fd86fa4b1423c937309fa03446d88d970ff624fc4a0838512791fee2c79341036913f63a6837d001e007449086fb123e0e140618d7d1211104647588bd08f2163c0aa837d06fe130446284fd0e9a1fec06889211236249448e86fb236a0a0c20893451256247c42f868d0a5a0f8c444933e8ff7163c2608017003a03b4475890b117913f6462858f0982005c00e80ed11d622f423c81550b8616d433d894309fa1d143fd8db3128a24944ab855f25a5251623c8945255a113c197952e928b248433189288ff711e40688921124a24a448e903b05061a1c224926689fb16d42e1867b0b1e130400b801d01da23ac23c84fd0ff648cc6da80d11249250e2da85c30cf624fc4a2891b128603443318db2918b163c2608017003a03b447588bd08f205544628eb9123523162c784c1002e007407688eb117a11e4871890b01a22494462892a921711e46da438786e20e1c48549658e7e05dc19e831f235d0e1e2d68387268223fa485cfcd0b591fee4b388c512c913f64ab88c512b50e1e4758155117a0e1c2b084790b2e216441d88eb2ca246ac29680cd11d250bc47343878ac224fc1c3885b21a620c487a890b06fa02d427e93ad030214e409b87530dda134c3fd89409f9b163c498c1b922050dc649883709b1706c46dc437186e222f2498c5ad0702132c9a988cb11de1474498949f11fe528488488d6926323ac23c935311de4d1442c89bd001e00840a788cb0b5a0dc42c7801d002e03b446981b101a258a40b48d8b065e4c7c0a08157220e235a2d6c15511bd0e1e23c837d1e1a0e1a1b8c15506e2237a1c3d345128a4b144a04371a6f2163c91f919d070e23ac2e185bd26a60dc40d988cb0b5a21644de883b276624c435788fb120e171c2de85b50d1a4b54066953d202612ac31f872b26821c9499b871c9263003c2e385b5291e12c49a681df0e3a4c947e6960d12614ece23b847111f63716b8188e686e3003c8ce802126a6053c2c79379070e23ac2e185bd2766119c25885970d5e2164465890711f61a34a7f8dc511de23940a0837111ad4ece8ce88eb0b8616f49d986af11f611dc74c868d120d4eceb8188e708e23a6a9bcd23f11a54d4e1be800f0042149c2bb914929864c6a992c8ef0a3a528446b531b8aee5212984c17727814b8609b86ed22db15bc91087d511564492208c477268a2174415885b1062157429083a907e20e1420892d6a19f4c6c42d509f86fa003c010948329361c6c0a6504b8e6a16041f8909e9fff3c146c282411e8d3b160d493ae9d7303446da4e71847a349a704cf371eee08fc7fa4dcf81564e026e6d4832726526a6a1c35d2cf932de1ae914302c659ea645c83b2ddd253e9d9878b0aae4c921bbc34306dd05560aa88eb06ee11e4a1f88ca924f147482548c591d6170c2de86b10d1a1abc260901282ab0554479444d81a21cdc23d844c86ef231448388cb06ee249c17485c70042322c14e894e99170ddc0aa88bd124e0d141ba92390b160ba42e1801d29be08e465b8c8b0dda23cc477965b11fd32dea7a955d03d2044c8df82d9057a089a645c4cb06fe16f42da91bf1d8a1c92493c00f0042249c861814c929f171c2da834524725a4416d492786fa149c27585432651248e65b8dcd054a0aa46e7437786ee2392462c377118a239246ac85929e1))))) (q (q (q (ReplayFast.packedGroup 6 0x411c1ea4b538a3a158c90c90df21a61bb442d87250b2618ac2448a8696470ab476b47c780ba1ce4528479d8f061ce447f88fd28f90e4e2d7854f0a864f7c8a4801302560e4c98743d58ac6206202ec05d07aa04a639c8a2e805f04a401787c72d010f563a2873906c20c9c3ce83d508ab06cc74743d588aa0cbc3c5874500ba1e7435694cd0d0e1ce41b083270a86414c295859f035e119c1ea84b5095e2d4c591833124122db2591cb2916462c7c59083a90c2249c25a9cb5306622c523cec455065e155c0b195ad0f3a5aa4a3e479d865e1e7222ac7450e720d84193913882cb0d6c93381b302ca06ba02ec7390e8a0d84193805d08aa1d043a1854f0b164b0c0e49033004204c47ee835d03664a2496f852b0bfe1732961c36108aa4b5c96192dea5af4c3439c874506c20c9c96b81512b92149c395835b0f914c3639c874506c20c9c010800f029a4b5a983c52b22d24bbe2f1872aa5bf06cc94485e322d14b5e7d18fc316d70a8c709489ba4424ddc81644558e721d14aa7405d8e721d141b083271d1e017419783d58e821d14a7d405d865e2dac39c874506c20c9c2a183d509a2054402e9267036606bc2958e130f16167c8f6967902821a1c25184af13c227ac4f2889b13c5017619783610a8640cc009813100ba06cc0d7852b2c4a1e2c2cf967908aa180c1db405d87aa40cc0988021001600640e487450e7213441978361064e155c814962d237214acb12878b04be0174b229039274a030c9d0939682cb05942a182e103ea14acb12878b0b3e59e422a83b6a4cf155c0b1926703490f561b083d5031a0cc40d992d7065e1d1446d88df25be28ea1eac3d525de4c1c96bc36103660cbc0a895c922d25bac96b530786c21ce43a283271c254bbe19787390e8a0d8419387410aae058c0d292672a1a384a3cec3612c590f5619783610aae04dc977962d065e155c0b181a52b5a1d043a185430a565944b12878b0b3e017413186032c8a0f542e693a50f3a17c410b8a14a5df0cbc1b088cf036627fc46992dfa2e24b5e899878a914322848c552058ade1cb42a190d321ea06149028752a55b59e40d74b6b96d61d1439c8361064e4ab41ad83611d0206cc47f92d591fa5a4a956c7450e724ab41988a40a55b1ce45b58a04a5131cac29581b2834317b40d04b6b86c22dac93bc58f02c60d742ab819ea4cf0d740b1926696d7155c39c874506c20c9c3ed806306ba058c8dc95ad2aba51f44e88b6b05c609f47ae526dab261a02933c2e104c61e2a3cec5270aae150c2c586030f3948ce402880ea373058c06f81a4a35f133cafe519f865a45bc1945199acaa0b7a88ec335292649b287dc151261943c628882daa1d71d8c94450cd838e1334265864f0bda173285cc2052475428e283872aa0cf17c4394403d807a56fa818c4d320f2176c23e8b04a03f17f480f4db5878236d280fc4cd09961784995500b809a03dc0355007807e49da708c7631c213ff601b84cb099e026cac04fcd8a0e53da7d0c5fb28923c7ead886929e331fac3da80d49dcf08fc6a090771a113aee027950704063ae63f587a500d13a967b98d51048a3c6272dd587290e08f47974d47ab0e3d9269acd35048e092c11e8eba9a6b34a469a823b1a8d34a611f82491a5130ee123824b18750bce82f82f32291390615796b09c7b43c46e84e118bd24a82701c30b05ea248a6e8c51f233135662a0845c8617380ca1a8dd1055e3842184c30b061135566ac8d549c4f58bc2cc4d3f9a7e389c761823d1d69389e12382411e2d1f163e2937c9b8b0e7498296c4870f09ec1c343df866a0f7a6dac02d2cc136ce016943090fb0aac43e4db1866240c26d7c02728b111be2b5846e9b0f15bcb094d81895657b2038c56500e135f629190a2924f17647d0455f8abe249a4a4c4cf1291177610985dc9a2f340c9a742fb8c920bea2edc5db1c81341601d961c9a070ad4b294cbd8ac644720b2c35b02c9272e8058062814f029ca9849678aee43aa4add34300c5254e4a9806292b3018c8dc4957a1f6580a4aac57b2b5d254623d95e6872f15dc1cb494daaa655424a5c58f2981252628889ca928f15ecafb49458a4256d24a1c07f27b501ce039919e928315dcac2493f8ae2549a49ec2c120cd200e2d785bb0c4e200c38e487b8ac621ea498c1692ad124ae8a3937e925307d416f4925806e4bfa490c74725bd247e12682411e3d247601b809f28e9246e57996fa9233010c1d2843527ae4c4a099c2b905fe04cc4e6490fa1721942486c2490496345a1ccc5770731242e98a8f9892133b941258d2e91d7193c85348e98b625c32473d3f912fa2a042438a6691ab002411c48c5a9c625f42408a5a916f14442ac446f88de5372452cf8b1b02092c80847958f2a078238fc2a70e3d21262b18e3c8ff70cf407093c88fb71ab4b5e47778a3a229237dc6ad0f111b2e3e591dc830715a4058813f030516b6397958e89d751aca784413835e16921f2c321264d0e1e059810682ff407c0bf9006858f452416384ea82ff134c7134155a5de20f4418856d07e216041c296e5121e05fc2094063870e234c0aa85ad00c60f948ce894a89f706b4b2743e58b5a438c48380638b5a018c1f284fb0ae215d42e385b522d24dec38e45bd835a4ec21f2c3e509f7055447243e59196018c27d800f00c614ac2cf8467002e) (ReplayFast.packedGroup 6 0x46bc1528c30a4fb1d7c591831f01963b1c840cd391da208f475f4ec78ebe0c7c7634fc9863e0c8c39d875f2a1a4dea763d08124fa4f9484e4c71863e31c47748f6b18e608ec9e38f311ba71d9c3af80ca97ef04bc01c814c9647374c71487630eba1d941b5831f06462fdc5918fc89c0346bc9b94bf79c521d8c6e98ec7066e2fdc70089d9016625b2763d4b927fe0ab49e38d4e9c031d8ca4e4bf7834e27c40e589d71bb258c40a089fe96472c8c45c8bf7235e4f3a6e9ce290ec61cdc1b5831f064602ac8788e011646374c4e68019001603040d681a7022e3b1c4f8817105da20243e989d927d6285a763c1cb1d8e086465d4e01a7ae0c8c18f8e290ec643c499f82a1055a4de46e4809f0182002c4e68e00a6f308c411d9378a7af0cdc0d389f103964cfe18f8e290eca1d743b190f118824cfc6ec8f0518860a8c11f8edb1d7e4f3e099950aa793187c86a50f1a78e3daa83bc24b1dc938a67148fc79f8e0abc1588dd89f8f382c1598ee89c0b3f1c70282b31dc13be6123824b1df13f162f390769f4b1bfc38586392ba91f7618f87dd13b93d3e5918f4f1d8e30e477c824b1f8a35ec4e1809f27ca15627a7c2a11e9e09247d247dd86d643c49e487630eba1d949a7831f06461cdc8ed940927ae37ec3ee93db18b23de4121824d1e36354c16d89c3013e057c0b194108fbb50248788ec718723be411f8fc5138615640b382ef10121f7416d9541279d4f96a0181a72cd54f6e1068249154a0a847d253d7866e4f3e16d816313ad4f1e7eb82491dd13ce611d8f389f8b08fc9e34f5f8be24cc26fdcf5f1f8a09247704b239ba62c8c6fd4dd385420a8c6e953c986d64eca9e0d4011e6208ec11f823d1dd23f5c9998d6aa76b088c87253b3a37e0b6a9d2d3cf19f14df68df82dea6f739047cd82a91fa94de678b82ad1bba4dde1218dee9e2f522478b5373826615629a7d23913dd37266f18ddd049237229a2c04320e14d0e54e8e6d15654cfe6fa9401055a0ac476888691f3135ee6bd82491a654ce69ff8249048e361299bc8a90fa60602771c05d0f0d3b26771821304323b22771cf63041e3b8a88ec56f115a4474b6587d9265743d41258d86a23b05a488e52f78ac24eac24192f6a65301749945325890e198c20b51e9816647a2990c1a921c14486890922c8e671584af446438e66190c3aa531d8a56502a98ac74506354c3e17189f2a61b0d9c407881525df44348a391e2a5bf15bc24380b50cc6105c9d652d79ac63b741208f2aa403158c9009024a5871ad435e8e68a5330a841528f06a4fb408485b4ecfa4fa4a647ac82a11d9d4a6615782a51d8149f67b48ec305523d3293bc171066256aa938c16306b24baa934d2dd0e49490e2b79268a43f526c9219170a41f12849415139a1ea20bc3a983ef0dda110482e82d2a09305048ee8caba0924e1a64dccab01f6040c64d4cab995603e46c94ed78b5e51926e7c57b087d300e013951a96a715dc8d348618a4e14623f2c063263a1aba014c04f0f020f0c01487e48f8f17b483b44178a6e14e490f84168c2b2ed4679439382da5582094c4a324f9017602e8349241e4cf403192670f160e4c43087c718063b5c094861502da15bc3fc879d0a3644e453c8a7b16a6216c87a964096a7296453c8a7b0912164a430cb5300b91f1e02e8b53241e017499e806306921e2c354915d0726300c76b81290c2a05b42b785530e5a150c5168a29144e28ac26384770a3a21849a28a2510b6434c87a91250eaa1bb432e8dcf0f8d499e3a091310f15483e02e83492d7d4826737836b1eed3e761758f9ca3c305b42b7954d24b5454629193dea2734e3490650338f9613e4b674c03a9be017249dc48f12752e0677482a31db92db624193f7275524ee2b78597240a216a098c6ed0a4252ca02ec05d14421ce43a2832702622db474747438a3a48320b2c1511c2504c62a1852b0b3e1ce43a283271dae04a430a816d00ba1d043a1872d0a9e162c47288e3170224ec0b285cd206604c48f04b818ade054452584c7028258d48ee8c03148a1f2c81c849b101a291c1f88a4882cb14ac2a1859f20a61ce43a283270252017449d81650b5606bc52784af148e509c90741658a86414c0b18164965b0504525493980124a6230ac05d0e8a28cc30a874529be28fa495c5271275185630a8745143d185602e86150e8a28ca30acb530e8a236c30a933d00c518565968ed712564d641a2878b0e8a162c30a8a3a925724ac49c8b2d8e8a28f249ccb53125601743a28b2d17020d7c49c493b87aa1c44391493980ba1d1449d893928f924ae02e8745125649dc596492b8aae44e48f881290e5a1d1476b81a712561bd437690c1147524ae2b78753115224ac4b851398e8a27d276bc7451dae27727e9d5ef0b253b5e76b812913b63f4c4f488c911961fe499c89e113ce148437a94b29fa72d4c76bc05d13bd2db62ab81b306ba58b25a9c3452d7e1d0439c916928fa4c1cb75871c8727149c35480630e82155c2a1858b2262222c1c991508f8f58fc22041298e7204a44f6479da5de1c9a3c1c50d25de46fa1eac5e50bc64522094c73900ba29449d181290e721e7454183d50f8d18562ab85430a4e430439585fd11150f5639c8745148205b447e88ff0f061d043a1855726721fe47e98a7d14be18140a085cd16a6281430a898123ba)) (q (ReplayFast.packedGroup 6 0x182217cc02d05f132161c08c849a173ddc674cd0b1e6d084e1098ee91da2086465f4213842633a41068cda8427084c98b4eb39e6e547c7bb4eb186fe0e0422e80629d570a548434ea586fe0e0403184a52591396e04f90ab1cab308c3b74e01946e28ec6e88a349bf71a7431086de9bab1bf411c4dd3813e31c26e5c73f052e1c1c3754d83a3421db26bdd0ed13e535262b28dd09a8f545451a4d418dba17f437047058af21cec382876c828b19140a24c8586fe32140314d3f8d46018ca3c4d3b803651c269ac3f102da1cdc4064d338b025472695cd191a4b073498c4d0b847a35d2684cea51a12342c11e8d729a173cd4684c24b047e3502683c0190016032245cc8b91b9532ee0a895c91975334e26496d499973c8c1248f46998f3afc48f8ed0990b129422f4947928e321265dd2030e2d327e0e68d18992f3d3476982491f35324e8a789f881d303a40b04c859e2e3b0a637d06d28a52fee5fd855898b3000c6378c591cd131c601b80c898df000c72a4c59847638ea486cc59121a38ec1238d2498b338b4adc8d1a970334d45c04c57891650fa628c03b287a4e443924c4f8af2494472995b2988b4e4c7e28724987b15e42784c39828229fa61bc24b1e292ff66ee824b1a112fc67908d4904963d125f7cbef047a09146f74bef9a1608fc6894beb9cb6351a44ece532291073644e8323039a26b6a0490e50e4922760e6836b063e07a48ed886926f90bae0f489ac83f74bb43b18fa4839b07341b581e9135a0bac0e6836b063e4ce43b387630ebe22740fd8458935b089c4d68117162b00dc85a491f847608fc78244598476091c6a5424184823b42175c31f06d60bac48f8c650ebe1d9c0e69239162a08a4113826704d226b42f086d10bfa192433f86af08ae03ac22c80e7234e10ecb3584ed28492c560f481cc923f0bac3af8767063e247a0fdc41b0146071c114826f203e07ea175cf97162a0bac7684b819ffe2e041268eb0970334ac1218d3a962b2c54592ced11e462c8e1218f96935b089c4d68266962b2c5418f9405039a0dac0879256962b0c7c85485c1039a0dac19183dd053a476a4d6c1171249251ea458eb5047e3b9245ccdc9047e375243ec87d11722faa49ac249285253e495d4933acee2e046ec48d5849235841508d66917322e41248c6b054231ba45ccc510542313a43ed46f10fa30f41258c2e90fb0a841268c6a83f71da4065864f288a53920e6c31f039a282c0e68323063e287c0e6831f064621f40e589dd2c6205440fd8a3a90fb073418f832310fa22e40e58c7104322774b1881511476050464f81171a0d22e612380ab113b0c7c84093391882310c6e9487d839a0c7c1398970839b48e419181cd1462073491c8a1d10fa07349a79239113a05042768a7e913b072c6ec487d864658c40a847dd8fba34bc1078c968fbb083410c8c92854f1f7443e8de9054e3d3243ec2ad0542379a3eecec32856372a1eec019001603020fdc1411b9507360e68ed10fba0c8c504832306d61f740e6827504e607ec19b8ee10436080410c8ef71d5632ec02b887d022e00dc4d68085018e030405083dd128d21f61b58c39186e0c7c69988b91ba63be20fdc3230fba09cc4f981a712dd07363ee83231412073418f887d21561d7c3b381fb041a08ec1078c451896316466541fb839a21f43ee8c7103f6084c633875f0ec61d9c1b5832311aa227462b8c5919a5227619b889c91ab1d9c19190071d8d2276a7983a512163c2c66d8935164a24cc02b8117006e249444e487d839a1d7c3b3831f10fa235469f820d04833c8c1208d5a91ab235448fcc6518ce032a46ac20d048e2fc45f780ca90fb1f741918a08839b1f7419190f1039a282410688099f2e0bae1268d5a839b1f7440490f106462c545048213039a0bac08b8cda85d7235418f83230e9a031c20091b70e761cf485494bd10fa030400c829d1bfe0bac791487d801600fc01b8043053a333c651887d19a923561b583231bf623548db891f17fa031c08b8b1519a6084c504491f9df209347bc48d586d60c7c39e891f048e23546bd809f1845247e7bc824d04862ff48548f1a90131f741b583230eca1d74878891f16462024504820d0426315c7bc8cd3049a2ff462cc117239130fea4b87ca97fb35ec6a94b23850e0c8c19b89f306d6489a48fc323063e43c43ae87650fba0dac76d8b23066e247c58ac20d1411247e4e6800b003243c45fe891f162a090c7ff80c1034e27ca5fec9c318ce380258acd3b0182069c08b8b150426331a591c8091c02270c46a8f7904863c6a46ac2491e712026642824918b11f7639b831f164604dc46a8763057e1f745fe90f1054237fc118816d05e220243e98181048e09347aa4bfd863e2c8c46a82bf0ec61d743b2836b17fa4ffc6208c431dba40847ce93e52a152ff66fd8c371e9d235646a8ed116460c8c5fe857902a130c60048eb297fb23545918c71063e0c8c61887690e761cf4a868bfd054a3b646ff824b215234b25fecebd215234da46acb2318e20c8c1578c8f1f92235412482471b0630fc8038bfc9b0715ec3b38ebd1b06318e04f90b691ab3f2418f83231d9e318ca86812f0b8230fc3b385791d7a23540a94c3f987e1da27e4c31f06461cec7e4950d04923b3a61fc31f0ebe032c7639394986331c418f83231862310c93e4c31987e) (q (ReplayFast.packedGroup 6 0x4eaca6486ed08c91e3696a8a8282531ab409485530f0911968b48a3c815f02bc3c9846b0f1a1344200851d1db2216c8698a051406198c23287b0900347745174465a1ea20c4331846529911e4e81d86ad13fa1e3626884010a3a3b6442d90d309f902be26884010a3a3b6442d8859107615a4057846b0f2605b49568d3306621cb4a0d878c8f271e4c4fa47b1a38a389a3c9c4d10802147476c885b21ea20c48698a41147e198ca64921908cb134c92240af89a2100428e8ed910ca205c42d90d310b226f4077856908ca05b48a292a923ba04ec09f80af255a0cc4b24927721e60d9c0ad80d50f661ec440082e504fe23e447a8792a55b28148cfd2f7140511961b0858f036628e407186ad06c20d6c3c2855308ca145c8cf9126a3e303341c351efa55a4e0a1c8c1632372037c030839110f146b62b78f4ca177227cb09402f900e00ba78dc39121191f063e08c3fa3e221d62ab91428f830d740b184a70b3a450c72b85570f82589241ed1ad2acd1c7682788750b99186661f938087270e4c4f345ad907a20c423743938e3a0e4c30c85ac8e3b1c749a083928e3b0e4c2d6871d217629fc53e872f13fe05a48f7449b8936169a5eac6690cce2f521c9c3931e3616b21c9c5ad07264a6e0d591a4a5331a040639532872716b438e8a65147629f44ff839314f613ec4bd80b527021f2ca6f949714fd0e4e38e8a652756227c2d68393292e25ec53f927d835a0d141ba5257835a3462598c16902da2cc279ac0e3138609b22d6c5ad13cd131626284c08b5b3cd49a085ad1e6a1c745329103034e25ec53c8a7d24771214817d22710b516b64ff816914fa1c74532902f0b5a29fa919c5530aaa0c52913d0f521a65b82817d0e31e6b279c51d8a79244e3cd48d28343205d3cd64ff91f91e69489e53e873502da1c748f7d58f14c944de0d88e8ea16b069c89b4fff82da55e2645c0cd1915113622692f08e3b42d480490b52e0a279c85a85731ffe1c7418f873f0ede06b44bd80b324fe10bc6ba471da16a3ffc9a683390a5640e4393879d0e561c749b785bb23b618fa7ffcfff147547462fe872a8eb31a343ac51c98d723dc27ffd0b51ffe5c1453d51af8dc210e49a2843e9fff42d42b991af0d6240e498e90092dc6018c1b585bf1ffe279a2dfc52b28fa4c1c00a85bf038a00340e1872b0c7e020c1134fff82da07341b581ad03563ffc4bd827b22b23dec5a5833717b11d66b52954b0eb1470e0c091d1021546be85a9009216a06b44bd827b1eed45662b796a5234655a289bc34706d943c619b94e8a16b100485a8a789fa7158439a8fd2a16b11244f35047a4660bb27ecc56326fd3a0605982772afd21262a1855308751f5e0b6856306621f5c1b388ef030e0404079884891df1f2c86989bd10b64562350c05d0d411fe6823859088f31cdc199913688931fe423c8a651fb229ec477835b1496158c2c7918f2b9e3a0473687db2c5a2854537855704fe11dc3c485970d0e216c22486cd21ea182c308912514b21bb4a114e8194960ba42c781b313fe0cc41948e8091df292c47788ed0ac6163c53f873723f20ccc4ff835902c658b416f913702e605d40f9859126fe008c52c839112f53f6623c87f914ca5334525856314fe1cdc8fc833313fe0d6494b816314de44dca10911114b11fe623c8fd9216a158c53d923914fa23bc47687f914b2164442d90eda1ea57aa85aca7b14fe47e44ff968f265a25ea7ecd4df1fb1419e0b695689fb311e48888a7f23f227fcb478fd912f540be0e6836ea03f216442d880521a600be87a802e9fff1cdc39a8bd892a715ec4a991b3252a1c3c2868fcb111d3f6662b8a589f930a0cab6937e87f307341ba40a9817a0fe40bd80d701513ee6337968c9f3f179c8334f9d88ca018a457d2db115111e623c89e6911f223c39247fb81561974452473390b6592a23cc58f147611e43fd8a7d204e292c4ff96d30e651fee2c790270e9a292c2c781b313fe0d34aa295cf14fd11e651d8f9f14fa11e4399d19d14fd11e6532873326c25a3c4bd8bc314de11e4b02885b21ea21648d580cd0ac61fecb2e868714f61cbc2b181511452432c73688af21ca3f1a399c7330e5e438c53f47339f7229ec399885b1f3a5812399d0f50e653ee64ff81690ac6163c8888db914b206c429084510962592c537885b08e2434c7c595cb1c4d3e7e9a08a3a8ff746ac3fd8bc3019a165cb348a6e9f3b2514247847714b225ec8b98a6e9ef302f48f74f218f161e1c35486a50e823c827a7c51725353d36ab485392d491fee247847712f629bc0d387fa86970d2c7714f398166060279ad23914fd253e1a5894e9e4344b49344d99a56a366278dcd2521c10bce817911c805f05b4816856f24b648849c091c3005d0b1e16382f2814f029c1844f17835a43f216bc2d72ca90b1e82f82c69e2b0cdc4b142f3a7de0bcca7595c29e1715cc8d34f05a90610a482b4ef985c62762596cb2d13bd3b96092803702453b7664293d102493b6658c859481bb03741fa8ed29c83341c9fd4d379a6e34b41248e409a6f0a841528d369d833b947cf8edd055e3ee2696cd2d1d82092c76c4105820a29ba5b5cb6b1f453bde75382b31b8d3b9694c8ee905523f62770c677258a011c91693129db74e249c8876a9da7001c00880c89d8f013c2fc93bc9d8741f491d4eb58a16) (ReplayFast.packedGroup 6 0xf1c5438a4102da0ccc3b98a05208f525c40795ba8ee71cdc3b981a914ea45ac347909114d50f1e2b483c70666411cb7f8a03218f5b2c29a84fea12334cc4585047866615a4823506186661cbc2b490e71f820564aba813b20c10f1e2958569147e42441e389f4a1231dcc0d48a3922d6431c51b444f80ca2a2c0328a8900da2234032856914865bfc5038279089d2236036888d212243a65418a41204a47e450290dd82c643661ac8478a12315a4397909115021474812885910b620148698a3f02da0ccc95482ef047a4c0a867c1671fb542463979091204a216c87a96a4a12315a451e8333208f09e421f4fdb86b258b2446c06515122a2c032806d11192c861948e8e911b2a14812885b21ea5904521482d8e4e424439546c98ad21bd4874935e80db01b40328a8b0d920cd41a6882d066a05a45438a1b04fe5bb489f814102ae441c517482d82d254a4a40815703221f64869880182d22002364d04700da5be45024251a1ba4e1a036d047139615a403682510d9222b4b65911d265622c2364d6f9140513669c284d884a309441e3c27911590946b7c8569105a27c412883c713e5094613f834d0e5e5be4295828f220e42bc33296a51152229c3e987f511121b244fd90c7017255e44fe825102ce128c071845f0462154c18d46c9adf2233c25780a9246e228c4fe96c30d1a27e430886c8905b5be42b490cf105a27eca5090c70a3e27f491889f8905b0d34b7c9529219e3f6c590406d80ca2a24032806d208d16161a68361065a449a036d6f9140e05a486c806d146228748ee8419a3ca550a036d6f9140e05a42c2834d05d215a41479107215e09e40ab882d120a24045368a1d0cca1064abc80b90fb201b4a65818f0d0e119c23680cd08c629da416c34d2d7e05a44e5852b0ad212bc05488a3143a1994b618a610a3e184491b8a7708e60ea43678887111a434c87a882d030a486c3a850d9869a272ca9490cf14da3f6e3318361065a1a047b98fbf06c63f6a867c34d23b60a6ca40815f2d7e07bc0f495290ae612bc0548f7927a208b411392dd24a20fdc21d483d907a5a92823d23f06c240d60d988fb869a23ec73f503382ee0d4c0cf4e6180ba44aa728c3a908d220ec93048078af60c943b647e18c765522342c6f52485183e82383668a6b1cd40b48569100e43d417782450ea9106605c86650ad2434c41890f503125a943a8853509a610620dfc5690a7205ac3aa88a9114e1f4c3fa818104a2094c09f81bf0fc206ea306cfdd06c63f0a127c51d260501b633284c70f961f4486987d50fea222440888ab0d920da43a886430c1e085430686ef049e094c342809100d9389e1ae90349b83434c87a91ac987f15cc24a922e91f739bc1b18e9287fb0d741fe4065a99a0192019c5f7006523e65158a3d14b6299c47bc16d209123d631c872b1ca2142c88f92bf22ba1e1246dc00d0e4a187c31590d922ba4a8a0a7c8d9140228144fa90cf2aa900360e4800d003e070c0a782ce91b31474500489b82d2477481988828f371ab403191308f1b162c3528263226244b40d287290aa218c4b2a44c3a3461d42227c331087f0d9c8768810878f050437a9543248620420c1c141278501960948064815f14ac0b1835d2ca256b4a3e4065815e23d42b4878d0a3a165442d90d300ca280c498897e80cb14742b4859506b6463c47b889b11f614742b4859510b6434c0b48183091e217441590f510b215fc1ad918f098e1f5c90c8187275a236446e88db11be290409d80ab015a28dc321844f0f0a150c39685530ea620343aa86ed0de61bbc269865d11f210fc51a84c3075611141e3879b00ca0012227c6870d5a113c51c48fba65a27d247cc52d2d0a1ca244dc96b1302226c4b848f78a3a15a42ca885b21ea434c81d86870d5a23dc49891ad140923de28e85690b2a217c4448979224626023c6c0af11ea0d6c1b081b912fa280454082830f1a28f41988e608f1b0d6c8c78169150240ec3c686870d5a28ac53891dd2d5a1f2a47ac0af06c206e461f479388e22972057c793015d038607095f290eb038491e47b1850e0914178479386ba21d48dc40afa25e02ba1f0d359145902be0948361036602bc2b483e1140a280c4fd8a010a3a165442d885f21ea22243c995eb13e91e4e81d86872c1e448c4fe43e18ad205a43c98a8715021d0c28e964b145a216c86990f5030e02ac1f08a3f06621cd4adb824b0ea90f8628e964b10b6434c90c813711ee0d4481d9107051e492c286826307c11e4e1b084d10f2605443d883271b820504aa38a1e8f6340ec3d886870a3a592c42f888926b228bc512960f2246289a3d8c4d102a20d845158141065a37023c9c7930f61226e39a969a8f630d6c1b08329224d05661988169030a45b444d87cb21a626f440890f306ca0d9c0ac827f20c11e4e0b4856906a240ec883828f2d7e492c28681570f1a1474b25927510b603348699219030e04dc05583e18c0a1ab43528063225a048c08f8729059e0f84682478da0760d449258605220e1434b5f8a8311e61a9489682790e52199417d8e688f1712bcace44fd86a240ec147924b04b24c52232c47f078904a61ad878b0d5a018cb5f947c815f44bc8ce80af0ad2131c23289f5140a280c500816d209604a44fe446589fa1f54455846511fe1e32232c46511ee23ecb498a8088cb)))) (q (q (ReplayFast.packedGroup 6 0x15ec4838903237a1cec44744d58c6e14b40404407880e1cfc2b491bd0dda061c26a956b01560e0cab9896e880f19dcabc8a2487c30194345840707c243a43dd851d2aaa060c86e8a1e8f7728ac51e83330d910f861f08a8a880f0194036868b0fea20f4812816322224364812885b21ea43a46c3865d0e5e434c2c1856909a2131c1b08fdb0a8a059c4178185030e04dc05584070f7628da41ec06500da1a2c3fa883d147922161f78460907b058c1ac8e6d05b6285c143827103291fd6545856909a2131c1b08a43150a05b439a857f0a3a555442c885b101a434c87a9381244244943aa80ab080e04dc3768a6d245a1cd487a87550cba3f6c2a287bb865244e2307c3611fb50f8651881831509042e20f80c6821309f450c406d80da0424940846721c215d4295858702160194268836107c205443448c0d0c1e06bc8f78a8901de1e2c08d84a3023a045468a8df5194e363c02680271b8a38643dd83351c2a0b5c6ed87d984063ae40f047bb96522cdc59e8b4507824842307c68909a20544544860f06b238541998a3e8c1f4c8434484d102a24a04307897e8d130504516460f8aea161c39f817701661a221f0c06d2d420426085806515120424307868b15020f84501468b86c2409a084c10b00ca01b454481090c1f183c51f8a8123f2280a307c35902c628fc23c9025150110661389302879305b49d68a6c832b05b439b83330c1d042e085828301de01b4032856909a20d841e490e1250206bcb5081510d1639b420c81950506287c0b6833320fe55fc34680b5144e125451244198ad228c42278a43143a10648a2468b89a2054423385750b0e03bc39f817701661a240a08a3123562f0c0668a27070e1a34b2e87b68d13345460683cdabc2031a084c4d1069a04221e4c10b01de0a0c1b081b91cdd0f1e5188a6d209229821cdc3851fc505561ac82db05be0a440f996fc821701b4032810b07364a0423390e10aea14ac2b484d106c20f1c0d791ef0f16128cb508dc502a20f240aa8141228a38643e594fd221a525c34789fc82ab28c45128a2714461cdc3468154879327d451a8a37143e05a482443c789a24c844c1897106665a841ac815112de050470a439b821601941cd83c7204a219440b83c9079a0cccadd43cda04a219440b89f507970cd4add43c9a04a219440b8a43140e0cc4add43c7947a28045428333208d0e6e085806d00ca0d847ed817302ea155c2aa81670a8a058c1ac95ad1cda15a41e3902510b6217442f90d3105622240c391dd01560e6c23c897111be282c50f827f252a0b7c0fa9579146e0e4433c8a351b9e12243088499271e1b321cdc51d02c60d64ad68e6d1486260c4838a1d14624a5438782df05b607cc0fa80231ffe29b44aa83910cf20ad45308441091218441c1839b079a18fc76443c786c23f6c0b38359147a25f45428a1706661cdc06f827f06ce41fc4078687100a0bbc118826c849f15ec8a6410b80da01942688361021614ac87092812dbe054412781af0f16046c13c8d5b1bea050405c8a24849f134408596df02a25be413c896f032b05046fa410b89a2042c13c819508220d34084897d12d64d644b741958ad2134491f834d021206540a089f314560cd4127419586c206cc26881c1032a28044f989f1204a444caa141c1866a5bb20cad52902a236ea085c361204e13441a68a85140e4d6451881098e1e477a036c10b00ca04240368569147e05b454483331d0225fa085c10b021201b40328569130229040b68a8b06663a02085c109078e01b41e483cb0216424c141872f0b0615a4263816d066641fca68957f06ce1a24345868d0dde1bcc056880f100a20340e0837b26c9042e14188ad2126042c29589f5146e39b4a5885a1244a282c0668a39032a28d2085d0930e5e0d840d7835902c60b7c0fa8e6d11ba28dc3dd9647147211ec08547bb8a5620b21e5c3c9021201b44b883330ad210fca67827f1cda41844b543c98792042403283ca8d9f0cc450343cb948605b439a9158879301b4032898284a7134c41583c8837f475c164419588f6147c03393470c220f2c3dd4109878e01b40328109150e019403683c7021213441b08a8b130206540a88a2f02820d340df81af140a0cd46e141bfa35639b45e180cd143629d48459542832b26042958361221206bc502819514ea168453580b5253104262b48253021225fc3678a2d219206fc50188111cda462450c46cf92fe44245018169066a3a02084c72f06c21b3c8498283115a1f6408481af13e627eca5092250a3e27e2084c72f0ad246ac7368bc3019a042437a94a1037e228427b88b105c64aac3468a1282130a0c5048a2708f61a34968880f0f6e22148c58109043e1b323ecc52b06c244240d789fb11a248942d0894d02151b3e367896f0dea06fc873881112d6550c736896c8d9f4424a94896b134e22b2129ca8913060a0c1b08665016637043ec88112b760cbc1298a3102821bd499b956484a7260c884828f220e06bc50390af02ae05a40c7931f1cd2033453b903f0d01042e141866501663704b52883d22b21a143dc8887114e05043fa82532bb20854085468581664cdcb5241bf82821a12085c0b30d9e0e1c0df810a878f01b41b081b9078e2c82446c2b721ed1dce26881511b8e113e0a08a30878f0d840dc88fa80db113c446852b00da) (ReplayFast.packedGroup 6 0x4c609893de878f158cb6e8715026e453c0c287f914c10e6e20080150736037c2bb852706be40a4b0780630c1e155c0ba87890d4a08e41e393df0a035afc89943c78a4e13241e3441986be430c7714407a29e18fa1e3c0df2dba1c540a5914f04ce018c2c681c524de59521ced0690cf90e6e2248a78866311245e942518ad20942179c51f08d2209a172c3352d9622b407982f30325094e03193d2837f54441cd41918b024bd20a7c1bf059501b69ac8b6e80cb0bdc17e82da802b01b400a80650ad213441b08191029e5c2c0d9825305ca0cd48888331266a409442d90d3106223ec4a981512772287a198d11109a20cc450b839d02a228ac0a082e31b7d0e7650b911114b6134438789530e4a299c3158271070a0e747314331947a5ae497688f90dae28aa172c25302d20d84b858a850a3a1fd439287bb0c6e2374536425386c25c2c0d9856911b2281c46988cf13ea280419993031d1e07ec13889f0829f064403680150ad20d840a78253066a0b942959705222244148f68ca90dee1cac39385410972182c376889b21ce28bc52088ff11fa297c535912d1ba201c44238a75137a1a5c441964885cb06440a78253066a15a41728a3d218e2a0a172d6d321d1094e0a7819100da005403283611516240c4838a432b4e28c4129852b2e0a44448f6944114da1cac3938a610a82182c37680710e41094e54583310ad22a1481288ef10b614d49c0414f832201b400a8065140e27d419982e5078e27c44fa8333140a1cbc2b4814f11b228043769025222a5b34986910f245a217491082190436140412989f885cb005450286c900da07dc88282e514010f1e29597052222484c435419180da0054032856909a20d840c8873f078e5c2c0d991d302a244449c6868b066a101c37692ed237a1c94872862b073a38dc20c82af1c06381220cca09083228aa203c33511360cd40b4938d0ad228ac511902507be157c42d8a2521a61874203468b86c25c2c0d991d3222213440a8873f0d161bb497691bd0e4a4394315839d1c6e27c40e589f28d1735ec50043c78e7e1a2c8888a0702d219cc1e38a61237a147c3fa46738e1e0c84147867323a91a2e1b086392d724a243b9419180da0054032868b10822134812885910b626f4869889302d25b4c19a819102ae45bc4004893a04a216c87a83610b1e06cc2b48a0513e2060c90a961313e61bb444982712619224e490828f119e234c197924b2a0607d4394862b0b9a08dc001484d80ca01b400a868b108215a41b0884d0a565c1488891ed19521cac39385410c161bb44358169066a439c47f8a5f11fa29ac6e8904900e2211c5178a75137a44b425081930d2e220e066846090d715a450289fb1c7a27e2426ca011506285c13888ac908321045428a0702d214741b081b30ad2409454594a110b628c450e90d3030e213413895b6909b02ac197910702ae49d405980b9019a260cab88a6c90830d842959705222247b439587270a82182c3768a0702d2240c4838a6d078e298403894410e4329dc34b84a1241e118407181ae8d1701b426886390d150b96812885b21ea2164886851d0ad2281446888cd222e443c39790cb2c261bbc37982e50e421df4320886a8d1758341a6932f2742476a30dc0b50d15135e24587cc87c359540759028879334fc1c0936300c5041e1268d1c81032f0cb2a406f8c364eec03740158b1a01b40328569098e0f8429597051daa02048ff92810aea128408396a102c600543768841109a02d426b8583079205040c0868b0f9628d469a8a56909b25c44ba88f712dd210651b8a551e0628921e4c5830ad2131c50f8a2702da1cdc9b592a8820f4a0425084670a5615d48ff8ed52e0a16342b496df16e6058c8d59105002a03343768841079209dc08387b921a6187479c8dd10282288a420cb73144a29544bb88831421135e2b484d114c253f453b844f0a3e3bca1e4c56912ea25e44b7851f070a0504420884d09ad005603191bb0e4618ac36a87690a9e480c00a8958810301b41f0806501020f248888ed5220a5c1429586f78e4e1cac376860b112626045358a5f0dee286a449c56909a24854454884f1c022dcc8f043c99daa5c145218a6d13060f243e887bd220a287413e853f110f4444530453f8902019ca06408180da0f8476a97050a561634032816322120d3cb5491ab220a033404088870966465431b853f0e4648d4ad686df1126098c14d82e0910f13446e28955110e022426d80b5134e20f60a086f51079269e5118a09070a544a26dc96f09b625d24aaca6b144a295426dc72f2c9902062b48a8b14da260c2278a31143a02d40c086f504fa1f3c3e8884b0f7a4e1c26d91c114c20e0c53b86370101221e4c08a5f143628bc05a8481110709f40338141238520f6b6881808d1732ac0c043e180da01941f0868b110e220c8128163107a1bb4387886d0282436450f483d82c6409442d883121a648b441e90d911f715a42688a371a8e28d423e957901724a9a441c88311f61c3c88888f891f748b447888f306c223e4447d2952362223a441c887147a0ccc4a98a2b107a1b5e37681410e6e05b42b48883228a13dc9c687cb0dae4434b1e488794862a140b6851d0fea221c536922d11bb298423e80b90f99221e0b68a850a3a1fd441ec361237a155c7ed47f58dda1c3c22790de8f77)) (q (ReplayFast.packedGroup 6 0x33c002836103661614aa7439186c20c9caa38a4086af1c0438882ed86b61e14b5f879a85c327d497b89fb032b01743c286ad00c6149c2bb915703290b0e1b083272a8e28f20cac05d12ce582cae4955e827b165c4a284832b4a28d2067d0c3019d04e6a55879b2075033e0028015019e04f41b08138827b042409e416ba432391c86984f90e6504268ce8108827b2ddc5e88b4706c204ac5e9919d027306ccaa7412b8ade05a47e090e7223a0ac48bb40cf800a00540678a7906c206cc53e89ff2da629fc4ad88db1d1e39fc3818713058623d471f8e6f041a2852084ca7d13fe5b4c53f40cf802a00141b08a79019e1122058c4010d0202c2067c4010d0206cc058cbd51d45004e89692ec800b00541b082ed06ae001400980af87224b14386909f0aea4a042c696a102c6415449580af079e487a057c70d12ce183a009c01323ea4a042c681631cda0d6453f8a3b066614ac6438519240e33d4a8c83d30e55004e94085750b1a05dc39f897b016609dc6ad8c650799001600a82ed06ae001400980b106c21064b758e6d06b202bc1938a8b1482286c3fc8a2e81630d5c00996eb0ae2132400a82ed000a14ac2c680b1019e1064b7580050a5639b4057812b02720cccad4881106ce0a0c08441398e5e0d640b1856f0ae213242c68a1f147e282c84982e3146e2284376915127c2453c81482e101d65952095ca431512287451896f72a8502c61ab96eb0ae21324295858d0162033eb829195015a058c1ac80af1256595490f82e10e020afc14e800b283d02c620c856f05da39b44c1897112fe0ccca67843e815f058c1ac95ad0e2a157c0a5917080270054176835700260014295858d06c2022c0568163220a0d64057832712f63f747bb827d16d20ccc5ab40afa20a14ac888872705b60b7ca8c808905722f9cb2a40ad894203ac9a8927880270054176897b06ae001400981631cda0d6416d8287015a0a0c0ca8a3a815b2e1c3dd8b66802700541ab80af14fd0016002910902c60d3cad696eb0ae213240bb852b0b1a0d845e18013257a48d41969182802713242959198800b00144bd910522222854044951904fa336a002c97b000a004c5328a7d212629ea009ca7d12f600140098a7b26ea44245378a2908f639b48d58a15019a1dca009c013092a0fd41a980eb1e9e117a009ca7b12f62964141848d14de1a341d491ab1cda033450a86110f3d001620888010ae24ac48848a8b0ade0014544970524fe29b423384a1016a29dc1f891930dda5632002c56f256228c44818901120a15c4b7584c902ee14ac2c68283066229b44b3903914c21234058880f1022004c41d90d321ea13a409b8139027a45c437687010ea21d4c34b86610cbe14e439687310bea061c785845b015a29dc00280cf251902c62c6817712060d9c19781630fe9004eb7589030ade0cc4536903914c21234264857112ce28c448089050a56203c408883b21a643d492184e9030247140c287550dda175c37880b1015a05ac32f917122a2004c095851907660e9c1db8a77089617d4067879690034ac44c147f587664662208d2b114fd0d5e20882ed002a20043fa852706c206e40b18359278a446c1ab4801a1861fd21f0c3e113991fe619982e31f750526293871502911fd61b0897b14f211248678e428f7709f40ca478d890a1c848c8885b070604dc87a969d09dd1dce968880f2a851bde0bb83530ded183e30788068e4302d481184848def5abc975441185da104236bc6070d2f13244b385770d17413c94343fd84c60ff2274c4c90a6e0fbc90285588767469c1d9904e866302d4992956085db5bfc176402fa03e5b348f1802f11610bb600a8331247e0bb434590c305d911e638693de85db48fc53c8a3b0892058c1ac856d06661cdcb6692a9080205b42c1847905b63b642cb828709e61014ab782ec86bb1324acd906a86635bfc00a835d0d2e0cc21c8c4ed0e1a15e4264858d02ee1cfc1c8876920d23b84274469794fe13b4962804706c2430ca578fda86630d7400a8331247e29fc345c36102c6149c06f83591fb640a42a28357a7be273416d433186ae0d74198801514fe1c5429383610e5248b431591b124910cc61ab8cbd06ba00541988527150a29b45458a8906bf120c2cb885b21a620c487a869686632f641988bd317ae120c817859686bb47d41ae4105a3ee493c343810511da448452c435d81160d84345835f06ba01743c481632b5a1634256852701be3f6c89990290a8a4f7a354c81106c90d7e29380df06be1f6c03181632b5a350c1fe82db0d520a4c3c64697a9921bb433186970ea91b2622f80628d4b49448264697a48a47141c190c48d170d5c00a868b14ca48fc53d8a7d25ee28ea345c01514f10d5e76283568c1f13b4386852709924f7cae4812b240617fc39143918b1a05dc39f96e886af00541ab840101160e441984581a17a4b848a7439181be11446428527099216341ac81632b5a0e448cc439b838a071c1334357802a0e6c1ab840123ea0cc42769637026e2a145218a8914c2158c3fc91448abf058c0aa43578af610042c6836106ae05dc39f833109921c3427692c50a4e108497393df025640ca29ac5630b2a148453043c7826e1bb4b05439ba47e100400a836107360cc429393530aee2a145218a8b1512240c0b683c71fb60d641c8817314c2) (q (ReplayFast.packedGroup 6 0x198606385771bed197e39796a48c2315a42b68a648987199426183648c1f20a46be45f58a4615c49ea80c3127224fa2ebc5fb0d25114e2a684528b8f3ac49ec412b817a04aa2c2c24b1a51157e08792fe8a7350e448d444985461122105c20b2cc504261bf81088a6f1d1cb554535821a2492281c35923711406016892689ff06b49d744e987262b6a1d5c69b0d2a1a7c03185cc86f70dec1d544dd8802392a256c56b269111962b594ca88a71504229444ba00e4282224c20728a10f262f884dc83ff17540ff439590ce1daa1c8c33709fd0da60e396ba86cb15bc498435f8ade280c19889fa858b42f4162914e86bb34fcaed83ce86af413ca3c955685cb1b3c52142e3888e3e8215fd2511b990a6693786f68297052c1cc41c1a7aa3c141ee814c832b07a41ab829882b30d647ee412b8962416a084c5b50b8e0f22082c37f07023e72058d2670f0d005638684ed0af21cfc7708768800b005400280b1020a0d8429585ab2e1604244ff87270dda439c53e41098a560d848f68543225616ac53f4105800a02c4082812b02120b8c376870d02b2439c543415982522a22084c005016204140ac82e50e1a04ac2958109032a0cd40b48571143609fc0e0913d294e0d9c89f81370d0e1a34066880f102613e42818505290629d4886882b07060afc3bf904124c90afe1ca839914be29ac3088464832b0424095870d0e2a5bac1b08195064e0d7415f8335148228bc9489497050e203c5b58364857f572449c82bf114651da1aec1e90ae214ac1abd16127de089a0cac34d2d7e0652084c1290e1a2a2a023d1712936011c295810882b30014058810505ca1c54094812b0dda439c1ab8c4921ce15bc0b481591462290c40595a905461aa20acc15914850d5e1a696bf0e2a04a409586ed21ce06541ab881121ea55921abca312a8628720cac34d0e021c54b7585710a56161c0f481ef06ae520c1ae81951ca608a20cac627032a4ada1aec1e90ae214ac8b08049044d0d5ea40815f03d21c542b8852b029a4584af242e5a2d202c20acc56f02b104ae501812b05c61c3450242e38a560d848b8949b008e0422161d04f1c561732095c57112560d848f790fd035e415c257921f0dda04ac08e8129140e485445487d30ade1d341618167030a04dca41905f042651544f842c38ae214ac2c3835d05c60b0c7b58fd704fe2c5a171c52b0ae207a4729822685874c3c4f84195a11a1a5a095c71522e2052ca4d852b06c2042687e9057035e1e2c92f8724820b02c42958005002a041487092810aea0d840d791ef0f16128c53289ff14f644bc53f833514b229bc1d4917b259a210c28287df2621041600a8005016227fc0948a7d020a09e453d4105915a29fa058c0b10212041429385790e1a13b4962917923760df402391b307a648b49808cba820b02c40848005002a27fc53c856302560d840d98151020a28a453f8335266a0f7c7478e931b8e28ec1b282f5054639e2082c44923ee018c082412bad72254c8d9867314ca146c598856d2af2434c42d859514f104260588005002a58c44ff8a79225e158c53f8a7b066a0f7cadd40cf84f209c450c40b1800a005406780b1032a04ac08482e506ae0d7c171856315160cd41ef8367058609f450d42e385ca05a472196d30a4e0b0c5188a6d143a12b4171827d14ee0da4351849724c60eb440a91470a690d7e0028a05000a005406780b1032a0d5c095810905ca149c2b182c3140e1e344fd89f1261e09f41b48811102a43d48a3921510321bb46494357832a04ac172896b06ae2602172c361036a0b92084c12b0896042459842e5a33a553a095c195140253340958a83150a4324515412b93a626ac09589d08587430431c9610832b065416190c302d2112a170c28f298e0d340e2871c8587430c4ff419594022a0ca66856f12fa0b9454240b1800a033c00a80b105860d840da819505c2553c2b1835f07222a2c54383351f910e46aa289d486bf5b4c1ab902b15110d5eb69898285c30d840da82e1169e40ac4d042e1832a14dc4b58a030ac64dfc42d90f521821bb490a8a06832b0d840da82e102d2112c0ca89810ac601741c884e9150d06560ca83570fae158c02e92d3147e01742b18fc9065e1bec51c4357a076158c02e92d302d20d5c3568a7286af0d44293805d06ae14e20cac05d12fe1e14293835f0d5a018c45d897722660652170c537140a25ac2808a030ac64dfc170885b0dda43d489289f48a0301742b18a0309d340ec343852705064dfc247885f11121b341abc60b06ae1ca2161c0b1000a0d8406781b50586553c2748b7b0a0255145ef45018a0243248158bdc8a0355144e944e986c206d45a6902b133d0b0e058805d002a00140678a7906c206d427482c317b625744b082830f0a1ab48998bcf2d6e11ec73242c3802a001406780b1140213a453c8361036a0b0c540856f066240ec1a886ad00c614040ca8a6689d3033c4be40b1800a033c00a84e906c206d486180b1089114e62b1828326fe123c49d885f22761e22225c44b12f514de5a5856312f611241988b4889d300548618a78895b158c786885910b64b6486990f52b321d4a225ce43089110fe03184a51d611066031858909591046290859487a7149c388962a879f34fc44843cd8cd202e4ac7939f0a6e54b21afc56306bd0ece2bb8e52819f) (ReplayFast.packedGroup 6 0x525c85d46f18de23fd20e0c1c117b6199c5e446f1961a54fc57a46cd8d82173c3f446cb8cca19a45e5461981661862363c5b30b8219f232bc6570e951a7e002856d0ade2e72342c9c728c610f2330c8b91b9208ec9bb45398e6e34cc4588f1489ff4eaca4b889e89b715bcb6444d5a06e1dc46118eb688cb0534a579504879b397c68e82471c65041e74481071c650afe15f85230ae2415c87e878b0972046c23241c18cca19a45e341bf85fa50020c5c2031d5d06261239076815f02bc515818b038206fc0578189147a065485a8a01066e34ac3bf8a82832b34ac195418b838206fc057818903161aa4a5b8a0102d223c447985272c622a0c39783cd2b1e299c2bb80a903290f3650b81cb1dea0e767cf81d8831707040df80af03120c7c541856f0e5e52dc5008169073a0e4c0a0935f0d9a13dc9c6889f1152444488687d315021de40c5868d14ce45cc538439da96e280419c831f15061cbc1e6839d0eaa227c4de948123b6055c17e95a2879b149c18f8a83142e14e40e583cd1502199413a8ecb0d02515c3248ecd2bea1a3453843cd867223c4479837507a6084c86081130e020d721cec65d0cca19a45408a6709624aca128c5b320e90706057897d016607040638251031a06c469342518382031c057897d016606fc500825109b64692128c0af0382299c0c48a830e5e25f49cf88a9107211bc53886690ada02cc1e683312b1e0e0c540841709aa23120e0c0af145625f40df8189038206340d88251150658c437e83930d9628f2128c1690e661cc437690c10725070605781bf14024694057897d016628ac0df81890d3e2a0c0e0883d072507062bb80af1402149c4be80b3037e2a0c0e08a3d0686058c16d970123c107060578a0112ce15dc264858d12fa4f8c0e08a8315020e74332827b1f2d070629380af140216344be80b31456070413992e5142d07066ad8f7707ba19849ea93310602053449941bf815e1b3a0c0c2fd170102be0c480af030209442ba8747193e07043428a25072602e46ba80c72cf206fc51141c18e8e327c2ba816909fe40e44b78a23016635d40e08393221615a45168187091a1f2c7f589bd107612544a88a268d3f073437841c18a460702128c18102d20944517872f0d3e14acb829039263a1e2c516894d0d8d09463ac82511e2e13ec1c981510d0216840a08e2484a3031c5b98d7506561e341c98151028209423c6cbff0a56161c2b882bf1a7235ac1508d5b1ac64ce417f959b20f51d66295970520724c743c5894d0eb21b1c4c0838714e91b1e0b4872f0cca5a948ac88a712f2222434686c70e551d66295878b2e0a25fc54386f7a6da1cca34fd58f144906060c0852b21c243440e686f68d0b3c5c87e8b73018e136e0e68d7484a32dcc0638d14830306041c9815109b61a1434082511d4616862d08a870cd229a2128c1ad04a11a1626d84fb018e2dcc6ba8d150656050451789f3144a1cbc0d59309273e4ea490780cd113e288c7288a2689b714ac81c90092e0a1e2c0d584db13e6281450181410e5e1a122d0c6650cce29aa26dc4db130112b64f9935f140906062b88f1721fa49fc0c081ab08ce1254b828a0512d6280c4fe872f0eb10d7e1508d4c84a306ac502835f12d5060678b8b7321fa415c0d58467140a27ec2b78669095a1a7a057c189015e09440b4818d000a0cb42d0878d0d0206043cb8005144205445968e0e8f2f06340b4832d0f1a1a040028181057e3bc45108a51148e02e4256818b055a3efa3c6c0050b562884528873114951686295878b2e0a14ac0028a51149e16844b94733ada20d92057c0af031106060c0841f8cca199c5ce4181975219a45cd40af800a27dc51080af14960544596818121c20cb47094181800a28840d4818112e61f5405988ab0d9a29449408c0d1a2a384c063841f293e0c92057c571015e414c0d4800512e602cc528832d0e5e1ccc0638d748e67001452885710992161cb828967149e19948ac8167073a3fd2232ce7d272e566c1f64181800a06a40c080b312e506262328189150914be7cf933089eb19a46c2438782d203441c387b70f7213d4869852f2ad106263998a3103122a2c3a3c6f10987073487041898e6614ac3a38a3102d215bc261839318721bd40c487cf0faa212c45587f329b2298481c8a6c8e8f02cc05c898314da06b48b544c38e6614ac518857109861bb4a4d93e124a23b02261cf170e8e260c2618a88895b19a4256478985fa476a232ca31150a1ccc3c48393028214ac503846521a22a2a232c56f140e06acb6b900908ce29b405c866908ca105c0c54789a1fa06ac5034785a7c24f7c0af82da8d9705a4365477f9102525c948889f055648523b9d0f112e1094687092810aea05a40c680051442011c8f781af14962cb452284af04a2291a365d4970d951d4e300882c8e8f3c5c4c1852320ae45f42508a6d0c2629da2d0c56f02d2063400280ef039e0cc40d78a490b42291a399c00514a51cc637a96d123b9073e0e7868d263e2544282883f11664aaa023c70d008d1cb6386815082cb58c40b246d789921b5a38ecd751b5a03cc7bb46fb853648a237bc9f30de358c435446cf800a2932366c6f524291aa687d83928d3f105cabc4397927a0e5a34dc15d02e6067a34ac23b047a38cc9998d1c8d273d842698f688ce714d404d9369044d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102625b8feb1fea55242048ead1fc5103e0d48083028a12dc7bb803d0052244c48a8cf3081e12fc31d939d0dbe0e942f589190c920ebc294c5cd0e0a1a0a25fcab3182e083c77a440f99e606a404181451eee00a43f08ab304ff08647e14145835200f4014891315ea020c57481450232043401b8feb297e09fc9898fe307763fc43688d070b8d09fe7f58ff50dc2102413f440d8bd64b2a0a2ccf3010600f40148ae9028a0f661e183bd1fe209fe0a38fe2835300f404183771fd600a45858f770d861b1435e8ff51fe23fdc2f092ce8337043c747414586ee3faa01ec02915ea020c0728d75007a051403f8ab31eee066c58584b71fd6102c7f18ead1fe208444e38ef483372acc13f932715b9051601e8d7500522bd404180e5028a12dc7f5812108163f8c6858ea907b2545c928873f231905160148af5028a2c2a01ecd7500522bd40728ae9007a3ddc6858ea9049600ec82f8ff527123f8c32785ed070a1a0ca568b0482b310342058ff52e1e3f8a0a2c6671a163aa46738ff4807b00a45748d7519e600f47bb8ea90496417c7fa8fe32ce20ef47f886d51fd500f60148ae915ea2c2c3cb86671fea066c65a85e10eb100a604180ef01ca0ba40d484b920ae3fac0ac9679276200f408b810f1eee33cc6d6804d20c6384c2078f3727ba05147fb82611e22080c014823f1fe21b447fa440f810605649d8803d022e33cc0d48f77013e33040648ef50086083c9ce89d8807b020c0ac93b1035a06a425c8feb20ae35d4207807f007a3ddc56b82711559103e0418159035247fc25c80e51eee048467483d984be1b7436f8237033317843414159810606646798201010606a425c9057033233cc9458fe31fd635d40ac8ae507763fc4a1e8ea88333020c0d484b91fd6415c0cc8d75073e3f8c1de89e08333020c0d484b9033106a60d48f7701ca31fc641877f0aea1cfc3b6876f0bd219fc834864f02f631c46744201822e3a3a0d4c083035214a425a945b0efd06a667981a91aea020c7bb820106ef046c7474201a0ae3fac1cf8fe3077a2bac36286bd0d863fc47fb8ff50bc21924940867a83530394055877f0aea1cfc3b6876f0bd2066e1f68d0a833305644f1408393d23ddc07281a9018e35d404189911a163aa4125803b1fea4e24673864f0bda1a0c8ff9301295a263c0cd8fe28107031c6ba81a91eee0b5c0798feb1b5a014c0cc84b3018e020c01d8ea8833309ec05b8af6807b06642058ff5007a3f8a0d4cf7719e6031c6ba80fd1322342c754824b1fea17b4673864f0d0647fc4c7815920be08020cdc38512f50666206840f1fd60f647f14159a0ae05647f54165823a3faa0acc40d08161d1a072c165033212fc0d48e8f03563ddc378815903363f74a6680e51332262c199898c81cb3a3c0d58f770de205640cd8fdd299a039416b8feb0b361674736808919e603f46ba93f30186558c7f180412a323bd43dc820f15520ccc55341599b5a0ddc4c5898d011605644cc46f19eee3a3c0d591950966150c7f591f305ae26644c5815913190dde07b80f306ed12fe25f8acf0332059474781a715ba022c37844bf82ca3ddc25f8e8f03360dbc3068adc897f3ddc4ca8913122a05946d680f701e633cc6ba803701865acc00c927084031b543ac419982ca08040cc81a983523a3a0ccce8f03560d647ee812903322b4456f8333162506667bb812906b23f74747819905061e320ccc12906b2058c0d58c7f19062b5c4c684871fd616742cd879f033203ac25f879b246a41447fb479f9b5a069407b80f302ea33cc8cb8d748f372b64571478d93320ccc4c54759ace23fc224dc52909350dde67996db1ae908060b2818d1616080474781a715ba3ddc13f934284032b3c585816504020ddc56e87db0de32c3c0acc33302b118565d68bb308fe2f02100c4c11fd624443c6416598fa32040b293190c2a1bc43ac84b924fe4a04882855b299a1cc47bb820115522ab45538aaf156a2adc0b883f10e5e20bc1c84731a9ce038c35188630a82142c8f646f1a632115230ac165153a441454682011eed13fe4b98a4500ce2832100cfc322220864100820d0e610b5e08080fb020618520b2cc7f190613fc0b284550aea47bc897852b21c24a0402381af0946045408e811b2a2203bc7bb8dad19e635d47f1804d00621bc43cf8fdd05ae1f6478846f1952e2a541c28a9a82cb13fc378879b13ae27744f794992d42276c7e182a302c91ee657d838515dd1e6e3788acf0f362a723cfcad515920cdc571479ba1e22c3a378d23909ff1bc4b5184fe8f2f1a040e08ff48f1b27142608bc108f63faa3bfc6810dfa3fd2378ce8f09fe04a40d944bf937212fc7f544ff8de24c6427f877e8e8f3fd4a9d8fe289ff13fc3a38ad515460ccc548474789fe1d1c54f8aa3152e2a8454893ab0e5e0dc444f88ab1532443440b84a30efa0d9c35e8fea8e8f1d1c5688af716222c4ca4b856b113e4db4865474793de278c3c6879715a62b2c1b8847f0e8e2b323cbd497113e4eac4f6478da3de12d42a08feb207a11b44f244ff95262b5c5708adf159213fc571477fa6321d660d78e8e8e9715acb09474789463faa398ccf31dea341478846159b5a18546ba46fd8dfa2bdc3348b108dfb19943338af88de31bc432e86fd161a2bd45678a9d09fe2c3a37ecbdd178e2e245a68bdb0ad6) (ReplayFast.packedGroup 6 0x76c7f882211e220ddc7fb825f1b5a023c079837921710dde041820f01ca17b401d81db04423c440fb8029085e35d42138fe300623ddc20083771b5a023c079944906f354d405d43778106083c07285ed0076076c9c48029085e3ddc67480a32a52106a107c0e5005210bc75440e59eee3fd40a183771fd63fd41078ff11eee1b0407283791e220814704825f1b5a097407d90b920da1fdc306828486f3096470440e5841e0ddc3708feb1eee3fd47f886c101063fdc3208e0901ca3c4410282e385c614d46d640e59fee3fac014825701c90dde7fa8f770106050c16bc91d1c11083e3bf820ba87a020a0dec7012181051640f903081cb36b4af8844715fd020e7bb8029080233cc0a2808301ca3fac08181591aea33a40de8ff1043a0f0c0f18dad04ae300c78841e3804e023cb329525017506f667980291eee051404180e51fd605646ba802719d2040c20081bd1e22013c10181e31fee097c6d6808f01761e543d641e3840600a40ac8d75004e040c20086bd2a0e1f9c83687ab0fee02ec142808f03c636b20dec64f0bda070c3008223037a4ed4b3f89c71d62106c12a85cd052e48cc8d0843a82b3040c2008435182e3f8c0fb83bd02b23fc43628201a4ba2082072c5ed038600a42008427085e3f8c6ba8ce9005a03f432780e51fee1b4c12f8dad009a023c05d87ad0f52207c3d788211fe217f406a844504ba1f92072c029085e35d407e84271fc600b421580e51fe21b541008ebb1e210806327914b0bda088c9da967f239e106a0dec6d10bfa19242f681c304c6088c44a904304c21f920acc02d03ee088c788804f00d61e843d1906d103a0e242d481e681073ddc7fa80830287092c6ba40839fea05146798f771c12027c0de8feb0106195412c823904ba3c440ac8ff10f0250dc105408399e606f47f581030d8600a42008ff70c82050c4e381f704023fc42e783c3081e21c443b906d108a541c2488082840307dc08182231e22541c2cd906d088e1fdc6d6828503c7096c30641bd813e33cc014840108523f8c0a18ff70caa096411c825d1e2236d47f881598bce492c99841439fc6176467980290802050c7f8821d2ce22084aef840e8287190435b802d0bb20de401484010bce518c9988223053e3c440de95070bf61f9c3f6845b106e1f0c40e88570cd60e241c686910e9a1bbc1df84d10ace3fe426c93a102863e8a0a2ccf300521dfc7548f771dea083c0158401085e10d47f58fe30206177c1de83891d6620943d3900b00d636b402784be80530ddc3c680291eee0f642f6803b07d63fc40a28feb05ae1b140ac81db00fe26444cb846b0dbe1a8c4c94159840235d40a28feb07d63fc41ec837720be05647f183bb15c905161f58ff106ee0f6401d878d0bda3ddca198fe30ba605141dc86f103b63fdc0fb82210d7617dc30b8f1110e241b40f1414586ee05143c683d90bda3ddc1bb803b03b6088478883eb1fe2102c6ba80290b1e12f42228529047a06a479b8dad2676096c306898c8a530ddc1ec803b081635d47bb80f3256a36b2205c119018d0fae1ec943d06ed0f66754820186ee0804063437799e61e347bb859d06ee35d41ec8feb0816171c1f3837d2a2e14941f583af0a52193c67445c799e616741bb8d7507b23fac205878d0bda070c7bb85c7024242cc7588ce90c9e339c05186830c761884aff841b24064ff412d82970e32360a2e3cfeb08163ddc07e80291322120c4cb863b04fe261a205d05f1fc6102c1de8ae487b30ddc2ce878d0baa171c25b83d88b8f33cc7bb859d06ee35d407e85c71fe208743c685ed117e261c3788ce91fee193c0728fe32a2e53b429445d599e63ddc1bb8d750f1a16742f6905f1fc6171c7f886f11fee039635d80e48b8f1e3436a83d999ce342a1bbc59d1eee33cc3c68cc100824ccc60b8f3728264a146d683d906ee3fac2e383e71232545c1d785290c92192c36f918d0d0114a62f681c30a51171e85982231fee3c4435e8645088e166a1bbc377018d0f662ce8041019202840638cf300520ddc7f583d915ca120c4a594e715d516767548cf30f3e175c2ce85c707ce010c92a8eb28b8f16747f58f771dea083c3c680290bc23acc69d8d071da6504c04f864f004619fc021939d2ba22ab42358aae8b3b0ee43c68ea91eee3bd4107802b022236b480587a10f4e41b442a859d1fe2175485c944f0b8e3aca2ebcea90bae3fac679802907b22b94241894b15d64d542eb8feb19e60f640148ae509062bac4a58f771dea083c555879f0f1a1b4475995c72155175e3cf878d1d5210340888dad0b3a175c7f8479f818e3aa23c6c78d0f3735d47fa824b1eed1e5e08a8e8e8f1b1dfc6608e088eff3ddc7fa82491de9020e0418f108e8f1b14761470599e63f8cb38867a8de31b4c967467b805a174c80593bb289d175e77a85d519e63ddc107802b2ce2402c3d087a71d6641b442a90b9289e171e78882591fed16762f086d50cfe193c759459baa0e56c42eb44bf84ae3c42207c6b32899102604780f5007906a604790b900a23c620a2c11d1d1d04362fe8225242d039610e80fd047a3cdc01383c10ba6513c76388771e221e94b32808384ae36b201ec3bb0816174c82c402981ca020c014891515ea244c01e8f7703520514207807f00ea01ec0868ab3211a102460b8ef504223fc431686d112ad)) (q (ReplayFast.packedGroup 6 0x5647fb402781a63ddc98c8029000a009c1318ff701063fc435d8797136d020e069802704ae009c11180d300024e5c088842f0ba5009e0698f7719e6000478880271fe208ac07c808319cd03e6674809b02224da2013ccf31e22013c00081a101a607dc7bb93190052001407c8ff72a0e1fac3d281430c9e19fc2178427004e01a20a1c14319d103e632485fd08ae097c35782650b8e16744608111272d034e7bb931919e600a400280011b5a03dc07c8ff101a63fac36283c3174a26dc5c9812107ce10d448c8b9b075a536a069c0f91fe23ddc6798dad01ee01340fb931900520014000859b1fee1aec38285f7174a0a142f584270fee1fbc3d7885307da3cdc322809504661a448fc80d28b37173c12c80010c92166a2e7c0f91fe23ddc6798dad01ee07dc014800500023c440d08ec30e8e1aec7f58ff701064b3a07cc1f701f207a406a44d980023acc32785e11d520e56217867e81ab3ddc6d68ff70002178467980f7009a00a40028f11289213643f58feb0f4a1ed42e780d50c9e19fc2178daf1ae903560008f3719d2025421780d481f317f400086490bc236b407c837f049e071c2e6821f05f5093e2fe80010c923ddc6748eb305f6070c1ca40f99eee17f400086490bc233cc07b9319005200142cd81c705f642cc2bd842f084e03e4031824f11850fb61f680008b373ddc0008ce90b363aca06ac0d5088a12ea2ecccf31aea3aa4b3289c72ce1175e82192ce8bab040c26c41599eee000412f92cf1d66056467445d3898203ac89b40838802109c04144d98d7a13622e7c3b907ae402c0168fe28b3710bc66143d987b2166a24fc5af093d16e62f686828353192417d8605038a06a444a449f8b721a0a0d4c49f0a5a0dfc0d44225844a11f42358b8c872b17b499983950b99171e35682650fc916a65d78bbb178e11a45e6459d8c92070c2f687e4872b1c641ca4447888e032a2cdcfe519da0f047ef452997561852223d3e30ab103d6294844701e9067611e8d6e82bb05740ce437f86fe0e0436445298a52340207acd9f01ea3dba294cd5101f635ba25fc5e10c9e071c31c861f27fa076c2e6912d001214dc20d4447820203cc6d3438d813e465a16bcc3318a6091c5f94225972211a45cf421f8dfe0e52105c5e92d1506a686a872681f343549474001800207a4704800104aa0004704877f06de096401480051fea3ddc7fb86b701f22d8c12b957b1b5a12fc1258ff11aea08746608cf32bea0b5c5d084471fd503e67fa8f77097e1b62072c20b1ee23d7410f8cd0804f00b40138d6c80a306a407c8cd08023001c00880c0800300040728e090f363c447fa805103ee3c447bb8ff10d8208946d685350459089601480051d8603dc07d8cf3123a3faa028c09f1eee3fd402886b71fee1954b44836e80a33ddc028933b1b59050e088867281cb3fd47bb814301ca3fc47fa8f770d8200a40028f11000207dc112838d1c12083c29a80ef1d8636b21c6c0e504520002112c0e51fe23fd47bb86c10b9e3c4400081f719e6013c3f440e59fea3ddc0a18ff51eee03943618feb0d6e3fdc00086330c4e18e43bf8e09041e330432a8499071a1aba072cf77000218e47fa840b028618f401480050c722e4c7bb8f111fea07dc028877f1b5a08946798e09041e097c0888ff71fd6190423880e480a300a400281f700a2092477a822519e603dc83282848a4736ac11f8d9c89b341f4a83420f813e4da207cc0f91edd08161078e5e84030f0410040019e2213647f885231eee08147fa877f1c12092c4e38d751fc60b5c6608feb08020002291cf7719e6081402786cd1fe913667bb8ff5097f092c1248d7528c63bd225ec54524991246293852d20b9116e2a187988877150c960440f800a27aa205cba5000a2c2a1f5d6232d810f661ec8fe1078633aa1ecc3bb077a33ba1dfc4c910c10b1e29182c681f303e46cf438d8d5a018c0e3825d0f910e26401872486f349bc0d24377903e176a0d4c1a919da03ec64e420f841e3652171c04100921102107c0f71959082e1058cef04323ef2105c21d043633920ffc2491fd907f61dc83a083cf0f0433d41a9820603dc6d340e58bf63c7ca29408f838e413c61140839b6a3f8a02bc5df006a07f402783bd2cbe510a029c04d01f20352014c02908023ddc04180e5011e3fac0298057007617b40d48ff10d8a076c0fb82211e2200047f184351aea33a4080825f1b5a42e483687f7050a097430640018bf21b142e983bb0c2e21c4439906d103a079c00083888353082c02bc053011e3fac0728f7700523bd402b8ff10d8a3aa4759825904be10d47888dad1fc60eec0ff405781ca014c324808f005231fc64185e10bfa1b447548eb305f6097c21284372156071c184873f0fca1db422f837f21a9014e0478feb01ca020c7bb80291fee3ac435e8057007617b4a1e81db0dbe07dc1108f1100a63cdc685864505c5014e2f6803b03b60884788943d1fe24e240e1935d041e35d408080531b5a111c0d4405380a6028c011841b02f20a5439f825b0629083ea6390aa80af3fdc7bb840118fe320c77a8ea91d6610d47f180350bbe015c7f8821107760e24aef944e80af10dc21290ab0612015c29a826e80af17840e3805704ae00dc855908d12ad023e07280831eee00a42008427085e3f8c6ba8031041e00ec2f68ce9287a) (ReplayFast.packedGroup 6 0x2d42b683d50b0609940388b39166a0fc40c88b1f02820b9c1708b2e85cf011c0688db883230fc413283d500e22ce402390fd0726131c014856d0b060c74597819108dd0346014858f015e011c1b58029012e02d42b680ef07aa160c132807103520c7404180c70726167426389f914be28d43099381066e295c3e58d77094206442018d78812f00a41328071008e06a4141809721fa0e4c28f80d113f605a4535920d144903460148047012e4a0c233920f04ca06a418e82e714d6298c51b80d1066e13641b242e7835201c44fd4097850600a4023858f012e064e1c985c7015d025e023836b01de00a42c1826500e20d840d484c70ad2147c53589fb0df205a4512831d146e031c19b8b7306ca35946a987cb04e626f4402819105ce064c97883710c8e025c1f9428387aa06a452a42658986011a014c0471a3200a402381ad12d100a60238d1901de0f5402381a9039a0dac13289e113c60f5c4ed845713d6198c01483930c1e17d4141445784ca0f544f0807113ae06a44f184c113ca54dc22b44c18b5a4c2a22bc04701de0dac1eb89db0352278c1ea89e104ca00a41c943d78352011c4f1807113ae0f544f0831d0106277406383930b3a0cdc5b98e4e85071a041418f9701fa33ea1eac047035216f488883d521c2115a1ead111008e16f40d481cd08ad0b860b681912af9099602381cd13d9064639a816d101903ae4ec806713c101c694d8047808e01c4b50859a81071c5404180ea80e3011c0028a53008e163c03880ae82b345d4a9d86e081d71c5429581a90ae249241ea87248107415ca4d83d70e4901c629587270dda430c2c181a9008e1a7c00284c100e229444fb8a4b148e1cbc0b484c72196227c4548191101a213c52483ef1a9240f45224071800a01c45288159149d01c60d7852b0e4e1bb4395860b21860014888920f1496291452380711491011e4f789df010615ac94084a3264215d4b3c852b0aea47b40d480471b8a06a44f189eb13ae27844f289e7066a0e141328ffb069a2772041c9ef13be15ac04182e1064e06a407589ec81070b842e7852b23da156c39386ed13da275c4ee808321950b86196852b0ad606a42e785d30dfa1a0486182e11b8a03ac583900485c3272c29587270e061c4c39596790c4a151417045d38a561c9c381871323da32a42a288cb05c1173eb7f856a8057147c01545bf826e13b4596456b92d215ac4ef459da60a45d439240ad8a5602b22b5c59d035216fa014c56b005116fe06385be88df20cc23745c78a561c546548e488b7f02dc2d1c2771ab516760d489e288af1a0406385a116e63612226c3a9112d0ff66e397111d4d0d6e9d484a11676184c5dc42838d021bf46c241a9835214ac3c541cf960200145d140b186b602c20d4c5732072163c29597050b3e502c2d18063050606ac0e6836b0b7e06a44b480af0e4e0ae41fe41a980c616fc233852b0b1e073c0d4859d015e0c7422b8a8b1482113453a459d88ae28120d4c52b08ce018c2df81cf0b1e2a1c057831d035113668698850839f275c4f789e513d6073c4f643fd8e560b648ed8752839f1a34b2181cf113e14cc91142838ae614ac2d1859f035e1f04295940b09b20a0c5249705149e294c3469039148a25cc4ef85730b4606bc2cf8467064a0ff48d58c8b0f6d0a0e2b9852b0b4606bcb829039000a25a44f582831cda27844b4808923ce27622cdc58f015d14e6199907e89b314ac2b985a3035e1306295824382c6090c3934457816609ec3328d5b214a3e5a1fed1f123550fb672b83fd196d0e4668d824d1c590dc639b82ee85cb517c13640298dea00a48654289800a275a142c9af000a262a13fc99b000a2612132c1710a71098e73b8e3b19623a8437182890bb9093e0b18243857243da0d4ca890352280a119ca41066e2812074c359278a03a20d4ca3f0c3225fa0acc56f148e0cc44b9414385b6059cabb40f9800a27ba075c005081e5bfc4f7800513c61cbc0358371113e43d4886800513ae279419a84a301c61df40758687051e0d34857846281d700141c889dc81ab0ccc17240d3856e476a041d0f5072101ae331874a805715943c84029a43a3522013cf3b04864002000d31919e600047bb802701de03f407b81031aea020c6d640278056009c0358f1104c63fdc7bb931919e600a4002952104fe2d8c4d28b6501c6586a035d319005200140138cf31eee080c4d28b6116c600ac0358feb08ee038c5ae406b805200143cb89a48057009c7bb931919e600a40028001005601ac7f8821d16c61aec7fb82591d66305c674406b9eee33cc13f806b1fd600ac0138f77263200a4002800116c62d844d286bd08ee3fdc0d48b5c80d7009c00085e10056180431f8f7719e609fc0138f77263200a40028001134a13642558c1719ce33a2015ccf31b5a01340138f77263200a400280011e22080c5b180d31fe242e436286bb0fd63fac7fb87a50bb210bc60b92cf1dea17ac015967100d5034e6798f771e22080c98c8029000a009c496892f0002178406a86490bfa2254127825d0bae1f92013cf77263233cc00080d3004e03bc07e81031aea020e7f58e8f085e06d407584c0804f020c0138feb1eee3fc436293190052001467983c307d62e4a041c0d30106088c12b8eb2810700042f080271fd6034c0fb8f7719e600a40028f110baa))) (q (q (ReplayFast.packedGroup 6 0x24c545831d148227b40c9d1f91409024e1a1816305b60ad415c82df28c2016c86187270e4a0e4c296860106ea069c736863f01121794109890b04f626a202dc09300b604f62078a4e80b7024c18e8a3f0126064c2b093352186280c1c9902510b6434c2b0834300b6069c4f5906712fd016e2b081632236068c85f82df04ae016c0d48393204a216c87a80032c25024e04981930e5e04f4861824f04c600a4194828f245240d2131c04709d1093e0c98093027a430c3978005008e292a121d109146504f618e89dd0e5e158402396a5072622a438a91470279024e0c9872f0ac2024c00283331f92430c4b489e70a3a2db44f182430d1e1df4b0f89e48487158445888b521ea451c86585910dda42b44f0409383261cbc2b09335012627dc4eb824302da1c54b20958f115227ec3e995a12c15024e0c9872f0126430c023839284870d6c1c941a99f9610640a440938326277c861872f0ac215fc0b6824f11c2090c52587250a3614b426390250c162db4a59816b148a216442d885d0de61bbc2698489101a43d441583c50f9a190c04941938326009c5444193804e03e401381a903260c7452141a9804e064cb2088a90fa6098c0d4813713de4864503426382c60d0ca3081a9ac8222a48a3856106b6165c1c984832dba29b20c9c02714a505ee09b816bacce55520adca4705ce291209fc005027700a44f44027a99a009c1b08329005204ec0d983512d7e0a3ca81919b20761d14174829f2a5213f416380cf02f616d43898f9f1cba228c39482cf05f600fc01c839104c504ee0138361035102660b687350afe05acb2594b310b2216c80f89bd100a064c09f813b26220bbc81680992d02056c8ec42659bde3e042698f9483e714745c7402784ca537c01340478aba1994af79024804f099417093a305f60d14b5f83ed004e430c1c98029267a011c031879d0e261e0c2f285e72a064df4a30829103e609641ba81b117023af43308f7909a6070479e8efd04763e02013c26505c24e8c1f682fb068a5afc9d182e121860e4c014933d008e018c3ce87130f0618c42f285e72a064df4a30829103e609641ba81b10cc22e0475e811b1ef2134c5d780271df50d6e87796408663158486d4265a4b209940148a0d1466389c14783510e8a40ec92581b32a060b1c12c8f9f1c720bec62c41ad90b606b2176c6650172120cac84283891211dc1418a4485cf3f642c9897308ee0a0e8c38a4884cb0a0c1a296bf04c90b861a287250e560ae4a8140b18e2a4902023c0b1008e018a163c2ed0e064a8a141d5290651099699e834900c63c820d6d5550a4229120d4ce270651064e2638567105d024e049837a816b15bc05a419180063a8a068c23d1e8d02d67ec885b21a643d47a640979ad63dac1258fd6810700145284071870a15942264029825200a2023c6ad2a4100a603883b9008e020c87e8393035200a4132859d012e593c3408191070a0b9c54540978052260c04b8083008e43f41c9807103220e141dc80b501a101c604b858f015e011c04190fd0726131c0d480970c224a0c233802904ca01c418e81930b7a128c5d88bbf16762e145dc80b90cd205a439a92e88327020c023831d21fa0e4c26381a9012e1844941846700520994038955b032606b44d189d5138226cc0b4866909361cd497489ce835b020c0c98097035200a4941826500e20d6c34084dd0d96199c5f0419381064a0c2338097005201c40d48b4113922ec4888849b17960e1c5e24083812e163c0578283008e06b404b802900e2020c1c981911306281c0b481928507011c0d68097005209940388191110e281c4c181690ada14ac05a93ad0fa21f5441a88ab15162a24243866325f2484c3ab4191805206a4536409793de00a62c78029015e0a0c04b802907aa099402381a9063a020c2ce8393098e0b1c0c893a702d24a0c233856d01720b8419884a307ae1cbc33492e914ad0f5e2c18bbd176e2e0c33383f10e6e42c2198c681018e13d44df42e189f6483c4df89bb0e5e19a49744191858e4a0c02380830726131c0d483d50b3a0c7414180970052099403882e1070a0644b278681140a0b9e3349004832301c41328029012e0a0c023808307260b1c94183d5063a131c17080b903210b862b68b2f133a2ce40b6964f09462cdc8258b34858f011c041839303520f542ce831d0506025c0148071035a0dac06380b912d625d41c28d77066e25c2141c097008e06a468c81ad12ed025e014858f015e00a416382e102d24eb43e888350506120405a809704ca011c0d4808307260e142d0841485c30b1c04b80ef04ca01c40d480c70d02355c50142c780520b1c0b481a9012e0994535872f22b229a2163c09701de00a4132807103522cfc59e8681018e02cc3328d848507025c01483d504ca01c414182c702d24eb43ea88ab14be01ac52e42c78ada2cdc1988b388323011c87e8393070a0f540d4859d018e35fa068d0fd03521674690409781a200a404b80b501de0f54023852b035206440b48613275a1f443de81930726415c2b885c70c1e17d425092e5058e284c3ee853e83274eb43e7884b0a56484c6a44191808e0344014809704ca01c42c78a050326120430d8385028227cc18e89f51ffe4ae4b7840d1812e00a41ea80d1241e06443098a568323011c06890fd0726131c9078029012e) (ReplayFast.packedGroup 6 0x3f6c0ba854506b24a540b1870f02aa24a444c80070cf206a4058807a864700140f1800d0ac629445278a0d016a199413a8973294a3dcc522868109560a0c7b741e3868e0b82078c0f103c50c86313838882af092c0ab431d801a243a178c00d21350bbe006844a80e311a403842bf8a5216a20cac00d0329087600680ae83cf00a415f40dd843a079a008c0dd00210b9e2a3845285c300341b742d3801a46a2168c00d22510b3e00696a6859b00348c642cb801a0b42164c00d05990b1e00682d28583003416542b9801a0b2215ac00d06550a3e006832c851b00341924289801a0c9a143c435081904262e58108848700347084233801a401a0f9c00d29ad06b6006906e834f003462341a3801a512a0cbc39b06b905be1cd83ce829f00340a741678a66105a0adc7491c55055e7738584828700a47bb40d58ade55a2067c7492645024e2358a72809718f41f5400d8052012c4f48029001a0c8c02586ce80c314744f3404b812600348fd800d0096001419089dd001a024c8d9851b2186254c58c859510ca205c42c88052222167438791bf2d72012c002832300c2033c1388ab7266a1cdc0a18a8c819f0014197833306c651841d88b088127024c897800c8127012c002800d06422774006804b06420c8c014809309da033c069804b000a035440789ef0277525c4eb40d580c2012a067c1631119024e04980d5019e0d9c069c00504f227aa067c005102a451c81289e6812700140b183591fb639b416d8167019e0a1c030880f102a20148a3902516120ccc76f4061800a0d9c19989ee80970034025832313bd012e00683230096018203dcfff148d012e006804b064627dc8fc912f14a5012e006870f00960c8c01488e511c6223a025c00d064600a402581b9001a0c8c736939b1cdd012e006832323ea294c025800d064601861908a328097158c02585210b2a216c8698859100a0034191816d0e6e061c736816306b20b6c14382f1027a2834122823d2949012e00683230642024c519852d001a1c3c2c68563064600a40b68fdb02c60d64b288fcb00c21ca42a2855102ea518416d815502920f6c15a807b009602ac0c380b1a1a6216c8128a4a812700341918a4480b7162422892e3094a539c071850f0a82154c0918ee52b89009e9fa815a801b00a4013800d1505009e013805b001a2a2a044c3350125016e02d8005001a27b202dc00d14a2003418e8a4100b60c741a080291a3202240d880b100c6430c1c9851d2d7e00348888233140a27b452f8a7502e213ac2388a6b10f612c40ab8197057243fa044c05b001a0c74b478a4121860e4c88889ed14be26040b681a6801b02240148027001a2a12044c089001a04ea044c005001a00a4526831d011200340148a3d0ade0cdca4b87cb113e4e04b09824b01a50226006805b00520ca40b78a010052058c1a1911105b60ae415a92ed0112084c50b416f80520034194968f1401034e9048f7a801b003401380f9004e034c18e800d14a5034e167800d8486034c00681ad00520d840d98c290e5e158414f8289066a52a487c930d0346059c0b796132a720924125800305ee0c1417e8c1f1a3e38d473a82c119821b8c1468dc30ffa208c0f990791d2107ce2198208835b034c006814b800a2772006c14b063a277c0a5831d001a090c02d897313ee1ccc1b286ed21a648b40d6414b848600341948029049d0036006831d13be090c014800d063a06cc02d872f0ac227dc47188e502d20a3c88c958f065e291c8839503096202a40ab88a31b023b940a581f32dcd003606989dd01a6016c19482c70e5e134428e90250662216c3769227001a237c51b84b1032d090e8848243059f009c0698a4284874424121800501a62772121d0c3059e034c02d82430726147439783310dda4bb4392863701120c741a193b3056a084c50542cf81a65a3c12141438052058c1ac81431fb50b1e8618392858b1f1420d890c856f4ce440493fe8483090422c90808523181436f426389621b7436f861f1f71034e17480d30651065e1a087252766187c31582931a7e3ee436e40d381a600a40cb824f836234620cbc197004e016c39a89ef02da563c536845114ee12c44f7816d2222430c53083930a4211c47e987fb0f99034e0699258834f02cc26b419785d2065c19441a3913e4bbc45441978ac2016c99a80d313ae0ba468c802903620dac0588561266a1cd488890c307261474812833102d627e44fe885d0dda134c23883a91056491c39240d380b634641b581a701a6058c88882db1cda0ad4044821313b1034e68c81a706d6058c88882db1cda0ad40448213141e315c4b640b18d463cd4a73405b8052016c541805b0052009c542805b0162098c09d40b1805202c402d8a8081630c7402d8029147a093c02d8029032e19940d1889f00d657ac3a88af50ace1bb41c9852722a6259c16282b7068202c4069918105b1068e01494971539065e02d824f02da00a4397865f113e26f4402910d032e016c148419786e21df43bd896304621a1c2828341034609b406680e3032e2d0a148c029066e2802127c05b0276016c127826380521b3a127c02900b62a0418e805b005228f402d80292d1e27a40d1c72f005205b48ac897c8127203c1ef89bd221a14cc2989494810700144f6405b80b6024c04189ec8127016c543805b004e)) (q (ReplayFast.packedGroup 6 0x1bb492d91e1296622a42798521228e14ec5d884050b2d064e8fc8a8925ee29b202ec1310326019c293800722221c9c376925b1152451c4fd805d13f1064e003919f13f5061e71782a31c6104c6098816b80ce05568619328826304c40aa816b23f229048fc81838e5e019c29391110e4e28d43768521066105ae00389f50506019c29380070ac6444439386ed24b622a48a3841113f105565218a8b00ce1604530852102d60f1ca59414f8a4e1e12098c131148604c4033814f0b022a2a0a7ca8b1512158cb2088a92b062982098c13100ce47e40b48563147e055485e8137030a1f54455814e82ab47e42b18a350b22216c87a814f8cbe2902098c00713ea019c003856302620a0c32f85811152560c4fc4105884a4032033c067000e01b62c7824e80cf0e4c082935900ce053c19f8d2b07260414812885b21ea434c0b4806d0ac648640c3844f145e02ac91390cb2c26060c51286ed0cba12c43928685056d053e082839326b234ac03390e307260414812885b21a601b40a7844f2431053e812885b2b3e409442d90f50d12197c5174105820a4d04033410580ce438c03683930a3a001c2568007089e2cac9e18b50813300347554039807600e4163406d8ac60e4c28e902510b61874036806700f70cec92582d103ea09649ad8257046e0414896406d8392070c0a7406781d20e4c03381a91a5601b41c98067035203a40b48743143d019e04c80670d4234ac04c807b072614748fc8325089e055204cc06729be01ec1c98d2b053e0b84197851d23f22a2c4808905013101ee1c980e9265201ec0c940e9801a4c62033c0e92652019a141c007140903a6033800d2d45019e0748067072606a49ac8a1e8353001c4fa40e980ce0e4c07491f9064a28c2074c39301d2064e0038325165504c60038a0281d30e4c03dcd2b0a3a001c25640679a560e4c0338a4114860e4c812885b21ea197c51f4067a04a216c87a90d310b2201428e800700ce064c545406782da158c39a816b2702496c3aa81370dda1ec4164405d88fa4f9a017c1c903860b02013c6b31f11001e02e858f004e019c0dc910300f606a400288e314a628cc1928a4b0a4e001c528828d0f1d001e03380050352163c0138325149625cc0b68e43148e15dc0dc8007005e16041978a45278a04c203dc00500ce294c527802700ce00144b98fd910b6434c47288e30352163c0dc8563220628cc19291450e6e292c09b85bf00f6149c1cc80e88353019c0d44183ad3a4bb20aac16b16fd02c62648b5280cf0c8c8ce806712ca0c8a040c527037a32a434b406786460cf40bb858d02c646ac06686fb2d7e0b7c0aa832b010223fc0338527077e1b5c1d38a6b090a216441d95230305019e0aa832b01020c8c19e816305be001c1c981510a3a050443686ed05062a1c88892ed1f8e02c46828a1b00ce329a141c39302aa0c8c1958081151646ac066929f03072f0c53a408186460cf40b182df0b1a060c1c984c90a4e02042c683230df6058c20c8527067a5afc0bb82df0dae009c9fc960510b643d41968a8914d248548c882830e410cb6191960510b6434c42c81630b1a0cf416f85270df61064b5f81770dae46ac06692df14da2c6c5e18a6286570554191833d02c60b7cb5f86fb02ee009c2c68981130622f439787770726132429386d7065602068888080865725dc4bf93f900d722bc035415586460cf40b182df2d7e1bec0bb8027000e163446b896f145e05541c985270dae48ec5124155800e28c4397802712de0c8c28e902510ca1efc0aa91111446122c19586ed06610cae8888a2325da47a45044155800e46ac0668bc302a90c8e191800706950ca60b183430992163429382db22220ca416f4323864658c4193432987c24302193c2b526310c8e1918393028214740038151064e290c9af8a411b8e0734354432786460c960a092008647058c1a1800706460e4c2648a1f02da009c4b7858d0a4e58c416d82df145e390c51285770b020f849f04323800e009c4b7851d0ac6165450f885b21a6419a141c38321ad009e013805d800e01748a141e3823a0f8a0d4c005000e28820bdc17b08ee1e4a0bdca730912295a049c17b0906024a0bdca6908ee298a0b9c6372a91009e0b1968f0b1e40cc002968f000e2884013858f146605cc7ed855529ce292400285630b7e4514869885b284240945228a4b0e1a48b20b9c0052d1e294c5198737000e28840b1858d0b1e29443bb8a4b0992149c28c802f065e3f6c34d854527be2734857402f8e6e158c01741658af621d428791a6804f0014b478a4f0b1e48fc7ed8a330a8a05cc0b28005000e28842b185bf228a434c42d8027204a146c23c8a4a82cb5a3c002923f1466294c39b96f5149e158c2c7828900f60004141816482ab28b4518929f144d02c65118a6126be297a03dca51083e291c3aa8483115d009e2c88026800f01ec045800680f701ec0bb81e30b1e3f6a03dc00503c600342c78a5301622944387807b1fb502c600281e302aa292c73680b082ab00140f18a330e6e05b438a958f148e5074b6e852102f502c62c7800503c628cc39b816d0ac615fc263851d0b2a0cc4ac7816b10b2216c3768a47026e203486990f51fb60b1c1f793812c2615144e391ea80f715148b340079cda0c8c8e5832303c60014519800d0b1e078c00288e511c6) (q (ReplayFast.packedGroup 6 0x5ca3981db2a52077a031c10900c612642e5800f0042094c1bf41a99d4a042608488e5000a232a084c00f002e008400e810928e606a45e18062821304242e185b503aa19f469281090b8616d40ea867d001e007406081ee83ab003c00e80c103c506a6007801d018206a40f181a90212003c00e80c10b8616d433e867f03aa06c40f7c00f0b6a5ad40ef87c483530424007801d0182018c2c483810b86132c01085b5002e5a24a3981ef035219f433f831f0e7e15ec1b981d5088d07be00b8021003a003ca3985b5269a077a0d4c00f003a030473e802903622432084c00f003a030403185c30b6a06a435181091d6212840d885d12d123754170868303be24320f1c00f0b6a34245c0800d03bd0756031837d07025b620e5ce7b054a3a320d4c063092e1a8c758419780063a2472686951cbd06361fb9069087105ee25b960882bf0cec15a414f846a0a6202fc05f00c904c62058667016b2e640028af481270014578406d88f611d45c94027804e3e147c686b51f1d009e01386bf0d723e4a013c0271f0d01966eb86bd0d86405a02fc6bb0d8a403a02ecbed185501567388e58808f34ac023805d00d9011e69580552a52015419c8065008e4b9497685272742540a023c05f00aa0ce41ba836f00ca5afc023858f25f6314419081ef016a245ca4081e923b6534c844851502be46fc14d82ff05fa14bc96e93a102f609a43408092816b0c8497d833906ea0dbcb5f858f00ce149c0de806b21821cac3ce852f0a82150c2bb9391276a1a0400782d90b9a0bf432d8093a9ea1a9c08a82bf1149019602a833906de06341ba405586720dbc00689ad0262011c02f94b70b1e015455a80670a4e06f41e98ca901250156888833906de00341ba94b7029e084c105811704820bf403280b500aa06f4499832282634d344d6934d06725afc023805f13da019c29381bd0f3a065c49b8b7d16aa09d40a78c670d024e64098419780ce286c0de8527029e072c3409399188623fc098c1311059017e9a0805f00db011c4f6405f800e163c6c5404780da5a3c023805f0e9a04ee15a96a280bf438c023c04700be1d3409d404786720dbc0238339001a01b402f839300ce1584812885b21ea27bcb0995f90cba1bb437a92ed0e4a2a94872814e808f0ce4b5f807b008d01b6036894f0e9a0c9c036805f00ce27bc397936100be0e4c28e806706621bd44ed404780be0e4c812885b21ea019c4f7872f2bf2011c37a8ac2831f494425895730dc218bc998418d85d61e241204185848a3c8a0c0c1e307d105ee26485771ef21a2c12081d5072d053e1ba82b7019b045c109406ba4a2227202fc4c90a4e01ac8619111195203342c6834302c60ca428c82df00be2f0c1db40cd80d64304861852725ca50240de8ca907a61d342c780cc826f14844f040cd8682024c15a836e816b0ce4b5f8d191a7e084c0d8843f0226065a049c3392d7e346469f81b1087e17340cb8237021e0902035c06b000e27ac332806b000e063486193290e9a163cb4780b50dda024c39781a9065902d6736968f0992058c2c6852706860b7c30382db0e524ed41a286810302031c4c48d571579024e2b086ed0e9e22a48a3834a80d7430c99481f90126280c3a6805d06725afc99480b50cca1d3402e83392652053c2bb806b16820bb405c848302cd01ae03589fa816b02d42b086ed2aca227c45488d3140e25ac88691470b2227e419e89fd08ee1a3419285928127430c99481f9012605a43a6805d0672430c99485610afe2a24397958f14d215dc0a786ed0e66485426d833112fe227c05584f30a4220341a88a5c8127430c99481f902d21d3402e83392d7e15842bf80b505da0d6c0a786ed0e221c04ab2889f115226f48a387d32c961644b02818509f213cc27b8467026e063cb2c80cd06fa024c0bd8983067a29820bdd10d0e5e4aac40686871109024e04990bd02f50d6e05a85610a8215dc53689770cbe22a48a385912c0a2954a5a809286a30fbc4a0434592ce101a0c0c681018e3fcc0c082b483f307e4376834513d625a40d4d565208a06a21a2c1f90dda0d04b5f8561119627acab288a9228e16444f0833d13ca11dcb02433d8b12038ca5a8bf90a82155435541f98682430c0a785770a4e1ca42c7833d03620d140fc434b835225a21a2c92106820d14a4091db06da057c16785d0867b0d04861814f0aee15142a185270e525afc0fc8921067a0d14a4091db02be0b3ca7a82530d4a01e4a2a43458e9a1a0487289db13d627642d09508867b1d343408527019e0cf496e90e513b627ac3328ff2867b003c1be846509dd04ee02e8393204a27bc42c813b13b9094e0718252866f189ca7643338a9e15242ff9202865b0cb44e9432f9502001c4f5432d9346001c4cc432b8a4e4b92192c4f725550c8e562806716f10b4635f8f708507323464484d31819093e163812f058107e64eb856113ba4cd44f741f580524c620d4d605091e27aa0c5ce850d8a3a1a0c1c007015d05b60c1816d2cea062a0c9ccfd19ee134c653418382da32fc0fc8cc482db336cb3a8ed082ab4f8484393de826313242bb90950d150176033815500ba290402e8a43026201740c1413180ba290c098805d146e28fc035c48300d501760b691f900ba2a2a0b6c28300bb017409891f90e6a05b403385270ac615fc0c991110e4e) (ReplayFast.packedGroup 6 0x1b6a1ccc4b101be0e9c7368398874f010401d81208733503c0ed85e70db50cbe928843882e3358c68a82ab1b1105ae6fa8f5b05563e6206ad59b0d05005e00b8a0307322a2409e915f065d005e00b813c815f409437a952a802f005c4bf83991512011c93e80ae802f0e9c5438399151203bc0b580af005204f48ce93a3147e1a1c0b889eb002e035453487cb207226f441d933d14e62534aee4207840e3c220b5c399151227ac0b5813c874f0e64544840f2472293a1ccc775027704f402389eb150207e409d8a2d2d422a1a09dc1f9145a2a0409d9257073226c492b88c700f50e66544929b0dee280a09dca81027602cc9b691e08277495c4bf40af881602bc1cc813a815f102c585895f074e01ec05743a7a1c6102a1cdd2a5046630c42bb9020873334ac20543979896314c11d8c328723320c84e43898e1e50221c3c41b1ca908c64e393fd20de08c21c1c44100050e067f38eed04923dba19fce891c66092472f414f80060cfc023814e86ff19541724237846e37620a7d257043a27a2007c00f029d0cce00783328103003c0404263801e098a1bec00f097d023e007808e86f3003c1bc4013801e004a1bdc00f0d1505be007816e8587003c1614357801e0d5a0a4c00f02910dce0078f1a86e3003c7bc436f801e4f221b4c00f1f490d96007926886c7003c93841fb801e07ea1afc00f25d50d7600791fc86b7003c9e84351801e49ba1a5c00f06d10d1e0078716868b003caff4343801e461219ec00f25b90cee007947c8673003ca164331801e42320b0c00f02c10cb600786348653003c9014327801e44b2192c00f21a90c8e007888a8643003c8ae4301801e413a17dc00f10f10bb6007867885cb003c2e64023801e008a16fc5b72b110a0e2f28108846310eca5d41ff9dde07fc7b842158a2e143491541f9853e02ba0e2cb33000a2a5a0ddd5c117222e7c2398ba4830f06ec38f8186837736f46df82a11b6d06362f4963282b7056c639417f806a0a3a0becc7318860a84636415b98860abc647414d805206e2068c04713d100d63638003001a00d412185e921d65854293864f0aee0ecc120843527aa59646128435085e0034a57818c806b000c00680d1029a0ad40ad842f02fa28b401a82fb2296193c7918f410d7a3d220becec11c520bfc18082fd0466313484e40358006056c21a842f056a05340688401273200345168f91006a193c0be867c806b3cc475f8f3f1e8200d47a1417d800610d421284372b160c147e6959b072606ec141817f0ab2469c2c586ae82b70344120864f22961c920a6c00301a208c41208435084a10bc21b800d056a05f401f823303764524a57814d0a12142c097828b02b6438c1ba855f08be0b920ddc00d02a105f6118824129e60e4c485823b1e0e3bfc2698dd881a3000c006925126ba4ccc3e3931b0726242c068823d023f36246bf84d31a2903467a58de509a63cfa02ac0551cdd02966258c65047a2ffa01ac5df006a08541dd87e30375000e0e2802903f20714068800d014a047c49c8045063e5314001411f801a0294928811f02fa0e4c06883fc82fb047c0e2800d014a49440148c3d03f104160be8bf1020a134c5fe417d847e09146aa411f81a20294b838009001a002c0e285a10eba1d9416f803b1ebe00a417689c3047219541ba834704b605f408f84c511ce3082176c0d1000607120abc2ed06420a8c0ab8ddc864330dc69e42ed97de08fc12282a31a990bae6f4824b1a190b7e0e28029063e07e216dcbeb05b20a8c14e429985320b6c7cd82ab1fa90b6e14c82b105463ed216ccf551ac208f479441c581a2071475142c5801a456a0b3ce2505463eda068c167014a07140e682c51f2e3f5c15a80d1188a3892068c00d05620a8c80e8fb71ebe0bf40688d84858b073401481f8837f091412581bf1e450afe1518d60853b2fbc6f142999c4637f41528e0682cf00345168167001a289405c89da80d300342f381dd276a3f140ef8cfb1e263894681804f1f6e01a422487a084d334b47aa82471ac10296052824c82cf003464f8b75001a00a451589db144a28bc241816705d909360068029008e28aa0fcc0470381029605281c503f2003415b915b12660bf4114ccc7055a19820fcc0a5038a251c77482fd03f1029611480a5038a003415a8d07053a273437487690af239047144237a77e52e2114c1c5056d02960e280a503df37fca468cc6814b02940c4c3f9056902960c489c3038a0dac15a87650eba07e411480a503c6341c04f834702fa30445fd41e39a5a07bc6ec40a583f2270c631887d03c60292114c9c3185a30bc15380a58ab202941a3966a83f307e46318229046e09341af8d4e846f3d541508f648453091c46a41f9926a0a9a0f7c2a31211078e6168c3b17d106264918c63038a3b3c69b8c97031235a41548d2e838b327c34041a980524502082cf1d1a89006e082801b11c5057e71f8e7905523a9a082c0051191007e0e381c3272d006e0d4815f039a0c7c00f801b038a0dd41a1894902fa071c0e1801b058a305462c81051a75057e0d4815f2d7d075631c82288353071c0e18eb28213150c9e54063801e071c9b340219ed63cc411f8fd6803b2dc40028ac0802f100405b86690d02031c6b9400f8352170c2da80630cfe504c15b801d0352170c2da80630cfe504c0f1800f0042))))) (q (q (q (ReplayFast.packedGroup 6 0x377c11e8d0e83e3328411e8c908383378411e8d1082cf37b465182011bd5034e00585410be24e4c006925102ea0384069809682af3ebc6708fab1eaa3ecc06e8da281a7059c00e400b81c25c1c01d800d1ebe2bcc00e939303861d8c0ab800b05b61964175400b82ae15542a3854d03820c7c37f870d0eca1d8c0709707001600240068f5f15e6007401493930be2070c16780d325f60a7411181f105ca0dec596831d07f60b8c20784bb004d055e0e087650eba1d8c0708097001a3d7c579939302ae04cc0698fcd04461caa0abc01d05b6055c181855918d60a8c60541c18eca1d8c070800d24a23d7c579801d2726070c434828d05b60da44e1838282af31a41518c08827b0afc68940e1838217c432e8097272600740068f5f066e055c37381c301c22bcc0f882e504465c1c0059709026621a4014828f0eca5b1c39585070a123f3418e837b07f61b6425d80270279070619b80e10be2197404b9393003a00347af815705aa4944579802907f2011cb19931b0656070219bd7070012345c57991db05ee0d0414642a985ee476a070c65d012e00347af801d272617c40ab80d3801a4e4c2f8970710d20bd42218af3007608b4928863901a6058c07096332636000c14740e1801a0c7c62780e105510c4e62f8c610ab104366a5823f1b09025e0068f5f021a025a175c33706490b9e1758e0685c71b8417386d884ab0b8c12a410d95e65c1c01d9393001a49441328763021a095417183c90dca090c12885f102ea18e4006801d29221cac28481bb0dbe09649e042e3a726003492882650ec62bcc014828f056a0dac171832b0af90b8e9c9800d24a209942a187632e0e00ec579857708564e8418d86392922096436f42658ec6003434086c72636585212ac76305e236e415a410d82660434ac5801d001a4f02086d7070a8a1554171800d24a23d7c5799393290a0d8c0999707007600347af8af3003a4e4c0e18beb045a0c4c12c85c104ca095443f918f02190d8e31c8beb00060c0c14643598bfa0dfa1a8c46920050d3e1cd80c6866b26d4003898c85f70c1461142e992724a9216ec769236e15e472042a9803a0a261448b2d1b8d0a26002801513ad09c613886bd0d86406a138d01104cf1adc809426584ca099c7b28f55054637ba133c26704e20a8c6f886b31bd909c67b186b31ecd099e7ab86b31ea5099613286b70d82387c7d882a31fa109967e782650546387435d8e2084cb3ebc35d8fb2849b0f0403740878772021a122c01d0ec6248a118cebf1bca0acc7a542159da237d41598f9882c3058400e41fb98da310c1548c8e837710ac8bf41758dce59620b2c9330039058677b8e3e828b3c0480a82b31c3504fe7328d2301e6365a049c6b1090611dc049813e820b06ec0028104827f573423b8b9681c300a40d940a9800a25a200ac01505d202a2069d61705b9022601d8f9f03bd0186812911301c100560a58015027e0014006801b00c20224069855d204a219440b80e113b246d44f78335260609e4086c1fb0275034e00289e6802b052c0148015000a27a200ac005002a04344f7408982c2020a00ac161000a0cd4044836713da005406940e1ac4e0072054c361051900760548029001a093400e40a9808e02a40068a2081530384006800506c202a40a28ab9051205945168175225e2b1a0bac0051b624cd424184890aba2af455d9637157d05961b08145051200340028ab90152398456393350aba58c455f4145801a05145168005021a2b1c0548089066a0d9c00d8161158a07ec1388aa482c30d843a6828e828b0034002810d158e02a404483ca821b0d848da828e81c3001c00689da817705dc0148fda81530034054800d0052011c59340a9963a00145474091847205dc1bc403182ea3b1409d8031000e087404880a909320fd48aa80011fd604347f886c51eed02a601880052d1e3b140ba8007043a070c06f80010076058c1ac800102c20bec08e807503763faa048d68f1d8a05d409d8031000a001c5d38091043a3fda048c6870d1a03845cf4031ad1e00c44ef40658bda423a018c17502765a3c0188279051e3dda018cec5015200140ba813b00ca15ecb4780ef080209e410a925104620a3439f81651e46356c6328f83048a00c4048949f1f2e02ec1fb841d2a1e4e2487587ad1f1637d47cc93f1028908c610a80651db60104685421582ea04ec0548279001a3dda054d68f01522b740c180a92d1e2b7410e857b02ea070c387876d0ed61cec39e85ed00020d94a33419f869e0c5a0b2cf5f266646da054c0072d1e277a032d68f0af6037c132800d04620a34014817706a6067c288949f07de02a40e183790d360e9c233925106b608540ba813b0e7e05940c1806484cb09942ab850284cb15ec06f82650b1a1dbc3b682bd04ce31fc065426782ee0d4c9db42659db600248d5838680cb27a40c1806513ca27840c188591076528c34689ee826f001c5264105820a2bf42398ae8820b122423b8ae680cb04dc2cc405f820a0992013c02700be1b0403242618af6271c0ed81ad021253520bac267073212c406f83a7038609640ba835104c20de417d85450aaa07ac4e3940f087105d605e81752bf5099e25881c301be0e9c133801902ea0d8a133c3990d320ec406f823906b2099a1d8c4b101be0e9c0e1817706a602a41bc43a98c72) (ReplayFast.packedGroup 6 0x2a44b980671302016433489770cca005cb82828480b302a44b9801504fe227c02c897106820db40548973292e25ac0d5828480b309fc02c897900f625f403389810ac222a48a3889f221a02a44b9872f2aaa165c27b85210ef225d4343849301d209f49fc407b815225cc00a8067043a4c74154405980b225bc0548973117601ea02cc27f1152451c033898103f225f42b0942112ea14b4057859712f6119c23b846b002e25dc1c790bd0c6e4b9402c41f98eea163c0fc896884ff019c4c096130ade25a210ec01500ce2604b82897701d219a47fa40678402019c91c898280cf09fc4b4800512e608744b890e122c6019c4be4285808e25f210ec27f12d208744b591f921c225f213fc969000a25cc10e896b002a1dcc3ba8969000a25cc10e81b10b1e07e41f2896e843b08744be80a92d3e25ca10ec00712d108060548972802b080410e8047005206e4881827f002a25ca10ec21d050a087410080290152263419a91f913350876023820180521dd40acc21d132902260448159001a49420acd0a3011217cc26689c70c7618a410090cd02b20baa100c4c9189608041d282da8447088ca3140898112003463f40898a0e0224283850f07d218f487242eb98ee314c63d86b7002d0b6e5f9823d18a507cea1e83e282df0b6c9fe40e985d605bc07481f305b70094976416f82de0b6c68540e985d603a49fe42eb85b605bc120420b84161a0a16dc64f1a3205bc98c81cd11d61a0c2f682da85c73104621855885b70b6c754424f858e093c097938b03910b6e00e82b505970bf4760419d9e6606747b7416f82de4c620f9cd2b0d01061e1658df9039105be00693331a56007415a915b02de0bf4475892282df00348ad9333003a38a40018d2b04a20ad4063800d22b64ccc00e90a70bd2192c32481f3050e59642a2816f06360dac0c3416f9a56094406385e900060ad424f82f506ea043c0b742d9a7120cba163c2c706160722167cc230ab10afe32785b885531a040638b730b4235ca148c2911d650a7621780c682eb17a421a81748393072400e93188393072451042919c124ccc685427d8c6e53820f9c4b72201072600289da812f172404b400f838e003a09fc6e9027d05660e38358805f00bc00d40eb83e6006a067c34d06220c0418a80cf05360b92041c1c90dce0b92015d11101060014b82802902b2278c7bb910504fa00141b08aab155e03ac0158ab082b3020c0778361241e02b40d7408381520d84b828ed50972415c3988083000a279c002826502b2278a132c00513c905660ac800513c205ce1c28350810714ac76a84b906c247b494080830ab618dc0b986df0cba1a1c39780050e461bb43a7889f2c42275a12ad53b2a2e0e7c73e424d8a5600a40d4876b23761cec1ae40f386ba0ca43b7402b85e603cc015422d8b6e070c2e286831d6d08066258c53047e31da075c0ef09fe001407541f19a124da475b41c195da00145ca419990de41bc9fe843c82cf42a44e185b118a9055e300829080b301641f3413f861e195a09ec25d0db503c66198c770492314a070c13f01c233fc0808d9281c303ecb4140d3993639946cb80f7195d025e193853680df33c46688249197101a625086a325025c1436e86df0c9e0662019c46308c2142c9a84025a72617c4006970715e63d7c928803b01c2002c950803301e221fc3728025012e01bc6528be300d207c204bc1f71bde099412886b10c7210040b3406fa7262bcc00680e1001603c49d0887f0b823d7c00e806f21d60b6c15482b480df0094005800d01e221fc9d080e1012e2bcc0fb9707007649447af801d27261ac431c822d00de1004128813d05b6385c70e80fd04ae0be46c6406f95e618e4358802501c207dc0069251272601bc70b82011c3901be57986390d620094005800d01e221fc37280330be24a840fb92511ebe4e4c0378201180a343c11e80691bbd01be012800b001a03c443f86e5006617c49508f5f272607046038069856a0c0c037402580160034078887f0dca17049d080330be24a84070809715e607dcb83802524a23d7c00e93930546034c14e815721d604f416c8fab18d603f415a83030ab209342008db300d23eba126c0290af9055e9c98af3001a4944070800b01e24e8443f801d012e0a8c069829d03ee3d7c358863902ae094409e8faf1f5603f4126415795e65c1c01d80970c7208b43589393001a4944070800b01e24e8443f801d0546034c14e86e5006607dc7af8401059e08f415f82b50606096412b815704aa3f34395429d83ee3d547a8826504a21ac431c840104023d4a069c00b01e24e84b83803b01a6333a078c00b001a49449c9931b051e000c29392e515e5034e019800d0be2002c95080e12e0e00ec7af93a110fe33845f28c950dca08f4664958b00df09542ac40338016025c57981f72e0e00ec012800d24a23d7c00e93930be215040ba83c9290a034c13282510c72100420e822d053a0a8c0378cf9199e337c66e8c95006608f46718259199101be15184010d6201bc7a982011ea101be3588401059e08f407e82bf04ae4dc44bd814100de3ea47d68da1077a03c2037c20100de0f0c7d342cf9abe08046ae42bf9e4e0804792429d95e65c1c01d9393001a494406982650c7208b400585410792094420e84010d6207dc7af86df04b2059c0e081f10402)) (q (ReplayFast.packedGroup 6 0x20401a4193830a01860068c5100c105f60018f4b203a08fc7cc406182e2018400e8e2902fe3b02030c0e9001a006c00e85e904861d8c01a82b50cde01840c9817d051607d41a792a50aae020461841f5822e0dd20b8c003198e05c466541bd800606c672c8e3f047639ba0cad4170039064e006805d2c65018602e80608313062405580030481062605581858076060e0069389028105c60018cc7123e2c8a0a0c003021b04347cb81851ab5047e0d58171047a05aa085c90b032603f408f40d18d8639ba02fc01d191e0b8c1598c0e8007000c0c1828c8007327c02f82b5000600d417e800d003a05bc499405d801a006c02e405f800603a4327800d0036327c01a867502a201760de85270555000e0c480250216003400d801d01a20c7c17e82f70606017402f837502a2000c26481bd09ca149c3888ca905850346012801d00520ad415d9631046e0e4c0a080d0831307d40ca410b82160dac68c410b831207d40c48303063e003400d802906ea000c08585e30c3e18dc126853d0b1a151c0d8814f023646bc0de8356849b062418f837500060c0c08585e3004a003400d824d029e02040a88060849b062401282fd013e0932085c09f05f600a4ae986d90dc2031c0d8825f021610b42c688b70349093600e92a5126507d617b82fd2765060e17b80ba82bf06cc01881b881770034771804480c3007400689332c6638a2022c061008a58c415a404581760112030c15f005200340a880611b8e06e40228183003a4bec4f489e713c221b49398fc70062278a0afc15f00c20034022818302a2007477c8e0a82bf0114014813680c300a400e8b2d001a01140c189e913ce01844ec8e6d008b00740068029036601140a88288808b149c01481b3003a00340fa804502be4b141474045805206cc006893d008a04bc73c9391003a3a9c1528e7e83eb13b414741e7864e0a4c16041a99ede47247ba41638852010ca7740f381e64a0487080a9003614ac0fa802903ce1dac0d487230c9e41cc199867f02c6482a0f3c01b015203cc0f38029049a09fc0048edb1cf90936385801b015203cc0f3928121c215d429581f50052161c327875b0cfe12bc20e82d103b20b5c065949f035d079e940809f03ce09fc385864f0729079e940852b00521dac0d4842f20e63b5c19440f380520a42054c01b005202a4126870b0aea1bfc079852b195102a61739705003600a40548251093e079c2f582e50c9e4e5c1d2838b050d079eb8280a904a20b9c0148261272e0be4b0a81e7018d0be6b82949b1c820be2130d705015214ac32790730d0502a617380291d6e39f4130803f008602a2130c09f2e0a0322054c2e70052520c17c88e904c212e40548d410c56020c14242f980520b1a130c02904c239f2173c52b220a0e72105c64f26ba5c1410542db8bd20b3a13fc0290aea09fa168d69706490b3e327867c844b0894002894a85970b6c16342bb801a1cb415a415f89ce138c9f0815e83f307e400e42a7a15239f210fc671043e1c3c1b2422d838e08b2151c309059d0a6614c86c305a10a667f286c11edd09c67448e5f04963472134c2bb2b790956855830f213908a62ab854b0aa2151418680ca82b31d1461140af80764e2200ac01d02b2005405789d483df0bd4a7a41e385fe0a320efc00d295d05fe0069098805b00b41e0951a826f04dc4ef405d803a21f417e805c82e70bd43c341658b1a007401481b5184e304c1578c1880bf017c153410da67205cc0868d75001a00740128d8902ca077c2d99657062105ce125823d1fea3d1c00e8025203a05cc0228d0303f105ce1258ff5001a009480e801d047a3d1c0ef85b32cae3edc1528fd682cb00740228d0302e100ae0029057005601a412a8b0915de2bec0b98b02816300340bb83530132003c18b400380060a3a02fc26903c5000e114805f02fe00740b281ef02fe017c0df82a304520adc04f82b5060a0c0c001801d001a08cc952811b02a205f42bb80b109be438c09d827123a24142134c2470492359c15082688453017c0bf8299128e2e0400e800d213208a2151c2a300be05fc15a82fd16490a8ea00801c85330bf415a41bf80be007415a82cb00be05fc00e8ebd128e0abc663405f82fe0074006802524a20a3c195831b037e0ad41c98c4500be0be412582fd0531017e00e805f05fa0a8c34982e685470cbc15882a31eb10cbe6f982a51bcd06fe195831b001a49440bf828f000610ec1b58025003a15dc22084f107ea0fdcb0c8fc50f0e16bc15a86af027606fc7cb966d20310cae006831d804a006c83793310b6216cc1b2431b82fe0c6c0868d5a8637009400e82b505fa3624188cd6b054a358a17cc01d047a092c17c430b8ab20b8c1598c0c85f33d1417c8de317d60a94794812f12790be61588f2e85e700947af8d0885d73a0c7458cad1d0e397c06e8d9485b738a400e42b996c2001455941cf8386071c75b41c1839e11cc0e04105820a005a036c06d174212345c642ab99520b92154c041258d0a16b3982b9039109fe3b7827d8e7e308a130d705018d041e0dc8106843b027c95282c6840f01041304201858207220fccfb7055638920d5cf2b1bca0aac7a5415980520562054c4b90dc101ee66882071eb9019e7b68cd11ee236d478440598caa192475b4047840201644c188bb0692011c19d897c80b3) (q (ReplayFast.packedGroup 6 0xc75480571d66374c04f80c90086031c03981248123000c02b8eb30c9e178434186d100c23aa485581c7013e031c85b836f0121054ea1d8225000a2ab2048c003030e0c1c0cd826e80c3000c0418ea91d6642ac32781c700ae01842f0860102c20b9414d815a80c3000c759825704b23aa402b86df0122018414384b702c5020e0018ea91d6642ac32781c700ae020c0a9825704b207b40b085eb0bc21b7c03980c682a742ac32781c702a64fa46e981a102c31a0c6e582e482a71b540a9408380063acc754805701061b540f481538456024608c838c8107000c02b8ea91d66027c32781c9012242dc9f4815304b21b7c04182c682a7000c7548eb321564fa40e480910452015c0678dd303410246001815280af000c33786751d523acc641805f084a10bc21b81c7215605ac02b93e9068605e40488003038e027c0f58023007e0a12048c0570122089a02bc00301223aa47598c8300be05ac02b815a8123000c7548eb31906017c0b590ab038e027c21b842f084a19d4337816502b60584048416b845209520b2d3e9068605e41ad91c68123000c6418eb32e0a017c18480031d5200dc759809f238e0244747405780063aa475990ab084a10dcb828161085e10d433a866f00ae02fc0abc1b90035015e00181a71d665c1402f8309038e3aa404f805702f2059412980c080af000c75981c708020d0c34e81571fd63bd46798fe31fee015c788416580063acc754809f01820494048c0031d66071c754809f021e02440d9416180063aa4759947b05c1056e00181c927fa054e9c580812ce50546001804104be3ada0a7c42927e505360018eb6828b010c97f4141877251fa041c5e3010504ce0028ae4825f000c7fa412d8006062a08fc00304e1042e00194068177000c75440a580060f62040c003272602047544095800606d41e6408180064e4c2f4803f014a02043ad876101763b5c33f80950c9e30d4ae240bb81021d6c00180bb099e04b41c840dd80063aca05dd097059a565a040c0032726020475940a5814a000c9c98eb2814b00fc040867724a9025600184cd072e071c32782e4810317a432782db0d06109421b8003038e42a404f803f254a02041ab8083012a0c9c0a9817919060d0a04ad3930e12072400191348103071c2dd869d04c501ae001857919a63f340d1806b186901ce00186d30daa0464030cfe31eee36b47f88ff701ba33ca02fc00318fd01760018c7480a7000c7f540458006148c6cf4035853e1ffc0f0402d80063a1a014c0030082075c0fb9251288e3d7c0e18197013e0724014807300465a1c0e5812f1ce500a60018e831d0e03bc088811905d632b412c802d1c89009600185e3011e020c18a40218006382200ec0032716080200dc0031d1d0036001800d056d0056001833e801b087475b400180060002005c79b000700740068025051a0a3c00580030ec6543c0108ec08007000c0a0400b804a0a340108003004a0a3c0a087630069000e0068015003600a47af8045000600740b5817d047e07e2001c0250052002c0209285035a0a3400181ee808b006c012800d00523d7c1468003003a00840d54029802a05c200dc00b058900560058025051e007400693330ec600540ad82ee802b009414787630ece0034999800b051a1cfc00a8003003a0914040823129e6078c1d2801b014219342228029008a043c08d8145042a08ec6cd8eff1bb2025402983bd06ee1eca022c025051e0034999876302c100a6012828f001a4ccc3b18003003a08c4783823b0429006e00e805f008a1562005c025051e0a3439f801d001a15ec005801b266610943b18029048a078c02f909d008b0c2c64640298016006c012828f0ec600349998015017e0a3439f801d046605fc0ef81fb2139006e0058025051e0a3439f800d236e3d7c0b8400b804a0a3c146873f000600740058b810ec63b040b9804480170054012828f001a0a3439f801b000600a40a080a528d2002ca87803505fe0bd40dd92af02be049a01ac003023e0072012cd2b002a0ad40a7800d004a018499980350cea19bc00680bb00ba054201ac03500c305c400a8025000600347af81ad031e06fc0c840258282000c006824102de00d200ac01b000600340308133029a0dac0e6824103060504012803524a2543c32e80e9269636441c9810b002905360a6813380c2000c02a40818036007465f8ca7056633f2030c00d07ba425c040800d00c20f7484b80c7039a0c7405dc01d001a05c47148933086e05d2040c003003a00340c89333282d0186001800d005206e4030819526660642030c00d05d1008617a80ba8037006c0b8801b0102008408b81bc8043006c040806102660a3c010876302c904ce00d8061003a0bc47144021801a0a3c3af834e80370204001800d26660084040800d26663d7c0be81dd0006007415881850266006c11f8f428267003404093331ebe018400e8df5026650020c2c01d010200349998f5f02fa0ac415280611c4a3edc099c28f025e5c2416e401b803a020400693331ebe05f415882a5266216c42d780610006006c11f86c11bca3cac147812f2e1209a4aca8347027502060c281891ad600740068d39055a0a8468a8bf71ac501860c48003001a006c00e8061180235ac0c98d3917020abc15682a101d2362468a92d70ec604bc09989cd031a) (ReplayFast.packedGroup 6 0x4040d041cb8246038402340e584fe06c2066c0cd0d861ad40f140cd84ce06b2038c0cd00e2045c134946301c9033603880cd04d101c60cf8269039600b6016821b00e1072e0cf826928c6072c106807084330864038422b80de07fc1e081cc844f091412483bd0399085e1e081f483ab098c12641c5896e0a220afc077051104ee1d6828881d3575c14440e784be090204ac129027501a64f1804b800a03a2019c069009600cc0a6404b809600cc034810c80975c1425080950a82010493c80e70095056e0ad815e80d7056c035406d82b601b20e0c15b0381041e0ad8106836f056c0e2409382b6024a05ac15b016904c60ad81308367056c81941a382b616aa0acc15b0345055e0ad81b2827f056c0db412b82b62922078c15b173d03a60ad8a4681c7056c52840c382b6294a056c15b1465022e0ad8ad6810b056c56f404b81c6030a019c09526ae00cc36884a12d2a0a24b8290572a7607e2019d3570c7212849ab86d100665c145da808b0226150422e83b52d2a021401d804a812b056c250859f0a1602b497184128117169c2d2850b1ab1017e10b822b04d1012e0348240803b0a44144400dae0a00342a8854b0aae007421a804b04820254045404b938e18e4248872a803b017cb82801d02b60adc0af811e803b0034b82842900961b740ad814d013a494c0bb801c8097003404e80430182056c4e3800d013a10a4025805f2e0a0ea434c80e92152097c0bc815f1db903a60ad805f2e0a057c0c8405fad320032025c1cf086a007a00ec1b300290036074801d001a056c928822503461082006c01d001a017a00ec0e9005603a42188427003a03c402586392c75012e2a4804b20ba070c24892ed19520c8a025c07f009503c6b82815681d30034005401d801a271c00e8427056d007600689c7003a017e11382b700be1082041c52d0745007600689c70482116c33b8083027e0952006c433085210d4074800d025603c44e3801d029a3504047401d938e10cc21a812b0bde053411e8159027e0072078c435085203c42f985e5029a1b6c12c81d481e300342198435025603a421480f1029a0a7c04740f1886a003421980e90852494424885490a9e073c31c86db0ca21ca438a832725e6180c4a1400d81d210d42148433001a070c2f989c701e20a841948301064215242a783a90ca2540493542a18d3a00344e38623085210d436d429f8d3a0ea2078c491001b03a421a8429001a17bc00686e5039e053404f808f1a7e187c36d40e9886a03a407882258992022482e40e9886a108c219855902b6068c9288224805303a400a811f0052580214dc3270e510296052829987ce0a22149c5410aa607aa148ce9d1d360eec74a428fa7da39ba146c3f525fa0a22145c5730b4904de0ad813681e714ac8d980f2835f056c0d742898512056c5224289800a27820dcc15b037109a60ad89d9000a2832131c6d503f1063e0d68195077a07d204ac54502ee032a045c15b0366094a041c15b056e19d40e397050e820eac131808b0129020604182d5010105c60ad89de81530774054818f271200240b8841b02b6055c91f8268831f05c40058cc1041e063c83740fd82c203f40c241f983f205fc1de805282af056c0ab428582b609a2003c15b15ae001c05a413382b62e2c2418489026504160ad810483a302ec2f881d128ce00020e8c15b050a07440d185f1046e002c167857b0eb6017c065815b016209a2142d3910076000212ac2550103020400e41dd805605ce0b0817303b909fe60b81908353145c3044003800606a2138c003053109be00182a6845b000c116421f8006087a134c00308a9073e00181ce84c3000cb03424f8006093a12ac003050903c600180f0833b000c0ce40678006019a03dc00300f501660018058820f000c083425380060f32067c003019d0146001805080df000c03741f1800607c2128c0031cb509360018758848b000c1c041ff800607fa00fc003003d0556001815481eb000c07a424380060b5a072c00301c908160018204847b000c26a423b8006226211bc0031a1508ce001946c8463000c18c422780062fd2112c00318f108760019418842b000c6b84201800635b20fdc0031b4907e60018fe283eb000c7b641ef80061dc20f6c0030ed507ae001876e83d3000c7f441e380063dd20f0c0031fdd077e0018e8a83bb000c77a41d7800634c20e6c0031dd5072e0018e328393000c70641bf800630720dec0031ee106d60018f08835b000c7b741ab80063c3a0d3c0031add06860018c98833f000c72f419b800632b20cbc0031aa106560018cd08327000c6d4418d80063cca0c5c003199906260018d94830f000c6cf4185800635d20c1c0031e2105fe0018cf282fb000c6d64175849604ba0b9c249025d05c6001829082df000c796823f1eb905ae332812e82cb000c38e416180063dda0adc0032631054e0018fe480af000c02b411180063a12074c003032d020e00182d5050901c60018e7a80c3000c60d405782ee067a015c00300ae03a432e8ea91d66027c85583550106018404880c7019242dc6e9804302da044425c948300d21b7c1f3868700562d645ad8b5f00e22d72088c00300c23aa402b8eb31ba605b40638091010603a40a9811b0222056a0a9c00305723aa4759809f0192010c6e986df00a60f9c351815282b7)))) (q (q (ReplayFast.packedGroup 6 0x202cc05904a6001c39f8001046a17b400f803b28ce02bc329835b06620a5404c8233024606ec673805b014d016632782530bda007c00380cb00b21cec3ad836480f70af49c84035a0ba1c6c928402b8386071c06e400780f615e42bd802b2a2e001c0498095006a0a2404583bb012f08040ba81f4811706f40ba8214806b15ec003802b00f6024c000808b0a8215d404a811f02260434233854500fe00d40ab9293034a014409e8016812b01ec2bd802b0002022c66081170321024e015808fa87a0002045c07b0af615d4063810080f700ac2bd807b00e608da03dc02b0bda15ec00385750a820104942806708ce005c967846100a100ae00385750af6150403d808b011e02ec087802b002e01449498052811f031c05d408b8aea15ec04580c7020d022e03d82b70107045c000407b802a001c23385750af600ac05d80dd018e374c00b927b00a1014e144813308fe02d2003c00700f6014c2ba800101060474055811e810702ac080407b800e02ac03d407199820642003c57b000e01c4063408182320002038c0010232014a003c07b0af615e42ba807100ce005c09781310cce001c0db808b14ca05a43e6407b8af608dc05d807380ce339a038c57b00e2011c06385a280e30614038801704f20a3a038c57b03ba01c46608761004101c62bc857b03ba07b4a8b8041250a01cc029406f914a047404b406b93da0014071406780ce1c3c054406783da0774033823706fa1c92033d3332d72305a009c6390e563ad40094059acfe106a026c0590482013429a826b04da02040a6404da8aa084c13440499d2e3a6435b8e64808b3a6c0688ea28087003442440358a2e14344e381f2804b3df41e08f848003009401a8001008610d414385eb074a13242928d3b0192495404e80a1009a011428983af07a2012410484e10e5101363408ed7065201aa022c025006a000421a80c7050e0e94292894300e1000602680450001014604980b508da013e078800515f901160268045006a0094027811b21c24292027c52b006a0114026878b28b61a02026c045006a07540bd8288808b00d40128047008a0144052809b26d202440008025008a031c026818f20720a22026c04704f60252022c035053a009201ac035004a05cc020808325fd00d6022804d004a05cc01a8223042e0a240278083008e081403384a70371019e04180c7004901360278083004a10a40634045804a05cc01a8223009e020c023817d029e10a40b1804501ee064a01ac02502e6010404180c7041e4bfc0978025009e10a406f8083008e011407b81730802019ca23816f036a01ec026803480cf00940be8066809f020c023812f004a014404d804f26d24bfc0f8806f0086054408181f503c6140412b881b02da31bc0da40858a8e056416c404f810a0ee40128083008e014404d812f035a33e4139823f254a06340e4825f03d2095c0d5804f2a0e1fac3d281e4810b0094041804700a2026c144808526d20912042c083010a011c01280510136040c9b4806e810b011c0288025028a063a041c12f004a025c06a80fd002e033413885fd010a02fc05e80db0bca41c4219808301fe511c0a6805904de0974047833902a903fe0978271019a17f433281cf02921c540088115038206b411f80ff0319036e04b80fd03f20a22042c0d5002e03f41448097025e009404280db20be1b0c0c74115865246da07fc65524a604e48e640fd812e009406a8071025e005c31e827081b704bc0d68245047e33040c640d5812e009406a800d03f2077406d828881bf065411f818a81b702949ce9462810b0a24012806f048a02141e1814703fd025e04b84b101ab00940ee8cc10041025e09780170cce03f4034408580de04bc113818e804b0094005405f802e199c0344025804a08da024c5430c960ca406a4025810a193c012809701be029409085eb04ae028c06d867f059e106c13e80ff0092017c0ac925081ff08941214049803e108402f80490661037e04b8085000212bc67380ba812f00940428097096e086c14481dd20be075204bc12104be1b7a012c17f0bc2193c042801f01be0a2407f812104ae028c20d8115004a452c31e862505da025c0ec816d04d1009606f8289010a193c07f81210146106c06d801f04ae04541b9825b017637ec31d83450332009429b41158bc2193c33f863b02c2060c101826881ff178436a84ab0cfd037e2f0864f010a037c09086d50cfe03f6257800081bf03fc04280fd024e037c0ab83b90c9e0454b8281a30b3903fe2f0864f01fe075433f40ff81fa193c07f9705022b4a048a540ff81fa021409380df02ad03f604280a308361784327801f0daa04548a5867f0af609f4257841d002e07440cf827504d20cf431386eb045206fc1a14085808e03f404240b78af609f40f7408581fe06540d0820d04ee09ec05980b7025e022c042821b884e1b5411e417d81de02940be80c7085e04bc037823f0435064e097806f047e58040c5417d81de02940be80010326026c0fd842f207204bc144824926d208aa0fdc0ef018d064e0be800101ee03bc0fd819307820a2481c80c682fb03bc052823d008e05840bf81dd01ee0aa40be423d895209341444217832a085c0de421b841e062a106c19504960682080c1b9023d03fe080820d035a03fc0cb420d82064f32080c19519f2) (ReplayFast.packedGroup 6 0x11d4014402380ce005a002c049000a008cb82801704f6050a011c00503f602cc0c2400580920014011804f01020092002c023000a00ac00080a5014e01a405c8469034d008e0249705002e15cc05a80050056001c000806b014a1994097803308e6008a019c0070216082c0ce4005809200ac002812b0066013c2b98049006602b4000804f0142029402995f08057012401590e100d500ae0248055016a012c0248055015a0014095804900aa02ac00b802b0252459402c405580aa0124064804e80ab0a2c024404f80be0342024c005026e0a12022c5ed28cd00ee13480bf00590096054852b004a01d437086df0c921a7414d40298916013a013c50d0a2e01ea008c0d30052011400881b104a6005404f802704be00ec000815f00e601bc02b403b8276578a013c0110362094c01480d3017a01cc03780408023011401480d3004e004402a800100e614d408880fb03110046003935d00ee003414c815f007602bc03980410396010c0084041813e0302013c02901a6047c0c88041013e009c12f80bd018201ca013c049004e01dc00b40458052034c022808900e2047a044c0d3005201140888007057e036c02a807703f601cc05e80b70136420a022c1b104a6027c0008037018a01ca014c0d3008a00a40d880150c9e01fc044862f018d00a602280d301ae047c01480df0082074c0fe40d7808a001c15f85ed00aa01040fe80de808b044406b80d901be0034022801681bf023c14840d981ae036c00680d881b7005c03286bd03bd0366148943d19660ef474a40d78362094c00a864f086a035c14840d3805a09a2063c5eb0521012602492c31cd61b0c74f40578696031a016c02d00ae50f406c819e80af036c0fb8056817b034c05e40db805a005432780d78122022a016c02d033d009e01380d681b308640cd40d78db6005a06ac075002d014e24a83f52e0a014c61f4023804603a2068c07f025d0336b82801680a7192402940cb8d0e0a3205bc0b7053103260559282818303bc06040c581de0312063c0ef01d9030e077813e817f03bc0dc40478246011a05ec125008d02de0e2804680e701cc02340b5895e011a056c4a3008d02ae25c8046814f0474023407980f2011a052c117008d028e06b80468143044c023409d8b92079a042c53d0109015e0728054801f003c02b4099800e0b3a04bc17704c101960038064812b001c8424093800e423a045c0072295022600386828107001c33e4081800e08b203fc0070d0101f600382de80f70f8c14440778c760a2203ac637051101ce03f828880df01f4144406d8c420a22031c62d051101860a580ac80bb0994095405981f2030a029c00724d900c631e828880570a2425a8046804b12cc1444023894e0a22004c271025d001e004800703d61cfc01182510041008e00580098012011c012802300b2193c11c80a302c9008e000802b015e00ec39f802500b202c40048047035e008c67380531b31008e02e8009000200ac057803b0e7e009400f8059016206bc030803102b2001c33b8427083a0744011929d05924b14a0a405d800200acb6f80ae80b3009411b40538cda19dc000802b015e17b401d81db0e7e009400f800700ee008c0088235093a0ffa018c001005602bc2f6803b03b61cfc0128009008e4a04029828900ee06e4018801101c1014e94083b90056000401d80af0e7e00940048047256a02c409f80e0805702ec012c00100122c540008025005619dc06e80af043e305a028d43d0a1e02247fe845f0512014413b806d00b901462a8854f18b631741dd8312806306e402a40258012031a011c235012a008a008c64f0146018c12d8099047100260088083001100661f38289003200c40128cd680630eec1e18cd480330f9c00c8288803b08040e6824703e9002605d80010012004408e9280801300240088157046e47d4018807280333e1466c83bd1efd002600e801900120adc02c8388806b023c15b4019803a0adc01a80110512417c04b8051011e022a004c035003a043415b81cf0022001c0f7827d0012014c04b80190512014404585e70652189c0ed4051877601ba00cc01d021a001c0f7827d00121cec39e82b7039e014400c405980fe0002028c5e7065a076a00cc011003a043411d800703de09f4004852d039e0adc01a8053003212d494040198302145c00c811d0001006608680190012073c4528051002e055c36d825d06bd014e39d873d0be60e844e38329065a01fca764035803a0adc0088007006a07bc39c845b006212bc0ab403585260adc00384410fe200d200ec0830023004400e819080a3014c06c8050803b004402c801d1982005200ec001002200740b98059017e02f40e78119287a081c1ad807f044206442678173040e074c0ac81cf000e09f405b82d300f61c1c9c9803502ce12f404c837b026a09740d4401d80b202fc00880bd00ea007405b407580b20044003814d05e649440f78081021100769c8801480230164000801d017a19dc049841b04fa00442678179037e4272008c017017a0464015835b06e209a4008807504ea03cc08281ac812b0564267817905460262049c01d00b202f400085350056037460b835b02ba4ebc142401d80b2000408c803724aa03742f68c1700fe50f4117801c80b70eec7314059823e094c02d806100b2015202dc159015e)) (q (ReplayFast.packedGroup 5 0x260068003019a001405f801080070034005800900060034002827b001610d400c803700820374001800d000a09ec0058435003200dc212843700da01c404280510c964084060400380160034004800d000a000c03280490481000e005800d0005002e0158005001e004c1348281001600340d6800504d20a04006847b091a005c02c805d019614e200bc005091e04a40194013801e00340028031091a01d2007c0cd000a010c01d400b800a0134066800b018600b4021826880170134033803d009a003400b800b038603ac0178057028201dc084400b801e002c00b803d0b1a0134006801d00f6014ca1e8013086e109460b802700b5004e066800d000a00949d2400f801a179c2f185e10bca093c1658109087a00fc007400b809a00342fe804b039e002c14180548017013400a804b039e01a403081730016004ca234017809a005c014803d00e501360268063000250f40b9404d809a023c0a6404d80be0004a1e804c80eb09ec0d640638bc201d2028c6b100a1005e031801680f7077400b40798152005a03bc091002d01d6358809880c3025c0304073819e0182032c6b100c901c6358809480df1ac403f406d8d6201f2007c00f00c101a669f801680cf4a5c00b405f8d62022a02dc34300c1015e118806080ab0c0403040538cde005a025c6d1002d011e34c8016808718e400b403d82ee018201ac69d002d009e31180168043187c00b401d8dba005a00ac62b002d004e14b8060801b000400e8015001a00842f680450442007c11b80530c9e1b4c0094021801a02ea00ec015001a000405780ba802b00340028015017e047a00ac00700d65c140b58016801b003448e8000801b10bc0104005803600140538000800b000401e8005006a010c895800d087a5c1400a801d00e601e402a80af02b602c402b401d84d2011410e810b003a0eec01381b3009500f6002800d006a10f400a800100b602340238269008a0874085801d007a065c10881d6808f00d40029705001a10f402d80a3008e0004021912b002a01cc0ad805480b7106c11b4035800a003400a8034800b005c00a80090006024c03285eb00b6017c10e80e7003a1b140cb8005030d017e00a80170012000c04985eb006b0004052803480b7005400081ad021602940964035806a034a02bc04b04d200d6008811100e6016c7334015802a023c2f08091010602640264015806a023c00080a500290156085801d07760872029c099046d013e36f8016805301b400b40038052000c36286bd03c1012e0ab802c8093097c07a4005800a102201ec005007900ce00289e8805700140b840298006054c35d81e8804b) (q (ReplayFast.packedGroup 2 0xc000806f02d50006015800104ee0582000c01b0002029c0528023003e01e4004802101aa00540218005003a002c32780450481002e0018079064e0b9401c809d010e0afca2e40058042007c023804b064e0014086400980f2013c3928047006a0c9a002c25904ba4df2001c0090006033400280bf033d) (ReplayFast.packedGroup 0 0x700d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32899 : (runProg 6 (evenMask 217) (s32899,get4 s32899 0) p32899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h30 h64 h76 h78 h87 h88 h91 h92 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32899 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3583,Z7819,(R u1 Z3 1)⟩,⟨Z994,(R (R Z4932 u12 12) u76 76),Z994,Z994⟩,⟨Z1943,(R (R Z6100 u64 64) u128 128),Z1943,Z1943⟩,⟨(R u113 Z2605 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3823,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1220,(R (R Z5047 u12 12) u76 76),Z1220,Z1220⟩,⟨Z2062,(R (R (R Z6599 u30 30) u64 64) u128 128),Z2062,Z2062⟩,⟨(R Z2784 u86 86),(R (R Z7362 u16 16) u30 30),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z369,(R (R Z4117 u12 12) u76 76),Z369,Z369⟩,⟨Z1499,(R Z5176 u78 78),Z1499,Z1499⟩,⟨(R u43 Z2222 43),(R Z6892 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2975 124),(R (R Z7478 u64 64) u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4749 u12 12) u76 76),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5712,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7026 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3237,(R Z7669 u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,(R (R Z4981 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1975,(R Z6270 u16 16),Z1975,Z1975⟩,⟨Z2660,Z7287,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1309,(R Z5071 u78 78),Z1309,Z1309⟩,⟨Z2083,Z6751,Z2083,Z2083⟩,⟨(R u87 Z2822 87),(R Z7393 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z402 u88 88),Z4224,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1552,Z5239,Z1552,Z1552⟩,⟨(R u43 Z2247 43),(R Z6925 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3016 43),(R Z7576 u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z774,Z4782,Z774,Z774⟩,⟨Z1780,Z5770,Z1780,Z1780⟩,⟨Z2483,Z7123,Z2483,Z2483⟩,⟨Z3351,(R Z7703 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3686,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1101 22),(R (R Z5010 u12 12) u76 76),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1994,(R (R Z6346 u64 64) u128 128),Z1994,Z1994⟩,⟨(R u49 Z2682 49),(R Z7307 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4010,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1350,(R Z5122 u78 78),Z1350,Z1350⟩,⟨Z2099,(R Z6794 u88 88),Z2099,Z2099⟩,⟨Z2853,(R Z7423 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z478,Z4532,Z478,Z478⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5291,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2315 109),(R Z6962 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3143 109),(R (R Z7622 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4875,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1853,Z5818,Z1853,Z1853⟩,⟨(R u113 Z2515 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3412,(R (R Z7739 u30 30) u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨(R u87 Z1192 87),(R (R Z5028 u12 12) u76 76),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2046,(R Z6476 u88 88),Z2046,Z2046⟩,⟨Z2745,(R (R Z7335 u16 16) u88 88),Z2745,Z2745⟩⟩,⟨⟨Z335,(R (R Z4081 u12 12) u76 76),Z335,Z335⟩,⟨(R (R u91 Z1412 91) u123 123),(R Z5155 u78 78),(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨Z2198,Z6835,Z2198,Z2198⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7445 u92 92),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4702,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1625,Z5377,Z1625,Z1625⟩,⟨(R u45 Z2332 45),Z6988,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3201,(R (R Z7645 u88 88) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R (R Z4912 u12 12) u76 76) u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1882,Z5871,Z1882,Z1882⟩,⟨(R u113 Z2549 113),Z7222,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3488,(R Z7777 u30 30),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z7833,(R u65 Z20 65)⟩,⟨Z998,(R (R Z4939 u12 12) u76 76),Z998,Z998⟩,⟨Z1955,Z6218,Z1955,Z1955⟩,⟨(R Z2626 u123 123),(R Z7255 u92 92),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨(R Z192 u76 76),Z3829,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1276 u27 27),(R (R Z5053 u12 12) u76 76),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2066,(R (R Z6650 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2789,(R (R Z7366 u16 16) u30 30),Z2789,Z2789⟩⟩,⟨⟨(R Z378 u16 16),(R Z4124 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1506,(R Z5182 u78 78),Z1506,Z1506⟩,⟨(R u107 Z2227 107),Z6904,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2982,(R (R Z7503 u30 30) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R Z696 u30 30),(R Z4755 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1754,Z5743,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7036 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3261 u128 128),(R Z7675 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3653,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4985 u12 12) u76 76),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1982,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1982,Z1982⟩,⟨Z2664,(R (R Z7292 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨Z244,Z3878,Z244,Z244⟩,⟨Z1316,(R Z5078 u78 78),Z1316,Z1316⟩,⟨Z2087,(R Z6766 u16 16),Z2087,Z2087⟩,⟨(R u87 Z2831 87),(R Z7399 u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u1 Z414 1),Z4248,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1569 u78 78) u86 86),Z5243,(R (R Z1569 u78 78) u86 86),(R (R Z1569 u78 78) u86 86)⟩,⟨(R u107 Z2273 107),Z6933,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),Z7584,(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩,⟨⟨Z812,Z4797,Z812,Z812⟩,⟨(R u43 Z1789 43),Z5784,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2490 49),(R Z7140 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3372,Z7713,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1108 22),(R (R Z5014 u12 12) u76 76),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2017,Z6436,Z2017,Z2017⟩,⟨(R u113 Z2708 113),(R Z7321 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R Z4050 u12 12) u76 76) u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1354 u92 92),(R Z5138 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6807,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2862 u64 64),(R Z7429 u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z495,Z4584,Z495,Z495⟩,⟨(R u87 Z1607 87),Z5299,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2320 109),Z6969,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3151 109),(R (R Z7631 u64 64) u128 128),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4882,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1861,Z5830,Z1861,Z1861⟩,⟨(R u113 Z2519 113),Z7189,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3420,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3769,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5032 u12 12) u76 76),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2050,Z6518,Z2050,Z2050⟩,⟨(R u22 Z2754 22),(R (R Z7339 u16 16) u88 88),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4092 u12 12) u76 76),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1466,(R Z5160 u78 78),Z1466,Z1466⟩,⟨Z2202,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2202,Z2202⟩,⟨(R u113 Z2937 113),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4733 u12 12) u76 76) u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5407,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2336 45),(R Z6999 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3205 u128 128),(R (R Z7650 u88 88) u92 92),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u91 (R u87 Z967 87) 91),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1887,Z6042,Z1887,Z1887⟩,⟨(R u113 Z2553 113),(R (R Z7228 u88 88) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3501,(R Z7784 u30 30),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R (R Z7839 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1002,(R (R Z4944 u12 12) u76 76),Z1002,Z1002⟩,⟨Z1964,(R Z6234 u16 16),Z1964,Z1964⟩,⟨Z2647,(R Z7263 u30 30),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u91 Z1283 91),(R Z5062 u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2072,Z6714,Z2072,Z2072⟩,⟨(R Z2809 u23 23),(R Z7370 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z383,(R Z4168 u78 78),Z383,Z383⟩,⟨Z1513,(R Z5188 u78 78),Z1513,Z1513⟩,⟨(R u107 Z2234 107),Z6912,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z2986 124),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4760 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1770,Z5756,Z1770,Z1770⟩,⟨(R Z2456 u64 64),(R Z7055 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3318,(R (R (R Z7681 u64 64) u88 88) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,(R (R Z4990 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1986,Z6306,Z1986,Z1986⟩,⟨(R u124 Z2668 124),(R (R Z7297 u16 16) u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z258,Z3882,Z258,Z258⟩,⟨Z1323,(R Z5082 u78 78),Z1323,Z1323⟩,⟨Z2091,(R Z6775 u16 16),Z2091,Z2091⟩,⟨Z2840,(R Z7411 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z446 65),Z4308,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1575,Z5262,Z1575,Z1575⟩,⟨(R u45 Z2300 45),(R Z6937 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3111 45),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4855,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u107 Z1819 107),Z5795,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2507 113),Z7152,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3384,Z7724,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u22 Z1119 22) u30 30),(R (R Z5019 u12 12) u76 76),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z2022,(R (R Z6456 u88 88) u92 92),Z2022,Z2022⟩,⟨(R u113 Z2718 113),(R Z7326 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z309,(R (R Z4055 u12 12) u76 76),Z309,Z309⟩,⟨Z1358,(R Z5144 u78 78),Z1358,Z1358⟩,⟨Z2155,(R (R Z6820 u30 30) u88 88),Z2155,Z2155⟩,⟨Z2867,(R (R (R Z7433 u64 64) u88 88) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4616,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u91 Z1611 91),Z5312,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2324 109),(R (R Z6973 u30 30) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7636 u88 88),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z923,Z4896,Z923,Z923⟩,⟨Z1866,Z5855,Z1866,Z1866⟩,⟨(R u49 Z2524 49),(R Z7193 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,(R Z7760 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3793,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u22 Z1212 22),(R (R Z5037 u12 12) u76 76),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2054,(R (R (R Z6566 u64 64) u92 92) u128 128),Z2054,Z2054⟩,⟨Z2768,(R (R Z7343 u16 16) u92 92),Z2768,Z2768⟩⟩,⟨⟨Z354,(R (R Z4102 u12 12) u76 76),Z354,Z354⟩,⟨(R Z1491 u30 30),(R Z5165 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨Z2206,(R Z6852 u30 30),Z2206,Z2206⟩,⟨Z2953,(R Z7457 u30 30),Z2953,Z2953⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4740 u12 12) u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5612,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u109 Z2356 109),(R Z7004 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3209,(R (R Z7655 u30 30) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4921 u12 12) u76 76),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u45 Z1892 45),(R Z6064 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2557 113),(R Z7235 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3521,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R (R Z7845 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1006,(R (R Z4948 u12 12) u76 76),Z1006,Z1006⟩,⟨Z1968,(R (R Z6256 u16 16) u92 92),Z1968,Z1968⟩,⟨(R Z2652 u60 60),(R (R Z7277 u64 64) u128 128),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z213 1),Z3861,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u91 Z1292 91),(R Z5066 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2079,(R Z6722 u30 30),Z2079,Z2079⟩,⟨(R u87 Z2817 87),(R Z7385 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z392,Z4192,Z392,Z392⟩,⟨Z1517,Z5204,Z1517,Z1517⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6919 u16 16),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z2990,(R (R Z7569 u30 30) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z752,(R Z4767 u78 78),Z752,Z752⟩,⟨Z1775,Z5763,Z1775,Z1775⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3326,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1093 u86 86),(R (R Z5005 u12 12) u76 76),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1990,Z6320,Z1990,Z1990⟩,⟨(R u124 Z2672 124),(R Z7302 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z3898 u12 12) u76 76),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1340,(R Z5116 u78 78),Z1340,Z1340⟩,⟨Z2095,(R Z6784 u30 30),Z2095,Z2095⟩,⟨Z2846,Z7415,Z2846,Z2846⟩⟩,⟨⟨Z465,Z4514,Z465,Z465⟩,⟨(R u91 Z1599 91),Z5283,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u45 Z2311 45),(R (R Z6945 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3134 109),Z7608,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4868,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1837,Z5801,Z1837,Z1837⟩,⟨(R u113 Z2511 113),(R Z7175 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3393,(R (R Z7732 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1187 87),(R (R Z5023 u12 12) u76 76),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2038,(R Z6464 u88 88),Z2038,Z2038⟩,⟨(R u113 Z2726 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z330,(R (R Z4077 u12 12) u76 76),Z330,Z330⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),(R Z5150 u78 78),(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨Z2178,(R Z6824 u88 88),Z2178,Z2178⟩,⟨(R (R Z2888 u88 88) u128 128),Z7440,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u43 Z525 43),Z4644,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5373,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2328 109),(R Z6980 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7641 u88 88),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z931 u86 86),(R (R (R Z4905 u12 12) u76 76) u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1876,Z5862,Z1876,Z1876⟩,⟨(R u49 Z2528 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3462,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z179,Z3800,Z179,Z179⟩,⟨(R u22 Z1216 22),(R (R Z5042 u12 12) u76 76),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2058,(R Z6588 u30 30),Z2058,Z2058⟩,⟨Z2777,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z360,(R (R Z4107 u12 12) u76 76),Z360,Z360⟩,⟨Z1495,(R Z5170 u78 78),Z1495,Z1495⟩,⟨(R u43 Z2214 43),(R (R Z6873 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2970 u60 60),Z7464,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4744 u12 12) u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5645,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2361 109),Z7010,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3232 u64 64),(R Z7663 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z990,(R (R Z4928 u12 12) u76 76),Z990,Z990⟩,⟨(R u109 Z1925 109),Z6072,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2579 49),(R Z7239 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3553,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3585,(R (R Z7822 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z995,(R (R Z4933 u12 12) u76 76),Z995,Z995⟩,⟨Z1944,(R Z6199 u30 30),Z1944,Z1944⟩,⟨(R u113 Z2613 113),(R (R Z7248 u30 30) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3825,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1221,(R (R Z5049 u12 12) u76 76),Z1221,Z1221⟩,⟨Z2063,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2063,Z2063⟩,⟨(R Z2785 u86 86),(R (R Z7363 u16 16) u30 30),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z372,(R (R Z4118 u12 12) u76 76),Z372,Z372⟩,⟨Z1500,(R Z5177 u78 78),Z1500,Z1500⟩,⟨(R u43 Z2223 43),Z6897,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2976 124),Z7484,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4750 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1731,Z5723,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7032,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3252,(R (R (R Z7672 u64 64) u88 88) u128 128),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1019,(R (R Z4982 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1976,(R Z6272 u16 16),Z1976,Z1976⟩,⟨Z2661,Z7288,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1310,(R Z5072 u78 78),Z1310,Z1310⟩,⟨Z2084,(R Z6752 u88 88),Z2084,Z2084⟩,⟨(R u87 Z2823 87),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z403 u88 88),Z4232,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1558,Z5240,Z1558,Z1558⟩,⟨(R u107 Z2269 107),(R Z6926 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R (R Z7577 u64 64) u88 88) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨Z775,Z4783,Z775,Z775⟩,⟨Z1781,Z5772,Z1781,Z1781⟩,⟨(R Z2484 u128 128),Z7124,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3352,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1102 22),(R (R Z5011 u12 12) u76 76),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1995,(R (R Z6348 u64 64) u128 128),Z1995,Z1995⟩,⟨(R u49 Z2687 49),(R (R Z7308 u16 16) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4012,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1351,(R Z5123 u78 78),Z1351,Z1351⟩,⟨Z2100,Z6801,Z2100,Z2100⟩,⟨Z2856,(R (R Z7424 u88 88) u92 92),Z2856,Z2856⟩⟩,⟨⟨(R Z480 u12 12),Z4540,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u91 Z1604 91),Z5293,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2316 109),Z6963,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3145 109),(R (R Z7626 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4876,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1856,Z5819,Z1856,Z1856⟩,⟨(R u113 Z2516 113),(R Z7180 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3413,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R u87 Z1193 87),(R (R Z5029 u12 12) u76 76),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2047,(R Z6486 u88 88),Z2047,Z2047⟩,⟨Z2748,(R (R Z7336 u16 16) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4082 u12 12) u76 76),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1424,(R Z5156 u78 78),Z1424,Z1424⟩,⟨Z2199,Z6836,Z2199,Z2199⟩,⟨(R u49 Z2902 49),(R Z7448 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4704,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1630,Z5378,Z1630,Z1630⟩,⟨(R u45 Z2333 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3202,(R (R Z7647 u88 88) u92 92),Z3202,Z3202⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R (R Z4913 u12 12) u76 76) u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1884,Z5964,Z1884,Z1884⟩,⟨(R u113 Z2550 113),Z7223,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3496,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z7834,(R u65 Z21 65)⟩,⟨Z999,(R (R Z4941 u12 12) u76 76),Z999,Z999⟩,⟨Z1956,Z6220,Z1956,Z1956⟩,⟨Z2628,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R Z193 u76 76),Z3830,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1278 u27 27),(R (R Z5056 u12 12) u76 76),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2067,(R (R Z6697 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2792,(R (R Z7367 u16 16) u30 30),Z2792,Z2792⟩⟩,⟨⟨(R Z379 u16 16),(R Z4148 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1507,(R Z5183 u78 78),Z1507,Z1507⟩,⟨(R u107 Z2228 107),(R Z6905 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z2983 124),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4757 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1755,Z5753,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7037 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3262 u123 123) u128 128),(R (R (R Z7677 u64 64) u88 88) u128 128),(R (R Z3262 u123 123) u128 128),(R (R Z3262 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1038 u88 88),(R (R Z4986 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1983,Z6300,Z1983,Z1983⟩,⟨(R u124 Z2665 124),(R Z7294 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z247,Z3879,Z247,Z247⟩,⟨Z1317,(R Z5079 u78 78),Z1317,Z1317⟩,⟨Z2088,(R (R Z6767 u16 16) u88 88),Z2088,Z2088⟩,⟨(R u87 Z2832 87),Z7403,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u65 Z434 65),Z4252,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1570 u78 78) u86 86),Z5246,(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6934 u88 88),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),(R (R Z7587 u64 64) u128 128),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128)⟩⟩,⟨⟨Z813,Z4833,Z813,Z813⟩,⟨(R u43 Z1792 43),Z5789,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2496 49),(R Z7141 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3373,Z7714,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3710,Z87,Z87⟩,⟨(R u22 Z1111 22),(R (R Z5015 u12 12) u76 76),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2018,(R (R Z6446 u64 64) u128 128),Z2018,Z2018⟩,⟨(R u113 Z2712 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (R Z4052 u12 12) u76 76) u78 78),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R Z1355 u92 92),(R Z5139 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6808 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2864 u64 64),(R Z7430 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z505,Z4588,Z505,Z505⟩,⟨Z1608,Z5301,Z1608,Z1608⟩,⟨(R u109 Z2321 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3153,(R (R Z7632 u64 64) u128 128),Z3153,Z3153⟩⟩,⟨⟨(R u22 Z894 22),Z4884,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1862,Z5834,Z1862,Z1862⟩,⟨(R u113 Z2520 113),(R Z7190 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3451,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z164,Z3771,Z164,Z164⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5034 u12 12) u76 76),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2051,Z6520,Z2051,Z2051⟩,⟨Z2755,(R (R Z7340 u16 16) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4096 u12 12) u76 76),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1477,(R Z5161 u78 78),Z1477,Z1477⟩,⟨Z2203,(R Z6849 u30 30),Z2203,Z2203⟩,⟨(R Z2942 u123 123),(R Z7454 u30 30),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4734 u12 12) u76 76),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1654,Z5410,Z1654,Z1654⟩,⟨(R u45 Z2337 45),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3206 u128 128),(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u87 Z968 87),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1888,Z6044,Z1888,Z1888⟩,⟨(R u113 Z2554 113),(R Z7231 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3505,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R (R Z7841 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1003,(R (R Z4945 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1965,(R Z6236 u16 16),Z1965,Z1965⟩,⟨(R Z2649 u60 60),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u1 Z201 1),Z3848,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u91 Z1284 91),(R Z5063 u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2076,Z6716,Z2076,Z2076⟩,⟨(R Z2810 u23 23),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z384,(R Z4170 u78 78),Z384,Z384⟩,⟨Z1514,(R Z5189 u78 78),Z1514,Z1514⟩,⟨(R u107 Z2235 107),Z6913,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2987 124),(R (R Z7563 u64 64) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4761 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1771,Z5757,Z1771,Z1771⟩,⟨(R Z2457 u16 16),(R (R Z7056 u16 16) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3319,(R Z7682 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1068 u23 23),(R (R Z5002 u12 12) u76 76),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1987,(R Z6314 u30 30),Z1987,Z1987⟩,⟨(R u124 Z2669 124),(R (R Z7298 u16 16) u30 30),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u22 Z261 22),Z3884,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1327,(R Z5083 u78 78),Z1327,Z1327⟩,⟨Z2092,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2092,Z2092⟩,⟨Z2841,Z7412,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z449 65),Z4446,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1576,Z5269,Z1576,Z1576⟩,⟨(R u45 Z2301 45),Z6938,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3113 45),(R Z7599 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4858,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u107 Z1827 107),Z5797,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2508 113),Z7159,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3385,Z7727,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u22 Z1121 22) u30 30),(R (R Z5020 u12 12) u76 76),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨Z2025,(R (R Z6458 u30 30) u88 88),Z2025,Z2025⟩,⟨(R u113 Z2719 113),(R Z7327 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4056 u12 12) u76 76),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1359 u92 92),(R Z5146 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2175,(R Z6821 u88 88),Z2175,Z2175⟩,⟨Z2869,(R Z7434 u92 92),Z2869,Z2869⟩⟩,⟨⟨(R Z510 u78 78),Z4624,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u87 Z1612 87),Z5341,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2325 109),(R Z6974 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7638 u88 88),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z924,Z4897,Z924,Z924⟩,⟨Z1869,Z5856,Z1869,Z1869⟩,⟨(R u49 Z2525 49),Z7194,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3456,(R Z7763 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z173,Z3794,Z173,Z173⟩,⟨(R u22 Z1213 22),(R (R Z5038 u12 12) u76 76),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2055,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2055,Z2055⟩,⟨Z2771,(R (R Z7344 u16 16) u30 30),Z2771,Z2771⟩⟩,⟨⟨Z356,(R (R Z4104 u12 12) u76 76),Z356,Z356⟩,⟨Z1492,(R Z5166 u78 78),Z1492,Z1492⟩,⟨(R u43 Z2210 43),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2963,(R Z7459 u30 30),Z2963,Z2963⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4741 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1675 u88 88) u128 128),Z5626,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u109 Z2357 109),(R Z7005 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3210 u128 128),(R (R Z7656 u30 30) u88 88),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R (R Z4924 u12 12) u76 76),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1913,(R Z6066 u30 30),Z1913,Z1913⟩,⟨(R u113 Z2558 113),(R Z7236 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3524,(R Z7792 u30 30),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3632,(R (R Z7850 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1007,(R (R Z4950 u12 12) u76 76),Z1007,Z1007⟩,⟨Z1969,(R (R Z6258 u16 16) u30 30),Z1969,Z1969⟩,⟨(R Z2653 u60 60),(R (R Z7282 u64 64) u128 128),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u91 Z1293 91),(R Z5067 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2080,(R Z6732 u16 16),Z2080,Z2080⟩,⟨Z2818,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z394,Z4212,Z394,Z394⟩,⟨Z1518,Z5206,Z1518,Z1518⟩,⟨Z2242,(R (R Z6920 u16 16) u88 88),Z2242,Z2242⟩,⟨Z2991,(R Z7570 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z758,Z4774,Z758,Z758⟩,⟨Z1776,Z5764,Z1776,Z1776⟩,⟨Z2476,(R (R Z7081 u64 64) u128 128),Z2476,Z2476⟩,⟨Z3327,(R Z7693 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1096 22),(R (R Z5006 u12 12) u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1991,Z6334,Z1991,Z1991⟩,⟨Z2673,(R Z7303 u16 16),Z2673,Z2673⟩⟩,⟨⟨Z269,(R (R Z3974 u12 12) u76 76),Z269,Z269⟩,⟨Z1341,(R Z5118 u78 78),Z1341,Z1341⟩,⟨Z2096,Z6785,Z2096,Z2096⟩,⟨Z2847,Z7419,Z2847,Z2847⟩⟩,⟨⟨Z466,Z4516,Z466,Z466⟩,⟨(R u87 Z1600 87),Z5284,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2312 45),(R Z6959 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3137 109),Z7612,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4869,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1849,Z5807,Z1849,Z1849⟩,⟨(R u113 Z2512 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3394,(R (R Z7733 u30 30) u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1188 87),(R (R Z5024 u12 12) u76 76),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2041,(R Z6466 u88 88),Z2041,Z2041⟩,⟨Z2731,(R (R Z7332 u16 16) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4078 u12 12) u76 76),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),(R Z5151 u78 78),(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨Z2180,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2180,Z2180⟩,⟨(R Z2889 u88 88),Z7442,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u43 Z530 43),Z4648,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5374,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨Z2329,(R (R (R Z6981 u64 64) u88 88) u128 128),Z2329,Z2329⟩,⟨Z3189,(R (R (R Z7642 u64 64) u88 88) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R Z932 u86 86),(R (R (R Z4908 u12 12) u76 76) u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1877,Z5864,Z1877,Z1877⟩,⟨(R u49 Z2530 49),(R (R Z7214 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3464,(R Z7772 u30 30),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z180,Z3810,Z180,Z180⟩,⟨(R u22 Z1217 22),(R (R Z5043 u12 12) u76 76),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2059,(R Z6590 u30 30),Z2059,Z2059⟩,⟨Z2781,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2781,Z2781⟩⟩,⟨⟨Z363,(R (R Z4108 u12 12) u76 76),Z363,Z363⟩,⟨Z1496,(R Z5171 u78 78),Z1496,Z1496⟩,⟨(R u43 Z2216 43),(R (R Z6880 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2971,Z7468,Z2971,Z2971⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4745 u12 12) u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5646,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2363 109),Z7012,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3234 u64 64),(R (R (R Z7666 u64 64) u88 88) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z991,(R (R Z4929 u12 12) u76 76),Z991,Z991⟩,⟨(R u109 Z1930 109),Z6088,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2588 49),Z7240,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3555,(R (R Z7802 u64 64) u128 128),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R (R Z7829 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z996,(R (R Z4935 u12 12) u76 76),Z996,Z996⟩,⟨Z1947,Z6208,Z1947,Z1947⟩,⟨(R u113 Z2614 113),(R Z7249 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z190,Z3826,Z190,Z190⟩,⟨(R Z1226 u23 23),(R (R Z5050 u12 12) u76 76),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2064,Z6616,Z2064,Z2064⟩,⟨(R Z2786 u86 86),(R (R Z7364 u16 16) u30 30),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4119 u12 12) u76 76),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1501,(R Z5178 u78 78),Z1501,Z1501⟩,⟨(R u43 Z2224 43),(R (R Z6900 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2978,(R (R Z7485 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4751 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1742,Z5724,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7033 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3258 u123 123) u128 128),(R Z7673 u88 88),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z35,Z35⟩,⟨Z1031,(R (R Z4983 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1979,(R Z6280 u16 16),Z1979,Z1979⟩,⟨(R u124 Z2662 124),(R (R Z7289 u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3876,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1311,(R Z5075 u78 78),Z1311,Z1311⟩,⟨Z2085,Z6760,Z2085,Z2085⟩,⟨(R u87 Z2828 87),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z404 u88 88),Z4240,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1566 u78 78) u86 86),Z5241,(R (R Z1566 u78 78) u86 86),(R (R Z1566 u78 78) u86 86)⟩,⟨(R u107 Z2270 107),(R Z6928 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u124 (R (R Z3100 u92 92) u123 123) 124) u128 128),Z7581,(R (R u124 (R (R Z3100 u92 92) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u92 92) u123 123) 124) u128 128)⟩⟩,⟨⟨Z776,Z4789,Z776,Z776⟩,⟨Z1782,Z5779,Z1782,Z1782⟩,⟨(R Z2485 u128 128),(R Z7138 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3357,Z7708,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3694,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1105 22),(R (R Z5012 u12 12) u76 76),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1996,(R Z6412 u92 92),Z1996,Z1996⟩,⟨(R u49 Z2694 49),(R (R Z7311 u16 16) u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z296 u86 86),Z4020,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1352,(R Z5125 u78 78),Z1352,Z1352⟩,⟨Z2101,(R (R Z6805 u64 64) u128 128),Z2101,Z2101⟩,⟨Z2859,(R (R Z7425 u30 30) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z483 u12 12),Z4548,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u91 Z1605 91),Z5294,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2317 109),Z6964,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3147 109),Z7628,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4878,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1858,Z5822,Z1858,Z1858⟩,⟨(R u113 Z2517 113),(R Z7185 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3417,(R Z7744 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z148,Z3764,Z148,Z148⟩,⟨(R u87 Z1194 87),(R (R Z5030 u12 12) u76 76),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2048,(R (R (R Z6490 u64 64) u88 88) u128 128),Z2048,Z2048⟩,⟨(R u22 Z2749 22),(R (R Z7337 u16 16) u88 88),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4084 u12 12) u76 76),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R Z1437 u12 12) u27 27) u60 60),(R Z5157 u78 78),(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R (R Z1437 u12 12) u27 27) u60 60)⟩,⟨Z2200,(R (R Z6839 u30 30) u92 92),Z2200,Z2200⟩,⟨(R u113 Z2924 113),(R Z7449 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4716,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5381,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2334 45),(R Z6993 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3203,(R (R Z7648 u88 88) u92 92),Z3203,Z3203⟩⟩,⟨⟨(R Z959 u23 23),(R (R (R Z4914 u12 12) u76 76) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1885,Z5988,Z1885,Z1885⟩,⟨(R u113 Z2551 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3498,(R Z7782 u30 30),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R (R Z7836 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1000,(R (R Z4942 u12 12) u76 76),Z1000,Z1000⟩,⟨Z1959,(R (R Z6230 u64 64) u128 128),Z1959,Z1959⟩,⟨Z2635,(R Z7259 u30 30),Z2635,Z2635⟩⟩,⟨⟨Z194,Z3831,Z194,Z194⟩,⟨Z1279,(R Z5057 u78 78),Z1279,Z1279⟩,⟨Z2068,(R (R Z6710 u64 64) u128 128),Z2068,Z2068⟩,⟨Z2795,(R (R Z7368 u16 16) u30 30),Z2795,Z2795⟩⟩,⟨⟨Z380,(R Z4160 u78 78),Z380,Z380⟩,⟨Z1509,(R Z5185 u78 78),Z1509,Z1509⟩,⟨(R u107 Z2230 107),(R Z6907 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z2984 124),(R Z7526 u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z724,(R Z4758 u78 78),Z724,Z724⟩,⟨Z1756,Z5754,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7049,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3263 u123 123),(R Z7678 u88 88),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3658,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4987 u12 12) u76 76),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1984,(R Z6302 u88 88),Z1984,Z1984⟩,⟨Z2666,(R (R Z7295 u16 16) u88 88),Z2666,Z2666⟩⟩,⟨⟨Z249,Z3880,Z249,Z249⟩,⟨Z1321,(R Z5080 u78 78),Z1321,Z1321⟩,⟨Z2089,(R (R Z6770 u16 16) u30 30),Z2089,Z2089⟩,⟨(R u87 Z2833 87),Z7406,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z437 65),Z4274,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1571 u78 78) u86 86),Z5258,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6935,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3105,(R (R Z7588 u30 30) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z823,Z4834,Z823,Z823⟩,⟨(R u107 Z1815 107),Z5791,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2505 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3375,Z7718,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1114 22),(R (R Z5016 u12 12) u76 76),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2020,(R (R Z6448 u64 64) u128 128),Z2020,Z2020⟩,⟨(R u113 Z2713 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,(R (R Z4053 u12 12) u76 76),Z300,Z300⟩,⟨(R Z1356 u92 92),(R Z5141 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6809 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2865 u64 64),(R Z7431 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4592,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5303,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2322 109),(R Z6971 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,(R (R Z7633 u88 88) u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u22 Z895 22),Z4885,(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1863,Z5843,Z1863,Z1863⟩,⟨(R u113 Z2521 113),Z7191,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,(R (R (R Z7758 u64 64) u92 92) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3773,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5035 u12 12) u76 76),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2052,(R (R Z6532 u64 64) u128 128),Z2052,Z2052⟩,⟨Z2762,(R (R Z7341 u16 16) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z348,(R (R Z4098 u12 12) u76 76),Z348,Z348⟩,⟨(R Z1489 u30 30),(R Z5163 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2204,(R Z6850 u30 30),Z2204,Z2204⟩,⟨Z2946,(R Z7455 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4735 u12 12) u76 76),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1672 u88 88) u92 92),Z5604,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u45 Z2338 45),(R Z7002 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3207 u128 128),(R (R Z7653 u30 30) u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u87 Z969 87),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1889,Z6052,Z1889,Z1889⟩,⟨(R u113 Z2555 113),(R Z7233 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3506,(R Z7787 u30 30),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,(R (R Z7842 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1004,(R (R Z4946 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1966,(R Z6244 u16 16),Z1966,Z1966⟩,⟨(R Z2650 u60 60),(R (R Z7271 u64 64) u128 128),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3849,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1286,(R Z5064 u78 78),Z1286,Z1286⟩,⟨Z2077,Z6720,Z2077,Z2077⟩,⟨Z2815,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z388,(R Z4172 u78 78),Z388,Z388⟩,⟨Z1515,Z5195,Z1515,Z1515⟩,⟨(R u107 Z2237 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z2988 124),(R Z7567 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4763 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1772,Z5759,Z1772,Z1772⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7059 u16 16) u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3322,(R Z7683 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1082 87),(R (R Z5003 u12 12) u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1988,(R Z6316 u30 30),Z1988,Z1988⟩,⟨Z2670,(R Z7299 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z262,Z3885,Z262,Z262⟩,⟨Z1338,(R Z5086 u78 78),Z1338,Z1338⟩,⟨Z2093,Z6779,Z2093,Z2093⟩,⟨Z2843,(R Z7413 u92 92),Z2843,Z2843⟩⟩,⟨⟨Z455,Z4448,Z455,Z455⟩,⟨Z1582,Z5278,Z1582,Z1582⟩,⟨(R u45 Z2309 45),Z6942,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3115 45),(R Z7601 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z827 u78 78),Z4863,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1828 107),Z5798,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2509 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3388,Z7728,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1185 87),(R (R Z5021 u12 12) u76 76),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2028,(R (R Z6460 u30 30) u88 88),Z2028,Z2028⟩,⟨(R u113 Z2720 113),(R Z7328 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4060 u12 12) u76 76),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u91 Z1397 91),(R Z5147 u78 78),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨Z2176,(R Z6822 u88 88),Z2176,Z2176⟩,⟨Z2878,(R Z7435 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4628,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u87 Z1613 87),Z5350,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2326 109),(R Z6975 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7639 u88 88),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z925,Z4903,Z925,Z925⟩,⟨Z1870,Z5858,Z1870,Z1870⟩,⟨(R u49 Z2526 49),Z7198,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3458,(R Z7764 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z174,Z3797,Z174,Z174⟩,⟨(R u22 Z1214 22),(R (R Z5040 u12 12) u76 76),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2056,(R Z6578 u30 30),Z2056,Z2056⟩,⟨Z2772,(R Z7345 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z357,(R (R Z4105 u12 12) u76 76),Z357,Z357⟩,⟨Z1493,(R Z5167 u78 78),Z1493,Z1493⟩,⟨(R u43 Z2212 43),(R (R Z6862 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2965,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4742 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5630,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u109 Z2358 109),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3211,(R (R Z7657 u30 30) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R (R Z4926 u12 12) u76 76),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u109 Z1918 109),(R Z6068 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2575,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2575,Z2575⟩,⟨Z3531,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3633,(R (R Z7851 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1008,(R (R Z4951 u12 12) u76 76),Z1008,Z1008⟩,⟨Z1972,(R (R Z6260 u16 16) u30 30),Z1972,Z1972⟩,⟨(R Z2654 u60 60),Z7283,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z225 65),Z3868,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1305,(R Z5068 u78 78),Z1305,Z1305⟩,⟨Z2081,(R Z6739 u30 30),Z2081,Z2081⟩,⟨(R u87 Z2820 87),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z397,Z4216,Z397,Z397⟩,⟨Z1546,Z5237,Z1546,Z1546⟩,⟨(R u43 Z2243 43),(R (R Z6923 u16 16) u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2997,(R Z7571 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z772,Z4775,Z772,Z772⟩,⟨Z1778,Z5766,Z1778,Z1778⟩,⟨Z2479,(R Z7098 u30 30),Z2479,Z2479⟩,⟨Z3328,(R Z7695 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1098 22),(R (R Z5007 u12 12) u76 76),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1992,Z6336,Z1992,Z1992⟩,⟨(R u124 Z2674 124),(R Z7305 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z277,(R (R Z3976 u12 12) u76 76),Z277,Z277⟩,⟨Z1342,(R Z5119 u78 78),Z1342,Z1342⟩,⟨Z2097,Z6788,Z2097,Z2097⟩,⟨Z2850,Z7421,Z2850,Z2850⟩⟩,⟨⟨Z476,Z4520,Z476,Z476⟩,⟨Z1601,Z5288,Z1601,Z1601⟩,⟨(R u109 Z2313 109),Z6960,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3139 109),Z7614,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4872,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1850,Z5812,Z1850,Z1850⟩,⟨(R u113 Z2513 113),(R Z7177 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3395,(R (R Z7736 u30 30) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1189 87),(R (R Z5025 u12 12) u76 76),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2043,(R Z6470 u88 88),Z2043,Z2043⟩,⟨Z2734,(R (R (R Z7333 u16 16) u88 88) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z333,(R (R Z4079 u12 12) u76 76),Z333,Z333⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),(R Z5152 u78 78),(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨Z2195,Z6832,Z2195,Z2195⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7443 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4676,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 Z1617 91),Z5375,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 Z2330 45),Z6985,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3191,(R (R (R Z7643 u30 30) u88 88) u92 92),Z3191,Z3191⟩⟩,⟨⟨Z933,(R (R (R Z4910 u12 12) u76 76) u78 78),Z933,Z933⟩,⟨Z1879,Z5865,Z1879,Z1879⟩,⟨(R u49 Z2531 49),(R Z7215 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3465,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z183,Z3811,Z183,Z183⟩,⟨Z1218,(R (R Z5045 u12 12) u76 76),Z1218,Z1218⟩,⟨Z2060,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2060,Z2060⟩,⟨(R Z2782 u86 86),(R (R Z7357 u16 16) u92 92),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z365,(R (R Z4114 u12 12) u76 76),Z365,Z365⟩,⟨Z1497,(R Z5173 u78 78),Z1497,Z1497⟩,⟨(R u43 Z2218 43),(R (R Z6883 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2972 u60 60),Z7470,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4746 u12 12) u76 76),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5648,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2381 u78 78),Z7016,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3235 u64 64),(R Z7667 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z992,(R (R Z4930 u12 12) u76 76),Z992,Z992⟩,⟨(R u109 Z1931 109),Z6094,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2602 113),Z7244,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3560,(R (R Z7807 u64 64) u128 128),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R (R Z7831 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z997,(R (R Z4936 u12 12) u76 76),Z997,Z997⟩,⟨Z1953,Z6216,Z1953,Z1953⟩,⟨(R u113 Z2617 113),(R Z7253 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3827,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1254,(R (R Z5052 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2065,(R (R Z6626 u64 64) u128 128),Z2065,Z2065⟩,⟨Z2787,(R (R Z7365 u16 16) u30 30),Z2787,Z2787⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4120 u12 12) u76 76),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1503,(R Z5181 u78 78),Z1503,Z1503⟩,⟨(R u107 Z2226 107),Z6902,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2979,(R (R Z7488 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4752 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1745,Z5739,Z1745,Z1745⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7035 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3260 u123 123) u128 128),(R Z7674 u88 88),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3652,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4984 u12 12) u76 76),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1981,(R Z6288 u16 16),Z1981,Z1981⟩,⟨(R u124 Z2663 124),(R (R Z7291 u64 64) u128 128),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3877,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1315,(R Z5077 u78 78),Z1315,Z1315⟩,⟨Z2086,(R (R Z6763 u64 64) u128 128),Z2086,Z2086⟩,⟨(R u87 Z2829 87),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z405 u88 88),Z4246,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1568 u78 78),Z5242,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R (R u124 (R (R Z3101 u92 92) u123 123) 124) u128 128),Z7583,(R (R u124 (R (R Z3101 u92 92) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u92 92) u123 123) 124) u128 128)⟩⟩,⟨⟨Z811,Z4795,Z811,Z811⟩,⟨Z1784,Z5782,Z1784,Z1784⟩,⟨(R Z2486 u128 128),(R Z7139 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3359,Z7712,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1107 22),(R (R Z5013 u12 12) u76 76),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2006,(R Z6416 u30 30),Z2006,Z2006⟩,⟨(R u49 Z2700 49),(R (R Z7320 u16 16) u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4034,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1353,(R Z5126 u78 78),Z1353,Z1353⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6806 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2861 u64 64),(R Z7426 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z484,Z4560,Z484,Z484⟩,⟨(R u87 Z1606 87),Z5298,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2319 109),Z6967,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3150 109),(R (R Z7629 u64 64) u128 128),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4879,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1859,Z5828,Z1859,Z1859⟩,⟨(R u113 Z2518 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3418,(R Z7746 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z160,Z3765,Z160,Z160⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5031 u12 12) u76 76),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2049,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2049,Z2049⟩,⟨(R u22 Z2750 22),(R (R Z7338 u16 16) u88 88),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4088 u12 12) u76 76),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z5158 u78 78),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2201,(R Z6843 u92 92),Z2201,Z2201⟩,⟨(R u113 Z2928 113),(R Z7451 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,Z4732,Z618,Z618⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5404,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2335 45),(R Z6997 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3204,(R (R Z7649 u88 88) u92 92),Z3204,Z3204⟩⟩,⟨⟨(R Z960 u27 27),(R (R (R Z4915 u12 12) u76 76) u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1886,(R Z5994 u30 30),Z1886,Z1886⟩,⟨(R u113 Z2552 113),(R Z7227 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3500,(R Z7783 u30 30),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,Z7837,(R u65 Z23 65)⟩,⟨Z1001,(R (R Z4943 u12 12) u76 76),Z1001,Z1001⟩,⟨Z1962,(R (R Z6232 u64 64) u128 128),Z1962,Z1962⟩,⟨Z2641,(R Z7261 u30 30),Z2641,Z2641⟩⟩,⟨⟨(R u1 Z195 1),Z3843,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u91 Z1281 91),(R Z5060 u78 78),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2069,(R (R Z6712 u64 64) u128 128),Z2069,Z2069⟩,⟨Z2801,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z381,(R Z4166 u78 78),Z381,Z381⟩,⟨Z1510,(R Z5186 u78 78),Z1510,Z1510⟩,⟨(R u107 Z2232 107),Z6910,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2985 124),(R Z7533 u30 30),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4759 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1768,Z5755,Z1768,Z1768⟩,⟨Z2435,(R (R Z7052 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3317,(R Z7679 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z4989 u12 12) u76 76),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1985,(R Z6304 u88 88),Z1985,Z1985⟩,⟨Z2667,(R Z7296 u16 16),Z2667,Z2667⟩⟩,⟨⟨Z256,Z3881,Z256,Z256⟩,⟨Z1322,(R Z5081 u78 78),Z1322,Z1322⟩,⟨Z2090,(R Z6773 u16 16),Z2090,Z2090⟩,⟨Z2834,(R (R Z7410 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z440 65),Z4276,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1572,Z5259,Z1572,Z1572⟩,⟨(R u45 Z2299 45),(R Z6936 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3108 45),(R Z7593 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4849,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u107 Z1818 107),Z5792,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2506 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3382,Z7723,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3713,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u22 Z1117 22) u30 30),(R (R Z5017 u12 12) u76 76),(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨Z2021,(R Z6452 u88 88),Z2021,Z2021⟩,⟨(R u113 Z2714 113),(R Z7325 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z307,(R (R Z4054 u12 12) u76 76),Z307,Z307⟩,⟨(R Z1357 u92 92),(R Z5143 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6818 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2866 u64 64),(R Z7432 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4596,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u91 Z1610 91),Z5308,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 Z2323 109),(R (R Z6972 u88 88) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3179 u64 64),(R Z7635 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z907,Z4888,Z907,Z907⟩,⟨Z1864,Z5845,Z1864,Z1864⟩,⟨(R u49 Z2523 49),(R Z7192 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3454,(R Z7759 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3774,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5036 u12 12) u76 76),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2053,(R Z6556 u92 92),Z2053,Z2053⟩,⟨Z2763,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z353,(R (R Z4100 u12 12) u76 76),Z353,Z353⟩,⟨(R Z1490 u30 30),(R Z5164 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2205,(R Z6851 u30 30),Z2205,Z2205⟩,⟨Z2952,(R Z7456 u30 30),Z2952,Z2952⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4738 u12 12) u76 76),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z5606,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u45 Z2339 45),(R Z7003 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3208 u128 128),(R (R Z7654 u30 30) u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u91 Z970 91),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1890,(R Z6062 u92 92),Z1890,Z1890⟩,⟨(R u113 Z2556 113),(R Z7234 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3517,(R Z7788 u30 30),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,Z7843,(R u65 Z27 65)⟩,⟨Z1005,(R (R Z4947 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1967,(R (R Z6248 u16 16) u88 88),Z1967,Z1967⟩,⟨Z2651,Z7274,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z207 1),Z3854,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1287,(R Z5065 u78 78),Z1287,Z1287⟩,⟨Z2078,(R Z6721 u92 92),Z2078,Z2078⟩,⟨Z2816,(R Z7384 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z390,(R Z4184 u78 78),Z390,Z390⟩,⟨Z1516,Z5200,Z1516,Z1516⟩,⟨(R u107 Z2239 107),(R Z6917 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2989,(R (R Z7568 u88 88) u92 92),Z2989,Z2989⟩⟩,⟨⟨Z750,(R Z4764 u78 78),Z750,Z750⟩,⟨Z1774,Z5761,Z1774,Z1774⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7062 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3325,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1083 87),(R (R Z5004 u12 12) u76 76),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1989,Z6318,Z1989,Z1989⟩,⟨(R u124 Z2671 124),(R Z7300 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u22 Z263 22),Z3886,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1339,(R Z5087 u78 78),Z1339,Z1339⟩,⟨Z2094,(R Z6781 u88 88),Z2094,Z2094⟩,⟨Z2844,(R Z7414 u30 30),Z2844,Z2844⟩⟩,⟨⟨Z459,Z4464,Z459,Z459⟩,⟨Z1588,Z5281,Z1588,Z1588⟩,⟨(R u45 Z2310 45),Z6944,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3121 45),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z828 u76 76),Z4864,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1833,Z5800,Z1833,Z1833⟩,⟨(R u113 Z2510 113),(R Z7173 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3392,(R (R Z7729 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1186 87),(R (R Z5022 u12 12) u76 76),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2032,(R Z6462 u88 88),Z2032,Z2032⟩,⟨(R u113 Z2725 113),(R Z7330 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4072 u12 12) u76 76),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u91 Z1403 91),(R Z5149 u78 78),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2177,(R Z6823 u88 88),Z2177,Z2177⟩,⟨(R Z2887 u128 128),Z7436,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z512,Z4636,Z512,Z512⟩,⟨Z1614,Z5367,Z1614,Z1614⟩,⟨(R u109 Z2327 109),(R Z6978 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3183 u30 30),(R Z7640 u88 88),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z930 u86 86),(R (R (R Z4904 u12 12) u76 76) u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1875,Z5859,Z1875,Z1875⟩,⟨(R u49 Z2527 49),Z7200,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3460,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z177,Z3799,Z177,Z177⟩,⟨(R u22 Z1215 22),(R (R Z5041 u12 12) u76 76),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2057,(R Z6586 u30 30),Z2057,Z2057⟩,⟨Z2774,(R Z7349 u16 16),Z2774,Z2774⟩⟩,⟨⟨Z359,(R (R Z4106 u12 12) u76 76),Z359,Z359⟩,⟨Z1494,(R Z5168 u78 78),Z1494,Z1494⟩,⟨(R u43 Z2213 43),(R (R Z6868 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2968 u60 60),Z7463,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4743 u12 12) u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1678,Z5638,Z1678,Z1678⟩,⟨(R u109 Z2360 109),Z7009,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3226,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z3226,Z3226⟩⟩,⟨⟨Z989,(R (R Z4927 u12 12) u76 76),Z989,Z989⟩,⟨(R u109 Z1924 109),Z6070,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2576 49),(R Z7238 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3545,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3635,(R (R Z7852 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1009,(R (R Z4980 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1973,(R Z6262 u16 16),Z1973,Z1973⟩,⟨(R u124 Z2659 124),Z7284,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3873,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R Z5069 u78 78),Z1307,Z1307⟩,⟨Z2082,Z6749,Z2082,Z2082⟩,⟨Z2821,(R Z7392 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R Z400 u88 88),Z4220,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1549,Z5238,Z1549,Z1549⟩,⟨(R u43 Z2244 43),(R Z6924 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3011 43),(R Z7574 u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z773,Z4779,Z773,Z773⟩,⟨Z1779,Z5769,Z1779,Z1779⟩,⟨(R Z2482 u128 128),(R (R Z7109 u30 30) u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3337,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1099 22),(R (R Z5008 u12 12) u76 76),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1993,Z6342,Z1993,Z1993⟩,⟨Z2677,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z286,(R Z3980 u78 78),Z286,Z286⟩,⟨Z1343,(R Z5121 u78 78),Z1343,Z1343⟩,⟨Z2098,(R (R Z6792 u64 64) u128 128),Z2098,Z2098⟩,⟨Z2852,(R (R Z7422 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z477,Z4524,Z477,Z477⟩,⟨Z1602,Z5290,Z1602,Z1602⟩,⟨(R u109 Z2314 109),(R Z6961 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3141 109),(R (R Z7617 u64 64) u128 128),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4874,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1852,Z5816,Z1852,Z1852⟩,⟨(R u113 Z2514 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3399,(R (R Z7737 u30 30) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1190 87),(R (R Z5027 u12 12) u76 76),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2044,(R Z6474 u88 88),Z2044,Z2044⟩,⟨Z2736,(R (R (R Z7334 u16 16) u30 30) u88 88),Z2736,Z2736⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4080 u12 12) u76 76),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),(R Z5153 u78 78),(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨Z2197,Z6834,Z2197,Z2197⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7444 u30 30) u92 92),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4694,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u87 Z1618 87),Z5376,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2331 45),Z6987,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3193,(R (R Z7644 u88 88) u92 92),Z3193,Z3193⟩⟩,⟨⟨(R Z934 u86 86),(R (R (R Z4911 u12 12) u76 76) u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1880,Z5868,Z1880,Z1880⟩,⟨(R u49 Z2532 49),Z7220,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3467,(R Z7776 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z186,Z3818,Z186,Z186⟩,⟨Z1219,(R (R Z5046 u12 12) u76 76),Z1219,Z1219⟩,⟨Z2061,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2061,Z2061⟩,⟨(R Z2783 u86 86),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z366,(R (R Z4116 u12 12) u76 76),Z366,Z366⟩,⟨Z1498,(R Z5174 u78 78),Z1498,Z1498⟩,⟨(R u43 Z2221 43),(R Z6885 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z2973 124),(R (R Z7473 u64 64) u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z676,(R (R Z4747 u12 12) u76 76),Z676,Z676⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5652,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7021 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3236 u64 64),(R Z7668 u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z993,(R (R Z4931 u12 12) u76 76),Z993,Z993⟩,⟨Z1939,(R (R Z6098 u64 64) u128 128),Z1939,Z1939⟩,⟨(R u113 Z2604 113),Z7246,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3581,(R (R Z7814 u64 64) u128 128),Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32899 ok32899)
