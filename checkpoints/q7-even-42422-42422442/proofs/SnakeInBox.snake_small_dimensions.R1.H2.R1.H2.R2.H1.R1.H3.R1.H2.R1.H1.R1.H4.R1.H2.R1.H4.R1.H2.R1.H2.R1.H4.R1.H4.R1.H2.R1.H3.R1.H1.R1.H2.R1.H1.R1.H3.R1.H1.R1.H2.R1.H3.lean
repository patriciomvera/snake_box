import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s27801 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (node (lf 102815948431499) (lf 1144026465202847820) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388872717) (lf 9371954909019137376334) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091597) (lf 7010609525898806263864) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 92919001325701) (lf 878301993499017246) (lf 92919001325701) (lf 92919001325701)) (node (lf 837769598262853778) (lf 9371702681051725103134) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132506252353681) (lf 936823494652559368) (lf 132506252353681) (lf 132506252353681)) (lf 1675403390463279188)) (node (node (lf 14295408773) (lf 1008913531129298998) (lf 14295408773) (lf 14295408773)) (node (lf 173731159187514) (lf 9298086847040151207976) (lf 173731159187514) (lf 173731159187514)) (node (lf 761931) (lf 8781388847497343172622) (lf 761931) (lf 761931)) (lf 2089087)) (node (node (lf 1843353) (lf 819747500822282280) (lf 1843353) (lf 1843353)) (node (lf 614467) (lf 131955220676686) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 7231916401692590342182) (lf 7315693605) (lf 7315693605)) (lf 3522847))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 1062952877965025444) (lf 7822131139562495524888) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 129756131049668) (lf 950350790370050062) (lf 129756131049668) (lf 129756131049668)) (node (lf 69826438324303) (lf 7674728343549600366652) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11476885643) (lf 918841537642201128) (lf 11476885643) (lf 11476885643)) (node (lf 105015642841255) (lf 139648580960286) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 1153022668803866632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023607)) (node (node (lf 6715326495144419672198) (lf 918844288233209928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356244511) (lf 17047060606) (lf 35738356244511) (lf 35738356244511)) (node (lf 1126021966727823514) (lf 7231952417295469838350) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 9445881521099197104318)) (node (node (lf 10773348921001831055364) (lf 139649520631934) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670172896167502018) (lf 7600923349557583544374) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1958119) (lf 1153025969352065062) (lf 1958119) (lf 1958119)) (lf 3309875))) (node (node (node (lf 13221568645) (lf 107212585435160) (lf 13221568645) (lf 13221568645)) (node (lf 7449600039) (lf 113259898847256) (lf 7449600039) (lf 7449600039)) (node (lf 8191291231262545068174) (lf 950363986791481392) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 1153052359242137662) (lf 1974385) (lf 1974385))) (node (node (lf 113809185431691) (lf 13087719478) (lf 113809185431691) (lf 113809185431691)) (node (lf 12953526455) (lf 9371810767442782191646) (lf 12953526455) (lf 12953526455)) (node (lf 974871) (lf 846766893925957644) (lf 974871) (lf 974871)) (lf 1777849)) (node (node (lf 3959676955) (lf 1144037463741677664) (lf 3959676955) (lf 3959676955)) (node (lf 69823216672799) (lf 139650191573046) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332555800657) (lf 1153014973027663892) (lf 53332555800657) (lf 53332555800657)) (lf 17248952513)) (node (node (lf 1035927981128999074) (lf 954863186225037366) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535120453641) (lf 8265069188806141919290) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974473) (lf 1153024870108856362) (lf 1974473) (lf 1974473)) (lf 3473729))) (node (node (node (lf 7305658333200028598407) (lf 878288798956634136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 132504104607917) (lf 8265060162915189489688) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085573325) (lf 140751649865788) (lf 123709085573325) (lf 123709085573325)) (lf 16175194289)) (node (node (lf 11879456905) (lf 14228414548) (lf 11879456905) (lf 11879456905)) (node (lf 94905178124557991190806554) (lf 113260972589096) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777753) (lf 1098981670956531724) (lf 1777753) (lf 1777753)) (lf 2072701)) (node (node (lf 10551960965571011592206) (lf 1134990678645768216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738222010417) (lf 138551351017536) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925349) (lf 1153022670682914852) (lf 1925349) (lf 1925349)) (lf 3195149)) (node (node (lf 92919941079177) (lf 954868683783176256) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027399305) (lf 8265096213702441074752) (lf 14027399305) (lf 14027399305)) (node (lf 16846250155) (lf 7231979457584931782704) (lf 16846250155) (lf 16846250155)) (lf 3490127)))) (node (node (node (node (lf 155659) (lf 3309933) (lf 155659) (lf 155659)) (node (lf 1053944578930204834) (lf 1144027564714475598) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100344827939109294114947140) (lf 9372026969911710318676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 1153025970560024632) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 110512261243017) (lf 918841536971112478) (lf 110512261243017) (lf 110512261243017)) (node (lf 1499191) (lf 927836091842150430) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906966672) (lf 6936714436824497684488) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16980549845)) (node (node (lf 1677910023) (lf 954865386523361338) (lf 1677910023) (lf 1677910023)) (node (lf 139101174472891) (lf 9298167911833444024360) (lf 139101174472891) (lf 139101174472891)) (node (lf 614427) (lf 8707610878401625505806) (lf 614427) (lf 614427)) (lf 14093884494345342271550)) (node (node (lf 12953264273) (lf 918826692624613416) (lf 12953264273) (lf 12953264273)) (node (lf 1613893) (lf 131955623329876) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 1153018272770555942) (lf 1941733) (lf 1941733)) (lf 3309861))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 4228259879) (lf 92369177608216) (lf 4228259879) (lf 4228259879)) (node (lf 100949364644900102929465414) (lf 1004393987374891044) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192090831) (lf 8781587031169715273788) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1207006482449645572) (lf 1008913530189774888) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7010591510958326464662) (lf 9371765731446508404766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098997070630109380) (lf 7231979435594699227144) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 17114783927)) (node (node (lf 10330573011789929414664) (lf 1135017070347386952) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956087) (lf 1008918478260535372) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820749) (lf 8707709957593427836942) (lf 6241820749) (lf 6241820749)) (lf 141304359002353)) (node (node (lf 125905692565637) (lf 13422952520) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 9371810780636921724982) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 1153051258119880742) (lf 16040911047) (lf 16040911047)) (lf 3522871))) (node (node (node (lf 1105927) (lf 1179715) (lf 1105927) (lf 1105927)) (node (lf 11142328842870677880846) (lf 138548666662936) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 1712209) (lf 1071972721602969648) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 1153051260938453072) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113810124955783) (lf 13087752250) (lf 113810124955783) (lf 113810124955783)) (node (lf 12953526441) (lf 8265069173412979130398) (lf 12953526441) (lf 12953526441)) (node (lf 2023641) (lf 855780690384781324) (lf 2023641) (lf 2023641)) (lf 8389615675)) (node (node (lf 1532059) (lf 756688309945958424) (lf 1532059) (lf 1532059)) (node (lf 140200686117047) (lf 113262180548666) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457348688) (lf 6936723459416915230756) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227907)) (node (node (lf 1384489) (lf 1144014370574942262) (lf 1384489) (lf 1384489)) (node (lf 12101424440460528091144) (lf 9298167921729048674362) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1080990369708572840) (lf 1153051258388316202) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 900827138058944536) (lf 40134926082057) (lf 40134926082057)) (node (lf 1080961228892078224) (lf 9298113859841822457880) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595529) (lf 950373883738456132) (lf 132505178595529) (lf 132505178595529)) (lf 16175177937)) (node (node (lf 936845489248256136) (lf 15033172035) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 138001528610987) (lf 138549740404776) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288969) (lf 936856480001851404) (lf 6510288969) (lf 6510288969)) (lf 14020088513050675347516)) (node (node (lf 86441664369572064459407374) (lf 10604380190) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047669808) (lf 123158724870216) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 1153024869706203172) (lf 1925351) (lf 1925351)) (lf 3326221)) (node (node (lf 12416524455) (lf 1144019868133081152) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 9371954901322555981888) (lf 5302231115) (lf 5302231115)) (node (lf 68726792478797) (lf 8707800048277673082928) (lf 68726792478797) (lf 68726792478797)) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 1135030261064368224) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114897932) (lf 950356287525617672) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368016167084) (lf 1153029269094957112) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7379454317793767399558) (lf 1080971123556745246) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 93696104730989123407757334) (lf 105563719991326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1745107) (lf 6936723444023752441864) (lf 1745107) (lf 1745107)) (lf 2023543)) (node (node (lf 10671562903) (lf 918841539252813888) (lf 10671562903) (lf 10671562903)) (node (lf 12953559213) (lf 12886310976) (lf 12953559213) (lf 12953559213)) (node (lf 2056415) (lf 6936768483318561112078) (lf 2056415) (lf 2056415)) (lf 141304358953199)) (node (node (lf 352291) (lf 1080956279210246184) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 138553498501216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 8781478932684030279718) (lf 16443613413) (lf 16443613413)) (lf 3162411))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 7449600049) (lf 11543969816) (lf 7449600049) (lf 7449600049)) (node (lf 100949364644899552838074382) (lf 1004407181514620964) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773485263) (lf 1153051259596275772) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 147339658502148) (lf 1409187) (lf 147339658502148) (lf 147339658502148)) (node (lf 9076653869361651826838) (lf 8264979101420431556638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729159) (lf 1153029265873731592) (lf 729159) (lf 729159)) (lf 2023609)) (node (node (lf 10268893333) (lf 1008918479804039244) (lf 10268893333) (lf 10268893333)) (node (lf 4228341815) (lf 105565330604086) (lf 4228341815) (lf 4228341815)) (node (lf 778319) (lf 1153025967741452302) (lf 778319) (lf 778319)) (lf 17249067233)) (node (node (lf 1026915284114751620) (lf 15033565280) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893181639) (lf 9371954895824997842998) (lf 13893181639) (lf 13893181639)) (node (lf 16175128745) (lf 7674638261661448142890) (lf 16175128745) (lf 16175128745)) (lf 3178813))) (node (node (node (lf 10134560903) (lf 105564056191040) (lf 10134560903) (lf 10134560903)) (node (lf 7583703081) (lf 8264979098121896673304) (lf 7583703081) (lf 7583703081)) (node (lf 53331750412361) (lf 140752455139384) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657386792661942320) (lf 1153055660864077932) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 927828394321764486) (lf 13422362659) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1531963) (lf 8855446048566051340318) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 882806686598234124) (lf 1728663) (lf 1728663)) (lf 16980599019)) (node (node (lf 12550627475) (lf 837753103238774808) (lf 12550627475) (lf 12550627475)) (node (lf 140200551833759) (lf 138550948364346) (lf 140200551833759) (lf 140200551833759)) (node (lf 17248821457) (lf 6789167521225479897124) (lf 17248821457) (lf 17248821457)) (lf 3350935)) (node (node (lf 31339370061863) (lf 927843787484020794) (lf 31339370061863) (lf 31339370061863)) (node (lf 110514274869385) (lf 8265060184905422045248) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960491) (lf 7010591507102250238000) (lf 7449960491) (lf 7449960491)) (lf 3408201))) (node (node (node (lf 9740205152083657170948) (lf 1008913529116033048) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11289668611578869858322) (lf 9372080980121890029592) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123709085556937) (lf 140752455336016) (lf 123709085556937) (lf 123709085556937)) (lf 9445818464107209818288)) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 8264979106917989695528) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368585) (lf 140753326931980) (lf 14564368585) (lf 14564368585)) (lf 141304224768237)) (node (node (lf 12819095695) (lf 900806796556959774) (lf 12819095695) (lf 12819095695)) (node (lf 12953575601) (lf 113263388508236) (lf 12953575601) (lf 12953575601)) (node (lf 1990891) (lf 1153051257985663012) (lf 1990891) (lf 1990891)) (lf 3424537)) (node (node (lf 12416524453) (lf 1008916277358231624) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 8855446073854818779212) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091627) (lf 8781713125362212110384) (lf 139104396091627) (lf 139104396091627)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3228021) (lf 1335431) (lf 1335431)) (node (lf 846773498580123812) (lf 1144052853481914492) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 130306155323589) (lf 116011630624780) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 1153051259327840312) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 11275624488) (lf 2885787659) (lf 2885787659)) (node (lf 105015777091735) (lf 116558836432926) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 7010555456314998652936) (lf 1744981) (lf 1744981)) (lf 8523800631)) (node (node (lf 12282159251) (lf 1008913531800387648) (lf 12282159251) (lf 12282159251)) (node (lf 1135012671898730668) (lf 14228488276) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1728667) (lf 9002803819577788989454) (lf 1728667) (lf 1728667)) (lf 140204578824383)) (node (node (lf 1400995) (lf 109962706681928) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 139654889193596) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 8781496947082539794470) (lf 16443547813) (lf 16443547813)) (lf 3522863))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 7449436199) (lf 102264782405656) (lf 7449436199) (lf 7449436199)) (node (lf 113813078204559) (lf 950362886608748582) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080995317913796814) (lf 1153029269497610302) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080497671) (lf 107214867365946) (lf 2080497671) (lf 2080497671)) (node (lf 35737953558553) (lf 7600923336363444011038) (lf 35737953558553) (lf 35737953558553)) (node (lf 679959) (lf 1153055654153191432) (lf 679959) (lf 679959)) (lf 2007257)) (node (node (lf 7969822186296669536392) (lf 1080980471888609364) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8523341883) (lf 116560447045686) (lf 8523341883) (lf 8523341883)) (node (lf 1827023) (lf 1153035863346249742) (lf 1827023) (lf 1827023)) (lf 17249050849)) (node (node (lf 100616656707719) (lf 837769595913191478) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893165191) (lf 8265042167208377647162) (lf 13893165191) (lf 13893165191)) (node (lf 1974501) (lf 7674674290458467172394) (lf 1974501) (lf 1974501)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 123158389719136) (lf 11208351879) (lf 11208351879)) (node (lf 106114751766697) (lf 8265006119719660945432) (lf 106114751766697) (lf 106114751766697)) (node (lf 62127843418185) (lf 1062972120223285308) (lf 62127843418185) (lf 62127843418185)) (lf 132507192107217)) (node (node (lf 114908697059465) (lf 13691543628) (lf 114908697059465) (lf 114908697059465)) (node (lf 67624059232299) (lf 100066832859176) (lf 67624059232299) (lf 67624059232299)) (node (lf 2023623) (lf 140749836845068) (lf 2023623) (lf 2023623)) (lf 17114816699)) (node (node (lf 12684845205) (lf 927825095786348568) (lf 12684845205) (lf 12684845205)) (node (lf 1144019321196298398) (lf 113262583201856) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 876647) (lf 1153018272636338212) (lf 876647) (lf 876647)) (lf 3227913)) (node (node (lf 26940786647049) (lf 1144016569598197818) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564270277) (lf 8265069192104676802624) (lf 14564270277) (lf 14564270277)) (node (lf 15906726059) (lf 7674692308155511570480) (lf 15906726059) (lf 15906726059)) (lf 3375437))) (node (node (node (lf 92919001325703) (lf 107213927727134) (lf 92919001325703) (lf 92919001325703)) (node (lf 92487031319406406267060242) (lf 7084306415907579953182) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 123709085556881) (lf 140753462091886) (lf 123709085556881) (lf 123709085556881)) (lf 16577880243)) (node (node (lf 46730922074117) (lf 17046986878) (lf 46730922074117) (lf 46730922074117)) (node (lf 1548349) (lf 9298023796645367906344) (lf 1548349) (lf 1548349)) (node (lf 1843417) (lf 6272631653468280750094) (lf 1843417) (lf 1843417)) (lf 1153060609606975676)) (node (node (lf 1581215) (lf 1080950781652107294) (lf 1581215) (lf 1581215)) (node (lf 17248559289) (lf 138552156323916) (lf 17248559289) (lf 17248559289)) (node (lf 8929278100447367282850) (lf 6936741474914936373286) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408159)) (node (node (lf 12416524425) (lf 927853683088670796) (lf 12416524425) (lf 12416524425)) (node (lf 1679437) (lf 9298113889528636407886) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1153055656837546032) (lf 130307900154029) (lf 130307900154029)) (lf 3473761))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 90117) (lf 90117)) (node (lf 129205167038635) (lf 954876380364570702) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162573) (lf 9298239990318203011150) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091565) (lf 8707709980683172020280) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 92919001391241) (lf 878304192522305566) (lf 92919001391241) (lf 92919001391241)) (node (lf 1089971177395601554) (lf 11544018974) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8855446076609906966728) (lf 140746615259144) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16980549875)) (node (node (lf 954846693886673028) (lf 878307492936286266) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 173731159212093) (lf 8265096200508301541416) (lf 173731159212093) (lf 173731159212093)) (node (lf 1007709) (lf 6494001589552452780046) (lf 1007709) (lf 1007709)) (lf 14093884496544902529118)) (node (node (lf 1581201) (lf 837761899331797032) (lf 1581201) (lf 1581201)) (node (lf 1614019) (lf 138552290541646) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 8707655927592038826022) (lf 7852564549) (lf 7852564549)) (lf 3178789))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 3288686631) (lf 8264852997332330070040) (lf 3288686631) (lf 3288686631)) (node (lf 129756332400836) (lf 950356287928270862) (lf 129756332400836) (lf 129756332400836)) (node (lf 69826438291535) (lf 8707746011679214305340) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13624500363) (lf 1008898681950502947) (lf 13624500363) (lf 13624500363)) (node (lf 105015642841239) (lf 6863008537417445982238) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307415701) (lf 7231970428395444469768) (lf 119311307415701) (lf 119311307415701)) (lf 17114783987)) (node (node (lf 1253401) (lf 927851487487967304) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 927841590339813430) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 8781478919489890746382) (lf 6510321749) (lf 6510321749)) (lf 9445881518900173848766)) (node (node (lf 1315106069256880132) (lf 12214992950) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7822338331541218279556) (lf 7822284278442500816950) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2023655) (lf 1153029267886997542) (lf 2023655) (lf 2023655)) (lf 3359031))) (node (node (node (lf 11074183301) (lf 107212988088350) (lf 11074183301) (lf 11074183301)) (node (lf 7449403407) (lf 116558433779736) (lf 7449403407) (lf 7449403407)) (node (lf 8781650092566125297806) (lf 950367285326413872) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946257) (lf 1153035866970128452) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113809185431687) (lf 12482723875) (lf 113809185431687) (lf 113809185431687)) (node (lf 101717107875993) (lf 7527172388865490616350) (lf 101717107875993) (lf 101717107875993)) (node (lf 103367511432038938879508502) (lf 855774093314916364) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1153056760913395896)) (node (node (lf 1302683) (lf 1135039060579942512) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 105565599039546) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 1153051256911921172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9482770506746634698944)) (node (node (lf 1035920284480454790) (lf 1008906381753581622) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535120437257) (lf 9298113878533520130106) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974441) (lf 1153025969620500522) (lf 1974441) (lf 1974441)) (lf 3506497))) (node (node (node (lf 1122313) (lf 10939990040) (lf 1122313) (lf 1122313)) (node (lf 132503030833297) (lf 8265069170114444247064) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595533) (lf 140750105600060) (lf 132505178595533) (lf 132505178595533)) (lf 141303419363537)) (node (node (lf 14026940553) (lf 14228676692) (lf 14026940553) (lf 14026940553)) (node (lf 105015911276715) (lf 116559507521576) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 140750105313292) (lf 6510288981) (lf 6510288981)) (lf 68727329366077)) (node (node (lf 10551960982613777399830) (lf 1143997877900525592) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806208975238779568176) (lf 139650862661696) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 7674692301558441803812) (lf 1990885) (lf 1990885)) (lf 3244301)) (node (node (lf 11342766245) (lf 1008911879311720512) (lf 11342766245) (lf 11342766245)) (node (lf 14564270217) (lf 9298113881832055013440) (lf 14564270217) (lf 14564270217)) (node (lf 15772246187) (lf 7674701315354766327856) (lf 15772246187) (lf 15772246187)) (lf 3539279)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053936882281627786) (lf 1080980468466057300) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344237589254090412032012) (lf 9298240000213807661152) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 7674728341350577111096) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6198790635083801870468) (lf 954870333990141982) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339772796967) (lf 1008900885134966814) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609906933904) (lf 8781388844198808289288) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16443547861)) (node (node (lf 3691192343) (lf 1008913531397734458) (lf 3691192343) (lf 3691192343)) (node (lf 12685107373) (lf 9371954888128416448552) (lf 12685107373) (lf 12685107373)) (node (lf 1007643) (lf 1153012773601722382) (lf 1007643) (lf 1007643)) (lf 115457101795695841518534718)) (node (node (lf 1008911880251703440) (lf 927833891879370792) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 46734412161093) (lf 138552693194836) (lf 46734412161093) (lf 46734412161093)) (node (lf 2007269) (lf 6936804525309719674918) (lf 2007269) (lf 2007269)) (lf 3326245))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 3288653839) (lf 7084306412609045069848) (lf 3288653839) (lf 3288653839)) (node (lf 100948774286038799349235726) (lf 950356289404665892) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735783) (lf 1153035866433257532) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1207006482449645572) (lf 1134999476013858856) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9076653869361651925158) (lf 7084387480700872769566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 972894631594852500) (lf 8707718961494147710984) (lf 972894631594852500) (lf 972894631594852500)) (lf 16577781943)) (node (node (lf 10330573028832560988180) (lf 1144024269602144328) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592287) (lf 1080976072298594380) (lf 4362592287) (lf 4362592287)) (node (lf 8389369941) (lf 8781496933888400261134) (lf 8389369941) (lf 8389369941)) (lf 141304359002337)) (node (node (lf 1026915284316102818) (lf 13691387980) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1630279) (lf 7527172402059630149686) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1153052357631524902) (lf 16040911015) (lf 16040911015)) (lf 3178809))) (node (node (node (lf 1006706695) (lf 1597584) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567661961230) (lf 139648178307096) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 44535523156041) (lf 140751649767472) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657386792662171728) (lf 1153052360450097232) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 711647915559436422) (lf 12885426211) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12953526425) (lf 9298086841542593069086) (lf 12953526425) (lf 12953526425)) (node (lf 1777815) (lf 936845484885409804) (lf 1777815) (lf 1777815)) (lf 8523833403)) (node (node (lf 10671579283) (lf 94568201715736) (lf 10671579283) (lf 10671579283)) (node (lf 105015911309471) (lf 116560715481146) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457315920) (lf 7010510435711887654948) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3252619)) (node (node (lf 26940786663461) (lf 864793392700719162) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101460473106039095304) (lf 9371954898024021098554) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7449976939) (lf 1153052357899960362) (lf 7449976939) (lf 7449976939)) (lf 3227973))) (node (node (node (lf 9740061028098481635332) (lf 918841536568459288) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1080969475564863632) (lf 8855446045267516456984) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 114912858284177) (lf 1062965523690389572) (lf 114912858284177) (lf 114912858284177)) (lf 16175177905)) (node (node (lf 3422773267) (lf 15033983072) (lf 3422773267) (lf 3422773267)) (node (lf 102816351084699) (lf 139649252048936) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288921) (lf 140750642249740) (lf 6510288921) (lf 6510288921)) (lf 14020088513050675216444)) (node (node (lf 10671579279) (lf 819742003264143390) (lf 10671579279) (lf 10671579279)) (node (lf 1441187618913452080) (lf 131954818023496) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990887) (lf 8707718976887310499876) (lf 1990887) (lf 1990887)) (lf 3162383)) (node (node (lf 11342766217) (lf 918844284810657864) (lf 11342766217) (lf 11342766217)) (node (lf 5167996939) (lf 8855355999663247949896) (lf 5167996939) (lf 5167996939)) (node (lf 68727060930637) (lf 8781587024572645507120) (lf 68727060930637) (lf 68727060930637)) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 1144037460319125600) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 1004399483054063624) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855504637150434525356) (lf 8707800052675719594040) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7379454317793767399556) (lf 1134996726899245086) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 105015777091763) (lf 109961766567966) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728707) (lf 7010510420318724866056) (lf 1728707) (lf 1728707)) (lf 8523800691)) (node (node (lf 10268893319) (lf 954868685058244672) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472877) (lf 13423181896) (lf 139101174472877) (lf 139101174472877)) (node (lf 1826971) (lf 7010555459613533536270) (lf 1826971) (lf 1826971)) (lf 141304358953151)) (node (node (lf 417827) (lf 1134999474738790440) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 139653010145376) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 1153022670817132582) (lf 15906676933) (lf 15906676933)) (lf 3244331))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 7449485327) (lf 927836091439497240) (lf 7449485327) (lf 7449485327)) (node (lf 131405666967755) (lf 950356289538883622) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773452495) (lf 1153052359107919932) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1171471) (lf 1409091) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 9297996769550045495326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974937) (lf 1153035862943596552) (lf 974937) (lf 974937)) (lf 2105589)) (node (node (lf 84122774184073) (lf 1080976073842098252) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576148511) (lf 109963377180726) (lf 34638576148511) (lf 34638576148511)) (node (lf 1040479) (lf 7674728318260832927758) (lf 1040479) (lf 1040479)) (lf 17249067201)) (node (node (lf 1368103) (lf 16107307120) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 7822284280641524072506) (lf 15503794375) (lf 15503794375)) (node (lf 1892553) (lf 1153018273038991402) (lf 1892553) (lf 1892553)) (lf 3244349))) (node (node (node (lf 11208302727) (lf 107215269789760) (lf 11208302727) (lf 11208302727)) (node (lf 7583834161) (lf 9371783742546483036184) (lf 7583834161) (lf 7583834161)) (node (lf 62127843434569) (lf 950373883201585212) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657386792527724592) (lf 1153055660998295662) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 927828394254614662) (lf 13423108168) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638710399027) (lf 9298167906335885885470) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827015) (lf 936849882931986444) (lf 1827015) (lf 1827015)) (lf 16980598971)) (node (node (lf 12550627467) (lf 864774701003046936) (lf 12550627467) (lf 12550627467)) (node (lf 864796144299327646) (lf 139650460008506) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1153045214564909264) (lf 7231889378995314442276) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3514795)) (node (node (lf 26940786663433) (lf 1008908580776837178) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399367) (lf 8855355995265201438784) (lf 14027399367) (lf 14027399367)) (node (lf 16040960235) (lf 7674674293757002055728) (lf 16040960235) (lf 16040960235)) (lf 3424585))) (node (node (node (lf 84122371432583) (lf 1080971123154092056) (lf 84122371432583) (lf 84122371432583)) (node (lf 11289920815357227327522) (lf 92369580261406) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132505178579145) (lf 140753327775852) (lf 132505178579145) (lf 132505178579145)) (lf 7852679219)) (node (node (lf 12013756563) (lf 16107724912) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150619963546) (lf 9371783751342576058408) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777877) (lf 140753461166092) (lf 1777877) (lf 1777877)) (lf 139105067180221)) (node (node (lf 8191210140077751713934) (lf 918821195066474526) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559295) (lf 116561923440716) (lf 17248559295) (lf 17248559295)) (node (lf 1925315) (lf 1153052357497307172) (lf 1925315) (lf 1925315)) (lf 3473689)) (node (node (lf 11342749833) (lf 1080973871396290632) (lf 11342749833) (lf 11342749833)) (node (lf 15772278987) (lf 9371954907919625748556) (lf 15772278987) (lf 15772278987)) (node (lf 132507057873069) (lf 1153051258790969392) (lf 132507057873069) (lf 132507057873069)) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486564) (lf 86871619387416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027697860) (lf 116012436029452) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826572574799) (lf 9003083065844430651448) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403045515) (lf 837761900606865448) (lf 10403045515) (lf 10403045515)) (node (lf 135802505339063) (lf 123155906297886) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 1153018270757289992) (lf 64327135043605) (lf 64327135043605)) (lf 2023667)) (node (node (lf 10671546503) (lf 1080971125838446656) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 15033794656) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 1153018271159943182) (lf 2056395) (lf 2056395)) (lf 140204310388927)) (node (node (lf 1466531) (lf 112161729937484) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 7084387493895012302902) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 1153024869840420902) (lf 15369543845) (lf 15369543845)) (lf 3309873))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 4228210703) (lf 105563317338136) (lf 4228210703) (lf 4228210703)) (node (lf 131405532717199) (lf 1004406082137194534) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788374734) (lf 8707800055974254477374) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 43432789794823) (lf 112163273670732) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339772715033) (lf 7822284265248361283614) (lf 31339772715033) (lf 31339772715033)) (node (lf 778263) (lf 792711602964119564) (lf 778263) (lf 778263)) (lf 2007225)) (node (node (lf 1269787) (lf 1135023667417153620) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 123157516910646) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 8781713106670514438158) (lf 2089183) (lf 2089183)) (lf 17249050817)) (node (node (lf 127005875314855) (lf 864791193677463606) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503777927) (lf 9371846811632964010042) (lf 15503777927) (lf 15503777927)) (node (lf 1876169) (lf 7674692304856976687146) (lf 1876169) (lf 1876169)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 131954482741360) (lf 13355835527) (lf 13355835527)) (node (lf 97318390276241) (lf 9298023787849274884120) (lf 97318390276241) (lf 97318390276241)) (node (lf 62128917192781) (lf 1071972722408276028) (lf 62128917192781) (lf 62128917192781)) (lf 132507192107185)) (node (node (lf 11879456911) (lf 13691805772) (lf 11879456911) (lf 11879456911)) (node (lf 34638576115755) (lf 102265856147496) (lf 34638576115755) (lf 34638576115755)) (node (lf 1630359) (lf 882808885621522444) (lf 1630359) (lf 1630359)) (lf 16846315707)) (node (node (lf 1548437) (lf 954846693550620696) (lf 1548437) (lf 1548437)) (node (lf 1581121) (lf 116561118134336) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 6936804524210208047140) (lf 942187) (lf 942187)) (lf 3293449)) (node (node (lf 31338833158153) (lf 900825488254632000) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502109321) (lf 8855365002464456196160) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846282987) (lf 8707709976285125509168) (lf 16846282987) (lf 16846282987)) (lf 3391821))) (node (node (node (lf 84122371432581) (lf 10940039198) (lf 84122371432581) (lf 84122371432581)) (node (lf 102816619585683) (lf 7822176178857304195102) (lf 102816619585683) (lf 102816619585683)) (node (lf 132505178579089) (lf 140753864646772) (lf 132505178579089) (lf 132505178579089)) (lf 16846315699)) (node (node (lf 1243039678052057092) (lf 17047249022) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 68723839311931) (lf 7527172394363048755240) (lf 68723839311931) (lf 68723839311931)) (node (lf 1777865) (lf 6789140487533087719438) (lf 1777865) (lf 1777865)) (lf 1153060609606910140)) (node (node (lf 1843359) (lf 1134993977180651550) (lf 1843359) (lf 1843359)) (node (lf 17248559281) (lf 139651667968076) (lf 17248559281) (lf 17248559281)) (node (lf 1876069) (lf 1153014974235623462) (lf 1876069) (lf 1876069)) (lf 3440927)) (node (node (lf 6789194545579406164104) (lf 1008918476381487180) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 42336231399437) (lf 9371900865823608832078) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091621) (lf 1153024870645727282) (lf 139104396091621) (lf 139104396091621)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (node (lf 129204227498123) (lf 1008919575893114958) (lf 129204227498123) (lf 129204227498123)) (node (lf 51132458639373) (lf 9372081009808703979598) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057627309) (lf 1153024871048380472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 110511187435657) (lf 878307491057238046) (lf 110511187435657) (lf 110511187435657)) (node (lf 1089973376418857106) (lf 900814494077878302) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8265082710607389065360) (lf 7231763262812585050120) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16443662549)) (node (node (lf 1237015) (lf 900827140340645946) (lf 1237015) (lf 1237015)) (node (lf 106115557187757) (lf 9298113868637915480104) (lf 106115557187757) (lf 106115557187757)) (node (lf 761883) (lf 6936723447322287325198) (lf 761883) (lf 761883)) (lf 14093884496544902398014)) (node (node (lf 1843345) (lf 864783497096069160) (lf 1843345) (lf 1843345)) (node (lf 1630403) (lf 139651802185806) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 8781442903887011250214) (lf 7852564517) (lf 7852564517)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 3288686607) (lf 9297870665461944008728) (lf 3288686607) (lf 3288686607)) (node (lf 1695823) (lf 950362884998135822) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 1153029269363392572) (lf 8523735119) (lf 8523735119))) (node (node (lf 909820593553129611) (lf 1008898686447255592) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 135802505322675) (lf 7084369466302363254814) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704738771093) (lf 8707709954294892953608) (lf 134704738771093) (lf 134704738771093)) (lf 16577880247)) (node (node (lf 31337759285257) (lf 954873085252239432) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592311) (lf 918844286689706056) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 7010609502809062080526) (lf 6510321741) (lf 6510321741)) (lf 9408965512754617893054)) (node (node (lf 95119098552453) (lf 12483428410) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412634141899923931268) (lf 8265006136212335362102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892551) (lf 8707800042780114944038) (lf 1892551) (lf 1892551)) (lf 3424567))) (node (node (node (lf 13221666949) (lf 1179683) (lf 13221666949) (lf 13221666949)) (node (lf 7449600015) (lf 123155503644696) (lf 7449600015) (lf 7449600015)) (node (lf 8781650092566125265038) (lf 936845485086998576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946225) (lf 1153051260133146692) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113810124972175) (lf 12483584058) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639145) (lf 8265060166213724373022) (lf 12416639145) (lf 12416639145)) (node (lf 1777875) (lf 792724797103849484) (lf 1777875) (lf 1777875)) (lf 2056315)) (node (node (lf 1269907) (lf 1144046259834699888) (lf 1269907) (lf 1269907)) (node (lf 106115691405495) (lf 109963645616186) (lf 106115691405495) (lf 106115691405495)) (node (lf 12986944728738600517712) (lf 1153052356423565332) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162371)) (node (node (lf 8486322021408760414342) (lf 1080963975791640630) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12101460473106039095364) (lf 9371900854828492554298) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16174882985) (lf 1153029268155433002) (lf 16174882985) (lf 16174882985)) (lf 3522881))) (node (node (node (lf 40133852209159) (lf 13087473688) (lf 40133852209159) (lf 40133852209159)) (node (lf 132503030800529) (lf 9298086838244058185752) (lf 132503030800529) (lf 132503030800529)) (node (lf 114912858316945) (lf 140752455172156) (lf 114912858316945) (lf 114912858316945)) (lf 141303419363505)) (node (node (lf 114910844559497) (lf 15033172003) (lf 114910844559497) (lf 114910844559497)) (node (lf 138001528610995) (lf 123156577386536) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385289) (lf 936853181466918924) (lf 5973385289) (lf 5973385289)) (lf 68727329235005)) (node (node (lf 10551960982613777399822) (lf 756691608480841758) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 112163608428616) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 8707709969688055742500) (lf 1876163) (lf 1876163)) (lf 3260685)) (node (node (lf 97318121824393) (lf 1080969473349779520) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 8855446067257749012544) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9224444023324234301610) (lf 7674728336952530599984) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375445)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 1053944578863022218) (lf 1144030863249358932) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827885064449117683724) (lf 9372026976508780085344) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127393965) (lf 8707746009480191049784) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7379454313395251101828) (lf 1008895937332641822) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 93694038668630720082395158) (lf 100066161770526) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8855446076609772716176) (lf 1153011673687425032) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 139104664461525)) (node (node (lf 2080563219) (lf 1080971125435793466) (lf 2080563219) (lf 2080563219)) (node (lf 139100906021037) (lf 12215222326) (lf 139100906021037) (lf 139100906021037)) (node (lf 104576584825608356753915930) (lf 6936741461720796839950) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358985967)) (node (node (lf 303139) (lf 954855489643642920) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 139652204838996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876165) (lf 7010591501604692099110) (lf 1876165) (lf 1876165)) (lf 3162407))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 7449485351) (lf 8264898033328603856920) (lf 7449485351) (lf 7449485351)) (node (lf 100949364644900102929465358) (lf 1004399484933111844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192058063) (lf 8781713131959281877052) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 147339658502154) (lf 1144021519011135528) (lf 147339658502154) (lf 147339658502154)) (node (lf 9076653869361651925142) (lf 7527109338470707314718) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098997070630109332) (lf 1153025967338799112) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 17249001717)) (node (node (lf 10330573028832560988168) (lf 927853686511222860) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8523358271) (lf 1080987067414872160) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 1153024868229808142) (lf 8389369933) (lf 8389369933)) (lf 141304359002305)) (node (node (lf 8412490009117514285188) (lf 13825605710) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302198343) (lf 7600977392753112088630) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 1153055656166457382) (lf 15503777959) (lf 15503777959)) (lf 3359035))) (node (node (node (lf 2617319431) (lf 107214598701110) (lf 2617319431) (lf 2617319431)) (node (lf 1450033) (lf 9297978751853001097240) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 140752455073840) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657386792662171696) (lf 1153055658985029712) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 927820697673220230) (lf 12886237248) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12416524441) (lf 8265096195010743402526) (lf 12416524441) (lf 12416524441)) (node (lf 1728711) (lf 1071953475719790604) (lf 1728711) (lf 1728711)) (lf 17114833147)) (node (node (lf 10671579275) (lf 10201727000) (lf 10671579275) (lf 10671579275)) (node (lf 140200551866551) (lf 123157785346106) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101272273) (lf 8781397866791225835556) (lf 15101272273) (lf 15101272273)) (lf 3285391)) (node (node (lf 31338833174565) (lf 900822189719748666) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101460473106039078920) (lf 7527172407557188288576) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7315742795) (lf 1153055656434892842) (lf 7315742795) (lf 7315742795)) (lf 3260741))) (node (node (node (lf 9740205152082650513412) (lf 954870333587488792) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1080969475564830864) (lf 9298167903037351002136) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 132506252353743) (lf 140751649931332) (lf 132506252353743) (lf 132506252353743)) (lf 17248952497)) (node (node (lf 10134659219) (lf 16107044899) (lf 10134659219) (lf 10134659219)) (node (lf 7010609527555859234970) (lf 9371765736944066543656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973286937) (lf 1062963868517138444) (lf 5973286937) (lf 5973286937)) (lf 14020088513050138345532)) (node (node (lf 10671546511) (lf 837756401773658142) (lf 10671546511) (lf 10671546511)) (node (lf 106115691389105) (lf 138551887888456) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892547) (lf 1153025969217847332) (lf 1892547) (lf 1892547)) (lf 3178773)) (node (node (lf 11879653541) (lf 927851484065415240) (lf 11879653541) (lf 11879653541)) (node (lf 13893214411) (lf 9371864833728054919240) (lf 13893214411) (lf 13893214411)) (node (lf 68726792429645) (lf 9002947953457562779696) (lf 68726792429645) (lf 68726792429645)) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 1135039057157390448) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 1004407179635572744) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368015970476) (lf 8781587028970692018232) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1138699) (lf 1135014319085289502) (lf 1138699) (lf 1138699)) (node (lf 101717107957911) (lf 112160789856286) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990867) (lf 8781397851398063046664) (lf 1990867) (lf 1990867)) (lf 7986896951)) (node (node (lf 12282175639) (lf 954870336271843392) (lf 12282175639) (lf 12282175639)) (node (lf 16980123837) (lf 13691617356) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 7231916388498450808846) (lf 1728715) (lf 1728715)) (lf 141304358887615)) (node (node (lf 1351843) (lf 1144006673993547816) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 138554572243056) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 7674692302657953431590) (lf 15906676901) (lf 15906676901)) (lf 3359023))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 4228210727) (lf 1008900884732313624) (lf 4228210727) (lf 4228210727)) (node (lf 114912858300559) (lf 1004399485067329574) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762366017742) (lf 1153055657642852412) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080497675) (lf 1597612) (lf 2080497675) (lf 2080497675)) (node (lf 1515577) (lf 9371783745845017919518) (lf 1515577) (lf 1515577)) (node (lf 729111) (lf 1153051256106614792) (lf 729111) (lf 729111)) (lf 17248985305)) (node (node (lf 14563877013) (lf 1144026468625399884) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705591) (lf 112162400469046) (lf 69823216705591) (lf 69823216705591)) (node (lf 778271) (lf 9002893891570336563214) (lf 778271) (lf 778271)) (lf 141304358904033)) (node (node (lf 3691323431) (lf 16912613500) (lf 3691323431) (lf 3691323431)) (node (lf 13490512007) (lf 8265006138411358617658) (lf 13490512007) (lf 13490512007)) (node (lf 1892521) (lf 1153019372550635562) (lf 1892521) (lf 1892521)) (lf 3277117))) (node (node (node (lf 13355786375) (lf 116559172468820) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446953) (lf 7527136356769936703512) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192783) (lf 1004417078730031164) (lf 62128917192783) (lf 62128917192783)) (lf 16175194349)) (node (node (lf 9731956873) (lf 13423370312) (lf 9731956873) (lf 9731956873)) (node (lf 34638710399019) (lf 9371954882630858309662) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023647) (lf 1062950674377408524) (lf 2023647) (lf 2023647)) (lf 17114816755)) (node (node (lf 1269909) (lf 900803498022076440) (lf 1269909) (lf 1269909)) (node (lf 1144019871287689374) (lf 109964048269376) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 843877) (lf 7010555471708161441828) (lf 843877) (lf 843877)) (lf 3547567)) (node (node (lf 31338833174537) (lf 1080966174814896186) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512009) (lf 9298077853035035983936) (lf 13490512009) (lf 13490512009)) (node (lf 16846266603) (lf 1153022671488221232) (lf 16846266603) (lf 16846266603)) (lf 3457353))) (node (node (node (lf 92918464454791) (lf 1135014318682636312) (lf 92918464454791) (lf 92918464454791)) (node (lf 11289920813158002606098) (lf 6715371534432717832222) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912724066449) (lf 140753327874156) (lf 114912724066449) (lf 114912724066449)) (lf 16443662515)) (node (node (lf 1220629) (lf 16912769148) (lf 1220629) (lf 1220629)) (node (lf 9224218816401005428890) (lf 7527136365566029725736) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368537) (lf 140753863868428) (lf 14564368537) (lf 14564368537)) (lf 141304224719085)) (node (node (lf 1302681) (lf 927828394321231902) (lf 1302681) (lf 1302681)) (node (lf 17248559293) (lf 123158993305676) (lf 17248559293) (lf 17248559293)) (node (lf 1925283) (lf 1153055656032239652) (lf 1925283) (lf 1925283)) (lf 3522841)) (node (node (lf 12416589993) (lf 1135017066924834888) (lf 12416589993) (lf 12416589993)) (node (lf 13893197963) (lf 9372081008709192351820) (lf 13893197963) (lf 13893197963)) (node (lf 139104127639757) (lf 9003083061446384140336) (lf 139104127639757) (lf 139104127639757)) (lf 3408225)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 1062952877965025450) (lf 7084261376612771282968) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 114362968260804) (lf 129756532932620) (lf 114362968260804) (lf 114362968260804)) (node (lf 8523751535) (lf 8707718990081450033212) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476787339) (lf 878304193193394216) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 131951999451166) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 6936804508817045258248) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2089207)) (node (node (lf 12282224791) (lf 1144021520621748288) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244535) (lf 16107536496) (lf 35738356244535) (lf 35738356244535)) (node (lf 1663131) (lf 7010564466812788293646) (lf 1663131) (lf 1663131)) (lf 9445881521099734106334)) (node (node (lf 1315073083908046852) (lf 113261241565262) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 125908377247941) (lf 7822257256844736544822) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 7231979452087373643814) (lf 1892455) (lf 1892455)) (lf 3162419))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 7449436175) (lf 109961363914776) (lf 7449436175) (lf 7449436175)) (node (lf 131405532684431) (lf 950360688256548912) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788341966) (lf 1153035866567475262) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 5301854223) (lf 131952938975299) (lf 5301854223) (lf 5301854223)) (node (lf 35737953443865) (lf 8265006123018195828766) (lf 35737953443865) (lf 35737953443865)) (node (lf 974919) (lf 882783596853706764) (lf 974919) (lf 974919)) (lf 2105561)) (node (node (lf 2080595987) (lf 1144030866671910996) (lf 2080595987) (lf 2080595987)) (node (lf 4228309023) (lf 131953610063926) (lf 4228309023) (lf 4228309023)) (node (lf 1826975) (lf 1153051256509267982) (lf 1826975) (lf 1826975)) (lf 141304224686273)) (node (node (lf 127005875298439) (lf 900819990696493110) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486430125394151096454) (lf 8265060181606887161914) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876137) (lf 8707709972986590625834) (lf 1876137) (lf 1876137)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 138551552508028) (lf 11208417415) (lf 11208417415)) (node (lf 132503030833321) (lf 9371810764144247308312) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192777) (lf 1071979319478042684) (lf 62128917192777) (lf 62128917192777)) (lf 17248952559)) (node (node (lf 14026940559) (lf 13825761358) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124558541550665754) (lf 105564391079976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023575) (lf 936852081955274764) (lf 2023575) (lf 2023575)) (lf 16846250171)) (node (node (lf 12617728148) (lf 1008889889079164952) (lf 12617728148) (lf 12617728148)) (node (lf 35738356260921) (lf 123158187999296) (lf 35738356260921) (lf 35738356260921)) (node (lf 106994141370981130044981282) (lf 7010591500505180471332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326217)) (node (node (lf 31339370061833) (lf 918839886764146752) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490495625) (lf 9298086860234290741312) (lf 13490495625) (lf 13490495625)) (node (lf 16040943819) (lf 8781496952580097933360) (lf 16040943819) (lf 16040943819)) (lf 3359055))) (node (node (node (lf 92918464454789) (lf 13087522846) (lf 92918464454789) (lf 92918464454789)) (node (lf 133603213631667) (lf 8264898036627138740254) (lf 133603213631667) (lf 133603213631667)) (node (lf 132506252353737) (lf 140753864745076) (lf 132506252353737) (lf 132506252353737)) (lf 9224480056519836713138)) (node (node (lf 14295408787) (lf 878307492667850806) (lf 14295408787) (lf 14295408787)) (node (lf 173727132655674) (lf 8855337967672552390696) (lf 173727132655674) (lf 173727132655674)) (node (lf 14564270233) (lf 6936714440123032567822) (lf 14564270233) (lf 14564270233)) (lf 1139548161054703804)) (node (node (lf 1253521) (lf 1144001176435408926) (lf 1253521) (lf 1253521)) (node (lf 9445602264933595545776) (lf 116562057658446) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852630117) (lf 6936768496512700645414) (lf 7852630117) (lf 7852630117)) (lf 3473695)) (node (node (lf 1400875) (lf 1080976070419546188) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 8855446074954330406990) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057823949) (lf 1153025970157371442) (lf 132507057823949) (lf 132507057823949)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 837764100167843978) (lf 1080977169931173966) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 59928551661581) (lf 9298167936022699835476) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 8707718987882426777656) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 110512261177481) (lf 900827138461597726) (lf 110512261177481) (lf 110512261177481)) (node (lf 8929061901273685835922) (lf 918828892587393054) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8855378520966094717072) (lf 8781289765007005958152) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16980549861)) (node (node (lf 2080579607) (lf 918841538850160698) (lf 2080579607) (lf 2080579607)) (node (lf 12953559227) (lf 8855446054063609479208) (lf 12953559227) (lf 12953559227)) (node (lf 1007691) (lf 7010510423617259749390) (lf 1007691) (lf 1007691)) (lf 14093884496544365527102)) (node (node (lf 1843393) (lf 900812294115098664) (lf 1843393) (lf 1843393)) (node (lf 1663171) (lf 123159530176596) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 9002803832771928522790) (lf 6778560549) (lf 6778560549)) (lf 3227941))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449485355) (lf 9371657641756916432920) (lf 7449485355) (lf 7449485355)) (node (lf 61028331806735) (lf 1004406080526581774) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735787) (lf 8707800054874742849596) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 147335430619140) (lf 1008898681950724136) (lf 147335430619140) (lf 147335430619140)) (node (lf 105015642742935) (lf 8264961087021922041886) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 1153024867827154952) (lf 134704470204565) (lf 134704470204565)) (lf 17114783975)) (node (node (lf 10330428896601853558792) (lf 1008916280780783688) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356211743) (lf 1080973873275338824) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389402717) (lf 7231970431693979353102) (lf 8389402717) (lf 8389402717)) (lf 17249067261)) (node (node (lf 125905692598437) (lf 12886081600) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 9298023804341949300790) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892519) (lf 8781713119864653971494) (lf 1892519) (lf 1892519)) (lf 3506487))) (node (node (node (lf 13221798021) (lf 1335440) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567661961254) (lf 131951596797976) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 8781650092016033906830) (lf 950373882396278832) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856716849) (lf 1153052359644790852) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 113810124955787) (lf 12482797626) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416639129) (lf 9298077834343338311710) (lf 12416639129) (lf 12416639129)) (node (lf 1777863) (lf 140748628738060) (lf 1777863) (lf 1777863)) (lf 8523849851)) (node (node (lf 1269899) (lf 711652313672171544) (lf 1269899) (lf 1269899)) (node (lf 140200686117051) (lf 112162668904506) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457348696) (lf 6272640672762163413028) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195139)) (node (node (lf 1035927981061849222) (lf 1135007171320184886) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 8855446063959214129210) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1646761) (lf 1153035865225297962) (lf 1646761) (lf 1646761)) (lf 3547567))) (node (node (node (lf 40133852209157) (lf 878307490654584856) (lf 40133852209157) (lf 40133852209157)) (node (lf 864788446778294416) (lf 8265096191712208519192) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085573321) (lf 140752455188542) (lf 123709085573321) (lf 123709085573321)) (lf 132507191877809)) (node (node (lf 14027202705) (lf 15033720928) (lf 14027202705) (lf 14027202705)) (node (lf 105015911211163) (lf 131952670539816) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385241) (lf 140750239547404) (lf 5973385241) (lf 5973385241)) (lf 14020088513050675347548)) (node (node (lf 10551960982613777367054) (lf 94568604368926) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047702576) (lf 113263120072776) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876131) (lf 9002857874867945439268) (lf 1876131) (lf 1876131)) (lf 3293453)) (node (node (lf 11879653543) (lf 1135012668878323776) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 9298167925027583557696) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1153029268558086192) (lf 1941613) (lf 1941613)) (lf 3391829)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 1080987065535823968) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939107644646129676) (lf 9372081028500401651824) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368016167116) (lf 8781532985775163473976) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7379454317793297612932) (lf 1008913529518686238) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 93696104730989123407855654) (lf 102265185058846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 696403) (lf 6272640657369000624136) (lf 696403) (lf 696403)) (lf 1135041812513980628)) (node (node (lf 3691241495) (lf 900827140743299136) (lf 3691241495) (lf 3691241495)) (node (lf 16980091067) (lf 12483657786) (lf 16980091067) (lf 16980091067)) (node (lf 1827019) (lf 7010528438015769264142) (lf 1827019) (lf 1827019)) (lf 141304358985919)) (node (node (lf 319523) (lf 1008898685172187176) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 131956428636256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876133) (lf 7674674288259443916838) (lf 1876133) (lf 1876133)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 4228259855) (lf 9297915701458217795608) (lf 4228259855) (lf 4228259855)) (node (lf 100949364644900102929432590) (lf 1004403882979688484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735759) (lf 9003074060844199149628) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1207006482449645572) (lf 1409059) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9076626847213796245654) (lf 7822257243650597011486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098995421161226388) (lf 7674728314962298044424) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2023669)) (node (node (lf 10330573028832560971784) (lf 954875284275494988) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823350956063) (lf 102266795671606) (lf 69823350956063) (lf 69823350956063)) (node (lf 794719) (lf 8781505941087655018510) (lf 794719) (lf 794719)) (lf 17249067249)) (node (node (lf 1026913085091496068) (lf 14228258900) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4899528711) (lf 8265060179407863906358) (lf 4899528711) (lf 4899528711)) (node (lf 1974503) (lf 6936768498711723900970) (lf 1974503) (lf 1974503)) (lf 3391803))) (node (node (node (lf 9597689991) (lf 107214867136570) (lf 9597689991) (lf 9597689991)) (node (lf 4362477609) (lf 7084387477402337886232) (lf 4362477609) (lf 4362477609)) (node (lf 62127843434573) (lf 1004407182856798264) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 1153052362329145452) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 927828394321764490) (lf 13087801408) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 864792845495894168) (lf 9298113863140357341214) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023635) (lf 140749299908620) (lf 2023635) (lf 2023635)) (lf 16980599027)) (node (node (lf 12550660251) (lf 819738704729260056) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866527) (lf 131953878499386) (lf 140200551866527) (lf 140200551866527)) (node (lf 17248821465) (lf 1153012775078117412) (lf 17248821465) (lf 17248821465)) (lf 3293443)) (node (node (lf 22542605918217) (lf 918836588229263418) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 7822320312737077985344) (lf 13490512069) (lf 13490512069)) (node (lf 7315742763) (lf 1153019372953288752) (lf 7315742763) (lf 7315742763)) (lf 3342661))) (node (node (node (lf 9740205152083657170950) (lf 1008895936929988632) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1466419) (lf 9371954879332323426328) (lf 1466419) (lf 1466419)) (node (lf 132505178595473) (lf 1062965524495695952) (lf 132505178595473) (lf 132505178595473)) (lf 16174948529)) (node (node (lf 12013707411) (lf 16107462768) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 7084387486198430908456) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272277) (lf 140751447654412) (lf 15101272277) (lf 15101272277)) (lf 14020088509751603462204)) (node (node (lf 12819095703) (lf 864777999537930270) (lf 12819095703) (lf 12819095703)) (node (lf 12953575609) (lf 139651399532616) (lf 12953575609) (lf 12953575609)) (node (lf 1892515) (lf 1153035864822644772) (lf 1892515) (lf 1892515)) (lf 3375385)) (node (node (lf 101716168319113) (lf 954873081829687368) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772262603) (lf 7822347338732888768584) (lf 15772262603) (lf 15772262603)) (node (lf 13429734148749317144652) (lf 1153035865627951152) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (node (lf 130304812916909) (lf 1144046256412147824) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886871749) (lf 116010288283660) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007367613317292) (lf 1153035866164822072) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1006739467) (lf 1144021518340046878) (lf 1006739467) (lf 1006739467)) (node (lf 105015777091751) (lf 113260301500446) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 1153012773199069192) (lf 1728659) (lf 1728659)) (lf 8523800679)) (node (node (lf 10671546515) (lf 1008911880586788928) (lf 10671546515) (lf 10671546515)) (node (lf 16980091053) (lf 13825835086) (lf 16980091053) (lf 16980091053)) (node (lf 2056403) (lf 8707655914397899292686) (lf 2056403) (lf 2056403)) (lf 140204578889919)) (node (node (lf 1368227) (lf 1409168) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 139654083887216) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 8707709970787567370278) (lf 16443547845) (lf 16443547845)) (lf 3506479))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 2886000655) (lf 100065759117336) (lf 2886000655) (lf 2886000655)) (node (lf 131405666967695) (lf 1004403883113906214) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788374758) (lf 7674728344649111994430) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 43432789794827) (lf 102266125443130) (lf 43432789794827) (lf 43432789794827)) (node (lf 35737953558569) (lf 7527136360068471586846) (lf 35737953558569) (lf 35737953558569)) (node (lf 974931) (lf 1153052355618258952) (lf 974931) (lf 974931)) (lf 17248985273)) (node (node (lf 119309428007061) (lf 1008922877850550356) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228341791) (lf 113261912113206) (lf 4228341791) (lf 4228341791)) (node (lf 1843423) (lf 1153029266276384782) (lf 1843423) (lf 1843423)) (lf 17249050865)) (node (node (lf 88859811120682653817520134) (lf 17046831230) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843527) (lf 9371810782835944980538) (lf 15503843527) (lf 15503843527)) (node (lf 15503794345) (lf 7231952432688632627242) (lf 15503794345) (lf 15503794345)) (lf 3309885))) (node (node (node (lf 10134610055) (lf 123156242235488) (lf 10134610055) (lf 10134610055)) (node (lf 1369155863667154984) (lf 7822284261949826400280) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 53331750395977) (lf 1062965523153518652) (lf 53331750395977) (lf 53331750395977)) (lf 141303419363565)) (node (node (lf 97316511015049) (lf 13690830883) (lf 97316511015049) (lf 97316511015049)) (node (lf 33539064487979) (lf 11544100904) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826967) (lf 1071957873766367244) (lf 1826967) (lf 1826967)) (lf 17114816747)) (node (node (lf 1548443) (lf 918817896531591192) (lf 1548443) (lf 1548443)) (node (lf 1144019871287656606) (lf 112163071557696) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 942181) (lf 7674638258362913259556) (lf 942181) (lf 942181)) (lf 3211529)) (node (node (lf 31339370061861) (lf 1135009370343440442) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027399365) (lf 7822347334334842257472) (lf 14027399365) (lf 14027399365)) (node (lf 15906726091) (lf 7010609521500759752752) (lf 15906726091) (lf 15906726091)) (lf 3490121))) (node (node (node (lf 110510650499207) (lf 1144021517937393688) (lf 110510650499207) (lf 110510650499207)) (node (lf 11289920815357025861650) (lf 6862945487022662680606) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132506252353741) (lf 140753461993582) (lf 132506252353741) (lf 132506252353741)) (lf 16846348531)) (node (node (lf 46730922074131) (lf 16913031292) (lf 46730922074131) (lf 46730922074131)) (node (lf 9224227823600260169882) (lf 8265006128515753967656) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272265) (lf 6125057700878335901710) (lf 15101272265) (lf 15101272265)) (lf 1153060609606975724)) (node (node (lf 1302673) (lf 1008893187614048286) (lf 1302673) (lf 1302673)) (node (lf 12953526449) (lf 131955086458956) (lf 12953526449) (lf 12953526449)) (node (lf 1990851) (lf 6494019617145101828134) (lf 1990851) (lf 1990851)) (lf 3359007)) (node (node (lf 11879653513) (lf 1144024266179592264) (lf 11879653513) (lf 11879653513)) (node (lf 8634004080183119200394) (lf 8855392031758801862734) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127639725) (lf 1153052358302613552) (lf 139104127639725) (lf 139104127639725)) (lf 3440993)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674276) (lf 7526983234382605828120) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 129756332400842) (lf 17181597708) (lf 129756332400842) (lf 129756332400842)) (node (lf 7584211023) (lf 1153025970828460092) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 864783498371137576) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 138549069316126) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 8781478916191355863048) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2023655)) (node (node (lf 12282159239) (lf 918844286085726280) (lf 12282159239) (lf 12282159239)) (node (lf 4362592315) (lf 16912842876) (lf 4362592315) (lf 4362592315)) (node (lf 2056347) (lf 7010591488410552565774) (lf 2056347) (lf 2056347)) (lf 9445881521099733975230)) (node (node (lf 1315106069458231330) (lf 131952939237488) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 117111747289221) (lf 9371783759039157452854) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 8707718977986822127654) (lf 7449927719) (lf 7449927719)) (lf 3227955))) (node (node (node (lf 11074084997) (lf 89620399390744) (lf 11074084997) (lf 11074084997)) (node (lf 4228177935) (lf 112160387203096) (lf 4228177935) (lf 4228177935)) (node (lf 8781650092566125297862) (lf 1004403883784994864) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712696983758) (lf 1153051259730493502) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9961593097067773902854) (lf 12215148598) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1405154423445192728) (lf 9298023791147809767454) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 581655) (lf 846758097832804364) (lf 581655) (lf 581655)) (lf 2105529)) (node (node (lf 2080595979) (lf 1135030264486920288) (lf 2080595979) (lf 2080595979)) (node (lf 8523341879) (lf 138550679928886) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 1153052356020912142) (lf 1843297) (lf 1843297)) (lf 17248952545)) (node (node (lf 819747502366670982) (lf 927841588460765238) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1646665) (lf 9371864826031473524794) (lf 1646665) (lf 1646665)) (node (lf 15369576617) (lf 8781496949281563050026) (lf 15369576617) (lf 15369576617)) (lf 3440961))) (node (node (node (lf 13356032135) (lf 139651064135806) (lf 13356032135) (lf 13356032135)) (node (lf 106114751766673) (lf 7527172385566955733016) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858317001) (lf 140750105501756) (lf 114912858317001) (lf 114912858317001)) (lf 16175194321)) (node (node (lf 114910844559503) (lf 13826023502) (lf 114910844559503) (lf 114910844559503)) (node (lf 94905178124558541550600218) (lf 112161460944936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002143725928598) (lf 1062952873400696844) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 9372081034555501134010)) (node (node (lf 1302559) (lf 1080947483117223960) (lf 1302559) (lf 1302559)) (node (lf 35738356228145) (lf 131954281152576) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892581) (lf 8781478931584518651940) (lf 1892581) (lf 1892581)) (lf 3178765)) (node (node (lf 97318121824421) (lf 927847086018904128) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564335817) (lf 9371873836529263165504) (lf 14564335817) (lf 14564335817)) (node (lf 16040943787) (lf 1153024870511509552) (lf 16040943787) (lf 16040943787)) (lf 3457359))) (node (node (node (lf 110510650499205) (lf 819744752982736926) (lf 110510650499205) (lf 110510650499205)) (node (lf 133603213598867) (lf 9297915704756752678942) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178546321) (lf 882780298318807048) (lf 132505178546321) (lf 132505178546321)) (lf 2007157)) (node (node (lf 14295441557) (lf 918841538581725238) (lf 14295441557) (lf 14295441557)) (node (lf 1423205656265465914) (lf 8265060171711282511912) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1777817) (lf 7231862345302922264590) (lf 1777817) (lf 1777817)) (lf 1153060609204256956)) (node (node (lf 1581209) (lf 11275468840) (lf 1581209) (lf 1581209)) (node (lf 565315) (lf 123159127523406) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 7010555472807673069606) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 10994736881380117200906) (lf 1135019265948090444) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928820162629) (lf 9298167932724164952142) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823917) (lf 1153051258925187122) (lf 132507057823917) (lf 132507057823917)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p27801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaa615484dd0555181e30381629efb1aa429d872d1ef93e3617d83649dfb0d3477e4f8b82c63c341b44f89886e033a03dcf0b06cd01ce03d8073004d3a6e2488e9a8f5f20a43d74f87891e0e2c24e47a390661e8a7aac6a30d4e15e23bbc3270eee3d527c2cf3906d13cde18782f09e4b142c794447d8a6e11f427b85528eef1ddc17d8f248f8b1f1c3e247fb8ff60bec79b4f8390721f7e40987de9f0318047bfc47b083d3df6366871e9ef71c1479985469e8714cc1a18f428a8713a422e85429ef312542904f778b4e17227bac4970922040a7b9c46f08893dc635086c29edf1b1c794447788ee154a7b6c5b90af217c436886f69e971eec3e188330ffa1ddc3fd8f4b02c53c9e79381070ffe058c3c0c7c70f011e9640f87a49ed704ac7b4c7f70ee3207c3b84f678d3e1a6c2bc4f1b90663c6a7b2c6d3061e1be279bcf3706c93d8e3dd87c310661ff43bb87fb02c614142a34f0b9e1620c279fc52f028215143f98833020e0cdc79f4f419e821dda7b0c6d70daa15e27afc4950daa19f23bfc77f1e6e0d9a7aec23d1bb93d6e24884ac9eb30e4c2544f5788ca0fb420e4f55821e1f9a7a9c5270a5e1eec3f9882506ce152432486ec9ea312442544f4f8ffa1fea731ce6302553d3608387e681270ed426f4091812200340494f158b723c52769c5a10b123b4a7a5c4b50a8d3d2612983689e8f1b2417d86ea9e8b189c31585789e8718743834f3d8a663cf27a0c8330fe53c6e2998f1a9e7f1ddc0b14f3d8a8e1fcc4198f1b8eee20c478d48278a66209a3d4c7c70f513cee72d83651e731fec79bc7fd0f853cd63638e5b1e523cce3f98f31906620c2797c6010df53cb6299869906521c12795c7f31cb53ca6299869906821c12793c4eb0a8d3c9641987bb06c93c761978535104f149c7838f1d104e12cc41487f50a8d3c8e3f086ea9e4320a441347e78a6a0c840a081628fa31f9c41487d09e3f123c27184a11cf2396a78ec5330d8e3c1c3828827105220d278dc16309821c1278cc6d90d3a14ec39983470e3d3c5e2d0871c8fc31f844134f158d3a14ec2d785790dae189c38e4f1389221a2c73f85789e231a0c34385789e1f1ff43bf4f0d8eee3c2e41987ba9e13045435482ac9e0f1b1c3754f0589e61b0a0d0c03b03413c0e27884aa9e030e4c2554e6d87ea39b277fc5df0c6d3bf636c8ed18d521c7a2d6c1970b5a3b42777c1971dfa0a7c26f85ad1ddd3bf60cb81c11d9f1a7c76740f38ae215d4079828483471e743c14005831a09c400281a29d97169c7654efb8142148277cc4fb09bd3bde2ec82089017066c4054ef58ba6087a779c5a703ce3ae2406c05709bd153626384c90a991ed640687b49de3168431b4eef80be070a776c09d04150e461bf840707211d9e3f88767014d3bae0cd867505051e363c687829dd306340d147878f0e20743d983009dcf0cec5484ee58b4615e21b6c36d04d93b8e1da8026871f0dfc24d838e9dc3066c2b48571038e005c1434edf8336005400e81c70ad60a1a0cfc18d0b0a067a76ec097014d3b6e320860e9db313c426f4ed78b16172276ac3cf0b913b4e32a85c89da3017c0e24ecf8b5a137a740c0451d013b360a98151004d3b2e02c81c68ec3208c3b04ec98ae218da3a2c74500153aee2d0865d1d751d1e3a3800a9d8f1b8c18048198bc21482403c819103a201a762c37f0b06126c1c84ec3882e14823cec8210f391dd609687558eaa1dd2760c51b083d1f363e6879c835f06542c781ae9d7f165475ec195035d0ea61c183a89d771c5431b481b8b4217223e6c8210f611d363e6874d10361a0275cc05903853ade4d5818316ad06ae0ca81aa901703bc74b47518ea2202a3c6c8210f1920160ca80470b3606ba3c7c8050bdd1d2e3a5878e9d6b10ec2904eb38c1e3ac62ea85d70a4106f62bc8027037a15e401386ab1d5f047c1584ead8bb2082a755c14905e11eae3ce88210f553aa61c180470b360e92753c383008e166c1d34ea5832a163c0d5479190421e42751c3f1083d3a8673d815c9d3f202474ec7f10ecd3a6e27884ac9d331d8c3e5c81d0f953a5e33a82849d2b02640574e93903a1e1a30bc5df0415185630a85610c2d03464198776819f033c00a80d09d1f3a4c74784590896281a749ce8f13e6113c4f64e91833605140a482849d1f27e44fe845313d53a360a38e8b814614822a7c09d0bb208322a6c5370a9e153438e851b087d1f5640987d49d1314dc24884ef09bd39be29c8e6e879f0f641e784de9d0f177c31c4e858bc2082a741c2f5029b1b7436d85788297052c0b9814d004d3a061c184a70b2e0ea20d8c1950b3606c273fc5dd0bb6148273ec4fd027139ee0a28147004d39e63fa8e7790521f9a73ac14d01491f8641487f48e2f14ec26f87170a411d4e3a987e09ce313dc29b84671ce21c542a944bb898212ec3824e738a720ec41f6845f088139c629b84671cdf0ec42224e6d876214dc23384409cd71b6439044718a6e11c42a94e698da61bf2733c3ed0835399636c867b050918f62ef820c8c7718f42b4863a9cc71ddc419876e9cc31aa41aa46078e0a0bbe3bf87fd1075081e103820b029217842f1852085db0bbc28f82ec8297045c0a581728beb17d430385789cbf17dc30485789cbb0c9c72c4e5b8a5e138c29185469cb3043c0b14e5781de0a0a72ac18d0341) (ReplayFast.packedGroup 6 0x4122834c69b0cf9419e28e841ea0cb0eb47b150638a46138c22b838b1ffd41860618026a0bf3d5c1f6905d874e164c20f4f6d8e6e3db282dc059038d416681786fc9ccf118c733478f8aba1e3a82bc34d0e49415639386cd20a71a7438e505184fa19f2827c4c709b604e2826c6991ff9412e2de8578a09313fc1668138a08f166c1d450458fbe1fe2821c44d1ec5410619981411fbd40fe30d842f085a12fc2848160a07b174c309503b8a361bf281cc5a10c7140de19d8fbea06b19ec72b503388d2404a818c11d0d520d44156502f8a361082816c6a906a21c92815c5c70b7a0e92810c149061e1b4c8104ff382823fca814c34f204f1b6438f500382921b6480150258fbe1df2049c0570125408e7dc8520a0431bec37c85210b22175c309501f8c3a1c1a80ec5070e05406e28587049e4b03447988e599e4a396280cc4ef0aa5405e1f98629087d402604e86169e530d048048f28a02b39fc21d83f6a0270ec422050118b5e3ee437c500f87e21072806c3ad0855402e1f785209043047c41050099076401e78781669cf313e439f8552893b39e424e46f38de61482802c49f1cee1fd42a350038e3a10cc2905001885e3e0c3834fff893e39dc3fa85448fa314a41c587d1093d1d4e3a98814822f045c0134ffd8d8e1c127fdc4eb0a953fe62cb83a49fef0fb421f4ff58c3e10ba7f9c6cb0666181a7f8c3e908553fbe2a28e7909413fb62d581c69fd739fc31c47eb8e9e1faa7f4c6a90e3d3f9e2c683a49d5f06e47574fe58bd6192a0d8c04703613f8e06887f30a953cde3698f369fc318bc7b9c6cd0e393d8e1f484289eb313cc7a88f5b0b7a3d2a1e2c38907893d2e02283a49e7f0fb42204f1f8c3a0cfc3844f15882a1482789c6c71e853bde3c488339d3a02c23a3c02d01ee01b43a38756905300f402084aa80ab015426f4823873a3d42410c119004d20763428f1289531244254452f8a5e3d8a401c52f1e95052e29e814a840f066410348018d323d623fec4eb1e7d1fc63978f148fdf148c78f47ed8a723dca0d0c58703411f6e0cb8ef6872315fc1c841658a6a05922a5c52f0a9509e60c9827884eb064c13a4273832609ca13bc19304ed09c60c9827083ff06440ff438d86fe0e32215c5310855128624784a0893b123c24e45498a5e1522382c5330e0905a629a816882c314d40b041678a6a059a383c5330e0d1c0e29987028e1714cc38544318a6210c2217c531085d10a62988428885b14c4216419d831a0672261c7fd09851f5e3fe87d6801720740054759903a1d623a3c8230e8d1e1641187848e9320a43a447cf90521f6a286c8330a191eb641987ac8f2b20cc3ca47b98f721f3a3adc7f10eb51576410855c8e8b20843a2476b90421daa2aec8010ab91fae401855c8a1b1fb428647498fde1432261c7eb0985002e3a4800a9f231b2c0a08f90836f063c0db45438a5e150a7efc10f02c714d40b14fdd89d6151629785449b0b13c46c247098a661c2272ec5351cb93c5e29d8f169e0712447814ec580723b12765c1971d953bb60cc8eec9d73065c75c454f8332153a74bc19b1d2d3f6e2d58e869d0b06647424e6b8a7639aa732c19b1cc918f60cc863c87430e0c1d043a787060e9a33ec4950cf906b60ca81ac838b065c0e241c7832e071a2a9c5370aa5070e0cb81c28383065c0e041bf832e06fa257c491095d12ae24884aa87ef0e1c1fb43a387060e8a1d2c3830749110629c8440877b0e141de420d83320832104c1990411082e0cc820a888714e4221443f8a7210fa222c5390889111e29c84468e4b14ec392471d8a761c72390c53b0e410a160cd8284850f066c143428383360a0a140c19b0501395e0cd8e568e3f14ec38f47238a761c8a7c7c34b1f1d3e763668f9c9efb0d247be4f5f8d463d7a779c1971de511c627b84709fb3010420e4f6d8d8616bc34d8f6c82e714f40b94fd789e61a243614fd58766137a7e9c38b078d3f4622d85eb1c913f3e00b81029f9b13ac3ba8e5a9f973ee46bb83a49f930fb420f47758eea1ffa7cfc4910d1a3e7a78bc6a71e2d3f1e29c83b109bd3f161a5811d055911de29b84769f87163c2e44fc1836a366a3e8c7d10789151e29785469f7f14d408381629f7b3c2c1b44fbb8f760d9a7dcc6d10d9e15e240fc51f0df91f4e40f87d29f6f3da409345f18bf617c27dac4ed025917c62f88578906320cc29988310e091e7e40e879e9f671b2c29983350d321c1279ecf3d1f6312d425986069da314f41a88ed0893f123c24f44a9895236141cc86129f1714d47c54faf875a0f2a7d6c0f5095b13cc2564fab8d122c627d4c7271f4f1a743614fa587160f1277ec53b0e4e3bf23a7c00b0fe21d3a793c5351e4d185e0cc86169f4716242bc4fa1820e04aa72cc535068239627ccc53b1df93ab615e8a308fbb20cc3ee499f84aa267a097c1991d59049e09784b5024d3d6619f8f989e033d7c78a44ad892212b26c2c4911eb1204e2488f009023204c4084d778c021bda681cd771a0608f46c24f9f873212a27cec53b0e4e1a7438f4d7f849e0cb41b444ad8d1212b264ccc991afe073c6aa4f9b8f760da23e3c7371e5d1e663e387989f3306d41484f9788d239ba7cac321020e0d9478687e69f273c843de4f918676181e29986069f1f14f408e814f02e53dee1f68520855714bc29386c71ef5)) (q (ReplayFast.packedGroup 6 0x43aa8f5c447090547a627584e7126d479e1c1838708f610728f2c4f31ea1478e41a91e19e421b9a8efc4ef1ea1477623a91c2a3b71b7c29051d987060e1c21051d78a7247228eac4750839474e31b8446a3a30cec8e7c705239b13040b142e785ce14828e5c53b09260e148dec6a9237947261c38493218705243698520925b11242e090c3124724b42268457124524b649684511241430e1c18387218544b627a912ca38f1b3429d91c5870e124c0a18520a3870e0c1c2808509fa0f92854c46f070e0e1485451c189e612aa8dfc4ff09260e1435091bd822a137a8ddc11d056146e61088612a36f24441c58914a36b24d4495838b127946ce06083f5088146c63979052a35f44fc30785d50e3946b625383a6a3571a247b2504b8b6a412a850c5a10bb615e2377c4f90e621a7483a872321421c7a374c6e90a061bba8d4c5030a163c9a8d3c781107a1c1a8d2c00d001e034a8d1c19b03320bd28d0c67d0af1467e029808aa33b14bc1b4519b8a4a425a8ccc0db019d465e2d381c0915300d462848a58b4e0a5c0e0407391522294039519582823efa8c9c53b0a6e46462e18742a31b163c8c6518fa316453a8c6c1f3007e06b25dbc1eb176d462e3c48e9d1db9459e3ad8788a26b0fa43639134a2bf00d404b8c51a2e23ba261fc0371db930de6288c64986b0c844ec4c2fa2ce2b02616c33b173530a66148c3f185a073461a4c29985e30a40eb8c36985f07440e58c2e976f169c02981c484e314f48af827106860ce455542718a7614f45608337176d068e13881a31dd1300e3128c02a31316ac0e051878606029c8c2ce9d0f6d460e02c81bea303172c2f7516d8b4e45b28bfc053038545f6029917b8b4e070a63ecc7d18c92bb6025806c9503012c0354a7594ea2a0419e8aec94eb0d0c19f8a74a2f33a4c8a74ff38d323fca8bbc3bf090545d62939096a2e70cbc194832315451e763ce8272a2e31d9c3c44c5198a20d84626516f89d242c28b6c1c3003615e28b5c523212d0cd61a08335155545a61aa82aca2cf0ccc5db516583ca458e02985ab0385458629d853d06a9457e29d853d22bb0cb4195831f156906de02681b6a2b714e429d863a95e70cbc57951598c8244fa8abc5f90af1455604e863ca157138c85551539e82059a8a8c5ab1d71453e01a819c851f027402c80d2851b0a3c260828ca29b00dc1c68e990151452e0178e54a293017c02c8440a28f17641088eec8ab300d472a45558aaa15642f7475d8f721d728a2c6250e0d450e1d684510855450630f8455085944fe2e9860e82d70364246413380a204cc0b5513d89e61a247a8441b8c5a0edc21f439d87da118c2fe839d0835031e0638e74a2770f742c68041074d44e627484510a89441e2749106a26f13a42a5509d8d96427289ac4550c3644cc38184b3097a15148228428a26720e441d87df1e9e10a42588544906313a422e8830841308841045131808216341ee83a4a25f17642ca82130c2506ae10981aaa25b03fc255512b841a0862894c8110ff1449e2c985970dfd05ae01e808e813705ac04d80caa24b1b3437d4dc385ae370a7f7c4e31fdd448e0aa84aaa24311842a941ab8b2a06aa82dc5ab20b5447e4af845b12ad4476216911b8a02151288cc5250a89445e292845b0a8944560c18968a227010c02384aaa22315b42b98638a21f158431c510d867a442e05e8166a16342c42a351098a4e14945bc51078a4e1512882ce5f0df5440e0c189b0a203122c4098488a1ff0fd4013481389e2204a81ac2f3206a0bb287ecf550e4543ee36486eaa14f13ac2a34fdfa14e3f7a87cc3b90186110287bcf411fb943d634c82aaa107420c1c650f38c1a1bea878c437091143be22690ed87d210b20a8c6030df5046e0a88282822f046c08b4bfb8c3e2fea875c5eb0d921bb2874c06307c942ce8598168a1cf1b5c39250e58432153c11050e38c060882870c0ed02413f3e0068fcea1bf003c00e8102a1bb180c10d4e63820e398c7df50db808a0ea286cc0670fd5435e281854687bf1c24799854487a70f7c1e984dea1ab16942d184dea16b162c85a483190621512869c10b02554346077810298fb31d43718c7ca19f0e2c24f50cd8cea395a865c00f0415432610185788f531ea441e50c7864e043c2978364a18b05248474f038736040478150b7861242da418c8310fe5430e300841a9c130aec70450c188f603a285fcf210ef142f613e868ea1770b047b850b9813a009a85bc34506f942d62c486fea167409421750b19e4a1fca857c463088542b61c38520a157148c2a250a98c5e10fa853cf411cb542961778708a14716847b050a18dae1b5484fc5a10b1615e284ec339203d426e7b0871ca133178c051820a9cb3050419b81648f4f1e9c3d28f0f106e396284bc14106761b2c79e496792ce2c4218ac72d0d9a0c5437c50958b22424e2e98578a123003c750508f8db20bc2846ce990719422e8408b10a06f050481b5089830626824b3c18302f2259a843c1d91ba942161c68ee921071ee43c550818306265a83fc6330c6215e283ec593074941e638e871f0c320c6c83c842e9fe7043c7f9507b8d92143283cc7e30f02059283bc389084141d63988fa6a0e70fc421050719e9e151a2fdc6010bf60e92837c6d90e4941b607a8138a0d70ec421f41139e9e152203cc0790226) (ReplayFast.packedGroup 6 0xfb422f906aa5f30fb430686fb0dfe107c22f92f8a2371df406887df0fe6446c215530f8a72106c7bc44738a36107c23992f98a3e146c97c815ca02f1c7438f8619063644740b285050a121514822842c873b0e749514e6788c60fb420d85390762405c7bc85fd072a399a7bcc579029a3de2986c5050a894c2e35483490e454c263f98fdca23b1df406887df0fe644723f6c3b70fd949fe93f841ca60f23344678e7aa60b0edc26f52498a4a4922797c6cd0e523cba8fbd1f70e3d4c0e3cc87fe8753164c1d453018292468a97fc02f25fb160472a50578d52415a97dd16b17114be62108597808a165a97bc1b900c14bc622e92f0a5eb200c1b352f388ba152a978c7f3226d4bbe7318fa10a0a4892579c32115e53fe62558ff91eb54bb61d691370fe61f748215071a0e21f0a82fc46520bd4bae0599274a5d3043c1938166a5cf066c0cb82b2973f0cbc5cf52e5a25219425ddc321065e2eea971c19b03320bb2970c04324854b7e1c98f56a5bb0cac7a452db8faa1fe296cc60504c6088296bc5930b223d423a9c453075a02f43a952d59f9e034a3a9c61f0ea53cfe2328f3ea1db113405e90ec86670ccc79352d39eaa137a7ecc51d1fb239ea7fac3ad1fe9489e1c9841c901b016c4064f278a4e3c9a90bc527244d417682e841c902f094c50a455d8aba205a1fec3fd0e91267e4cf921713214b4610082f4a59f161c774477f849a0d9a02cc0590195058e3bf8162a0cb112c83251fd865602f412991fca59b0e4c89652cb899a1482964c39309e23b8c03b83e4a27744ec21152c79e724afa962c25313654b0e2828e5ca583181420f52bf8a4e151a3a9c6510ea610ba7c5c32b04a63e2a95ec32f05550ff61fe86eca57709541b54ff1889a3fc295cc321064e2cba616c34118594ade17d89a4a54f4a9c29052b581fe05727eac6ab1fa94ace354834d20dd4ac62c983a0a55f0c5c9384f938d9a1ca41a9871e86c73e4c1b14e7d876211ac03842c3822a02241618e7ca55b0524187815ca55714b47a352a982fa26c2734c30f1cd113de22c8fa488cf13dc2338552a54f1b6491882f3254b178c1fb52a3829a1482950c18512994a7e185815ca53b0344885529b8bbe3a2c105849121be057294cc185135113be2778f5aa52f06144d65295830a26ca771c3851dc54a4e100821ca523056c7ad528f8ec21d5a946c18513694786195825306d23e2c3de850b23c14a2e39a862f08da15342a952898d521c72943c7490ef14a1639a847c9d173a2c1034b07849e094c583528380c611fc074526fa4de009a940c6a70e4949fe28e815ca4fb395c17a527b810e03a293cc0f502b949de131821c8d1b1a3430486fca4eb11ac737527384a62e3a938c6cd0e52054290dc44f017a486a937c821037201d406183b900c105a622780bd02d2409490d526d8c7a47e4935c1470a4149a628f815ca4cf145422352538abe494a8edc5770ae60e1c8ed4ecb9d9607ea8e9c56d070a15cc1c391d2a4cb04541585263809e032a823cf310e110b860239046832306440c982e0a4c303bc142525f9fe62cea0dfc1bf03820174767525d86de3e728fcc0a3041910460ca8199043106f60cd827b03791036206850108211cb63969124905747e44154fe787ae3f9a92dc0ef055949660a486d905e5495e2c985d70c1d49562ec860ea4a715a430752518bb20832927c04302051f362b8820c8117013c04542fd8f9a0bf208cc2a90562046414242a5830e440a151c2a50546137a926c6a90e45492e2b185710c1d41ee29a907aa4930fa4226862522661c22923c44d223141860609060a48b080417952438b323af2920c343066e2f2a74dc46f088512be74d84aea47f14e41d88ed89cd70cdc70f4347868e39aa91ec457135148ee0a4815ca47309841be45f38be615e291bc9d9246b0cdc8ca5233868e409a89fc59321b5127622b838b093a1512873d13f21ce183a918c53b0db23a2c179522f891a10fa257cea9095d48b622b89f2a40713d490144a989e212a2915d1a90e0948a629290a6a44f3e84912cf69214d488e33f86fca443060c4d951ef8a1605927c8c1071f212e7e1938321173d45ce8b991ef1569487e17d8f94a43b187c90d87530c9d024e1fa80930195486e30f90eca4333e4c1b3400d801a003c065521784aa2b5a90ac14106423e2a909c0fd0202009a908c5eb0dd1483e2038de4a41b0e1424984dea417124486f4e11a25a13d47fc920299b3384470c840719b148260cd8197055d481e2678495050a0aba902c32f06462a3a8f7c32123dd01c61f2858d075101be22d844f14090006037800100e141ee0a0907a90ff21fc44080269127224c44a8026a40703fc7ad520188d6404a867c529219d47be18e8323155145b60cb916ca1d714b48754f29821e3ca23e8c4e50fa146e62ec91b8866b0ca419a4f1f8d323c7a7f7c5231fdd46b629d91ee8b2f165c8d650758d8e3cb2063c3f5018d068627c9074831b06340d047db84221f6a1c8c037072119e633c85710ad618e433d87249fff138c2918ffe9f3f13c47cf51ff8d8e0cbc79e51fd8efe059287fc44508860ee487f51fb8a8611743fc91f99022194a8fbc6a70d463d847a287209db3124476c51f588a20eb421451f3892247c62909015813e40528a1c3e9228547be249838509fe1a7426f51ed85f6))) (q (q (ReplayFast.packedGroup 6 0x3cbe36c8b3f117e3cbc3938b371eca414c31886331e2146ce5ca8efd16793cfe0a4933309d6041c29d86d9215a4afc3f987ff01a21e543e291b31e5e489c354834d20ae1864195825325ba059c1b382b5057a02cc17c92e3218a0bcc13e81fd2536080c12381b320960ac457084db1e7d489e59b832b08ca0fb40b38521016613342204f2f89d6041c79751b38db223bc59e832b20ae059c05e8b8121f311941f686310c6642ce29d86d9215a107c20e85931ef1417e270815f0a7e4a741ad818b0292489c195905f149621944318a49148e1b4c956903f148214e42328f5707da43e40228521099a125c8d9503f8c3a02f422a90b3107220ec3ef8f0f207d42ce38387090a16130425e90b2a0bf0cac0a4810709d646a49b7852f10764cec5cb8b9926ee4b7436992ad170a0af429c8f5707da417c575533b8e0e18647a18b95200e1b4c5c08539259711941f692caa5871a64197861b08aa1c2441d8f4f1e1e4b0c2a4522789c2057c29f929d06b6062c293832b2676292c523913b1e26290441d8f4f1cb6150c521922714794cee1958527020e13ac85387f301a23cc499d91a902ce02cc7a19377170a11941f684411642107c22183b70bf218da99dc527214e1fcc79880d1020e2e5c19786c70e0e44ec0b38619170202cc99d5333a18e4ccc9ab5369856e0da29abc4eb05720c9c9774f2f86564dda3bfd3571cb513860af853f253a0d6c0c591e702921dfc36c84e123621cbc7cc8f2f14924dec29193689e5f0c3c797537b8c5614ec47a8b8b09e64dea270c32b0db214ec8f3835b0292149c9b4886323621cbc315862f1f32290451b80bd021e059c06887f31cb64afc52184e126f720749a85369865611ec0a48107214e4db43f980d102ce02cc3978f9926d203d494f815d05f24de68638b0ca6d313ac0838fa102520af415c806315b2099407453518e5e3e9c2e182cea42f1cbc7cc4f7f817a4d423bfc77f0da60c3c3e3477fa53a057c29f835b0316479c23d81490efe292c4318a49065644ec7bf8a40a2771b1c8a29007107612d4885cf4f257d1dfe8f3847b0292041c3bf8b9911ea0cbc8d490071efe2e0a803d00722891dfe275810723ce11ec0a492bf0fe60344885877f11f20cac0b380bd170a3dfe7ab83ed0c524c3c2c98f7e8eff13ac95f87ff0f8a1fdc3b887f51e421fcc0688527020e11ec197816701661dfc17c921702b91dfe197877f2275442e27592bf0fe6034408391e702924da447c839d0656442c5c2536989d64afc3fb87710fe60344083847b065e059c0599375242f03d490b8129057a018c074826526d14dd60ae936705f219fc78e513b88f60cbc36381670dda02cc2f3913b01d1431e27582b9218d401e41d80bd200d4dce3638706a6db1dbc3b880d10fee4db29b4c167016603a41318ad68857411421553158576200294ec149253a14ec36c9369030628ec08384eb26ea03d40ad931516be4dcc18d834d25de2cc415d8add26ee2d647ab83ed20bf171c02285210922417a9bbc455017a187c88e8166a6e728ec08384eb262a2d7c9ba80f50d3a23340a486d90a7642b47ce906f218a0bcc5b0861903fa177c95f92170fe61fdc3fc87950ee22044094937320962b7412881d500d219441248b5508aa02cc7398b58a6e71b6429d90ad0ac615ac33c83ed1ef14c567979373262a2d829bad29f16214dce34e86d90e5e46c4813862f0636442c5ac5369a53a14fc0af8f1903154a7694e86d3061e4da40c18a3b16c61f1c5af9371868618748d4870710764dbe7a78f0f26db429c2828fbea6d713ac08383410d3242c48d485050c0d4da694e86d3061e057c29f818b0e761bec306908aa53b4a740c18b6114762d8c29386c7020e429c3f980d11e620d0c78981670e0e45145af80b30c3242bc5ac536789e63d6a9b2c4eb242d4a7694e894d136a26dc4d984eb257e4d5e3f98f311e25044e089883a80cf019c07c8128a53b057c29f818b060e05249ab834525c625344da89b7020e13ac95f841b0fe626b41a1929c883714e41f68463083618a49ae85b91ef14d5e4a689b5136e4d5c4d153638a961524275852714914d8679880d126c24436087910ca6c3271c4e486c726bf0d0c8a246298dba18a49aa535d803600841c280cb08814d6e0838166a6b313ac95f53578a4e13ac85853558a720fb423192cba5963fda3f5c52316e5188e07a92ac816f02dc31187eaa6a705f44da53518656059a5cdc33717354d3e1f880a4a69b181420f842307de47e410f821d04ba20128d9d1b3004d42b624990aca69702f453253498a4e1bb29a3d09713494d160be89b6a08f411c3f952f9862e4be29a1c0f5253d4d069a089da8917108421183ed09154d0622e89e4a67f149c783533d82fa269a99dc46526730fb422153378c1a1bf281dc423083e129c81d529f82924a7a98fc527257e1f8437652238c1a0c5c98f8fef0a36488a99ac3ed2596111a999c0f526630be40ae532f817a2562996c0b3215f0fb4857439d892214e41f6846308360e727bdc5391ef50e7e1cf84aaa65705fc4a6522787da117c91353298c3a092a993c5d90416437c95653259c561b8c724532392c6425c4a853218a3a108298fc60d02ba41de07a90771ffd4c7626c8060a6371b9c2f589aaa63312fc21753179fb2057298acf41257d4c4e19b8f26a623) (ReplayFast.packedGroup 6 0x4a22fac4f30e761a2485d416182823cc406886cb23a102d60b085f502c202d40be817f073a0c3c36987c702921c1442a89af0a46396c3f989b71e62034429c832f2282186499a877f016647bc25d485593d227944f088319cb60d0c489470582c202d40be817f073a0c3c36987c70e0a21544188a0914060cac72d89138c3a4732418c0b502fa058418786d302fe1f1c1ce870510aa11544898e5b10621fcc4d089bb865e186c8a04913941a0cac81f4855942e281c505832f1cb618948e6483182924a7c07a92228e0b0e7418786d30f8e27a44f289e113be186c72d87f3068645022fac53b23920c3c0a486d323461c9c7b286fb0d063c5c2fa441b8b563bfa02cc09d00b10e7607f84ac82c302d49a9839d016a05f434e81490a761b648568161022a0d3482b82c725ce3c24158827d0b56106c1f68f7b0c6241fc859844910621c144cb4831892226ba20dc39d0db2058482b80b502fa106c34e834d022a0b1c15881491fb60bcc3cbc30b132d1b1622a89ac82c31b14293839d016a05f40bf841b0d3a1b640a4816107da3dec24888310f2e18c4319832b12261c544dd85491cb6112442a90b29377058434e8797065618c40a486d91ef6125429d90ad0ffe1f14129836718960be413691a32095244e0bf817d033a4314185826b04a631023cbc52702921e5c08789a2906302d40be841b1365058629381610a4e2714193883082c305842a48e5b0a86115450192cd13d905863f989a3021e05844d64831940e271408780bd02ce03443f98e5b2272282c96689f28f2f1b6429d906f06361dfe7bd84cd266a3fdc059844922a61522382d29f0c1641da20dc149073a1b6429d90ad016a05f420d869d0e5e414c2e18f990e3e18ac18d87051346043c4d7897f09c60adc127919c8e0b480c423881c88370e7436c80b502fe05f40af872f20a6170c7cc862b0c5e070406789bb13be261405e81b51a150e7605a817d02fe0e7420d93450169106e20d89b509fe14fc3a181490e0a045435082c724121b0c2c5867f0efe3c7417c8797217a0abc2d38657186e46fc0a6868f092a3dec4d6479781fe4a7c4cb477f89fe14fc3a187050d420b1c361858b0f2e27943bf89e08f2f04549048149092244b41c189df0a723dec86a814c8e0b0524382832f0f2e20c479a89a290631b1c29389c11416280c34c8f29106202cc73989ee8f2f03fc9ba47058e0a26ec79a89e08e0b149c96693410a921fcc7928b3089c33c9487c441b8a7e1d0c0af842509fe091c20d81150d420b1c361858b16c2138485e82af0c76205c32b8df70c36285232bc1e704d91386212874301fe440494f80cf0c7609ac40b8d1b1bee109c6f7441b93ce285496189c6873b02d49a980b502fa26dc05a8705022a195c0bf817d0292057c27084ff0d420b1c1ce85c30b82482436185af0b7219fc85e82af0386106c0298bcf13be04e495f8ba101ea1fba270c11509fe1a84163839d0b861b0c2d785b90cfe42f415781c309c2014c83687ee8e0b02d40be89b7016a05fc0be814902be091c5eb89130e0a0c2c1ab879722dd1c1619786c71646396c3824b23865e1b1c3f980d11e623c9438384bb0c32059c05990af1645195e05a817d0cae26d2733c32f1e352e8e0b281670a1612ea32bc0b502fa195c93e8ba3058e1a8408a92090292057c20d8a0897471b1405a865724fa05f41ce832f0d8e2e8c2718e5b257a1fcc26080d11e62059c38380b30c3242bc4d64ba3865e1b1c5d08705a57e12d425984e90e0a20ec7878a0302ce0fb47334ba1865e1b1c3f980d11e6212ec3838a0302ce186499646c5816a05fc99e439d858e1a8408a9209029244b407f8383253e0e7458b82471641195e05a817f02fa052432b86c50a362f5c93e8ba1136e149c5d18f3521623ca42748e678166280c81989ee97470cbc4e084e31cb64af43f984c101a23cc40b3870701661864857916e974327a4489c527174226ec79a8913122a399c5d1527d816a05f412389b697af052407f89a726ea26da32bc0b502fa49f432b8bd7141245be5018f35137d2f5e1238a0d22de396a32bc14907da118c9aa8657083d2e865d08bd6a2df4d843f94bef86860cf45d44bcf89d2138c5f74ba19e6a2e825d1cba322de2f3a93ec14909223dec05a80ff02fe05f494d92030cfe4b34293929d256a0be493e8f1d22722dba94ec24716c54a6e5ac9375170949f63fa8f210a4e3c1c4db5017817a405a7b5cf6b0a95489e13e904aa39b1fcc8a0c0d11e621c1c384850b2399435e19787bb0f8614bc7988f4f21ae12ea89dc21d1d7e086287cc7f30a91417e077924e9e7f1b4c39d90f29e5f1cec8d54cc39ed204a20b0c7dd01a202f40b08509228106f613e81bc8f6f1b1c37647b38da61f1a3cbd2e3083513865068247868644ea0cec497092a0a0a05ac4e102be14fc94e835b0316052482f86d9016a291c195819d061e4ab477e872723563d9437d86830c1a4c9c93e419d8db214ec123819d259629020cec61f0339091e4318619033a43e4520419d88aa02f49b187f301a21f7498c8166816b052429d86d9215a0b441fc810709d64ccc79f91b31e5e1aa41a690570c320cac129936f0a5e0da41b38797056a0af417c815d25c60bcc0fe929b0402091c12581b3016a0c0415887b30f6e20847498e9d0052010c0ce80a91985)) (q (ReplayFast.packedGroup 6 0x5849d68141104a45cc32287b6a7c30e2c3718408a7bf05dc0669256a7bb0ca487a53db8a6e4722906c53709f24832419c1f310654f6619f90f497bf1a8429e811d241917fe30f8bde8be717fc2f9526382e2498a12bc64904ad1e4e0f79242842b08543c953d79e9e2c8a808d011070644f29ead2bf09663ff29e9c4eb21e94f466cd91891c654f3e0eb8d88a79b0ae47a453cb8c364dea03dc25300f53f2e39b8fca907320e43ef9064a68302cc9a053c98d121be29e3c185132d4f16352827d05593cae25c8f2a8f4f043c3d390569f370ca479282b91f353eee0b08fba80f701ec383524d86a249324ccc99b08ae26629e1c6a109bd4f060f5917ca62b042c98a53bf850a0ab27b6c4f30d123db283cc169089e12fc83c412180360094090920c9923352464850a38d3a4b9c851871e9f6b01a47da53bd9afa344411b8daea77714ec8c481bf2773145c8294e638282398a9dbc29723113f2e89e8689095a16bc2c685c102023f2a808d13d0d12449c80853b5a0c243fa234c46920d53da67b490d28c23162432a8610a767174c32d8612871f00e41c753b183ce3dda9d7c04120f91a3e2b8868e906b10044f546078cf60a12186c603061912e61979140896f12e425b86068e7b20d43bc86cb09761f9a0a8c73d0626054208bc11709bd4eb6197816105f63eea9b1c14105f6058a7d4cfa90d9a415439386830df6174c82544f581fe13d409c50018c4a4002780c50726c51f8e34e8f008f331e643f152c785f64b1c1b353ab8d420aba9d4c60d06194e9e24884ad0d1244f437b80451d8641f2084c04b021204a29d2c69d204d3e0e7c18f62a7471b0c82582cea7431864383539f868605929ced0d50b9149261969248a73712d495f539982823c9a7e3c4fb1f8d4dd6292844d26e9416630690589abb35746c681cb1ba14e5e0cd819705514e560a786d9069e0bca940c1c123124a029abc61d26ae4b729c9c6030e6e0c329c8c5890c1d4e3e7198dc10472366a9c6c2fb266546468c88f04833b067472b867b0a413ede7db85468e6b1cd418d902715454e2e54f82fb151d4e26549838b15314e1e24a82848dd31914374499f933e2c4295cc09f01992a8e95c8325063e2a8a8dec53b237931462c08c50a70b16148a55383822a04441a943f79cfe10cc1fb4e8b82920ba474545a38b4643541e7938189e60e9a77cc5c90d423be29bfc4f3263146667028d69039a366a842c661266935260ed81d51a911eae01d90848f2707b475242bf804e3b3492242758cbe4cd20d1c1712331002615f87ab04e90016002879303fe000c00481a2800b3a4c3cf80048f1b00bc0db878d1ca93bbe77781bea6fb16042ac537b8fba3cc47b184bd0e054dde27582aaa233116c2a4510ba21620b23f0c7e122314c4e0a093129e6b0c4c79a501f8d8e407a9bac62507d244cc8a25071a0e20d9a2aec55d0d014d8e25e8430a6c30af47ca5357a2821eea9aad00b0af14d062309338a677017c0e153358fe21b548d84f8d8a4e13ac8388f8ca667094c18f8366a65b125483f50d78ad61a3a820d0410d920bec0688f52a0371eec86b88031e6212cc80d532789d2117432988151e9e4bca98cc6f90d86168c7dc4bcf979e05843f94c4b826203b40814c4198821c54625430d8da60c3437d530d865e45047dd52e78d3a1c8a4f7c7150c7526362d38eb892b7256c4c6806913dd4b362c683a6a5970ffc1e1838c8e9b126c3a6838e838b132c14e81c49ddf0a7477752c98132173c0ff52c396a648145a145ad8c0a108a0e2c5ad038a017426f52c1888e121a8c6c213231946063229180a57b190c8c042758ce609d28b3c03122ce01b20b9c51f02e53e3615c8f8ca1a70ae4869529d817a4a6e0878166a13718bc7aa909aa4fb11d478188130726403c07e92c92425495e0a18172a473005c00e80cca447003c04e913aa2cf459c0c6475d8eba0e328ffc1b51b4147e691e89aa88c70fb423192c0a3df1b343948ed0a3db012c8e8c02b00d9473604e820c879712d425f83caa38b14f48e2442d8fba3cc42165173865e1b1c38382ef1f7d45be34f869b0b7215e28a9c62f0d9a46c288ecdef1c2e075c6b7510189f2154a874c43f08860ee406550e189fe1b0a867d1c10d1d20ce01f81ae901317bc4198808a17700cc05350af80a60784047507789362dca836c6cd0e561be282bc69905214146369830f0df540fe93486fa8853203c40a87dd1e9e15242a58501096210a2819c6cd0ded407624884950d1d3d261928f48a02b1aa4392442d885e10b425e901ca007059c0b284bf0982142428584311f061c2a7f1c6d90e393ec6171863c826f015c02d84df026e13cc7e7411382263c7a7c6c31d1f193bb62ec8eec9e6b1cf491c4f1b823e0ab2771c141064205925d1c32f174530de08a86a1186d3b8630683170df93b7e1a98f9c986f0b1c9044bd78b7616cc7b04bcf82821b2c7d8854a97473cc40688ba29743059c0b284b526192e7e3be911d0fbe12c42174b238a4e1522506c019003e032a505c05721c1208e34584f3104528267f19194940f2e7c8b94a038a3a40524f0c6a520a1271620b92569383139486745e38bc647e24d0c2a105c63b7c770820c922714e480148558a4e47fa039c08300e51f1e29691ec8eff0edc223470587263c0c40984f1201e03d407e8ee321d2) (ReplayFast.packedGroup 6 0x15b40e3802110ca034c193835b0c6a13e429b811111be15cc2bb8025017a21b41438353041a34746838d0f051606d411c8d1f113a34bc166863f0d3a0482436c8df017a0c9c1ad863527d2006c2b681c700422194069863511be15cc31f8357125a34bc683861f045a08e40da93e7128a344c68788ad04ba3a1231ac63511d5219631a93ee8d0313ac9e68f39222d18d642581770c6910b621690f88a8b113429284b3097a15148228f628c6b212c49788650c6a1a0446f893308aa0444483861f2236444449a80bd0d3a4acc83788ff063621d2340c92f10962194340886c90eb2e7c94e486d90da237c22685250c6a04444868f19123615243f980d122224acc05e92e9167921b646f844d0c6a1a0488d89448d03237c22685250c6a15243f987dd243518d608888df0ae615b4444888311221a0478c8635112e40a430d88950e7631e48e44681804a004c00d80210d0221fc448888911be21d444b861f10d921d6448844d2052250a436c8df111222444369123089a10a432546818ae615b444888df111204444418875110a18e422692b3112e40a430d868121561fcc3ee9043097a492243ac5730ada224446f844d0222220c16083451e3218d444b90290c362254184873b12760df2432c92f0222237c2e0892310ea219448288832266189444b490591be044449785c1124621d448291330b82446c49a892b1fba44da482c5c1120e241427492471fbb1fcc3ee80bd228521962e08865202e419427492ed22363f72832c5c12266446c49550178b82405a43ac5c11246044446f861910ca21d480bc88925da221a43ac5c110ea2484274892311be15cc2b68fdd0e0218fa7eec9350d3a1b643979016914344dc25c87f290eb170449188df0c3217044508383227a44b429288750fe61f7483288d490eb3f7459188749143190487687dd0fe6491c85584e9114143b630c90ec90cb241c48284e920ca1f7443251338d3a1cbc7f147038a4a0fa4899937b0e061fcc2598544a24722242f58894a23702f43128343173e400a814c525226924be425892f02222322497c177125e40a2823c0bd273d40a646f8383070e060c8f391d90bce107405a8449112e2214448861b1f2710a45efc2530c9d250e34c888511221a04194861b208e42aa49ec69d0e5e40a249dc0e71c9524be36c853b27c924b6312833f1a5d24a629f818a91ef0c749ef48e388aa42ac3fb87d309d20eb47d248c1823a495a2d6c47b0b5905ce1a88ed1023a05ca24ec4e30939228649c85c112490446088884a91170eb4228911a90e70e0c1c391d490db444482a48658fe6491a421c52d0a52238a403c3870926056429041118222060c46746818706004c01280210036222c89e8892896f07740ea8d88822312dc4328181022119ce398873f1289044608888ea8a6314ac3db4111822221f446f811110da19cc27f835b05a20e0c24983850a6223ec34e91ad237a04143f3877d01a21f7c3f98e5b0d0223dc2a4913d1f264fca340c3830a021494896893b135e24bc82a91dd0c3247d449245318642237c088886d0ce62f3c84b84551086148c29846738d92149c339887d0642050479e88fa8ce746b4082887d0a4e0bec364832102821f9c3bc80d10f5e3c843f98f5305ba0b7c3768f471cb6152433985cf0afa113434088070bdd21b608884b711be21844368527114244e443985489143050419087f301a202f40b2486d896e0444430832111be0e0c43a88a1227a2f3c436887709c61a7439386cd202d044625b88c102222192439c86908aa170443948c185a215cc2bb893d05a215cc2bb88c117bd23de46f91391252152422484551086470c50a48c1896e237c1c1913d02ea21dc43686cb064622849fa90aa9143237c22a884310e5044608891ac9087237c228892d0b8224a2298c383127244f44a144b79182237c47b91c511f60c8c36484b70a62041c80345318d920c8c44784eb27ea4afa25bc49311ee1b8416888c10a6e237c8ed813b238a23ec364853111420fa429684b7030a210a25bc3230e7a12dc3a448a1892623dc37082d1118214dc46f91db027613e48e288fb070647a445091231115228690f9173057a186c47985c308ee22828f4c52b23d2222490f93e3057a24cc2e188a0a3d306148f4847789f21cfc23b51e98a56210c9f1885aa38b15dc46082d10ae623dc49ec6e117bd23de46082d10ae615dc47b893d112a2f7e36f91c4927b23dc43e88df070644f449e83230d962f7c9f791e9124a4fd472d51e9870644f446f817b23d20c8c36584510a964fd63f98f3122894fbe0bd88ea97bf0e0c89e817b23d213ec5ef88eb070644f419188df0b824fbc41d8f4f1cb6152c9f9c45512714fbe7d993f1167924f646088fa91ef237c46083211e9a03443c087f3107a23dc9f593ef27e2250472d893ca7e31b2c30d8706a7df3d3406887f311ee4fac8f488eb1cb6152c49d892d127123de1c1913d11ed238e1c1893f227a24da460c8e311820c840a08f2727db23ac9f5c18510952306460887ca7bf05047ef48e3870615cc2b688f720aa44f431c93df11d6238c4608e5b0fe603447a6887ca7bf4abc9e351c786a23e72460d1c711820d44010801b023a4f7a8e3c17b27d6471c47b52bb857a4aea9f5cf8d11d54fa636c93e78a6e4f960a490aca41b1a8490653e385f6)))) (q (q (q (ReplayFast.packedGroup 6 0x22a394c1f1035d1c5e970815c815702ac74c8ec48e27162433485c88bcb168424a84930b12424a2dfc21915ad153632d84c58ba618e20f2c1e522f911a628a849120ba0e8a21cc40718d10b0e2af85610c6d0a8e2018c6a842f124429040cb8036008406541a389ca3e1a0cecba30fe5055e4f5845b13e101e603c8ceb1c86100c722409f878620d2049c539099a10e4290407980f239242008cf080f30ffc2038cee803f0da47858706803305c41b880790cda198400f851b0262036c0d1866b0cde027c7e48093003244cc1ab413599a604d466a413186a64a241aa401f834601e4330866f01b605c41b890e9013a007c335800d11be170c0d78267043e0c2c84283548127003429c84912032062c708920309fa11a43578092813f41441aa8d130e51006603c86610cda19bc3358ef306e2068c06d81710b7216bc17491010032062c85e86bb022a0aba00cc8df013e032c874801907e604c204fc01f013a027c0a685e50263426c2bc887506ad01e606d837104d601e41858130826b0ffc668413186e2036c1358079042e09b40fa81f71de605c400681a306a60d54098813502ae13142668d1e82af05c406d81a306e20034779826b04da07dc0fa8079042e04c409a83550a72055c29087190dae1b5438980cb003e0084825413586aa0d4c29c818b02ae056c8279383058613d447d92cd0a42108438c922e826305c41b88d1306aa036c0d185390a2a14741fa84390876032c02b871309be13fc0c5407986e2036c13681ed03ea09ac77981a30a7205c403c81550e2e06741a983550546087c2c481310a2a0fb482a8eb282631624689835506a6055429c81310316153409a84cd0a2e34ea09ac5390a42347438791208263055409a813111f6472c904852121aa3d82151c1550a72027410685e30bc223ec290419d86e2036c13681f51de605c40ce83570546027417180cb00ae0ba415742a382e20dc40ce83570e2e01e40aa80db04da07b40fa826b1de600340d18539043e162415185bf031604c439585211a3a0b9468b84d9055d1cae26784cd09261254904843f0b8e412c2fc848c8b7f05540c08f7506e209b40f6826b043e162429c85211a3a118468b88df21d20edc00f814c854705c41b8835702aa036c00681a30a7214541c3851b07ea0fcc21c930105ea208468480ef054604d40c58e890205067603c815506e2036c13681ed04d6068c29c8171069a1b6485693010b7e087c17a8589219a067428a83ed07ea0fcc21c939101963d547b2872b00ae360c26f419d82aa14e40ce45bf8db21c5c03c815506e2036c136826b02e200340d18211013a032c02d85bf0b6e3c5c6d384910a2a4b346a2843e9b4f015c0d1853906e2036c0b890d50e26360e09a818a8b7f05c406d809d0196015c02d837104d6080c10886d92602068c29c807902aa42b438b826d0b7e1454389818b026a16f4969471380ae016c2a687128b7f14e436c90ad087e14847bc84cf0b1a16fc7f18d4588421544246471780f205541b880db04da07b413581a30a7205c47c4843b0b42237c38b8d2f0e3218c498085bd1ef134be31b8eff1de91c5e06d81711f12237c0d1843b00f205541b8826d03da07d4135853906a60d5468991551a5e1c6410f92090a421624996407980f2026e28c815c80f31c5c1b880db04da05c40c580790136057238bc4f902e2036c0068d450196015c02d837104d6068c29c84df253e344a389c53909be1c4c38b84350aa5351600a801f00423a8268fc5171a763e2468f4d3b887e15449444d2f8996136c08a843f0316347e38a85529a3b148475986d30d9a0d5268bc3710a7210fc230818b026a04c417484de8b3f167c3c64d139cc20d4a174c6a10d3a0d5a173c2e905cd343e3a186b30df934263528ee49a0f094c5074ccd829e423a662c32f26ad32ee83f905498a311b473c4c2da3ae044242dc85304a6216a333c66721e12f3e197901a838b13740e24a81806a3142501c321179d21b601d886c93c300ac5404945813a498a4a1c737202124ee2bf92ca90e721cc93e449d8a4a127247dc49711f523ae01088ea925f076c9c248438a4a210a308c5d30c210e3e2c1838e914b00fc85741e983d22292394c7291fc1237e1c388de925b474c08849238a2a280a3c9c03f0f25028e05192a48c4342a408840b78c4202da486c5df24d9241e227921c86130c2479f406789ce019a482c4eb25dd23fe0a9923091f7134490348eb803e424246fd35d022122b627492f2913b13ac7d04895865e30b2448c1eb22fd21fe0a0852705f64bd243ac6db13c121b62c390830319219601a840301551d362c1874c90bf32840e78d608d1f1584347485d90ba369c1198d0890bb08b41158d3a909f33146668243197521366c18df10486345a339c3bf077918fe196901e82cb02f419581648c6b0d0c80342879ca60a1c723428b8c4a0cb4384428789363512088c11110ca21f2088c111119e061c31a41118c6a04441438185109d0a1e1458635050e237c33986410c7e23ea339c537237e0e0c009801b0ce63e6443b894508ee17042e18935125622b4047844b00d2217c2409019236a32ba145c32f0c6a0a1c90681050222237c145884f27b6217436390068517061431a42878c6a0a1c145463f8c6a15cc2b682cd8d3a1cc431c8fe28517061442642878036) (ReplayFast.packedGroup 6 0x49121b9ce0506e6380293ec3391c3d276e4c2806913b52f6e30e862517b549b61bc8e1e90ff053443f4801906e1e944004fc58c3a18945c046a58d4a09f47e2526384c21d041be52579066329a924c25312f14906195832d15412b56195832d15a948c61298bf09a7738cc69d8d2ca45f11bc87f4bc1817a2f0290ec24f15c9486608880c5193624b2906d07d0441481e127898ea3ef101c71851e986a6387a8f3c21105e53e0e1298a168897112c3be487fa1920bca3d3c28b0c4a3e0a3a6c32110fd1c0e226870286830d043d344738c0a11ca01cc0390e991e360e7878c87ef14541fb50ff887e43fa82ec19520b9199e06f8666838b13440e2414f8db2053a1c6c40707193e1e34d8f86928b03544a2493b806224ea475c01511d5248e2878922a3c718ac313862f022215e27c4d0550c4e18ac8a981111e2102ee06f8f88816f02ec05b45a38abe168a8eec68926fd294e21f93348fc71cbc3f14865812e219239ec33b0e79289e5298321144d054e0a983f11ef1112e3ef844aa0cb0bbc832488b89d2222a355c5390d564c12822c6252089112e1f4844a888f0e141c384469fd73dec7f551138642058a300c689095a1cdc36986010ded43b688990ec8373047c0dc82aea3b70a649ce51c3822211bc21f500da3862e8a225c44b20192aa61928aa882370bb408d82f2a3b30c8412981629e5b0ca479651b18c5e46c221ec05b087a0332411c491104643be0a69354a0171a7c7b3814d20154116226904521dd3c7e2d484de9e173c7c7858f48a3231a8416291909073189441c91448227116c08951d789224b5c7595045a08a15228eac1d31b35474e15e824f06d52ebe5d781b515fd472e22a8b70a393110408850f98bd643e2895c5f922553eee1978fba9f4b115c7d251c59d9e0ac289ad135167535fe15e8d7e9e030cb4312828b1e0245128e1c233097146f676782aea377268c7f98968a36b4e2454a45518aa2108a767c4df1d9e4cea76bced70d8546860cb819503f545f608f88211d9a4b428b7c5892761455e129907095530cb4554407b8c3a0cb4363807aa0f31c7c18d90789feb182c8ab4f73864a093c9b44f5d88a63fd26d7c4611f9134463548351237533ae7b985f71ea90d3e6888f5d1b5d0bde6758d10829f0d3c0a782f6911702f444581649e473c8c95f51438b121a1c37b511b8ad6446a89ccf6120a544d615b8ae4a2473c5c28b90d4a23715c431c51118c3e47d283cc0bd20f143f6129845b0ca143e622d864e9bbb094c2f58ddca1db0864101904a981320943db4bfb84a6241a5fbcbfb0c4a18745fb4bfb97f63022874c56f0aea18e2867c69d0b1246ba0ddc1bb1dfd432e28d851d05e142f628d86f89d333a648fb4dd79bae377c1b88e1e9baf0dcc6eb50af86460bec2ae50ad82820cec79350a9858e1a84870509f8a3610727f2c2631fc91e3e2e5878ea1370d4474c8ed09baf0dec6eb5095862618343964f339e662c8a7fac0bd1fe9424e2d6880525b1424602d80d2888f111c0884f81a7ae20b26bbc7371f0235dc1f79018a11f1a743925087868618748a04fbd8c3a094c986455d8d8e149c2758827257e0aac3f987f50d261a5c7988f210e0e1edc2be85cb0ab93cb679682b91f79420e110821925ae4952837c0a305cd419619d93f0980b187430f8c048127016c266852101264ae282ec199043222c23f6c62d0fd9416e22b9136a03f0adc15e8a369f6f100c09a4dd589d63eda6dfc1110a7242b2300c601227a01142e0907c9ac336fc1198d0c9ab31b4c17a4c9b870e407a5dbcd5919362edc6b08dd50396364a6b0c1cd279d35666b08d5903ba07446468bb71a9d326e82d8ca103ae326a82dc1db210d10fe1c28387087e0442821d0cb0359068e29481a2a03f0e1482181108673407c920833915a9413e1158d78a08711bc22050298b5e3c448b790e0a03f4904558440d88b20e2c206501b8ba6195477850198b5e3c4280bc14905e53c6e15485ab1e353b262b58ec8a023478c7894993932226242f58992961729f41a18b0a9fd3264422d89889e3707040e186a91e353b167628fe8a00f1a7438f478f8afa1e3a7f2c60508f608742f1841e9fc3116c7f24fdd8d9a1c9c37d4b9b9e623d3c9ea4aa395462e6c198833d15552e6e5cd8aa490070504190880306c933361a78ccc9f63013c21b80d901990e362bf80370719033604e80cc81531d5c3b080a89f4701340e7806c9f0f1a0c33e4f758b1a0f3c9c084de9ec7177420f4f4583323ec48d04f3f89e6137a79cc29909bd3bd62c781ed0b913b9627d83e49d8b1b5436c86a902324c2c2d581c3002e047c9df42db9c3e0b6c6fd4e998daa1b5c7a290fc85b70b6c6e047e188b61f848754d1fa5c2347a744c5eb17c93a162798e109cc301a47e6433382820cca729d2391cc938462c6858b1ea137c6008808c9bbb48643764da7863e0c945974d99857a2b6a6c1c32b063e2a3a6bec16f06a535162c581a09a77416c6cd4d1f900a16648674d1d808606ba68bc237047a3662675cd7d04863772637c31f1c3d20ae24b9386887317ac41587c685470a8c21c8c6e99ab0b442a74c21845a08cc6104cd38c8a172c20385ee98d7066424a84930bb23e8a634c4950926427a151c401054523ee2c28ee891bf12542499094906b07848bf472b8f721da4058408b81aa)) (q (ReplayFast.packedGroup 6 0x2c1c57b825117c901c600682a513a2097c0458019054a00344e8825f0116096c0a48c6118ca34b40388f990c2624b407380e1194e02ec71984450486131c26d84d91d9e366a05dcf9905120b0c05d8d9b032e0a842d58eff1d0502ee11b8dc10422083c77f8e311ad216742c0878c80e3274412f808b1a5a096c6718c6118ca0d5c0738e2b00e22ebc11b84031b82084471840719b3646240df84c91fc50036152800d00e2377c68389e28117387c045832b06864e945f4408b957a2b541928f99154d01c6006826d141e171c24681571c5500364e8817f00e2377c78c800d05920df41a2808b1a5a28546e089451d96084c71890512511022e6ef822b142a08cc6cd8dc1083638ca006cf191bbe16a427d80bb1a5a00340458ca7048a387c1be8b0b0582074c8c18d9a848b0c6c1a28373230612dc4c740bb9bbe02ec70f837d05820d1a05dcc6118ca0d140df896080e305fc24489d118ca093412c83771bae16a470283b1017600340458ca700e22c2c0ea8ef31b3502ee1b88377049a375c4e882591a5a02ec585823b048a3704719820f22c90d1e122823f27a102ee7cc86d9250208fc6cd4071829248cc1a386d9099202ec491821700e127466308c652042275a152c2a502f60a944b8c177136125861158d9a92a7100c71848a5845a366a429cba523063f0457b48519c4a47dc671483f8bc247320abc9fb08b2055a309c6130c7638cc3a4c61d0c3e3002244c489141d184e5fe8c0d0c7618947194489891238ac03789fa86632f2c1988bb087fb073c6cd42a5854a184c1fe473d8e921cf21fec3fd0302061423e896110a220fc42985c30122329c5138e1f114a254c4e680691305254e7ca8949857a25fa452c95112c625240eb8fba90a711f40c281810b86276a41fc185030211f441f485187fa11f40c281812516033c6968817107e170c99780bd13a24d844c5483f928e170c0488ca712e201a44b2481792de02f44ef43fd87fa49f20ebc8171c0a17040ee81d103ae22921fec83f02fa21441fe89610656387c4a98a5113e2377c42985c315e127c613280db01c22bc46968ca700d22f045dc862f24e9254e4a98ddf0b8627c49b08ae493e3093c5164953849a098c437810714690ff641f817d10a2317c6318bd1176a29640a092350ef23c8458892af17ce338c364852d07f9214e15e88171c09214655e8a8b04c6377c12785c314f920fe93e818b18ca170c5ae8961186e46fc90390851bbd205e14b88171b35184e0c382a50306184a40bc1cb03a6495c6b4461382fe17042e185a98122329c4ae89f100d2263a152c8170b520a943098185111a214441f8bbb181120fe27c8185107e257c4ea8f95056a0af44778ae711e63ea241fd06d0d06061441f8841820e2694962886e907f1a74366914320aa06144ab8841107e254483f814120f22562428cb43111a21441aa8e6a90a322340c286cd20da450c3418953020e27947ce831b13ba21444e58853197605040b489de92a706144a9488d830a25a2437c1412225184e93e86cd1fba1be42f386830d0e184c4378b4d020e3e7418d8141111a49cc0b1488d9f3a0c6c5e88be5122e246465d816917b121be343868320aa2964438886f14c229ac83f8a63017a2fea309cfdd0d9a1be434390550ba6184c34185e718c2319455e888f111a2b445628e5f20fe16ac5648a111b36094c6e08237120d2ac67f98b3c86730ce44bb8a0f12ba284c4e9919514bb1e0441e909c942b088c11282271a7528462ec85e31df608322d4c1810b5205fc93e4961954647a22d4c17f102e13fc82a8f9d0d3a1b346308c650df61be42c48683207a4e0c1a991ad09be30dc2d48e5e902f25845088817030205f49448bc69423205c0c0927c902f205c4b0c96114b9275e30a8b291c6125860c381831422060c507818317e227ea40bc9d712c2205c0c28ad315622b4495289ff905e1f149c649d792c2205c52e818513ae27fc5288a6d14d60c84364852d1bb927fe5c7810717e22f240a091d893af2ef453081410642041c9188162939f1f1c85f8f4c92c3205c4b081851579258640b8a5d030a317c5e88be517ce2ed4596852d21d638c4412869d20f646bc2c98ce307f6389240bca5d031630d440b8a9d12e62fc44bd4817939e205c50a8b4f12be3e547a682b50ef23c84955867f09f23e9a40bc9cf17e20cac4eb814112c2041c40b8162939f27f419589ff139e255c083825326c530d64ee8c3513c93a3e74784871c5530d64f38bf18bd62f1e8678e3094bb2f1c0c28a5c95e738c49588e2494bb2fc46048af317762972605c32312d92eee1978c3495e730244b789e90676272a3dbc52d0f6d276e0488ca713b6254a55bcab70bd62afa527c1e71b35289e5138a4f14bb25b4191897c949f276c50e4a27949e2bcc5dd832f00d2289a527c9db14ba0cec5274c0986aa387a452cca71ad222946cd4bf1830e2f1e93e929d0306179c5e389d3142628444bb924513f52f1e6068bf1178e2b44605852d02c23022952cad321d62b1294ed27d1c62060c944519982824a1a40cc5e3103145967028d692332076c8b28ca6a51328444fd85eb141d2ca65948b1e9d13089c7194b2d9d122f42594cb2d0bd62ca293ec35524f949b62f086dea48b43ac0b08824a14b0d0c823862521490dce1b9836f24d938067668027029a) (ReplayFast.packedGroup 6 0x75c7158ca701ca377c67180eb1c6219a467180e51bbe329c0eb80eb1c6238ac15280050a7e120c0ee912f1b82089c7198437082107766718ca70056377c6b481d90b0e39543c48e9d1dba037469640eb86fe38ac01580050a7e15fc20380b10ec61d7c3b487cb0eb21dac3a8839119a642ac71987f30cbe03442418425086e34b40258097044a02fc6e0822b045e366c70f81e9134238146fd81dd032627843a280eb1f7d075e1528ce3194e00ac0728ddf000a1124074818302ee05f415381d71c4a3aa46b481d905ca1e2474e875b0162029c22b800723a10b968a78d6883af11246ef83c308022f345618a5f218e2eac1728921123e19542e1933515f62fb40eb832f1c3d0b966ef86710b8645448ea8afa854f060c6ef8ce318c2319415382e51c4a3aa495885931e9649a40ae814914220864256861485cb0f0c2008bcd04a62faa153cddf19c638c4324840316560a9c5f542a581ca329c002853f054a0b94715866909190b966718c6118ca027c7128ea90b263d2c4cc929f24d2284410c4297852e116c91642a599c6329c01580e51bbe00146308c651c620b9471582a51c4a3aa46b4822103b24bfc3c48e9d014e025404c82071b810a960028ca7054a00ac203857f01621da43a8865f19a638ca172cce31c62100c4cc89eb054f08841e182a681cb039433580e505ca338c1b88e3104ce19848988e331c4a00dc2bf82e981623a7c95e40e585ca338c002853f01ca38ac13382e881cb039424642e981c20a5a172cce305ca0ba43358e3085d3329c17483718cde38aa174c40305d227ac1318b2485d3100c320802b078638943308ea91c6635a42e5858110110b9667182e905c9055e04c809702ae3702174c0050a7e16248dc93b11b82366c1748e2b091a037c11b8d2c85d30014174845b08ae10044f98e251d52022c57e825b164d0ba62c493b11b3646e46e08005052e08dc06d8d2c85cb329c67180051c620a9417280e71c550b967188403005602c43b18e930f9624ec7128ea90b1a35a49d8858107fa1562152c53f091a38ac201829793fa11744f542678806100471893af1c49022e6538d69039e16249d88d9a801b38cc7d88d2c800b00340c2800d03020014152808b08fa0244653829704ce377c1748ad684cf061c1334297801a060400282a5011611f40488ca702920b946ef82e9052e086438b8ea923be38944ad89890716261a14bc47d0302024465382e902f6061c4c28965052e0cac70f42e998c231940e981dd1b3638148cb829d053e13e476742e58cde4402045c08b04d2377c0c3899e811706040a482e51bbe022c17483f706e20244653841b1eca1c5c6b481d90b7d106e6308c651d624e42208c2251a590fde127837285d3022c172821c81170b946ef818105d244bc6b4818701160dc44ed408b8302022c0488ca703b20dce129899085d306041748371030e276a1b8c18708ce05ec1b942e9a0a238c41728ddf049e264a045c14918c23194233817b20de492470f808b065e3e0a172c18704d900162e18004854f3aa4712429798c23194837846d2201022e36c92a6800b00340c385c7000a377c42d82a5001a05246308c651d1e022c14b92e309f21a8416286c30b1616d40a6852105e20fcc91342979f323a3c42d817b0292318463284f922021a8416286c30b1616d414b8d2d141a10d495142978b1605246308c65052e148417386dd029a370431b81971a2d0a5e0a48c6507ea0fdc1198e3281173a3c152800d02f605246308c65052e022c1b842979d1e0a94006817b02923184632808b052d0016002800d04d7061c4d34005854a00340c382e91f3205ec00284670c76033c7198d2d04d63184632906f047a3702002cf9902f60014135d2411c3d00160c38289039205241688c6118ca0064696826b0a420b9c1728dc11bf60a9c6b48005068e3892153c1df046e366a002c587031a00143c1855b0f3909ae00c8d2d1d1e09ac0e4865703da0d1c6cd8d69054e38921a3c58d1e960572153c18d0f123a7415342e9854a0034174817b06e20d1c2338373819e205c696437186ae387c5f78aa5067e2b021a3ce8f054a00340bd814918c23194045c6d90a42022c36c834685d3171c6308c65029205ec14b86d90a423a3c17483478e42409c21984c90aa50ba6747817b052e0d6c630808a854f090c11b8e331b8210cc1088e2b1c622194671429786b60d5c70f825f86562aa2045d10105d2244a006c971054a0034881808a8377291415c8b3a811726c40458a9b03760ba42e18b5d04be48746ef425f9f323184632826304be38142e0817d068e0a5c2798e8b0cc24e3c1538ece852f039c715829719c50d1e57f82bd14c10a5e201840115e5097e12682971b3600640738d2d1c56338c1218e33261a196c4a98bf283772a6c04589b10376170c89a8e0502fa0b3a0ddc357226618bc5ec80bd1a5a170c4294157a28e34b2038c213025d003600682a513a201c42088ddf19c6060c05d825f02ae06ec06e8e2b0802100c7128e310706164c2e383a1074a13cc7ac868521d906ee7cc8ddf017634b411582250466366c6e081bb1c65055e038800d03060a94045814918c231941ab86d902ae47c4829425fa4622f42122c4371d0d055e1528ddf030602ec6308d2d045628541198d9b1b8238cc7f68fdb0e3601d448980e88177))) (q (q (ReplayFast.packedGroup 6 0x31940f391890386005402f805d1df215842c782c30c723e641f691490c7a119410f8268805f00340178215009237049c7800d1c663bcc0f44049801a00bc71991471a5a01240f282431b35022e74992ce809300140178d690092003433585d9228e34b40cc85891c663194653818d039e022c6cd93110fb6169c0888153025d063656b8243149d01260178e33001a0844024402f805e00347198049015307b41078ea48093370411e8d2d1de64e3a017ce311c66338c024802f1b3501260068243048234b400c8e1e805f35a40068ef31a5a025c540400d9bbe0634054800d005e06b40248dc0835b165401f8213201206b20c6cd691bbe00bc05481b11b3606341118dc0831b02a4006802f1bbe00141fc8ce3006a02c43b18e93031a34b44b081b18b4222420c6c19918c2319402791550362406c6cd86d903960634712838300823b3476140a99bbe06dc69680a912c106de6ef8e33114a06c401741ad835a34b40f08960836307ac4c641ab900a3892006c00d106600ba06cc3e101b100367188ddf001a38ac3248d690b0200141fc8ce3044200d405882e90ed238cc20f875107e217bc2e786171b8100367188d6919c600340548d9a801b00d46ef8581005e00141fc81cb25fa1e243c58e9d0ea2088c00640a9a78200ba006cedd230200346e0406b8056025c05491ec805f00bc6ef82a500d600140178ddf035606c432a8213201207120d8cddf1c6607747198e2b04263bb469680e92672109c4ce41ab800a06ac6cd822d1c66075c15241ab83c608bc0d58dc080d700bc6538ddf000a0fe47188ce3005602c43b48751045e37040d8842319c600ac00283f901621da43a887630e961d6474e879b045e37040d88e2b0c92155402381d91b3601340e981b704ae01ac15c87291c0907660f1880483630fe40d88e3303af197c2d08245038b34b44b085a10b1e3f6c0f18e730b9106c68c0822d0afe15f46cd8e251c6a078c0239242805f329c6ef800507f235a401781d919c605ae05891790ec5036632f81d6811b193c038d129222d01b614f84de809308941118d2d1b3607848a8400581b23894898800500920364712804700da072475f406d994e338c06c8e250092011c0158005011a0efc03687630eb247440268ebf03c6366a036c0a7012a02640388dc08093338c653802b01b23894002808d077e35a40248ddf03b201b46b4914f19c5001e015800682af3b749478aec8093329c2c98383077e338c0ab8d690056029c3b18759009234b47798fa31b35012633591b91b8235a467191ed047a07240e781db1c66366c70285a12766065c9db90a31a5d001606c8e2522620364712808d038a329c671808d01b23894718816b000a0a9c696859b008e0b840ca802b07060efc20180b10ec61d6475e81b1039208748e8809d0092484c750400581b23894671808d02d6329c002853f18c231941338e2b054e34b43338e33040e370411c8d9b03be2012103c20f013a081a153c0d91c4a166c0238ce3005602341df8edd0ec61d648f681c91d79099e06c8e2519c602340b5859b008e329c01583bf080602c43b187591d7a07240ef91d1009a366a0b5cca700560efc6b4816b1bbe076497f806d8f12001e74e875b014e001c036416b82d607161eb8e2a82d735a42c08ca700563184632840305d202c471987631d2639540e481cf22ca16846cd81c50d620f3a06cc08d01b2099c0b58ce3054e38c46ef918d05490a9e1df80ea82d705ac133c0d919c602341df8d690b0e099c1f08e2a84cf00dc200908d016107a611e8d2c81b3338c04680d91bbe0efc653826703d10a961178dc084cf0efc0758e31045e370489785c5035508be1118d9b044a169c0f18eb91a5903ae01b80ea83d3338c6ef80371ad207640c691670f12001c3b340d981b205ae10a8ce3006e02341df8e3101d7101c395838c81b3329c6718037011a0efc6b4858701b238c40ab80e51c56055c6308c65014e1d8c749914b0392073c0ed8d9b1c0a169c0e286b107a50396200914c81b335a46538037080e0e3443687b9039e1da46cd8edd1de634b2046c0eb011a44c4712408d81d603946ef808d02d6036432a918d1c6607761138dc081b305ac0468ce3006e03ac0728ddf000a14fc6308c6503ba1e2474e8edd03d234b471580d90cb212147198435044e08c46e0854f05ce387a0eecd690b0e00dc774416b811a03ac0728ddf02d644bc6e081d71d1105ae67180371bbe001429f8d6903ba1e2474e8edd1a5a07a40b58e2a83d3099c05841dd831a07240e58d9b0b123dda046cce3006e03ac0728ddf000a38c42bf840703ba38ac0f48641045e023406c846f016234b43b18769012e1f2c3a8914d0722334c2f790ab0b9a1fcc3ee91f516e10236718857f1bbe00dc002853f090a02346968edd0ed21d446698e330c5a20d44b0408d807e013c0f9808c845f07747158ce301ca03ac11080e31c62101c4cd41e983ba38ac6718e31080e15fc0728ddf006e03ac002853f091a03640588d2d0ec61da4749875119a638cc0f4822b1b3607848b141d78b42075a0f4cee91ad107766718e31080e15fc072803701d60ba40588e330ec63a4c2d088331bbe35a40c681c9039645fc6cd41d783e63f0a075c0e51bbe338c653802b054a075c71580eb1c4a3aa46b481d901ba34b48c582e481d7) (ReplayFast.packedGroup 6 0xb2636782c902fe29321a0c183138d0b263678f190e360b2415a82cb145e0d04538471b82fe2892367cf190e361c7c0c182c9056a2a3429386df130213ac95f87f301a201a44e489bd0686421c123914126b62cf44df86190d9d1c7e0c1871b1e320b24275871f14ea43d44ca471f8e421c7c4be4721a6d626da38dc2cb146e0b2c1648a1b14520b2c78c82b50e36292a1a0c1b506811c7e98a833f0f52413238dc10f10023dba38bca192162271a381c021002a003c00e82be8197032c49642bfa5c60afa36fc4eb020e1dd485346dd89d6041c66190a68c6f24b406e86368d9f02cc7cb461388b63f848948b2287c3184c1f046c390163a5c09c80171be11ae697285468d630c149314661936e421c4d9465f858242da32dcb3d2162285a32cc34b25c518de2b685730c6e10fa2a1c54308ba4b9231ec4911ef518ee301847b1d8235da316c61f17091856754920c8c27116c7c046118d9a1c9c37c45ff8c4a1c0a2f7c44f2795117e320845e81cb0f0c07244f789ca13da2eec02b1db9176e08f92f68b9f1ce48a1408b83c2022a097c69b025d17363678f868b970dd483644cf899e402a2e2c5df1e8916fe29290448b531cdc814459f86923b12049c4d3012516760e7859e8b0330146018c0e890702f4241455989ba4e0c38f442f865e1562125c24b0f3210ba230c32f08c115fe4128b9b105915f61918ee68ab30d9c230c7bb179e034479885050a06473a086d36f0f860d9a004c2dd096a043400484608aab0cac8ab454f9b1a352c0ed8c928297066485c814a89df149c79144618a4e442c87d43c5878a4792201c35111810dd60c38374879f060495043a582f622321bac3a5030a269c946846106ea05ec0c2818105f225344d98969080626aa1bac375079e0614880928b0222211c13a4485999e12146f9446d9bde379c2008cce879f061c0c283ce88d31f6420443cf874a0f3a1fecc6d18e6101c60f43cf879e06044a643cf88d2118417c817b07fa1e5c23683cf13d111b64da89b312d2273c4d243fd936e269c1ba910108da056c0bd82f9132e0c2c4da83fd0a5a15544d784ef0cfe3c1c2e1882f0f8a153a2aac6c70a5a14cc2478969135a26940a083e90e79153e4a48364896f0cbc4b444899962320c2038cb4879f279c1e789e4890b101c6f34469935611860c08185030e269c1ba910108ee1184234817b128e25644af82f9090a25440a091fc890b0c2c4a5446988ee0be43cb884106ea4404230817b089211dc17c896d12ea25e4924831f0c3e11a2241cf5d204a396219aca07066911a61b387c1102219421e7c3cf13950e36295838c88cf05ec4b443cf92de49144ee4375830a0dd41e789a688bf2f6c2ff4335866a30bc5d4443595760cec5d94335912a0cd220dd065206d0cd619a8aa488234b747868f7e8807041c129852d06563774285816287fb0cbc60543cf830a0f3c39889b687ef060452543cf830a0f3a1f0c5eb0f6d0f3e3cb83ce87a715a42b586de879f0f4c1e782f900f50f4e0c2817b079e1cfc54e8b4f258a4eb21e7c73902f61cc41e78b99030a0be47de897a879f1cfc5ca429b85363ce21d2c317278d0e46083886e871b14b45b94377847a090c647429d930e3e5c4c5406d853a01b21b8c58922710d3e24a86d505ca1c7a174cc4b09bd0b9629d871901610b860788280854f3ee433e8e5e854b00fc75e429f870a0e1c8e442698bb206647aa8fe30a9d04ce1ee80410b9211a409985a284cf32fc66d849b19c1095e3048cea848b05740a1818a847f078c2c78207840e465a017c02f069d081e2d3917b00be081a02ac65f00a908ee26e931c846b1b34879422f8032387202ac5a1048901460288054815b02b49de4223807e490a026c04d23a1083e27984fb1d4d081e02e8ef883d7163c40d41e9857228fa0eec5db0c6d07662d0863b0c6e0b0c2ee90131035075e6ca8dbb047238a20e5c1cb1922362a0e5c1cb039e35246ad41cb9912073464e41c5838a341411a8d0c838b08fc11d8d78836f124479f41b18d9e42d485041ab8bbe40e20c6c0972299054e35c84de825f1a147824117a1be18f206cc8eb253e0832058c2e7121902be29e8116815b02b468682231a0902b6112904e811700fc8cf404990420aba001c0ad000602c201dc6ff25c240fa017cd61044e0894695400d877e0e92002c00d000a366c0178dc1046e054c696402f807600bc0068c6118ca0664108812f2132008405085890b42408c3084005805e00ec00680050b5615341f680492292079c0e14049801a00ec01785ab0a9a196c002845f22dd00ee718802f001a001433085a119c6022c01d8ef501b2003401781c90b1e06dc6e085a10cc23bd41df800507f200ac74a87630f960e340d5403b81160724006802f0092366c3308d69039e329c01d8dc1043e08dc69680d704d100ee0248d9b011635a40e78ca7000a00340178ce3006a45940e485a10cc20fe4743818d1a5a39cc04b85c9015e16343b1803b1c49063606b818c81170014006802f0092366c67185a10cc2022c6b4858f03da3bd40db8dc10362036665380d907ba108a0d8c00507f2013401581b10ec63a520dbc20f0bbe410a0d8c3bf0eb24742045c00519c638c41fc80351dee4df201dc03b011506b60fa818d86ee09b20a9c019046a387a024c02f0b420034330800518c2)) (q (ReplayFast.packedGroup 6 0x9de146869504ed186e1e8908116220ae4193855d9f5a2412239c7f301a248d2216cb21048f265c30d8a8307a2091c58f8527212e10b45874247848e11cc2568b18885b10b40be8a30885b091c2398b19095a2c7c123847303062c4419783d1029222bc45993310ab9091e2398b1907a203d407f810101fa060c0ad8b110b7e0cbc33080b50cea4dac48291a926de3ab441d88b511622c3456b8707085a1ac430c8b1f26e2091c58e8b1724de0fd474d46b18da61a2489e86fd0b8e41f2330c473163203fc5188183162216fc1978473163203f408080f507a224148d4936f0d620ad441d88b1161e1c1c2168a03273218642248b1f21fe1982358c3d102a222e48cd88ba8ceb11cc58c80ff146116fe30d8a82885b10b407a83d10cea2412216c4731632040407e80b30c360f4443c9061151218942df8a8710e62a141d684512002140c2164675856a0f4427584731632040407e80b326b646a49b780d110761fcc38392bf0a96186458f8449087e4184330cf6d1f89197e09283c688e711cc32dc17d132d0ce627185230a8e1ffc3e287f31e621e8c194869906721c22205c4571fa5002e27185230a8e1fdc3b887f50f9e227436f80f900961d1c005845707161d8c205447387a2148c30d8473212e2a0a239c473161d102e053840a88e711cc30dc177132d11ce1e89081162211cc5418f2b0c361894519461b87a2138c29185470fe6420458880d1020e17be7bf8b1688e70f4429f9081031611cc54180b514620f448408b11065e138c29185470fee1f4c3f98f3124562c4c58a84bd1f4911ce1e884e30a46151c3f9908116222a0c7958ba30c324baa1edc2bd1cc10f469e38b1a86fb0bec1c84359857a0da21a2c52705f6200a19cc10b0572415c116836885df4d7c177900286670f441ed84de86632ed419b8abc862b066486443138626351c11e8cf68627090c11c8cf886230fbc20f430d93da204c4fc43098a4e1b1c2bf86e6858309443284297889e17bc30d880f0c950986342887484b3421c978401180220094077804884af44ac110417f817a298a0b0c11108d610fa0a8c3831eae0442065c1830195046e14b89b082271cac4d240cb830e044c130873b062605e406585f51efa26bc08d86030b82054437f867f08e6197c0bf89d312ee0584330417f8dfe19fc3f780f5207d046e0bc817f067205e472d87f31e62046c4b68979213a25f208dce5b0fe603442918311066648da065c17902fe0984089873b06260b0412b830d06b2032c1be825902360c244d7913d224e211c8ee411b92ba046c4e1430982f2396c3f98f31061225b433a896a8613396c3f980d10a46138c32d8311106248da12bc17904c2044c39d83131f3a425495783150e5a0c6c34186890d0e26bc18489d304ae270a184ce5b0fe61f7439e884b108e32ea08dc3311c12263a089c1871e3209841848f2f023605e49c9834512ee25f44b9897912d60b24089411b84c21b4c189814923463cbc4d78f1906121cec1a28f6520a230b49c9867f0d06046c72f831b0b66197c3308f252282187459e46618fe6396c4d8465f8ece284a1a2c2610da61cec189865f068a41440a491e68b3f3ee48824349834e06940de411b85820df4108811a861b0b0479a830d06b10cce418909713a909860c3826084f34a4c410426184c209e217ecf4126b509864d8826113690aae07e810109e64e5c35090830b1e3af475780270e2e0804929821c84c30aac130852705fa429c3f980d1268e48da130c261068a0b04358852705fa429c33087f285fb149c17e831182fe4c8a17ec261068a0b0435880b502fe258c4af911f0f150aae130831105820d24399837d04b2167a13cc17912d109860c381790e42271c3908b3b0e420ccc18882c106b61da43c1878d167a09843a0926306b213ac18d82ab0d260b4429385470fe63cc4363870701a225ac793935b046604f411e8ddf1b660b8c6e782fd04f11e3629384eb0a8e1fcc79886c70f191e5e07c80f700151e367a1896a8f171b1c7998f428f0705fc4a747698e420ccc5a04721936205e43b48721153d1dd60ba894c8ed31dd43b484eb27b11da639087688eeb0ccc390817915411da60bf8179128d1c8699583330e411d9e500849d13ed0cce4d8817f02f23c643b3932b136a05e478c83328ecf28dc4e384eb257e1fcc0688a8d246a2cba199c969066626923adcd93192e076c6a74751903208323a5c53523324652178d0cb083909fe0a68ecd004e0bc413f887e8e7b25a44d989ad243626aa38bd2e3034e069470042d7839a3232160c18302f20b02165cdcf05ae36ca164c5250fd50b060c382c1059605fc16489b10e2e1cae8dd89b68e2f254438b89b885974974165471f88b626aa12bc609141e25dc42c885713f60504087825702d241fc50246759f6625f2165c179030626d40c1818705820b2416589a3134a19d44d8471792da4dac4ec42cb8596253233ac33312d10cfe6e18dfc86630cfc19846158a3a10721bcc44108860edc77f4305808a1852164c36f06f20b243698149060a0bc433a92ad0582395a1bcc2c906f23d92164c18705911b3e20c82208593060c16444a189ce1282164c9b102f20b221a0ccf10dc633d2164c2c10d9e0d0416486cf1e321c5c0c1897a8e2f02d40c187168e37489444e471789d61c5c9b5852517e9) (ReplayFast.packedGroup 6 0x845a78ab1022200845a785f525f504460108b4f005b45d45ca4021936600840c18b5e804326cc090802d171200840da80f6804300b45c488ed11e20b440108b9523662e5c05a832f16ee188c4829063033900b6016832702a20ae42ae8b94805b0d6c01686e1022203da016cb9523660c3c89e84ad172e02d402280f5065e1ac448282bd15cd008615c832709d6041c72d80210a5e0da44828fdf0fe604fc068802d25d10446088801313662d7c18580b5172a054459e8527029214fc4778107214e1fcc06881b517121244279929f01ea4d9415a82bd15ce096c155908306360d342c78167172e1d0c8c880b30972403409785b5189a2074121823f062a340a0dac0b516ee4d0c8319365033b2dac15e85c715cd054607b80df148e0ae49a19364824305f45234111948e037e0be89b281af1eec3e180d11e9e4e6c0b340c58026066485c4073992a36440ed8d4c80e30c2c07b402580261bfc2c484f9263100862758107064e0ae49b6812c803701c487c40138706004c89e802080274fb400980731096054400d8b7312722494274819c8043212c0a888db10960094073838323ca470489685651096054400d85730c1e037c0888025036a4fac29c857700420a7c03c80c50e861c3435686b702421c548f9880702923a4410681191e36077c0c94073804a212c0888383070e0e14235920101ae3b92009d3ed0932004c06f86191096009412681510036148c03989210a8624ca0e3c25b01ed01ce271801b033a23ca009c025109605440888013070e01ca0cec0df0c320094126911708b64b920b0c3171fb9037e012884b087e037c223407389f6480406b8e7c804b06d44678025003623ca012c025109605449f688db27d60be4425884300e613a42aa817710f901ce22d93eb108615243fc881111aa212c0b0861921f90096425801b0c6e15944258151003615cc039860f185a0084106819d0aee0094393828511e6094c00282cb11910676425801b02a215cc2b2860f02ee30b41c1913d036a4fac48d891912222214481891508b60b2485587f31e621ff484e8867123a1c9c36685592359062636593a080e715cc0108073043a08340a481110a72124c1c3884b003618dc36c852080e715cc010820b048d006e0888c51033a0624039801b1096326c0598621243205440da8919110a24441a1884308ae43dc9ad41b58306212a0cec01b109618840c1891c8313006c425819d10e2062448c419d80e6006c088884b0c4248642378539070605440ce91bf225a06241ab88fd122246dc22b8e37067a22120cec84b0036060c43340738036212c2e08183121d006e42591c30c32188490c85c10706006c4938887125606747958869225a249200dc84b0c420c6400d817d10ed006e18c835b10960cb400d81b523861864310921902a201ca0dac35b06320444425832d003613a48e186190c42486429c884308ae22841ef88610d3246fc4404073870621ac444912d1e562dca00dc5330222212c8e186190c424864237853907060094010856d003621c444791bf225a05442168901043e071c1ab89371262043c385848f0716139441d8d9d1c6e130c0da83c100e632a218cc84b193602cc8e186190c4248642768319065a0f44447935b0f0220f4383842d8d8e1b2c49f8c2d12150f46425832d23861864310921900260094010801b033a054444488430a8e1fcc79887070d8e1b2c4498c2d11050c664258c9b0166188490c8941112e0544195935b126a0344421845726110676275832f26de46a441d87070c3210fc2238449016606742a543078d8e469a090c1110a721ad43568120860309b46ed4291862e03da123c21d01ed087e48086991281064e10f80f78cb6064c07b82f9048e0f445908a31161e422c1ad831905223ab415c8ad7161a171c8e38b13150605041c8888b04a62c5c8a98b1c85231c9c07b82f907a214ec3668f9d20aa0c6c79d8b1909221a24256913d1d0a1bdc08081590de6105c81e85c10bf5064e4cb861b085a064c7cc8a3101ee0c1c58882f926f20f420c9ca3107a203dc1878b1f0a4e0be41838b1109d61cbc2aa8b1c81ef03dc32d8a3081ef091c590819302920b4433086d901ee0d340918dbf0522005400788ff24163a82148c19301ee4acc1a6861724b1064e07b819316220a442398301161d11ce0c9896686030f442758f7d163e11cc95f429183262c441239088851b1b3439393c883272c3c0c983d1051a2c7c9cc85be851b2c3c1238b2107a216fc08387e701a21fcc72d8fab0c2109de3fd92be83270c7c587418f81ea375207dcf691cb503de4cb8b0d21022c441e884eb02160ae407d8e5b1f9a1fcc3fb87ff01a21e8c3b887c521a60c047c6861b064e39749748369027e17bc0c780f70059063e0c78193051903de9e688bc805b012c07b802d0f46042c3a787a1045609dc14845ef87a2420458883011f1a03ec2f7861a8cc3066c0cc88b70db20bd22f7d081085a2c3c1e88e5b16221fcc068810b0db246c42f7461b82ee2a0a180d08101f605dc54183d109d62c4472d87f70ee2434c07b82b902163f3401687f301a2431c47b8e5d25d20c0409f804b0cc21ec207dc17715062c648408b110572042c1e884eb064e4db4482812d005a186c58f92bf1e4e1fcc09f813d01a203ec974876d0096198645788b30e89))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fc279929089df1d040bb815b095a26d2187c30f09de05dc4da44ef8ed2057c363875b09e61d9c17c84eb09de19fc948476982ee26da3b3c17502ee25323adc6c30e8301c40bb874102f2269a3a3c5c300591d060ba81770e821d1c3a7c4e309d6290a3a3c31f0e8e1d2e12792c50b8625fa3a3c2f920e2148c4d7474182ee2692361c7410e8d12ee354853b022a00842e184ff058e12ec39786272152170463486c323791d1e1ba8a9b0522445450d8a91153e4d643ff87c50e8e00b4038938d151d1d1e1488a9f222a2a441ba8a9b14364d643ff87c505f2170c8e98a728e8b286c3a0c17d12d11cee5b08a91147642b45a14733936e12dc4d346558caa06aa396d28f0099152e32991290a951cae24a83d08e4315b40db471789e6475a0b0c69b0d3e0e0c14f86fc81ef058407b468d8d1a03da009c01301ed0c5618a80f684f309e407b425784ae03da182c30501ed09fe13f80f68e17439407b46cf8d9e03da381c70301ed0afe15f80f68197032c07b45f38be603da153c2a701ed08d611a80f681b3036407b45c98b9203da2dfc5bf01ed16a62d480f68e0b43cc07b46f7a12603da379cfe501ed1bbe69780f68a83150407b45ad8b5a03da35bd39301ed1ac682c80f68d334ea407b446388c603da34ad22301ed1a4689d80f68ceb4b6407b466b9dc203da330d34d01ed196e94f80f68cb349c407b463da1c603da14fc29f01ed17e62fc80f68bef17dc07b41a5834a03da109c21301ed084610880f68407080c07b4205840a03da131c26301ed097612e80f68c0b181407b4221844203da305c60b01ed182630480f6834f069c07b41a9835203da10cc21901ed080610080f68c774cdc07b460d8c1a03da31bc11d1fa9167e2cf80f68c47420c07b46218d961d2a30dcd2d0e2a349230bc3f507c118461f08f5a8c1f03443dd8f728c070b5c31e45fb898e136c26c91bc8beb16e412d43498bbe096a158c3df0561004e00983488b3f004c2cf431580260c5213cc01304f109fe009827e857f004c15f414b8026052a2f9c0130c750a9e00982a686e3004c1b84269802609a20d8c013036117c600993168093004c02440af802602ba2f7c01322711726009887e8b8b004c87745bf80263fd22d4c01322f9133e00984ce8af3004c4114577802640622bac0130b5115ce009909a8adb004c7b34567802617122b2c0131d3115760098d088ab3004c65d4541802617ca297c0130be113960098fca8987004c85144bb80264cd2254c01320c1124e00987e284eb004c13a447380262f5a223c0131ef110fe009930e885b004c7ec41bd802606f21f0c01324250f7e009882087a3004c82543c180261bba1c3c0131d990e16009907e8707004c7dc431980263c4218bc0130fe10c2e0098f5485af004c7b042cb80263a82159c0131cf50536009814c8557004c741429f8026397a12dc0130af1009e0098026843f0efc2e4421b8afa0cdc560416d8026137c057816d1ce9077e6e68d41093637120dac75b10be075416b415983ce081a095c5210b164072090c01300424e8a046c60301ed008609088cd036a0234462815911f204ac43d8141212e215429188f511c200841ce88628043008404688c502b223e419181b5025621ec230814110aa23d40ef82b5212e148c4708f910d221cdc7eb412b811a23140ac88f9064606d40ba886309d6087c13b88f5036a13ac04688c502b223e419186cb0042077c3dd87bf0f863cc43b88f4f097604ac72d80f5095a23820efc199032a0d941b482f9049a437407b4159811a231401081b502b2077c43d4159811a231401081b5032a086c47a81590e9a0d14431824d056a1cbc2e18c37176e226210dc14f0041077e10d8175117e218c7c688f5029f4abc07b408d804201c407b808d0cd64172046c021033249dc4234021836a008414f88c5029e0be497181df063623e4046887b02ea196443193d3117d023601088c5029e0be40da808d0aea06640ca8567016a183c0c9414f805a0084462829f036a053c43d808311f20f8405a88d8829f00b401088c5053e06640cd814f00f623e2041c07103bd008604688f50d9200840da802d02ea218c7c688bf043623e4191825a804302340da887b02b20a7c3a68345049a0ad4010886304aa211c44c808323410a7e04688f482b30c840da939911e9023610e8159011a06d447c802d10f6280c84b845b08aa1174291884711b2237446992df11c1096e10f811d0d424824162889904a2007e30e801e843f05d4431819703360ad415c88bf023a4eaa10ec151118905660bb8846811b41542b785750c72186439380df052244942f380f725f206d401088e111b2094c271845b0119037e39384ad051a056406f4151861e054210dc6a9032e066c1a8811d0565082e162826c83bf1b6498041b591ce0614423419d843603da0a8c6d3260104860c18846805b008494a8b8e804326cc090922116be05445c48177153a0084016832b169e2e5c9cc80f7172a0c5c14641519cb626cc3f980d102ee2a740108b4f246a0482088c55f221d037e29d86cd09220a343449033274e3ac418b84a8805b00845a7802d002600845a786cb06760504477811116be399c84b8a030ede1494291854108922ddc5c480df148e041c9b7870510762dac89e84ad0e0e114402280fd0c3226cc9da8b808223) (ReplayFast.packedGroup 6 0x9742e18ae5226a0af40b18a44829f035c397817302c6485c0a7802104bb09d473c414f80de053c5a6835105f631ba0b9c0d702e605d40c085c315362cec3bb8b4d0db209748d88b7e84bb035c59d8ae50c1e44320b9c0d7004205cc361818516fe2cec522872f0d3a01bc0bb8a9b029e0c9c0a48fe30c32189c315825d26b60bf43bd877d16ea1dc43ef847b216605741f380f5086212c47d042fd81ae00840b986c3030a2dfc0bb8b3b15360c9c52282fd08960c962e08b6885fb035c01086c3030a2dfc0bb825d81ae02f454d41738d3a035c4a689b108ee4a2c0bd8735250a26ac4d68969135202f4225414f948a2a6c90f8b4c81af053c06b817502e60ad412e893d05fa0c94275894c864b369c13b89a484bb035c49e80d723de053c4da80d706a2097417d806f0e5e31ba12ec14f134905ce0a7825d134a0c7c17e814f04ba4adc17e814f01ae05d419292bf0ffe1f141b283e9057205cc4d143e981ae05d40a7894c864b13a4275830d8b8228f217ec06f0cb2053c4da426f85723e1212ec93d01ad053e0bb80d682971b347c486f8821b09742a0819d0a9e052a06bc10d029e0fa4192802106b60cac17e83530c5e109405e80d70e5e09bc1868d310a3617f406780dd083d035e19580bd01ae088c59a85c31ee62b7a317c10d06b6053c1f4832505fa0d4c195806f0c5e0bec3978e1e8c5f2d24397862f25cd0bf619586d9236202d437982fd166e2904275936d21a61cae07a865a85fb0cac05e8223147e0bf49ac46f3816a1b648d8817d0cc326ac11189ac821b053c1f48325021a0bec90b802102c628e408393590fe603447bf8b490d862692086c14f07d20c940868163004201bc4a686c30e5e485c52080bd044634b451f80dd0cc104361959399021a093c90b86eb8b862b6a192c14f07d20c9490b8163151e360c50d84eb258e093c2e18a72864b1cbc0a7806f151a0c9437581490e8a01bc9ac84eb0fee1dc493c90d28dd70d6c9c591e887d32a7c1f48b83004226d4361c62f08de294a1f4c06f04462de44da80b50de5088e1f4844d065602f41118167174212fc21542358e4e08d2351c73120a519d629291188c6b13a47d2460380421caa2fdc4d30bf5058e90b8162804b1ce40124011803a0042104c20903390d260cc83488b930acc290452fa2b63faa153c609054d0d3e351834e89ab4b8c2e444cf89aa133a177c0bd0c4a0bba225c44b26b511f629783830df50e962e18185030225341d28c51252e06144bf873f030a11f4301832f0c6a3d349ad82bd020e19d427680691f6a1dbc3b984b90faa109c7d7467593ea1adc4e64635857a041c3bd87711f6a26a2301c18518a21b1c0bd818108ee18d44b989570c0627e231ac73f030a05ec628847d0c6a1b1c25b8839135918de1ab90348c6b05ec0c08c5115261b1c4aa89ed0c07041c31a45b980c2009a2d6c5ad1d4e19d22b9c605084515966538cb90dc632d22a7c1a5044110fe1f685fd087d074664c854f03a23572277cd9f1ad6073c65544bb8c1a108a249cc13182214821a4c5a1069104ce2c68132844703443f9877d0fbe491c2588ff082734b841118138876f0edc32386491c9d0ede72486451c950e7e00e801701a605dc91c408f877e023a1c8c30b1fc50c5e16b8724861f14f431b430d8e5e159217cc27118cd0b7e8b88e54853314ec14982991ebe448c2df42dd8f2207fa055c03701550a4606e818a84df1cbc803407182fa2912037c06f06ea01c49548a4482c705f425d407180de0dd40b18a9b01962d7417c826f00e22d347ca82bd15ca01bc1ba80cb16ba170c939426f80de0dd40b18a9b01962d7417c839100e22d320b1c37512e201be038806e82b713ac504406f8522056c0b18337019601bc5b09399267a28ea0bccb61273228ec27f817d0b8612ec9dd8add16620d4c8ff41638d8605dc0b141738e5e49340b98ed1206218bc729416380de269c0bc86c282b701bc063c0cb168501be0ad806f0d860be4063816304de1d340868071147109be18785c302c6031c0ad806f0d860c349cc824f1451058e063815b052201bc36182f9149201c45a8919501a21eec8e993330e8e2ba2063c29126a6056c03786c305f2058c3f987ff01a21eb43e2836704de050436480c684df056c17c81630ffe1f1418b836682c7149c03786c305f2396c0b18f1d212e0b7a0b1d34502c601bc36192bf096a149c0ad802105f20c5c0a086c90fce1de406887af1e423d4c16e90fb005a09bc33f8492862f0c342e1830f84a600b2186c071049e2b6a0b1c06f0d864afc25a8e5b0a4e056c17c874d06ce058c3de850b1e421bac16fc67f240601c45a5415b80de0cac36140df8d921d340a083211cb61fcc06887ad018f3b8c11282de80df057c3ad830f02ea0d6c01084f300de1cbc2dc857326a21a1418b406f861e037c01684f3028614f4010837502b605dc7ad92c50cfe1a2c342807100de0e143a080c7076e3c0c1cf811b22120c342778b46876f13cc7ad868b0d3a124405783b1076e180c7fc47418bc6085c16b883f0efd01be1ba806f134a13bc29389b489df0be42a487ff0f8a4cca186c2f90a4a15243fa87ff1e421f149088367063e2d42037c45d00de1154186430f82be1d6c0ba876714960c3c51c832309de0be43a088268ecf13bc9ac87f51e421da417c933f0e83)) (q (ReplayFast.packedGroup 6 0x418c07a923a827b061401d40d780e200ec00580d7030a2d7206bc00b00e22d0c0648a91066e01bc01080d716c6052c397817881af01c4005813d01ae2d6a09ec00b00e2032401d806f004205f44a1873a81af01c40058b43019245ac54840c982ee00ea038c1830077002c018c0cb134d002e32080d7001600c44db8071136a00ec1fc80c9027a02d44b4413d8016035c4db832d001601c44da803102ea25349ac87f31e62035c4db803b0d8e118c8a289ac81931b1c293884510922694191909705f615fc4b490fb269205d44a6935926ee1fcc34986971e621e3c383403b8062002c03889b50a4e035c4db8845109226ac01d89a50646425c4b48175129a17049ac9377215e26a43fb84bd0fa618d201dc00b135601c44da8031011a1a8401d8e5b24522c8c4d7894d247a113408a923f135900ee00580d7136e00c403889b5135600ec4b488550a120524293806f0fe61fd45d184b90f9e02cc30c900d0cc210bc7cb89a923f2032495a89af27c21272064c03100160d6c494803b811a002c35080d7136e01c44da803100de00840ba811d06963e3c4a680b326b21fcc3ff87dd1e621f147808d7f135a25fc2d880c9058a1a94156827b007501c6046806f004201c4018800b01ae26dc010806f128626bc72d87ff0f8a25342e18d7f12fd01c61638070824f2e0c17d8b48821b0d746f141098eea25a207dc4eb1ed24d62046c03101ae023400580fb09d217044d440fb936e268c9ee89b4816f1a2c901408d8e6e0084037808d0dfe1bec36885768063002c01889b080e31cdc2ba85af0ac215c423e403b828613540d3810c8063002c06b83a5136d002e06b8031007600c4084800b029201bc01083a5065e01c43d9847b17221b1c05b82ef16fd02de7e48629087d01c6018810902fa0e945228107065e002c010816301ea01c45c3860101fa04045c880b700c603ec094876f01a212e49ad86190166038c05e90ff16fd03ee03184b309da3ff45b48837010e1dc457282bd024d02de2e0800b074a00c40388b8702fa29140a4806f16d2170c1a38ae523ca0af403486b30d763282038c031074a2dd40b180f5021205f452284e700e21fa43aa8fa1057a170c572407193820c92018c00b00de01c40b180f5006219fc3f7817d01ae03ec5258a43065e18043458685016e292207dc00b00e202d413a816301ea035c38d82bd05fa002c03880b504ea429c3f9816301ea1b74031871b057a00c433f87ef174602cc07d8b7315c6099411180e908de2df207dc00b00de01c405a8275214e1fcc5d180b30972186419781630062008430080fd02021a2c34280b7245e05ca05bc67f0612179c131824704420c542d892e080e300c433f816301ea05f4005817701ae01bc0108aa1143613ac14587ef0fe61fd43fb8a991e623c843b884910c0213cc080868b0d0a434c54f8a8d0a4e1b1c37385e704c6091c13c8277062a1aac54b40318a7e05f4005817701ae0d6c1b280310c0202dc50d8a9f26b21fcc3ff8f310f8a41d4546919100e102de005803100de02d48f281630b82098c182403186ca058c07a817d001605dc3a78031016e02d413a90b1166a2ce483185c1166502de3a78a1b151a03ec54c403182fa1d3c0b180f502ee01bc0188a990a46396c3fa8e77093e17042d691b48063002c43a817d0e9e0d940b180f5016a0cbc13a85470fe61fd40688f3109722e8c73b83db0fde127c2c18031147e418c186403186fe02cc30c80210dba3efc9158031027a1a4c2e080b708de1fb422183f30be902de1f4906311a202dc5b343e991ae02dc5b843db86ca05f4197816301ea290c48282bd0b862b8a1b2c16301ea05f4005817701ae2a8452580b504ea1c6c15e82fd8b862baa145ce5b257e2a643008a9e84ef05dc06b8aa10c4a4904005806f228a0a2c3638545153e1ecc54a4173801602d40b9427585921804884417396f2088c5c141638cb6002a0a7c06f02b904260bb80d7021101c66bf8a72807706145c9400b8b86002c0bb80d700de008401d807102fa286c525814106421b2c42a8f3d1492148c4a18a4280e300ec03880d7074a0fda084caa1074a2a6a01dc185001605dc06b806f02122a6c5508a7309d6481415e8277153e098c046863d0e6e00ea084c06f0dee3d3406887f3064201bc0108109273248a48538b7912860b22084cf4d01a21eec0c280d715ca35fc5c9400b82ee035c5478b5306560e945a6817d147213ac083936d029e2d1c91487f3174602cc0b1800b15b60af412e812d25062d12005c14f168e035c5a983a5169a05dc547832b02fa28e40b9816324521fcc5d180b306b6002c5a2847f24f5002e0e48b51169a2d4c8d485251e7a04fc09e850902764dbc41d922b0d2e1a4c25e936b165e4db427588c3118e01bc0058b4b2322057433f80f50612042436e85ed0bd24362005c45724521fdc3e987f51cee13ac00589c10716197a12ec2bd1f6905ce06b8b53074a2d340bb8a8f02fa28e4083802109ca2d2c2e08b4507b61baa0b1c17d147205dc54780d716a60e945a68461065609341328d9906d1053e010814f0be62d420a7c0d716a60e945a68177151e0cac0be8a3926da01bc293885526b204ec3f9815d174603d4059889d0dba0af40318adb04ca430206bc0d700de00840a7814b251a2e420a5c72f0295053e06b8021029e) (ReplayFast.packedGroup 6 0x34a21bac06f0452060c6948cdf06de359401a83650af61634711836d194a073c166c2cd06e30f0c200875d23d90d9611481c700de08a41b2806f030634a462c8c57001608a40ac8d9706e2090c716437180de0dbc6b28c5918ae002c11481591b2e073c66f81831a52206c1df8e3123da1acc3ab8e2f0f0a4e121b7c06f0016315c62c823f1b2e060c6948229015208dc6de436d81c208a21b2c0e119490b360738e26845301bc0058c5718b208a46cb823f049f01bc110422980de376c0c1822b1a51060e06e806f1c6201bc7138cdf06da388c20080d50846060c06d8247013a08846ed8121049e191c12882531c5a2bd48aa82290b420b342c7854f06c9093e0378e271c46100465283c30016315c62c8bd3049e08fc001872d1b2d0db603780db1c4e376c1b68e2d0c8e09d21b6c06f01b608842cd8047048e027409085df22aa08a40618ebb0b4209fa114c06f01b6091c6ed800b13de3f6c70e82291b2d0d96061827e86b701bc3368e30869f008412d434780de309462d824318710c9603786fc861b0efc7a542df9d860ea20f7c1ef054903ce04b803505bd028605080f28613478c1c28fda860b31dc86a42fd839e36b2177c0430e510b9e2b58563070618ea012c73906ea0b1485a802485cb09d436289b085c3217442642cd8bbe3aea156c6850d160f84102825a85472bbc5158af9262629e214cc13508023edc706429789d63daa14ac1cf193d0a2e2c68ed481e703cc106428186161c9213cc34d256621d41a4925884ef094c13ac00b005909ae0378ce284cb1b1c2f5829684c70edc6f98df70c8637ba105c357219a3aaa0f6c5df062a15b478f41eb8e0a1834817402586ea16d401286830b3d068601086850d161c841dd825a833b0c6c80a8aa282df0864508822082571b8c2c0405d80be01749e181be824306540cc819c822f0d0c17740b189f23dc2048c30b0e3900660c38091030a0484010800b0e620dd400c8e850d0a02c412d85ef04da18c42628e8703da064a058c00b012206142da826c803302c4090868f003102c6398812100420dd436685cf0d063c5c2cf4019824200642af90d6803300640c280b1025605bc15a8117134d05be0bd802106a60f0208bc019022d04ae00582cc822f002c016817b030206140d68969082226b2058c01901220614010800b0e6209b431c82c51a8a17ba00cc731220213e40bd8091030a002c34e912101621c8c7f1801903d6082c1a940b18e6202c40b7910102f606040488185024200840058375086609b40f681a11a8a0b1409586d9022d082695b89b4822f064c08b9268825704ac80341a1870a0d3c0c9412b8a760d4c0a4812a812302441ba81a1044107ae351851b030a008400587311a8a11cc2f785a525810686090859903421cc427c8553012200840058375098607ac2da85ef048e06ac21982e483d704842cc87310042130c35d84f90aa602440b7800b0d3a0dd468f82470ad617bc76b81ab00aa39c20d0c7310a2e401c18d93b91882061400592c5030a09aa0b7c3751fb9024604880b18e6213e42c481210042002c89090cf0d061562048c1210d760dd40f5821903421cc427c8553030a0084005853b078202c4243841505ca0b9c1b885a70b6a43540b78181012206d44c389651306262c2418990816300841e087310a7611c423980a301621a8a0f5c12100420dd40f586d50dae0f44970926883d71cc400586a31e2e13120d6c94d020e042c4b541a18e624ee409080210b42237a090c185024104f63ef8430824306842e5802100161cc434e84f906ea14ec13181ad024207c42da85bd058a130c16b85ef04ca0f4410484951ebe0a0409e8017003a0ef42b3912103d509962ef85d3033908263988021024216d42de85ef098606840f881ad0b96002c27c837507a218e47af912105c607ae867819c824306040d6826300161cc434e84f904121a8c0f5881b1e323e642b08563024108260d6826300161cc41ba86d90dae099439884f90aa61b5c36c8517035a098c0d085cb0042002c1ba853b0e320dbc104827504ed08261b7853b219e1c4c14c8d7d21a907ae00583750d46206c76981eb0ac2082213bc20906a6163c8ed42758a7605bc10490d50b1e17ba132d2e71da607ac10441ad8342002c0d642638342008400587310b76171c261836d0d3a002c2dd85b3004211cc39884c30bde098c2e58471219e0dd412342639d0e159c04e8e6c822701bc6ef408d8eea253413185270e02023408989a312d200b405a871f09c1098e29386c70dc20d6c29f8701096e15fc35082c712d2002c01690970e86269487080b50cfe4c6a0bcc491092e493a0b9c2a3183230741ff8c1a813701bc04d41638c1a107a052c0a5004d052e28c814f0086171c0d7413d8d82137c14a82e081af05fc51140c99fd2263a038c4d1099a125c2dc403b898e132c030400b81ae01c4005803b0d6e2d8201dc00b00e200ec0648b63030a2d7429380d7004205dc0be8a911476429c3f986c3242e03445ac910d16610326038803b00161b1c064848108de11ec5ae8b590bfe2d5a064c6c701ae01c401d800b00de008409e8b5d0a4e032454880b506862d5c9ba8b5902962d6c0be8a3b214e1fcc068914126b618640598445088648ec1dc8616829717040058071027a2d740648a9100de035c05a8b5716aa))) (q (q (ReplayFast.packedGroup 6 0xe165b6872716da00642bf8b690b5e094c5b684810bce00645b4864f08520e122d7c455070b0e145b3459f8b3e2a4a0c5c0cb031514c63228531135d16b62d6857b8af628f22d6c59f04ea2a4c9b885a9a5322da22cfc1771351165e12a8460860f40dc19d83068aff032c5aa457b82fa26a22bbc177152515d608582b90a5600b47c592dd0bd61424285813f0f761ef43df80d10f9e3c843b892e90dce434c05c840f89361e5c207876321750d8e17d87c704a60d8a2b8c51b06490d6e0ab826b08020d6a2b3c0b516d1091606582448acb0d2c246410f821e13ac15c919c8ac713342fd43e987d24242155c149055515865348acf1e9a2f0a2acc0cb16b9134634586850b6a0c5219ac0cb200e134419a45538e4e0e12230c32f08c1153e0658ede88c311841b442cf81960b3a2a2c53b27721c74758830a870b4154366848106da16443418021070915060108015001e437c16544e58a3a053a1a9c38306d90b9e0658352826b382c7098407026901be03782e685ef01bc17b44e180de49fa26ac06f10a109e6037827882df01bc0b741eb80de07aa105c06f041513460378eaa846b01bc11a44cb80de1592261c06f0c6d12de037861a891b01bc80b416180de0582245c06f0d610a36037828c890f01bc82e448180de449223fc06f0d1911f6037859e84af01bc12b41cb80de072a23bc06f24b10bc603782f088e701bc385447180de1b3a0ebc06f03ad11be0378702857f01bc15f446380de42f20e2c06f038906c603781b0805f01bc017424580de091222bc06f0be1099e037826681b301bc06c444d80de207a225c06f09a910fe03785a8886701bc865443180de3562217c06f0c45109e03786ee85b701bc16d424780de091a208c06f19990ffe0378d0e815b01bc05643f780de4e521f4c06f0d290f6e0378690878301bc81d43bd80de49a21dbc06f26490ea603792e2874b01bc8d1437f80de31f21bdc06f21690dd603790c486e701bc47542cb80de0b2a155c06f05550dbe0378c3a86db01bc37c436580de336a1afc06f1a4d0d6e0378e24860301bc65142f580de3882179c06f0dfd0bb603786fa859b01bc695429d80de317213fc06f1981064e0378192848301bc644422f80de3152114c06f18a5088603782f2843301bc6b341e780de37620f2c06f19b907060378d62835f01bc613418780de33f20b8c06f05e9057603782ec82af01bc71541218e9200b208dc3f124d5032603782188117051c9a74089869a4f12036c66513dd017e15c8f0a80b301bc990815c800b01bc002404f8db220fa003d0251efd00060378001000e1cfc718400780de000402f81870032269c003804f1c3a12dc195897c809f001c000818700320d5403780591c5a315c62c8001029239fc00c8ef0800f05ec000c0cb00de38c402c8e2d0cba01bc02f80010392269c016825506010006037806d1c620164716805f0116389c3318001130a263c4c489910cea1fe44088bde800301bc02f80591c5a38c4036808b1c4e013c6948663000e062c24683bf0246022465280010eae1d842ee8cde8117017c036808b0236171c064408b80de38c402c865d1c59001e0ba8006809f198c878400780de38c402c8e2d0cba01bc02f80071c62055c110808b1b2e00fc1238ddb024201b402c8e2d18ae31640d781a7045634a40b8804f124602748aa80cd04fe430c3198742835f0dcc4c2415780de0164716866500be07dc136400780de337c02f806d1c6201647168ca5035e3594110866502ae389c08d83bf000e1e248a7415780de01647168e310cca00ac02f8667091a34a41df8156835f01bc02f824500de337c652802b028601b471880591c5a315c62c81af0ec617740538d29013247c46de870d22aa1b4c32e8742835f01b403787590086329466f805f1c620164716865d035e078c6cb804d077e123408d8e2680db01bc0e080591c5a38c4036805f0b8e19744c8898f0d6636144d78e5b0ff22044325844908aa3f244c541c180de01647168e310cba168403681c90d7e16ec01081e503821d0c1c18d0e838301bc70180591c5a017c38a8e1d06be0c02036c06f1c620164716805f00da072403781c1091620141368220838301bc3328663044220142b9406d80de01647168e3100da376c33283f90b423bd46b28cdf02d700d40b5406d80de38c402c8e2d00be315c12681210b42197411082470916201435985bd1d4e4d9c1a4815505ce1d0c386852e80b301bc02c8d97038201bc03680a9047236f202cc06f03ce01647798dda80b301bc0f3805f049a091c02c823102e238720f3c06f00da34a411e8dbd015208cc6ed41e580be269a0e0c22d1bb501b6037806d0306376c7798d9700de01b4120822e830701bc126822080db01bc6948d65044201b40e0806f0cde017c32b818283830dec718409f877e165a036c06f00da329469481e5030501b60378d291c4e109c30c809f0b1a01b41df835b2762060e1218d96813f01bc66f8e2700be388c211809f080239bc4fc406d80de389c62b8c590b1a01b40e481cf1b2e0d6c103406d80de34a4213861900be315c62c82431b2e079c14e820680bf01bc1b78d650452315c62c83650abe0db465283751b2e079c0e081c300be060c0ed8e030d8201b20c1c06f06ca08a40c1836f06da32942c68e230af6337c6b28035059a) (ReplayFast.packedGroup 6 0x18642a989b104ea26b41728f92803f269413a801f011202c62e38344811302244db88ad0fe63cc484e4089811226c200fc9b7011200c44d88275134a25fc365832304aa02c44b48175129a252400f40b180f611848b582bd135e0e744a64089811226da049c60d049d0226233800b005a00c44d28181129a29747a6407b80f6268c05880890126048c00c818a8163024c4b4808900620ae4049807b024606b44db8329136a41d441b87a520ae1b1c796822b1e5102264a6809312d202241228031136a09d400489a48113052404489af01fe053a044c245023a002c05a803109c626d413a89ab258a116c2f5854a8103093c92a80c880f702c404083cf006201ec7a6877b0fa61de479089b505f60064005802d06fa095404489b712fe3e4418385c7096612f42988647078a0d1203dc0930102002c0168031136a02c417d801900f625f2058c09312d2020400c89b7006202041e789b501be26bc273852b0112002c0168021134a21d408a89ab016e196c3dd87e501ea06cc24f82c50b6a0e2405885bf0aa1037e018800b005a26d44d280df135604562f592c5210e1874407864c81bf022443a808109f23d6c0aa8021079e14dc05b85790f7616d40d9408d82761982044c081003226dc33f808d001600b404989b512d226ac2968088811b19fc04689af0d0a1a2c24880210062020400c83cf001600b429b8093136a02dc3dd882512d2197c0d980df041205242da85c481bf3c1c1b385050dd245ca05bc0d10062020400c83cf001600b404989690cbe02da046c031010200641e7800b005a024c4da852b12d226dc32f80891356023406880b7897226ec9ad8619268226b2046c9b50062020400c852b136e0f3c3f2882509423c1c07a865b0411022636385eb2021020600589b50062024c0c58123136202344db80df0cfe00c44da89b10a4e04e4049818b00420b1c08a86a10a760ccc95f87f51e423d1c12486d9069a4acc23b80891e124994757830904f602dc4d787ef01ea412404082be81bf00c44da89b10272024c0c582c7022a1a8485492030b7a18ec2d889af066609e406f41399362024c0c58123006226d404689b7006226d4350809303160454163853b06664afc3fa8f210016149c01084ff04da0cbc33f81391e8e09241a692b324ca47142d588df049d0cce27184e9135e0d14248912d066613d2197c00b04da00c44da80930316480c4d784e3065e037e104824901be25a2197c53b00420b1c08a84ff0d420d349598279238a1794190c58f049d092601889b50a4e024c10489d50aaa25b2122c181136106ce018832f04ea0c844bf411d92d2024e018817b136226d40ba894d0126033613a93590ffe1f149e64093934600c4049817b02ea0912049c6a102ea253433389b50a4e06cc1a8831b11824d643ff87c509d604740a1853d0492100c20886d925660fdc005827b012618640db8fcf020603340228275258a10ec21b801b083a26aa201c17b06d7002c142c5b100090926142824886a313ac3a5907084930cb412442858286100c005828520620ad4962836a850b0d4429e80ef050a20ac73286791d6a40b2124c31f13b106ce4da82fb0cce05d408e863f134a26dc0058275258a3e3c1a58f99049206cc35f8d108c7f25349ac87f31e6218fa333c17b136118fe31f82748ccb002c2d8443d9f0a3fea1d8c10709d60af48ce429987620d12124c0b30d5214ec95984770c3207f421e824926060a62331cfc70689198607a814e870b112422c8450853322b472d83451db226ba004c385001106f610182010379033e0c2817b1b5e033a09ac299026905ce28081728197032c8b042a381960a8a0cec0cb0339082e065820a8987032c26142f981960be2148c0cb0521197e06587328437032c10d465d81964b0a198c0cb0661117e065845e8afb032c2be4435819610d232cc0cb156d02ee06580ba8caf032c8c8464f819645a2098c0cb0261190e0658d1287ff032c1ff463d81964c1a31dc0cb232509c606582708c73032c465463781962bda317c0cb113d18ae065891684db032c136462981962e9a313c0cb16b1188e0658ab88c37032c5ec461781962eca307c0cb14ad18060658be08bff032c5ee45fd81962f9a2fdc0cb17c517d60658bd48be7032c56e45f1819629e22f6c0cb15f117a60658a548bbf032c52d45cf819629622e5c0cb16c117060658b5a8b73032c51d45b181961d0a1aac0cb06a916be0658abc8b5b032c55d45a981962aaa2cfc0cb157d15fe0658a908af7032c50e435781960d5a2bbc0cb16c50f0e71c83c31c79159e0658171044209f41ab43b7876e39322a1c3df2379142e27d9380837f065c0df83df1d9d1406248814b1d4d02160428344896f146c176442b86320db209ec32b017a115430f8b9f02ce05945d084bf0a1210aa08bc1170a1602f408b9047214a141c3be84bd027912061f68451a0d60d12003c0071eb90b3625b82cc86b3187c22882c10a86203c28087dd22210d161a2827484df09bc7fd4345935215dc1a28b3306b215ea1c2c32720810d662d4857f064e094c0874345868a16b45b743458b3e00641c282890afe2da40048b45256618642bd856704a613ac00d8b64864309541ac40098e9a0c840a082fb0d920d1412a93991ea603443d680090fcd10a6190815a870b2db41c2861920a9)) (q (ReplayFast.packedGroup 6 0x150456d8341034e0694058801d001a05e489e8b50803b2b6c09c80b1169a09d445687f301a2043c0bb8a8f020e031c050801d068206940e3802101e63dfc5a4417995b604e45a68527016209d445687f51e4211741a081a50142005401082cb01ea043c0bb8a8f020e0a5c06381230a8213cc0d3800d168e3d442f5867f24221b9c1ae91a881432b6c1a081a5004211dc18e81c7048e0b14350810f024602840bc81b9002e051421d80cb0ea106e6010847715b60b14350802703721f3493040a195b6071c18e82470682069423b82c50d4200840a782cb014206e218ecadb06820694010847702722d3405884370c1a0df413a913d168e2d2c4719063169203d416580c3063910de06385e715b604e45a680b116a2149c13a827723f50d0656d81c70192093c928810f0246150456d81c701920274074800f002a10dc12785d9004213cc16585b5055a3d442e18340886f2b6c0e3824f0162043c09180930c1210dc0078541001a44f221bcadb038e10dc127445b88b609d223bc05f165d11d62f5827480bf04e402f80c68797201425592e11ea109be0a28397004e0f7c137425d80d222b422e87f70fa61dc41e5825c87470fb4200404180820e8a235c5eb23c1119e1c9913c882314fc20880c688cb0a641f284448877009c1ef925a886f4944064441180be2cba079c35901e603a21a0c47127210c9e320821e863b0ee42ed426f876a137a02fcb4d00be043e0be8a388217179c07b40cd8532111202fc0cd04ea017c085831d02ee0ae4557810f1cb5042e13a817700be0ae4085826f08220d04556817508920c9a1a0c10b08b60c9e7d6829684df09d402f84eb05724dac193890501ea053c09d8e5d01a21fcc88b88ad078612ac1c9826f051a2efa137c05f019a0c74208410f8ffe1f147a4405f84de09d4144825300be05dc087854f154109be137831d84ee043a137c27502ee09dc7c6831d0572048c13783690892117422a845b0f761f0c5658ac701a23d3c1f6841d1cb60e4c1a0441182ee2aca201c4910309100614c8440803f100c00f43e58802007a03fc07f003d021e043801e80ef01dc00f4085810a007a1b8c47b003d0d8e23c801e86b3119400f40e781ce007a070c0e1003d038e071801e80fb01f400f41c7838e007a03ac075003d0306060801e81ab035400f417782ee007a0dec2e30379052e28a814a868315842fd433586360cd218fc31f06c50a7614e85f0865b0cb42e7410f864e043a128c25106b10bae36d8566858f00dc1b84127824e189a135c34104d505d630681748047138c163401180460042050c2eb01410be606582f8877f183417643a1877e0e821d3c3bf074d0e8e1df83a2868b0f941a2439b87360d121ebc3d706890e4e1c98344872f0e5c1a2440388ea0d12200c46b06890f661ec834480ff01fc1a24087810e0d121fbc5b706890e661cc8344872b0e541a243e38b660d121eac3d506890f761f18344879f16ec1a243c587ba0d1203bc07706890f0e2788344876b0ed41a243b387660d121e0c4fb068903ee19d8620811b0c9c07d808d1e4d05f60be801e852b0ae4193872b1209073623b8171069a395a095cd751ae604ac6b841c3899a499a039c0730386322c0ea8d5e8387073414a405d80ba070a08bc625022d0e761c1839c823f047c165439d853e0c921bec04706df40ac40240c38186007a1a8cd8f1b7208e470a40e981d2007a1a5c513029d0ce629d86a709bd07a659a81e91d6d0ade15b82bb0b710cce1978b7e85631a84158419d833a086a197c27508b6472a016c02d0c3e186a196ca6d05f62942194c58105f63f145a9432389fa0d12187c62f11360bec4554309878632b2183c519186630ac6248c430926161c2ce42e58b4a1684222414b899a052c8f54171829205c210dd15d04361972163c52320090afe17d8ae8853b29fc17d8a7684f3031c136c5590b72056c2bf4249820e4852122c25b05ae1a1483442278c1a16c408ec53b0239082616b85b0836714ec28885b10d1219aa0d7cdf7035b34fc1158daa831b117c13a418b832a1384807841d0a2a143c211860d0b2a0fbc2d8830b25aa0616279880d07c106060ca86b307a2479482f867c82f7000c3b1875902f635ec1138daa82f7074c0264175a0ce0f040a74151835e0a74121836e8273061400f40dd81ba007a08ec6d902923c5208ac6d30b610426402824e81b7036c00f40ff849e164404040f38952007a06fc2e70c86012205bd08f0b6102d622f8e4080f733cc69f80f31ae500c62f485eb0bbd009670d8d231c1e335c20085830319007e01880250a7e037c03d801f0da603fc4d7913d095a0e7423f8f4b129a062c05b80b481ff09d403d801f004a14fc72d87f30f2a1f7407f8efd022a062c084908712d1045603d801f0da63e3c2b289b70e9602cc0fe832d265103fe4d180251cb61ffc3e287f30fba09d407f8109279a2532084c0df00f6007c35b8175136e154c39e40ff804a396c3f983391e4a0422012c07b003e1adc01689b1003226dc01283cf02f6268c4b4874b1f35009603d801f02a20f3c0bd8025129233144b440df80f6007c34c87390da619ac33f8149029e03d434489af0fde26c205bc01f029201ec1a58f3704fa12442788f9f061e112a05ac9ab1362268c044c68104e9007e018807b003e006407b85e720aa) (ReplayFast.packedGroup 6 0x3cc1d393670d66001432d814f0286049c13a41eb842a1064074416d819e046c0a7834b0b3614040ca80dd20ce17e4107856d1019046e067817d1f9e129c005859b008e20140ca81550272071c03a811b01d2016c02b816d0bf215b439081b303ed05b62cd80470a02107c0f5850f0d363dd208dc80500ea011c0be8fcf094e069c2cd85010832104c06e811b09ae134c0f18060823701d40e38247023614842f0816d0ad606541e8416d832a0b5c2d881f68237078c11d40cf8016011c2cd8195059607b41d383e1013e069c4028501019e04e475185f9032a15b40fb85b1036605b408d41f78e523c12067c275008e166c0ca82cb03da0e9c07e84a307c205f40d388050a02106407181f709ae136c26e811b019e091c100813902ee03cc1028005024f0074093848304134e2c2bf42058b6205b62da82d6819f0fc40ca80a9011605b4067829083ef0654023859b059607b41d383e1083205f40fb8363032a011c2cd82cb03da0e9c1f08247040203f425181a70a0203cc10282f90236082493683d30cee19cc7ba4209a1aa0b5a102c247040a15b40d984df0b4a19ca0fbc0a90116033c0bb829083db02c440241eb811a107c1f7834e83c30f2425883cc82f737dc65b817b19e506e6039871503b106de1a6801c834f01bc1be41758556007208ac5890d6616d41538209016d014e16d817500a502760dd8558809f145c04e8751009e04520d0c00b249505d60ba833e8337073c436419997ee008c0904109833606641d4801d05b604240bac2d505a636d2084c19b03320ea400e833f05b503c6028880d01d102be8f28101092202342b4855f00421294253869f083a0f8c807909f0a1e14741f083bb00a2068405780f107be16843598545066a0d5c184408d8ad601b4010856907a101b60058423100a064c0848ec120ce107c7e4814f008a0fc42878515100a09d42b4855f00de05dc070813902fa08340ba85b10d3e142c0df806d25660b3c1f190d5020a001c039861f16fe2a5c5c186271482023459b40078be629cc0038ae080db143c28a856b0abe00840f6806d07be03b4141843282eb3c5c1f88569041a01142878515004205d41718357087e168a0bac04507e2143c28a856b004210cc72b83df0b450426084842280df01bc3068021083e12ec83381750a2a143c1f784b70ae2053c18c86b50d5a011404f83b305d101be00f81b7034e011c0378599013e12b41d341a780de1acc0f5406f80de069c0dbc0e70125069e402848a80df19ac368802100de0f42078c02101e20f7c7754179876a01820b1c6690b4e087a0aec6bf0009051e2c387aa828b0b44239412d8b42087a095c1630a360efa087d2b30039031e322827480fb192413a405f80a2023a029c15d003b031c09c8b4d00a6396c3ff87c5021e00740bb805f00fa35fc55a40a185320f941a2407d80be04e45a6801d00fa02845a9405f84ea04e45a680531cb61ffc3e2807d021e00740bb825525760da418d8f9d271604e45a680531cb61ffc3e2807d25b9014e03e810f02722d34275805302ee185c557805f0592151c08cc7ff0f8a032e96e82748143118404ac25504e9017e029805f173a1a840bb8aaf121201f409c8b4d003a043c04a80690782007c0508bc326ca03d404d814f06e61384289826e814305dc0298aaf0c2e01f409c8b4d003a08d413a859717890256087817700a62abc083861700fa04e45a684eb0dbe04b428285030a4e1dbc7338bc3046a2f1203ec01d021e0af4063405380a600740e484f3079601f417c80cb04e2305461881db0d7e313a03ec0a101ce01f409c8b4d0822014c279801d0392025408c814f02563d441a2880b0ac504ae03e80950232053c08080a1049a00740e484f30796002c13a8139169a1044350810f09d60084248839907260f8c103828b07be04ac930867b0a423a341fa81930bce0cbc2a5412b803a05dc08782a9018e2a3c18d83b0823304e45a684110d4200842798491003a07240a3814502aa4d9c8e08e970736150a04ac07d02722d3420886a1004213cc095839b012a051c15983df076a06da04ac07d09e604ac1c982b50232002c38b809482571aec7a84095892200740e484f30796064c3a880950bc6085c15a8eef0232028406d80e700a601f4005802102ee384435d86bf07c60b5c002842706aa086c1bc812b09de2a0467341198142093403e8139169a05dc0878467051a12b410d80f5120a16a4556845b0879028600e81c909e60f2c029807d00160324127847324a203a4007801f085e3f9c89e407d84ea00740878139169a0974063405389e620a400e81c90796043c09180e10192093c2ec92d700a6479403e808f078901f600e81c909e60f2c070824f019200549284053804215b4279849103921a141a783e3011e014c02886bb185100760bb810f15b602c42768139169a008423b86a1058a0074031807d00ea05e405082cb0d0a202c07a80e1034e078408c82af06360414094936d151d069e06485b5055905e600e80e115b6007403e802100ea0acc0a78adb003a01f40108075056611dc16286a102ee043c09190df02060f7c24b801101de193c0f0853b0ea20322050cadb003a01f423b82c50d42008409c849123ca3c142de85b503e607dc81580c9049e024c2ec85bf0cae18ec122867b1421007608781230142)))) (q (q (q (ReplayFast.packedGroup 6 0x6646798d3f196e35cc03581cf22da36aa016d0d102e1008e1cb850b001e038406d817d003a0e4c1cb860d002a120413a8177004603d40a783bd06e6026c1a5813b033a494401680510bbe167c2fe85ff08aa056a028c01d001609d412681c700a2015c03a8e5b0fe6034402d805e80eb0a34582405ba32a4d2c771405184ea0a141b3869d0f761f0c0df80d11e9e016c72d8bff02ca2b4a016c00f002a12040be80db01c2008c07a801d072618342f3824d02ee1b240168051263e12d427184eb144221bc3074051802a05dc1de819d0696026c1b9814f003a0e5c240800f00160bec13781c7008e01d40288197061606fa028c05109b2190c18580b7036901d613a85b106aa02d2028c72505ce008431e811f02f100b600a8177001e12040be80db01c2008c07a83bd033a0d2c04d8373003a0e4c1cb860d0bce00b417d8558805b1b24005824d050a071c023869d037e00b41b387bd1e421bb42958b86805b01d431b4023803a0e4c1cb83890c1a179c0058275049a05dc0e3804704220a5c045804f050a14ec34e81bf011e008c028861b066216bc01680bd0599008e3648093263e002401184eb1441024e04980751605024e364852b13fe1bb2047c05b00462c2403ac15d0395016e58281c50519013e00e8275009e0bec02b802317f204f45674057803a0bec584832d15a60af4124404f803a013c028861b0c6e180419683310b5e00b405e84e71cc6321c0ed8d0080a3008c2d693130c1d013e2fe80230bf50056005829b001e002c00a8fc907da10742c981c702590056007800b21d2044488d85a10a9a3d8c12d400f802a138420e800f00160a9a01ec1270159005e2d081f3043d005600780170ba6011c06480d9001e005c0f585170029005e1548422801f013c049805704ea00f4131800f201e182c028801680af1814338403d84de013c049827504c6182c01e80470426010c02d83db009e09d4131860b028609bc049817d090e015a02dc093008605f424383e107b6417c625809e807b013c13a82630c16024c0be8177002e02bc02d821f0b4a3fdc06980e9007a023a02dc487009e024c12b80af07c2032413a82630c16050c137815502ee16d40a68c6b1ef63b0c06980e9007a009c62580ef013d015e03a80e900b6015c3908fce815f013c243827504c6182c1378143012605f42b68fcf092213cc078409f883a0fb428a909f009e09d40a184870ada16d41e880b120d219cc0a94093829e0dcc2708149008e095a027c13902fa05dc027824701921814023841d07da024c0c580e8812720cc064405f85a20822027c26f02720364027841d0976427c2b985e3016e0b8c243826f009e108c3058573027212ec2d8805f083a0fb4807817d02ee3f3c06980e9007a024c1f185b5011d024e24385bf0d663d7a02fc0af0489013e0aa826f027216340228047049e024c00584170b62013c028c3a709220052027c53b090e05dc1f1828304ba08d200bc139001609d4240848704c6050c2c4826f002e084c06c80f502aa013c1c483970726105c1e283d901d209a41cf80c508e6066402b8305088d013e005827504c61624137801701b2050c240848702ee1074807909f0a2a178c048804f00a201dc03f83d507ba009c07780ed05e2435477c835680a305f40bb80e9234a0e7c1f4810307860d12027c017083a1454807827504c609bc06c8213028612040bb80870476034c14783b503f60d142648136802f002c13a82630b12050c0958481090e05dc1fc80c9008e1854270841d213e15140218515047e3afc41983f7000a05ec2df845f05d60ca200ac047019209bc02281550c1a002c2c9813902fa121c00a85b10ada142c29d8ec3009e1b64074825700a2027c2a0805f07250056022800b04ea164c0be8177002a0e9c7e790df05361204069814301d208ec0994015808e0324022815504ea105c2c984870946005c00a8201004e046c26786550286014420180e882370ee40618440802b01141c9804702fa095c239801501d2023c04fc0d5082e121c22b803d010e164c1d3801702360f8400582010bb21244306809f085a04e42b681b31d86181c2da81f9048a16c478241b383660be20f5c2a9082e164c0aa804500160a6c8ad81ea8553011c127429b803e0a6c270841d054f427c0aa85150b4214ba14dc17d072e0e4c14d84970206026a14dc2a9072a0e4c1cb915b0536052415342a9803e107c76090670a2a0aa2156c0470bc6064a153d15b003e0a9c28f9067008e05bc06d83a30557168426242a7803e0a9c76082a9811a14ba153d15b072a0e4c1cb829b85be406c2d0870d0e32042416b429787260e5c24b809b02fa040a146cc07159e17ec534825307610a0e24a827187c60d3a0dac2f902120c3c173829b036909be2fc831084bb1484223870f06a9095625685b0814b0e1c052423b810e03a211ac30b062d086e56c8a29057217ca102c5930409083e2d8821b1ad9083615f85f283ef07dc1eb42058922436c04d41f781ce011c238824f0192164c2ec800d001e011432d820c83db011c127865b0b260c320f5c217074d05b630e862c819f1b640e64047808e033c1b7414398e231343238c7882370acc05240f384c609d200bc01701fa0b2a067c805019e01d408d814f0a3a033c00b859b008e069c402819502da07ac20f801f038e) (ReplayFast.packedGroup 6 0x486c13a407184ea001c038406f80de09d20d0c007034107b600384ae83d7241c13a41dda3f609d20edc00723e10766003913083a33f4413a41cf84ea001c8ac41cda13a09d20e5cf1304e9015e02b8274838b001c74041c18c3a09d20dfc0071db609d20dec00716e506e60038ac4836b001c51f41b3889e09d20d7c45904e906b60038bac8357192c13a419d8c9a09d20cdc0070be906660038ade832f001c50f41958c3e09d20c5c0071529061e0038b74830b194413a41818ca609d20bdc00716f105e60038eb682e3001c5b8416f86f61a0c1f1847c82cb001c5bd4163867a4a6a0aeca63022e29ba0acc4910a7203040c2415381ea04a403180e882a336a46d18407198d05361c182ec80471c5401141139bf2044c3718df2829714dc29d802280230b4400841498c8206aa0a3c641055504b6320812c802f190400b41438c82095200ec1ed003904de320917682670a5400e4131839a0072095c171003903fe32080fe8103190404041278c82052a090c64103b9047e3208574823b134400e41158c820562088c2d102dd0426105801c820b190438b4103891a0072078c2610039020e041801c8027004c00e40df862a007206cc46f0039035e320820681a70b4421a40cf8c82076205dc641047d02de32080ba816b112c00e40af88620072056c6411d910296734801c813f190421340938c823aca048c8750039023e32083fe811b19049c8408b9fc60072042c65b003901ee1d4801c80eb19049294073a55a0072038c64121cd01be32089c480db46ac00e406b86ea0072030cefd0039016e7b2801c80b33e6400e40578c823bfa029c6d30039013e36c801c8093088400e40438292007201ec2e3003900b613e801c804b09ec00e40238c8216c200fc2d106a9002e00582c28023007413c82fb00be29240ad8b90800f01bc00381f706e209d41ac83f9004a06542c7802302fa0374008824708420164839902f0a2a143c1f785e300860bbc11f802d035600f4170801f0c8a06b201ec58f032a15b40c0401f85a2091c0bb82e1109e0bdc00187650f6a3b1c00f86af007a082c3598090807b06f4024402d804a004400381f71a3a016200fcdf51a32090c6c34011800e0374071817d004a05dc1ac837106c6084c2fc808b003e053c0168d1d029e0bbc021808b0bf210542c7819503c601c408e82eb098616fc2ae801107be169403080a4805b0aac17780430426163c0ca81f71a3a078c01e8043032a03bc74b905f005a009a01ec01d01be014c2b68114803f001c1b8802504260374011817704ea0d6400f85190a2608fc0a4803c804b001c07380250a32144c28f814902dd009600380c9049e17641ac86550bce05dc0fb8275003e03740128005009e072402b805b049e16242438391024d016e003827506c60d6400f874908be094c99340579ae601ec2c38e46809f001c01280dd06b2032412786550b12007c0b181af009e36241198d0a809f090c1168d1a804b032412785d90d7e0094301824f000e032463585a701ba038c0be83590caa10542f3817703ee0dc413a8363003e11241fc804f264e44dc3fc88111842192a027c5170176308c61e8c2b060e305c06b82bb02d50096003836306e21af42d8853b0d7e0374071817d0192093c2ec83590caa16242f3848702ee09d400f8449044e3c5436a82d70e1e0f442d385a50672041402780570176009202bd327226e1fcc3fc80d11022192c02b823103a1015e00e829d0fce0a8a027c2750396013c99382530545013e05d82f68047039c003401584060072007c323010a0d12003c0070846008c007800b0b1a02340e3821e800f008c00a800f001609d412685e70c16001c09c80db267209bc0e38211043e15bc2d39327009e0e4409080519a7e372c11b8daa809f003c0058023000e04e430581c7043e15ac1088149029e183406785b0800f003c0e38006807704e42fe4007801e0854305860d0bce008c00a800b04ea09340bb821f0b4a3fdc09c817d004a169c13a817701b6038400281510d7e1af40e5834721aa04140034025804a114c22e80570c3500b601d8f50804b007401282fb005a186c24185ae805b149c8fd4025804a015c274854a804b17f42ff82510bd9008e01183950b12108a011c0230846003c0e390671d82107c1c984e5004a0e941cb83ef0a1e1454005806d189615b41454025855a108a011c139002a1204007800b049a05dc1fc860d0046138420e909f01ea145428783ef02fa036c07081c7042a08441038025005a1acc35f91e500a2013c180836506be072c0354051803a0144106886d043209fc0c382410382160c163405180e6051c189402d833a04c408482811c72083c6d0819b19590096007800b0272008c20e85150a3a143c0e380e1040e084410a80db02fa0fbc84f860d002a12040bb83f9074a0884012854505d609c2012c1c7001609d42d886b30d7e4acc016802500a2086c15b861f166d01460a38d51047a33ea012c1b9043600941a8402d838e002c01681b90436383a016c1c7005a0ddc642402d805a354c11e8cfe805b00b466881db043500b600187631d2600b4690892f1a6900b6035823d03b636da011c00f00160054240860d072e0e4c20b80230292036c070814f02fa0e241fc826f038e011c108802d0b62020c1f190b2805b03d401686d90db6)) (q (ReplayFast.packedGroup 6 0x4e41e087010cca005c2fe84750056186c1f280a100de3922008c13902ee00cc025813902ee01043808665000a048c01d80110676017a01dc04102ee015c01d82550b3d015e0048139010a04040bb84750a5a1b1c02b867f0dce20944168f311e9e441c0e585ae80af13cc8f28e11001901060198057008201b4019805700821c040bb857d003e38f40fb913c808300cc02b8041227a04042c6800c80af05dc09c804b8b5a095430040418e0204e40bb814300e616b430080d302b500ce0048701027212641c5804b01c6035400b80411a66199417a8ce9012e1b840548033230d012e00481390e0214cc025836b000a02a407a8073029e1b2c09d80b9001203e407a838b0a52126424785e70c121bd4055825904ce0e041f58301014e01943b186390f2d012e004838b02ee04e4091870100fa0a440fb80e70096199469b80351bce01d40e082251c8e015c6e2404b801204e405480f5029e012c2f380b9889a19fc24e85588097002437080a906061ec43b58177024604e407a814f027601cc36580f900fa04dc21281f705220e2c294848f0a6602ac1f59187197a31fc107804b0fb2086405f40ab80121434234407d80120e2c24c807d195e390c05481250d7e382a054c009071605dc09c89c11ffe1f9410c85ae80fb163412c40618c4600ae1208008802700241e083e5014201bc0e8400982f205dc03e8013001205ea009c18b0152004c0158165027a04cc2a98061035900ae21482510aa60592009c0a9046a062a004c00902ee062a004c139001205e437080a9000600ac0c393590fe609dc195813d04320ec40b881650332013c0db810f038e01ac66480d90c6205ac0098d54805702a4091815f027205e40f4802a8103093c2c48080815305f40da4009801205e40be80a902ee04e40dc93590ffe1f1410340a9801205dc0cb400982f2002403ec139030d015623a845b047e1fe44088277030100e602f820a80531b84001401b805200ac00d8a43148a286c08c8e5a803709dc01c8a9b153202242718a8d00361864087403988ea0884083832b019607ec12b87bb0f7a1efc3e18509027e03443e7877126de059c47288e9170e02e4273840f1f4100ae13b81b5030e062c275810706564672014c245036a487c0c540038d7e1aec01c85e708ea000c089807d018e0edc12781f70b1e07c4177883303da091c36081bd050e052409680a0800700e423a85e70d7607d4001858f05de201475e80a903da00a413581bd03be3a543af87912592001417d8178800700e435d85e704d607d41bf847501c2000c26580050ec61b0401586e31d2631ec6ba92fd1dde0bf201cc6bb00aa394401c80ab022602a46b8858504d6036c8af8d3c81573944126818303e20bbc40281ed1a86391401a82028073015401c824d048d00e609c80550d76044c0008e510dca00e40ee8187035e039c1db403980aa1aec6e48e51032609ac02382ef106607b404c8e451a86132c2c1849b00720e3c05580e50b82156c3e4820d05b90156002808d0bae174c2ec858900ea008402a82fb02f204e42ac845b046208fc3fc8811030203cc0f8825d0bde035c0c640f3849a032202ac0750042162404685d902ea1754081829300aa05f416740eb813222a206bc3e508a101560f881f5019101362c485d3039e16840d8842a806b091c1278047090a01e401a8e450b1e031c7238055029234dc1f2812d03c608ac0a84035849e011c26a8079090a091c243803519e2031c23a8cf30b1e16841a4814d02920f941c5812d03e2336409783610bf500d6127804707fa01e42428407006a03740718d3d091217743b1875918ea163c02680d71b5101360e9822d009a04b47274035880a101c127804700f2112426a848503e2078c70c8da906c208b40d588151e9e04e42a48558802f038c01a80e1002e093c3c98047076e0bcc03c819a806b038401a80e319de005c06a8d3903b216247218037187e1d8c74980eb042635bc47d86bb1c9903ae15280c8806b038c0e381f9002f33bc01a824f01e639240238e4301d6163c00b4035806a035469c403599de09846b7911d006a463a130cdef042608946e340ff8dea03fa0b7c16f079e0f8c1a9406f8b2601bc0e78450821b374c08681e68047008c13a414b829609d20a4c14904e9051e0a38274840b4c9c13a412d825a09d200bc01704e9050e0a18274800f001c102401d800e00720b6c16d04e90036003800c826f09d4003813683d3001c0f4425d864e09d2020c0070081096600383a084af11ac13a40ff84ea001c07f425584b209d2129c38504e90946003832e810309d400380808063001c0188274824f001c09382748493001c1994009801209d209ec13d04e904860908274823f047c13a4245863e09d208ac11504e909061328274847f19d413a423b8a9609d2082c275000e041200dc01b04e908de1608274846b4dc413a42338d7209d2118c61304e9089e20d82748443001c1c640d781ae09d2067c0cf04e902ee05d8274843f001c32c8274816f02dc13a421b89ee09d210cd08704e9083e2068274815b02b413a409f813e09d2106c43904e9082e3f08274812709d40038092811f023c13a4209800e44fa103d38d04e90236003808d04e9028e00380a28407001c83b42018ea609d20fdcf8b04e901d613a800700e905a60b4827483e7) (ReplayFast.packedGroup 6 0x40408139000a0024000824f019200a40d785e7090e00dc01c80c10186335400e807304ee37941f08205002900e61278609002500de004800500060724000824f005200dc01c86f1035e14e413b8c471bda079c6ab81110f0e067a01cc24f090e118c02d804d028a110a01bc009000a06bc12780ff02ae37bc1b086bb1c2d00a60028001090e04e4003802908ca03a4200807700fe14541fa84e5004e0f8462580ef006609dc00c4033849e121c01986650e22198a019c5cd07c60a7a014c001000e00ca00cc46d0011001e12784870a72001c0ec806f01d20304061802907c20822000c0470002139400c840100670354016c3c101410066002800902720004272811b077a026c2438539035e00b401980730b9200fc07480b31dc61df406888110fe608fc05b8de50032332a019c009000a000c0d78037071600cc04a91c1160900ce00481af199600cc2ca807504b900de00282771bc900b600084e50236121c0d282ca80270b9412e4001801200040d780b11a3900060048005000237bc1ad836105de385a000c005000205540be853904ee002400282130b2a057c6f281e7188e31146658db1006e10141fd809301321bc4053875f0f2200b46f581db01d207bc0868715002500b62e8823d005a07fa009c01f227a417c0574001806a0014004800106c20bbc09a40018026000201ac033199500be0048e371c76101c672402d800a14d40a08ee305b24a1a014c3bd022201ca00cc4070301000e09c800908ea000c00086e1011a175c2ec8589039e006c00c80290366094c1244029845208bc0f3811503ad006e13b80048033002400c80dd0dc211d40018001039e06fc2ec80e7005d0066004847500061624000401587162e1a001c00505f6000c3708665006a1c5403d86190052013c0bb804302fa01ac08180150032291454d832b003606ec15e802d07a22b9200dc009000a1b84332814b02ee11d400d81051c0d00d600282fb0dc2000c332804f0296043c0be8043010600e401a84f3042e04141e580850326093c08080fd0146039c06d90fe806b001437080030cca05dc00d901f006900e600282fb0dc2000c332817d0086043c0a581c70102011c01c810523ca04741234039800a00240bb86e104ee00e43328475003606ec3a7823a806b0024002817715b200ec53e88a7160628b445180348077002402a8004807305f400481b3049200240d783c108921b84332869d029605dc06b80cd053214542728a0b09bd00d6273811e8007001417d86e1006a1a7402c808b0006002400284750dc200e470c8361001211d470c8df3038e039c06d80e1231233c47248d3d196a36a40d785dd03aa1cb201ac005006a1b8402081bf0bae175417d80750342037c0e7803b020604ac1508277007a37dc6d982391b1100f607380db088605b402840358012001401d828905f605dc23a803519e2039c06d80e103a201e469e8cb515aa011c2ee8e3f1ae2064c3b1915f007a1e7c2ab82731bfd010600485890a5a11d401a824d0b1a0f3c2c58e4503ba0e2c8f28b868077002400282fb02ee11d4370835704be38fc03a81a10086162405a40398b12073a00cc2310011004e00481e5080e0bd2002c0050062004a002c013003215640bb817d000a00ec19b8009000a167c2bd84eb007100ee004845b003209b40024031a0aa154c0a380f6805708fc00440258d3a3e74038400b801202f40f54005801615dc00280190ab100160028025011a001401281a1010a004c02780150261009600280130106013c2fb87271e2e10aa002c02b0b96002411f87f91022116c23a8181001211d4004823f0ff2204422d81ab0c3200ac29f80050062009406e824f024e052c05d885c804b0024015853f000a1994018824f048e052c11f87f91022116c0b9802508ea37a40d5822d01763692012c009008e05f40bb823f0fee1dc43e987f30fba03442cf85df020e13ac0f985ff004a03a40a9806309ca470420084410bf60eac205402582ee167c00a804f0166030c0b38163063618a4847806b005a0094319834f03520312018c00902fa05dc11f87f30fba116c12681c701ce036c070803b190233b423a821f006217b427581f300d2005c2ff403b801208fc3fc881108b600ec23a8180807700240bb823f0fee1f4c3f987dd08b614942cf85df0bda13ac0f985ff002e0774034840703c1005e004845b0a4a119430c8232800b002422d8017000a00d407380db03a232cc6778d3905fe46142ee40338012483c6f4402b801603dc2bb4013801615da008c6090d0e0c92005c17d001204e400585cf047e1fcc10c81770af5002e0048701027205dc0088449035e116c0d9862b0b5e186c0838013038208641a1880f005617f49b9883b1e1e059c05980cd0802002c05683f307c6096a015c053016205bc04780b70bce0672009c0090022116c09c81770b5e40dc3c0883d039900460bb857f002600443808139046a18ac01584ad227a1a2402381f70732058401981170c3500ce0ac83e3013e0332015c009046a004409c8601091e14a4015833b044e03ec81b861b07ce1e041f28451107a0622015c009046a04e430084e70a5200441e08107002601cc07a81170432186c3b787e50252127c03183890141004e0158235005604e43808665002e05dc008859f00260182015c0090022))) (q (q (ReplayFast.packedGroup 5 0x179c12785390036004c010802d09d208cc30c81c30176213c01c8d1504863602001c0130042000401a81c70005018609c800700360814009c13902ee017c003801500ae004a01ac24f008e00d202fc3e5000100161d8800480bb10f4002405988520012004c1350011015e00482230009015610d800880a3097c002404f95aa0012026c0050f4e0022025c20f0011011603c80088083068c004403f82d2002201ec9c1001100ee83180088073101c004403787160022019c3eb001100be2948008805b14940044029857a0012013c2b9000900962048008804706cc0044021835e002200ec45b0011000e0018b008033000c5ff401780062992009c0031705003e1958004800f000c5c84001800e036c0018177002604e4000800f15a6001c126817d144a13ac00b400f800e036c00381c7002611942a980ce800f003c0408005001e121c009813902ee0004003801d010e01dc03f80d50596119420080f50a2a0fd41f0802701da03bc019801908c6025433f8a7d0fde29ea00ec00f0026001c016400f890e004c00781a7005a004c043803f00ee0354165840125c23afc2b8400f8012000c002801302720a640bb800115a61494023800f144a0074031808701aa29fc20082bd031e139200ec00900060014009800102ee04e4569845b01421af413b8dee802b000c54f4013800a09dc0048013027206bc00a81770002332c00481af1bde1af4359801d1ea24d9c022800c803b00240d782591bca0e2c2038205159900562c483208027002400181af02ee000412680130c32071c09685890272061440a8f4f20b62b4c01b837a8027036c221851b088a0eac26381c7000600240bb80010026384409c801115a62b3c82d92db0c69000600080150b12071c00e80db0025007600e8015000200a42c485d31d76009480d4015800204e406d80050012000400e8021006e00540d780230656071c017858d002500de2d080370d9a0482010c01d000204e406d84430a36023c07b80030012000406d844309ca03d400a81af088a0eac3e883f50772131c00e86b3004218445c5401580020054014c0db0199005600080db0b42005409c801d0802145428d851d07ea023c38a80370052053a01bc6b3064900a60018009000a05f409c85390d7e1af4058805d0042028402282b1167e29240448b90803b00240018001027200740d7845b01b611942008029096e2e42014c5892036154c0e7401d80120004677801d1c8601e410a82111ade371c2c380ea803b0024001801d0272000412680db08ca100430c851b09ca06140e2881506da3d3c11f8b90803b163400080db038e004a00ac0e10003) (ReplayFast.packedGroup 4 0x1941d783c68023002c5c3400fa27a000a006ca9b0017001400e800900b2001c550800900561fcc79881cc8013000c029821d00e603d4008800d0012002c54c802b0fe6001c10c8b8c8017000c00e803b1fde19fc048800e8013000c039800d01ea2e1c009867f0012002a009c00300e600345c38053002203d410e8091073a0f8c004803c801b000c0298011043a44f434480f102020034007c3e30739002e002802f0941002600387e5153608645c940078062000a002c00502ee1d12002c007000a05f401587f30432000c2a98a4a800f00140be8057148100160be80030272057c00780070012298c000855303ee29bc00f913d14ce070400081f70892006c1f28005006e28b40e38de08013000c00381410272003c00d8023001600fc2f384bf098203dc0268a6e800f000c09c801b000e0004531815d0216002a003c0030272006c06e80e7000e1c9c2a9817f1a35001e001813903ee44f45338043029e03d4537815d04320f943f2803c800b08dc40788151e621f5c38484bd00a9000e0bb80610bce005400781390036004c010817d000e07dc023819303fa000c1d68195017a092a001c001000600640028016800f05f403085e7002a006c00980070002011435f82010012000c0148016800f05f40308139002604dc0738291000e)) (q (ReplayFast.packedGroup 2 0x26002817d02ee00040038027013a2a3411a8b40800305dc004800d00160004002800716fe089c5c9400180060014004800d246a1dec3b887d30ef239dc3e787af02820cdc083800100be11240fb84ed001e00440178037007a010403380f50cfe0ef419285e70096009428383810066064405387630f2e) (q (ReplayFast.packedGroup 1 0x1c5c940038006001400481770002001c029804300e604240278357014a016c024821100361afc6e84005800a007400481770002001c028801b00b9) (ReplayFast.packedGroup 0 0x13902ee001400180071536000492f4007800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27801 : (runProg 6 (evenMask 217) (s27801,get4 s27801 0) p27801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h26 h64 h70 h78 h80 h87 h90 h110 h116 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27801 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1076,(R Z4882 u8 8),Z1076,Z1076⟩,⟨Z1956,Z5846,Z1956,Z1956⟩,⟨Z2774,Z7733,Z2774,Z2774⟩⟩,⟨⟨Z181,Z4208,Z181,Z181⟩,⟨(R Z1301 u90 90),Z5207,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2095,(R Z6725 u70 70),Z2095,Z2095⟩,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨(R u78 Z503 78),Z4496,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5401,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2299 45),Z7079,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3211⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4787 u8 8),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5634 u26 26) u90 90),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2529 49),Z7505,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1147 u70 70),Z4931,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R (R Z1994 u70 70) u110 110),Z6114,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2801,Z7776,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z237 65),Z4284,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1397,(R (R Z5246 u26 26) u90 90),Z1397,Z1397⟩,⟨Z2178,(R Z6847 u64 64),Z2178,Z2178⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z559,Z4592,Z559,Z559⟩,⟨Z1575,(R (R (R Z5442 u22 22) u26 26) u90 90),Z1575,Z1575⟩,⟨(R (R u109 Z2328 109) u110 110),Z7130,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3261⟩,⟨⟨(R Z906 u22 22),(R (R Z4812 u8 8) u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1778,Z5665,Z1778,Z1778⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7545 u64 64),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3976 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1166 23),(R (R Z4984 u26 26) u90 90),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2044,Z6462,Z2044,Z2044⟩,⟨Z2840,(R Z7816 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z330,(R (R Z4424 u26 26) u90 90),Z330,Z330⟩,⟨(R u124 Z1446 124),Z5276,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2224 43),(R Z6937 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 (R u116 Z3098 116) 124)⟩,⟨⟨(R u45 Z634 45),Z4708,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1591,(R (R Z5597 u26 26) u90 90),Z1591,Z1591⟩,⟨Z2446,(R Z7226 u64 64),Z2446,Z2446⟩,(R u124 Z3308 124)⟩,⟨⟨(R Z984 u87 87),(R Z4843 u8 8),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1844,Z5733,Z1844,Z1844⟩,⟨(R u124 (R u116 Z2671 116) 124),(R Z7604 u64 64),(R u124 (R u116 Z2671 116) 124),(R u124 (R u116 Z2671 116) 124)⟩,Z3617⟩⟩,⟨⟨⟨Z139,Z4056,Z139,Z139⟩,⟨Z1242,Z5031,Z1242,Z1242⟩,⟨Z2077,(R Z6598 u64 64),Z2077,Z2077⟩,(R u116 Z2873 116)⟩,⟨⟨(R u80 Z396 80),(R (R Z4446 u26 26) u90 90),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1492,(R (R Z5345 u26 26) u90 90),Z1492,Z1492⟩,⟨Z2242,(R Z7007 u70 70),Z2242,Z2242⟩,Z3158⟩,⟨⟨(R Z746 u16 16),(R Z4749 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1636,(R (R Z5615 u26 26) u90 90),Z1636,Z1636⟩,⟨(R u113 Z2507 113),(R Z7452 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3373⟩,⟨⟨Z1018,(R Z4862 u8 8),Z1018,Z1018⟩,⟨(R u116 Z1882 116),Z5774,(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨(R u113 Z2725 113),Z7660,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3816,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1090 u87 87),(R Z4888 u8 8),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1964,Z5859,Z1964,Z1964⟩,⟨Z2778,(R Z7747 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z187,Z4224,Z187,Z187⟩,⟨Z1360,(R Z5215 u22 22),Z1360,Z1360⟩,⟨Z2099,Z6784,Z2099,Z2099⟩,(R u124 Z2984 124)⟩,⟨⟨(R u43 Z521 43),Z4530,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1549,Z5410,Z1549,Z1549⟩,⟨(R u45 Z2310 45),Z7091,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u80 Z820 80),(R Z4791 u8 8),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1731,(R (R Z5639 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7511 u64 64),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3495⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R u23 Z1153 23),(R (R Z4939 u26 26) u90 90),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2017,Z6296,Z2017,Z2017⟩,⟨Z2816,Z7784,Z2816,Z2816⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4296,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1407,Z5257,Z1407,Z1407⟩,⟨(R Z2202 u110 110),Z6856,(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z587 u16 16),Z4616,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1579,(R Z5483 u22 22),Z1579,Z1579⟩,⟨(R u45 Z2334 45),Z7141,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3292⟩,⟨⟨Z928,(R (R (R Z4829 u8 8) u26 26) u90 90),Z928,Z928⟩,⟨Z1782,Z5671,Z1782,Z1782⟩,⟨(R u113 Z2613 113),(R Z7563 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3579⟩⟩,⟨⟨⟨Z88,(R (R (R Z3999 u8 8) u26 26) u90 90),Z88,Z88⟩,⟨(R u23 Z1171 23),(R (R Z4989 u26 26) u90 90),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2049,Z6482,Z2049,Z2049⟩,⟨Z2856,(R Z7839 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z344,(R (R Z4428 u26 26) u90 90),Z344,Z344⟩,⟨(R u124 Z1457 124),Z5293,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2229 107),(R Z6974 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4735 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1605,(R (R Z5601 u26 26) u90 90),Z1605,Z1605⟩,⟨(R (R Z2459 u16 16) u64 64),Z7402,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3321⟩,⟨⟨Z989,(R Z4848 u8 8),Z989,Z989⟩,⟨(R Z1860 u52 52),Z5745,(R Z1860 u52 52),(R Z1860 u52 52)⟩,⟨(R u116 Z2677 116),(R Z7629 u64 64),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3632⟩⟩,⟨⟨⟨Z161,Z4088,Z161,Z161⟩,⟨(R Z1250 u87 87),Z5045,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2081,Z6630,Z2081,Z2081⟩,(R u116 Z2878 116)⟩,⟨⟨(R Z402 u70 70),(R (R Z4451 u26 26) u90 90),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1507,(R (R Z5350 u26 26) u90 90),Z1507,Z1507⟩,⟨(R u43 Z2247 43),(R Z7016 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3180 u64 64)⟩,⟨⟨Z750,(R (R (R Z4771 u8 8) u26 26) u90 90),Z750,Z750⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5620 u26 26) u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R Z7460 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3380⟩,⟨⟨(R u116 Z1024 116),(R Z4867 u8 8),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u45 Z1892 45),Z5782,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2742,Z7674,Z2742,Z2742⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1125,(R Z4896 u8 8),Z1125,Z1125⟩,⟨Z1969,Z5982,Z1969,Z1969⟩,⟨Z2782,(R Z7753 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z192,Z4240,Z192,Z192⟩,⟨Z1385,(R (R Z5237 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6797,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2999⟩,⟨⟨(R u107 Z545 107),Z4560,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u78 Z1559 78),(R (R (R Z5433 u22 22) u26 26) u90 90),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2320 109),Z7109,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3242⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4795 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,(R (R Z5645 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z7528,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1157 23),(R (R (R Z4953 u22 22) u26 26) u90 90),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2022,Z6320,Z2022,Z2022⟩,⟨Z2827,(R Z7793 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z4318 u22 22) u26 26) u90 90),(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1411,Z5263,Z1411,Z1411⟩,⟨(R u43 Z2212 43),(R Z6868 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 (R u116 Z3087 116) 124)⟩,⟨⟨(R u80 Z592 80),Z4632,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u23 Z1583 23),(R (R Z5588 u26 26) u90 90),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7151 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z934 u90 90),(R (R (R Z4833 u8 8) u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1815 107),Z5701,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u116 Z2661 116),Z7572,(R u116 Z2661 116),(R u116 Z2661 116)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4010 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1208 23),Z5007,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2054,(R Z6568 u64 64),Z2054,Z2054⟩,⟨(R (R Z2865 u52 52) u64 64),(R Z7851 u64 64),(R (R Z2865 u52 52) u64 64),(R (R Z2865 u52 52) u64 64)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4433 u26 26) u90 90),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1466,Z5303,Z1466,Z1466⟩,⟨(R u107 Z2234 107),(R Z6994 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u109 Z663 109),(R Z4740 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1617,(R (R Z5606 u26 26) u90 90),Z1617,Z1617⟩,⟨(R u80 Z2481 80),Z7413,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3328⟩,⟨⟨Z994,(R Z4852 u8 8),Z994,Z994⟩,⟨Z1867,Z5763,Z1867,Z1867⟩,⟨(R u49 Z2694 49),Z7644,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3653⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4104,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1275 u26 26),Z5056,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2086,(R Z6672 u64 64),Z2086,Z2086⟩,Z2890⟩,⟨⟨(R u65 Z446 65),(R (R Z4455 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1515,Z5368,Z1515,Z1515⟩,⟨(R u107 Z2270 107),(R (R Z7033 u64 64) u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3186⟩,⟨⟨(R u80 Z758 80),(R Z4775 u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1659 80),(R (R Z5625 u26 26) u90 90),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2515 113),(R Z7485 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3434⟩,⟨⟨(R u116 Z1030 116),(R Z4871 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u109 Z1925 109),Z5828,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2762,Z7682,Z2762,Z2762⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3845,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1142 u70 70),(R Z4903 u8 8),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1981,(R Z6074 u70 70),Z1981,Z1981⟩,⟨Z2787,(R Z7765 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4262 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1392,(R (R Z5241 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2155,Z6821,Z2155,Z2155⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z554 107),Z4572,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1567 u90 90),(R (R (R Z5437 u22 22) u26 26) u90 90),(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R u109 Z2324 109),Z7116,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3252⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4804 u8 8) u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1771,(R (R Z5652 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u113 Z2557 113),Z7536,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1161 23),(R (R Z4980 u26 26) u90 90),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2035,Z6366,Z2035,Z2035⟩,⟨(R Z2836 u87 87),(R Z7802 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u23 Z317 23),(R Z4328 u22 22),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1419,Z5270,Z1419,Z1419⟩,⟨(R u43 Z2218 43),(R Z6883 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u124 (R u116 Z3092 116) 124)⟩,⟨⟨Z615,Z4680,Z615,Z615⟩,⟨(R u23 Z1587 23),(R (R Z5592 u26 26) u90 90),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7162 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u124 Z3302 124)⟩,⟨⟨Z970,(R Z4838 u8 8),Z970,Z970⟩,⟨(R u107 Z1828 107),Z5720,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 (R u116 Z2665 116) 124),Z7591,(R u124 (R u116 Z2665 116) 124),(R u124 (R u116 Z2665 116) 124)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4032 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1238,Z5016,Z1238,Z1238⟩,⟨Z2061,Z6588,Z2061,Z2061⟩,Z2869⟩,⟨⟨Z386,(R (R Z4438 u26 26) u90 90),Z386,Z386⟩,⟨Z1475,(R (R Z5340 u26 26) u90 90),Z1475,Z1475⟩,⟨(R u107 Z2238 107),(R (R Z7000 u64 64) u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u78 Z703 78),(R Z4744 u8 8),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1624 u87 87),(R (R Z5610 u26 26) u90 90),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2495 49),(R Z7433 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3353⟩,⟨⟨Z1001,(R Z4858 u8 8),Z1001,Z1001⟩,⟨(R u116 Z1877 116),Z5769,(R u116 Z1877 116),(R u116 Z1877 116)⟩,⟨(R u113 Z2714 113),Z7654,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3671⟩⟩,⟨⟨⟨Z175,(R Z4196 u22 22),Z175,Z175⟩,⟨Z1280,Z5198,Z1280,Z1280⟩,⟨Z2090,(R Z6708 u64 64),Z2090,Z2090⟩,(R u113 Z2934 113)⟩,⟨⟨Z474,(R (R Z4466 u26 26) u90 90),Z474,Z474⟩,⟨Z1519,Z5380,Z1519,Z1519⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7069,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4780 u8 8),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u80 Z1670 80),(R (R Z5630 u26 26) u90 90),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2521 113),Z7492,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3462⟩,⟨⟨(R u116 Z1035 116),(R Z4876 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1943,Z5841,Z1943,Z1943⟩,⟨Z2770,(R Z7687 u64 64),Z2770,Z2770⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1077,(R Z4883 u8 8),Z1077,Z1077⟩,⟨Z1959,Z5848,Z1959,Z1959⟩,⟨Z2775,Z7737,Z2775,Z2775⟩⟩,⟨⟨Z184,Z4212,Z184,Z184⟩,⟨(R Z1304 u90 90),(R (R (R Z5209 u22 22) u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2096,(R (R Z6730 u64 64) u70 70),Z2096,Z2096⟩,(R u124 Z2973 124)⟩,⟨⟨(R Z509 u90 90),Z4516,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5403,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2300 45),Z7083,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4788 u8 8),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5636 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),Z7508,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1149 23),Z4932,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R (R Z1995 u70 70) u110 110),Z6122,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2804,Z7778,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z239 65),Z4293,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1398,Z5247,Z1398,Z1398⟩,⟨Z2196,Z6849,Z2196,Z2196⟩,(R u107 Z3037 107)⟩,⟨⟨Z565,Z4596,Z565,Z565⟩,⟨Z1576,(R Z5447 u22 22),Z1576,Z1576⟩,⟨(R u45 Z2330 45),Z7134,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3262⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R (R Z4826 u8 8) u26 26) u90 90),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1779,Z5666,Z1779,Z1779⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7551 u64 64),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3984 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1167 23),(R (R Z4985 u26 26) u90 90),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2046,Z6466,Z2046,Z2046⟩,⟨Z2843,(R Z7822 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z333,(R (R Z4425 u26 26) u90 90),Z333,Z333⟩,⟨Z1447,Z5277,Z1447,Z1447⟩,⟨(R u43 Z2225 43),(R Z6938 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4716,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u23 Z1592 23),(R (R Z5598 u26 26) u90 90),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R Z2456 u64 64),(R Z7289 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3314⟩,⟨⟨(R Z985 u87 87),(R Z4844 u8 8),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1850,Z5741,Z1850,Z1850⟩,⟨(R u124 (R u116 Z2672 116) 124),(R Z7611 u64 64),(R u124 (R u116 Z2672 116) 124),(R u124 (R u116 Z2672 116) 124)⟩,Z3618⟩⟩,⟨⟨⟨Z141,(R (R Z4070 u26 26) u90 90),Z141,Z141⟩,⟨Z1243,Z5037,Z1243,Z1243⟩,⟨Z2078,(R Z6599 u64 64),Z2078,Z2078⟩,Z2874⟩,⟨⟨(R u80 Z397 80),(R (R Z4448 u26 26) u90 90),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1503,(R (R Z5346 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u43 Z2243 43),(R (R Z7008 u64 64) u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3176⟩,⟨⟨(R Z747 u16 16),(R Z4750 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1647 u64 64),(R (R Z5616 u26 26) u90 90),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2508 113),Z7455,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3375⟩,⟨⟨(R u116 Z1019 116),(R Z4863 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1883 116),Z5777,(R u116 Z1883 116),(R u116 Z1883 116)⟩,⟨(R u113 Z2726 113),Z7661,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1091 u87 87),(R Z4890 u8 8),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1965,Z5864,Z1965,Z1965⟩,⟨Z2779,Z7748,Z2779,Z2779⟩⟩,⟨⟨Z188,Z4232,Z188,Z188⟩,⟨Z1362,(R Z5217 u22 22),Z1362,Z1362⟩,⟨Z2100,Z6790,Z2100,Z2100⟩,(R u124 Z2986 124)⟩,⟨⟨(R u43 Z522 43),Z4536,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u78 Z1553 78),Z5411,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2311 45),(R Z7094 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3237⟩,⟨⟨(R u80 Z828 80),(R Z4792 u8 8),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1742,(R (R Z5641 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7522,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1154 23),Z4942,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2018,Z6302,Z2018,Z2018⟩,⟨Z2818,(R Z7786 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z4306,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1408,Z5258,Z1408,Z1408⟩,⟨(R Z2203 u110 110),Z6859,(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z588 u16 16),Z4620,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u23 Z1580 23),(R Z5484 u22 22),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2335 45),Z7142,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3293⟩,⟨⟨(R Z931 u90 90),(R (R (R Z4830 u8 8) u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1784,Z5672,Z1784,Z1784⟩,⟨(R u113 Z2614 113),(R Z7565 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4000 u8 8) u26 26) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1172 23),(R (R Z4990 u26 26) u90 90),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2050,(R Z6490 u64 64),Z2050,Z2050⟩,⟨(R (R Z2861 u52 52) u64 64),(R Z7841 u64 64),(R (R Z2861 u52 52) u64 64),(R (R Z2861 u52 52) u64 64)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4429 u26 26) u90 90),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u124 Z1458 124),Z5296,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2230 107),(R Z6976 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u109 Z657 109),(R (R Z4736 u8 8) u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1610,(R (R Z5602 u26 26) u90 90),Z1610,Z1610⟩,⟨(R (R Z2460 u16 16) u64 64),Z7403,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3322⟩,⟨⟨Z990,(R Z4849 u8 8),Z990,Z990⟩,⟨(R Z1862 u52 52),Z5746,(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R u49 Z2682 49),(R Z7631 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3635⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4092,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1251 u87 87),Z5047,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2082,Z6638,Z2082,Z2082⟩,(R u116 Z2879 116)⟩,⟨⟨(R u1 Z423 1),(R (R Z4452 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1509,(R (R Z5351 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u43 Z2249 43),(R (R Z7021 u64 64) u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 Z752 80),(R Z4772 u8 8),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5621 u26 26) u90 90),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z7464,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3382⟩,⟨⟨(R u116 Z1025 116),(R Z4868 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u45 Z1899 45),Z5792,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2748,Z7675,Z2748,Z2748⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,(R Z4897 u8 8),Z1128,Z1128⟩,⟨Z1970,Z5984,Z1970,Z1970⟩,⟨Z2783,Z7755,Z2783,Z2783⟩⟩,⟨⟨Z193,Z4246,Z193,Z193⟩,⟨Z1387,(R (R Z5238 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6798,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u107 Z547 107),Z4566,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1560,(R (R (R Z5434 u22 22) u26 26) u90 90),Z1560,Z1560⟩,⟨(R u109 Z2321 109),Z7110,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3244⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4797 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1768,(R (R Z5646 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u113 Z2554 113),(R Z7530 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1158 23),(R Z4959 u22 22),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2025,Z6354,Z2025,Z2025⟩,⟨Z2830,(R Z7795 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z300,(R (R (R Z4319 u22 22) u26 26) u90 90),Z300,Z300⟩,⟨Z1412,Z5266,Z1412,Z1412⟩,⟨(R u43 Z2213 43),(R Z6873 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 (R u116 Z3089 116) 124)⟩,⟨⟨Z593,Z4636,Z593,Z593⟩,⟨Z1584,(R (R Z5589 u26 26) u90 90),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7152,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u124 Z3297 124)⟩,⟨⟨Z936,(R (R (R Z4834 u8 8) u26 26) u90 90),Z936,Z936⟩,⟨(R u107 Z1818 107),Z5711,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 (R u116 Z2662 116) 124),(R Z7577 u64 64),(R u124 (R u116 Z2662 116) 124),(R u124 (R u116 Z2662 116) 124)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4012 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1210 23),Z5011,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2055,Z6578,Z2055,Z2055⟩,⟨(R (R Z2866 u52 52) u64 64),(R Z7852 u64 64),(R (R Z2866 u52 52) u64 64),(R (R Z2866 u52 52) u64 64)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4434 u26 26) u90 90),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1467,Z5305,Z1467,Z1467⟩,⟨(R u107 Z2235 107),(R Z6995 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u109 Z664 109),(R Z4741 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1619 u87 87),(R (R Z5607 u26 26) u90 90),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R Z2482 u110 110),Z7416,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3337⟩,⟨⟨Z995,(R Z4854 u8 8),Z995,Z995⟩,⟨(R u116 Z1869 116),Z5764,(R u116 Z1869 116),(R u116 Z1869 116)⟩,⟨(R u113 Z2708 113),Z7646,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3654⟩⟩,⟨⟨⟨Z172,Z4108,Z172,Z172⟩,⟨(R Z1276 u26 26),(R (R Z5195 u26 26) u90 90),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2087,(R Z6698 u64 64),Z2087,Z2087⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z449 65),(R (R Z4456 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1516,Z5372,Z1516,Z1516⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7035 u64 64) u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3193⟩,⟨⟨Z776,(R Z4776 u8 8),Z776,Z776⟩,⟨(R u80 Z1661 80),(R (R Z5626 u26 26) u90 90),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2516 113),(R Z7487 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3436⟩,⟨⟨(R u116 Z1031 116),(R Z4872 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u109 Z1930 109),Z5831,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2764,(R Z7684 u64 64),Z2764,Z2764⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1143,(R (R Z4924 u26 26) u90 90),Z1143,Z1143⟩,⟨(R Z1990 u110 110),(R Z6078 u70 70),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2795,Z7766,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z231 65),Z4270,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1393,(R (R Z5242 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2175,(R Z6828 u64 64),Z2175,Z2175⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u107 Z556 107),Z4576,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,(R (R (R Z5438 u22 22) u26 26) u90 90),Z1572,Z1572⟩,⟨(R u109 Z2325 109),(R Z7117 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3255⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4805 u8 8) u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1772,Z5653,Z1772,Z1772⟩,⟨(R u113 Z2558 113),(R Z7538 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1162 23),(R (R Z4981 u26 26) u90 90),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2038,Z6368,Z2038,Z2038⟩,⟨(R Z2837 u87 87),Z7804,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z318,(R Z4340 u22 22),Z318,Z318⟩,⟨Z1421,Z5271,Z1421,Z1421⟩,⟨(R u43 Z2221 43),(R Z6889 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 (R u116 Z3093 116) 124)⟩,⟨⟨Z618,Z4688,Z618,Z618⟩,⟨Z1588,(R (R Z5593 u26 26) u90 90),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7167,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u124 Z3303 124)⟩,⟨⟨Z971,(R Z4839 u8 8),Z971,Z971⟩,⟨(R u107 Z1830 107),Z5724,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u124 (R u116 Z2668 116) 124),Z7599,(R u124 (R u116 Z2668 116) 124),(R u124 (R u116 Z2668 116) 124)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4036 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1239,Z5019,Z1239,Z1239⟩,⟨Z2063,Z6590,Z2063,Z2063⟩,Z2870⟩,⟨⟨(R u80 Z387 80),(R (R Z4440 u26 26) u90 90),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1477,(R (R Z5341 u26 26) u90 90),Z1477,Z1477⟩,⟨(R u107 Z2239 107),(R Z7002 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4745 u8 8),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1625,(R (R Z5611 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u49 Z2499 49),Z7444,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3357⟩,⟨⟨Z1003,(R Z4859 u8 8),Z1003,Z1003⟩,⟨Z1878,Z5770,Z1878,Z1878⟩,⟨(R u113 Z2718 113),Z7656,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3672⟩⟩,⟨⟨⟨Z178,(R (R Z4202 u26 26) u90 90),Z178,Z178⟩,⟨Z1292,Z5202,Z1292,Z1292⟩,⟨Z2091,(R Z6710 u64 64),Z2091,Z2091⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4468 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1523,Z5382,Z1523,Z1523⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7072,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4782 u8 8),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u80 Z1671 80),(R (R Z5631 u26 26) u90 90),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨Z2522,(R Z7500 u64 64),Z2522,Z2522⟩,Z3463⟩,⟨⟨Z1036,(R Z4878 u8 8),Z1036,Z1036⟩,⟨Z1950,Z5842,Z1950,Z1950⟩,⟨Z2771,(R Z7704 u64 64),Z2771,Z2771⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1078,(R Z4884 u8 8),Z1078,Z1078⟩,⟨Z1961,Z5852,Z1961,Z1961⟩,⟨Z2776,(R Z7740 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z185,Z4216,Z185,Z185⟩,⟨(R Z1305 u90 90),(R Z5213 u22 22),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2097,Z6741,Z2097,Z2097⟩,(R u124 Z2975 124)⟩,⟨⟨Z512,Z4520,Z512,Z512⟩,⟨Z1547,Z5406,Z1547,Z1547⟩,⟨(R u45 Z2301 45),Z7086,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4789 u8 8),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5637 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),Z7509,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1151 23),Z4935,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1996,Z6134,Z1996,Z1996⟩,⟨(R u23 Z2807 23),(R Z7781 u64 64),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z244 u70 70),Z4294,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1399,Z5248,Z1399,Z1399⟩,⟨Z2197,Z6852,Z2197,Z2197⟩,(R u107 Z3041 107)⟩,⟨⟨Z579,Z4600,Z579,Z579⟩,⟨(R u23 Z1577 23),(R Z5473 u22 22),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2331 45),Z7137,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3263⟩,⟨⟨Z921,(R (R (R Z4827 u8 8) u26 26) u90 90),Z921,Z921⟩,⟨Z1780,Z5667,Z1780,Z1780⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7553,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3997 u8 8) u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1168 23),(R (R Z4986 u26 26) u90 90),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2047,Z6469,Z2047,Z2047⟩,⟨Z2844,(R Z7829 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z335,(R (R Z4426 u26 26) u90 90),Z335,Z335⟩,⟨(R u124 Z1448 124),Z5287,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2226 107),(R Z6947 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3105⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4720,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1599,(R (R Z5599 u26 26) u90 90),Z1599,Z1599⟩,⟨(R Z2457 u16 16),(R Z7291 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3317⟩,⟨⟨Z986,(R Z4845 u8 8),Z986,Z986⟩,⟨(R Z1858 u52 52),Z5742,(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R u116 Z2673 116),(R Z7617 u64 64),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3619⟩⟩,⟨⟨⟨Z150,(R (R Z4072 u26 26) u90 90),Z150,Z150⟩,⟨Z1246,Z5040,Z1246,Z1246⟩,⟨Z2079,(R Z6600 u64 64),Z2079,Z2079⟩,Z2875⟩,⟨⟨Z398,(R (R Z4449 u26 26) u90 90),Z398,Z398⟩,⟨Z1505,(R (R Z5347 u26 26) u90 90),Z1505,Z1505⟩,⟨(R u43 Z2244 43),(R Z7010 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3177⟩,⟨⟨(R Z748 u16 16),(R Z4768 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5617 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z7457,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3376⟩,⟨⟨Z1021,(R Z4864 u8 8),Z1021,Z1021⟩,⟨Z1885,Z5779,Z1885,Z1885⟩,⟨Z2731,Z7667,Z2731,Z2731⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1094 u87 87),(R Z4893 u8 8),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1966,Z5865,Z1966,Z1966⟩,⟨Z2780,Z7750,Z2780,Z2780⟩⟩,⟨⟨Z190,Z4234,Z190,Z190⟩,⟨Z1381,(R (R Z5235 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2101,(R Z6792 u64 64),Z2101,Z2101⟩,Z2989⟩,⟨⟨(R u43 Z525 43),Z4540,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1554,(R (R (R Z5431 u22 22) u26 26) u90 90),Z1554,Z1554⟩,⟨(R u45 Z2312 45),Z7098,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3239⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4793 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1754,(R (R Z5642 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7523,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1155 23),Z4947,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2020,Z6304,Z2020,Z2020⟩,⟨Z2819,Z7791,Z2819,Z2819⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z4312,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1409,Z5260,Z1409,Z1409⟩,⟨(R Z2204 u110 110),(R Z6862 u64 64),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u124 Z3079 124)⟩,⟨⟨(R Z590 u16 16),Z4624,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u23 Z1581 23),(R Z5499 u22 22),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2337 45),(R Z7144 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3294⟩,⟨⟨Z932,(R (R (R Z4831 u8 8) u26 26) u90 90),Z932,Z932⟩,⟨(R u43 Z1789 43),Z5680,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),(R Z7566 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4004 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,Z5000,Z1201,Z1201⟩,⟨Z2051,(R Z6492 u64 64),Z2051,Z2051⟩,⟨(R (R Z2862 u52 52) u64 64),(R Z7842 u64 64),(R (R Z2862 u52 52) u64 64),(R (R Z2862 u52 52) u64 64)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4430 u26 26) u90 90),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u124 Z1459 124),Z5298,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2232 107),(R Z6979 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4738 u8 8) u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1611,(R (R Z5603 u26 26) u90 90),Z1611,Z1611⟩,⟨(R u80 Z2479 80),Z7408,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3324⟩,⟨⟨Z991,(R Z4850 u8 8),Z991,Z991⟩,⟨(R Z1863 u52 52),Z5753,(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨(R u49 Z2687 49),(R Z7632 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3637⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4100,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1252 u87 87),Z5049,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2083,(R Z6650 u64 64),Z2083,Z2083⟩,(R u116 Z2884 116)⟩,⟨⟨(R u65 Z434 65),(R (R Z4453 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1513,Z5362,Z1513,Z1513⟩,⟨(R u43 Z2251 43),(R Z7023 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 Z755 80),(R Z4773 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1656,(R (R Z5623 u26 26) u90 90),Z1656,Z1656⟩,⟨(R u113 Z2513 113),(R Z7467 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3412⟩,⟨⟨(R u116 Z1028 116),(R Z4869 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u109 Z1918 109),Z5795,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2751,Z7676,Z2751,Z2751⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1134,(R Z4899 u8 8),Z1134,Z1134⟩,⟨Z1972,Z6000,Z1972,Z1972⟩,⟨Z2784,Z7756,Z2784,Z2784⟩⟩,⟨⟨Z194,Z4248,Z194,Z194⟩,⟨Z1389,(R (R Z5239 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6803,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u107 Z548 107),Z4568,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u78 Z1561 78),(R (R (R Z5435 u22 22) u26 26) u90 90),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2322 109),Z7111,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3246⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4798 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1769,(R (R Z5648 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u113 Z2555 113),Z7533,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1159 23),(R Z4961 u22 22),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2026,Z6356,Z2026,Z2026⟩,⟨Z2834,(R Z7796 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u23 Z314 23),(R (R (R Z4320 u22 22) u26 26) u90 90),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1413,Z5267,Z1413,Z1413⟩,⟨(R u43 Z2214 43),(R Z6880 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u80 Z604 80),Z4648,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1585,(R (R Z5590 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7156,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3298⟩,⟨⟨(R u23 Z941 23),(R (R (R Z4836 u8 8) u26 26) u90 90),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u107 Z1819 107),Z5712,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 (R u116 Z2663 116) 124),(R Z7587 u64 64),(R u124 (R u116 Z2663 116) 124),(R u124 (R u116 Z2663 116) 124)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4026 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1219,Z5013,Z1219,Z1219⟩,⟨Z2057,Z6580,Z2057,Z2057⟩,(R u116 Z2867 116)⟩,⟨⟨(R u80 Z384 80),(R (R Z4436 u26 26) u90 90),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1468,Z5306,Z1468,Z1468⟩,⟨(R u107 Z2236 107),(R Z6997 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4742 u8 8),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R Z1622 u87 87),(R (R Z5608 u26 26) u90 90),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2490 49),Z7426,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3339⟩,⟨⟨Z997,(R Z4855 u8 8),Z997,Z997⟩,⟨(R u116 Z1873 116),Z5766,(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨(R u113 Z2712 113),(R Z7651 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3656⟩⟩,⟨⟨⟨Z173,Z4116,Z173,Z173⟩,⟨(R Z1278 u26 26),Z5196,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2088,(R Z6700 u64 64),Z2088,Z2088⟩,(R u113 Z2928 113)⟩,⟨⟨Z459,(R (R Z4462 u26 26) u90 90),Z459,Z459⟩,⟨Z1517,Z5374,Z1517,Z1517⟩,⟨(R u107 Z2272 107),(R (R Z7036 u64 64) u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3195⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z4777 u8 8),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u80 Z1667 80),(R (R Z5627 u26 26) u90 90),(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u113 Z2517 113),(R Z7488 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3439⟩,⟨⟨(R u116 Z1033 116),(R Z4874 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u109 Z1931 109),Z5837,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2768,Z7685,Z2768,Z2768⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1145 u70 70),Z4927,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z6086 u70 70),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u23 Z2796 23),Z7772,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u65 Z232 65),Z4272,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1394,(R (R Z5243 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2176,Z6839,Z2176,Z2176⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u107 Z557 107),Z4588,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1573,(R (R (R Z5439 u22 22) u26 26) u90 90),Z1573,Z1573⟩,⟨(R u109 Z2326 109),Z7120,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3258⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z4806 u8 8) u22 22),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1774,Z5657,Z1774,Z1774⟩,⟨Z2575,Z7539,Z2575,Z2575⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1164 23),(R (R Z4982 u26 26) u90 90),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2041,Z6454,Z2041,Z2041⟩,⟨(R Z2838 u87 87),(R Z7807 u64 64),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4355 u22 22),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1430,Z5272,Z1430,Z1430⟩,⟨(R u43 Z2222 43),(R Z6894 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 (R u116 Z3095 116) 124)⟩,⟨⟨(R u45 Z631 45),Z4692,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u23 Z1589 23),(R (R Z5594 u26 26) u90 90),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7169 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3305⟩,⟨⟨Z982,(R Z4840 u8 8),Z982,Z982⟩,⟨Z1833,Z5727,Z1833,Z1833⟩,⟨(R u124 (R u116 Z2669 116) 124),Z7601,(R u124 (R u116 Z2669 116) 124),(R u124 (R u116 Z2669 116) 124)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4044 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1240,Z5020,Z1240,Z1240⟩,⟨Z2066,Z6592,Z2066,Z2066⟩,(R u116 Z2871 116)⟩,⟨⟨(R u80 Z388 80),(R (R Z4442 u26 26) u90 90),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1489,(R (R Z5342 u26 26) u90 90),Z1489,Z1489⟩,⟨(R u107 Z2240 107),(R Z7003 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R Z4746 u8 8),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1626,(R (R Z5612 u26 26) u90 90),Z1626,Z1626⟩,⟨(R u49 Z2505 49),Z7445,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3359⟩,⟨⟨Z1006,(R Z4860 u8 8),Z1006,Z1006⟩,⟨(R u116 Z1879 116),Z5772,(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨(R u113 Z2719 113),Z7657,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3680⟩⟩,⟨⟨⟨Z179,(R (R Z4204 u26 26) u90 90),Z179,Z179⟩,⟨Z1293,Z5203,Z1293,Z1293⟩,⟨Z2092,(R Z6712 u64 64),Z2092,Z2092⟩,Z2942⟩,⟨⟨(R u78 Z492 78),Z4476,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5386,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2277 107),Z7073,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z4783 u8 8),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1673,(R (R Z5632 u26 26) u90 90),Z1673,Z1673⟩,⟨(R u49 Z2527 49),Z7503,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3464⟩,⟨⟨Z1042,(R Z4879 u8 8),Z1042,Z1042⟩,⟨Z1953,Z5843,Z1953,Z1953⟩,⟨Z2772,(R Z7711 u64 64),Z2772,Z2772⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1089 u87 87),(R Z4885 u8 8),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1962,Z5855,Z1962,Z1962⟩,⟨Z2777,Z7744,Z2777,Z2777⟩⟩,⟨⟨Z186,Z4220,Z186,Z186⟩,⟨Z1306,(R Z5214 u22 22),Z1306,Z1306⟩,⟨Z2098,Z6745,Z2098,Z2098⟩,(R u124 Z2983 124)⟩,⟨⟨(R u43 Z519 43),Z4524,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u78 Z1548 78),Z5408,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2309 45),Z7087,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4790 u8 8),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5638 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),Z7510,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1152 23),Z4936,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2006,Z6136,Z2006,Z2006⟩,⟨Z2815,Z7783,Z2815,Z2815⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z4295,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1403,Z5253,Z1403,Z1403⟩,⟨Z2201,(R Z6855 u64 64),Z2201,Z2201⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z586 u16 16),Z4604,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1578,(R Z5477 u22 22),Z1578,Z1578⟩,⟨(R u45 Z2332 45),Z7138,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u124 Z3291 124)⟩,⟨⟨Z922,(R (R (R Z4828 u8 8) u26 26) u90 90),Z922,Z922⟩,⟨Z1781,Z5670,Z1781,Z1781⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7561,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z3998 u8 8) u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1170 23),(R (R Z4987 u26 26) u90 90),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2048,Z6470,Z2048,Z2048⟩,⟨Z2850,(R Z7831 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z341,(R (R Z4427 u26 26) u90 90),Z341,Z341⟩,⟨(R u124 Z1449 124),Z5290,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2228 107),(R (R Z6958 u64 64) u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4734 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1602,(R (R Z5600 u26 26) u90 90),Z1602,Z1602⟩,⟨(R (R Z2458 u16 16) u64 64),Z7398,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3319⟩,⟨⟨(R Z988 u87 87),(R Z4847 u8 8),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1859,Z5743,Z1859,Z1859⟩,⟨(R u124 (R u116 Z2674 116) 124),(R Z7622 u64 64),(R u124 (R u116 Z2674 116) 124),(R u124 (R u116 Z2674 116) 124)⟩,Z3620⟩⟩,⟨⟨⟨Z156,Z4084,Z156,Z156⟩,⟨(R Z1248 u87 87),Z5042,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2080,(R Z6628 u64 64),Z2080,Z2080⟩,Z2876⟩,⟨⟨(R u80 Z399 80),(R (R Z4450 u26 26) u90 90),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1506,(R (R Z5348 u26 26) u90 90),Z1506,Z1506⟩,⟨(R u43 Z2246 43),(R (R Z7015 u64 64) u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z749 u16 16),(R (R Z4769 u8 8) u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5618 u26 26) u90 90),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z7459,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3378⟩,⟨⟨(R u116 Z1022 116),(R Z4866 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1890,Z5781,Z1890,Z1890⟩,⟨Z2734,(R Z7672 u64 64),Z2734,Z2734⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1122,(R Z4894 u8 8),Z1122,Z1122⟩,⟨Z1968,Z5871,Z1968,Z1968⟩,⟨Z2781,Z7751,Z2781,Z2781⟩⟩,⟨⟨Z191,Z4236,Z191,Z191⟩,⟨Z1382,(R (R Z5236 u26 26) u90 90),Z1382,Z1382⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6793,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2997 u90 90)⟩,⟨⟨(R u43 Z531 43),Z4556,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u78 Z1555 78),(R (R (R Z5432 u22 22) u26 26) u90 90),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 Z2319 109),Z7099,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3241⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4794 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,(R (R Z5643 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7525,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1156 23),Z4950,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2021,Z6312,Z2021,Z2021⟩,⟨Z2821,Z7792,Z2821,Z2821⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R (R Z4317 u22 22) u26 26) u90 90),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1410,Z5262,Z1410,Z1410⟩,⟨(R Z2206 u110 110),Z6863,(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u124 (R u116 Z3080 116) 124)⟩,⟨⟨(R Z591 u16 16),Z4628,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1582,(R (R Z5587 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7149,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u124 Z3295 124)⟩,⟨⟨(R Z933 u90 90),(R (R (R Z4832 u8 8) u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u43 Z1793 43),Z5682,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u124 (R u116 Z2659 116) 124),Z7569,(R u124 (R u116 Z2659 116) 124),(R u124 (R u116 Z2659 116) 124)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4008 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1206 23),Z5002,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2052,Z6540,Z2052,Z2052⟩,⟨(R Z2864 u64 64),(R Z7850 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4432 u26 26) u90 90),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1460 u90 90),Z5301,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2233 107),(R (R Z6981 u64 64) u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u109 Z660 109),(R Z4739 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1614,(R (R Z5604 u26 26) u90 90),Z1614,Z1614⟩,⟨(R u80 Z2480 80),(R Z7410 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3325⟩,⟨⟨Z992,(R Z4851 u8 8),Z992,Z992⟩,⟨(R u116 Z1866 116),Z5755,(R u116 Z1866 116),(R u116 Z1866 116)⟩,⟨(R u49 Z2688 49),(R Z7642 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3641⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4102,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1254,Z5050,Z1254,Z1254⟩,⟨Z2085,Z6658,Z2085,Z2085⟩,(R u116 Z2885 116)⟩,⟨⟨(R u65 Z440 65),(R (R Z4454 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1514,Z5363,Z1514,Z1514⟩,⟨(R u107 Z2269 107),(R (R Z7026 u64 64) u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u80 Z756 80),(R Z4774 u8 8),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u80 Z1657 80),(R (R Z5624 u26 26) u90 90),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2514 113),(R Z7478 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3432⟩,⟨⟨Z1029,(R Z4870 u8 8),Z1029,Z1029⟩,⟨(R u109 Z1924 109),Z5796,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2757 u22 22),(R Z7677 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1136,(R Z4900 u8 8),Z1136,Z1136⟩,⟨Z1975,(R Z6054 u70 70),Z1975,Z1975⟩,⟨Z2786,(R Z7758 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z195 1),Z4252,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1391,(R (R Z5240 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6805 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u107 Z551 107),Z4570,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u78 Z1565 78),(R (R (R Z5436 u22 22) u26 26) u90 90),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 Z2323 109),Z7114,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3250⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z4800 u8 8) u22 22) u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,(R (R Z5649 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u113 Z2556 113),Z7535,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1160 23),(R (R Z4979 u26 26) u90 90),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2032,Z6364,Z2032,Z2032⟩,⟨(R Z2835 u87 87),Z7797,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z315,(R Z4326 u22 22),Z315,Z315⟩,⟨Z1418,Z5269,Z1418,Z1418⟩,⟨(R u43 Z2217 43),(R Z6882 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u124 Z3091 124)⟩,⟨⟨Z607,Z4676,Z607,Z607⟩,⟨(R u23 Z1586 23),(R (R Z5591 u26 26) u90 90),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7157 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u124 Z3301 124)⟩,⟨⟨Z960,(R (R (R Z4837 u8 8) u26 26) u90 90),Z960,Z960⟩,⟨(R u107 Z1827 107),Z5716,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u116 Z2664 116),Z7590,(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4030 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5015,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2060,Z6586,Z2060,Z2060⟩,Z2868⟩,⟨⟨Z385,(R (R Z4437 u26 26) u90 90),Z385,Z385⟩,⟨Z1471,(R (R (R Z5314 u22 22) u26 26) u90 90),Z1471,Z1471⟩,⟨(R u107 Z2237 107),(R Z6998 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4743 u8 8),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R Z1623 u87 87),(R (R Z5609 u26 26) u90 90),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2492 49),Z7428,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3352⟩,⟨⟨Z1000,(R Z4857 u8 8),Z1000,Z1000⟩,⟨(R u116 Z1875 116),Z5768,(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨(R u113 Z2713 113),Z7652,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3658⟩⟩,⟨⟨⟨Z174,Z4120,Z174,Z174⟩,⟨(R Z1279 u26 26),Z5197,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2089,(R Z6706 u64 64),Z2089,Z2089⟩,(R u113 Z2930 113)⟩,⟨⟨Z463,(R (R Z4464 u26 26) u90 90),Z463,Z463⟩,⟨Z1518,Z5377,Z1518,Z1518⟩,⟨(R u107 Z2273 107),Z7068,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4779 u8 8),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u80 Z1668 80),(R (R Z5628 u26 26) u90 90),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2518 113),Z7489,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3460⟩,⟨⟨(R u116 Z1034 116),(R Z4875 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1939,Z5839,Z1939,Z1939⟩,⟨Z2769,(R Z7686 u64 64),Z2769,Z2769⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1146 u70 70),Z4929,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R (R Z1993 u70 70) u110 110),(R (R Z6098 u64 64) u70 70),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u23 Z2797 23),(R Z7775 u64 64),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u65 Z233 65),Z4274,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1395,(R (R Z5245 u26 26) u90 90),Z1395,Z1395⟩,⟨Z2177,Z6845,Z2177,Z2177⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u107 Z558 107),Z4590,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u23 Z1574 23),(R (R (R Z5441 u22 22) u26 26) u90 90),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2327 109),Z7129,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3260⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z4809 u8 8) u22 22),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1775,Z5662,Z1775,Z1775⟩,⟨(R u49 Z2588 49),Z7542,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3974 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1165 23),(R (R Z4983 u26 26) u90 90),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2043,Z6456,Z2043,Z2043⟩,⟨(R Z2839 u87 87),(R Z7814 u64 64),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4422 u26 26) u90 90),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1437 u26 26) u60 60),Z5275,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u43 Z2223 43),(R Z6908 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 (R u116 Z3096 116) 124)⟩,⟨⟨(R u45 Z633 45),Z4704,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u23 Z1590 23),(R (R Z5596 u26 26) u90 90),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨Z2435,(R Z7171 u64 64),Z2435,Z2435⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z983 u87 87),(R Z4842 u8 8),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1837,Z5731,Z1837,Z1837⟩,⟨(R u116 Z2670 116),Z7602,(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4048 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1241,Z5021,Z1241,Z1241⟩,⟨Z2076,(R Z6597 u64 64),Z2076,Z2076⟩,(R u116 Z2872 116)⟩,⟨⟨Z389,(R (R Z4444 u26 26) u90 90),Z389,Z389⟩,⟨Z1490,(R (R Z5344 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u107 Z2241 107),(R Z7005 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3153⟩,⟨⟨Z724,(R Z4747 u8 8),Z724,Z724⟩,⟨Z1630,(R (R Z5613 u26 26) u90 90),Z1630,Z1630⟩,⟨(R u113 Z2506 113),Z7450,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3372⟩,⟨⟨Z1016,(R Z4861 u8 8),Z1016,Z1016⟩,⟨(R u116 Z1880 116),Z5773,(R u116 Z1880 116),(R u116 Z1880 116)⟩,⟨(R u113 Z2720 113),(R Z7659 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3684⟩⟩,⟨⟨⟨Z180,Z4206,Z180,Z180⟩,⟨Z1299,Z5206,Z1299,Z1299⟩,⟨Z2094,(R Z6724 u70 70),Z2094,Z2094⟩,Z2946⟩,⟨⟨(R u78 Z498 78),Z4484,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1543 u14 14) u22 22),Z5392,(R (R Z1543 u14 14) u22 22),(R (R Z1543 u14 14) u22 22)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7075,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R Z3210 u110 110)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R (R Z4786 u8 8) u26 26) u90 90),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5633 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),Z7504,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3465⟩,⟨⟨(R Z1067 u22 22),(R Z4881 u8 8),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1955,Z5845,Z1955,Z1955⟩,⟨Z2773,(R Z7729 u64 64),Z2773,Z2773⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27801 ok27801)
