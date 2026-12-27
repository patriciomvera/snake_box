import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 855787293226024980) (lf 57349)) (node (lf 1302559) (lf 1008916278633300040) (lf 1302559) (lf 1302559)) (node (lf 105016045559979) (lf 139648580960286) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241755165) (lf 1004407180440879124) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605864921497911300) (lf 3440973) (lf 9002758795676143108132) (lf 79791760605864921497911300)) (node (lf 126455045701766) (lf 1116971880478474256) (lf 126455045701766) (lf 126455045701766)) (node (lf 97926681115941660810297348) (lf 109962706092076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 116010422763570) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387275) (lf 878288798419763216) (lf 9002812845468741419056) (lf 96216999387275)) (node (lf 130304812884109) (lf 112160387203096) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 102258876825654) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114652879) (lf 747672310303211528) (lf 17114652879) (lf 17114652879))) (node (node (lf 46731190509573) (lf 1008895937332641822) (lf 46731190509573) (lf 46731190509573)) (node (lf 32439150206995) (lf 1117009263874179100) (lf 32439150206995) (lf 32439150206995)) (node (lf 2023641) (lf 113263388508236) (lf 2023641) (lf 2023641)) (node (lf 16846250171) (lf 855787292689154060) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335435) (lf 3260715) (lf 1044925284241702948) (lf 1335435)) (node (lf 8191210140077751713934) (lf 1144030864524427348) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227823600260169882) (lf 102258474139688) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1013431976714764448) (lf 14161281104) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1138699) (lf 3490133) (lf 882808892064038948) (lf 1138699)) (node (lf 32438747504683) (lf 1008885487811084304) (lf 32438747504683) (lf 32438747504683)) (node (lf 98531217785703672605851654) (lf 1116988373153005614) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 1098994320306765886) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842271574514024582) (lf 774708756306296856) (lf 1062952878098710578) (lf 7600842271574514024582)) (node (lf 34637770743823) (lf 10603446300) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523156041) (lf 954876376337989686) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056519836713138) (lf 1062952875280138248) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087250813060) (lf 918828892922937388) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1482805) (lf 6641611579735509680158) (lf 1482805) (lf 1482805)) (node (lf 5973385241) (lf 139652204838996) (lf 5973385241) (lf 5973385241)) (node (lf 3252619) (lf 1044923084010487822) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 3391797) (lf 1098971778305130538) (lf 9463472261)) (node (lf 1368227) (lf 7822104113566684741648) (lf 1368227) (lf 1368227)) (node (lf 69823350956079) (lf 1008916274136809512) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892581) (lf 122606553006116) (lf 1892581) (lf 1892581))) (node (node (lf 15944059559941) (lf 3539297) (lf 8560090982201348735014) (lf 15944059559941)) (node (lf 8633913990596238000266) (lf 116557896908816) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 110514274869385) (lf 112161863598126) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941739) (lf 720657313366704136) (lf 1941739) (lf 1941739))) (node (node (lf 10035389090457605734408) (lf 1008913529116033048) (lf 8560172060188781084734) (lf 10035389090457605734408)) (node (lf 96218744414351) (lf 900815587817930780) (lf 96218744414351) (lf 96218744414351)) (node (lf 1745107) (lf 113262180548666) (lf 1745107) (lf 1745107)) (node (lf 1117027414004498612) (lf 7231790286609372577804) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1261056275853262868) (lf 1144021519413788718) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12685058197) (lf 837756396002263070) (lf 12685058197) (lf 12685058197)) (node (lf 16711884953) (lf 1004399483054063624) (lf 16711884953) (lf 16711884953)) (node (lf 3326221) (lf 738678309751390228) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 129754989854828) (lf 10134560903)) (node (lf 1026919682631049378) (lf 6420178585559972954128) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 105015844126878) (lf 7527055302971760164908) (lf 105015844126878) (lf 105015844126878)) (node (lf 7047258181) (lf 950356289807319082) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835717) (lf 3309941) (lf 801734197529428010) (lf 112711552835717)) (node (lf 130304007577771) (lf 95667712540696) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893197963) (lf 918833285130879028) (lf 13893197963) (lf 13893197963)) (node (lf 15906726061) (lf 103364831543304) (lf 15906726061) (lf 15906726061))) (node (node (lf 1204243) (lf 109964249595932) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 112155286831132) (lf 35737416605737) (lf 35737416605737)) (node (lf 8117540287063797563540) (lf 1008919572671742016) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121147509) (lf 738667310071709708) (lf 8121147509) (lf 8121147509))) (node (node (lf 1946378259) (lf 107214866481210) (lf 1946378259) (lf 1946378259)) (node (lf 16711590041) (lf 1116979577060065310) (lf 16711590041) (lf 16711590041)) (node (lf 1827019) (lf 950352989393338382) (lf 1827019) (lf 1827019)) (node (lf 3473689) (lf 6494001592850987663380) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 1062952876085444628) (lf 155659)) (node (lf 10551960982613777367054) (lf 927853686511222860) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 103916399648923) (lf 927837185984806952) (lf 103916399648923) (lf 103916399648923)) (node (lf 123160135106764) (lf 122606553661476) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 84122371432583) (lf 3440975) (lf 765702101975515172) (lf 84122371432583)) (node (lf 57727112241189) (lf 94567664025616) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377215173) (lf 116559775957036) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986815079) (lf 122608298721342) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938927759) (lf 89619861864464) (lf 1044938479454978096) (lf 96217938927759)) (node (lf 8707709976289488486540) (lf 123155503644696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062962225558880396) (lf 12482723894) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941737) (lf 7010528434717234380808) (lf 1941737) (lf 1941737))) (node (node (lf 83418980840616371656237060) (lf 95662008287272) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 92487031319406406334308386) (lf 16643981340) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728663) (lf 136353133035596) (lf 1728663) (lf 1728663)) (node (lf 17114816759) (lf 1062952875548573708) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 801732003874881574) (lf 7158066364012550996100)) (node (lf 123705863905425) (lf 15033172003) (lf 123705863905425) (lf 123705863905425)) (node (lf 12685099180) (lf 442408) (lf 12685099180) (lf 12685099180)) (node (lf 843877) (lf 134154579869812) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3473751) (lf 1098981674178215972) (lf 9597722763)) (node (lf 90068884532267570048622626) (lf 102264245534736) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13893165191) (lf 9150422825756193669166) (lf 13893165191) (lf 13893165191)) (node (lf 13282196222757367775272) (lf 720652915320127496) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 44531361898509) (lf 107212584697880) (lf 104466221760574) (lf 44531361898509)) (node (lf 11142112670088899641358) (lf 109955994943516) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 44535523123217) (lf 14227767350) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724918087124272316468) (lf 8560145008904202862600) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3691192343) (lf 11544059948) (lf 3691192343) (lf 3691192343)) (node (lf 64324987297813) (lf 7822203200455068467230) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901705) (lf 139654620758136) (lf 8120901705) (lf 8120901705)) (node (lf 3326211) (lf 747675608838094862) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 882802294725836848) (lf 10000375941)) (node (lf 29140078370853) (lf 783705503086903312) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216705591) (lf 1008918473160097832) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876131) (lf 1098994318561935396) (lf 1876131) (lf 1876131))) (node (node (lf 42334217805837) (lf 3211625) (lf 103365233737766) (lf 42334217805837)) (node (lf 26941055131661) (lf 139647641436176) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595131529) (lf 116559910174766) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056427) (lf 6567707497755597504520) (lf 2056427) (lf 2056427))) (node (node (lf 88520417992841) (lf 89620801110044) (lf 88520417992841) (lf 88520417992841)) (node (lf 11745452175) (lf 11677319196) (lf 11745452175) (lf 11745452175)) (node (lf 1744981) (lf 136351925076026) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 765699906978791436) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 107214866432054) (lf 10268893333) (lf 10268893333)) (node (lf 16443154581) (lf 1116979577059983390) (lf 16443154581) (lf 16443154581)) (node (lf 778267) (lf 116007604191240) (lf 778267) (lf 778267)) (node (lf 3408145) (lf 801728704534691860) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 127554087092304) (lf 11208351879)) (node (lf 1368103) (lf 8264852992934283558928) (lf 1368103) (lf 1368103)) (node (lf 139650795946142) (lf 7527082324569524437036) (lf 139650795946142) (lf 139650795946142)) (node (lf 7315693605) (lf 950367284923760682) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891648401546) (lf 3187075) (lf 103365502173226) (lf 918828891648401546)) (node (lf 103915460059277) (lf 10200989720) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928820162629) (lf 7822320306140008218676) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 6125057697579801018376) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10403094675) (lf 1335324) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681343016) (lf 136347495432220) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 729171) (lf 14227767360) (lf 729171) (lf 729171)) (node (lf 16712130793) (lf 6494019602851450667020) (lf 16712130793) (lf 16712130793))) (node (node (lf 10671579275) (lf 12483584058) (lf 10671579275) (lf 10671579275)) (node (lf 16644472984) (lf 109961766567966) (lf 16644472984) (lf 16644472984)) (node (lf 2056403) (lf 950367283044712462) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 747678907372978196) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 747687708834709540) (lf 1204357)) (node (lf 88521357582479) (lf 13691805772) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911276715) (lf 837768490630152232) (lf 105015911276715) (lf 105015911276715)) (node (lf 778271) (lf 116010289201200) (lf 778271) (lf 778271))) (node (node (lf 110511187370117) (lf 3211601) (lf 7010555471708161441828) (lf 110511187370117)) (node (lf 26940786647049) (lf 95667175669776) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907840311429) (lf 136350985551916) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577798375) (lf 127558315638888) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911367) (lf 1008913528579162128) (lf 855780691592855600) (lf 96217938911367)) (node (lf 26941189349415) (lf 783713199668314140) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322848423588720623686) (lf 113254932676662) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 15839592624) (lf 792708306576998408) (lf 15839592624) (lf 15839592624))) (node (node (lf 117108257235077) (lf 123156241842216) (lf 117108257235077) (lf 117108257235077)) (node (lf 133603213615283) (lf 900806791724859422) (lf 133603213615283) (lf 133603213615283)) (node (lf 2023623) (lf 9150593980134220103758) (lf 2023623) (lf 2023623)) (node (lf 8523817057) (lf 720657313769357326) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 1044926383753330726) (lf 2483101701)) (node (lf 123156108132496) (lf 1144037461594194016) (lf 123156108132496) (lf 123156108132496)) (node (lf 35738356244535) (lf 112155286831144) (lf 35738356244535) (lf 35738356244535)) (node (lf 827427) (lf 950352990869733412) (lf 827427) (lf 827427))) (node (node (lf 10403045515) (lf 3539291) (lf 1044925280483409956) (lf 10403045515)) (node (lf 102816082665643) (lf 1008885487811166224) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120437257) (lf 954858784151830574) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 630578719991365640) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 26939175837705) (lf 83567380529176) (lf 107764756643908) (lf 26939175837705)) (node (lf 11879702699) (lf 123151745089564) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395921) (lf 1144037459110920246) (lf 53331750395921) (lf 53331750395921)) (node (lf 136905641320661) (lf 1098953083654373384) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671562903) (lf 878304193596047406) (lf 10671562903) (lf 10671562903)) (node (lf 12148170917) (lf 9371729702649489375262) (lf 12148170917) (lf 12148170917)) (node (lf 14564368585) (lf 950337595827666952) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 846774596010393614) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 103366039699506) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 900799095143366672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638307647519) (lf 14227767336) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990891) (lf 122608164323366) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136398098442) (lf 3244397) (lf 7231979452087373643814) (lf 81000834017453136398098442)) (node (lf 59926403964941) (lf 10200776728) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262138234951729288) (lf 9371954891426951331886) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 666607517010395144) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316510998665) (lf 107214061027356) (lf 97316510998665) (lf 97316510998665)) (node (lf 7010555477762724118670) (lf 4295409692) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762974726248130400632852) (lf 954873077803057216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800631) (lf 87970326118412) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780629) (lf 113260637044790) (lf 10805780629) (lf 10805780629)) (node (lf 134702322458773) (lf 9150422816960100646942) (lf 134702322458773) (lf 134702322458773)) (node (lf 614427) (lf 122606285062156) (lf 614427) (lf 614427)) (node (lf 3522833) (lf 1062937482922655764) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3293511) (lf 1099008062188847212) (lf 7305658333200028598407)) (node (lf 88858040197222780681601030) (lf 783705503087001616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 565315) (lf 918828887084285996) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1098994318964588586) (lf 15906709733) (lf 15906709733))) (node (node (lf 43431850270727) (lf 3383707) (lf 8707718980185845383210) (lf 43431850270727)) (node (lf 97318390243469) (lf 927825091357048856) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947140) (lf 8265069185507607035956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2089191) (lf 7010501413119470108680) (lf 2089191) (lf 2089191))) (node (node (lf 7748434236364146507923) (lf 878297595452440606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132547092496) (lf 13422362652) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 680007) (lf 17046683712) (lf 680007) (lf 680007)) (node (lf 1121531563521933528) (lf 8707628891700623392780) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 837756402512576650) (lf 116559171977280) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576115755) (lf 8265069173412979130398) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056347) (lf 1098994317085540366) (lf 2056347) (lf 2056347)) (node (lf 3522845) (lf 765693305882492948) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 103365100175396) (lf 1204359)) (node (lf 8191075032088930599054) (lf 1008922877850550356) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9224227824150620029098) (lf 927840484519739432) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826975) (lf 14966816928) (lf 1826975) (lf 1826975))) (node (node (lf 900799099506311300) (lf 3375445) (lf 9002803831672416895012) (lf 900799099506311300)) (node (lf 10920688686960707141640) (lf 9150395787665754980368) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8412670170696942895236) (lf 98967723868206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892519) (lf 1044951124778221630) (lf 1892519) (lf 1892519))) (node (node (lf 7600770206283894702214) (lf 107212584484888) (lf 9002893910262034235440) (lf 7600770206283894702214)) (node (lf 26941189316623) (lf 918821190502694940) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322848423038629232654) (lf 139646432968758) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16443662515) (lf 855787292420718600) (lf 16443662515) (lf 16443662515))) (node (node (lf 954846693886673028) (lf 810742501865848876) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1089973376486105250) (lf 1008893184392364062) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1777753) (lf 9150593983432754987092) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 765699907113009166) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3195187) (lf 103365502828586) (lf 4630618117)) (node (lf 319523) (lf 17046986878) (lf 319523) (lf 319523)) (node (lf 35738356211759) (lf 524328) (lf 35738356211759) (lf 35738356211759)) (node (lf 942187) (lf 122608164306980) (lf 942187) (lf 942187))) (node (node (lf 13624500363) (lf 3440993) (lf 7010555472807673069606) (lf 13624500363)) (node (lf 102816082649227) (lf 7822320286348798918672) (lf 102816082649227) (lf 102816082649227)) (node (lf 99135164195684672269221896) (lf 1144009971319963694) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16712016073) (lf 846754804398145544) (lf 16712016073) (lf 16712016073))) (node (node (lf 10035244958226898321416) (lf 918841536568459288) (lf 129754989428816) (lf 10035244958226898321416)) (node (lf 105015240155279) (lf 11543085084) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 12482773050) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 846754804666581004) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 711652314142883974) (lf 918841538044854318) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 134702859460787) (lf 7600869293167915466782) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711950553) (lf 950349690455752712) (lf 16711950553) (lf 16711950553)) (node (lf 3178765) (lf 1044938477173276686) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 104466222415934) (lf 1006706695)) (node (lf 125906229502117) (lf 1116971880478375952) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015911243935) (lf 1144037459110920232) (lf 105015911243935) (lf 105015911243935)) (node (lf 8929278100447367282850) (lf 1044951123167608870) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112709673787531) (lf 3482023) (lf 9003056034351061729318) (lf 112709673787531)) (node (lf 59926403915789) (lf 83567179005976) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 927840484519755828) (lf 5302231115) (lf 5302231115)) (node (lf 13429720636300764741676) (lf 747685508200841224) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 792713258540826760) (lf 107214866432028) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 26941189365777) (lf 102258876825628) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510330671253) (lf 927853678659469376) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783987) (lf 6493992581253686394892) (lf 17114783987) (lf 17114783987))) (node (node (lf 14563942553) (lf 123158389325878) (lf 14563942553) (lf 14563942553)) (node (lf 11437260579116744491030) (lf 918821190502973470) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810643) (lf 1004407179904008204) (lf 1810643) (lf 1810643)) (node (lf 3293461) (lf 846766899831537684) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40133852274697) (lf 3457353) (lf 846768000416923684) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 918813493921382416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 102266124582956) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 1044957720908464176) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863667727) (lf 3539327) (lf 7010564485504485965872) (lf 43433863667727)) (node (lf 130304007577741) (lf 7822320290746845429784) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 9371900851529957670964) (lf 112713566560397) (lf 112713566560397)) (node (lf 2089135) (lf 9002749773083725561864) (lf 2089135) (lf 2089135))) (node (node (lf 29139004497941) (lf 89620801388574) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686289) (lf 13690830876) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038938879508502) (lf 123158724870216) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816755) (lf 8560081960708442816524) (lf 17114816755) (lf 17114816755))) (node (node (lf 1279072873654468628) (lf 1597504) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 11585104751532957909034) (lf 9371900839435329765406) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321741) (lf 950352989795991572) (lf 6510321741) (lf 6510321741)) (node (lf 3473695) (lf 7231916391796985692180) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 882808890990297108) (lf 90117)) (node (lf 10551960965571011592206) (lf 13423108168) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105016045559963) (lf 11543085096) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305045) (lf 122605479264276) (lf 15101305045) (lf 15101305045))) (node (node (lf 79791760605869319544422404) (lf 3457357) (lf 6494019616045590200356) (lf 79791760605869319544422404)) (node (lf 1035923583015338118) (lf 9664004112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943859833552900) (lf 7822338316140471222316) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 1062965522482430002) (lf 15369543845) (lf 15369543845))) (node (node (lf 113809185431691) (lf 89619861667856) (lf 855787295105073200) (lf 113809185431691)) (node (lf 6936768500368374268044) (lf 113259898847256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629901) (lf 954865381221548086) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114652847) (lf 8560036922513145774088) (lf 17114652847) (lf 17114652847))) (node (node (lf 46732801187861) (lf 1008913529518686238) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439284424723) (lf 14227767324) (lf 32439284424723) (lf 32439284424723)) (node (lf 1777815) (lf 116561923440716) (lf 1777815) (lf 1777815)) (node (lf 1144052310303654074) (lf 882808890453426188) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 1597579) (lf 3309867) (lf 1098968479770247204) (lf 1597579)) (node (lf 88521357598865) (lf 1144030866671910996) (lf 88521357598865) (lf 88521357598865)) (node (lf 103916399665325) (lf 4295409704) (lf 103916399665325) (lf 103916399665325)) (node (lf 1013431976714764448) (lf 14966587472) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1006739467) (lf 3539285) (lf 103365099520036) (lf 1006739467)) (node (lf 25841543503883) (lf 1116971880478588944) (lf 25841543503883) (lf 25841543503883)) (node (lf 13893181639) (lf 11677384750) (lf 13893181639) (lf 13893181639)) (node (lf 13282196222757368004680) (lf 1099000917376532542) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1187857) (lf 878296495538143256) (lf 1098981675117740082) (lf 1187857)) (node (lf 34637770711055) (lf 1144001175226662940) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 1008919572671742006) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 1098981672299167752) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 918828887084392492) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 783713200205316126) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288969) (lf 136354475212896) (lf 6510288969) (lf 6510288969)) (node (lf 3285391) (lf 1098966279539032078) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 801737501433020464) (lf 10000343173)) (node (lf 1400995) (lf 83572547584016) (lf 1400995) (lf 1400995)) (node (lf 69823350956063) (lf 13422362664) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 1044951123033391140) (lf 1925349) (lf 1925349))) (node (node (lf 24740957921293) (lf 3162467) (lf 9002812839971183280166) (lf 24740957921293)) (node (lf 8633913991695749628042) (lf 9150593946049359642640) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128106595147913) (lf 8265069182209072152622) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 6051198663690790535176) (lf 16846266603) (lf 16846266603))) (node (node (lf 79724190736521) (lf 10939990040) (lf 1098986069003206724) (lf 79724190736521)) (node (lf 11745452199) (lf 918829986595848220) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 116560715481146) (lf 1728707) (lf 1728707)) (node (lf 1117027414004367540) (lf 666609716033650700) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1261056275853262856) (lf 1116999922052169780) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 16443220149) (lf 86865714003998) (lf 16443220149) (lf 16443220149)) (node (lf 761931) (lf 116011094310920) (lf 761931) (lf 761931)) (node (lf 3162383) (lf 747685509006147604) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 134153036365940) (lf 11208302727)) (node (lf 1026915284114751620) (lf 6641539514444890226704) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 139650796044462) (lf 8264925065921484406828) (lf 139650796044462) (lf 139650796044462)) (node (lf 7047258149) (lf 950357389318963242) (lf 7047258149) (lf 7047258149))) (node (node (lf 774698310208405636) (lf 3252619) (lf 8560090984400371990570) (lf 774698310208405636)) (node (lf 103915460059301) (lf 810731500105793560) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634004080183119200394) (lf 927840484519837748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676941) (lf 87970057682952) (lf 15906676941) (lf 15906676941))) (node (node (lf 3422724115) (lf 112163272884252) (lf 3422724115) (lf 3422724115)) (node (lf 35737416605713) (lf 113254932676636) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834406036) (lf 1117005965339246656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121131113) (lf 8707601870102859120652) (lf 8121131113) (lf 8121131113))) (node (node (lf 3959660571) (lf 900827140340645946) (lf 3959660571) (lf 3959660571)) (node (lf 1474712) (lf 10603724830) (lf 1474712) (lf 1474712)) (node (lf 2056415) (lf 950357387439915022) (lf 2056415) (lf 2056415)) (node (lf 3490073) (lf 6567788569145960087572) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 1098981673104474132) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 954875282128011340) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138001394393267) (lf 1008901980485435432) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 116009618112550) (lf 794719) (lf 794719))) (node (node (lf 110510650499207) (lf 3457359) (lf 8707628904894762926116) (lf 110510650499207)) (node (lf 26940786663433) (lf 783705504295010320) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 9371900847131911159852) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 116011631607876) (lf 7047274567) (lf 7047274567))) (node (node (lf 113810124972175) (lf 900827137522073616) (lf 1062952877964492848) (lf 113810124972175)) (node (lf 8707709974640019669132) (lf 136349643374616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464460) (lf 1144016568389681206) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941681) (lf 765686708812726280) (lf 1941681) (lf 1941681))) (node (node (lf 99516071190675) (lf 107214866432040) (lf 99516071190675) (lf 99516071190675)) (node (lf 92487031301390908245950482) (lf 17046683676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1827015) (lf 139651667968076) (lf 1827015) (lf 1827015)) (node (lf 17114816703) (lf 1098981672567603212) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 1089541) (lf 3506479) (lf 103365234393126) (lf 1089541)) (node (lf 88521290481808) (lf 15033720928) (lf 88521290481808) (lf 88521290481808)) (node (lf 103916332548268) (lf 1008908577555300392) (lf 103916332548268) (lf 103916332548268)) (node (lf 876645) (lf 134155385176180) (lf 876645) (lf 876645))) (node (node (lf 10403029131) (lf 3539287) (lf 8560145024297365651492) (lf 10403029131)) (node (lf 90068884478223274941366282) (lf 900799095143661584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 102266258800686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757233557544) (lf 6493884492663606050824) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 26939175854089) (lf 878304192119652376) (lf 1044939579771912254) (lf 26939175854089)) (node (lf 97318524510375) (lf 112155286634524) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750412305) (lf 1144030862041055286) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434528969722038816768052) (lf 882780299124572168) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3691241495) (lf 13087637548) (lf 3691241495) (lf 3691241495)) (node (lf 1387172460461703188) (lf 8264925058224903012382) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5973286937) (lf 116009483362340) (lf 5973286937) (lf 5973286937)) (node (lf 3350935) (lf 846770197963816974) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 96767761317936) (lf 11074117765)) (node (lf 55528894308389) (lf 79168461307920) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638576082975) (lf 13690830888) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925351) (lf 950352991003951142) (lf 1925351) (lf 1925351))) (node (node (lf 80999653353768227677749252) (lf 3309929) (lf 1044938478783889446) (lf 80999653353768227677749252)) (node (lf 59926672416811) (lf 83565568294936) (lf 59926672416811) (lf 59926672416811)) (node (lf 1044953874296258756) (lf 9371900848231422787630) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1925323) (lf 846758102933078024) (lf 1925323) (lf 1925323))) (node (node (lf 97316511015049) (lf 107212987154460) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819226791) (lf 1144009971319816220) (lf 12819226791) (lf 12819226791)) (node (lf 64327135043605) (lf 139650460008506) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523817079) (lf 792721504743063564) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805780631) (lf 13086752822) (lf 10805780631) (lf 10805780631)) (node (lf 103915996881045) (lf 10603642910) (lf 103915996881045) (lf 103915996881045)) (node (lf 680011) (lf 122604673957896) (lf 680011) (lf 680011)) (node (lf 3440913) (lf 103364831641620) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 129753110380624) (lf 13355835527)) (node (lf 30239724216359) (lf 9150296708473952649232) (lf 30239724216359) (lf 30239724216359)) (node (lf 1144019321196232862) (lf 8264952087519248678956) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7852564549) (lf 116009885892650) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891447050372) (lf 3219847) (lf 1044938479052324906) (lf 918828891447050372)) (node (lf 130304812884139) (lf 102264782405656) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535388872717) (lf 7822338320538517733428) (lf 44535388872717) (lf 44535388872717)) (node (lf 2089195) (lf 6493992579054663139336) (lf 2089195) (lf 2089195))) (node (node (lf 12013707411) (lf 1597468) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 524316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 729159) (lf 15033172032) (lf 729159) (lf 729159)) (node (lf 16712114409) (lf 846770197829599244) (lf 16712114409) (lf 16712114409))) (node (node (lf 12550660251) (lf 13087752250) (lf 12550660251) (lf 12550660251)) (node (lf 2031768) (lf 9150503881753393463326) (lf 2031768) (lf 2031768)) (node (lf 1728667) (lf 116008006844430) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 8560036929110215540756) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 765702107344224292) (lf 1335429)) (node (lf 105014166282391) (lf 1144026468625399884) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015911211163) (lf 98960341893160) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843423) (lf 122607358967856) (lf 1843423) (lf 1843423))) (node (node (lf 110511187435657) (lf 3244369) (lf 792723699739787300) (lf 110511187435657)) (node (lf 57727649128485) (lf 810727101388193808) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172896167502018) (lf 139649520484396) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 129756533588076) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955783) (lf 10939924496) (lf 9002866888664269963312) (lf 113810124955783)) (node (lf 34637904994347) (lf 86865042718748) (lf 34637904994347) (lf 34637904994347)) (node (lf 100948774286038799349235726) (lf 116553870213174) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 8560081958509419560968) (lf 1990771) (lf 1990771))) (node (node (lf 117110136316053) (lf 123158389325864) (lf 117110136316053) (lf 117110136316053)) (node (lf 133602810945683) (lf 918821190502776862) (lf 133602810945683) (lf 133602810945683)) (node (lf 1630359) (lf 123159127523406) (lf 1630359) (lf 1630359)) (node (lf 8523817025) (lf 846758103335731214) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 1098969579281874982) (lf 4630585349)) (node (lf 1008894837821472912) (lf 1144037463741677664) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 35738356244527) (lf 113254932676648) (lf 35738356244527) (lf 35738356244527)) (node (lf 876647) (lf 1004399484933111844) (lf 876647) (lf 876647))) (node (node (lf 11476787339) (lf 3318163) (lf 9003056033251550101540) (lf 11476787339)) (node (lf 129204361732267) (lf 1116971880478670864) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729259970569) (lf 1008901980485582894) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016101) (lf 6124958618387998687240) (lf 16712016101) (lf 16712016101))) (node (node (lf 44531361882121) (lf 900809545872900120) (lf 1044942878306795588) (lf 44531361882121)) (node (lf 105015240155303) (lf 327708) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750363153) (lf 16643981366) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905641320629) (lf 5460875833932270125068) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10268893319) (lf 95668450885678) (lf 10268893319) (lf 10268893319)) (node (lf 12148170901) (lf 810734797969588254) (lf 12148170901) (lf 12148170901)) (node (lf 16711885013) (lf 950340894362599432) (lf 16711885013) (lf 16711885013)) (node (lf 3227913) (lf 855787292823371790) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 855781796473192498) (lf 13221798021)) (node (lf 88255274414891845003001860) (lf 918813493921284112) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216672815) (lf 1144030862041055272) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925315) (lf 950363986120392742) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017453136196747268) (lf 3309933) (lf 8560145025396877279270) (lf 81000834017453136196747268)) (node (lf 26941055082509) (lf 711652308303462424) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296258696) (lf 136351119769646) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1941613) (lf 8707529810309797806088) (lf 1941613) (lf 1941613))) (node (node (lf 97317584773261) (lf 10939187228) (lf 97317584773261) (lf 97317584773261)) (node (lf 1450033) (lf 123151745204252) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 1008916274136809536) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130803) (lf 1044923083876270092) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268876937) (lf 116559171977270) (lf 10268876937) (lf 10268876937)) (node (lf 9002857884217955877012) (lf 102265185058846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1007643) (lf 950352989259120652) (lf 1007643) (lf 1007643)) (node (lf 3358995) (lf 1098966279941685268) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1122313) (lf 3375433) (lf 6272640672762163413028) (lf 1122313)) (node (lf 88859811120685952419553314) (lf 810727101253877776) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 581699) (lf 1008900880973873196) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 116011094638640) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603766799) (lf 3441023) (lf 8560172049193664806954) (lf 25840603766799)) (node (lf 130304007577765) (lf 954846689523925016) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344237589254090412032012) (lf 9150512901047276126260) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1892559) (lf 7231862342004387381256) (lf 1892559) (lf 1892559))) (node (node (lf 1220629) (lf 89620801306654) (lf 1220629) (lf 1220629)) (node (lf 97318524526737) (lf 927853678659469340) (lf 97318524526737) (lf 97318524526737)) (node (lf 974931) (lf 7822338331533634011208) (lf 974931) (lf 974931)) (node (lf 2056315) (lf 846773496364531724) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 524323) (lf 51129237020685) (lf 51129237020685)) (node (lf 32439015923739) (lf 9150512888952648220702) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956932425629850) (lf 122606285127700) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359007) (lf 6567833605142233874452) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 855774099891798052) (lf 1335431)) (node (lf 8191210140627843104918) (lf 1117009268907638868) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224227824150620029082) (lf 954862082686615592) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 116011228725310) (lf 1843297) (lf 1843297))) (node (node (lf 900803497552822404) (lf 3391829) (lf 846774597486788644) (lf 900803497552822404)) (node (lf 10920940892388331929636) (lf 98965710602256) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8412670172895966150788) (lf 837765192095285294) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 1044957721847988286) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600842263877932630150) (lf 734173610880778264) (lf 1044931877553176624) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 927828389891653660) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893197967) (lf 13422362678) (lf 13893197967) (lf 13893197967)) (node (lf 16846348531) (lf 882808890184990728) (lf 16846348531) (lf 16846348531))) (node (node (lf 954862087250813074) (lf 94568939175980) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1089970077883973778) (lf 10603528222) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 6510288981) (lf 123159530176596) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 801728704132038670) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3227955) (lf 882798996190953514) (lf 2483200005)) (node (lf 352291) (lf 17047249022) (lf 352291) (lf 352291)) (node (lf 35738356211743) (lf 918844280247222312) (lf 35738356211743) (lf 35738356211743)) (node (lf 876611) (lf 950363985986175012) (lf 876611) (lf 876611))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 792724799251415078) (lf 7453250302387237781643)) (node (lf 6862972516324592599178) (lf 109960827043856) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99135754527527676485877768) (lf 8265042160611307880494) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117020816129425608) (lf 7010402333927667777544) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10035389073414974177288) (lf 927831143637172248) (lf 1062977068025610344) (lf 10035389073414974177288)) (node (lf 12819243183) (lf 95661135872028) (lf 12819243183) (lf 12819243183)) (node (lf 696403) (lf 1144016568389730362) (lf 696403) (lf 696403)) (node (lf 136905641074869) (lf 639588118269378572) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1253401) (lf 1008901984982138926) (lf 1253401) (lf 1253401)) (node (lf 134702322573477) (lf 8264952079822667284510) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272217) (lf 1004392885984198664) (lf 15101272217) (lf 15101272217)) (node (lf 3195149) (lf 1062952875682791438) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 107764757299268) (lf 2617319431)) (node (lf 125905692565637) (lf 9663905808) (lf 125905692565637) (lf 125905692565637)) (node (lf 140200551866543) (lf 16643981352) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 1044957720237375526) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743109) (lf 3178869) (lf 846773498377797674) (lf 95117487743109)) (node (lf 97318390292645) (lf 954846689523728408) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 1008905279020384308) (lf 13893214411) (lf 13893214411)) (node (lf 1639370194860736556) (lf 765699906710355976) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 792721505079378060) (lf 10939269148) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 35737416622121) (lf 12482723868) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206549) (lf 1008918473160097856) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114783975) (lf 846766899294666764) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877001) (lf 1335350) (lf 14563877001) (lf 14563877001)) (node (lf 11437512784544503578662) (lf 927828389891932190) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810635) (lf 950340894765252622) (lf 1810635) (lf 1810635)) (node (lf 3375385) (lf 7231862348601457147924) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926016521) (lf 3539273) (lf 7010510435711887654948) (lf 40134926016521)) (node (lf 95668720124038) (lf 927820693310341136) (lf 95668720124038) (lf 95668720124038)) (node (lf 1613893) (lf 11543248940) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 116011094655026) (lf 15906676933) (lf 15906676933))) (node (node (lf 81604190059559036492267526) (lf 878285499884830736) (lf 7231925414389403238448) (lf 81604190059559036492267526)) (node (lf 103915460010125) (lf 8265042148516679974936) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 123157382692916) (lf 130305886871693) (lf 130305886871693)) (node (lf 1695919) (lf 6494001586253917896712) (lf 1695919) (lf 1695919))) (node (node (lf 46731190542357) (lf 900827138461597726) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318457409680) (lf 1144026463994478620) (lf 97318457409680) (lf 97318457409680)) (node (lf 1777875) (lf 9371954905720602493000) (lf 1777875) (lf 1777875)) (node (lf 17114816747) (lf 8707655913298387664908) (lf 17114816747) (lf 17114816747))) (node (node (lf 1279072873654468620) (lf 918844288233209928) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 11585104751532957909018) (lf 9150593953745941037086) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321693) (lf 950357387842568212) (lf 6510321693) (lf 6510321693)) (node (lf 3490079) (lf 792714903646765076) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 103364025778196) (lf 90119)) (node (lf 10551960982613777399830) (lf 13423370312) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001528627387) (lf 810743593928343592) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101305037) (lf 1098994317488193556) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605869320014209030) (lf 3359055) (lf 846770199440212004) (lf 79791760605869320014209030)) (node (lf 26940786663461) (lf 774698304369164304) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747322053) (lf 112161729380396) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041038983332) (lf 1098994319501459506) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87420906365063) (lf 107212047826960) (lf 882808892869345328) (lf 87420906365063)) (node (lf 8707709976289488486564) (lf 116558433779736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472097464516) (lf 1008908577555300406) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114456239) (lf 6494019600652427411464) (lf 17114456239) (lf 17114456239))) (node (node (lf 83418980732527781374738436) (lf 10940039198) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 63225610002451) (lf 1144030862041055260) (lf 63225610002451) (lf 63225610002451)) (node (lf 1728711) (lf 9150593979034708475980) (lf 1728711) (lf 1728711)) (node (lf 2089087) (lf 103363488907276) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3359023) (lf 765703206855852070) (lf 1335443)) (node (lf 123705863954585) (lf 1117015863829921888) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916332548268) (lf 109955995058216) (lf 103916332548268) (lf 103916332548268)) (node (lf 123709958095008) (lf 127558315409512) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 2885787659) (lf 3359063) (lf 1044938478649671716) (lf 2885787659)) (node (lf 58827831894059) (lf 9664118800) (lf 58827831894059) (lf 58827831894059)) (node (lf 15503794375) (lf 1144009971319881774) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757368004648) (lf 134155384815696) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9346855575561) (lf 783715955561054232) (lf 1044932977064804402) (lf 9346855575561)) (node (lf 11142112670088899674150) (lf 95660598951964) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 44535523155985) (lf 1117005965339246646) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528306045013) (lf 7231979435594699227144) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2080579607) (lf 1008900885470511148) (lf 2080579607) (lf 2080579607)) (node (lf 64324987412517) (lf 6862972508620426952734) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120967257) (lf 9372063005305799114848) (lf 8120967257) (lf 8120967257)) (node (lf 3293443) (lf 846766899428884494) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3506485) (lf 103365905481776) (lf 11074084997)) (node (lf 1466531) (lf 711647907975233552) (lf 1466531) (lf 1466531)) (node (lf 34638576148527) (lf 1144024264971190312) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990885) (lf 1044957720103157796) (lf 1990885) (lf 1990885))) (node (node (lf 42333143965709) (lf 3309923) (lf 855787294433984550) (lf 42333143965709)) (node (lf 1417261) (lf 123154966773776) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 9150512897748741242926) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 6272559592575707807752) (lf 15906726091) (lf 15906726091))) (node (node (lf 88520417992845) (lf 13087473688) (lf 88520417992845) (lf 88520417992845)) (node (lf 105015105904783) (lf 927837185984806940) (lf 105015105904783) (lf 105015105904783)) (node (lf 1990867) (lf 9371900854828492554298) (lf 1990867) (lf 1990867)) (node (lf 1103514964915290292) (lf 738678309214519308) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1261056275853246472) (lf 13087703092) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12148056213) (lf 954849988058726430) (lf 12148056213) (lf 12148056213)) (node (lf 1007709) (lf 950363984107126792) (lf 1007709) (lf 1007709)) (node (lf 3293455) (lf 765699907515662356) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 1098982773421408318) (lf 13355786375)) (node (lf 1026919682161262724) (lf 711647910256951312) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 139650796044446) (lf 95669054717996) (lf 139650796044446) (lf 139650796044446)) (node (lf 7852630117) (lf 116011094589482) (lf 7852630117) (lf 7852630117))) (node (node (lf 918813498284261508) (lf 3424633) (lf 855787294702420010) (lf 918813498284261508)) (node (lf 95119232770189) (lf 98966247473176) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 12080119860) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 1044923083607834632) (lf 15906676909) (lf 15906676909))) (node (node (lf 82814444134824463330082835) (lf 116559171977244) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416572945) (lf 116553870213148) (lf 35737416572945) (lf 35737416572945)) (node (lf 9002984002601856041108) (lf 13825065024) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872496543863466164312) (lf 846767998806310924) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3959676955) (lf 918841538850160698) (lf 3959676955) (lf 3959676955)) (node (lf 2031796) (lf 1144001175226941470) (lf 2031796) (lf 2031796)) (node (lf 1826971) (lf 116011094360078) (lf 1826971) (lf 1826971)) (node (lf 3522841) (lf 846767999343181844) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 882786896194338836) (lf 1106053)) (node (lf 88521357615247) (lf 954875284275494988) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399583387) (lf 1116988373152940072) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 122606687879206) (lf 778319) (lf 778319))) (node (node (lf 110511187370119) (lf 3490127) (lf 6567833613938326896676) (lf 110511187370119)) (node (lf 57727649128487) (lf 8264925050528321617936) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377247941) (lf 123156845821996) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 14161510480) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911371) (lf 918841536031588368) (lf 1098981674983522352) (lf 96217938911371)) (node (lf 8707709976289488437388) (lf 139648178307096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 109955995140150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908913) (lf 846773496096096264) (lf 1908913) (lf 1908913))) (node (node (lf 117108257235091) (lf 13086752808) (lf 117108257235091) (lf 117108257235091)) (node (lf 92487031319405306755432466) (lf 810734797835272222) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2023647) (lf 116562057658446) (lf 2023647) (lf 2023647)) (node (lf 17114783935) (lf 855760900383555596) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 872488965) (lf 3522863) (lf 855775199403425830) (lf 872488965)) (node (lf 1008894837821472912) (lf 15033172035) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12685050028) (lf 12482723880) (lf 12685050028) (lf 12685050028)) (node (lf 942181) (lf 950350791846445092) (lf 942181) (lf 942181))) (node (node (lf 11476770955) (lf 3359067) (lf 8707718976887310499876) (lf 11476770955)) (node (lf 90068884532266470469812234) (lf 918813493921579024) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 9371783754641110941742) (lf 1646665) (lf 1646665)) (node (lf 16712016103) (lf 846753704886501384) (lf 16712016103) (lf 16712016103))) (node (node (lf 44531361898505) (lf 83567178965016) (lf 1062953978281427006) (lf 44531361898505)) (node (lf 105015240155307) (lf 113254932480028) (lf 105015240155307) (lf 105015240155307)) (node (lf 53331750395977) (lf 1117015860944044086) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724904574675183108148) (lf 1044909887320621064) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3691175943) (lf 95668450803758) (lf 3691175943) (lf 3691175943)) (node (lf 1387172460461588500) (lf 9150368773764572102686) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120901657) (lf 116009886015530) (lf 8120901657) (lf 8120901657)) (node (lf 3514795) (lf 846773496498749454) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 1044931881311469616) (lf 13221601413)) (node (lf 88253503491431971867082756) (lf 837748699420655632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705583) (lf 1008919572671741992) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990887) (lf 1004399485067329574) (lf 1990887) (lf 1990887))) (node (node (lf 81000833945388945089052676) (lf 3342697) (lf 1062952877293404198) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 83567178907672) (lf 24741897609229) (lf 24741897609229)) (node (lf 972888033719779464) (lf 9150593962542034059310) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1925291) (lf 7010429355525432049672) (lf 1925291) (lf 1925291))) (node (node (lf 97317584773263) (lf 94568939094044) (lf 97317584773263) (lf 97317584773263)) (node (lf 11745419407) (lf 12080021532) (lf 11745419407) (lf 11745419407)) (node (lf 102762974726248130400632900) (lf 918844280247222336) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 103364831576076) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893321) (lf 109964249595958) (lf 10268893321) (lf 10268893321)) (node (lf 134702859460773) (lf 1144001175226859550) (lf 134702859460773) (lf 134702859460773)) (node (lf 679963) (lf 1044957718224109576) (lf 679963) (lf 679963)) (node (lf 3457297) (lf 855771900063236116) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 134151156957264) (lf 11208417415)) (node (lf 30239724199943) (lf 86871082516496) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592305) (lf 98967589650476) (lf 4362592305) (lf 4362592305)) (node (lf 7852564517) (lf 1044951123436044330) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828891648401540) (lf 3416479) (lf 1062952877561839658) (lf 918828891648401540)) (node (lf 130303739125901) (lf 900803493190172696) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162573) (lf 9150503893848021368884) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925327) (lf 6567779555349635563528) (lf 1925327) (lf 1925327))) (node (node (lf 12013723795) (lf 139651063988252) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 139646432968732) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 974937) (lf 1144037459110920256) (lf 974937) (lf 974937)) (node (lf 16712114393) (lf 7010528436916257636364) (lf 16712114393) (lf 16712114393))) (node (node (lf 12550627475) (lf 1144021520219095098) (lf 12550627475) (lf 12550627475)) (node (lf 16644472984) (lf 112160789856286) (lf 16644472984) (lf 16644472984)) (node (lf 2056395) (lf 1044951121556996110) (lf 2056395) (lf 2056395)) (node (lf 3473693) (lf 9002758786880050085908) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 792723705108496420) (lf 1597573)) (node (lf 105014166282383) (lf 13825761358) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001528610987) (lf 900818886352863272) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827023) (lf 122607493185586) (lf 1827023) (lf 1827023))) (node (node (lf 684626317392527492) (lf 3293521) (lf 8560081973902582349860) (lf 684626317392527492)) (node (lf 57727112224777) (lf 810727102059282448) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 8264952088618760306734) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 134154580099188) (lf 15638257831) (lf 15638257831))) (node (node (lf 113811198828687) (lf 13087408144) (lf 882802289357127728) (lf 113811198828687)) (node (lf 26941189349391) (lf 86865713807388) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322848423588720623630) (lf 123151745286198) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 7852679219) (lf 801715505831755784) (lf 7852679219) (lf 7852679219))) (node (node (lf 117110136283269) (lf 1335336) (lf 117110136283269) (lf 117110136283269)) (node (lf 133603213598867) (lf 927828389891735582) (lf 133603213598867) (lf 133603213598867)) (node (lf 2023575) (lf 136353267253326) (lf 2023575) (lf 2023575)) (node (lf 8523620417) (lf 738678309348737038) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1409392645) (lf 3309873) (lf 792727003643379754) (lf 1409392645)) (node (lf 123156108083344) (lf 16644333688) (lf 123156108083344) (lf 123156108083344)) (node (lf 35738356244511) (lf 116553870213160) (lf 35738356244511) (lf 35738356244511)) (node (lf 942183) (lf 950357388916310052) (lf 942183) (lf 942183))) (node (node (lf 13624270987) (lf 3375457) (lf 846770199574429734) (lf 13624270987)) (node (lf 102815948431499) (lf 9664200720) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874249) (lf 1116988373153087534) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 6272532570977943535624) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398541) (lf 900827138058944536) (lf 1062957276816310340) (lf 44533509398541)) (node (lf 97318524477583) (lf 139646432772124) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396644407632502259728) (lf 17046683702) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 134706483601589) (lf 720654015100207116) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671546515) (lf 107214061174830) (lf 10671546515) (lf 10671546515)) (node (lf 16443154611) (lf 810734798640676894) (lf 16443154611) (lf 16443154611)) (node (lf 14564368537) (lf 116009215262728) (lf 14564368537) (lf 14564368537)) (node (lf 3293449) (lf 882808890587643918) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 1044932980823097394) (lf 7231862348606289805445)) (node (lf 88255274414894044026257412) (lf 927820693310242832) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823216672799) (lf 1117015860944044072) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990851) (lf 1004407181648838694) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017453136398098436) (lf 3342701) (lf 8560172046994641551398) (lf 81000834017453136398098436)) (node (lf 59926672416805) (lf 8264852997332330070040) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296242312) (lf 139649654702126) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1639370194860933196) (lf 9002677715489687502856) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 97317584773257) (lf 13086670876) (lf 97317584773257) (lf 97317584773257)) (node (lf 26941189365801) (lf 442396) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704738771093) (lf 1117002666804314176) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114800375) (lf 1098966279404814348) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563877013) (lf 116561319460918) (lf 14563877013) (lf 14563877013)) (node (lf 34638307680295) (lf 9371783745845017919518) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608356753915930) (lf 116011094343692) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178773) (lf 6125057704176870785044) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134925950983) (lf 3408201) (lf 6494001601647080685604) (lf 40134925950983)) (node (lf 88859811084653856798556166) (lf 79168461406224) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 11543167020) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 122608164405296) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789811215) (lf 3473791) (lf 1044928579018293290) (lf 43432789811215)) (node (lf 103915728511117) (lf 1116976278525181976) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947084) (lf 113261777895476) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1892527) (lf 738665111048454152) (lf 1892527) (lf 1892527))) (node (node (lf 46730922074131) (lf 107212987351070) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702701) (lf 954875276826345500) (lf 11879702701) (lf 11879702701)) (node (lf 581655) (lf 112163608428616) (lf 581655) (lf 581655)) (node (lf 8523833451) (lf 7010555458514021908492) (lf 8523833451) (lf 8523833451))) (node (node (lf 1279038238836817932) (lf 1335360) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 67623924949035) (lf 113260301500446) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810525) (lf 950349691261059092) (lf 1810525) (lf 1810525)) (node (lf 3408159) (lf 846773496901402644) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3195179) (lf 882795697656070180) (lf 1597575)) (node (lf 8191210140627843104910) (lf 14228414548) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9224227824150619963546) (lf 1008905279020367912) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738600517712) (lf 122608298491966) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803498022609030) (lf 3424597) (lf 8560090981101837107236) (lf 900803498022609030)) (node (lf 10920940892388331929608) (lf 79169132609552) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1630279) (lf 95661807026222) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1062965523287736382) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600842271574581174410) (lf 878288798956634136) (lf 9003056039848619868208) (lf 7600842271574581174410)) (node (lf 34637770743847) (lf 954849988058529820) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893165199) (lf 1117004865827602486) (lf 13893165199) (lf 13893165199)) (node (lf 16577880243) (lf 103363220471816) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230218758660702340) (lf 107213926875180) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8929061900174174208146) (lf 7822194193255813709854) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5973385289) (lf 9371954912317672259668) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 103364831592462) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3277107) (lf 93469226434602) (lf 4630683653)) (node (lf 417827) (lf 684626310076760080) (lf 417827) (lf 417827)) (node (lf 69823350956087) (lf 927851479636181032) (lf 69823350956087) (lf 69823350956087)) (node (lf 942147) (lf 1004407181514620964) (lf 942147) (lf 942147))) (node (node (lf 1155085) (lf 3490145) (lf 8560081975002093977638) (lf 1155085)) (node (lf 8633913991695816810658) (lf 112159850332176) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 99135754527527676485861384) (lf 109962840309806) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 639585919246123016) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090457605750796) (lf 954870333587488792) (lf 1099008064067895404) (lf 10035389090457605750796)) (node (lf 11879702671) (lf 837765192095219740) (lf 11879702671) (lf 11879702671)) (node (lf 942163) (lf 109963645616186) (lf 942163) (lf 942163)) (node (lf 134705544077493) (lf 720657313635139596) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1261021641035644936) (lf 11678277678) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 134702322573461) (lf 9150395795362336374814) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711885001) (lf 1004393985495842824) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 855761999895183374) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3473729) (lf 12617777232) (lf 2617368583)) (node (lf 125906229436549) (lf 1143993478645252112) (lf 125906229436549) (lf 125906229436549)) (node (lf 140200551866527) (lf 17046683688) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315726437) (lf 1062965521677123622) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787525) (lf 3228021) (lf 8560081977201117233194) (lf 112709673787525)) (node (lf 103915728511147) (lf 10200875032) (lf 103915728511147) (lf 103915728511147)) (node (lf 15772262603) (lf 12080037940) (lf 15772262603) (lf 15772262603)) (node (lf 1639370194458083372) (lf 792721504474628104) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 792721505079378056) (lf 13086752796) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 26941189333009) (lf 1144016568389681180) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704470204565) (lf 13690830912) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050661371822310) (lf 7010501415318493364236) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 7969714099905612644488) (lf 1597494) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437512784544503578646) (lf 954849988058808350) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056413) (lf 950349690858405902) (lf 2056413) (lf 2056413)) (node (lf 3408153) (lf 738671708118220820) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926082057) (lf 3375437) (lf 747687703466000420) (lf 40134926082057)) (node (lf 126455515504802) (lf 954842291477217296) (lf 126455515504802) (lf 126455515504802)) (node (lf 46734412161093) (lf 7527172396562072010796) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1004407182454145074) (lf 15906676901) (lf 15906676901))) (node (node (lf 81605370723237347941498886) (lf 89619861569552) (lf 801737496064311344) (lf 81605370723237347941498886)) (node (lf 130304812884133) (lf 109961363914776) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 136351522422836) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114685647) (lf 846767998537875464) (lf 17114685647) (lf 17114685647))) (node (node (lf 46730922074117) (lf 918841536971112478) (lf 46730922074117) (lf 46730922074117)) (node (lf 1466419) (lf 13825064988) (lf 1466419) (lf 1466419)) (node (lf 1827033) (lf 136352864600136) (lf 1827033) (lf 1827033)) (node (lf 17114816699) (lf 846774595876175884) (lf 17114816699) (lf 17114816699))) (node (node (lf 10478164980977407000588) (lf 927851487487967304) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11585104751532957843482) (lf 123155906297886) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820749) (lf 116011094409236) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 9002803822876323872788) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 1044938477575929876) (lf 155655)) (node (lf 10551960982613777399822) (lf 1144024269602144328) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 103916399648939) (lf 95661806960680) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832804045) (lf 116009483894820) (lf 14832804045) (lf 14832804045))) (node (node (lf 79791760605869320014209028) (lf 3408207) (lf 7010528450110397169700) (lf 79791760605869320014209028)) (node (lf 22542605918217) (lf 7527046280379342618640) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840344261) (lf 113261241024556) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 116011228954686) (lf 1892455) (lf 1892455))) (node (node (lf 113809185431687) (lf 878304191582781456) (lf 103365904826416) (lf 113809185431687)) (node (lf 8707655931444491223180) (lf 9371900836136794882072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 990904631520952460) (lf 1116994970222805046) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1144042963649282222) (lf 846770197561163784) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 83418980840614172431630340) (lf 13087522846) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 92484965266054652776169490) (lf 15033171996) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 2023635) (lf 123158993305676) (lf 2023635) (lf 2023635)) (node (lf 14093884496544902398014) (lf 1044938477039058956) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597587) (lf 3440943) (lf 792724804620124198) (lf 1597587)) (node (lf 123705863954577) (lf 1117015865977405536) (lf 123705863954577) (lf 123705863954577)) (node (lf 12685099188) (lf 123151745204264) (lf 12685099188) (lf 12685099188)) (node (lf 123709958062240) (lf 129757338665068) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 2885804043) (lf 3424599) (lf 1062952877159186468) (lf 2885804043)) (node (lf 90067113590792198824411146) (lf 837748699823554576) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512007) (lf 837765192497971246) (lf 13490512007) (lf 13490512007)) (node (lf 13282128667113555558440) (lf 5239505895649074839560) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 26939175854093) (lf 89620398653464) (lf 882809993186279486) (lf 26939175854093)) (node (lf 11142112670088899674126) (lf 4295295004) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 53331750412361) (lf 13825065014) (lf 53331750412361) (lf 53331750412361)) (node (lf 66528305913909) (lf 855758701360300040) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1677910023) (lf 1008913530458210348) (lf 1677910023) (lf 1677910023)) (node (lf 64324987412501) (lf 783713200876404766) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288921) (lf 139653010145376) (lf 6510288921) (lf 6510288921)) (node (lf 3318163) (lf 846767998940528654) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 855780696961564720) (lf 13221568645)) (node (lf 1351717) (lf 79167521783824) (lf 1351717) (lf 1351717)) (node (lf 34638576148511) (lf 954875276826345512) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876163) (lf 1062965521542905892) (lf 1876163) (lf 1876163))) (node (node (lf 42334217707533) (lf 3178857) (lf 882808892198256678) (lf 42334217707533)) (node (lf 26941055131685) (lf 136349106503696) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502109321) (lf 113261375242286) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 6493920521460625080328) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316511015053) (lf 1144021517937393688) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819226795) (lf 1116988373152940060) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 123157785346106) (lf 1728659) (lf 1728659)) (node (lf 1117027413064843444) (lf 747685508469276684) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 88520954929301) (lf 1144021519816441908) (lf 88520954929301) (lf 88520954929301)) (node (lf 16443154597) (lf 1008893184392478750) (lf 16443154597) (lf 16443154597)) (node (lf 761883) (lf 1004407179635572744) (lf 761883) (lf 761883)) (node (lf 3375377) (lf 792721505279934484) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 107762877595716) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 7379409277394614468624) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1144019321196232862) (lf 810742495222071340) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7315693637) (lf 1004407181917274154) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 882808892466692138) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 83567179120664) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710789) (lf 7527172400960118521908) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906480301) (lf 1098966279136378888) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 116561319460892) (lf 10134659219) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 123151745286172) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002017000365523092) (lf 1117009263874179136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130805) (lf 8560036924712169029644) (lf 16712130805) (lf 16712130805))) (node (node (lf 10671579283) (lf 954870335869190202) (lf 10671579283) (lf 10671579283)) (node (lf 16644472984) (lf 7822320294045380313118) (lf 16644472984) (lf 16644472984)) (node (lf 1728715) (lf 950363984509779982) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 7231871355800711905300) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1044916484390387732) (lf 1138821)) (node (lf 105014166282395) (lf 1008918479804039244) (lf 105014166282395) (lf 105014166282395)) (node (lf 138001394393259) (lf 11677319208) (lf 138001394393259) (lf 138001394393259)) (node (lf 1040479) (lf 116009886548010) (lf 1040479) (lf 1040479))) (node (node (lf 84122371432581) (lf 3539279) (lf 846773497975144484) (lf 84122371432581)) (node (lf 57727112241161) (lf 9150368766067990708240) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289221) (lf 9371954890327439704108) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908967) (lf 127557510332520) (lf 1908967) (lf 1908967))) (node (node (lf 113810124955787) (lf 1008895936393117712) (lf 7231979457584931782704) (lf 113810124955787)) (node (lf 1433647) (lf 86864103194652) (lf 1433647) (lf 1433647)) (node (lf 1062970472097415308) (lf 112155286831158) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906709681) (lf 7010555456314998652936) (lf 15906709681) (lf 15906709681))) (node (node (lf 99516071190661) (lf 116559171977256) (lf 99516071190661) (lf 99516071190661)) (node (lf 102816485367955) (lf 86865713889310) (lf 102816485367955) (lf 102816485367955)) (node (lf 1826967) (lf 9371900865823608832078) (lf 1826967) (lf 1826967)) (node (lf 1148555360443547838) (lf 8707718963693170966540) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1409359877) (lf 3178801) (lf 91270203179046) (lf 1409359877)) (node (lf 123156108132504) (lf 15033983072) (lf 123156108132504) (lf 123156108132504)) (node (lf 1564735) (lf 109955995140136) (lf 1564735) (lf 1564735)) (node (lf 827459) (lf 1004393987374891044) (lf 827459) (lf 827459))) (node (node (lf 13624254603) (lf 3391835) (lf 882795692287361060) (lf 13624254603)) (node (lf 90068884532267569981440010) (lf 927820693310537744) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874309) (lf 927837185984954414) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 7231754255613330292744) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398543) (lf 89620398735384) (lf 1098982775300456510) (lf 44533509398543)) (node (lf 97318524510351) (lf 116553870016540) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388905489) (lf 15033172022) (lf 44535388905489) (lf 44535388905489)) (node (lf 13724918087123332661300) (lf 1062924286098538504) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10268893331) (lf 107214061092910) (lf 10268893331) (lf 10268893331)) (node (lf 12685058227) (lf 95668115193886) (lf 12685058227) (lf 12685058227)) (node (lf 15101272277) (lf 630578720192692232) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 792711605111881742) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 1098975076840013872) (lf 11074183301)) (node (lf 88255274414894044227608610) (lf 79169132396560) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 69823216705567) (lf 13825065000) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892547) (lf 116011094556710) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017446539126980612) (lf 3178861) (lf 1098981674312433702) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 900803493189877784) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044945627757707400) (lf 123156980039726) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846250155) (lf 7231790284410349322248) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520417976457) (lf 107213926793244) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819226767) (lf 102258474139676) (lf 12819226767) (lf 12819226767)) (node (lf 102762089264516544363790356) (lf 927851479636181056) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986896951) (lf 882793497290637324) (lf 7986896951) (lf 7986896951))) (node (node (lf 88520954912905) (lf 112163272884278) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702859460757) (lf 837756396404949022) (lf 134702859460757) (lf 134702859460757)) (node (lf 1007691) (lf 87970326142988) (lf 1007691) (lf 1007691)) (node (lf 3490065) (lf 87970862989332) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 1062977066146562152) (lf 13356032135)) (node (lf 56628540203047) (lf 774698303698042896) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223028272) (lf 837764092583657516) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778560549) (lf 1062965521945559082) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3359103) (lf 1098981674580869162) (lf 1171471)) (node (lf 103915728511141) (lf 918817891968090136) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551661581) (lf 112162266251316) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925295) (lf 846766899026231304) (lf 1925295) (lf 1925295))) (node (node (lf 12013756563) (lf 107212987236382) (lf 12013756563) (lf 12013756563)) (node (lf 11215908654132681310224) (lf 954873077803057180) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 729111) (lf 16643981376) (lf 729111) (lf 729111)) (node (lf 16712016089) (lf 8560054939110678544396) (lf 16712016089) (lf 16712016089))) (node (node (lf 12550627467) (lf 112163272884288) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 7822347315643144585246) (lf 1531963) (lf 1531963)) (node (lf 1663131) (lf 1062965520066510862) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 846770198366470164) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3424553) (lf 801730904363253796) (lf 1138823)) (node (lf 105014032031887) (lf 13826023502) (lf 105014032031887) (lf 105014032031887)) (node (lf 7010609527555859234970) (lf 918833285130780712) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2089183) (lf 14161510560) (lf 2089183) (lf 2089183))) (node (node (lf 7379382255801213173892) (lf 3342673) (lf 8707655926492527198244) (lf 7379382255801213173892)) (node (lf 57727649128457) (lf 8264952072126085890064) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412634141899923931268) (lf 9150395804158429397038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892551) (lf 1004410481794383934) (lf 1892551) (lf 1892551))) (node (node (lf 6420178585566483398790) (lf 89620398440472) (lf 8560172052492199690288) (lf 6420178585566483398790)) (node (lf 34637904994343) (lf 900806791724777500) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322848423588720590862) (lf 524342) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16577896691) (lf 9002812823478508863496) (lf 16577896691) (lf 16577896691))) (node (node (lf 810731505810817156) (lf 1597480) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 837768498751226002) (lf 954849988058611742) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076798002143725928598) (lf 139651802185806) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8120967233) (lf 747685508603494414) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 2483134469) (lf 3162419) (lf 801734202898137130) (lf 2483134469)) (node (lf 303139) (lf 16644595832) (lf 303139) (lf 303139)) (node (lf 69823350956091) (lf 123151745286184) (lf 69823350956091) (lf 69823350956091)) (node (lf 843843) (lf 116011094540324) (lf 843843) (lf 843843))) (node (node (lf 11476885643) (lf 3408225) (lf 846773498109362214) (lf 11476885643)) (node (lf 129205167038635) (lf 1143993478645547024) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485877828) (lf 11677466670) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835899593) (lf 6493893499862860808200) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 44533509398537) (lf 918823944382414872) (lf 127555966140496) (lf 44533509398537)) (node (lf 11879702695) (lf 94561624227868) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632368042000) (lf 954865381221597242) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 136905641205973) (lf 6493893502061884063756) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671546503) (lf 900827139535339566) (lf 10671546503) (lf 10671546503)) (node (lf 103915996995749) (lf 7527082316872943042590) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101272265) (lf 122606285029384) (lf 15101272265) (lf 15101272265)) (node (lf 3326217) (lf 103363623125006) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1098976176351641650) (lf 1105927)) (node (lf 99517413499013) (lf 1008885487810871312) (lf 99517413499013) (lf 99517413499013)) (node (lf 69823216607263) (lf 15033172008) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990819) (lf 116009617457190) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743115) (lf 3285391) (lf 1044926379995037734) (lf 95117487743115)) (node (lf 59926672416781) (lf 86871619387416) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 918833285130797108) (lf 1663051) (lf 1663051)) (node (lf 1639370194860933164) (lf 738678308946083848) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 720655664502898824) (lf 102265520603164) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737416622125) (lf 139646432886812) (lf 35737416622125) (lf 35737416622125)) (node (lf 134705007206597) (lf 13422362688) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130791) (lf 6272631652368769122316) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780617) (lf 123156241842230) (lf 10805780617) (lf 10805780617)) (node (lf 30239992635415) (lf 900806791725056030) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827037) (lf 950363984375562252) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 6493992585651732906004) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541666230281) (lf 3424585) (lf 6567788577942053109796) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 79169132494864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 8264979109117012951084) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1004407182319927344) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863553039) (lf 3506559) (lf 9003056036550084984874) (lf 43433863553039)) (node (lf 130304812916909) (lf 10201071640) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886871749) (lf 116560312827956) (lf 130305886871749) (lf 130305886871749)) (node (lf 2089167) (lf 8560027915313891016712) (lf 2089167) (lf 2089167))) (node (node (lf 46731190509587) (lf 878304192522305566) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702673) (lf 1008918473160097820) (lf 11879702673) (lf 11879702673)) (node (lf 974871) (lf 116561655005256) (lf 974871) (lf 974871)) (node (lf 8523833403) (lf 792710505600253964) (lf 8523833403) (lf 8523833403))) (node (node (lf 10478164980977407000588) (lf 548928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11584834533905444192282) (lf 116558836432926) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510321749) (lf 950350790772703252) (lf 6510321749) (lf 6510321749)) (node (lf 3440927) (lf 7010555462912068419604) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3244331) (lf 90170691551268) (lf 1204363)) (node (lf 8191210140627843072142) (lf 14228676692) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9224218816401005428890) (lf 12080021544) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709958095064) (lf 10738098256) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 900803498022609028) (lf 3473749) (lf 855787294299766820) (lf 900803498022609028)) (node (lf 1400875) (lf 900799095143579664) (lf 1400875) (lf 1400875)) (node (lf 5302198343) (lf 1008901980485500974) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 1062972120357503038) (lf 1908841) (lf 1908841))) (node (node (lf 7600842271574581174406) (lf 89620398538776) (lf 855787295239290930) (lf 7600842271574581174406)) (node (lf 25841409253391) (lf 1008893184392282140) (lf 25841409253391) (lf 25841409253391)) (node (lf 999912930287337614) (lf 13690830902) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315699) (lf 1044938476770623496) (lf 16846315699) (lf 16846315699))) (node (node (lf 954862087049461892) (lf 918828887084204067) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1089973376418857106) (lf 94568603549726) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120901717) (lf 136353669906516) (lf 8120901717) (lf 8120901717)) (node (lf 3227907) (lf 87970460336142) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3309875) (lf 1044928582776586282) (lf 4630814725)) (node (lf 1351843) (lf 684626312492679184) (lf 1351843) (lf 1351843)) (node (lf 35738356146207) (lf 954873077803057192) (lf 35738356146207) (lf 35738356146207)) (node (lf 106994141370981130044981282) (lf 950367284521107492) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 15944059559947) (lf 3514795) (lf 846774597621006374) (lf 15944059559947)) (node (lf 8633859947400709554314) (lf 113259361976336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 8265060175009817395246) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 8559928836122088685576) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605750792) (lf 1008895936929988632) (lf 882809985938522174) (lf 10035389090457605750792)) (node (lf 105015105904807) (lf 95661806960668) (lf 105015105904807) (lf 105015105904807)) (node (lf 679955) (lf 112162668904506) (lf 679955) (lf 679955)) (node (lf 1117027414004498644) (lf 846758103201513484) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10330573011789929414664) (lf 13087653934) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12685058213) (lf 98966650126366) (lf 12685058213) (lf 12685058213)) (node (lf 14564270233) (lf 950352988990685192) (lf 14564270233) (lf 14564270233)) (node (lf 3293453) (lf 1062927584633421838) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 127555966599272) (lf 9597689991)) (node (lf 810742502000967812) (lf 711647908646338576) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140200551768223) (lf 6641611587432091074604) (lf 140200551768223) (lf 140200551768223)) (node (lf 7852597349) (lf 1098994318696153126) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552868493) (lf 3277173) (lf 8707655929791062081578) (lf 112711552868493)) (node (lf 97318390292621) (lf 94568200896536) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 102266661453876) (lf 13758980235) (lf 13758980235)) (node (lf 15906726093) (lf 801728703729385480) (lf 15906726093) (lf 15906726093))) (node (node (lf 792721505079361672) (lf 109962102112284) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 35737416622097) (lf 109955995140124) (lf 35737416622097) (lf 35737416622097)) (node (lf 9003002018649834406084) (lf 954876376337989696) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 7231862344203410636812) (lf 2039929) (lf 2039929))) (node (node (lf 2080612379) (lf 139651063988278) (lf 2080612379) (lf 2080612379)) (node (lf 11437512784544503480342) (lf 1008893184392560670) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810587) (lf 950350790370050062) (lf 1810587) (lf 1810587)) (node (lf 3424537) (lf 8560027921910960783380) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79791760533807327459983364) (lf 3391821) (lf 8560036937906308562980) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 1008885487810969616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681079912863791333380) (lf 7822320301741961707564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 950367285460631602) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365067) (lf 107212047613968) (lf 8560090987698906873904) (lf 87420906365067)) (node (lf 130303739076749) (lf 7822338305145354944536) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 139650057355316) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114685615) (lf 7010510420318724866056) (lf 17114685615) (lf 17114685615))) (node (node (lf 46732801155093) (lf 954870333990141982) (lf 46732801155093) (lf 46732801155093)) (node (lf 32439284441139) (lf 1144027563506122780) (lf 32439284441139) (lf 32439284441139)) (node (lf 1777863) (lf 139651399532616) (lf 1777863) (lf 1777863)) (node (lf 16846315707) (lf 801717704855011340) (lf 16846315707) (lf 16846315707))) (node (node (lf 1279072873654419468) (lf 954873085252239432) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 105016045559987) (lf 136350046027806) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241820701) (lf 950363984912433172) (lf 6241820701) (lf 6241820701)) (node (lf 3178789) (lf 846774596413046804) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p32178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x96c77a8237055246d2602c25b1dea206c4058f011e2208dc319827304ea001402e8ebd180a0fbc8da8c11846e0b1c1534c0584b63bd40b58ed1048a0e6438c8f3107523014608834f1e4e10c460951d58e1e3cb28e9c5b10b2d47463b58740a39f1b8432c51cd80de0a028e5c2410e321d9c1cd801902da0a0434e8596a39301448b951c783de07b401447bb91d61eea3ccc799001547160f6841aa3831e7400544f7809608fc27b51bf88ea46b6280849aa30b11c4335854b090513de1df8266885713f427b85f284b708fc12d82c5230a096c2158f110cfa3cbc16b8eb11e3a46ae1df88d484b7096c78e51a791d220da3f2c1c30f5f1ebc3f251878bda142a634c7d911c12a1e41d88e3103d233e23a849a8f4301bc2cb479b88e2120c39686bd90d60b8e46b88de84b70efc3d08f3104b61efc795866b119e19f479788d51d6214242778c6905c63c2c35e879a91ab08fc02582fb04bd1e6e35f823b014a13bc3cd48cf8f423cc43df8f2b0cd611c411f826104ca0b8c17d82fd0056013c78586bd1d623cbc768823b014a1afc277854b0556120c40d88e910c91e8611f86810f423c741e682e304c121a6034827e8f7323ac41847a78d0208fc3d347a18d0208fc3d087a7878e09823d0c681085608fc8d387a10612012c1e382648f433c2c8d38f2f0d7e1af411d83cd05f61efc7588f2b014a13bc333879ba3020aaa35ecf0b08563c448bd83150d7a01a475e46bd885608fc187917b0d3209fa12dc7b9058a096c79891a70f4d096e1d0823f04b609940278ed1002246ac54383ef074e461a12dc7b9237e1ee4162867d235a3c2c2158f2f0d023cc435e825b0cb619041d087bf1e5611c48d5823f0072029427786d9119e23443cd87a1103621a41558483061e45ec2a4854b04fe3b4400c819e8f730e842158f11047e098412f867d00963cbc8e087b88f571eac46a51c391d2202a8d5c23b1e160e8411f91ab235a19f41738260a35708f478a823b1e1608fc16291ab04bd46b68d687b8950f0e842158f11047e2a1c162826104be19f40258f2f23830b5c7584a87874208fc543867d234e0982543c7a71e621ee48d68f0b0d7a3cbc33283a10f7e3cac54391bf9d620bec78e4a87814a13bc8c082ac8f7f08fc029868304c91ee679783a108563c4411f8c6104c2097c79586410cee00340258f2d1d6214242778a8705061ee235ecf2f074210ac788823f0d7a1afc78591ad18c2097c795800f00960afc7588509069213bc54347a79e5e0e8411f868104c20994015804b00a6013c7588f2b1da21e9c35f91be8f4f3cbc33384ef08e21b6446888d30f421e9c43487bf0906060c06980a5237f46b478551bd8ed61c428ddc7a1101d46e60e88ee2a36f11dc035851d0d2e12aa8dac99f1e1546ce35f82a88d871b0c36285f2a3630da48d7c80b11d220ba8d6c2e31e3946ae0258eb1001e10ac788823f05ae3c74797919b880e466a8d4c82f06d5469e17e8f1ca327029416482a68857464c21551a5801a003c13f864b057d468e05282af0d7e46863858f2e8f471e8c41e519f88ea014c3418496a33b11d402986830931466e36382c0a33316cc2b25197830e1f663d387d8a32b23a440d4839901a143e47588388a13143c2ed8508a3270bbc78e519191a6463e45987bea31b1ef48c5c8e310d1462638c839c885708fc6308f2b231210ac8c2d18504c110ae0278ed100963ac4015800f08e208fc321865b0cfa1a0412e8f2f1e6213bc2a5848310ca1e6c40d918b1e1608ec35f80a505a20ab41f7842b1e39462e19882bea31308fc8c2825e98c308fc029868304c5268e4718802934319a401d8254933f101c78e47b998c23c04146918518d21a34187899f1342268c008802b0096014c0278eb1150e3cac76886610f720d2478547b9814a1ee43cd880b103609cc153837f07de461e1cb8f148f731ee443280d30306120a8c2c3bf1e39318678089a106a631848bd83191d7a02cc8c1c6cd057d460636c881b11d2233a543ceb106a63af40ac8127150d45fe30185af0c413c2611d805d063e09d2782c7c71d7723c43f9411f8af21fdc47388a6823b047400b811e9d6b016c346827486373c1418d8f09062a3aea18dc31b06263ad2782cf0f1d6e0c84782517d81661b1c161487991b221e28bdcf011e220c447854ef7851a0a1477b51798c2616e43114ef9a2f23b541d18ef8a2f30e9c1d28ec2a2cb184c8b25073847208dc11d90729bb302b416f80e29baf131425f85968ebb375c6ec85968e37165c2f9871b0cb21dec3ae5177883e45d63c0877f0cb113560f48028899f13542bf84cea2e711d42ae867f09351b2636586c90be51aae476889a8d531aac31486a8a2e317fc2a781f722df22748b6c8e70fd545ae3f488ed116d45a626c84f28f5b1eb444651678b6e184c8b185db0c3d459626d851ea2c7128c309851ea2c3180c5fb515f8c26181430f515d89b614128adc6cd058545663f988f10fb523de3fd88bf11ed455e0f183fa881b103405b82c0883312c423f853710ce23ac4484417883217c420b51558d7e1b5a8a9c1b503ce0882141c34d0505454630881df2295453e0f5821aa29b0dfc1ee43ab86fe0eaa8a5c43b229306ac1025147815602bc2f94f5f82d60e6a779c23704a13abe779803700623aba779cf5f005a3bca8a2c04901c9) (ReplayFast.packedGroup 6 0xdc05182510c5e002a407c243015a0ba4160471b8486096c77a82d323b202b47584389800a3c9c0378f1507120fc41988f0a8713237c1988f0b00de3c5438d8f310e2a096c77a83a5000a3c9c187823707aa0e2441e88d710222084407833d1d79203e053805d18260aba38dc25b1dea319c38d86690cc6475479742738c5a18a411b880f107609cc125838898cf18cc63391a08e371c6c19b8f010d1a1c34796471b8e363cbc633c0051e4e0c3c0378f1504b63bd411b8331066e0cf47858f011d7a319c1ea805d103e46ec13c4c67846e0fc416791b28e371c6c46fc3371e011c6e0028f2700de3c543878f2d18ce3c7417b83311e160fc4187825b1dea08dc1ea828904e6202c40688e911d61ffc40e825323460abc1d18eb10142029c7688ebd009205a60a380e2800b0cec002825b1dea3c441428168898b0e841f2442b8ed60f0c1f24005800a05a61a58f00800b0c3c0378f1504b63bd411b83471e1610ac79786690d7e0b3c8f683a107460e947688f3102d20dfc25f88e3103e0aac001800504a2474413844bf846e200c4078251000209c20b4c25b1dea0b3c33482371b92372c8d988df103e23a447187ff101e09440158001007e00dc13a8f2b1d621a1c34684750cfe15748b984ff1e5a12640d084f9033e1dac26284bf039200940b4871a88570d1c785825b1dea10ac163833b1e2110ae78e91eb080a100c1f783471e160c3c0378f1504b63bd411b91ed11be0e8c1d288e91da23cc43ff842b18ce09428f5d1eb23da47be1d08426a3db0d1c785825b1dea477c1a78ebca3d70b14214424f84b63bd411b824d049e00ac01f803b006e19a43368f2b1da23ac47978f310a0245ca8f4c6c7015a0bb416047b98f7220028f3c6790dd110ae12d8ef51b92372c21540ed816e17ca074c0e9001e03b2215c66f0cd23cac7978051085645ca8f2c71d0b2d478e33f8740a3bf017418f823723c609d43148633049e477c8eb51e3846e202c40688e911d61ffc40e824f0c56475a8f0c11700ce165a8ebc0a7063e0aaa8dcc2350c0a03928dac21508c145ee3018562a2ab02cc8eb4c5f8c661b62609c63304f11566162842c80df156412d8ef522f63cbc03782cf236901be12d8ef522aa476c798866d0ab20fbc037824523c23ac401b8f1d075e101c1ff8f0b1e4e304c62f83a91da246e41f151e180de478417a8f1ca3c3096c77a91e100763b4478e83b3085947868f083a1085a3c728f0c25b1dea45548ed8f310cda156411b8255236a1ffc474881b22f63cbc12d8ef50ab20fbc12282372366304c79383ff1e39477e8ca87fea3bb003408b51db848a0ed438c839a98270c8418e8c131d7a01a4780517b80de3c741d7917a90db22cc43651d7865e0afa8e8d1c30ffd472e32286510dd145562ac825b1dea37246e5801f002205bc8aa82c51e3a101c2058f0b059a0b3c7588f2f01d613ee27d85030be545568aa8f1ca35b1294269515584b63bd40b58ed1007615641c7801907de01bc12282371b92372c8aa840707fe3c2c7938c1318be0ea4798917b1e5e46cc40f88e3100609441f2876b0eda3cb48e5919b85123c028bdc2f70859317e12d8ef5046e09543ff88e9103646cc1538f2f014e0bdc75e833d18bd304e187831d04f63c022accc13084e3c72253c16b0092065a24dc4ff0be50e7e253802881a70294069406f848a096c77a82371b92372c788849b050a0a4c7808f2d0d2a0a0400b801900de01b42ac8397073e0e841d983b50c8a194438e8ed11e6247642cb803b0cda09543b788070d7622cc2568dd710da3cac4cfc4710a9612022accf1104b63bd424d82851e0209141498f2d0d2a0a04036806f003237246e5919b0c8a1c741c885970ede0fa42df86ba89373c44122849b0ab2267c785917b0d320a028bdc3ef1b92372c006801900de01b403491ad1d7a1c7438c83910b2e45ec798499f933e15628d6c2450032466e609839aa2f7096c77a866d046e0c5416380a7054e207c4718803049e0ea476881d5032d1566122919b22f600642ac519b848a19346098398a2f7126c12282808ab3304c1cb449b9e220914780849b061e0c648bd83171d7a3c9c05986cd08220b0a24dcf11048a096c77a82371b92372c24d88e90ffe3c741d7919b22aa0944015803f007600dc7958ed11d6211d40b58197033e07540e485591ebe191438f871d228e165c01484a7092e13e42f98409072d3d7e1228f5ea2ab0ebc12d8ef50cda3cc438c9154a337091412d8ef5058a0b4c16382d51d623c2c79780ad2335455612d8ef50cb6198c8e88f2c98cf19e412d8ef5005600fc01d80371e563b4475884750aba46b224dc49b18270ebc78e4c058146049c065449b9e023c44122825b1dea126c1cb91d704b63bd41f78237236a237e40d880b05520a9c319800504e9126e40d8f011e22091412d8ef5046e007c008802702d63b4401d8c0518260e6432286510e261c64798866d0752094c401880511c6235c46888df23b2319c1608f1d05d63cbc396825b1dea19b42a4854b1e56126c27286d898cf096c77a82370752206c4058f0b05520aac00280a5014e09c47588ebd18ce3c7412d8ef5007608dc1d4866d04a6200c47188d1060245547974c6798be0d3c793843118cd476612d8ef5058a0b1c1608f0a9827096c77a8c1323af0b1c8da4c1387de)) (q (ReplayFast.packedGroup 6 0x1e9600588b30f49490e0d281c0a48301dc0e151498c2211548a4523f8c2211448a452298b260772537c6012451228645f88a08fa3218c3e847cba3d21f2a442c8f1110907161218a6e837b07142b781bca47b114c90f46238c260894311523b8ee247343f15239908e215a91bc5d30b8a07e291ad1e910b548ce29585fb0c16136491787c70f9a23c446c88851176144c2b5861c8adb15bc2b683dea46314ec2cf81830e4e17fc2a8455f8a82157a917c0c50a4a04f21c3c541070d48b61ad922b887211ba914c0c503fd489e3ab86ad0ee148962cb87710d7212aa911c6170eaa1e3a910cf0f21720a1c84851fd821208d2446c5a123f920b6431882c9097183c426884b117e239c44688f30a2a173c3c3521f84d60f7a90ec8d91051486e0bd81f8a2db3cc40e047df8c0203143ef916d03ed47de0f191f6a43303140fb521789b617ca90ac7e703f5484e0c185ff0e4e200a908c5dd0bbe106a907c6130c45483604780890051482e0f283dd07f70fec424c84910a323b442852098a7611f42a6484791e2211a311c5bb0c451bfe37f9204a40f127c452c8f1114a15e2902c7590eb61962901c6130b6e187a430c86310c1480647a888b91b2222a8ffc079038547f60bd81c0a29b1d348a6515786fe455a8fdc61908ba453a8fcc5450be547de0bc81f8a3eb01e40df51f38cee09828f8c5a30a6618728bdc54122f51ff643187fca3df181431051ed91ce212a8f5c8b923d3239c3ef51e78ee247663ab87530cb136be06285ab00f2127c6d781c30af21f6c47888a491bb238c46e4c1398261fca8eac77b0ef219628e6c5450ef21c828ccc541233146ee085851e8ac715043038562a34715042b1455f890a157a3cec85f0f3a081a8d0c5410abd22f645f88bca30705ac1cb517f83c607e28b9c1f91e631a743ee44bf83be069425f820490eb45640e0409f834a21d204ec09d001a027a3f1c6b30fc53cbe3f98f1591e23c2e42b846e8e071bfc38186589e031ccc39c86589d7b05ec401c53b1005375e33987448ff70dfc3fd9157117e214a6e5c37f223d37263758c678de21962609c8f1116903fe0f480ff0431203e2d0853b101d304645e88bf10bd29be36382be91df23c447748df8d721c4244ec4a309a521d6308843503ca081241ec89b106f23b443a481d91ce227240dc3c30859203e2a881c11017226c47687dc900715443f4c89d11ce1fac0fc47e38d5a1bac32c479d917e1fea34ec8ed0fd11a6e3f988f110ad18be0ef9151097f07e4215c7f311e21f9a207c1b1229d1036309917e8713169c30e4251807e09421c3c607090a15821c0c4e122c50aa60568343230509c634e869b0b2d093e32f87630d4900268ed8719004e1962003c2410d3a4732002c06f1e2a096c77a82371b92372c1c48f110702001416282c705aa0b4c7858f2f1d623c7412186c723d202b4206840f09f6001c768803b0746058c004824f04a61ffc4748837071a1c548f38f30849f372c6e483891e22096c77a800505aa3cbc1638f0b1e3a0b1412186c7081a0b4c75891e9081e13ec32d86e880130e24788825b1dea001416a8f2f05263cb41628dcb1b920b1c7858f1d04861b1c20682d31d6247a420784fb0ce21ba2003c04901d500161c083891e220c3c0378f1504b63bd411b8271000e3c040028f2d0526093c3ff88e9103620dc154838d001230443ce42a984e20e24788825b1dea00147968293049e1ffc474881b000e3c041c0830f046e18e4154879c800b001478e42e985661962139c8bf0fc50016138838100de3c5412d8ef5046e10ac798866d0e2a00141e08ed10076058c25f400584e20e2478880051e4e11b4672427180de3c5412d8ef507420e9479882710ed60f92138c25b1dea3c74138812307020e2478880051e4e0c3c11b8f2d0526198c1398833105e238c4748803103609440158003006e30447588f0b05d20da605680e284e711b41b4427187123c440028f2708da09ca003c3891e22096c77a828500de3c540028f2707aa0e041878237049e1ffc474880b106e09c40038386897f09541c6834da34e1ffa139c38107123c440028f27061e01bc78a825b1dea18bc75e8273069a3c021b3c81d11d620c41b6427387aa0a141b3883311c609cc25f462f87123c440028f27061e01bc78a825b1dea08dc3178f0107aa0a1402e8367235e09c23cec3431e1518be1c083891e220c3c12d8ef506863c2c0538c11103a23ac41883891e220c3c1b64381800a3c9c0378f1507e23c2c1c08341071218bc788825b1dea3ac41698ebd024e1e741498f2d0d2a203c7978669006e3c741f7830f046e20f41b6883311c6200c8f78254907b0014793838908da3c42408c6751bae1aea407cf2700de3c541f88f0b04863c741f786c705d60b0400b82808f3b0e2478880051e4e01bc78a83f11e160e041a08ebd0c5e3ac4093825b1dea00dc16981591e3a08dc3ce82510cd23cbc1758a6e8f3b0e2478880051e4e01bc78a83f11e160e041a08ebd0c5e3ac4093825b1dea0b4c187871b900223ac418836a8c5f0014793806f1e2a0fc47858f1d07de0ba42144381800a3c9c0378f1507e23c2c1c083491d790e061c48f1104b63bd4780828500de3c540028f2707aa3c741f88f0b07de0c3c11b805d04e21b34405880d11d223ac3ff879d0e36093c1c0880f1d62) (ReplayFast.packedGroup 6 0x4c1e24c867b0a154c161109303821a0444014428380d20a0a980c1450a3d4bfe609861ca5fb1a0c46752fb8a62187297cd069205e0a2480f48bb911622ea97ad2f50aa14bde92a92f58d5622dc30e52f38aea144a978c44703ca4a82977c5d104054bb62db927ca5d71a740fb52cf818a4b3a974c47b09e54b9e2279272a5cb013424b52c5834a03d40df91e925894b8e05480e6a5c3165410d52df88f605cc2b052c3a58612e296ec5b10e6e12248d052db80be025a96cc45d25af1df43c752d58f1e10bc104851525a7222c3fc480f82fe203a968c04700821422967c6010d3a21fc966c1f70ba213ca965c04901c5455637686588f031e048aa52c98dbe1412963c1eb04414b163fb888911c94b0e2ba81c28a371b2428d84e2a583128c28f52bf89be141a95ec1a903854aee24f8512a573011c24a52b789ba17ca95ac5b90c3d4ace2bf861ea56306d401452af843207ac2314747817600a23a1c7470c8a1d0a956c5b924f91ee677987b906e14aae2e88512a553198c77952a7836a05c241ec83d09714a964528898a36718040bd91b2a547180c948c5af0c3d1f563cc87d4a47b014c34182668a23136428851f18bf64a7a8ebc051092d3af675e80cea383202c92a51b388fa495445187af111946962dc915ea32706a44465171a3d2223277bc67509253af63cf87bc9d6b1ae44d0c4a30995239e2d988e691e3010c023856091db01942cb48eb891a4682474c6790cf61dc42c884ca91cf180c30f44f189e21444442887c91cb1834948441988e21062401c5ff100512fe30884be91c717fc75e479b8cd61e6a46cc53b22e112f62ce84bc91af1d4491e4009848a0022305c60b23e109463378250919b08e48eb48c585163bda461c28f1d6922fe11d9192916708ec8d948b184864692457c2371341081e308820685070904141438b847a0e2a1c6c23d071909d611c827484f308e413c42ab84760aaa153c23b054d0ab611d82ac855f08ec157447f88e211fa240c4710901120e238848284ab08dc12a45138c1a144a2a8c53b0aa1153629d854c8aa714ec2a9420b8c22082a101c6110405082630882088f0f183c3c345198c1a146228bc60d0a2d144630685108a2b183428a4253846e094a126c23704991f3e45f87ce8fdf22fc3f7479f91c61e7a3d9c8e30f6522b647591c090cf23ac433480191d62002441c8d911051f3646c87cc9033236440c47a991ce1ea240bc8e7102d22ae47388e49087239c421487191da21c243fc8ed10fd21064768840914f23c4453416591e20592427c8f1109d2096478882490ab2154466489790aa225a437c85510dd128645984a0912b22cc44a47c591661f123dac8b30f691f5e46b87d68c7f23a431f479991d21e623e1c8e90f8518fe461863e9153231431f45d591621752453c8ad0ba921c645785d48af322a42bc47d3915615e23d4c8a70af1128643884a082cb1f4c0b2400b8f52002a3cfc79f001509de11c8276a54306ac102c61104094a7e2d3861d8c161872328c411057a194415d839d803e0e7294ec3b50e3205b41cd455f8b62181c2af529b8362086a8a5c611229549962df9264a30709148c1440f8c32103a8c2c03d23094556121915490d3090443442a984860aa28bec24322f946261229188a2b7090c8ad4267847e099a132c23f04c9124e23a8492893311d424c47218a8a1c820b8c54702e1098611f826084c708fc131425f847e097a140c24105010aee12182ba8c4b184c31246218c26188213fc24104fd09f6120827c84f7090413d45678a82159a2b0c5410ac115962a0856489c711e4271449588ea125294cc0ab2289125e23a84968a3f185428f44ab88ee12aa161c24305850af612182bc8583090c16042bf84860afa77ac25b1de90e76122839c873709141cd4397848a0e5a1ccc2450731087e30c821e8433186410c514f8c32453a10dc6190435087630c821c8f1f185c3c751cd8eb2473294bc5b722bd454e30c9152a52b06bc0ee44bd8a5e12f2110c61904414a4e2528596a523080c2e88512833b00640ce528f83520e262d3860b038647ac1c4528d89b6142a945c5bd25131ae43b8528780820252942c1a907bd4a0e3019202a50318542518596a4ff0a3c83c40ff8c3203fa261c4c30b2d48562928f848fe71fcc4789214a3df184c8f746278c2616f4313489b913623b43ee81bca4fb184c3134837893e45a425c883710fd49ee0d891faa4f345cc0de52778c260894207527587820f8a939c611034a0812938c5ff02f645fa8f9c23f23e521de47388768a9f14ec0bd917f22de153a937c46f246a070a936c5ab038549ae34d922c90c74934237479d86b618343ce47f190c61fc2934c07d0bfe05ec933c1bd1e6245fa785c7f311e20d947854f158fe60d6c78a52658362088c04981dca4c70a2c1ef479d81f21e7241dc8e3107549868fb817924bf1fac8f481bca4bb1ddc224915689ab088c0d8861906ee04240ae82190112023c0f384d4a4b7184c1138624a377186425191baa4b309ac81344bd8d4201ec23e84bca4af221443940dd81ba00a292ac53b0a9d494e06281faa4a306940bc85ff0e4e203a30fc6130c3d493e0bd880ea49b1a7442c479d8f3a11ba414c8d910520ca2925c8850f8d486630092189007060c4015249830607e2923c3a703f149163fb91ed07bd))) (q (q (ReplayFast.packedGroup 6 0x38ca6decdbd050a0a2c6dd4dbd9b7a0a447175459995e03d45454bb18c2e18645d88cad08862e925d8c6170c3210d421b8bb0a867185c30c8c3d176250cc65254579c7239d41428e50a8ab018c13f545384fa09ec34a80631b995146031827aa89f1a5413f4e5ba89e514471782931cb5514614682851c89513e7198e790512393247bc8f70f0d512e30c944b289b110c21e84371781512e30b86192896342c21a8bcca897185c30c843108762f52a24c6130c3208c2a23c2b1083d511659887951669510e22a8449179d51062238d3aa87f185c30c8441087e10cc5ea427780b609daa1ec6170c261e4ca1dc7971b4d50e625a86a68abb15749b854378c2e1864234543588822f3a65cc44b197150ce2238caca6ef111c2188be4987b185c30c93769877310461e8523187550c630a86170d9a1a3c383542f8166456aa15c6130c32075c1175429a85250aca16c61318ad50ae3ca8c38a853185c62e53478b364d1aa13cc371866148c61847b38f6620caa12c27528471a9ca10c855102929e62918a78a83f184c30c822ea83b1a6443443db806e09321ecc3db0aee0f62a0dc5bd0b82026aa0cc03908fe46340665417806e3bca8d7c05d235d50561a482bea35f1a3462fc31906d646bc13a46298c52317aa09c86f0f6d504605283110555282e5068a0b0051503e2ca878f0d320d2c13f540d8e320e6aa05c04102864f1a246c60709b61b8c2468504a813132433a804709314cd62929334a01f0b147fd9005201e0bf41808fdd1e8600dc14992a8a80f19c433c8770982715ac2ba861d18260812a02c74d0d421d92047c5b5011e06440ee54039ee6423c16c910aa8030af416180ad06194ffe02386750992125a9fec2e5009603aa83ac2e727a13bae19882be9dd33bac149828d052e3ba2775ceeb052a0a2477d4eeba0ea3baa9fdc0ad23bb477407253f98d9a4d4a9fbd0a51f0e0b4c88450319dca40c41439020a0ab405c814828920a94fd685182cd1f094f769fa93dd1ed60b3c7ad53dd85a24f729facf89214e0b3487653f385a244e29f8c00d00320662106c289051a423a058c20d0162045a9f7d12d21ca0b447c053ed839e02529f5c04527d319f413153e782460dc297ac59b25e94f963e888c0a7c70d0c13e53638b364d8a9f0c0c502814f7e3408260a7bb0b6484253db8096097a965d14725954f663ee869d03e94f5e8b581faa7ab1b3415e4fd1859e3f4283ac28f20e947de0d485a723ed4f4e00f819ea7a319f413053cf8092067a9e6c601019207f20ffc699050507d60fa85c703fd1e060f5841b082e1e0410e53cb8a2a170e2e1861c8b97172c3d453c9809a4f1e05480e4a78b02b407253c391961a9a2b3c04f0acd4f0602780530ac14efe2e58512a5d74bac3fa53bd8e3219e43a053bb87321c7c38e878ea77317742ef841ca76f003407243878b620e1a362c6c509c54ed636682bea76701240268560a763222c2bc53af8152046a37fc6ff0f1d4b1629992c4a75b1a9c9d5c85510114ea62f68504a74f07ac10e53a58952041c28f53a3976e148c5dc47018e0211fa953c1e7254d002e060800a908b1c9c918818310894e863538081273f1ed446551f782f217ec8b6d16d23ed4e7602080e4a737136428a5399818a11f47a052b18562105a8a6c1b7256121d60bd85a103be21d21fdc37f088e0fec8a653978352069458953958212087a8bec30d22fa0c0a9c9c877096f1d8c25b53918c0a18929c7c5b709a54e3643c8578a49f17fc0d4924ea717077c93953898b5a01e495e514d835645329c3c4e30be54d5607c935504154e1607c8faca29b111c8a64875835621d49504693893e1a4a3dec9a30f794e0e2ee878e908b21141d5537da6fa4e149c190daa70b0b1c1698f6aa7070b347b9537da11e4df48425381858e0b54876537f859e442a9bec2c91eb50676006819ca6f7013c9bcc68104cd4dde9bb937908ae11345e053799746113c64d5377a6ea112422a8ba4a6eb1144222845317a94dce0d2887524e54dc602888cea58b01e41c4469380f24b12348c6930d22165a9b7c5f70aa12bee2cd85a10b3a2bea235c6190c2e11aa0e0c1a903814db623e9254a6d71c9c54d5369814e0c5415342ed85da07129b3c2b10839228615b8658908b2284422484983520dfc224875124ba21241ee534da69a132a9b2c17903814d860d2936125cd4d8e6099346834301dc0de419b834200440cd526780fa499a9b0d1710fed4d7e2de935d8d72132a9add19322b24cb2005c0c5017e11fc437800aa6b302cc01453578d9a0d0c15f5355a5a6145a9a9c0ad057d4d4642387daa69f018c943534d808e233a9a5c073099d4d2603d813ea68f17dc30e534588fa44c29a1c68f23a94d0622880f304114cfe33c933d8d82196299dc077071122a6454886d08fd4ce63be841aa66f463423f52ef81ea4bbc28a533581ea04ea999c0f504054b9e0f292e6a66301dc947470190de202237ec7010dfa1962997c5bb22bd4c963c7842f264a145a996c1df22914cae0ef8204a65312ac2cb532781ea4aea992c88f0ffa081a991c7e71d762214979d2f304054c8643984b6a63f3aec103531d8c9a1d0298dc67f09254c6605480e2a62f077c0fc531589b2229a989c7530e414c462c0859503b94c3e0268494a61b17bc285530b893e1442984c1070051) (ReplayFast.packedGroup 6 0x44ba914c57f24512f3621a8bcc92eb134c2668675119d259e02f80410131259629d85fd10e1021e4b28967005102164aa8953005100060428001010d25ce4b98975005150f64c28987005150de0d9808d03b950ce22c93a6a29f11648a746218eb20e6a10ec21f043a160c2ef8620a86310dc2188b56a82318842bf85830a3e17bc10c536d8bfa4db25e6c431086e2f328d7c28d235d0fee0f283faa4a71804929536583524d9205ac5db016923a633888e8a7db10f4a21537f859250429a0c04327d94bd62fb92f4a62f0b1c9bf52bd83564d0229fc5ad257912862fd931682cb14fc0b2447388e61282789c6171e254f8e34c93e2a81f01b4a074eeb8d9a3baa9fec0ad27f90946022825e846f08dc12852f78b3617dc97b51bf8b5e46fa9bdc3d126f550b61c891cca8571d646e451d38a82474a28dc5f3016b02d428d44f189b213c2a14c1eb043141fe4fc8797146d3c4e2a184770b821d542cb4f038b5e180c8d04ee988ea195432385b50ac246840c987408f071e0c2f94a1b8b3a16a450d48c59dd23c4c462907f05223c0a9fad3f521d1507e12393dca68b104c2f94f41a8020c12504c0c51e8127f650485230a5a27f2504ca090a4e27ea85ec47508ee024c2df84cca12b14849a24f139dd23c4c84a828721794d7e23a847726bd50562fb93d7268d4fa60f188e2a6eb16cc2b05363a6c608129a7c1830bfe18ba7e4cfc9074a3f02964ca13140e11f451152738206138428f51bf8c061582744c4230562096418143f988b64b5a1fbc3f90ba60fda471c5a111c539d605986cd282938ce026867b237d38be2978d529c331bd473a4dc1801a003c0904c7d937a26fc32c4c5f85760af40078e8885db02b41764c3d848a090c20f48c38e4219622f2c05d18bd15f611c88c2867f38bc19f857d18fa0b742f2815102a638622f2ce2f067e15f461e8c7d05ba17842eb837b0bca51240748e0d287e3824020828901c6389400b870f0132132428245e58bca178c1df83b11b8138667068db7287e0a3c74b8e249c030d341c64dc188360cb420f433f9c5e31f42be82dd187a37041bd815102a60cfc7048db7052a39dc7124dc18bca178c199832b083a0ebc2104dbd82a24d3a6ddc063012915f6717945d07c2517ca2e83e10afa0cfca0f8e011c6516366dd8dc0867f30f463e82dd0bca178c1df804b0762098c20d841f0c8602b419f82be8afb31f42be8041009636f4717457d98fa0b74a2e8e2f24e63a5c6de876b07c231f416e85e30b1a175c2be86b30d721ab404e814f1c320f041d791a30e4212642f085d70136005c00d801d01d64b2432c52738b1a15f43b883c71cb53a8e9d586a4987b186430b846518793a7e02593e89d13190c1314c3d9d1230f274bc6771d23012c1314e8985ba10a273ec06302ad30f661e8e889cf3053419c811c9cef1a5413e4e558e2a0e3263ecc7d0c26186411783e128b939166468795192538be30b942d0f2a3172713c1e524e5387633b8dcd808a098a63ecdd11b9a16342be8e1d1c320efc1e18e0905b2389c63e945c9c3b38641d086170c320efc1e083af078638246f98e151c5600dc336825502c61c543ff91a707160e341f784311c5d37366e883a10c2e1864709846d1c3238741df83c1075e0f0c7048df31c2a38ac01b82d30cda09540b187150ffe469c1c683ef08c931f6387877085c713bc63e42dd85c60dd416e4dbb9b7637341488e449b770a4c6dd4e398d320a02700ce09050a0a4c706858f1c490b7670082dd1c3138be2328e1c9c0338e470086170c3238bc2328e769c5f38e470082e32852178c2c686170c323954120941f03ae11947178dc70d2a0a441408e3d003a09641d883c70e4239d637786589ccf07441174e559c72380430b861908ca50a472a828b2856371a719cdb7052238226e0ce331b820a5473c4e398bca178c16e82e30562107c1d88305285239d43848e91052638e2728c6950501380616e82e30bca178c217936718790b762118c3d05b934665ee847d17ad30f630b8619289630f4a21944117c930f6a2586170c322f0c68c875d889e340216ec2dd0846186430b846485bb0b741df8e3c85bb0b8c1879429058a0e841e083c31c023a8c01d866d04aa1ffc8ca82dd1cee0a4c14282911d3639546e3858f8d2a162e031828085bb0b142c5858d0b1e15f416e82f505ee399c3ae8e9f014a2ec635f82aa85c7186430b8e510846119ca1482c507420efc1e083af07862ec4a198e3d1d46380473e866d00761c5412a880505c632dca1e87289763186430b84671d2e4dd461e8bb11a313a5e71e8ea31c0239f4336803b0e2a058c12a87ff234e0e2c1358e4d1ca939467268e9728b650a430b861908d2394472a828d06223a6ca188e669ca30c5c7284e97a8a6516ca1494570bca178c2eb857d07620f1c1e291a3286e106ca198e551d463804145828d1b8e3a6ca048e970a963322a2bc6170c3209f413d869500c60ec423485e50bc6106ca198e2ea8a7516c1a9942928ae09f413d869500c6514c7228dbb852e36eaa29c2930522514aa30c03704a9516ea2d8e74a8bf507c709545d8c2e184ca2e943d1b521e546d1545d8c2e184c6b88d6b0f2235baa2dc37928923862a1fce0d1c120a1c6db4e4d8d3209f2717cdc7052e3a6a5d8d43f176134ee22b8d3a9b7b36f47268dc1050e)) (q (ReplayFast.packedGroup 6 0x1c641cc554d836203fc10c815d03ce4832a40c3d1290150e632e868d2871552e0eb8094aa3748c40c188a30fe207d2a01d4032a35552603d95478a5e096a711c22725d938867108e230be50ca61358328aa8b005c13f47418e8a4dd43a05543878e518aaa0c3bf04bd54fe1499416aa7b017418c8274a80754f4a0182d31f1154f616c82d51ee5546e853951b280554ee1389328aa731d441ef46cf8d9e0af23eac179097d06163ea8184aa6f136429280f70a2a492e925922eaa671504a995535a502474ca99c5450e89504611281b1255e54ca90fc74d243d48060859411044e176c2ef851f0b260862105c5cd041515de10482070aea15dc2e885d30a3248043c3544d916a5132a99c1b1044a087a98ec76b0ce64c7435d5531805a197427781d5896611fa0cec41122b5019e033806b0b2e07540ce85b307cd54be0c18f3e8da31b4415f46b782f612fa358c6b70d624752a81cd690f2a3682a26c209040e15bca8152ef910a3aec977534986ca4d229e5c7f92796222c2b5851691d71cdc2d988ea979b51345e65411844e5042a02c5a9280902d62f780b491d316f4474536f8b364dbaa84c59b2a114db62ce936c92cf050c4b354378b7e50daa3ec6d128f948969139224a36716848d948378a4220da20cc0330831170e2d1853301ea170a1ddc3bb2a5b1c643a24cc581ea03cc662552b887610fc65055298876110c69543458836107c1a28468905320a43fc45c3893e170aa93c52b2555171e07c85c6aa4b355c3ca8d7eaa4735bc3ca8da8aa431b8c388551f870e35f2472c52b01ea168c305849f116a170c44288e4aa3b0c24a3a8302aa370b5c7ad4a7d94fa01e461f55198cf21d127d7c2b106e60c2279dcf3b02623eba46dc5470a8a0e6a394c8db0e51543e07c950e85730ae405d55178fb6070aa8ac5b30ac5544e35c84cea51f01f494752ab910a3aec07a8209040e15d49555511834a0822a54c0f32951543635a950ca8d3012ca34550f887e0822680c44b1a0154363578658aa171b9c285486b8fae21aaa84c5f70a99541e1b18365180512362a0861509b61bcc24652178c2a485a247c48f0ac1541630a84db0de6457437186df23f1529e07c8abea5df03d497785750a2d170e3fc8ebb111622d42e185128d43185437991f889771a8425d45c78f1e10bc9e582070b8e174430e88bb0a294bee2fc92fa891b1234a5351f98cb245d48fc55038b8e1872979c4d901ea4bca9e5c7f91d76222c45a93caaa031ad426554ffa68e14ac37b8d64a9fb054c3884f2d9e5a42c414390d6a9f711440ef92a0a9f347346e454f782f61542a15d42b0f1d53d633d88cea9e70b3c81c54f1809e067a64dc43b193553be2bf851e83db013c12f418b831607b2a65c5bf0322532aa26c443289953b60ef817926e553ae37394e986f20c32a56c0bd295912e624f852109714a5694a8028a9cf50b46e4521f8356114490f54e58cf619e48d0523f8356114491f826b2489538e7989242a9c31774a6fc78f0df21182974c4d925d1537602f8028a9b706940d58ae8a9b3031423e88d8a9af2e0c5b8847d16f151065608abb08fa2af20f6c1ed28814c1e9838506a9ab010c0cc48db8c7e236aa69c601019207eaa4eccc701ea2a428c8d49d040d1b6606791910db153461af813ea973108ca5c4c9b887e326a316c38d0c5a09528cbc163005e465c41f54cf818607ea59dc43f08762ceaa66c069022d4ac621192b08ae311f42b8930aa7674ecc07254cb891623c49d993c100a94c2e290930aa993121426754c78f7e0c1aa62c43f0876328a98fd31f10ad530ea5e8516a3c715848f191a2a93f11eca4f532381ea136499181faa9830ac418354bf8fe2223aa5ec7ad10bd52ce2cf8727296552ee23d84cea9730ac49dc54b383be200a3aec4550eb915c62b894b2a96f11f4a5954b58fa2228aa51c4d9294552ce2cf85fd0a9950fea1f802899871bdc37c8cc2a8d30b94a3454b18cf6124aa57c26b199d52b61bc8adaa9571b4427151698a4a45a2a54c35f0279529e8ba85f2a94b44c42778f84a947149428953278a5e1364993517b8b5e45eaa50c5b7094613321cfc477073d527e0b991bea69b128c2db934d28a55276782813ca937419c77b9068a93321c43fa5497888610ec698549598160d5c601549386b6315aa48c469083915c6445889e8a23136444288a70ae21442a47c07d038552360259462a63b190498e548b8c8e19543a0548984e20a023c1c6550ca611e43c140e7801a039aa43c05f022d2b6e049815e94832b6c03d8a40a90b01dc76e52fd80a64bf23e5c7cb027d520e1e29481809e0992a35c04f28d551fe13d827d00da09c2a3ec0b9058551ee36382c0a8f308fc1218302a8ef05ac1d9839aa8eb19f4132547380be0252a38c68105e23a42a37c67f009a233aa36c0f7273551ae33e8266a8d302b4073530982064c22a33c7bf099d519629292d4a8c71a0413253c39d764af28e9c6150946474a239c4732785517e68d807915494dc633d9370a8bb03cc10343fd85420ff2a26c43b086a342a5e6d44d179a2f52a2dc97528af00340078116a8a716dc44e52d3a5a6144aa25cce50e4e35a2890d12d21da0fc4890544388ee150c2cb40d781ae036c01452958b6a063494a5441871e50fe0d78170a25f4414886854b1fe9449e80091270a96) (ReplayFast.packedGroup 6 0x94a7ccc041206a05441628f9901c5509603081cd01293e66256903502a20b141bd80a91f321c34837830f066e4094144868d00ba5092b0bc097002e038ab09c0412c23448c0715071a28e038a1f4c2c50da653cc16a82cf07d258447e8881b20e20ea4ab687ff234e584c1d790371caa58561f78428ac271b4c2ac94f29cab058c72a5611858a1b4cb0894f287d30fa4b08c3c108590fa614a828707d240fa0b4c0a902d1583e16293deac0358047a65071a0820b3c8384fd19fa23f12837d03f059e41baa79d4f320c1583634695aeac17197c3b186a2ac1316443b856078ee258163a9839a96eb152cb028b7495ff13bc2a58afeac0b031c5605603ac062af40648a5aac07030c0638b78ac0341841689038abff1be41bd55fdabfa3d241638f44abfb0b4c1649012abf70b1407455f99342474c376848923b157de0c9917aabeb48d423755bb886a0794add55e5abca4db22b3c0530acd57ce11a823103624b1aaf8c43b10e912fe2ff817b086a12faaf7c0790a5204ea8a6d14d0b2d57b621a8f2f25e157ae24f85290a2d48ee3aa923aa7cb4f949a4527788b249daaf4c35708dd579e0bd9254abcb2264af1c885261557863aa92d6abbf06948d955dd83d617caa7bc5ff29ed497e92f81f4a66b0314a6587c72669576e39d9514abb3116496355d78082025caeac01701c9574e2ff817b03ed574629492baab9f18040629168ab9b1d5496c55cb9d764caaae4c1eb0362088c10d55c78362088ca1455c584521cba979c52525e5570e0798457040d57060c1936eab7f218c0fd4f05a8ba3c14a54532383be03142929322ab7b532c3f3545d887e5172addc17f26e51b2e36584e2a8670424a1947cf8f9e217aadcc6750ee145c68b887eaab6f16f426954818d0252029c1c755270645e20eac66103a956d60f5877d08ba1072466d1c3232a3c2431988ccab6743ac865831f1f7156c6ad8907d051e3cb2ad8c247052a3cb2ad7c27528421a92925c4d92496144a757c0331d5d172e3fc888b0fee184424f80f90b961462ad6c8db1ebe1c7c2f955ab86ba0ca2ad4d37d060631eaad3c17b00fa226aad2c42f0df24b5c47640ab81560392ad1c01b0042046a5e0c245048610825d1c1b1043123b664d88ed178210cc5d148ed886210e45d2407f90de1edc03f41b3836623b264dc43519355686ad09014a1070b4484155a1a06a0b347a5536b958e4dac560544ba89635ba64ecca7174e111c64e559f83621182acec4292089566e2fa861eab331a7c3b8559788da4162abed30b0b4617e4abe538182a6051c10c5317ab2e4e0498b90daab2f423c85382cb210956562d081df03064dcaa33c6b928ce2312044c0890126073499452498bfe4922ac9c51d02395646111927aab1f17043aa81b10c32089490785d90bbe165c8db8218ab1b0894397558b8bf618ba73cc2151cf156260ec81cb0b2d56160e99584ab0f0bbc12855858086052ca3955838cd20b64a0b47d383620894a1447af893e16b43e987af23fd5606021819eaaff09ac8625355893e4d52abec8bb0c39082e3088889111e1ea43fe820a87970c241e583068d3710e4237869b041155ee42383d8a2db05e48b651fd8b721d543b84e019e5e4a8257cc6e30cb12ae610d91fd044122a623888a894fb18ac31c8e0104a91af633586bc9483290453e807d00ee2ae2520ca4115f150de33a8498a09f13a4258847ea0930ebc815472f8b7649f235ec54b133e1af439750438a96267c35e872a9f8f160c32d4e1187460e9c811462d903e268c41d862c87d31c341f4481185de0efc13043e9aaf6409c1f488110d2a19dc35d8281286e0faa435c6e70a11204634a8e131c2220421f4d0270d2a384c708957b07d220463b7865b800e0a04036859687d33f1c80a803b204e1a547098e112af60a041f483eb00da0e840dd943710221aec32d867310d6410c717c3af208921ae1be8e2e87d33f1c01d86951c26384414083e9003201b40dd943710221aec82486450cb619cc1cd904f20860ea4435557b8b0216543b4957b0b1e07741f548af875222ba36ac4b109d211fc43688d30da955ee3869026aaf303dc1358f96aad741fc51744c9899255aaabbccd3199e1e5c65b52afa55e11a2abac66710d538be824904f208621ac7e34ab19c5e2ac2ab9c0e301560862891c017001e026284dd045050a40aa7ffcfff1fb242a41d3909a9fff448c7ff83a52015448e1d483a3224555c600b800f0129120e01e8482a143428401d803f200542867ec803d21411c5e38b871d07a5061e0b18186aadf1c541c5556d8cda0ea401d8252a7934f24a0584cc841303e40d58208aad719d435d55698452483a8ffc5ab23fd559e2df839f00520234266556582165532ab1c05f275d226e44d936ca997221475d81df25e54b4e07c843f040e304c96952bf8366088c082821898d3024c2df8607090a0e1ca6584cd031a0e7c06c92be90d7058c2a58715030e31a43964483830e21ac24143bd877a3d7aab0c019003e046aa8ec00f2a39460e1cb918302da0772aafc4d929315476059951caabb18046c3458da8fe09f434a858ca92b02cc1614c63a92a0d6c1b08c62aab711740f592d70b2a39d411054138cc212cc000941308fd5566a3a830904bd270e78989c2aaaf0114aaac67704c9554e05982baaaa3151c2a0819eaa9f)))) (q (q (q (ReplayFast.packedGroup 6 0x219e0eb81cd0366189c99444258b2e46dc11042098d4608242e08adf1806082435181410b6616f421247cb88fa20da212cc8d18ea320464485f7251e149c37b8c8684133934632814118061f2c217842508ba31ec1ad86f718ea2e7c643826b01f220a410444258f961a8c0a087550c2e300c63d846106b6269463a8c7904d61bdc37889a907c610944338c6c93531bdc64386f10dd626a44d587551e021dc435c870d1902149c85d49a5980631ec1ad846118e609ac4d389a50eaa1bac37b86f115123c0491d8771075e1c3485b4a8998ee31cc30b83e3084a31ac433ce4f216e0dfcaff90bf044602248c147cb82821a8c63d87550f1e1de4af089ab13521f8c6e487710e724eec212886718d909d61a58e4c80a3014424a414198f6050435187cb0b72300c6498b391902457c6428a8915be569c13a4a89980631d421e8f3d151214bc78a4f3d84524ab278ad50700f64f84784c7cf08dd050663d87cb1e12388c35185b9252e300c6428b3915124bb490186b90c02541c06282250c062b7c64485a102f601dc0de87dd0fc21aac3e69255028211ec29289a1190d3c263e586a319262e7c22192030c062ce464486b715be0f84636934f18e93b6e35c889c915306a4920448d8c0e1232351c6a31151214e8f683d88fdf49740f188530fde4922754c64d0d751a8e351872f07d51a8e59c8c7b0d460fac0ec8c7b045208948af8b9f03be31d45448c8522a239f630080c50fe5391629893309b974c7c2374ce79e2a081a648c5fb24c11ade2ff86b6983718049914c118862372a4cfc5a12b7523863a881ab08761ddc1bf920a918f464c798927091531a8c63d486798ea31e421c8dca8f97391463d47c783be4dca3d7c60d0f5d1cae03c87cb23fd1c4e2378c11268d1b5692487e70d3a211c427885907b20fdc188846e8d4732343cb8c908c7f0d7c07b849f249518d639b87311b911726a5e846e8af30d7c07b924a8acf1f6c3ee88ef0d3a48dc3c3453da3d6070223fc5f90c390fa60ef9354870b0d7ca9b42af82f2562a13cc4ad2962425213ad2a31911099e1ff83af0731087e18f805d1e1203ec3e2881283ab147c38341878cea4b920b2c33704f5020e041826705a20b2c13a82c502ca4064630905a82cb05948d58c611e9d05960c390151e8a407480f83e9009a382470381d51dae50940b2901100c636f40ed948882cb0dec0b2804d284a197435f821f118e09e4256961084f31a34351875f07ca0f0cb059022843f3e5402e868d014e0c3c8e1919504f20abc1f786f90676406c10f93ed26ed07561f4804d0cba07541c243e98cba05440a3901f1dae3e540eac4b508fe1a3414786a728423c220c3c56703a9020e13382d104ea0b140c3808307d214f42b3c3bf23e623547a9453d8066199c35f86d5203d01fe02c80330cce12c4827812d00fd139e11d80a700b21e621f4c083030e099c16882cb04ea0b141f481d5a02a1c348104083830e099c16882cb04ea0b1404184ad096612bc0ea83e9877e235412f80451d51075680a8f451dae0754b0942a38b6a46820eac1511dc5020e0c3826705a20b2c13a8083202a46ac7a54083830e07548d58267030e0754041830f0cce0b4416283bf2c1e097cac38f55009e3aa479e84c510ca470c2be83371e8d020e16882c5010646ac1df825f2b0e09840068ea90c8209fc7a3828f07d1020e15182d10d7e0b2c11d82c523560dec2738f470d1a0c7c79a814b1d5200cc147808289cf507434c8e7d04fd11fe8088473866e39320eac27503aa404419b827503aa39348084277858a0dea0eac26705a21afc165823b04ea1a3413b84731dae0a3c0ea83e91e120a8c041447384ee1a3413a826705a23d1434f81870cce1afc1628151008205947ca80e901c61394ab8847303a63f02239c05d014e09a4238823b115211fc389886523861e64784816102c641541d7839a870b4c647ca427784ea099c1688f45058a00ac019803d1dae3f040a880e303a655c20eac6672845059602081512631020e333847100b6159c46388c91196470c31f879910ce1ed413b853d209e07542408083010206a41c2874f09ce16840ba813d0f8e1f3444281650a2a172423985788acf199c35343e98d1a12cc33394230af9061e36982752032580402582670596411433382c504be3a5ca3883a120be418c1f48fcb007a0ec48288715030e12b43b19042830f1d8c38a803d0a96199c2b3872b0966238477087d902a2061c0dd809c8acf00f433384c5208621b431a88cb0d450fa6162804b0acd099e81c826720760fa413a9013058a0efcb079041077e097c46a8261001a004402780451e92190432286771f8a3b6c277903f0a96339c4cf828f050240924cfcc170abe306a262c03d133d099e13a901300a60b143418fd104cd0fa613a90130da60b14262903f23e63a5c1f444c584ea404c16284c519d3013c2b3c3c504bd13162628edb04ea404c1628c61207612cc3698fc51f3258047a484ef2a8200441df93df04c24104322854b0ace339e1d3839b206d159e6748ce70c0e159a7e8c3bf20713e6602595412071131613a901320720b14022954087d30efcb0042758da60b1416a8669059e0b6481a8f4907d23b6c020815106f60c3c7cc8099013a015c03181d3204a3f4401d870d20de0a2434682752b5e20343af8801098a) (ReplayFast.packedGroup 6 0x271e4e189d9138e186c2a184770c2e1d54ac4822e93b3008c4e3801d0242285c81b89871f3e03e44df49c7ab9a270e4fc8795147524760bc891d138d269e2a59008840717ec0ef852b01ea4f2c977820293270e6c21049418bf6486a488cfc5028112fe07b8970813f270c25f89f9013e285c3cb896b08ea078c50d8a190bfe2e8c4ec8941086242f44c9891106ca11bc42c869d24a607ec50780bd0186142437389a69747286c50c85ff002a009c011801d174642f44c1958d122a2844991943c9747286c4a24a1994322e8c941893c9747404c50f4a1983c627644a08a19086242f44c9891106ca11bc42c869d24a63ba45074a1b9436287c9418a2e943726940d489dc8fdb088c0d887ec9387027c51b47ed88be4e5225fc9f9013e285c6e78a0512d612fc3f6454f82122e8a25fd2a32b8a153c4a28a1f097e28444e189868a9f4a8c50d95c5128a4a8c50f860108fa153a3f6d0412546078c48a92530fda220c50f847d2b9d41064c18a10a07f1e4c51d502588660ff27a7c0df10d53ba63038ee89b9f027cab549c586f205024e1c60524b526e6113840c932f46fc9bd8f02930711d400a8479004618148af92970b5e4c1c28286e701c5171e2e389b892cb251403c8a04923b11d40b9817b204a288a480c8b508fd229e9ee814090874bfc99543ab802a009c011801d287907c651785fb12d5071e11288a6813f27e44ee8a17013e07c40e38843128a0eac8d28a10875707941f7914b12021dcc1d5875529bd240679e935f09b2079430687f50ff22594502888b12d64c9c3008ac108ea46fc30181732ad218bc47f4843932e28ba0f8c997013e285c0f88a2f12d6258c11283ab108626a448a484383c6005401188431422229e302920e9087048c30684e509b2180492980c501ca1f9c6e788a68f0703147a743ab8eee28ea0f8c941135246949af894d123223ec49c8935127a078c929847d0fda220cae741c7942e265c4c1809f123a009c00a801d0046184c4b9875f07de11d42a191a526be3cf44be897b120207c44a58601018a078c0fd87eb0fda210c44195cf08fa25fc8df8f03081a180c0b981930e46071c3c183ab1385265e4cb8987132e271421a81e50f2a40dc820903f147541069b181a303563c4c4ef503f9e26068c3aa843507de11d4a6f8a1f0bba4dd44b581730409271604f8944932f1e5451d809f128a258e0d88f12813f285c04f8963145e027c4cb896b03461e544e292710d3a22dc9a39037942e149c505d35f1409271630c8a3b0eaa510c2d98a1e932f25ac81b8a17013e258c51781bb0b4e1e542fd8a3b22da287c3aa86f908ea193c00e85b3138a26fc39d89dd04fe46842b28771132e181c93a86b904d627f48644963837625344d491a526be21e44b189ff118e27324b1ca0b0352258a505c9d5120a3c544e7496383c600540138023003a26945608a0b24a63cc48ff4879802a009c011801d010a021c47f896312c206a42d091ff00f211f43f088790971253e23a8015004e16cc303894f234124368d2890c813f06ec4c3809f129a25ac25f8a1e813f027c75d88b5086a069450b8a2f0b4e11fc508896b097e17ec1028a1f0faa05ccaed89c488ff148c23f503b837640ec4a6896b18e2287a81dc795145d40de4d2896a929b11d400a8027237e2534781503583be45cc92150258b661cec2b2502386be11ba80ec5b50ac9404e3018ee89fa3184c2dc94429f8b53cc80c45e38bd2178c2cb4fc19f82548c6d24fc1a87635c21e6c2ef079921a637291ce866b0cd44344f998cbe12cc26243bb8d020eea7aac6bf26fd3d4eaa187709e9702a49db93ae81cf02a407393ae9e93127c23e84d90972495c2894f47910613ca7a2c49f271a12e278ac1e30b5611f406288d982f6236225bc4b7296d324e777828b20f11ca6a7b95e70cd61ca2646c1932bb532260d88223229d321e39d917a990b149499a4c8190fa13d263cc1b1229d20f62ff85ab107a579a63bc17f248531d60ef95bd243131ce2d591f498e3110c35b4c6f887e1ada636c8a5113252da635d15923fd1fce30080c503be1fcc8a54c65842a04725cfc75322a92e76a0787a12a752ce6a5a93e0966f060c97a420583be12842158204877b1c641de45c381ea170ca93944c879b0f349ef4adf8352235a544c0a922892a169c98888934b45c4938499d818a46424cdc6b52a41253e2b0894d8e76065a491c01d004e06e4a214921abea47fa101c203116a15bc30e46a38eaa4d0c3c7465180fa49b2104d4e10c3d05060a086f90d4619441f082090282300c6328c7b06b61d544a6894f2b4a4a8c4908a85133626744d24921924624844d24a85835211bc42b885b1d7647a48a8888d1739253e3aa92d908521d5496c8c0318ca31ec1ad85b91c9a457c54490b704d631bc638843303c65674237822710b22a1434e9252929b300c6328c7b06b639343aa894d166e253c13589a525b210a485b8a8986f626a611392ac934b16e43aa861f0bba537c37886eb1e021dc435994e68ca31a8c0a0820907c610b46018c6518f60d6c3aa8f3d06f619449c182252b4a440a328d2b507c63cf41bd842d1806319463d835b0b7239343aa86170bb217742ef86f10dee26944d4876b0d72563c9568461023a072c61e8f13247619444d5d0b71f5a0c7c86d49a98ee24f7c46249a58b72)) (q (ReplayFast.packedGroup 6 0x1e446b549bf80be25124dbc59d241126760b9936c92f726d46b74615829a0854115899d1cf218544bd878d0a3a56224dacfc10f2a1e4c6d149b18166045a4d7c52f1e55267610a833908d1262e6ab847d1ad1261e78494d092ff2e243c98b8a92fb006400f811692f717640a68215045608c44bbc5bb0c3d25ce20a9344833305ac0cc4971abfa56824b7c1eb267125b6a4e80f3294d2596249931b2b71258e25984808d7b00f435e49618b2a3f1a4acc8ed19392556019941292a302a4a8e4701807e1c024a6c5ad038107c62d581f08bf317e472249478b42579a333c667209d25160aa954a927b0b4ca9f46538596194a49cc3a71ca924d60398eae92571684a7b44c58cd613120cec347033924a62fd955c816b179c05a491d808a550a48cc2f11d2d243617f8e9e817302e4a5546d181721b42475c60711d5242e37b801486b30d7c1ac8c7a920f0054912400b88e2002a482c5ad26e5144630685108f43037ca75475d88861d72036c46b04fe01b43d048438bf6210a480d3e50c1523fe0b988fb83560812472c041263121e6a018837861a0502380c66f0e0208da349c06302c9194e18a80a71761193e2e387bd2b05171e01b84ed0252033a1dcc3b9081205bc8c4448f8c0e123a2e1c2d3028112fe16a814083ef07dc25f9093051a42c225fc289050a446a0fbd0d721760a4c83e4181869250ba060c2232a9902162ff80c1030207da00ac0850ebe41fc00a402381f210fc1034015810a008c4b581df097e28bc4a281a5002a287c29ec5ff02f645cc44640158ebe11d400a44bf945e285c042802312d616ec0ef95c513f240fc48a86f922be03d4a6289bf1422116e1af852513390f462cf853b0c1a127c63641f18a521a4a04bc5bb0455008e0f88097004628ba00ac5af237e3c0c1e48014804702144c3802307a2160c93e43e98b2a4b621e8c595042627e496b903e8047261c0f58023003a0f4422e877d23f64b1c113811b08b60d24ada8421075e10b21e8c9f9207e02121d5c74d03522292013d1a107a2158200ac475002a009c0cb948b0ac9068eaf993a6827701cc09d4097810a1d7c83f4085810a0eac4fc8a37097e021450b8097234a4d7c4e789cd0a4214f44ef87552b4a1be47e889af03460fa44aa453da34a273c9af89cd0b8614f448245c39e7a40ec494453d888603d4993888f0ffa255404fc1df040d025e25f8a37142e25ac8a887f91116025c48a8f3d129a2514af88a1e812f4d7c8d28a11264e2812043c4550ea223dc9964085810a28bc29e8a37013e285c00a8027010e08944a681990c9e025c2e1809f142e0054011801d234a4d7c07288790ca6573437c89e70b8e046c4d8817b01ee3cca329c47514264b2448e8a088b87251cae6892a812f0894327894d012e246449e91a526be17fc49c8935018a11f42ce8965106d025e4a68097234a170a04bc64f002a009c4a6819908ea008c04b89d5234a4d7c0bd80e5139e4e644e640978c9e06a43a8894d0c1a0054011801d234a4d7c07280970ca628346d789fe8ca706a43a8860d0a76168444687db114a127c502464f929a241456088fb11fe24340d4935f2366242a043c53d010e28da2e3c959018a2792043c09f13d6285c04389dd128a46949af9179035210345088a050b8e46cc50f45c78c0a180c48c85c3a6be21e229eca37135212fe0428a2e823318141139178810b28dc50b86530c9e021408c84bf0b8617e429185c703e24d7cae68a070b461c1c644894713be25b494f891d0a79171e3c289c28b87027c4f285c72b9a284a25fca37010a4d7c4fe809f142e170c25f897d2afa25ea25fd35f11ca27ec2d189fd013e285c25f85c78f2a27ba25fca13097e1d543be85c691cb4d7c4fe8a172afa282a2e1c9e513c608b62d1930b110a240208cc915045a285c08c8986897f27944ec8a12845b28dc4e195cd03e3027c4f540878362008c00e822c810b28dc4e38915146e271c30d8087143208c40424119840625aa042c085141e241a042c01d138e008c50c8119142e241c00a80270c9e12fc13f8f9711ca16542e1808512e609ac4b74085942e241c2e184bf0c9e14ac32989510e0e186c00a8027004600743be89cb03e2021421f896092a314ac9e592bc8b8712fc295861b12e226bc2e189c10efa26d40f88951087625860ef8c132649170e29584550b864d7c4db48e58c9e194c7898706897f03d425f422d98f2046ca144087928a28dc4728a17129e241c11689dd0b4e14ac30d81f10c3a22e48f488b50c1a00540138023003a06a44b1808712c214ec24f95cd114a1d444b649638b4e07040bd8a1e91cb4d7c51b422d938e186c50b81f1129e4d7c2d3852b0c3a22d475d8015004e066430d822d003a025c4b181a5266623940ef896092c725ec4a5897f00f225da483c9c7013e4d7c4f18959120e186c00a8027003a12b44f089631256253c04b823500f206644f3897782f63b024b1c5fb0c16230443088b51d7627244c5915106ca25dc2378963087a27b24e3c9c7013e286c4958a17002a009c4ac894f0332279c0bd847526be3d3c4f184290a4e401250dc9c70c36027c50b90bd13c6168c293895903e2278430e88b51d7627248a889771433258c4e149938c0e4dd222dc2b108b61df430b84790caa150c01385f32972264a4e3c9c7141f270c4ecc75507f1) (ReplayFast.packedGroup 6 0x50201dc03b1c6200fc0228e650bce15142a085470bb202ec73482f91ba6247473889c1077e37e4a3a854b1cde14342778ceb074e0e6c73140bb807638c4732868301760bec27b40bb8a8200ec71892fd1cca179c2ec850b05fa0efc91e403f9cca0624730803b1c62179c2a085d91b7e00fc0dd84991cda0b8c14b82f905fa374c7378131017613bc4aa4499807638c473283bf1b7e062473085e70a82176433b84bf2aaa39c446a91f30f7e520c0068dd305fa39a42868df91cde13bc2a58c4705163944725403f807638c473283bf1b7e062473085e70a82176401f8677097e555473888d523e61efca41802b1ba60b1417e8e690a1a37e40988e6f09de152c57f918519d621bc0bc87c101a900fe01d8e311cca36fc0c48e611cda0a5c17c8dd305c60b1417e8e6f0cba00fc73484b32a6213bc43688d3119618a4353403f807638c42f385410bb200fa171ce6d05f200ec7188e65077e36fc2c2857b247a39a426884b305c6271ca358e71093237e2171ce691ba6062473085e70bb239bc28682d705c512666df803b1c6239941df923d1cd212cc0c48e61052e15042a58c3e85f300ec71891ab1cc90b560a49472834f12b48ce4189807638c40c4803b1c621e9c73881a7007633a471841a7807638c40d38e6d0cee204473241a79bf200ec7188c611cd2152c0d38dbf005e16142bd869f0966134416a81bb05f2374c025890d04be39bc1d083b12aea398a17cc54118fe179c2ec80bd05f2141c6b942f981922dba16ac5850af6069c34f84d11b7e39a425985e70a8217645208e0f02a6374c735850709d635ca0d3c03b1c62069c12883bf1cc9069e01d8e3103130bbc73240bb9cd200fe28592fc807700ec17c8df88077383c01d803f1cda198c0d381d70312055404e84ad0176392c144868d275a27ea05dc1a702aa075c04e803f0b0a15ec05d8253808e132a0c4c1a703ae12646f081891ce200ec01f8e6d04a6091c73082d5052601040a789fb0ffe470c2628dbb1c951316346953c89330624738803b007e39b40d38253048e131424c8e0f03ae1a24730829313f6202442a82d50082275496d8241095a199c7254689834e075c1238253098a017c01f857b2ae2027419e89a1023512660d3805f0076011c40d803f1cda398414989fb093207fc72544c58296050c16ac303138e0c1a0c4c1a703120b540a48e0e86e3011ca7a42d58312094c162803b007e39b433183a904aa201c43682d506e239a426284af1cd50dc60d382530bd6179c2a18547008e1264725824100c6035c3a342d583120dc40d3418984a60b1401d803f1cda198c1d48255101221540c48e6905aa1a247254499807e39b43468289034e011c40488550ffe470c12982470a823984a9e8de10d16126425686668d17192433d89d5060d1a2601f8e6d0d1a0a2412742d5834e011c03182d50129199e33182890d11062612982c5007600fc736866307520954403886d100a1f5c0d3854b230a131425684e50a820624560403f834e094c1628541281239a401f866f0cce0be46fc8e65097e39c42a58ac107520954403886d0fb2461426284e5095a062604e912303760624062939d1ba512fe1e184be85f30be40d34667834e199c2a094091cd2383c1238253034e1a2c6fc8dd3024600fc1628155029239ac18383031bc213ac4e380a31ce2033c8c691848d1715042a381d329a9199e4ee81a686e3055470742f9938239920d3c2f9034e1c3473042f99b7e39b44f38e6d1cd6199c6df8031052a27ec40488550cc6069c7308253026604b46e98de105f239bca1c83708ccf36fc018829513f6202442a88070f6a198c0d38e611cd612d4040805900b637841b8ce4b066a1a1c35341a79b7e39ac09b8031052227ec40088311012215440388950f6a094c1628dad0a72199c73684b5034e1aa43cb83708ccf36fc735813700620a444fd88070f6a1504347866713da09040098e4b00b6020425684b1286e39a2333cdbf1cd600c414889fb100e1ed4436835313be094c12385410b0a15ec73783070cce39a433a804d13c212644ba81bb01be08d470746898d1a1a9a0d3c137052200c433184b513ca1a9c35485350102000429b868b0d1216b426c81a70f52222428c49fb84a60b14779824d0cda198c1d08e71097e39b24f7c68f13d927ae2a584ef190502ee2a185470482018c01485eb0bce36f404a814b017527062a085470782560240dc9451c1d094e40d825313be27ac391857b0b0e25ec386877092f727044bd49eb84a6206c2f485870f1e1c8c2bd870d1cda1dc413a876318b60a2472549df8bb215ec30f49c78786271a40dce711036399225fc5450a82375a16ac1d71c1d094e7308e6504a639c41e189c7097e39ba129ce6102820b4c16a8dd31cde094c1498285052239b4725858f1b7d094e12983a10752277c6fc425393d619b473282530ffe469c21683af0782398c6fc9615127127b62a285430ce24cf24f5c541007e00dc7348e331ba5279e25a8e6a93cb0164095808093c70c1c0a049e18a820134a1b84ad1cd604dc00049df809255424eec14f1c1d275602085430a8e02a4a6e49cf8446056a409c8130f8a03f24e6d10b1ee60b4486d49cb93960b4c16b82c92115272e4e58f63058e3dc24e5c2cb05aa3d5a4e4c2d305ae391a4e3c6792a6527063af8fc1136a))) (q (q (ReplayFast.packedGroup 6 0x158217dc77d05f2109c2f486171a120f8c0ec86f9195630b4a3f84392afd0be62f8878b043606c41f142eb8efa109c3bc8b5b07322d54218837f0f16447a155c84f10ad0a9e786828f22110a9614a9078849f1164982424d83ae02720d3c2eb028103f69f582f881770b9c0a0403f807e00ec0d380fd1bea02ec14282911bee36cc34c823d8686515205dc03f0076069c05d80fd1bea0b4c11e8ddb04860d4c05e83a10a8a150c126880110620a946fb8699043e093c2118869061908f607e803f007639d40c084231bf903f60d380bb007e00ec1218353017a0e8407e80b31cea06041a482c508460c344f781ff1c9e38dc74782ab049a201c40087b510620bec2368e87047a190470b85450a86085423486fd054e0484091814900ae370c74684b501010bee12183531cea02f40c08423061a27bc72782ab1c2e39d40c0842306920bec7438317180d0bee73a82c527ce0a9a155c28505f508f601f803b04860d4c73a81a7017a0604211830d0a8a150c4344239851a131207ec1a7017600fc01d854101fa0b1411e82390556377471b83af1c6a028c093805d05d6058c723834705160a346dc8e43281238fc23884ef1d790d1e18c8127014646a402e823923861e6431b953c85570b141d08285049a202440087ab10620a946f282eb1bde19a436e84ed1bd50a96093831906d508f607e82c5034e00fc01d823d05d6108c1e1824f1c5a397c6ef8e5d014622bc403918f0b8e395a127c699068655148ad423da7c6393a07ec1a7007e00ec07e821f0b8638b210fc699068655149ab40fd834e02ec01f803b048602f42f385410bb203f4142828b051a38dc7218db9078627bca048e491392087c72340fd8d9a090c07e823d0b8638da11ec0bd0bce15142a185410bb20f0c2e18e491c861a3c4f786591392391c33a821f8a1a27ac71f40fd87421a3410f83af078603f46ee8de31be20b4c12681630ffe469c63d89392ade0fbc21893d5068e379a07ec0fd0d1a54f440688010a1e24f471a8e4902c624e412783ef1c760d1c9ea421f9c6e3794169824d23a254f20d3c03f00761b34121821f07620f1c1df82a5068e09d473d8e951bfa3a3c727823d02c600d4146868d034e3794051831900ba54f440689891159069e01a82430d9a087c74785430a82151c0598e750302095c1f780291272015c02f883f05f221b43da81311f3202040d38e8a854b0efc1e383b1007e00ec12186cd043e0e842f585e9083606041558e7b1d2a37f47478e871bca0a9472742ab8d9a090c2a285430d320d0c32c825927a90a960b1824f87aa0a3426288392add087e2a285430d1e07ce33b8658817700dc01a8df4807f00fc1d780ba81fb198c32f8e48817700fc16480bd02820a7c1a983b1060500fe01f8dfb1cf60b2401a80a50176201c8c785410b0a15ec07e8e81026a033c27284ed1d0653d4a588013008e27bc26940fd85920efc71a8035074239fc3378255100e21b407e83c31d0903f68c284eb1d0102ee1d083bf078638d4742866d04a900fe16483a101760fc407e803f1bfe09d46fb82850622477c6ed834f181d00fe07e80bb043e0fc41f782a50556091c14f8353017a07cc181803e83e70f0c0f98ea11c5212646f841f3806e0b2405283a107b6202442a87ff232a058c11d81f306223d549bf863b0c661e6402d83d71bce386c74e8dc503ae093c74c89ef00260b521ebcc0f069e37bc6d883d7049e37b21ebc541281227bc6f4854b131d0aae14281f39ca6377c1a781f2854b00dc16483a1054a0a4c1428e591c9e12fc72f866d04aa1ffc8ca86530e123972152c127062a0b241d083d6843f03f401b80bb07e20b2405283a1048209d474383c31d4219b412a87ff10024654418821f062a194c1558e9d13de0a9474c43d78e360f6a152c293024e0b24152836a871715142a1933e854f08542ec857b0c3e08c210fc1ff1bcd07ce8da8e0a81fb03f40f980bb07e20efc13a8e8683e703f416480bd04820a7c1a985450a861a640a08869060d03f605d821f1c5a38dc6fa83c31c921c540b1803506220fc471d8dab07e60fd41f782c9014a0e8429c84f7103e208c41d918f0f8a0e2c1eb8e07054e11841a78ddd024e017407e8c05019e03ec0f9955f26550a9e1008215054e377227bc311059202945d8937f1c8e18ec31984f7119218b43848e428c5b0a3412744f7806a029411d88ad00ba381c6ee8499869e46d217dc28d1c85087e05d83f107de0efc7278e87047e0a7c1a980bd0a8a150c01f825906121b044f786591d1e1a1c1468dc9014a118c232834f04023794093821e855b09640a042a7824e017407d40bb8592029417d80bb055a0efc1e38dfd1c9e3a541888939150e0a9a156ce2d1c6e37d418883c3054e392440f883b127102ee16480a50742091c01b82ad02c602ea17dc2fb059202941d080bb006a058c15684991c6e207c1e1883b1272392224cc2a726d20c3ca0e8ddc855b29f431682ac81770b2405283a11bfa37d41e180371c0a19b412a80bb0ffd0bee17d83bf1bf90bee16480a5047600d40b182fb107e1e8c41082ad054e18ec18787a500ae09ea17dc163006a0b24052823b07420e3431e8639055a207c3cf80571c710be61df8dc285c7095c0a0418985fa050205dd195234e0ab415393690c720c441c681631bb607fc6fb403f8592) (ReplayFast.packedGroup 6 0x32c46af92a101f2080c9e58ac10a4e0de446f8d5092a33d3c3df87a09053077ca8195e10eaa393421786f712a205044148d29141e3322414cd13196230d46af92a104d60d5407c882892a310bca8181df12a2285e6948cc918a2284e1ad8e0092a3185c1008d13196230d46af826b01f240ac7278fa72b1218544a8806b024128463a8923e941f0d5c70040dd8212056406c80dc855f186c157822f2a06350cae68a0a941b556cada42af855e540c1f48d429023030c0fa42af855e2c146a188111417367c3cb8d689023287ca8195e1085e1bac3788bf7143a2e0c21288111e022826293877b1aed0abe5828d6917ee34a45c182af19ed281e1248f5a87d30fa48fd4a05a276429416c8f8693ff02e44b94027a33e009a4fec5bb044a06c40ee49998c0a485a2b0c23f048a0f4c2b089988e3f18641cd839711b61c7caee49fb87363ffa4f7d37d0606300a4f6d27f1ddd27ae02595548ac3091411f8ffe85d715841758acc93cf30e462e879518ad27863ca8cfe93bf22bc9e749dd850e3c324e6c5df083d0b4e854910d05a63e2a4bbc9772145076e0ed808893970ea488049c98c8a3aa24e0c4b31311263e006801701d5262602d868d274111de23c847692ef43a4163910692e3406481c82c720890b2e165814092df0e3c8e2486f815a21ba160c0ad058125662bf960892ab39d437d86d10a3d25061b884ca920b17f44db48e58d1e1c4223bc4770a3e005246ac6fb002a3862469c1df034a45c4ae948438a5a210a465d10d1f160b2487748c9851a0a2c75f48c383020562165c9cd0596230c1648f88918743b4165c2d705963daa457c01f002203aa44ac319216921d64b88140833f004c012819e90df0104075486d80822394ab947c593961f12422c2bb2aa620fe05b82188f8b1f1441f82d9210520fe7ac82cf1ed11a4634886ba839f003c9e94197839e010c0cb439d8c8619141ce82c090770d4c09b812b1e7520e615881409063334c1358d32904340c4144828f1dad206e5708ca3175e332443a8b48902306942d38842901b177c31148058eaa07643c7480187221c823fdc6070b6646823efce7d26591f663be942a8faf05ec3ef888c8f8b272c84b90df059a3dea3e0c0c50c0256fa3d4c863299d0fc61f88c1c8f470afc36882bd03de17ca327c2d90c9d1e6647689590f3211142288bce8f3334045e147898f121e6484382d11eb91e6616c82cf1ed91e267c790ad059a43c23bdc5bd0eaa4a223bccf0323ae45ea3b9c18324921d1e8b7936c8e8316ac43b91e925851bf622e896e8d6302cc08d468ba0963b8c0988f508d1316f41f183c30ee119a638684d28c7b0bcc630463b8cc60a5477946398486067446146378b66165a319c7790e0518b63bc877b18cd17c698c800d275d171e3f3856f2b95143ea40850e854b0a9477e44bfa05612fc82f45c3a2e225022b0c18302f22bca27bc5b309ee1cdc3b84543aab256a229cc527251d0bae0bf8b6483b307641758b6a89ef19d433991a0888f494c6c344258dee3632175c5430a721e243c584f703b21de43be85f10bd2177430b8d391ad62bdc0f185fb088e2f8c0d8929b0442088c0778ab50ac235bc2d292131ad216d417584250b2e05cc6b2849d03f214aca5f85168ac327e44fa87890ef21dec2f485dd0c2e17042cb8697236e147432c86b125ba35943b88d690a561c8c59b444789ee07643be84270f161de422345438a721e2c27b81d90ef21df42ee842715ee188c5f184479a720e6468b837f088e447a212c5f10bd2474c212453989ee14e40bc81bb03b21df42ee8d6b256a4a8c0cd8743084e512c805453983b213dc3be8d3923ee345a27bc1d919c90fee008809887eb17ec30543f392ee08aa0ecc6f903b21df466f8427193210cc3c58c1f1c9a55fc66e427184e201b21f8cc2706fe30aa152c2a521950f6e90681dc85d716d48f141f38362089410d41d987c61df40f981d9085e0fd41fd41f38ef21df41cc41d985d607643be877303e630a45cd83f3185907ce1f885c10eaa1df421387790ef617a42ee861709ee07440e581d72b12510c00381f307b6432c77e82950ee2143c83c43db85d60fc43be84270bba14e4147828d05123c347658eef07b6060c3df81df1c024dd469445398eaa1de42ee8f1f050e1dc4852850f8f7e1a043a041f38ed61a447ff823f03e513de3c59058898b013caaa44bf8d3e0a3c14487711dc2247480c43fb83b21df45e984270ef20e646088bca87e307643be83f107f62f4c2188bca87f71df41fac435087634221f8c1d905d61df42138773097e0fc46a48d3307e71fec8a843f185d61df421381d9097e077c2ee879729660fc41fa83f316110fd63cb877d0ee60fd46a383fb1a5d0fd6a59877d0ee60fd46a183fb1a510fd626285bb0ef217741fa44c58bba483a25fcbff0f2e2ff425f8ad70b761de43be85dd17fe2f4c1cc8bcb06fe211482883f517ed12fe0dd83e689334a8c5fb43f583a2478a1f9d29116090fc60bc890487b70bac0ec877d17a60d4c3b9846f10ae213c8ab8bca87af0c0c1ead37d02810d3e1b28c0e86930c141a3d31702810c5ea01814085f74a8c0cd42f98b720fb20ecc78b0efa0be4175842705f60f8c3be8779073230440ec81d1062e10cc37c8ca2862f1df43bc83991822177488f900103060e8c694909f0f7e)) (q (ReplayFast.packedGroup 6 0x140c43692cb03b913ee0eb820f118a13ec4f7493b802a088c0ed954d02be085c27d4937926e247c7a0915b001e518a49bc2bd27be0d22499c0150b821d5430b86b90ed61f8c91d8545124a0e5a48dc20907c2201421785c10eaa0d1c3b887230dee246c49986f90b8e326467a8afb19b924ce2e38c1e923708241f086f70b821d541a3877125b2201413a86f10df2185c5cd891b0e1624cc9ef82ef06f208c425f493386a62e6c2e087710e4610bc49b823106f64be4237885710b22094355893308f612fc17a850912762fc45e38bab14d2298607b95aa927757049d1493786a60de421689371042385c0ed4821904240aa49bc42d085e1524a7e846f10b2050435593dd140a24cc23d85090c1227fc72782891c6d24ce2ff95090aa6060c5dd491b84120f843aa92d90dee17041a387711736201413a86f10df2185c48d8933291a518c48e8dc1126e0bf40ac8231127524ce10483e10eaa4b6437b85c1068e1dc45cd880504ea1bc437c8617118a075c49b838b03b624cc82690150512409a48dcb9b085a4f7c48d88c50716075c0ed893b9266411249bc20907c217041a3871092670d6c1b28a60923710b49ef891b06910d1e40286f7002a1acc3b587090e1a48ec1ff8411124e09841a34927860a27ac1844925803206bc994491f860a5234184491b82824fe4a0147c581ca1f144f148ed8eaa4b64375890b130a1962104c8ed04120f8a1e4d24f1795082637b80150b721d541e482010c3e17642ee85df0dd61bc46e78208879346942dc87550792246c10489a90df2393449987390e660f0c49d89a50042004c48f8937124e249407280c504d63d924d2c6f7002a372249dc5b90eaa08244d48a4292670f242dc87551236082437c8e4d13521bdc3bd809d1486250c48f893b1266249cad1892504d603dc03d8eb2928747f438485b90dee005491d870d075e0ec4375880292371bdc00a85b90eaa4b6437586f10c3e246c78085d913490f266e986f91c9a05ec4a1872307860f1c3b583c9249e238c7f28fd9200e078c1448c2092871be42d089429ba71bdc00a85b90efa1bac378861f0bb2177c6e7c9a5187b0f0c61e8f00934b1d5496c86f7002a16e430b91fd285a1f8c00d80250372241a4a1c77b134923b61f189430402374c37c88ed0d6e1bdc6e74dd38eaa276496b86f7085e1adc6e7cadd15c22ba45818afb86b61a6a56ac36108dd250e56a890b0df22bec39187390e6637144a18dc89b8b493c47181e31a112bee3bd8afb053626945758ae115ba2bf4219835b0e26149c37b8b02934b26946148d0924d2346a4d2c17b038206a48f489a510b632ac9168c2c85370a6c5844ad58eaa4b6456a86f91b892b562cd85a115a9371656b8baf17962e6c0bd8dbf838248d49164bd397a62b5a2e3c1df0b8d200ea0083488b8f49242e388028e0b2a6c9a78aa485ef0bdc0a047038e0a00543814dbb87c236ea431c43310c536f6193921d10b936ee22f880487ef0f6418883f69b7317ac10c4db38bbe08626d8d17f249a48b26d7c17b0b4206a40e089a523d232ac42d922a9b5b2aa44638aa49b57218c9244d3d9a8234f4af28d3e864b09ac192429b9a8e231c697425584aa0a6a6b9c6090a35340625a89888a7b06940ef853c99d7136407c93250aea4b52641c86322fd2f4e5e988c7179531b622f86230bbe07ca623cd9f188e31b46648bf71a52077c3a68c67a47e3142623cd9f190635a46368c4718ce1df422e86f70f1e0fa42c0822722be2b046c18cc906be54dc6c64c839906367a64eca0b1b31320e5828d691906311c6338c9d1582350c1af86f703c610cc237885910ba1a743e692531b064a5c6c68d7701ee01e4294813e993b1bdc2d682272722388c6c18d8d1a5235dc30681a90e9a127c290930b1c3e4ec2641cc6d1991320630685ad271214a424f87db110a4efc1d54c6d8df231b46cf4c7f835210f493748b38d7e46044594c6d9ad2319e3c98da0988f282c6cd4c3f81ee57aa615c1e7279d01c60828070982706c4aec4c1183c607ea602c45d034521ee11394328fcb1f9443d4c03a78a0c12252c4a50e0d2f3e37286b50e212ec600695d49747031430084d92996320259bc52f00091446292851095ff1bdc60d8d8c95f32fe469594fb19952a1e5828d2923ee33da53ec52308492906454935115bd28660f194d28c5b03d424f852926490ff6316942a85570aac1fe4a1790ae0dfc135957a84070de406f822302be074c50b41018202290410143cb8dce0de406f822314320f2c50bc6e706f23d3c1119265142d2906694950314161be46b4843118a233241f0922d04d633dc42b837f2af5286e1b187a8942f285c50cc18102b5285e8ce8306941f1b9c7a794090e21282642791568407080c37c950290531ddc6d042038202360c5058d292a062c146648203158211142d385fb1ad20d7c237885f0dee22f46c682b98a561872101d1f719ee332450f83ef040610a40a083ef04060a841f78a1d0de21bac9ea84251e02282487442038dce3d3c06f837911be1c448ce940903df230c18341019706080c6a140d981b2137c0f781010571080e10188288dbf1b7c57c48299416540cae68bf6855f1b9c4a883791e9e037c20094c68407360c157820314162764a81420394160f84414842d0dce077ca8195e1085e1bdc50b81df1a26) (q (ReplayFast.packedGroup 6 0x2c340bd924f23261c8c3ee87710d3a1acc5648551256209141c88e188e5311641a3861902120ddc23b85890e461ca43ad87758f2a34ba3add24f0e8b1e5458447298c320d1c22c810906ee11dc2c48723161a493c69a45898b2a16242c192270ee225843598351048638648ba88008ac3323c1b08c588217042cae3426f88821d448c9924f03521f6c3ee884711de1aaca9c83dd04de158237ec43d08dd1b560bd91931e6215422f8c86324e1158638a85a10bfe1ca43ba87868aa320440a044fb83d611649b3445b822a304a200c7e926d9047e3a8860f265a06ac08f43ad9b162c346bf81a923650d1e0f58459157101fe27d807f068e2ffc9a7807f1a650d1e22d807f09f60eb42138401068e35242a881db1a6613c46694551844a117c82c8d49086234ca27dc07f075a33f222dc45b09f60d1c20085870b7601fc37b86f922be15449a785608aa329ac5e48bf3175a2fac21c835f01ee11bc3e7922e88b713ec1a384010b0e16ec1d6807f177a2a640ef86f70df2457c6798cc5192e54ac22d8cec89f70d1cae2840089e30dfc0f186d487ef45fc3f38847109e0fda200c4010be201fc37c957706be13c42b784fb0e2510061d6807f08022ffc67e934f1a6510061a387ed00fe55dcac88d49075a109c0d882230a9217fc150820319fa368c6c4818322fe45ac20042a182820a842a8464f89b2148c96945f180fe2b1a1d6c07f1a660d1c1d685bb00fe17c43278ac717fe457c3f98d888c9f56341a345f18be20eb2316d15108763cba2f8d5c5068d171e2ce94d88b0f089493d45619a4a2a8c60d8d1c8803166c23f856087971be41e543ad80fe34cc03f83ad17fe454475d88570df2154cabb43cb880233321dbc531018a50521d6c07f0df20d1c1db84f1075a076c6998cd307962b1c1af87130adf14ac2b0c6f71b290f2e03f8a37146a166c1a3854904460f2c1bc8d892aca365423f88c110c2154e9168c5a875b06c4ac8845d258e030421186fd01de0a7c1be8d3319a613ec1d6832718b6209c418885289e301fc6d143b78df20d1c03f85490282368c1db8141068e06c403f8d490852334c150855104461bdc2784551908a40e21dbc1b10c2e1df4ac8845d03d64b1c96b955b178228dc27d85870eb21d6c37b8d732b6a0edc05044fb9a6610e466944f1958e36546a480c30a56078ca0a4401a45a31521ddcccd06b631520edc1db1a0e10e465443b78be20edc36f8788875b0eb41af836518190eb6547835b15010e2e302928c868f01fc1f543259a66231c6a443078bfe223417ec80b128d0af615f800f04c5082602f86b083b710cc2188ca0833f3f2c82d854b20c5030621195b4815f4b6422e8595258d028622e81eb084101fe2a48209014257141f0807f0c92195c057874523f902be8d280130042090c11f8709015d01fe10480a12b1a0f840ec86f10dd61be4402842f0dee4694ae287550c2e17fc0ed91fd29be3934391807f0da619e4385838b0dd2002495692b503ae0744ac485df093a0af417e88c50182067c26785c708f6297c5ca8b930a4a13c215ec6d3083e41d417688c5033e060c2e390051e7e3fd409a8a5e833f2e345398c17183214945d1407f841202842a4958d07c2076437c81db1c9a1d54a6f91fd0dee1bc48d295c50c2e0af41a992ad06f6075c0e892b50bb2177cac4807f07760bbc16d841e80ff1c8c402842f0bfe01fc200846f20e6215c42c8ebb0d3a2104355819f0306171c92483ad03ea15442a981e10cde1674a5d84ab00ae002c533419f833e077c8a881fb19ae0314549419f9742298c5dc9537176d01fe3918805085e152403f84cf08f651bc185829f0bfe11bc42b88591d762094355854d0aa615bc0c1932b033e2e3203fc723100a10bc0ec85c103761d5430b854912ca2494a06841f053e0474060846f10ae3aec412819f0306400c80290091f2601fc765419f860e45440cf430797660c945d042bd8412076c38841e98082448c07240c183b203040c185c7172a2e4caf28b9083b70f8437886f7126617041f08346833f335c66c8c1b152503065c68a73183230540ef862c815f1c343e240a1841217043aa854907c202843248657033e03043a282430ee21c243868427124e02ba060c54907c2067c32b86490b8217fc3a287550ee21c343848657048608fc32486f10df21bdc402842f11da077c0578307017a07ec3f38ebb22a2027c4e880f9135902be121823f085a4c5c2b040a184120f840ec880504ea1bdc37886eb0df210bc2e087550c2e152448d94df2b3e24cc3b88723084e02bc1a9870b01820de423781e908f60284a318681123a0034a9984cf2651028621781db017a109c050830b042f456c0c0883e8143109c2178549041e085423781db017a0c2ca3e915b014207a423d85090c1217cc7478e4f1c6e3a4c7468de50512193a0f4c8590d56215c41285ff2a12154c0c18a9719e2336c64a8a611839076e23788590d3a17fc0fa8c110306337a060c37b057a4f7c11180c1029636e40ed40c1844607740a093dd18564e02057c4270df2567c13a86f7002a1bc437581d90c2e24dc1c5859709f61b9c3048217018202bca3187bf123a003426784aa815f02bc2f981e9041e0b0c18180ab2532010491440afa8fa138c0578302842f085c6b944fb8cf2109cacf82bd27be1ba449d84fb10ea) (ReplayFast.packedGroup 6 0xf8406c8b0519923144916885f117a29f48f840d98002366a03fc00109ca0464137807f0232036414e8427058e270c4f08d4b14720ae458681b1044613544a882a119a90ae6648807301ba549403e8c5c853b576c39d8c8d02e6157c5868da70bf654946a5926718b903662d985410232186406c829d058e278466a81b50766088cae4947f18ba0abc13582b8876733540da8b0d02f2169c6df89e6858f04646d342b9885a40aa14ec1eb0e7632340da855f129e2c346d385fb2a4a28e462e848d053a4a3a137c1190df2573413788eb0572109c1f181b1044625441308217207240640a082c729e61c2c82242b98b66242caed873b02e60ecc91d8a2b0bf627a44de89951b62276a137c11909ca021a0dbc4630572416206ec6b929910366303810901b211641bb8477258e454c0db826f005223c406e426f8482090c1a840878202366a03fc1011b390006043807f0b76457c00095c50fde09bc2a48ac717fe334c6c481df06be03cc1c280c528ba365478287f90a5e1f346be813922ce128c039945a880317fc20047ef810e563403f43258dce0502137c0010fde021c19285bb22be571413747ef810e5634192c7ef00020c94585477388f61dca3f7c08700fe16ec8af95c524ee0004137cbff158e362460d86fb1b2901fe03f8001161609bc699407f800201fc6d447ed8b3a14847a447e98c0a542a0c7c105045206c407f9201002a063a3e2c99d13f91e2630693148ee7135c282418fa41a00a40c789fc8e0b077c0f18bd0810f01fc4da80018002021c3c487c50fd2469479e87ed03be110c3f792490fce3aec04f80ef03be49243f388851d764d3c3828d1f25e61dcc69391671a351fbe3f68cdd1e7a46942ff81df22a21fd434e81fb19de031454d47ed977e2f2c0c18f3d234a10f45f68a6d018a07d434e885908de0d945cd47e98f1200043e284f10f2a33ec9a78d2e8f9f024cadb4789810e000403f87888f8b0f84043478987c2300469a934f19fd1d6e3ab875310d1021e000807f0f8a1d6c3c48ad715d61ddc0438ae88eb71d6c58647c5800201fc3c48b0d15ae1d142dc91a50c3e17742ef8b010886077c2a48ae929b64d3c3a8915115ca1fd43fb869d23da2b74a6988d707ba050440d837d0846511a3c4c00100fe1d6c638800104de2f2a3adc5a102f617fc81a8c0089e31e545fe42b98572342c2198ca4857310e42188cac827f10f421b8d0480870b647a6400180865634021807f00021d6c09f878909e21e542cd85ff19fe352c0c1917f0d3a1bec45b82b91b2d1e2609f878909e31e5467f8d4b19aa10cc2788d348f1304fc3ca8ac9147228ec26a413f9b4e351c67d87ef1a5d0006000804300fe1d6c09f8795158a34bc21e875119f6315c1b286fd1b56215c2e9871391de1e1a09fc5c10bfe369c2cd8ac91a6a33fc0c18c5d06ca04fc66a8439245a1c4c42c85330a561aac6bf8d9724aa1ae423d89a0827f0d9467f81830b3617fc609845b01de365c295861d25ee2404460847b1afe1f4435c934b027d1d6e1f080428a370d941af8c0a8003010c03f80011912571c08595c9085e1aa42a4860903d64afc13d82230c321e240da875b2056382c202851a8f13369c62e8d9719aa148c1ad87128d53362c3ca8d868003010cae481eb257e322413d810b0446048c0dd807f07c20abc216902b20ba1e243e2809324ca1ae47708ce920be2084354939f00011f166bf875b1a351e2614e875b1a4e149c697475b8f2a52bc62b43ad9a6231641358cd0853b369c2938d968087010c4d491a500fe17fc1d6829d161a290c5808ae915ba2bac062843d06ca078cadf45518a5e01ec9f0429d9b8a1c8c14e807f0eb605ec8d2878104de15423c0cd3f118e347a3add1a50eb61c8c14e82fc8eb7493c47181e31a150eb61d6804300fe1d6c1f1474783061d1c0fa475b83d626a48d285b90a921d6c31392030d72176c2ee8b011486159c39c83b507864d3420d8b0308b20e1457045678d72489c2b3475b935246942ff8b010eb61c8c5218afd15ba14bc4db836500f62ce23add1a513522c0404e8a4315fa2b74062847d0a5e0d9403d93e10f924b3caa4806f000a3ac4788817307a60bd41bd4729a26e428c14490c88acf1dc42ca85912b6e132c0238371119e0b543888643258e4b0419d8706875b05ec02189a9234a0eb4391924f1256228c3f88aa514de347a1d6c043234a01fc14e82fd234a26a414e83ac8aa3346ca2f889a875b05ec1378d1f075a03140fa87eb23d220749b681a118490eb654f95a714e90bf61d68d34853b05ec2dc85ff0d721dc42c895b7099601cc23d82fd03790a6e039889c84df05ec8c98751087a159a021c07f00860a6c69a826f05371e5414d426f9a96231c586404387c601fc0da807f00860e842a8826f0bfe2b2458681a923260c1c3f091e908f6206445c8c5d19aa369c1b2826b267601dc305852b053a54946cb869f0b7a26822a8c07f00860e842a8826f8f2a333c1378b088aa32c3492781a923260c1c39187db23d211ec423885b19aa317421c95e904d605041ef8f4f0e924a2c1d6426f945a28a41374043808606d63ba8d348087116439481a3022a005411a8347036a06dc2ca85830aa210f43ca8a2b16124c0c0bd924f1f9a1c8c1e083b3078a010c3b88e512b2e4ac43c0922118ad154600a85950b06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c3f5869d110a47a442c936518e606f4237856b1aee01cc09594a30d72514c6c6426f827a10f43a88b05234a360c56095cd0b7209bc6bb862724061ae42ed856707861ce41da934d2422363422c8385199109be0d48ac10a5e01e48ff87db0fc2211c3e683dd27c20df41b1835f0282332422c92b0836f0894956413da54657346d040d98f82360a044c0d90f2a04f4000806d01b202243ba81b7158a351c67d925d10a2216410b86fc836f0f843ba843d158a06dc39d8b091a8e078c62b807706ca31fc23785ab10b235e434e855f088d06de0db8b08827b0364000806d0f2a022409e8d2f0b6607ac21e83e1158a28ac5178cfb04de333c1af86fd10ae216442d885d104a211c34e88170f9a315c13583d914c2364c2468d87018a15440fa8d7907461ae414d829884df28bc5158ac508b6304c6c980ef07e2085c37e885d0f9a48bc6c383871af214a49a48c56842f0d9462b41e783d611645e0824e827b1e140da808907c62c2456285b30e76315c03b8365161210f463f846f0b56215c6bc88470d722b7c3b88ccf0b2a0d1a08cc43108de320c42b85c51411036608c80d9027a06d40f385fb0232036409e806d1592352c0f1843118ba0d942378c832b7e217c0b988bd0c16549406283871b15079e08c80d91b4e04f62d9854100da18643aa813d03ce06c42cb83e1093a085c6dd88050dee10bc5528ca31a4e0d7c29580f7298611ba10bc75503ce06c41f084270b66150430c8597093a17ec10b88051c9a1bdc217829d0912078c25f837f0a1e0d7c2378c832b7e215c42f8173018a211c45e83d90c1609bc13583871885143e3aa83e10de21bac37b85b3137a24cc3b887310e6e31f225fcc99183e33d413580f7205608547d34489985a3504655922d0a5603dca61429d95522a445418a9b142e48b210bcdbb03cf1d542d9823503ce1be45528ca315d20d7c1f1873b0ef61dc404e945f0539079e37c81e707c608d42fd87550b661cec3bd8771013a085c56e8afd06ca01ec14ec70d1db9085e0d492c5197a310c1af870d2909079e11a890b07c61d542d9873b0ee2244c5488a8324761c341ad8e2e827b34bc09e806d0df2079c1f0851b100a10bc37b846f10ae20946678c5714c2364a0f3c7550b6608d41f1873b0ee2315c28d8e4d199e1c3492c413d80da2b1206cc11900023684000806d158203646948101018a17ec37c8d4303c610c4664835f2b7d046608c95cd03690466000806d2b9a046410b81e7053a0314298848901de12fc66a835f027a1f3442e922d18b912fe077845b1b2e48cc245c36518b91226ae6829d0a62079c30081a3182610bc66a8c5d04d648b442b885f108e22f42b6861c871303dc91941e7ab9a0a7458685f918b90466ae681190b6615040f58619042e17ec14e89c31472362c24688eb0c0e365c0f3852b07122c340d88c8d0b2e3174003848901de01ac48089072a4a1cc428786b9070e074497c44898a56304c66a80f704d63ea21c4c1a907124b1403980dd2a490fc60c6819126050a76ae68ac8842f57346d341e78eae47648ba92b6827f122c2b24119ab9a0462036c9a900da000409f8089042e1e1414e8745036a088c2138785087a4164231854f0bbe17bc0f3871f20a21e546a3837f19f50a761f08744842f1e540f585b30a821e1430c8b090362088c085840f011e322495f947f01fe00540da8a2b18ae333c014826b031a4a9c1ff902a827f000403682170f2a04fc0dbc785036a351c4248cfa827f02243c281b5145e315c09f81b7199d04fe39d878518ae351c3bb81b503521d44515813f0b661bbc3c388f311f247a48f688612a7211bc14581c3037a16ac0b98d790aca1ae424491e6842f01b43ca821703760f8a10bc001042e01b2116c563078a1e8210bc0890e7606ec3c28a2f036a085c6678c57036f2b7c91c922c81131e1403fd5031b3501b64d4806d00fe000449481190112369c6c58d4b045a088c1f08427036e2782116cb0d045a27848fb81b4845b2c3451c89c30b661cec0da8c5d058e0a74a928cd50d720ddc11641b7836a06dc1bf854f20a2079c1cb422d8e221dc447487531c3102262d985410c3208b41f88223191251fc62e8cd5011206d21f8c3e3045b16cc0da873b07c22c3411689c31b16317410b829d19a90ece35c87110eb61dc2163c52d251d0a762d381a9245a36fc42d885f02e647a445e91a3038611fc2ed807d1b2e46eca92422d835228cc62c821719a20eb421c922d10ae216c42391e90ada0f7c0e1874900fa1dc435c8d7a842f1864084845906ee16241a34119aa063672044c26b06b640ac8138379085901b63aa807f25b21be408c85410b6608b421388050dee1bc4036808907c606c4111808f2056085c81c826f053a0c4482283790e16050412f8fc4853b331c291905c84df330468f826b189502262a087550df24b642d988050de201b437b84270c320f8c11180892306414451583f1126612fa116c5b312161be43aa92d912521cec1f0877b0ee21bdc37587090e1a0a74163822d04de48ea116ca03045a2852163cd811602347c62585391ae90ae66638cc1045a32f214ece4d0ef609bc91d801b0026275c4dd8991127e280404d826b06b601f477d426f875e0ec4401411980021d5496c8d830232109c6cd8d43084a2a1c291822320b904660008d290df2) (ReplayFast.packedGroup 6 0x3640da92a317ee077c6948cc90ea2319a06cd2a31b4203642dc861f0bbe17743aa890b29be1bac3788c3d07c5036624c81b52546040406c83e282032be46658d2b24d6314a06cc5b9244e187c2ee92a32b3646946c1875501b2242c3c791fd29be085c384810113a5085e3aa87710d660a641f141b58b72187c37c85df2546566c10b8bf72a5206d450e8b05143e1f541348cf6836b16e4913952903be183c8d28d83143a34a45828a1f29b645443a887df0faa1fd43fb8ebb0ffa2b0467b869d23d247b442b86fb29a607ec1ef846f1b1a31440a080bd051613640da81c31a8615a441485d4842f16e430f86f90bbe4a8cacd91a51b062fe45118a21160e54a43ea8cf90df6363c26c821704d31ce43998e18842f077c69591510fea1a740fd80bd234a360ca698c8b2a522c1c75d885708de1fdc8f691e90faa33e43f98ac1034a18445108a230b72489c62981b51a8a20a443885690ae6498c0e141b586ee3a2421182b11f5e45dc1c888688203077c8a887f51d761a7442b94d303f611bc0a080bd06a60376211830d0612096415a82b70c71036621784350876578468140258f2a2b2200dc02500da006c06e80d903be08c40808795036a2b2421d848b1c0104062fd81df0eaa0764402827529be1be437b842f023a10944b6809f1f3a3e5c3fa8ebb07fe1a7442b8f9b0942491c1d18fa31f2a11bc48e80890ed6232454140dd81b2077c06e9497036a2b1410b8e0081bb201437c842f01ba146c7008dcb01e6327a06ecaa1151a284c53f40d984622ff43ca8c0114da2f2c402827517361be437b8baf17ea0474abc401b80da009400083e1003603643ca84430f0a2b140da91511e16315a06cc4f10037036406e81010bf6006c69a8ac90c5e1fcc0b995db1b15006e39d85b30a820cfc3aa8923069e489c00d41019b4e1cec2d9833f0eaa1dec491834f244e0a64487893f13ae28040d28c6b22a103765608d9b02021fcc69440d997ee300439d85b3067e1d54491834f244e261414c402581ba0ae4012879503be315c6978a11199d009606e82b903be01b406c8025036a10ec62e8a1319a9037615c806d01b20a6c1bb80dd04d20df43b487950886077c62b8a2f1a5e28ac7008361062e05021bec06d01b20a6c06e82b904d21d241bb80250b661d9c3b4837d036a17ec21d81ab22a218bc3fb89e102e647b42b283dd0f7e38421bec1df292e34c45198a311c02158418bc75b0e2109a61348795088633ec5178d2f145623840d591510ea20d3c6a387f723da0f741be83ad069e16cc91391750e422352134c0251b4e17ec0ef85b3036a0d3c8a8958b14721fd40b9869d03f602f413487710e622352134c3770b661dac2b2951527fe057a06ec377057201b406c829b01ba16cc18b844307321d243b381d103ae1da42b287bf0f2a315c69788c503564544134924487330ae418b806d01b20a6c06e81d103ae1e5422181df0b66315c67d8a2f145634bc0d591510ea238041a787f723da54e41ee828b07320eb63988e18873315943df8ef8862f01b406c829b01ba00942d983ad07661d4c3b381d10ed215943df8317084e0e647ff89e0862f1efc1bb83b50cf653f4a60842d062d0ece03680d905360374012834f07661cc41daca3911a90ece0e885b30a82468c2b295150bae562437d87710d5a1ae424b800d09550eb60128da6869f16cc39b86b30ee10ae603680d9004a2ff43ca806d180104f62d9877081bb009409e80dd0f2a037458685a713c205e4a7184a081bb369c584844327161fdc8f48cfb02f21f54a7681bd125216ac03980dd1af104f6012813d17f90a7629092ba85370f8406c806d004a16cc14d829d0f2a06d462e8b0d087606ac8a885a70fee3aec3e391e9116a05cc0e195db00e601f46c5952508fe1ae444e8d96853b009409e429b80da08bc06c833f004a16cc2a08bfd03be525c14d8469036a51fc81683ad0ea2333c91f8c56853701b406c802517fa06d48a88ebb10ae1fdc8f691e90e7606ac1bb94970b6611bc6d38b09145e28ac62b953906c20a2c0a081c30b560ecc6bc4025804a07643aa94df05360a741da81df0df23934402842f0dee0ae46938ca30f3a30a215cc5fb03be10bc8a88e011d760d4c42b844715aa0d6c0a082af069e0ae2223cc0f189e193c1ab8c4b055e0502212ccf519321e7460f43b583be1be47268805085e1bdc1da8c27193e1e7469143b583be201421786f70df2454470087f91d760d4c631888b10ae0abc1da922d189a312407c930b09b21464620849d0d721f3a1dac6f91986302c65f930b19760d3e0499466853b0a6c0128805085e1bdc37c890b053a17ec4c28bcb175e2e6c5fa922d04d6215c42f8847117a15b423f861d17da149c6348be8853b1be42d98bc7173226045d5922d04d6215c42383d906fa18d491d429b87c6009648587550c2e16cc2a0873b0ee2489c1f086b300370a6400d802503721bdc4834299a3aa539ca6f426f8322123a09ec7951801036603680011b3617ec080950317ee1be4664842503be193a044c35f069d01b603692a3011101b6000806d011204f45608d4303c609bc664835f0866469406c426f9a86078c8d286f91b061bec414860124a6363428887e6827b239c09e41b7aac2454a09ec1b71a5204f45828ac1234a360c062843d035209bc67b817903ea)) (q (ReplayFast.packedGroup 6 0x8761d9818f03de326c35b83b303de0aac37b818f1936077c5708b0301f2339c56e41ef831e0ecc5e9829d05fa07bc113845f0212087214ec18f02720ecc6d68a4283df07bc0c783b317a6089c9c88e232402063c1d992a300020a740bd87811a7a078c46384011a350a765818afd160215c423e85210ec6526a0f7c18f02720ecc5218aa9152249c4219869d10b211bc1ad8a82831f04e40f784990df207bcae280010272063c0ef8a91154a1d3491f8a82831f063c09c83c8831f0a740f78139031e161c26f418f9592300451c8cff031e50420f7c001076607bc0ef853d161a1be45748ae10e9a48fc56e42ab99aa31bc58641ef82720ecc951800107920bf40f78761060e0aac5d78ad7179610e40d491930fb6211c1ef826b17350c1e37b80151486244c5368aa503520c1c22e92d908f61f642c0859122be5404a2042fd82720ecc5648c01044e388c9c882fc87931be4564887b180107be09c83b303de0aac1e48ad68557089c1f441ef9486493c55241c18dce283c06f81ee831f062c0c7413982721be40e083b30a7a2c342dd915f1b161fcc69a413983820ecc29e813905560d7c57086f70b76331c8af8c1b19810aaea6281df0246006c37b896d040e1fe43e683eb0b76457c1558c4f245e312a155d4c503be048c4b682070ff21f343fb91ed00020aac9178cc1243e347a155ccc7243e349a09cc1c1076614f40ef820102464a8c66a8b0d06be517407985bb0ff2457c3e68d8b018a48bc78281391b2e14bc0398d7f0946516c8b341c18766070437c85ff09ae2f2c5d786f717ea03dc1af850f0b76457c26a8bed0f920314292857909b221fc155849d09e64bb423d81d70999143e091800115ae08ac64092ed17d1135e044958d0a1e135c288451985ea0502288cca31a1217c457444d78dee17fc6d78ae115d62c0c21981e301ee11bc3d495bf10ae050405e80c5110a135a287c58709e3006c1f544d796024a5c3f48afd09ae574226ac6f722be2fd45f680f7245d12fe36f8504838330040e0958d161907061d98d35000205ec2cf81a903821b5418387dd08f61a740fa80bd018a21ac6c5448b82e601cc4fe43b3a546006c62383b32b8a2b021d9d2a30036311c2dd848b2546006c25f8c46853b4a8c14e83b30002006c62395c515821e4c951801b053a0ecc62385bb0917457c6d08aff1b050a7614e848a891f36cc311448b80364a8c247848b0a1e0e843a184f1044a135421390628a1f0e84ae2936a89e3122c24784dfab8a29b226ac58709335714564448f80021e4c247848b00020e84951801b0e86126421384d503061c9c80581d120c5135695184bfab1a2fda24cc0010932546c0628d8b0b0e2fb224cd2a317ee4a8c2c38da0891f4cbc245c01b07420f9a011c02301f20c0e18187f889134ba48df444786ae1a6a21dc8a1083910d62928c74836b06d426a4425828a4c621fbc66112c50f6e29294ca81431df405043cf806218ea1e5c77f10010eee2ff8946876b198c49e43b3a9660002137c5b504dd02d62f080b4875b1e5c000401b8ebe006a13cc4e504f10eae3ab8b9e873316b41d5438580e656c2182c6030b5e0c3418280ad27650df68a393b2867f0e1c1e7855e8607222c14c42ab97ea2fa45f6863f175d0a763c9800083b748f44cb406d88be01b208cc30d06061b8416140af878202ba06cc375298102be1e1917a8003006c05780011b3d02be951801b1b46006c0008a0b015e036400d8d4881b3006ca9186f9003602bc0ed80d9053a0464abb835f03c617ec00d846f2b7e217c06288bd0555046600d8ac681b3006c2fd811902e6064cabb8cfd01b234ca155cd890c16547a14ec33f00360df408c829d0446548c48581b10c3216d42a082ab03260774a3f81b1044603fcabb8d33146a316c906826b20924a9a14ec29d003602bc382837d2aee34cc8a58ebb10ae154a1bec01b069b1be44bd433f8002006c50542b989be0e1c242818d2acd02be05782ab80360f9214ec01b17fd0a6626c829c815f006c14c80af0232006c1558193057217ec5ff897b0df2334c69991510ff23aec3e688b5067e2b1c2b7860b295235f406283871b110cfe00d80af02320aac5ff897b1a6645443fb91ed0df2334c21f81df032616d42a0833f07420fbc0dd8001069a0de4a3f8c5b06b609ac91f90271fc20f643a781d702c60e348cb8efa869b006c0578bff12f634cc8a88ebb10ae1be4669843f02822b5462d42b9803602bc6d28bfb1a5a454475d885707950aae00d8001193902be00d80af05331e144bd40af803636a414c81eb0232006c000877d08ba564496c86f9015e2f042c086f701de00546ca8a0b158e55dc3ec819306be1cf491985631b110a6e0d8822301fe0f6a14cc119003600046cc8a27144a36942da819308ba564456186f90fb233341dd86f70e7a36442b195371b0909a60f182ab2bd1085e3a887770e2506d6323865511a9046600d83ea8203440c85c83c3077e0ebc1e0826b2226424487c8ff712720d34ab640d986fe10cc1fb811880db18cc37f401b800201b400d92a3020203640da8f3d1582077c8d28d830fbe34a20dac101178a2e5c21e80d91e7a2b048d28d8306ca45849018be71e121542080c0d91e7a2b048d28d8302022fe40da86f717520e145f741b58df22fe2080c7f3183634ac37b8d2081b3) (ReplayFast.packedGroup 6 0x1ff43e486d51692104c08287108eb30ec4a7c42c38d020d3c3b8857b0585041611f890b0dd61acc1fe810507271ea415e4105847e242c37886b30fc61bac165878113d63a5ca7c942d0726393423080d7020a1c9a161c7610a12182416144138ffa1b5448586eb0f920d2443c8803015a4fe43d0871101731bdc05c95e108261df412186f10dd6185c35987e30eb247e4398860890031be436a42c3817227fc16147fd8f921ff48d280890df61bd4377801516662004388823f0d661dac3b492b50cb2177439083b113d6555c31f8a5a90030d2443c8343015a4e742e247fd8daa1be4044463f8e4a18fa3e4c7cf0ffa1be45b58b3306ca1fbc3e447fd96922dac3f9c35b16651fbeae283ea81131fbc0448a5a8fdf2cfc593835d149d1f860a785c48fab4e4404b915e8f9f2dac5c48797170d1f365c48b8b0f262daa3e4ca5914ba1e4c52747c78f8e0a1414690a48f8f41e414990ca8f83432427490c68f7b43a418890c88f5b550c3bd47a98dee005411f86b30de247543b5875929f2007c15a83b1072d1e968998fb5235e431a3cecf83024e3ed2012cab5004a2b123c0c23f1e0252323bac91d0ee11dce30c914c8ecb270c517476185ca4fe23acc6f7002a1bc437592050c720ff2316c62d2aed1d3e00b82be8c5f18bc55a47498dee005437886eb0c2e269490291d50a8a2e723a2c11d25b2060239ed05f051a40aa393c7271f560c447d34727862a2252392c13702623e1238fc68f0cee1aea0eac1810d9a51f40ea47139f4a3ec41d18f928e0b162478e812f1d7118b6382835b0c591c1655a835d01a91aa63548d5c8dff2c4407a8a4881ab18b461c40d18096014c286400381a2000c06a434181660d0237ec3e10139123e112848e807f00fc6ea46d596d61ac65c38795171519568048f3f09de400a329d0cf218e152c7f2464fa5464bf2323cead1e4213bc78d463f9d5a04d412d412b82563ab40938eb885970c24165412b825604c479c41b3813202742e081b28c770a5c14590ca8c5b18b462d46339d2a3a2c2a58dfc8c5f2b1c3cb8ac48a9b1a543b7854c8c5b1e5c62b46219e0e3c843298eb88bf316b443c45f1a5da4ae22f0c14f203117562ea8eef052e42922eac29305223c7a2e2cc9305220a1477e45ad829e41121a0c3412999162609b812b1f6d15e60208151284915ce16d83310d9a0af22b8c3310d9a15ba069c0d30f7a505a069c03701a515be16f93528adb18ac9bf423d8d1e08f22b4c1d70469159e33e82f31b9915860518560807300e409a84eb266e03522b0c1290ac10176051823900ba204a2b0c4af09d61984a0c45538cf64b922a7ca47159601e4594454d8ed2196a28dcd15196609ac61b45118b4231da06ec6f10dd61df4780942d10d20372287d4971ada115468a44df89be50c45ae843d169d137e5ac8b6d08922d4222fc5df0bba117c26f44f189e210cc2208b5c89e32cf421b8b4a89bf4b843c7448f8362123a26bc4d728b203cc07c8aae89af29945ed80f7174d135607a8a5501f2292207ac0f301ea2d12161c0ed058512660638b7a88bb081c51f443b83ca52621eec0010c0235721eccd1917b10f2629d83bb0ee617521d9c00114ca03145ec408381064182021d061008640621d6c0412c2d0e0e60d8d5e86ff05ac9e7437d830635a2183cf5b074a3df2155c00105550bf6162800101d23e2c155c0c301922ab2150c4572b290a761d383dc84db15041be42699862306c61942559836358a103c20714ee01f4555420780f201dc6174023a2ea10ea000c001037613c2000c3ad0001006e875912b063a432a000c2070df20004011801b1a5e18b4a4995768003008c0008bfc849f3c340928fac840307ac127400180021be41034001875a00020f7c03d2ae903060479294800300040f78207018206c4111959100460b1400d84292aee0a846a340c1800208040608001040e0b14506821d875e556c05040c1840e000416280c10403008c5628023003655dc6978d470862078c13485c5143503060ec81eb08ba10b4aad841c810f0ebc9534001875a07bc00081410446008c00d957706f234bc21c8c5704d60d6c8238275204d002e2b88a852615000606081ef004634bc1008023003655dc6a38ac50872078c1af846f10ae216442d88470d3a1aac455881724a6315c00080231b0e10e43a681ad06be078c5168a29074209ac2b683d90706087404385ff010a304405f87a5100e002c3b1872504a9002e2ff874d001508762da8193070e158c6bc87232809002ea02854d0eca198400542018046006cabb8cfb1a8e2b1421c837f06be11bc42b884707b209ac62b40c183de03040119591040103060a080231a5e07ac011820708ba1df460292d9178203bc37b85810b221d640db89a5043a18840608ccf053e1ac45628d930872017c1af9537064e361c41587ad2bd635e4334899a843b028414f8ccf158a10e41af8dbd08dd081e0118201803626d20d6c26d035907be01180010f2e2c220d6c1ad07bd063e2ff86011b0504e695c805113f9008e00087930272008c0f786f90931008e0f795c50272063c5488aa9043a326c0f7849903be16ec37b915f12da2afc55e820700461fd455d869d143205045548913122a080455284612bda0ff41a98bce843b07bc09c95c52b1a29b20f7c1ef076614f410e86f91619))) (q (q (ReplayFast.packedGroup 6 0x38eabb826b0f9e000468b40438e1a0e4a016c01b0106010c16d8c610059010e4f3808301c60de4021814081d30a940aa87aa81c7020c4f386d500022ad407487650036090c0cf80e306ea1c34152872925a220642b494730166017cac2948725360674a1f419f8bbe4c32074c6d50d5203147b2870d10bd010e38682a502aa010a071c14106f60cb41978043046a08c4055c1b10441006e041801b06160de4630850902822124091870d05a21984435885a805b142427486a88037020c185835301560dd400d89e7181e035437b8b33000229dc61b8c33071214ac618905d0a12038c11a401b81060c2c016801b008a017c04c80e90f5a09b2074c02d01060c2c00d804528e6017c04c85bf12f61ae47a985910996038e1f087be803700b4055837501060c2c11f82fd0e1a1bac37886f71216038c07487bf00363c040cf401b803618ba071cb49000232cc5458caf01c614ac12d828f226d0bf601680ab06ea020c41486d500022ad4386801b8036038a074c5090825038e7b28efd0266432200dc0e30c2a2184147801a81c7417c1478ee0805b02ac1ba8083061600b407180e9063e0c843c682cf04db24740cf850909d209b2167c617008a1eb40d9426d8f9e083e0008d5c833f242c11f86830eb21efa074c617008a55dc38687550f5a3d4c2bd81b281c7020c055802d06ea0c2c4148321008a15a4a1292ae805b0dd4162802d10522d24386800119662a2c37b8845195e14ac89b828f102d00b638695b301c643347b290b5102e3bf4864865d005a029435f84ed0db1038e147832281570dec041833d02820dec1858c6110921be40558dcd04a21a041d080e312f61b54354875f07c20bf46748655013a12b435e40ab86f6050437c86d500022ad40618ead1e7204b47c240838ae202ac1788141010602ac178804b28e203a412f80e386f61be4630897b0ff60f84674807f046a067a055c86d01c61c341bd82c5107e185c37b88710ebe1d5405580e1041e558c1678c0f063e206cad98579036616f42cb806509824a1c0e98556841f038c1bd883f0e1a1bac37b86f110e202ac3af8617058a0a94607826d046a08c41f081d103b2201430a820f063e206cad9855709f2126a2abc85321423bcc40488550c521a9434690cc84db0a9460787550ebe242c1bd82c504da568c2ab87710b8221d480c45579e02213c402426d8ebe20ac40d40ab8de21bdc1bd82c50e1a2ec49d7826d008207a494380e501561dec00f85790ad20f848ed821903b2201420f846084db2ec49d787550ebe185c1528c0f063e0c8440d878b10ea17043b8882b2b1212ac267946f0aae09b243ac235105521c61c980d4907f1c341c989e6894b16f4adb889d09490e4e15282cf8ad21eaa071c70d06ea1be40a08393059e279c41f804101c63f140eb957090db054c1bc891090c71dcc8f048619e0e0c7478c48459e3a3ab40948eb885a344ec87582d11f0d20964319133096a3c6a190c3211089104e209882490b7218489891331f06431c78d882510b52186267841313ce1bdc430913704b643247c28661005a2702430c8631875104e267841310c235d2435c1552c0121864318861226d218e25784b11e3d218612d828f2191206640c885f02523ee41448fa490bf3d6c1448f8690bb3ce47d38fb9104e3e9242dc02d1a01214e32e8663214d0b3e167913a8f83054404e47aba03240ac144905e8c531eac42a86a50d1a1f04314484f854a185480c80d50ebe20aa18fc03b1bca0c7c727482ba0be3b84815868d10550c8e75c831f1e0d0c861908fa7063a3eaa190c323064242d2422cfb3218a0c7c872481ba10a41e418f8fa48107054c0414413904a211420990cc89d313a489c881b1f11212689a8f8305a2439a422c8250c8e0a3c89d84ef1f0d21062e083e2904f1a3433186a52756505a152c82705490e4e1c990cc859f429416790ea904f209c41fc289051e3bba418c96d175d20ae33182951d460f3a414ccb7199e1e5466a4827a14a3c7c14390ca8c6f150431b4825a2663c6c14790c6904311f403f481b89d644d2185c30b114d0b6689c90a305b23e1240ccf6502523e9a274d4a509da13a47c14817a1923bf40968fa6872741e416790b485631c4415883930df239dc85b878196661e045a4439387264a8c15887cd234a1acc35c84931027535c88248118c0a4572400cab5158e1e4c564478184d62d521c9c8010daa0e4c3884639845e41121c9c7cf0dd61d8437b80150d661a8c31c878107260b2a3c0c6f10dee005435986eb0f021d644f546398ec21bc437b80150d6647543aa86eb069218e443c480baa4a35e23fec20d2c19093e1278f728fc304b47d647c9a88a2c9a3b0c23f04860d2231cc0ad0ed618e21adc3490d9a200a158c35b0df6005437786f50df21ff43e486d5166616e4956861f0e2217743598761047e23543d489eb2aae47cc16582b111851ea611f91d91e020ec43904761869221e41a187e08e93005c007809a882713bc7b2435b8ffa1f2420991a50b725714951861f0e22176c35986b909261d245a48b3306b62d7c5b08acd16ca01f423e90951e362d8c02293a501351d263e48413234a1ff495187110d661ae424985b90c3e176c47292ad069221e412186cd029e1d8437b87490b8a2ca45968b2b212a2cba3b0cb330e0e17149d2827e8827) (ReplayFast.packedGroup 6 0x15847b2426581ba017400d890b0de21c2c360823f0cfa0114131826505ce06cc1618f010eb1037602e86f70df2006c384870b005a037448682ed0af2051460784e9065e1b9ca13858980022cca2bcc05d0df2006c06e82ed0e161c2401682c78366303a06ec01b0e161c24016805d12161bc437b86f90d8205640af857907ae090c73a818101661b9437388690fb21b2c902854501aa126c06e82c68af308fc33e920523aa0ff410a8dc104c6099406a80dd29bd04860c080b307d204822b9d1071f6e44dc8d790c88aaf0c6442e450fa212432c18c8fb8858f185c0ec8609058e2012276d02b208a0c4481c44e98f7a441a22ec50f17bd104e89b8f1d096644c2129c09d28e616f412942cd9e0e0b3477741278826049c22e43ed87da3dca264c04504c9130e39e904487270194265427985923e1202ec01b0e1201744bd876504f2017c1be839280bb006c384870b0d8211dc1c9823f0cfa130c17f82e70dce25ec0d986a923b220a446a849b25fa01742de8775099d0176405805d10423ed2261c01b072619f46e6801b04f31c24385802d13cd017603f880b104209e48828f83218e44cc3ce805c893716cc39887708827104c79c439380361c24385839288e71be40e2445d9f5a04a488344139ee604bc7c243ed841a42dc847882722110e4e10689e6824f04d40938fb687130e241c991070e4a3c721c9c133026a3c321c4cf730e4a3ab21bec0450cfa08fc131941b0eb63d4a016c02d06fa42da01fc03f1ce50df6016863b1df90d9e79f8f830a963e2a1adc63f1e1a3dcc099910686b3354c2908d60865f25c40a04323a14a3e1c16690ea863f05041ac835714ed08363e390b7041a4422021c0430b8a42da158d555001a394211ec5d5211e3c3414a910880370c7c388831f0562000400d81ff06460b2c11e8159065d0c8e00d83230df239da191c01b27c6006c73b831f069227ac74b82c5003607fc1588001061e0d6c091897b13ce1ae4405858f12f60c8c03e83e115ed0d6e18f82b10002006c55a858f054f1c141538f0c865f04ac55a43239e1a0d9c31043218c82190c3a7827e863f11cc00d42dd840e2bda127c6db0c561b72095c12b049d0b462d18842858f17cc4b980b722b50b0e4bd86f92aed0a9e3f0910684db43a49f98f84845b44a40998f8081c70c7430a912c817312d489c408395160004524401d863246c411c401b80361c4400d80e30106007405c41b38e4e26aa05cc6b90562000461b80b9185e29dc299856920b90416022946281c7006c3888083003a006c07180b98d720ac40008c37131a30bc4f386f70df230cc6038527220e041443c834906b64fe405687a10171038e35986b90ec20ac40008c37131a29dc617853320ba279c8838f1d04621a8c10a85888107007406a406d829e4182030c7690ede509426181b2805b0a9c146828b1e3d007600d871100c2006c00e90cd00da1d8411686772aae0e8448e808329060ec486782cb1eca3f9485f80350e2a239407186cd27fe1324284802d08ea1ea432c422d90f241e40a7909a80c3006c00e90b7219a01b415880011dfa171431d80831eca0b5c0a080610d72355c03e8af707c21efc4a882d081c7433c863865309de1e6a041c6772906012c74b89eb05ca037caa182c507420ec485a90cf217e1afc33287150dae234446e872d0a92233c32940618cee520c00d82b10002018486780830f7e512c80e83ec810725ecab586770ec21d62030c3c707c9007600d87110106038c48e804500361d8433b8e1d2aae520c16e83b1045a1ae43b7876907c2026c00e806100ca48ec31b8597281218cc03f422d81c6020caab83b10cee247400d8761044355aca7c897a81c7006c036808301c60a142f0887881c71c447398761056200042fc80452aae038c35c876f0ed20f8404d89f90c72005c032877281c716b4110408380da006c02182b10002020c136828b01c600046b585fb051a0a2c78f86b91aae19dca418ecb0ed61dbcaaa826307c22bdc68b817b058e35a41168d5c84db0ac40008f0d051e442433b86b90ede1daca418ff51aae01f457b83e10f7e33942b2837c81071d84158800101060a341458f1f058625ecab5826d01c7014c025850901c509b633b826c8587550c1e38053009647cc4a880e38c8e3572041c2b10002442c786828f2212038c4bd956b0586014c025850901050b0e33b876104db1d64aaa40e38002550c1e38053009647cc4a88083a20a09b47b9406d81c601b477e8569205501b600d80e3216e020c15880010c760c7c33b801b216e1d844bd956b0c5a01b4118902a81c7020c00d80e305861c44aab86b90df90b0e158800105860c8431f8ab486430ac40008f0d051e442418fc6b905fb2ad403d8d5685870ac400082c3051a0a2c78f89eb07c208d477042c39e1a0a3c88489eb0d720f841038aed00f61172110c2b10002239438884c909d214246ae40e392f61be407140838036020c85b90790b8a15a484d40838036010c04180430ad24062041c2850ad24112021c5c513ba423a016c5dd230d006e041801b005a010c16d8c6104420ddc28482c305fa0352161c2db06ee317c3be8c610c2e1d5438695e10d9a15cc37b82c285fb1f3c0718001219a3d94168d0c704db13bc6ae422186620dea021c043033f2ccc074c0011871010e021870d01d1)) (q (ReplayFast.packedGroup 6 0x4bbc42b836588de0d945994463a55a16e435c81d711390d8e2d587e5097105fe2d5817e85f3296c2b984f3022a0d8c2138429015e17145b28b6d0a76168430782f916be14bc03c847d16a2137c3a881a91e8a2d8c32586fb08c5192e79392b9227d0be60578b650b42256c0dd86b916a22c9c3448a410ea60be459f45c58b8a2e142d08b5709be2cd41b295f5115117165c1843d8b422d54599836500ee31fa1b1cb6b171606ec27985c5037613cc1f181bb0846079c0a08b5516e20d8c0d4843d1241171611592ac8b1f06ec03b854e86f71ddc5ad41e7884616e408a935f24061ae42ee860307820ebc34492a70b2a1644adb84cb06e2011c38881e706f515ce08a8b788803077c20044f38f9a00046b887cd000215cc40095c525460af408a83dd1aba2bdc0bd85c50b1e262c9b6889909e631ec3258d3908460f9a325c53b0002078c3bb93610f12194c5f144f382f64db444f88830002032432585d103be13cc5f185210ca748046b245c59c461712325c47d02f60eec8b793cc82ff17f40bf847d238231da2b9c5790ae635c2323c0c50fce21f40fa949f2b9d18fe6c18ce129662f6231dc1df0fbd15ce2bc8573022a2dac6ae958d17c6077c31cc7df1a2d15ce2bc857315ed18be95182bc8ae715e408a8b6b1aba03149518573057918b605782bc8ae715cc03b8c3885f30dd45e788d4822b4cbc08a8ad100022bda08ac11505f2457a315cc47170118a68af86218b7215e21fcc2bd188e25fa0e0cb89000235ba08ac1152546457c2dc85d52722089c2e286f7022a4e44113915f0b724a8c2ea85c50bf2160494b83f9038117fe5be80011ac917e65f185e180022c820e0c42906f23d3c8ce81c087f3108c1fc92d7028210bc35b8b6b16fa2d542238b488bab311c5c145c58f9a000420945bf961a1e4c58545ad878647f21f6cbcd07d9163e6ab8d7f0f2635f208ad1a5022912460d484311241109624f80790a5220f208ac1150dee109408a92970df235bc57b8ab5086735946ab8cb701ee320468b4425822a1bdc08a92972722457c115858125b20d6637c82f580022d6c5b88ad114b62df45a480790a5210cc1af80f7130d04562bc8d710b1e1bcc4c186130c0a457c2bd8625045615fc8b28113022a02c436489990af20d643bf89f509b6541435086df0cea1244946871105ea10921acc57925460d6415e458f8af235c42bc880125460af429d929715ee35bc6b28d570e961ebc0d48d168af300044bf410186ae04022b9caf716d605ec92f43598c0a0d6457b41bf8b4205ec0df456197ba000458e4557954e0004526454594ca0004522450f97ae000458b444f95560004528444d889e11345d345039c22415c1d4901689db04c409b8f8c89d33b74826829520290fb61f68d7089872f8c22a8d1687db1d741f644779e860e8c7bf447387464492209caf70a7a2f8a19fcd57067e35721fbc1a907910fb69f68bc2879305ec9ec888c87131d34942437d8002110c21e8b1286b32dac2ff817b0c1e10a469c86e70eee078c0fc87eb0fe220741e443378bfa1f2a197d1111eea04cc787431f825e04d475342e782663cda167c1e31a710b361e089fc858f110c58842c380022b4215ecc4716c900765b18a4f0a4a2d8200dc01b03fe0072153c011009227ea106c0250d510826412841281e31904104401b803a393400e8337003a083400d40259042202a00dc01b0df20a9c012401b80361c2c00e8e4d003a1be400d870901e224344f3823d041b018c71c42098c961ba2090c6c705ce19f415e40f1803a006c34c870b08ee1c240ac806328aa1be41a183d706fa25ea073c2cd1d59037600086b080bb0d6429685231a9d00b601983f6803b006c02e86f90dee0374016801d01e21b9437180e681e3017437b86f9005a007400d870901ba568c3858121041a0bb448583fd18ca13b4607401d80361c243858121041a017437c802d05da037437b81b314e2302c604852b220e3edc89b90a312ee43240788663003a1e5c3fe412180ba006c01680dd12161bc430b86c1047e19f402582ff134a475437485450a0641c2016c0dd00ba1bdc37c801b0e1600b409083d70412006c385812107ae1c241068127058d048601680dd00ba006c48586f70df21c2438586c1047e19f44d2920507fa15140908c65059e0b0a132c5250a623582090c05d003619f4016804501ba1be438581270242098a016c0dd00ba006c48586f70df21c2438586c1071200b413283d712060b1c3a28e750dca4812163c05d0df2037453886f714f629fc00d87090e160b1c9ea8a0d063e4e1452f42c7858a1b9c53c857284cb006c385838901ba017448586f70df21b0411f867d240a0ff4132874518ca13b40414265803619f43858709005a0e2406e805d0df21b0453881b305ce0af2090c2e703662a4206ec05d0df2006c384870b01ba048448682ed02860834163412181ba017437b86f900361c2c132805f02920cbc09083d6865f006c06e805d12161c24132805f06fa1c2c0a482c389860352132c0dd00ba006c48586f10e121c2c360815b04ca0f5c1068243058611cc00b800f01aa1d54a0d877103ae3c041f142c380361c2c13283d704861c2410680dd0246017448586f10dee1be436082c50dca1b9c4348573181e035490294270a1e1d7c24d800107da21741b887a50aae) (q (ReplayFast.packedGroup 6 0x108c69c81e30bf6087465b85a5088a06a42e185d5059a05cc61c826b0712213445e829a859b45cc4a6429ba3e211fc2938d5d070e355a043c5b50326021c14d4255823635aa10ec75f002a0d32105c0151ad507d62da83c30ac5046e0008b86815f02bc080c001020102be057811a827f1fdc8f6921f1871046e5b58be303be1be465b8d170e9a48fc61c41158a6614c46a64101802a1f3a057c2c5043a10a204fc5b1027d005608d80af002a1bdc17a95c506b20454166809f25460cda04fc1bb0202571437b800103ea095440286f9085e135c0ef92490856027a0fad5c50dee00045ed85450df22e9c5c7835d2a6d045600a82f506b202bcae2811b0dee04540fa837d066e4a0c1b286f700021be426b8383155e2aac54e8a8b0b52127c14c81ab0e9a082a1c1c1df0002306c9298d11195e4f0c3f34365a5061bdc0008bdb0a8a0d94287437da5460df20fac01505ea0d6405795c50376046c08a854906fa04040c1923111461fc4a5983b303e90df6000863e86b302bc2c3842685eb0f8c00ac11b00020bd44fa801485eb02bc08d82f506b206ec1c182cc86b300049518c470a7a2bda17ac2f52b1a17e217ac11b000218b408d800115ee0b342fc811b02f602bc37b82f51c4600042ff95e51aad0bd608d800105ea31ec211811b000234e40f18d1706b22ad217ac2f50ab1040637b800102022b8cae28a9485eb0b1421482f502360b34057837d077e161c1c1838c84ab000412a8ab2877f046c000892f002a2bd21bec2f5023600040dd92a306fa18ac4f8801486fb02bc17a811b06fa14f41c6c11b000225e400a8be086fb57340e042f5858a0bd42144337866e158217ac2f506fa0b3219bc001066d0df6057811b00020df41c1c6f7000217fc57b8c1b2b8a2ad21bec5f90b0e2bda1acc1a90fad0bd60dd875f059a046c00092a3057a032400083f71a2d005605786f7002a0df2166c11b000204546ae411b859a046c10742cd859a046c057842705ea0d6452c89d9010629145258a4f0dee29541bdc0890d350d661668b55022a02bc08d842705ea076437b86f906b20e0c26a81ab071a114495e8ebb10ae408c5b4837b16c50e365a38b4506f71d541bd4383815e1bdc08d84270df22d5417a8b1516362c44292835f087203dc2e4939a86f71364a32435996c22c645b98b4306be1a6a17ad5cd17110b3608d842714b602bc08a86f70df22de41668b2116d62cec2ff85252556215c237835f16910b36057875f02360fa411283e684171144105400b88fa167424f800a8237046c16680af0dee0bd45ad8b7d16922dac0f2844b01f21fcc6e542f58236108c5be8b4916d62d542238140859b1be4057411b86f62c8497680af0dee10342b9811507d210a408d837906c2535c5be8b710a42419a08dd2ed02360bd45b5411b815e1bdc636848f059a017c891811a85eb02bc1f492ed0dee0d6422f82f486f70dec1138b2086f70efc1c180af0b5a25744ad837a870702bc1df85ad07060e3411280af0b5a1be437b86b9002a02241bd891711fa257c4a9849112ad0f0607b85250a7e1f6c442939a877f0e0c0578a5b16422e245ad822516d62b445aa84310df22d241af846f10ae211c3c0838886b302bc5b586f724060d621c6c94b12920dea1c1c423015e08742fc437d8b5a0dee3f183c3075e47321b2d5e30c8d0d8e44f85d11e8d07862c7854f00f62b3a0a6c3e1045504060008ce318362ed2057c101000235c40f08101015e083c0a643619dee52c4388420fab8a0f8a0a6c115029a083a19bc383158105360a685f883cf227c45188830fe24b320f0d58d07c602be27983e1015d05360ef80010c722ad2057c10109e602bc0008115254607840a68af70002079c2b08d511a26069499685ab0fee30d48f4948e83cf05ec0f3833703524d6c8d9850e866f00045e184011a19081e00085f909861ada0f3c0011a1e4d6c5ec41e1a546000408a822b25da079c0f08ad315ce28fc31d8aee83cf00042b08ac11b0618ec68940af822a040400084f3135202bc0f38207147e2bbc0628aed15de28fc2978af308fa027456c807b1d624c3c7954207815e26a408a800103c2360c5608d131aa230d42d581a90ea2183c00088a914821f6c3ee8cb10d3a1bec9298d5f0b9a481a0f0c11507ba0f0c0bd83a10002045404e820707820ebc1df8ec91d863b5438a866d24f206f40f081e30fba0e3434e91a703ea1ffc155946083cf13cc05789a90b72045435c81e707861a2421492270b22132c269804706e2094c467871122ce190c1ba870682032e2c0808b6a853b01f456f9351038505362dc8f3d25464ab408a86b90d121644265938f06e205543884101853a571419b810106fa0dec5aa8b5b16421d4447b92f082030f8c56884f30b720a7419b93970c3e176c951842306fa0fbc08a8b79170605042d0836129ae2dc4080896506c62df437d86f3274a11a413f878121a104062dc8b55272e187c2ed92ad06fa16443ab836316fa1bec9d2851f08d22d2413f814d02010d8e1b1807d16650d865aa86b90d122ccc2c88361271e01cc63f433789e626a414e42f98b3a0cda14ecb8b14b60be42b984f316d62b44ac68b210b8a2df42318b7125462e0c956844307c22d345aa8751035614bc0eb81d106ca2ccc42b885900f6211c3558ed1053a24122e2c4430a4a) (ReplayFast.packedGroup 6 0x1962167c30b29d2050416782be875f05041858eeb280502fe05f8cb917c90e7e8a9940c871b19e4a96438985e231821c3c55b0c110e164fa800112d10e0e072830a8703090c11f947907a90df62ee93a886f30d74121935886d34f4412f804b05950d761ae89f886cb06ac168435d800225aa1aac4af1e510d368469099074e3f5a1a3c347174a32b42218ca6868f0d1c21f8d3a868f50d45ea43378982131c2cb409181221bdc4184091866e29b407b8090866f1bdc4b643299ab600045bb430d84862282184cb8f00022c3a17acc0700022c92176c3851e5a466c77a42e9a8060da498b425783be4bac9c541bf837e4e2a07ac6ff01ea03dc58d417d8b6a1efc9e09463054505d60be81750f3d00a6308843b1c4d008e8ba91c70052106c1ca8022837f06943fb91e9037d04661c0939c81b70214007825701b60462166cb1304d62c420dac4e9036a3b5c14b90208573236c1a886991c72196c00c9604855f16dc4ba429d84fa39dca3f86410eae54cc3b842598e3a51da0fec27d04f6193400c839a83f351442c641b589d20a4c1488ee4821f1414176850682170b5c88340ff861a0c2412c82e8818300641fd40918dee2fd2047c4570d6d0236042896e80e301c414e83e480e3186c19495cd000227d430d897b000235c44e1861b06ca0ca419b85c1036218640008071156a0234609845b01de3594295808f0a820fc404886b9068e07e435484d9018221f443f8885116e144c2b592fa81830954ae7847b0aca1cdc46a4091800201c455a808d0c360ca419b845b1aca304c077880b07ea22d444295ea811f000430d8329066e116c6b2852b182603bc67285c12a06060c9a392f7116a11ec44295eb0a2e202c24e935c811b00040388ab51386186c19b85c1036220a468b8091011a01fc060808f1015030630d8329138607ac24686a907ea23043e8835513cd0236000836519ca270c19b85c10362186c0c180c110161ae4376808d1342151c23d928125ee476429884870d51030630d88290b8214cc97a8723244e279c13e826b205e07447f4409180020cdc038861b1a2e20a455a89c30b8206c430c8d65012201fc2a080c1068e07e4354953706ba279a060c61b0002202c0da88bb07e901c6000836519ca270c30d8329066e17040d8822301fe571cae4810b191201c44f3834d059a345c0778d651052540c13581830182148c2938fc30d52202c0e982af28ce31ec10b8ce91dd61c2c7e240c1aa06060c2cd875104d60cdc11185fb0c36212ca9c85750a2e221c447888b0d3a1aac41688f524aa0ae417a847b0282174c7a781fd295a0832047c6b92bf101c60f592bf036203fca14840f00e2023c06089670052074c0a592a707fe10442a140918a5603dc9a388b5110a23bc28a85cf05e902362e086b9113a02440468029021e1384960436587c20cda1acc37911bd07e630384850abe07e439884be86ab0d742a841b59aae359461f8cb680e349940c68093217a06c4111808f0b6a03fc0da834d00e10d3e601830c80e300a41cf8070869b1864a0e8db928fd0d1e3ab9292867f128c1294337853a0f8a194c20b00350c5e2588d4c85eb1d442298786859f0ddca0142cd996e114c68b42b986aa0ca214ec0850537186c00d4273810a190c12c86e51e81002e290800a84e30a2441341f988f207e20f7c3a703dd09be00084f084ab1d4c24d424f810a1c5a10ec08507a5085e042842c8417021421342078a02154a102c46b04e1080e042949083f309bc15c41e5851e262207ec0fd27a1070e2968aaa810b00540428254815f1ddc97381e50fea21448124085810a02bc08dcd7100022e2a057c0af0f220702057c3e10f2a021400a897b15ee345c0d48b6b0b4e070c05784c317c6081c0ef9149040a35a475d8173116a576c6ae847f0df617fa057c1c3023634e400a834716d61bec2ff859515ee345c2fd8c390a7202bc6ab411b95ee169c0e183ef08520dd457b89f513f2046c68b8449035230e403e82172a2d070e65b8af70b4e021400a897b15ee345c0d48c3915be0a744268d5704e61ae405781c30b2201ccadb411b8236355a0fac01512f506b668a800116a5064e00a86d4827f2c8c0008be482371ae418b80ae817f10dc226408797be000458f4085810e005408d8084810f02fc1f0808500022b4405f875516aa1bdc2ff8087170617dc0578b330a722dc205fc101010b02fc1f08084817f00546b58af707d61d5468b8b6b0352021c6b484130b864b6416740af8d721a22043c7550e7616cc1a7877b24ea0ebcaed856508ea125c009923a810b35bc3af810104161e5c3af80af0282108c10e80850bf2345c69c8cb7027e4bc2042cd1705361d7c0578141084634e410e8cb7010e2ad40c98d6929fe050455a8b6b03c60edc6ae86e7088a1d342fd89f313ea27dc4fc85a5116a22dc45c88470d3a21dc0fc81fb010a05dc05e80bf187209ac0d683df0f3e15d4468824f03ea355c17e8533097507d637b85090bfe121c07b852b07fa3efc10a906a83272dac2fd85a50326182c97d833e8327064c5b584231a72078c45b869d24a607d46ae408785361d7c5b580af0282108c69c81e313ea27e42d28223010e35a437b820306f217fc6ae847f0a4622dc45c94150d5621dc05e8adb1aae262c24f84b685371bdc2ff8d170ebe2bdc5b580af0282))))) (q (q (q (ReplayFast.packedGroup 6 0x154a049cf3b026e0b9a048c53103ea271c192843b00aa062417b8085070a156c00a8093046215ac1f284230ed61db4a3f8255039a165c34b959307ee1cc41b8840901221bdc4d089e701ba1aa40e181f68123024438344098ae63e521a6c015046205bc00084d7284e3e7a12ac1b5245256dc12a409383ea271c21b8325087601540c4830105ee02141c283e508461dac3b68e4d0126057c0ac88c503960954a9a9513094a37042af94f4812739340e681d70126056c12a91b71cb6165a0fac385086e0d3420781f4869b10241a64453846208ca204c5c104160e14211922707710d36105834d07e357341da43b9886e0fdc1df8720876b00541cbc6d501ba0e560388d6a869b06242ad8015045e08ca1a3c34d04cf099c7f983a51ff9099e1d189ca817f02fc1a3421ba53a1c641dc826704350d960eb823284ab0bd42ba816f00022e3c6118c31185e11441b242338a063f247e9416f961e0404593416b8ada505a02ac32500a9027e042840902de0e5a02ac52703120e1421b80550e121be446a87190e3a027c2ad801512f61aa412a87710b7a52c4012900d215e0ea48a1409f80aa10dc042838511aa1c6437c8709002a05ac4bd960704aa027a100c3a91f9d07ae7208e0307523a920d1c8c513cd044600a89e681970a544f3405580aa149c17b81110196068c8e4820b07de0154293830f034e06241808085002a399c0f581d30ab2066c81e8f5120ce152445f80370cde207c4d1918b076a120483484ad263907ae02a852703120c0417b800502be24d480f90670d160a44337854502021ee20d1c0151cce412a065c52703120bdc2ad80cb0402424a065c1890a4e082c1f78055061e069c180801503463d848448fdd014a22fc01a8823232a463c417901f03d6032c000836c8347149c2ad83ef061e069c180847704660e8c87088bf103e268c38481a284670fbc293830f034e0bdc7f888bf103e268c3848452840343f41d18ffa83d7048c098823303ae00120d1c2f70ab60ed423984528223044421b83850dea0fdc1058385002a0efc989897a822310dc1c291cd0e050436879855d21ed04262d9809f8b82066a02ac30105ee14c402a8109139d015629881b1013e0444a58818906020e1400a8395041618240d18c7908b604340e881eb04020fc402a41eb83d618642a392a70d86102c9c343f1802a14c4105856918f10e5622c820a8223082c2a0809f0c32069c1c2845903d614c460981b108b616d4088858f0c9a1dfc25591e50841027e2c6820b03d611640d38085070a14c460981b107e2138c2ee84210b1e0e5404f458f886e235204fc3850402503404f458d8416005430484e30a6302141f144e38df610dc21d81eb0c320e14609810d09c60f7c32688d483872ac429881c28a4f1bec37c83250d820e1437a84370e120fdc1c2801512f60374354840104aa017403f85bd0ee21c8c293458782022d9a2bac0151732040461b45739f220e8c7cd456b9c1237cc1d18e148ac342047ea83a720ed064e77c8eec820304040008b5482030404000819282030404000820b13b21bdc5a485ff0fe61a6a2afc42707d1156e0428ce5000202145a64559845e407a2a9c83b1e7604947bb455188021dc22a7c4010c6d150e33e8263064914fe1e283b1254d12ce33084b303c914e637d84488a4f005406e80850daa35ac672807103062f8c9b7916f09410b1616287a685830b1416043af858a0eba291c2c523950da61628368861b0b149ed4141861a0502174c2c505d1008e011814081b7036c0a04517a2fa05021a7c34f02810d661ac814081e30b140784515858a4b8a139c27302810eb616283ac81b303640a0421f858a087a190c2c50641144e162886e8a1f0b1474841ed858a07b20edc2c503b51406a608140860b0c140a044238846050227dc4fb0281071616281c489e71fa40a044f1924e0502274c91f028113865e7814084a30b1412844c7858a277a260c2c5115d12fe162898e89770b144aa439d858a0e7225bc2c5132d126e16287a281fb0b1407e4497858a51ea248c2c519d10fde1fb814082d30b140b4448d858a3732243c2c52479121616286ce88ff0b143684479858a4de206bc0d7028111d61628e1c88df0b1474b446b858a4fe222fc2c527a9114e8078140889b0b1473a444b858a4f42224c2c527690aa616282a8888f0b146304445858a22c217fc2ff02810bce179814085df0bbc0a0430186020502172c2e502810bc6178814081c303840a042db85b60502170c2e102810b7e16f814085670acc0a042b7856e0502130c2c504c1098e162826284bf0b1412f42bb858a0aea21dc6e102810dd61ba814086e70dcc0a04439858a1ba2075c2c501d50afe16282be886f1b940a04217858a085a15ac2b5028100a63bb802881bf037c0a040ff81fe0502218c8cb225e0d9c1648fef0a96439a16bd12f06ce0b5c80491350a9644f21aec6cd07650c361ae830c80470d7401140ff86ba03fa216c35d10c510ae1ae87a888530d743b9442786ba18d21f8c35d07e1108e1ae875a881f0d74a7c440186ba47621fec35d260908061ae820087f70d741fe43f786ba21a21d5c35d07550fd61ae930887d30d7491d43e786ba54321efc35d23f1035e1ae80d687ab0d748e343d386ba3c021e1c35d0fc50efe1ae9174876f0d748bb43b386ba) (ReplayFast.packedGroup 6 0x5b428f40bb80d6022400a8709069e003c41b939d094601341828023016f355c6ae898b156a30e417e89ae8113056c0af406b80d60224aab809322ce1c7a044d4690046022455a4093829a4ab2044c09304b604540d3406b8df602cc08b806b0dda5254a2b94870cee090caaa8089022219dc326877f08562722044c5b707ce25d409e840c804705e405d80b70df60624059810700461bb415f9457290e022437b813f002a1c341a7864f294206ac234810e82f302ec05b86fb031202cc0838023022e01ac3769495057e515c4be94870dee0054309824328a6065c2ec85dd0bbe180c379849502f216e4388842d05b61d4c1d583450d0a0f4c1cd41ab8002296a087c001065e0d7c2768b412a8e2d0a05dc6fb016e02cc0c4810700461bb415f8341290e0b8405d810e82db176c04bc61f012e1892087c0010e1223145994107811202dc05986fb0c0a136c27981c52519008e08789c5020e008c95195c502f21c240b6417f87a60f2a0b6d2b50bba1acc12186ad011206240008015106e1b34088842b024e17e45b88ad1170605fc5a6412780022de2087c0b7016614e2083d2a3016e11344e2810701761c42083c9c501121bec0c480b7002a090c28b82b7020e271400a88370a2e1bdc2bc92b5084617742ef87710de60f4c1c68344820f1bdc3104023816e041c04480b303121bec12186ed057e5254011814925d9008e4e286f7002a514ca5086750d5e008c0298709106d008e234802281131bec05b8189024e181426d810f009a05b46ec83f3016e062437d84db0302181437b813f0002184c8f7857b12e60224823416d889a037a093c0b70df6062405991dd028a1bdc9568578816f1bec0b6847f0892003c23586cd0a3e12a42c8857f22c61bcc00086f7002a090c5b880b70e161c34951915f24fa12542bc877107a611e44a2882505b102de0b680010df62d241ab847f031211ac37b813f089202dc22f851f0b0a458c00a8613024e440c52d841512e605644cc86032572204a0b6c1890df61bdc09f816d0af1069e0e68eb6827f000409f82c7169505b60d384a302da4a8c8d2836103121bec37b81ab00021fcc5a441ab8002535c234910e82db069c37d82e105be0e2c4e284a303121bdc951846902d9069e28f85db032f4ad40bc413f887e110409f418982f24ad42ed92a3255a08948d285b92402000437d86f71716296c5a48ad116f211040c491630a3e2dc4a6b859100f214bc4b2809d1e5506268d28b79255a0894568920114b64a8c10a818916e2535c03c852f0c95062635c84a304a6514a0bcc6f70af105be03d8b3682db00042fc8b8b16f22ccca6b8b7114b6110c297807b0c95024e0e1809282cf30bc2978c3082bf0054a0182e92bf60134408415b8d8e19c421c413d84561cd4afb407180e22c9a08ac1151076096a08ac83b063d0446347835c821b109c3bd4109889a056a082c45111f503a600a897b0ab64cb43fa869d01d21d440d5800103be49240b9820b02f2000c042801515ee35ac6b485c10bf607ec05e80d3247e32dc08483750a021efc08289931aba0b44a898d568213000400180852a2a15946ae87bf0c7614041b98ab481d3000400a84a11ad50356829901b07463f32048c0030e2101561df81410841000e00180d5010a50340b68091070a10dc9de871907ee0e34384843b00aa062417b81fd01a6396c0fa4091802a09540488437070a00541fd86d481ab1c240428385086e02441fd801512f6108c05040d381d205ba067c5b50546475c8d140a190821dc2048c00307fe082a012cac1155611f4556400381a60094001818901221c248104091812207441058091034e0c0417b8085002a066c11a822f0142035406781670422065c0ac40d5870a0054211897a819f069c0508619002a25ec21b843b070a153c34b83f70e620ee2012c08507ca0214048869f019e042401240cf810a0bdc0c4809102d6271c0488437064a01540428385002a044430b83fb05ce118420284030dee0e1c21385f3039e1b12012c38508465662001c10d01aa000c34f8091086e0c9417b83850ab60054207897b0d52108c09e877126e216f401280ce821b000c14980d5086e0e1400a840f13cd03560fc801501aa185c4f340d583f2082c048808501aa04544e38437070a005493a81d303a20434192805506020bdc1c28015080610144f3855f0dee0b9c6b9815f0699035600a80d483f3021404889c700061a7c02a818905ee05ac08a81f88007034c00141158eda15543a1410d87f6279a069c0551c99000e3848002819f44641d290fa80070dc40488325034e0c0417b855b002a000c87f8f7921ba0e9401b80a5223a472488b866f09d6043411b870101a6201c2568001231e0ca408a80ce821b0bdc0c4808502d5000e1b88091064a062418082f7010a156c08690c11ece0e9486c91c921aa000c0b5c8c503a60f8a086c371012210dc19281a70ab60a141ca813500060434188836b106620bc4d1919502d5043687183a50219000e09a80370cde13ac11b87b9100e00048c78002872b0a140d383011ede0c441ca43718e120bdc88d81a721ae0a141b8839580aa303a1b8c31121e90b9eae6820a807312bc330803884ab00041ca41f58d2e153a048c1f5012207de1f8820a83eb02440d38015041602844bd41cd825e04a475541c3825a)) (q (ReplayFast.packedGroup 6 0x1be437886eb004217d4000872312d22b445aa8b8307a606a4407817e8043048c3138c650d720054ac683e103a2075c0d284cf0f7e19fc0048021000203d438940218246135c3894013878e0f4c010801304860e0a01ec1150eaa180c27b8779070a109a01dca3f000228f201ac035156a00043ca8a56806b00a455a402d806a1eec066800102ee24c449688ac805700ac8d582f1009624340b48e9300560bc402582630c8646ac18683b100a60b0401d849128e224642a0803f233a18cc74a8e7b1bfa3a3c6f281631d1607bc01681bb0f82370a016c471007a00b4273886480a717ac2f4841f08360cb42b7402b8056085c177402b805615042a3807529e2014a03ac6812a65014e015805308960bca015c541007e46741d08085078a0ec41e3805305e601d401d802b00023a5474586331baa39ec6fe80fd0cd630d406481631aa201f424140758cfa0bcc131800f0bd617a40908497065a106a015c67d04c600ac2a0803f233a08ec74586331baa39ec6fe80fd08e22dbc59780a502c601d403e818480a717642a0803f233a179c28681f8807f014c01f8683078e54ca029c541007e4bf404580530d0655541d8823f022a1ae4110408b807e111c01f80530a824bf404585430e21022e2a092fd0bce176431e82f10a1500fe0f083c503c20f1c045803f039a16142bd891905e213440a895fa8117078404580851ce5022e01f81e1010a18cc0fa823f0a8e16142bd84cd099611d404541f583c2021411f85410b0a15ec56084cd1d1a27540978de48117022c06b403f8b0a15ec26681e103ea159c042803e83f33a4c2a081f90c66360a0fac1e1039a02142a081f51b063a4c0fccdd509de3a2a0fac1e1010a18ca0f0c1e10af6161426641e18b0a15ecaab84ca839b179c2c285d90af6141428384cd099611d417f41c78d8210e20e2d0e904f2441a0e1c21d1ffe06920d3c67d009e098a076c47f090a03b415d41a582fe33920cbc1152bf505fe0008b4c82b7195c0bf40f5824603d2092c04b0249053601984b28223090c088413f8c8a10aa092c3a1054d036e01481230f0a045406d920325da15e495185db0d7204942ff846328a60cfc8b141258f0a15e435c81270002149409281d72b6e133c599800725fa0bb2092c001170610f456840dba54600045b88115024e1e142bc8001170616e4014852f0246000408a847d024a17fc95680db256a08ac56885db0df601e45a484410c96085428f859112ca09347954125800200a42ce847d166601ec25c95e310e5036e2dc80290002045495692b52b1a176c2fc844301b616444b28b3300f6075c79540db8246000428f86fb28ae2d2424a835f227e185488a40af913e220c44c888508fa17f48b48125053100a60008a5b002a04540ad85b91352571430f92a3015e1bec1bb85f500022de44b48ad10bf22df45c184d9088614ec0148b5b01b61bd435c88df11d21b0446a8401087205fc3b88839071a045a06dc00117062de41b09095027902beae2815b0b7226a49518001022a04fc56885f917062d240d2814d16b64b9c057899f0fee27145a691e904e6036c59988cf0ca23ad45b8414d935204fc01185b90c3e1e1400a8469277104fe3c289a9027e571408a8197034e00045bc8ad116fa04f45a480f90299069e0cb8785135204fcae285b90c3e177c2ee92a3000204540d38ad116fa2e0c5a480af01f215dc1ab8b5b0fee1fe48f4921d0a220c9c5a6829f0405069e35c835908761c1c34b89410949065e4d485f8831352c497e930f0926190c167415b8f0a15e20a6c3032a2103fe1fb837501fd045e2ee89cc822b045408b814d1569045608a811702b646940c48b6b1a2e06ec9ad862e8313181408b925b17c5045608b815b022a18148d28189032e496c5f2419796da06ec29e862e8313045c0a68115156d05e61448efe82db4a8c8ce415f82460b7400081e0829b05348d281c707d5056e9978115234a16fc57b414d82461f5209ecb710002355a08bc629022b1be408a813d022e000430292030dee2dc42ff8b490a5203dc1af872b03522d5208ac1170002045452d413d822e457c2dd82c2822f457c2dd91a5022e2bd408b8115234a2acc08b91a516d2045c3029203234a04f46aa86f71ac614a49518d67064a04548af858127220054212809708f61be41be8cb50f1e03dc10a8fb6827b045c08a915f0b76181490186f7234a00546aa8d6300f214a45b480c31f0a0eb478e4117827a045c30292030dee1be4219413d822a2ad208bd15f0b762bda08ac11516d618148af85bb24b64a8c08a91a508260af208ad1a50382181492d915f0b761784000859924061bdc5688b710bfe069400086f916922d54a87874d0b95043e0aa809c80cb133c2658065268103ce6ae852f1aad02ee03580bb255a08941f140bb80d64a8c01180152b1a066c3a1944b19ca0bac805406b8faa008c03592a31ad101ae03580bb00461bec37b85f91ade2dac6b88d5d156a32dc23180c501e6115c6ab84690a5e3ef49fd8f8c80d7043c05d806b00461bec37b85f916d635c46ae8ab5196e077cae187f710ee04546ab84bd187104560eb9452821f1cbc05dc023045601ac37d80bb012e49f4083c5db29dd02ee115840d0166515ca439453092a02da044c57f24f901ae38686fb002a01ac04480bb28ae1c241a740bb8176) (ReplayFast.packedGroup 6 0x278c1bf86b90b82489c1ff95e10ab60054068828303fa1bec15c81eb01ba017435440d18ab600544f386d500fe08340c18ff91fce0a147ed4091842e000c10585c10ab6021400a91ab0f7e0bbc06883ff2bc2279c36a922702fa00d41ac850903660244aab84c50aca01fc10681831ff23b3c1458fe68367170404282b105020064b03417d841603441ff95e1002a085c17791ab13ce000c04287bf036503462e082170006034404880850f7e46ac00a84c50aca142430440d1810a0e142e083e9002a037436a9227042e000c105855b02fa01fc0c180910cee555435c83bf10164c4c1d986ed01a21aa4af28d6481a313740684091842e0bbc04841d99ae211545f141cd80ea279a0ddc55b030611f40f3936c814b0254052417f82fe406a0d9c085002a1c4428486b92aae1aa4aa4880a8363578410580130035064e0c98f25096a45020c9c4b106a906168089029074a40ca090c1211c1105fe7e683a920c9056e00a8587010d045e1a3815b0ac20a3408b41799c1a389470482711ba1056e1338293050a056a0bbd06d0402407a0b4cedf1dae0e9477340e988aa03a20b3c1d1094d056e7f590c1074e4362090ce2b074a385208bd0b31fbe0e9c84e410184b24c4207ec1931df23c5c1d48ec881cf15140808ab4814b2d441358b3e812b000408082cc8127005400081010f9e5734590403d8a4a00f2033c0672651022e61b80011661020e002827680fb031430085c726da11f41b14075824203f201ec601018a10d41ed817310fa122201dc71f0e2100760258514800b1be403e8083000a08944068116800b0fac00e80050cee1a04041807d0b724ad43b885df067616540ad4025808a027404a85b70725001600e8377004a001404e88e907d5001600e80250cf61c3c041811506ea0ddc03e95fb007a133c00293f50646022c1f592b500ea00ec052882501ce0ccc26f822d089d022e08a8377021a00040454005803a009433d870f099e020c1bb8115007a0cac152810d012600040024025810604541ba83772bf600920adc64907c614fc12e83fc822f06c410c8339253501f603e8082819b130c6b8407d8676007401e837706ea01f433e81970662025c9dc80cc80fb0dd41bb81970e16009601e8024803b0cc404183750e1600f403e830b04c20ec400e958d0b76187c08b86f9019b1194066407d80fa0454041401d803a0faa090c12121a60a1c7944121852a05e200ec083007a0ddc1ba8115002616e400e80010042036c0938a5d0df6031c90a8b7e81870004009815a803b030c009811506ee0dd400e8c2314ee30c406383e115b206a49518c350792043200ec03d0b720454090824706ee0dd40b3870f087203c4363802127ea0c8c14a82890df6007415580e70b163d920b3c03d0b720dd40b38331283d059e08a802106e90486061803d06ee0dd4041812107c216e408a816902ee480c35c90a30c0600849a68167003905de16e809d1ddd05a608a84470a1e123413184b7009e544c16e8ecb1e363ab41e380a5022a2dd479141218106030c01e837706ea000406d8013022a57ec52e8b7b018e3d6c223848d07c2544c0af8eac821b058c59340fd824242aa061c03d06ea069413080fd0df2030c124801b007a0ddc1ba81152bf604340b38a4f16c2031c7ad416785563d6a086c37506ee0454afd861b0df200f4000810d1eb6036c24c40c3807a006c06181638002056e06d8b3481870dd41bb81152bf600f453b8b2701863e12090d07b051e3bc207ec37504c203f41f181a5007a0ddc1ba86fb0036045495692a32bf6074400e82ab2a5e3d6c1248c3481fb06941ba8261007a0ddc07e80010036036c08a80132bf62dec59a80c7140d03f61bb80fd021b000437c8a5d0052295a07ec03d053503d608a801a819b0fb49f740a580020aac16e8eac81271624045c16714ed020e01e801a80fb0ddcafd837480eb11649dc407180e230da002c09d05ba0012032c5330a56202c76d8d64807f0994354403d842e0dd201ac035156e000452e403b93da0a541448efc804b0cc41854021a4fa054cafd40138042004c032958f07c5004e012803f240617d43bd8723004a00f401081a50026155c56080652b1a00ec40793e90352292a032c02500421be42308804804b00f437c8013022a1bdc3aa85b9002a573403a80830a8a047403e80250ef61ae431391c900c900965608965089e3ed4012847d0002294a01ec385021a00f2041c01500421be4ae686f700ea0474009854500fa3e4c04181a51582060c5278a5506f6292a03ec4d70002135203ac021041d014e801900509d63cfa010c5b9002a0084122824300a6045c30f40538042014c01f809280a7004c4d488fd00022422010c6f900421ccc39c89a48043250c3aa86f10dd60f4c0ad8020807f1d544d494e1256900861e191fc802700840008755002616e408a803d12ca1bdc00a8b710bfe2de484a8b828043004c08a86f70eaa008401f86f903b217e40798b6b1aca357465b81df19d500fe0108013007a1bdc1f085f91ad22dac6b2813d15ee05ec0f84021802600f408a95cd2b1e2bdc69c8d6916d604f478a8d5c8027048c08a86f70eaa16e400a877b2406189c2ec85dd24461be463286f10dd6008411595cd0426081401f83e307a6004c12189b30e1606ca01fd2030bba488c37b877b2506))) (q (q (ReplayFast.packedGroup 6 0x16e00190cd005e3c8402e805b00da3e2202dc0032aae44e427580851b06000c48e83c5134e44f2017c003024600bc1458287051e442c853913b138a2464162844700363e2489c913d226a186c275866b083100be001802f00b612b403f9135010e02e489d408780ba021477b407f800612c489c402f800600cc018802f226a429c80486832905016e001805b024602043db885500fe44ec0a6866703ca44d4853865f0f7e0f1c89e40858006021a03fc08500fd021e951801a810b000c35c801b018630ba03fc0030fde006a03ac00320c1019e7dd814920c1019618a836f0f662792030c15520c1017600180f480ab000c00d403580063f1200ac003002a006a00fd5570e21000e04283e300060f9200ac0150106005400281a5002626a49518f3d003317e408d80db1ad232dc5b582a115ed005600c81a5022a16e400a801f0a9200d402a88790a461b1ca8c843905a6501c02e803f04b2580c183405d8032005402a8879022a00d43638439003e148c2a495190cf6004c0e1839d0822046c893836701b6580c4d480cc80ab04541f195c52bf500d600f85490032045400a83d7069238cc291951900a9007e00c8115070a005400f852301e200d433d83b30d8e0f5c7199283040d00d608a801f0a46006400a803507ae0154951951880ab015408a8f03098e00541cd81c280ab04542604035822a007c2918019034a16e400980150d8e10e433c94071e06360c01a82d300aa096402e80c916ca036c5c2405d9eb60ea479f4055822a360c0d280151ffe00fc56080c7060d00fe79e819a806b005409280ad022a03aa00fc019003e3cf41f1401f802a065c43c4019802a076c243825103da112c186960f07c65714041836905ae11340958ac0800f1bac21c4003800e000c10b80348007001c3b58007010a0154a0680191c72085c0018067002a007c1188217000e021402a940d0022518c3af8179000e021402a801f002a08c43b3940d035e236c2e083bd03ba030494082170006553c1ff95e101a6039c0089463066e4be428480dd007d007e00380550b8202141c2805d2a9e503446d83ff073e007c008821700061d9c3b584290e22001428e956080bb0154003822304350156003806500fe085c001805501b2082a02ac55b03ee01542ba806108c21e640d8805c80c301540fb8217002a01d40ad81ad010e03740748d6c80ab07dc02a855b002a018411880750daa20a406e84691a2e024422888ff01a9024606e8be280eb00540fb8055042e08c403f80070ed61d7c04986f71c9a047426b8f351f2e3e841388f9480c307dc2ad801508c21e640d889e700bb018402e81d701a90176003876b0b82021403a805d053901860e9806080ff001c3b582170006019e28c871080cb02143408261079a000c8de800680c31e6423080070ed61704042801500ba0a740e6405d802a3a6c71e80cb1b8d015610b8007006b1dac001809e800f02ac02a800702e607dc01a80610416170402e86b3244e0e141df931311a9017600a80a5012a146c2fc8d17020a32da02ac0ab000e07dc01a80610122082c10b85c1070a156c00a922707d21acc35c86d501ba0efc405931300aa039c118807b024206140e98db50a9901561c283b30dda050400a880b000627144f180bd01be1aa4494805d037601fc06785df11aa11a402a400783ee00d40308091042e17041c2855b0ed2019411981cb03ae03f405580a100ce1a54003827d0bc64c4c35988d4815701842e08385002a0fa44f340a18ab60a2c4e2834680cf158403383a90746430a033cfed074a3f8a032c55b002a114a01ac5c112b200d403281d309a501960488061010a02843ab875500ca156c00a8453010a02843aa83b4806b02140508755002a279c04880610eae019401a855b101601ec033836501f9019e04280a10eaa0244030875700ca00d400a89e7101601ec2ad81d103a605a2032c2170006082c00a89e7138a01942c5827d01b253f40da40658ab602140b5811680c3085c001820b0b8202141ff95e100c20284b03806500ce027e4e2871080cf00540608101072e08c2032c08500c202843ab85c12c0e0064140825904160ffcaf0809f0122156c00a806501ba019c94d8d1703b205fa033c2310ad2068c44e8005036d019610b800306b1018610583ff2bc2027c04882170d7201844e2800500ce02ac0eb8064815700d42ad8015253605dc0bf80dd101614cc22e40658d72085c03089c5000a019c10583ff2bc202442e08015072e082caf080350ab60054118817702fe0374032845c80cf02140fe820b07fe578401a809f002a07440e9929b01a603744058d17105201ec1358ed880c31ae410583ff2bc2101c205809f0122085c00185c1010a278c030804d030e50dc27c856301be13fcad680352892074c7108e13026e36da030c2170416101c048800313c61ae42e0922707fe578404288db070a005403091990ff646840c681911ebe175c3a9854d02ce07240e989e7101602ac54483f500cd02ae00a835110520c6c03d815d0069018610b820b080e024400189e301a2139406f80e104160ffcaf08035010a085c20380910006278c1bf86b911b6027c1f7855b002a279c36a880b00fe01ec0c1817d12ce02ac1188df300c105f67618ec51d8e3b4c766824b062622ca068c085042e082c20380910006) (ReplayFast.packedGroup 6 0x4540c780531b06321403d819e80a700bc08a80531ab901b637b811516d6004c01b813d2b8a311c29d806d17c22f6c1ec8ad30c1a127c1dd889907322f0a036d5c5022a01b46ae95c52bca05ec57b406d8dee04546ac95df15e1014e06283db08fa21f48b4403780a6015437b8115006e004c09e8d6f1aba17fc2d4860d093e4a8c6b4898b1a2e1d340368af7044a123c63695c502723d2c3c18ab480db14ec0d492a50775014e5b5803780022d540008037027a01540298ad10dee17fc08a8b790e9a06a403689b914b601e41e0804e80db04f424f860d16f214842d48b8329ae14ec1e888a50ec64c82029c6f70bfe04545bc8225091e571420680ef14b62e0c3f68073015e1f12027c6f9169100de0008037171100fe9d283d4803f05ec03e401b80ca010c25880a0802b017400a801f000a006c38480c28037005400f80050036015435c92a3007e184c0278001034a014c17595c5176207a402cce510059014e04a807f010e0a142a68058807f073c01f9144809f000435c80bd034a30bc618804f25461d1c61a404f8c02000404580710a5a168c184861d03be4f5a00dc03700361f2401b810c80372dac00a804f0036049a027c6b916e1006e00a8b6b0d72006c0f4816f005d006e01b8123020a00dc06e4015802a0154107806d086e0e1421185b90ee254cc00286fb0c26007c01b83e325465464326886701a6563400d401f80aa013c002801f009e0054002805301020344388401b822a0c240b1801a8103013c00a838505661004359806c80a716e40278015000a01a441c82e51186014a036c0050e2101a606780d10ee1013e00a8437010a132402a801505fe00140278f3d00a70354017404fa8ea013c02a8015064a4bf4a8982ff000a00dc0d280d500da0414175806900a60c5c04041058052046a036c05b014a01b403082eb09d6049a01bc01300a9005e01b80168007000c104410180060a9207fc00304d903f600181c480a7000c02940fb8006070a07cc003031103d600180fe81e3000c21840e9800613ea073c003075d038e00182d881c3000c1c040df80060ba206cc003069d0356001835a81a7000c11e40d1800613c2067c00309d103360018a048197000c16940c780060b2a061c00310f1030600193f6817f000c40140b980060f5a058c003242102ae00183b6814f000c7c140a580063c6a051c00321cd02860019104812b000c7ec409380060c2a048c0030691021e0018dfc8103000c801407f80063fd203ac003200101b60018eca80d3000c802406780061072032c003220d018e0018f8480c3000c756405b80063c7202cc0031fc9015e0018f728087000c786403980063c1a01bc00302163e1201ac153006900ce13780be805f06ac55a402d8006010a012c4cf0279006e53b8269164d005e00d8017005a06aa00dc017005a2ad200bc00300aa005c8859139026a3e240978fbb026e3c8408a940a802f000c0198f210e1a44ec00180391f76017c02b90cd0d1a009419e802f002e3e2401690610c2a02c48968059214e0c2c01b8663255226c44048855000600b4353801b095a07cc04e405980060b6c876831d05e9009600180171f12015c866802d00b2429c386805d2272006c042813325fa3c8483081d7004900e6001801700723e22019c003002e3e240999138802f1c3400180171e4200b401990a700ea15c48768057219a44ec02d805d2bf5016e001828f079e1ffc8e188cd0afa038c7dd401780ea000c00d8041005a25140eb824d002e46e4901405980060a24386913a80af000c3498f210d3244e409683351f7500e609491388067020c1784031ab1a0272017c02d010500263398008805b000c017802d006205948854031800600e47908031226a00b40198471005e0904091835300ae3eec0ac805900b6513c187834b068644b4876834908da08ec053846f06da035c41981610f3d016e0018f2100b244d489c84b1006644ec267829704f62794187834b06861be43d8912d21da31143e180a700ca110c07d405783fe00ba016c003005e01a47dd8057001a00e47908031226a00cc02e8123227212c4016910b02b2057400d8711010a571430d822727e212fc804805b0522429c13a954313d64ff4896913d076211b42a58417224234da02dc08106121edc3da8897106a14d407c836a805b000c4e280391e4200c489a9139096200bc0348fbb00ae11c402e812300360214ae2861b27e212fc8048f8909d6028c6c185370832224c448863102ea00b2018c00300723c84017805d0246016c030913b00c600144e28389028e429c7dd913900620a543318059096a02043db88550d4e1a1c25f827e80c71c44030c05d00b6013433a8085119d016e001802f00b607fc7dd405b800600e401780ef02b22714223821f061500e60178693000600bc031827b068601b4165402f800643340178f2100da000c02e90cd005e3c8401c913527fe016c89d910b051a1a340918879088e1794033405b80060174866802f1e4200e489a800302aa006c04285f08073000c866802f1e42016c0308003227600bc790805d22160a3403f8fbb028605247c482cb021244e401c84eb000230c203fc003051a19843468239102a215435384af2271016e00190cd005e3c8402e812300b6429c386910b069221e414281431f76144c18c871b046d)) (q (ReplayFast.packedGroup 6 0x3c41fc401b81fa006c01584b100c20b2401c402b814e0b240514021804602e433e81c7004a008c05c84fd00aa00840b64023803211340ac4021a406015200cc02f00320084032813300ad008609b813100c50066021805b026a0182008c19f004a040402a81150c9d003e94b8d5d16d62f8c60d80030bfd002606f80d8800700640018009001e00bc00889c50102030a008c00f005e006400180090022045428980c309760554044401181220544049400f801e04f409180090006006408a8021012601acac68010804316dc25193c90231004609180090006006408a9571273a030c38680190006045400492a3001e04f42db84a309964d3433f8030801f12b409180090006006408a800f03d2024cac6806a801f12b4091809c801300ac09e92a30022008c0018019022a00242bf85990b7216ec01982bd018602f4010802f240217e45b58d5d15ee262c0ef88d8801300ac95180110df6008c0018019022a002425480350ae21c3400789c5005e067c13d80f305d9003e09e80e7019a038c00784b5095e1254052403580221bec00c800301861bb405f80ad001214742c9802b027a1bcc95180230486045430f85dd0bbe17d401a802f017601ac8a289fd258e067407d83d3004100d600c80110df6000c061846b0dda02fc05e84a90b26008c121920101ae57141f1808d071e10bc0b881730bf22dac12b8af68013000c00c80330186002430f927d0bb64c02004c019000600cc061811500221bec37b86f303aa12ec15a914500d602ec37686130c3e49f438885d90bb6147c02382150b2e02c4127800900920442019c033002212ec01592a3004604544e280b68067004425d86fb0dee1bcc0ea82b500564a8c0118003022a4c6c02880f901f600bc035958d02be03cc037402ba546000c00c8115094616dca5089750cd201340614021857a00765b58d5d003e2bda008d2a300060064049811500224c3c02684a3055d0046a5080030032024c0488115002202dc01a89c480231bdc0384003822a007430192fd005604f40198003005e067caa48b79000202da001d5c5003a176c9d29201006600ac01086f30bba176411f80190c26000c06387110076056433b81110dda14742dc83ab027e165caaa80110371000e019802b027a045400e860325fa1c340014033803a176c01f851f095200ca01fc05f00670114015809b2b8a0262015c021022a007430192fd0bb6006425185b725825284265805f008a1c34aab927d018e0b540c0818b06f1008608a801d0c064bf42ed80212582502ca5040218df600ac0108145028e4ab400c803a804300ac00e811527fa176c28f857f006600844e24033803a176cae2851f0b2615fc376920102461bcc30185df0bba176400c86f70c261c440208467006600fc0d282fb020a0bac03a403f847e19dc01f83b2805704549fe804b2bf6039417880a9005500fe09f8690805700742ed851f0b22164c2bf86ed0de617742ec823f00321c4433b83b3005604fc034402b8cee184c348401d822a00ac03d801d00964f1a00ec07b0056006404b8113003a031c31292032b1a019a00ec115005602d437986ed00f600743098181007e02ea03dc01d00fe006404f403f847e0ab417183d507bd00760158115003a040c01f804b01d500fe00e802b00fe006401f814b088e514c001813c803b00640158115003a020c01fc44d018d00ae03f80190e22021c95a802b138a025c3e983ea8057020c37b8087000a01ec08a9203233e04f4015807f0c26480401f8045000500fe11f826304be190c24d82030bde00fa03dc5ed00f5021e03f8115010e480c09e919f01160bc40cb81510005022e08a80872406467c09e802b000a01fc00c86f70c26022c07680ff0c4a020c900815508ce00cc0c9408b822a021c901919f00fe271409e861f0b760274001408780fe0064388407fa40619dc95a86f30d7501ee959851e80cf043c017813d0dee04540cf95491b16036c6ae40198e120062016c02d033d006608a801928a604f495194b10005011e2c1821124f9007e297801e808311a40334019803201ec0208115086e065c0a7927d01d615fc9394019822a0064023843725464d3403f809c808f011c08a81c6808f19e433e80468033006433e8679086e011e38580b90182032c25d876312b2070200cc6f700321b04023807180e215e2023c6f32402571437d823f07664a8c03986f7008e4ad42ee813f0991006695181152402571437d80730dee021c0aa86f301c202e436080230872011c21185b90ee20f4c00c81a4810f4804ae286fb25461bdc956870b0172008c023c2bd008e17e408d845716d606fc57b407b80f602060a1814f24fa041c312407b80f601fe0eb872e80f74a8c08a934d2bad011e65b80db19a900c695181150e22011c342934d0062024c0a881e8806301ec018806a80f700144e295c50e921122023d2a3022a4ae402392ed137e459a024c6410c861c1c951811500921a140268495094616dc8b3940b12e9012632086430e0e4a8c08a870d0d661ad4048819f015a01ec07d8049228a57149f8827f013600b203dc0ad2546045403f807b07d657149ce407f822a01248a295c5033101ee1f595c513fa01aa012c003004901c606d8013023501b6114805480a7186c02a4037a5461bdc5b58037027a01b45f185ff005e) (q (ReplayFast.packedGroup 5 0x16e43018c870e76480c0ca8779004e5394004400f800204546ae89a9005e149406280f728da221c447887f0fa2573c23d800f027a262c30186232bde2bda007c13b2a2500362fc80550016000408a8d5d000617fc0068c1b005d003600585f900020154007811b2b8a4a8c57b8d6926b6345a003c00f0236002c00083850382014c6b58003022a17fc6ae800d000e571457b92a31ad205ec00985f926c24944af28d39034a04f40089203017a03242ef84e1002e1bd441c80f5072202aa00bc00d001600040298d6b001e000c2ff92a31ad2046cae28af702f6004c2fc808f196d004e9518d69022a357471195e502790036017800d001600040298d6b001e04546ae80c5000617fc0e0811b0bf2077c1ed8c85007a1f9c43e80731ad2574cae7853b0b3e2bdc23d898b0b76133468b849d023d0036005800100a635ac08a8d5d000617fc0178525018a13641ee800d0bba180c6b4801b027a4bb41128af7003a13d436980130fd62224ae9946d03c632dc69c800501d257ec00b401382f6004c017401d801600046b4817b1102004e8f480128037002c00080531ad604546ae80030bfe006629280c505f20074245807c801b002c00080531ad604546ae80030bfe00bc311920315ee04f400f800d1ad1004e0d0819e801b16bc03c8525001a2224985400f80aa002c000800f006d004600585f900022bdc95188d31ad1003e007802f001600041c28007022a571471192831aba2bdc2fc8d6911a61adc064842f09c20fea007c00b00020044007800b000200da008d58d0021002e5b5801b0032014c5c380130006045497681c10bfe2de409e840d00162e0a00cc021005e01b400c402196d6008408d80230246036c11840238032089402a402196aa013c00c8053170e08a41128013005e17e40e092bd0fee47b490f819e803301540108019022a2de400185ff002607045aa802316922b44113802f078201dc0cf402380aa1be4010c07116d5006e08d80db00a90066115822f02462dac014811b0023004c1f5400da3d21d0496f81bc800f01544e287ef255a0554003800d0e1a0092006c007010601549518007001a01740088019033e08a42238093000a006c0808ef70d720faa00dc4450642233a00cc447012601740ab840d01664bb407c4011809a054c976840d09290036003800500ba1c3c0088085296253d400680550b6e46b413f4007800e006400d80851c65006e003802508de001c02a8025022a12fc02c819e8033001c00c8091055200b200cc007088e11bc0124007800e008c063400780ba008401180b90cfa0064291805525465714327801b027a1ae439f81a7000e) (ReplayFast.packedGroup 2 0x7001600041c280550b72000c2ff800d1352003c65b8005002a00246b48011027a4bb435c82250e22345c57b924f11d21bbc39185508023002c000800700aa00344d480030bfe003c65b8005002a00246b481151aba00640174009822a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32178 : (runProg 6 (evenMask 217) (s32178,get4 s32178 0) p32178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h78 h84 h91 h92 h96 h104 h119 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R Z7257 u30 30),(R u1 Z3 1)⟩,⟨Z724,Z4602,Z724,Z724⟩,⟨Z1494,(R (R Z5312 u62 62) u126 126),Z1494,Z1494⟩,⟨(R u45 Z2338 45),Z6204,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z164,Z3674,Z7409,Z164⟩,⟨(R (R Z986 u84 84) u91 91),(R Z4796 u84 84),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1755,(R (R Z5479 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R Z6510 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z329,Z3984,Z7641,Z329⟩,⟨Z1141,(R (R Z5034 u62 62) u126 126),Z1141,Z1141⟩,⟨Z1988,(R (R Z5653 u91 91) u96 96),Z1988,Z1988⟩,⟨(R u119 Z2830 119),(R Z6800 u104 104),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z477,Z4234,Z477,Z477⟩,⟨Z1260,(R Z5180 u78 78),Z1260,Z1260⟩,⟨(R u107 Z2229 107),(R (R Z5821 u62 62) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3151 109),(R Z7001 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3522,(R Z7302 u16 16),(R u65 Z29 65)⟩,⟨Z776,Z4690,Z776,Z776⟩,⟨Z1518,(R (R Z5352 u84 84) u91 91),Z1518,Z1518⟩,⟨(R Z2483 u104 104),(R (R Z6270 u16 16) u104 104),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z194,Z3713,(R Z7454 u30 30),Z194⟩,⟨Z1044,(R Z4844 u91 91),Z1044,Z1044⟩,⟨Z1807,(R Z5529 u91 91),Z1807,Z1807⟩,⟨Z2648,Z6622,Z2648,Z2648⟩⟩,⟨⟨Z352,Z4062,(R Z7701 u30 30),Z352⟩,⟨Z1162,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1162,Z1162⟩,⟨Z2050,(R Z5687 u91 91),Z2050,Z2050⟩,⟨Z2942,(R Z6852 u30 30),Z2942,Z2942⟩⟩,⟨⟨(R Z511 u78 78),Z4338,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1307,Z5222,Z1307,Z1307⟩,⟨(R u43 Z2246 43),(R (R Z5862 u62 62) u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3322,(R Z7063 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,(R Z7330 u16 16),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4745,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1581,(R Z5385 u84 84),Z1581,Z1581⟩,⟨(R u113 Z2506 113),(R Z6328 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z258,Z3764,Z7517,Z258⟩,⟨Z1093,(R (R Z4892 u62 62) u126 126),Z1093,Z1093⟩,⟨Z1867,(R (R Z5564 u62 62) u126 126),Z1867,Z1867⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z6748 u16 16),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R Z379 u16 16),Z4104,Z7798,(R Z379 u16 16)⟩,⟨Z1186,(R Z5106 u78 78),Z1186,Z1186⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5736 u62 62) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2994 u126 126),Z6910,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4420,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1345 92),(R Z5247 u91 91),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2278 107),Z5984,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3380,(R Z7173 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R (R Z7366 u16 16) u30 30),(R u65 Z116 65)⟩,⟨(R Z931 u84 84),Z4770,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1619 u91 91) u96 96),Z5423,(R (R Z1619 u91 91) u96 96),(R (R Z1619 u91 91) u96 96)⟩,⟨(R u49 Z2525 49),Z6402,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z292,Z3848,(R Z7582 u104 104),Z292⟩,⟨Z1125,(R (R Z4977 u62 62) u126 126),Z1125,Z1125⟩,⟨(R u109 Z1931 109),(R Z5609 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2764 120),(R (R Z6770 u16 16) u30 30),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z406,(R Z4156 u78 78),Z406,Z406⟩,⟨Z1212,(R (R Z5149 u78 78) u96 96),Z1212,Z1212⟩,⟨Z2203,(R Z5769 u96 96),Z2203,Z2203⟩,⟨(R u64 Z3053 64),(R Z6940 u104 104),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4516 u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u92 Z1455 92),(R Z5274 u96 96),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u109 Z2319 109),Z6118,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3436,Z7203,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R Z7261 u30 30),(R u1 Z12 1)⟩,⟨(R Z749 u16 16),Z4624,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1498,(R Z5333 u84 84),Z1498,Z1498⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6236 u16 16),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z172,Z3683,(R Z7417 u104 104),Z172⟩,⟨Z993,(R (R Z4811 u62 62) u126 126),Z993,Z993⟩,⟨Z1771,(R (R Z5497 u62 62) u126 126),Z1771,Z1771⟩,⟨(R u49 Z2577 49),(R Z6572 u30 30),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z334,(R Z4010 u96 96),(R Z7655 u30 30),Z334⟩,⟨Z1145,(R (R Z5049 u62 62) u126 126),Z1145,Z1145⟩,⟨(R Z1992 u104 104),(R (R (R Z5661 u62 62) u91 91) u126 126),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u120 (R u119 Z2867 119) 120),Z6810,(R u120 (R u119 Z2867 119) 120),(R u120 (R u119 Z2867 119) 120)⟩⟩,⟨⟨Z485,(R Z4259 u84 84),Z485,Z485⟩,⟨Z1276,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1276,Z1276⟩,⟨(R u107 Z2234 107),(R (R Z5835 u62 62) u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u119 Z3248 119),(R Z7005 u30 30),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R Z7309 u16 16),(R u65 Z34 65)⟩,⟨Z821,(R (R Z4701 u62 62) u126 126),Z821,Z821⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R (R Z5361 u62 62) u84 84) u91 91) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2490 49),(R Z6286 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3721,(R Z7459 u30 30),(R u65 Z221 65)⟩,⟨Z1064,(R (R Z4857 u62 62) u126 126),Z1064,Z1064⟩,⟨(R u107 Z1828 107),Z5539,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2653 u56 56),(R Z6715 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z357,(R Z4076 u91 91),(R (R Z7770 u30 30) u104 104),Z357⟩,⟨(R Z1173 u55 55),(R (R Z5079 u78 78) u84 84),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2056,(R (R (R Z5696 u62 62) u91 91) u126 126),Z2056,Z2056⟩,⟨(R Z2968 u62 62),Z6858,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4362 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1327,Z5229,Z1327,Z1327⟩,⟨(R u43 Z2250 43),(R (R Z5872 u62 62) u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3327,(R Z7089 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,(R Z7336 u16 16),(R u65 Z66 65)⟩,⟨Z894,(R Z4754 u78 78),Z894,Z894⟩,⟨Z1585,(R Z5392 u84 84),Z1585,Z1585⟩,⟨(R u113 Z2510 113),Z6342,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z267,Z3794,(R (R Z7533 u30 30) u104 104),Z267⟩,⟨Z1098,(R (R Z4903 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1879,(R (R Z5575 u62 62) u126 126),Z1879,Z1879⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6753,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z384,(R Z4122 u78 78),Z384,Z384⟩,⟨(R u119 Z1190 119),(R (R (R Z5113 u62 62) u78 78) u126 126),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2155,(R (R Z5750 u62 62) u126 126),Z2155,Z2155⟩,⟨Z2999,(R Z6919 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u92 Z594 92),(R Z4472 u91 91),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1349 92),(R Z5255 u91 91),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2305 45),(R Z6006 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3393,(R Z7177 u16 16),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R (R Z7383 u16 16) u104 104),(R u65 Z126 65)⟩,⟨Z936,Z4779,Z936,Z936⟩,⟨(R (R Z1623 u91 91) u96 96),Z5435,(R (R Z1623 u91 91) u96 96),(R (R Z1623 u91 91) u96 96)⟩,⟨(R u49 Z2529 49),Z6422,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3866,(R (R Z7599 u30 30) u104 104),(R Z297 u78 78)⟩,⟨Z1129,(R (R (R Z5000 u62 62) u91 91) u126 126),Z1129,Z1129⟩,⟨Z1955,Z5619,Z1955,Z1955⟩,⟨(R Z2785 u126 126),Z6779,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1223 u56 56),(R (R Z5154 u78 78) u96 96),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u43 Z2210 43),(R (R (R Z5777 u62 62) u96 96) u126 126),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u92 Z3087 92),Z6959,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4546 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 (R (R Z1463 u84 84) u91 91) 92),(R (R Z5283 u62 62) u126 126),(R u92 (R (R Z1463 u84 84) u91 91) 92),(R u92 (R (R Z1463 u84 84) u91 91) 92)⟩,⟨(R u109 Z2323 109),Z6142,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,(R Z7209 u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R Z7293 u16 16),(R u65 Z21 65)⟩,⟨Z755,(R (R Z4644 u62 62) u126 126),Z755,Z755⟩,⟨Z1503,(R Z5341 u84 84),Z1503,Z1503⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6246 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z182,Z3690,Z7426,Z182⟩,⟨Z1001,(R (R Z4824 u62 62) u126 126),Z1001,Z1001⟩,⟨Z1776,(R (R Z5506 u62 62) u126 126),Z1776,Z1776⟩,⟨(R u113 Z2603 113),(R Z6584 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z343,Z4032,(R Z7661 u104 104),Z343⟩,⟨Z1149,(R Z5059 u78 78),Z1149,Z1149⟩,⟨(R Z2017 u55 55),(R (R Z5665 u91 91) u96 96),(R Z2017 u55 55),(R Z2017 u55 55)⟩,⟨(R (R u120 (R Z2892 u104 104) 120) u128 128),(R Z6823 u104 104),(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩⟩,⟨⟨Z500,(R Z4294 u84 84),Z500,Z500⟩,⟨Z1287,(R Z5199 u84 84),Z1287,Z1287⟩,⟨(R u107 Z2238 107),Z5844,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3270 64),(R Z7037 u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R Z7315 u16 16),(R u1 Z38 1)⟩,⟨(R (R Z827 u78 78) u96 96),Z4706,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1573,(R (R Z5374 u84 84) u96 96),Z1573,Z1573⟩,⟨(R u49 Z2494 49),Z6298,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3741,(R Z7474 u104 104),(R u65 Z231 65)⟩,⟨Z1070,(R Z4863 u96 96),Z1070,Z1070⟩,⟨Z1850,(R Z5545 u96 96),Z1850,Z1850⟩,⟨Z2662,(R Z6725 u104 104),Z2662,Z2662⟩⟩,⟨⟨Z365,(R Z4083 u96 96),(R (R Z7776 u30 30) u104 104),Z365⟩,⟨(R u119 Z1178 119),(R (R Z5083 u78 78) u84 84),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2064,(R Z5701 u91 91),Z2064,Z2064⟩,⟨Z2975,(R Z6872 u104 104),Z2975,Z2975⟩⟩,⟨⟨(R u107 Z545 107),Z4380,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1335 92),Z5234,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2270 107),Z5958,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3351,(R Z7119 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R (R Z7344 u16 16) u30 30),(R u65 Z70 65)⟩,⟨Z906,(R Z4759 u78 78),Z906,Z906⟩,⟨Z1589,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1589,Z1589⟩,⟨(R u113 Z2515 113),(R Z6368 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z271,Z3813,Z7539,Z271⟩,⟨Z1105,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1105,Z1105⟩,⟨Z1887,Z5580,Z1887,Z1887⟩,⟨(R u113 Z2726 113),(R Z6758 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z391,(R Z4136 u78 78),Z391,Z391⟩,⟨Z1195,(R (R (R Z5128 u78 78) u91 91) u96 96),Z1195,Z1195⟩,⟨Z2178,(R Z5755 u96 96),Z2178,Z2178⟩,⟨(R u43 Z3018 43),(R (R Z6926 u16 16) u104 104),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4486 u91 91),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1353,Z5265,Z1353,Z1353⟩,⟨(R u45 Z2310 45),(R Z6040 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3399,(R Z7184 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3649,(R Z7393 u16 16),Z139⟩,⟨Z957,(R Z4785 u84 84),Z957,Z957⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5446 u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),Z6442,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z307,Z3881,Z7608,Z307⟩,⟨Z1133,(R Z5014 u96 96),Z1133,Z1133⟩,⟨Z1964,Z5633,Z1964,Z1964⟩,⟨(R u120 (R u119 Z2818 119) 120),Z6785,(R u120 (R u119 Z2818 119) 120),(R u120 (R u119 Z2818 119) 120)⟩⟩,⟨⟨Z455,Z4200,Z455,Z455⟩,⟨(R Z1227 u56 56),(R (R (R Z5163 u62 62) u78 78) u126 126),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u43 Z2216 43),(R (R (R Z5788 u62 62) u96 96) u126 126),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3099 u128 128),Z6967,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4566 u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1477,Z5293,Z1477,Z1477⟩,⟨(R u109 Z2327 109),Z6162,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3458,(R Z7221 u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R (R Z7298 u16 16) u30 30),(R u65 Z25 65)⟩,⟨Z772,Z4676,Z772,Z772⟩,⟨Z1514,(R Z5345 u84 84),Z1514,Z1514⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6260 u16 16) u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3707,Z7432,(R Z190 u84 84)⟩,⟨(R Z1010 u28 28),Z4835,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1781,(R (R Z5519 u62 62) u126 126),Z1781,Z1781⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6610,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z348,(R Z4052 u78 78),Z7671,Z348⟩,⟨Z1154,(R Z5065 u78 78),Z1154,Z1154⟩,⟨(R Z2022 u55 55),(R (R Z5671 u91 91) u96 96),(R Z2022 u55 55),(R Z2022 u55 55)⟩,⟨(R u113 Z2928 113),(R Z6848 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4318,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1302 u91 91),(R Z5203 u84 84),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2242,Z5854,Z2242,Z2242⟩,⟨Z3317,(R Z7055 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3555,(R (R Z7323 u16 16) u30 30),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4730 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1577,(R (R (R (R Z5380 u62 62) u84 84) u96 96) u126 126),Z1577,Z1577⟩,⟨(R u49 Z2499 49),(R Z6316 u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,Z7504,(R u65 Z239 65)⟩,⟨Z1082,Z4870,Z1082,Z1082⟩,⟨Z1859,(R Z5550 u96 96),Z1859,Z1859⟩,⟨(R u120 Z2671 120),(R Z6739 u30 30),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4092,(R (R Z7783 u30 30) u104 104),(R Z374 u16 16)⟩,⟨Z1182,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1182,Z1182⟩,⟨Z2102,(R (R (R Z5715 u62 62) u96 96) u126 126),Z2102,Z2102⟩,⟨Z2987,(R Z6892 u30 30),Z2987,Z2987⟩⟩,⟨⟨(R Z559 u91 91),Z4392,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1340,Z5240,Z1340,Z1340⟩,⟨(R u107 Z2274 107),Z5970,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3372,(R Z7140 u30 30),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R (R Z7362 u16 16) u30 30),(R u1 Z89 1)⟩,⟨Z927,(R Z4765 u78 78),Z927,Z927⟩,⟨Z1612,(R Z5411 u84 84),Z1612,Z1612⟩,⟨(R u113 Z2521 113),Z6382,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z277,Z3830,Z7559,Z277⟩,⟨Z1114,(R (R Z4942 u84 84) u96 96),Z1114,Z1114⟩,⟨(R u45 Z1892 45),(R Z5591 u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2757 u56 56),(R Z6765 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z402 u104 104),(R Z4148 u78 78),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1204,(R (R Z5138 u78 78) u96 96),Z1204,Z1204⟩,⟨Z2199,(R Z5761 u96 96),Z2199,Z2199⟩,⟨(R u107 Z3037 107),Z6934,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u92 Z610 92),(R Z4496 u91 91),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1381 u28 28),(R Z5269 u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2314 109),Z6072,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3418,(R Z7193 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z159,Z3656,(R Z7402 u30 30),Z159⟩,⟨Z962,(R Z4791 u84 84),Z962,Z962⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5462 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),Z6476,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z320,Z3886,Z7635,Z320⟩,⟨Z1137,Z5023,Z1137,Z1137⟩,⟨Z1976,Z5642,Z1976,Z1976⟩,⟨(R u120 (R u119 Z2822 119) 120),Z6791,(R u120 (R u119 Z2822 119) 120),(R u120 (R u119 Z2822 119) 120)⟩⟩,⟨⟨Z471,(R Z4214 u96 96),Z471,Z471⟩,⟨(R u120 Z1243 120),(R (R (R Z5170 u62 62) u78 78) u126 126),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u43 Z2225 43),(R (R Z5809 u62 62) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3143 109),Z6977,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z4584 u62 62) u96 96) u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1488 u30 30),Z5302,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2331 45),Z6182,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3464,Z7231,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R Z7258 u30 30),(R u1 Z4 1)⟩,⟨(R Z746 u16 16),(R (R Z4614 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1495,(R (R (R Z5325 u62 62) u84 84) u126 126),Z1495,Z1495⟩,⟨(R u109 Z2356 109),(R Z6212 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z165,Z3675,Z7411,Z165⟩,⟨(R Z988 u91 91),(R (R (R Z4797 u62 62) u84 84) u126 126),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1756,Z5482,Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z6518,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z330,(R Z3986 u84 84),(R Z7652 u30 30),Z330⟩,⟨Z1142,(R (R Z5040 u62 62) u126 126),Z1142,Z1142⟩,⟨Z1989,(R Z5657 u91 91),Z1989,Z1989⟩,⟨(R u119 Z2831 119),Z6801,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z478,Z4236,Z478,Z478⟩,⟨Z1266,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1266,Z1266⟩,⟨(R u107 Z2230 107),(R (R Z5826 u62 62) u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3153 u126 126),(R Z7002 u30 30),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,(R Z7305 u16 16),(R u65 Z30 65)⟩,⟨Z808,Z4692,Z808,Z808⟩,⟨Z1550,(R (R (R Z5353 u84 84) u91 91) u96 96),Z1550,Z1550⟩,⟨(R Z2484 u128 128),(R (R Z6272 u16 16) u104 104),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3715,(R (R Z7455 u30 30) u104 104),(R u1 Z195 1)⟩,⟨Z1045,(R Z4846 u91 91),Z1045,Z1045⟩,⟨(R u107 Z1815 107),(R (R (R Z5530 u62 62) u91 91) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2649 u56 56),Z6624,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z353,Z4064,(R Z7703 u30 30),Z353⟩,⟨Z1165,(R Z5072 u78 78),Z1165,Z1165⟩,⟨Z2051,(R Z5688 u91 91),Z2051,Z2051⟩,⟨Z2946,(R Z6854 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z512,Z4339,Z512,Z512⟩,⟨Z1315,(R Z5223 u91 91),Z1315,Z1315⟩,⟨(R u43 Z2247 43),(R (R Z5866 u62 62) u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3324,(R Z7066 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,(R Z7332 u16 16),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4749 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1582,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1582,Z1582⟩,⟨(R u113 Z2507 113),Z6330,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z261,Z3765,Z7520,Z261⟩,⟨Z1094,Z4895,Z1094,Z1094⟩,⟨Z1873,Z5567,Z1873,Z1873⟩,⟨(R u113 Z2712 113),Z6749,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z380,(R (R Z4114 u62 62) u126 126),(R Z7821 u104 104),Z380⟩,⟨(R u119 Z1187 119),(R Z5107 u78 78),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5741 u62 62) u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2995 u126 126),(R Z6911 u104 104),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4460,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1346 92),(R (R Z5248 u91 91) u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 Z2299 45),(R Z5994 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3382,(R Z7174 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R (R Z7368 u16 16) u30 30),(R u65 Z117 65)⟩,⟨(R Z932 u84 84),Z4771,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1620 u91 91) u96 96),Z5426,(R (R Z1620 u91 91) u96 96),(R (R Z1620 u91 91) u96 96)⟩,⟨(R u49 Z2526 49),Z6406,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3854,Z7583,(R Z294 u78 78)⟩,⟨Z1126,(R Z4981 u96 96),Z1126,Z1126⟩,⟨Z1939,(R Z5610 u96 96),Z1939,Z1939⟩,⟨(R u120 Z2772 120),(R (R Z6773 u16 16) u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4160 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1215,(R (R Z5150 u78 78) u96 96),Z1215,Z1215⟩,⟨Z2204,(R Z5771 u96 96),Z2204,Z2204⟩,⟨(R u64 Z3063 64),Z6942,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4520,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R u92 (R (R Z1460 u84 84) u91 91) 92) u96 96),(R (R (R Z5275 u62 62) u96 96) u126 126),(R (R u92 (R (R Z1460 u84 84) u91 91) 92) u96 96),(R (R u92 (R (R Z1460 u84 84) u91 91) 92) u96 96)⟩,⟨(R u109 Z2320 109),Z6126,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3437,Z7204,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z7263 u30 30),(R u1 Z18 1)⟩,⟨Z750,Z4626,Z750,Z750⟩,⟨Z1499,(R Z5335 u84 84),Z1499,Z1499⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6238 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z174,Z3684,Z7419,Z174⟩,⟨Z995,(R Z4816 u96 96),Z995,Z995⟩,⟨Z1772,Z5498,Z1772,Z1772⟩,⟨(R u49 Z2578 49),(R Z6574 u30 30),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z335,Z4016,(R Z7656 u30 30),Z335⟩,⟨Z1146,(R (R Z5054 u62 62) u126 126),Z1146,Z1146⟩,⟨(R Z1993 u104 104),(R Z5662 u91 91),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u120 (R u119 Z2870 119) 120),(R Z6812 u104 104),(R u120 (R u119 Z2870 119) 120),(R u120 (R u119 Z2870 119) 120)⟩⟩,⟨⟨Z488,(R Z4272 u84 84),Z488,Z488⟩,⟨Z1278,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1278,Z1278⟩,⟨(R u107 Z2235 107),(R (R Z5837 u62 62) u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u119 Z3252 119),(R Z7007 u30 30),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z35,Z3542,(R (R Z7311 u16 16) u30 30),Z35⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z4702 u62 62) u126 126),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5368 u84 84),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u49 Z2491 49),(R Z6288 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3724,Z7463,(R u65 Z225 65)⟩,⟨Z1065,(R Z4859 u96 96),Z1065,Z1065⟩,⟨Z1833,(R (R Z5540 u62 62) u126 126),Z1833,Z1833⟩,⟨(R Z2654 u56 56),Z6719,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z359,Z4080,(R Z7771 u30 30),Z359⟩,⟨Z1175,(R (R Z5080 u78 78) u84 84),Z1175,Z1175⟩,⟨Z2058,(R Z5697 u91 91),Z2058,Z2058⟩,⟨Z2970,(R Z6863 u104 104),Z2970,Z2970⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4364 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1330 u28 28) u30 30),Z5230,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 Z2251 43),Z5895,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3328,(R Z7098 u30 30),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R (R Z7337 u16 16) u104 104),(R u65 Z67 65)⟩,⟨Z898,(R (R Z4756 u78 78) u91 91),Z898,Z898⟩,⟨Z1586,(R (R (R Z5395 u62 62) u84 84) u126 126),Z1586,Z1586⟩,⟨(R u113 Z2511 113),Z6350,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z268,Z3799,(R Z7534 u30 30),Z268⟩,⟨Z1099,(R (R Z4905 u78 78) u84 84),Z1099,Z1099⟩,⟨(R Z1884 u104 104),Z5576,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6755 u30 30),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z385,(R Z4124 u78 78),Z385,Z385⟩,⟨(R u119 Z1192 119),(R Z5114 u78 78),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2175,(R (R Z5752 u62 62) u126 126),Z2175,Z2175⟩,⟨(R u43 Z3005 43),(R Z6920 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u92 Z597 92),(R (R Z4476 u91 91) u96 96),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1350,(R (R (R Z5256 u62 62) u91 91) u126 126),Z1350,Z1350⟩,⟨(R u45 Z2306 45),(R Z6008 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3394,(R (R Z7179 u16 16) u30 30),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R (R Z7384 u16 16) u104 104),(R u65 Z127 65)⟩,⟨Z941,Z4781,Z941,Z941⟩,⟨(R Z1624 u91 91),Z5438,(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨(R u49 Z2530 49),(R Z6426 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3868,(R Z7600 u30 30),(R Z298 u78 78)⟩,⟨Z1130,(R (R Z5010 u62 62) u126 126),Z1130,Z1130⟩,⟨Z1956,Z5626,Z1956,Z1956⟩,⟨(R u120 (R u119 Z2815 119) 120),Z6781,(R u120 (R u119 Z2815 119) 120),(R u120 (R u119 Z2815 119) 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1224 u56 56),(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u43 Z2212 43),(R (R (R Z5781 u62 62) u96 96) u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u92 Z3093 92),(R Z6962 u30 30),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4548 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R u92 (R (R Z1464 u84 84) u91 91) 92) u96 96),Z5289,(R (R u92 (R (R Z1464 u84 84) u91 91) 92) u96 96),(R (R u92 (R (R Z1464 u84 84) u91 91) 92) u96 96)⟩,⟨(R u109 Z2324 109),(R Z6146 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,Z7210,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R Z7294 u16 16),(R u65 Z22 65)⟩,⟨Z756,Z4648,Z756,Z756⟩,⟨Z1506,(R (R Z5342 u84 84) u96 96),Z1506,Z1506⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6248 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z185,Z3691,(R Z7428 u104 104),Z185⟩,⟨Z1002,(R Z4826 u91 91),Z1002,Z1002⟩,⟨Z1778,(R (R Z5508 u62 62) u126 126),Z1778,Z1778⟩,⟨(R u113 Z2604 113),(R Z6586 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z344,(R (R Z4042 u62 62) u126 126),Z7665,Z344⟩,⟨Z1150,(R (R Z5061 u78 78) u91 91),Z1150,Z1150⟩,⟨Z2018,(R (R Z5666 u91 91) u96 96),Z2018,Z2018⟩,⟨Z2893,Z6824,Z2893,Z2893⟩⟩,⟨⟨Z501,(R Z4296 u84 84),Z501,Z501⟩,⟨Z1290,(R Z5200 u84 84),Z1290,Z1290⟩,⟨(R u107 Z2239 107),(R (R Z5845 u62 62) u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3271 64),(R Z7044 u30 30),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R Z7318 u16 16),(R u1 Z39 1)⟩,⟨(R Z828 u96 96),Z4708,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1574,(R (R Z5375 u84 84) u96 96),Z1574,Z1574⟩,⟨(R u49 Z2495 49),Z6304,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,Z7481,(R u65 Z232 65)⟩,⟨Z1072,(R Z4865 u96 96),Z1072,Z1072⟩,⟨Z1853,(R Z5546 u96 96),Z1853,Z1853⟩,⟨(R u120 Z2665 120),Z6734,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z366,Z4086,(R Z7777 u30 30),Z366⟩,⟨Z1179,(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),Z1179,Z1179⟩,⟨Z2067,(R (R (R Z5705 u62 62) u91 91) u126 126),Z2067,Z2067⟩,⟨Z2976,Z6884,Z2976,Z2976⟩⟩,⟨⟨(R u107 Z547 107),(R Z4382 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1336 92),(R Z5235 u91 91),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2271 107),Z5962,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3353,(R Z7137 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R Z7345 u16 16),(R u65 Z71 65)⟩,⟨Z907,(R Z4760 u78 78),Z907,Z907⟩,⟨Z1590,(R Z5407 u84 84),Z1590,Z1590⟩,⟨(R u113 Z2516 113),Z6370,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z272,Z3816,Z7541,Z272⟩,⟨Z1107,(R Z4927 u96 96),Z1107,Z1107⟩,⟨(R Z1888 u104 104),(R (R Z5584 u62 62) u126 126),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2734,Z6760,Z2734,Z2734⟩⟩,⟨⟨Z393,(R (R Z4142 u78 78) u91 91),Z393,Z393⟩,⟨Z1201,(R (R Z5133 u78 78) u91 91),Z1201,Z1201⟩,⟨Z2180,(R Z5756 u96 96),Z2180,Z2180⟩,⟨(R u107 Z3028 107),(R Z6927 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4490 u91 91),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1358,(R (R Z5266 u62 62) u126 126),Z1358,Z1358⟩,⟨(R u45 Z2311 45),Z6050,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3401,(R Z7186 u16 16),Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z141,Z3652,Z7398,Z141⟩,⟨Z958,(R Z4786 u84 84),Z958,Z958⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5449 u91 91),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6458 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z308,Z3883,Z7613,Z308⟩,⟨Z1134,(R Z5015 u96 96),Z1134,Z1134⟩,⟨Z1965,Z5635,Z1965,Z1965⟩,⟨(R u120 (R u119 Z2819 119) 120),Z6786,(R u120 (R u119 Z2819 119) 120),(R u120 (R u119 Z2819 119) 120)⟩⟩,⟨⟨Z459,(R Z4206 u91 91),Z459,Z459⟩,⟨Z1230,(R Z5165 u78 78),Z1230,Z1230⟩,⟨(R u43 Z2217 43),Z5790,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3105,(R Z6973 u30 30),Z3105,Z3105⟩⟩,⟨⟨Z689,(R (R (R Z4581 u62 62) u96 96) u126 126),Z689,Z689⟩,⟨Z1483,Z5295,Z1483,Z1483⟩,⟨(R u109 Z2328 109),(R Z6172 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3460,Z7227,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,(R Z7299 u16 16),(R u65 Z26 65)⟩,⟨Z773,Z4684,Z773,Z773⟩,⟨Z1515,(R Z5346 u84 84),Z1515,Z1515⟩,⟨Z2435,(R Z6262 u16 16),Z2435,Z2435⟩⟩,⟨⟨(R Z191 u84 84),Z3708,(R Z7435 u30 30),(R Z191 u84 84)⟩,⟨(R Z1011 u28 28),(R (R Z4836 u62 62) u126 126),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1782,(R Z5521 u91 91),Z1782,Z1782⟩,⟨(R u113 Z2616 113),Z6612,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z349,Z4054,(R Z7673 u104 104),Z349⟩,⟨Z1156,(R Z5066 u78 78),Z1156,Z1156⟩,⟨(R u119 Z2038 119),(R (R (R Z5678 u62 62) u91 91) u126 126),(R u119 Z2038 119),(R u119 Z2038 119)⟩,⟨(R u113 Z2930 113),(R Z6849 u30 30),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4322 u91 91),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1304 u91 91),(R (R (R Z5206 u62 62) u84 84) u126 126),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2243 43),(R (R Z5855 u62 62) u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3318,(R Z7057 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3557,(R Z7325 u16 16),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4732 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1578,(R Z5382 u84 84),Z1578,Z1578⟩,⟨(R u49 Z2500 49),Z6318,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z244,Z3761,(R Z7506 u104 104),Z244⟩,⟨Z1089,(R (R Z4874 u62 62) u126 126),Z1089,Z1089⟩,⟨Z1862,Z5554,Z1862,Z1862⟩,⟨(R Z2678 u84 84),Z6740,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z375 u16 16),Z4094,(R Z7787 u30 30),(R Z375 u16 16)⟩,⟨(R u119 Z1183 119),(R (R Z5103 u78 78) u91 91),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5716 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2988,(R Z6895 u104 104),Z2988,Z2988⟩⟩,⟨⟨Z565,Z4402,Z565,Z565⟩,⟨Z1342,Z5242,Z1342,Z1342⟩,⟨(R u107 Z2275 107),Z5972,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3373,(R Z7141 u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R (R Z7363 u16 16) u30 30),(R u1 Z91 1)⟩,⟨Z928,(R (R (R Z4766 u62 62) u78 78) u126 126),Z928,Z928⟩,⟨Z1613,(R (R (R Z5415 u62 62) u84 84) u126 126),Z1613,Z1613⟩,⟨Z2522,Z6384,Z2522,Z2522⟩⟩,⟨⟨Z285,Z3842,(R Z7569 u30 30),Z285⟩,⟨Z1122,(R Z4946 u84 84),Z1122,Z1122⟩,⟨(R u109 Z1918 109),(R Z5593 u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z6766 u16 16),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z4150 u78 78) u96 96),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1206,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1206,Z1206⟩,⟨Z2200,(R Z5763 u96 96),Z2200,Z2200⟩,⟨(R u107 Z3042 107),(R Z6937 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u92 Z611 92),(R (R (R Z4506 u62 62) u91 91) u126 126),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1382 u28 28),(R Z5270 u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2315 109),Z6102,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3432,Z7195,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z160,Z3660,Z7403,Z160⟩,⟨(R (R Z983 u84 84) u91 91),(R Z4792 u84 84),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1731,(R (R (R Z5471 u62 62) u96 96) u126 126),Z1731,Z1731⟩,⟨(R u113 Z2554 113),(R Z6498 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z321,Z3976,Z7636,Z321⟩,⟨Z1138,Z5024,Z1138,Z1138⟩,⟨Z1979,(R (R Z5645 u62 62) u126 126),Z1979,Z1979⟩,⟨(R u120 (R u119 Z2823 119) 120),Z6794,(R u120 (R u119 Z2823 119) 120),(R u120 (R u119 Z2823 119) 120)⟩⟩,⟨⟨Z472,Z4220,Z472,Z472⟩,⟨(R (R Z1248 u84 84) u96 96),(R Z5171 u78 78),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨(R u107 Z2226 107),Z5810,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3145 109),Z6978,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4592,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1489 u30 30),Z5304,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2333 45),Z6190,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3465,(R Z7232 u104 104),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R (R Z7259 u30 30) u104 104),(R u1 Z8 1)⟩,⟨(R Z747 u16 16),(R (R Z4616 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1496,(R Z5327 u84 84),Z1496,Z1496⟩,⟨(R u109 Z2357 109),Z6226,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z166,Z3680,(R Z7414 u30 30),Z166⟩,⟨Z990,(R Z4801 u91 91),Z990,Z990⟩,⟨Z1768,(R (R Z5486 u62 62) u126 126),Z1768,Z1768⟩,⟨Z2574,Z6526,Z2574,Z2574⟩⟩,⟨⟨Z331,(R Z4004 u91 91),(R Z7653 u30 30),Z331⟩,⟨Z1143,(R (R Z5045 u62 62) u126 126),Z1143,Z1143⟩,⟨(R Z1990 u104 104),(R Z5658 u91 91),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u119 Z2833 119),Z6806,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z481,(R (R Z4246 u62 62) u126 126),Z481,Z481⟩,⟨Z1270,(R Z5182 u78 78),Z1270,Z1270⟩,⟨(R u107 Z2232 107),Z5829,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3211,(R (R Z7003 u30 30) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,(R Z7307 u16 16),(R u65 Z31 65)⟩,⟨Z810,Z4698,Z810,Z810⟩,⟨(R (R Z1567 u96 96) u126 126),(R (R Z5354 u84 84) u91 91),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6276 u16 16),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z200 1),Z3716,(R Z7456 u30 30),(R u1 Z200 1)⟩,⟨Z1057,(R (R (R Z4847 u62 62) u91 91) u126 126),Z1057,Z1057⟩,⟨(R u107 Z1818 107),(R Z5531 u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2650 u56 56),(R Z6668 u104 104),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z354,Z4066,(R Z7718 u104 104),Z354⟩,⟨(R Z1170 u55 55),(R (R Z5074 u78 78) u84 84),(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z2053,(R Z5690 u91 91),Z2053,Z2053⟩,⟨Z2960,Z6856,Z2960,Z2960⟩⟩,⟨⟨(R u43 Z519 43),Z4350,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1316,Z5224,Z1316,Z1316⟩,⟨(R u43 Z2248 43),Z5867,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3325,(R Z7073 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3569,(R (R Z7334 u16 16) u30 30),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4751 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1583,(R Z5389 u84 84),Z1583,Z1583⟩,⟨(R u113 Z2508 113),Z6332,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z262,Z3773,(R Z7531 u30 30),Z262⟩,⟨Z1095,(R (R Z4896 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1877,Z5569,Z1877,Z1877⟩,⟨(R u113 Z2713 113),Z6751,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z381,(R (R Z4116 u62 62) u126 126),Z381,Z381⟩,⟨Z1188,(R Z5108 u78 78),Z1188,Z1188⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5742,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2997 u126 126),(R Z6917 u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4464 u62 62) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1347 92),(R Z5252 u91 91),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2300 45),Z5998,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3388,(R Z7175 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R Z7375 u16 16),(R u65 Z118 65)⟩,⟨(R Z933 u84 84),(R Z4774 u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1621 u91 91) u96 96),(R (R Z5429 u62 62) u126 126),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u49 Z2527 49),(R Z6414 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3860,(R Z7597 u30 30),(R Z295 u78 78)⟩,⟨Z1127,(R (R Z4989 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1943,(R (R (R Z5615 u62 62) u96 96) u126 126),Z1943,Z1943⟩,⟨(R u120 Z2773 120),(R Z6774 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z429,(R Z4166 u78 78),Z429,Z429⟩,⟨Z1218,(R (R Z5151 u78 78) u96 96),Z1218,Z1218⟩,⟨Z2205,(R (R (R Z5772 u62 62) u96 96) u126 126),Z2205,Z2205⟩,⟨(R Z3076 u28 28),(R Z6950 u30 30),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u45 Z634 45),Z4524,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R u92 (R (R Z1461 u84 84) u91 91) 92) u96 96),(R Z5276 u96 96),(R (R u92 (R (R Z1461 u84 84) u91 91) 92) u96 96),(R (R u92 (R (R Z1461 u84 84) u91 91) 92) u96 96)⟩,⟨(R u109 Z2321 109),(R Z6134 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3439,(R Z7206 u30 30),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R Z7272 u104 104),(R u65 Z19 65)⟩,⟨Z752,Z4628,Z752,Z752⟩,⟨Z1500,(R Z5337 u84 84),Z1500,Z1500⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6240 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z176,Z3686,Z7423,Z176⟩,⟨Z996,Z4821,Z996,Z996⟩,⟨Z1774,(R (R Z5501 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u49 Z2579 49),(R (R Z6578 u30 30) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z340,Z4020,(R Z7658 u30 30),Z340⟩,⟨Z1147,(R (R Z5056 u62 62) u126 126),Z1147,Z1147⟩,⟨Z1994,(R (R Z5663 u91 91) u96 96),Z1994,Z1994⟩,⟨(R u120 (R u119 Z2873 119) 120),(R Z6820 u30 30),(R u120 (R u119 Z2873 119) 120),(R u120 (R u119 Z2873 119) 120)⟩⟩,⟨⟨Z489,(R (R Z4276 u84 84) u96 96),Z489,Z489⟩,⟨Z1279,(R Z5195 u84 84),Z1279,Z1279⟩,⟨(R u107 Z2236 107),(R (R Z5841 u62 62) u126 126),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u119 Z3255 119),(R Z7010 u104 104),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3543,(R Z7312 u16 16),(R u1 Z36 1)⟩,⟨(R Z825 u78 78),(R (R Z4703 u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z5371 u62 62) u84 84) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2492 49),Z6294,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,Z7464,(R u65 Z226 65)⟩,⟨Z1067,(R Z4860 u96 96),Z1067,Z1067⟩,⟨Z1837,Z5541,Z1837,Z1837⟩,⟨(R u120 Z2659 120),(R Z6722 u30 30),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z360,(R Z4081 u96 96),(R Z7772 u30 30),Z360⟩,⟨Z1176,(R (R Z5081 u78 78) u84 84),Z1176,Z1176⟩,⟨Z2060,(R Z5699 u91 91),Z2060,Z2060⟩,⟨(R Z2971 u62 62),(R Z6869 u104 104),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4374 u91 91),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R Z1333 u28 28) u30 30),Z5232,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u43 Z2252 43),Z5903,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3337,(R Z7109 u30 30),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R Z7338 u16 16),(R u65 Z68 65)⟩,⟨Z904,(R Z4757 u78 78),Z904,Z904⟩,⟨Z1587,(R Z5398 u84 84),Z1587,Z1587⟩,⟨(R u113 Z2512 113),Z6356,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z269,Z3800,(R Z7535 u30 30),Z269⟩,⟨Z1101,(R (R Z4911 u78 78) u96 96),Z1101,Z1101⟩,⟨(R Z1885 u104 104),Z5578,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6756,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z387,(R Z4130 u78 78),Z387,Z387⟩,⟨(R u119 Z1193 119),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2176,(R Z5753 u96 96),Z2176,Z2176⟩,⟨(R u43 Z3009 43),(R (R Z6923 u16 16) u30 30),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4480 u91 91),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1351,(R Z5257 u91 91),Z1351,Z1351⟩,⟨(R u45 Z2308 45),Z6012,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3395,(R Z7180 u16 16),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R (R Z7386 u16 16) u104 104),(R u65 Z128 65)⟩,⟨Z953,(R (R Z4782 u62 62) u126 126),Z953,Z953⟩,⟨(R u64 Z1634 64),(R (R Z5441 u62 62) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2531 49),Z6430,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3875,(R Z7601 u30 30),(R Z299 u78 78)⟩,⟨Z1131,(R Z5012 u96 96),Z1131,Z1131⟩,⟨Z1959,Z5629,Z1959,Z1959⟩,⟨(R u120 (R u119 Z2816 119) 120),Z6782,(R u120 (R u119 Z2816 119) 120),(R u120 (R u119 Z2816 119) 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4188 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1225 u56 56),(R (R Z5156 u78 78) u96 96),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u43 Z2213 43),(R Z5782 u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u92 Z3094 92),Z6963,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u109 Z663 109),Z4552,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u96 96),(R (R Z5290 u62 62) u126 126),(R (R u92 (R Z1465 u84 84) 92) u96 96),(R (R u92 (R Z1465 u84 84) 92) u96 96)⟩,⟨(R u109 Z2325 109),Z6150,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3455,Z7213,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R Z7295 u16 16),(R u65 Z23 65)⟩,⟨Z758,(R (R Z4666 u62 62) u126 126),Z758,Z758⟩,⟨Z1507,(R Z5343 u84 84),Z1507,Z1507⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6252 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3694,Z7429,(R Z188 u84 84)⟩,⟨Z1005,(R Z4828 u96 96),Z1005,Z1005⟩,⟨Z1779,Z5516,Z1779,Z1779⟩,⟨(R u113 Z2605 113),(R Z6594 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z346,(R (R Z4044 u62 62) u126 126),(R Z7667 u104 104),Z346⟩,⟨Z1151,(R (R Z5063 u78 78) u96 96),Z1151,Z1151⟩,⟨(R Z2020 u55 55),(R (R Z5667 u91 91) u96 96),(R Z2020 u55 55),(R Z2020 u55 55)⟩,⟨(R u49 Z2902 49),(R Z6833 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z505,(R (R (R Z4306 u62 62) u84 84) u126 126),Z505,Z505⟩,⟨Z1299,(R Z5201 u84 84),Z1299,Z1299⟩,⟨(R u107 Z2240 107),(R (R Z5850 u62 62) u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3274 64),(R Z7053 u16 16),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,(R Z7320 u16 16),(R u1 Z40 1)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R Z4722 u62 62) u126 126),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1575,(R (R Z5376 u84 84) u96 96),Z1575,Z1575⟩,⟨(R u49 Z2496 49),Z6306,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R Z7492 u30 30),(R u65 Z233 65)⟩,⟨Z1076,(R (R (R Z4866 u62 62) u96 96) u126 126),Z1076,Z1076⟩,⟨Z1856,(R Z5548 u96 96),Z1856,Z1856⟩,⟨(R u120 Z2666 120),Z6735,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z369,Z4088,(R Z7778 u30 30),Z369⟩,⟨Z1180,(R (R Z5087 u78 78) u84 84),Z1180,Z1180⟩,⟨(R Z2074 u56 56),(R (R (R Z5707 u62 62) u91 91) u126 126),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2982,(R Z6885 u16 16),Z2982,Z2982⟩⟩,⟨⟨(R u107 Z551 107),(R Z4384 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1337 92),(R Z5237 u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2272 107),(R Z5966 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3357,(R Z7138 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z87,Z3613,(R Z7348 u16 16),Z87⟩,⟨Z908,(R Z4761 u78 78),Z908,Z908⟩,⟨Z1591,(R Z5409 u84 84),Z1591,Z1591⟩,⟨(R u113 Z2518 113),Z6372,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z273,Z3817,Z7547,Z273⟩,⟨Z1108,Z4932,Z1108,Z1108⟩,⟨(R Z1889 u104 104),(R (R Z5586 u62 62) u126 126),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R (R Z2755 u56 56) u62 62),Z6762,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z396,(R (R Z4144 u78 78) u91 91),Z396,Z396⟩,⟨Z1202,(R (R (R (R Z5136 u62 62) u78 78) u91 91) u126 126),Z1202,Z1202⟩,⟨Z2197,(R Z5758 u96 96),Z2197,Z2197⟩,⟨(R u107 Z3031 107),(R Z6930 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4492 u91 91),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1371,Z5267,Z1371,Z1371⟩,⟨(R u45 Z2312 45),(R Z6066 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3412,Z7188,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z151,Z3653,Z7399,Z151⟩,⟨Z959,(R (R Z4787 u84 84) u91 91),Z959,Z959⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5452 u62 62) u91 91) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6460 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z309,Z3884,(R Z7618 u104 104),Z309⟩,⟨Z1135,(R Z5018 u96 96),Z1135,Z1135⟩,⟨Z1967,(R (R Z5636 u62 62) u126 126),Z1967,Z1967⟩,⟨(R u120 (R u119 Z2820 119) 120),(R Z6787 u104 104),(R u120 (R u119 Z2820 119) 120),(R u120 (R u119 Z2820 119) 120)⟩⟩,⟨⟨Z463,(R Z4208 u91 91),Z463,Z463⟩,⟨(R u120 Z1231 120),(R Z5166 u78 78),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u43 Z2223 43),(R (R Z5794 u62 62) u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3119 45),Z6974,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z4582 u62 62) u96 96) u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1484,(R (R Z5296 u62 62) u126 126),Z1484,Z1484⟩,⟨Z2329,Z6174,Z2329,Z2329⟩,⟨Z3462,(R Z7229 u30 30),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3519,(R Z7300 u16 16),(R u65 Z27 65)⟩,⟨Z774,(R (R Z4686 u62 62) u126 126),Z774,Z774⟩,⟨Z1516,(R Z5347 u84 84),Z1516,Z1516⟩,⟨(R Z2457 u16 16),(R Z6264 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z192 u84 84),Z3710,Z7439,(R Z192 u84 84)⟩,⟨(R Z1014 u28 28),(R (R Z4839 u91 91) u96 96),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1784,(R (R Z5522 u91 91) u96 96),Z1784,Z1784⟩,⟨(R u113 Z2617 113),Z6614,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z350,Z4056,Z7680,Z350⟩,⟨Z1159,(R Z5067 u78 78),Z1159,Z1159⟩,⟨(R u119 Z2041 119),(R Z5684 u91 91),(R u119 Z2041 119),(R u119 Z2041 119)⟩,⟨(R u113 Z2934 113),(R (R Z6850 u30 30) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z509,(R Z4324 u91 91),Z509,Z509⟩,⟨Z1305,Z5216,Z1305,Z1305⟩,⟨(R u43 Z2244 43),Z5856,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3319,(R (R Z7059 u16 16) u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3559,(R (R Z7326 u16 16) u104 104),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4733 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1579,(R Z5383 u84 84),Z1579,Z1579⟩,⟨(R u49 Z2502 49),Z6320,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z247,Z3762,Z7507,Z247⟩,⟨Z1090,(R (R Z4881 u62 62) u126 126),Z1090,Z1090⟩,⟨Z1863,(R (R Z5557 u62 62) u126 126),Z1863,Z1863⟩,⟨Z2681,(R Z6742 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R Z377 u16 16),Z4100,(R Z7792 u30 30),(R Z377 u16 16)⟩,⟨(R u119 Z1184 119),(R Z5104 u78 78),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5723 u62 62) u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2992,(R Z6901 u16 16),Z2992,Z2992⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4414 u62 62) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1343,Z5244,Z1343,Z1343⟩,⟨(R u107 Z2276 107),Z5976,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3375,(R Z7146 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,(R (R (R Z7364 u16 16) u30 30) u104 104),(R u1 Z100 1)⟩,⟨Z929,(R Z4767 u78 78),Z929,Z929⟩,⟨Z1614,(R (R (R Z5417 u62 62) u84 84) u126 126),Z1614,Z1614⟩,⟨(R u49 Z2523 49),Z6386,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z286,Z3845,Z7573,Z286⟩,⟨Z1123,(R (R (R Z4950 u62 62) u84 84) u126 126),Z1123,Z1123⟩,⟨(R u109 Z1924 109),(R (R (R Z5596 u62 62) u91 91) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z6767 u16 16),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z4152 u78 78) u96 96),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1207,(R Z5147 u78 78),Z1207,Z1207⟩,⟨Z2201,(R (R (R Z5766 u62 62) u96 96) u126 126),Z2201,Z2201⟩,⟨(R Z3047 u91 91),Z6938,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z613,(R (R (R Z4508 u62 62) u91 91) u126 126),Z613,Z613⟩,⟨(R Z1383 u28 28),(R Z5271 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2316 109),Z6110,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3433,(R Z7196 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z161,Z3671,(R Z7405 u104 104),Z161⟩,⟨(R (R Z984 u84 84) u91 91),(R Z4793 u84 84),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1742,Z5473,Z1742,Z1742⟩,⟨(R u113 Z2555 113),Z6504,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z323,(R Z3978 u78 78),(R Z7637 u104 104),Z323⟩,⟨Z1139,(R (R Z5027 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1986,(R (R Z5650 u62 62) u126 126),Z1986,Z1986⟩,⟨(R u119 Z2827 119),(R Z6797 u30 30),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z474,Z4224,Z474,Z474⟩,⟨Z1254,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1254,Z1254⟩,⟨(R u107 Z2227 107),(R (R Z5814 u62 62) u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3147 109),(R Z6983 u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z696 u30 30),Z4596,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1490 u30 30),(R (R Z5305 u62 62) u126 126),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2334 45),(R Z6198 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3467,Z7236,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R Z7260 u30 30),(R u1 Z9 1)⟩,⟨(R Z748 u16 16),Z4620,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1497,(R (R Z5330 u84 84) u96 96),Z1497,Z1497⟩,⟨(R u109 Z2360 109),(R Z6234 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z167,Z3682,Z7415,Z167⟩,⟨Z992,Z4805,Z992,Z992⟩,⟨Z1769,(R (R Z5492 u62 62) u126 126),Z1769,Z1769⟩,⟨Z2575,(R Z6570 u30 30),Z2575,Z2575⟩⟩,⟨⟨Z333,Z4008,(R (R Z7654 u30 30) u104 104),Z333⟩,⟨Z1144,Z5046,Z1144,Z1144⟩,⟨(R Z1991 u104 104),(R Z5660 u91 91),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u119 Z2839 119),(R Z6809 u30 30),(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨Z483,(R (R Z4248 u62 62) u126 126),Z483,Z483⟩,⟨Z1275,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1275,Z1275⟩,⟨(R u107 Z2233 107),(R (R Z5830 u62 62) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3237 u55 55),(R Z7004 u30 30),(R Z3237 u55 55),(R Z3237 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3539,(R Z7308 u16 16),(R u65 Z32 65)⟩,⟨Z812,Z4700,Z812,Z812⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R Z5358 u84 84) u91 91),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R (R Z2486 u104 104) u128 128),(R Z6280 u16 16),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z206 1),Z3719,(R Z7457 u30 30),(R u1 Z206 1)⟩,⟨Z1063,(R Z4849 u96 96),Z1063,Z1063⟩,⟨(R u107 Z1819 107),(R Z5532 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2651 u56 56),Z6713,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z356,(R Z4074 u91 91),(R Z7769 u30 30),Z356⟩,⟨(R Z1172 u55 55),(R (R (R Z5078 u78 78) u84 84) u96 96),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z2054,(R (R (R Z5691 u62 62) u91 91) u126 126),Z2054,Z2054⟩,⟨Z2962,(R Z6857 u104 104),Z2962,Z2962⟩⟩,⟨⟨(R u43 Z521 43),Z4352,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1317,(R Z5225 u96 96),Z1317,Z1317⟩,⟨(R u43 Z2249 43),(R (R Z5868 u62 62) u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3326,(R Z7086 u30 30),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R Z7335 u16 16),(R u65 Z65 65)⟩,⟨Z883,(R (R Z4752 u78 78) u84 84),Z883,Z883⟩,⟨Z1584,(R Z5391 u84 84),Z1584,Z1584⟩,⟨(R u113 Z2509 113),Z6334,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z263,Z3793,(R Z7532 u30 30),Z263⟩,⟨Z1096,(R (R Z4901 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1878,(R (R Z5570 u62 62) u126 126),Z1878,Z1878⟩,⟨(R u113 Z2714 113),Z6752,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z382,Z4120,Z382,Z382⟩,⟨(R u119 Z1189 119),(R Z5112 u78 78),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5745 u62 62) u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2998 u126 126),(R Z6918 u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z592,Z4468,Z592,Z592⟩,⟨(R u92 Z1348 92),(R Z5253 u91 91),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2301 45),Z6000,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3392,(R Z7176 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R (R Z7377 u16 16) u104 104),(R u65 Z125 65)⟩,⟨Z934,Z4775,Z934,Z934⟩,⟨(R Z1622 u96 96),(R Z5433 u96 96),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u49 Z2528 49),Z6420,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z296,Z3861,(R Z7598 u30 30),Z296⟩,⟨Z1128,(R (R Z4992 u91 91) u96 96),Z1128,Z1128⟩,⟨Z1949,Z5617,Z1949,Z1949⟩,⟨(R u120 Z2776 120),(R Z6777 u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4168 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1222,(R (R Z5152 u78 78) u96 96),Z1222,Z1222⟩,⟨Z2206,(R Z5776 u96 96),Z2206,Z2206⟩,⟨(R u92 Z3082 92),Z6954,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u109 Z657 109),Z4532,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R u92 (R Z1462 u91 91) 92) u96 96),Z5279,(R (R u92 (R Z1462 u91 91) 92) u96 96),(R (R u92 (R Z1462 u91 91) 92) u96 96)⟩,⟨(R u109 Z2322 109),Z6138,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,Z7208,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R Z7278 u104 104),(R u65 Z20 65)⟩,⟨Z753,Z4632,Z753,Z753⟩,⟨Z1501,(R (R (R Z5338 u62 62) u84 84) u126 126),Z1501,Z1501⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6242 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z178,Z3688,(R Z7425 u30 30),Z178⟩,⟨Z999,Z4823,Z999,Z999⟩,⟨Z1775,Z5502,Z1775,Z1775⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6582 u30 30),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z341,Z4030,Z7660,Z341⟩,⟨Z1148,(R (R Z5057 u78 78) u84 84),Z1148,Z1148⟩,⟨(R Z1995 u104 104),(R (R Z5664 u91 91) u96 96),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u120 Z2879 120),Z6821,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z499,(R Z4290 u84 84),Z499,Z499⟩,⟨Z1286,(R (R Z5198 u84 84) u96 96),Z1286,Z1286⟩,⟨(R u107 Z2237 107),Z5842,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3260 u128 128),Z7012,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,(R (R Z7314 u16 16) u104 104),(R u1 Z37 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R Z4704 u62 62) u126 126),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1572,(R (R Z5373 u84 84) u96 96),Z1572,Z1572⟩,⟨(R u49 Z2493 49),Z6296,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R Z7468 u104 104),(R u65 Z227 65)⟩,⟨Z1068,(R Z4861 u96 96),Z1068,Z1068⟩,⟨Z1849,(R Z5544 u96 96),Z1849,Z1849⟩,⟨(R u120 Z2660 120),Z6724,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z363,(R Z4082 u96 96),(R Z7774 u30 30),Z363⟩,⟨Z1177,(R (R Z5082 u78 78) u84 84),Z1177,Z1177⟩,⟨Z2062,(R (R (R Z5700 u62 62) u91 91) u126 126),Z2062,Z2062⟩,⟨(R Z2972 u62 62),(R Z6870 u104 104),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4376 u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1334 92),(R (R Z5233 u62 62) u126 126),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2269 107),Z5953,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3339,(R Z7112 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R Z7341 u16 16),(R u65 Z69 65)⟩,⟨Z905,(R (R Z4758 u78 78) u96 96),Z905,Z905⟩,⟨Z1588,(R (R (R Z5401 u62 62) u84 84) u126 126),Z1588,Z1588⟩,⟨(R u113 Z2513 113),(R Z6366 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z270,Z3810,(R Z7537 u30 30),Z270⟩,⟨Z1102,(R Z4912 u78 78),Z1102,Z1102⟩,⟨(R Z1886 u104 104),(R (R Z5579 u62 62) u126 126),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u113 Z2725 113),Z6757,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z390,(R Z4132 u78 78),Z390,Z390⟩,⟨(R u119 Z1194 119),(R (R Z5127 u78 78) u91 91),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2177,(R Z5754 u96 96),Z2177,Z2177⟩,⟨(R u43 Z3015 43),(R Z6925 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z602,(R Z4484 u91 91),Z602,Z602⟩,⟨Z1352,(R Z5258 u96 96),Z1352,Z1352⟩,⟨(R u45 Z2309 45),(R Z6037 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3397,(R (R Z7182 u16 16) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R Z7388 u16 16),(R u65 Z130 65)⟩,⟨Z954,(R Z4784 u84 84),Z954,Z954⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z5443 u91 91),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 Z2532 49),Z6434,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3880,(R Z7603 u30 30),Z300⟩,⟨Z1132,(R Z5013 u96 96),Z1132,Z1132⟩,⟨Z1962,(R (R Z5630 u62 62) u126 126),Z1962,Z1962⟩,⟨(R u120 (R u119 Z2817 119) 120),(R Z6784 u30 30),(R u120 (R u119 Z2817 119) 120),(R u120 (R u119 Z2817 119) 120)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4192 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1226 u56 56),(R Z5159 u78 78),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u43 Z2214 43),(R (R (R Z5786 u62 62) u96 96) u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u92 Z3098 92),Z6966,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4560 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1466,Z5292,Z1466,Z1466⟩,⟨(R u109 Z2326 109),Z6154,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,(R Z7218 u30 30),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3510,(R Z7296 u16 16),(R u65 Z24 65)⟩,⟨Z764,(R (R Z4668 u62 62) u126 126),Z764,Z764⟩,⟨Z1513,(R Z5344 u84 84),Z1513,Z1513⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6258 u16 16) u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z189,Z3696,Z7430,Z189⟩,⟨Z1008,Z4833,Z1008,Z1008⟩,⟨Z1780,Z5518,Z1780,Z1780⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6604,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z347,(R Z4050 u78 78),Z7668,Z347⟩,⟨Z1153,(R Z5064 u78 78),Z1153,Z1153⟩,⟨(R Z2021 u55 55),(R (R (R (R Z5670 u62 62) u91 91) u96 96) u126 126),(R Z2021 u55 55),(R Z2021 u55 55)⟩,⟨(R u113 Z2921 113),Z6837,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4308 u62 62) u84 84) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1301 u91 91),(R Z5202 u84 84),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u107 Z2241 107),(R (R Z5852 u62 62) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3283 64),(R Z7054 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3553,(R Z7321 u16 16),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4724 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1576,(R (R Z5377 u84 84) u96 96),Z1576,Z1576⟩,⟨(R u49 Z2497 49),(R Z6314 u30 30),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,(R Z7503 u30 30),(R u65 Z237 65)⟩,⟨Z1077,(R Z4867 u96 96),Z1077,Z1077⟩,⟨Z1858,(R (R (R Z5549 u62 62) u96 96) u126 126),Z1858,Z1858⟩,⟨Z2668,Z6736,Z2668,Z2668⟩⟩,⟨⟨Z372,Z4090,(R (R Z7782 u30 30) u104 104),Z372⟩,⟨(R u119 Z1181 119),(R (R Z5090 u78 78) u91 91),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2075 u56 56),(R Z5711 u96 96),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2986,Z6889,Z2986,Z2986⟩⟩,⟨⟨(R u107 Z556 107),Z4388,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1338,Z5239,Z1338,Z1338⟩,⟨(R u107 Z2273 107),(R Z5968 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3359,(R (R Z7139 u30 30) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R Z7351 u16 16),Z88⟩,⟨Z926,(R Z4763 u78 78),Z926,Z926⟩,⟨Z1592,(R (R (R Z5410 u62 62) u84 84) u126 126),Z1592,Z1592⟩,⟨(R u113 Z2519 113),(R Z6378 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z276,Z3823,(R Z7552 u104 104),Z276⟩,⟨Z1111,(R (R Z4935 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1890,(R Z5590 u91 91),Z1890,Z1890⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6764 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4146 u78 78),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1203,(R (R Z5137 u78 78) u91 91),Z1203,Z1203⟩,⟨Z2198,(R (R (R Z5759 u62 62) u96 96) u126 126),Z2198,Z2198⟩,⟨(R u107 Z3033 107),Z6933,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u92 Z608 92),(R Z4494 u91 91),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1374,(R Z5268 u96 96),Z1374,Z1374⟩,⟨(R u109 Z2313 109),Z6070,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3417,Z7190,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z158,Z3654,Z7400,Z158⟩,⟨Z960,(R (R Z4789 u84 84) u96 96),Z960,Z960⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5459,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),Z6464,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z310,Z3885,Z7625,Z310⟩,⟨Z1136,(R (R (R Z5019 u62 62) u96 96) u126 126),Z1136,Z1136⟩,⟨Z1975,(R (R Z5641 u62 62) u126 126),Z1975,Z1975⟩,⟨(R u120 (R u119 Z2821 119) 120),Z6788,(R u120 (R u119 Z2821 119) 120),(R u120 (R u119 Z2821 119) 120)⟩⟩,⟨⟨Z466,Z4212,Z466,Z466⟩,⟨(R u120 Z1237 120),(R Z5167 u78 78),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u43 Z2224 43),(R (R Z5805 u62 62) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3121 45),(R Z6976 u104 104),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4583 u62 62) u96 96) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1487 u30 30),(R (R Z5301 u62 62) u126 126),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2330 45),Z6178,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3463,Z7230,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3521,(R (R Z7301 u16 16) u104 104),(R u65 Z28 65)⟩,⟨Z775,(R (R Z4688 u62 62) u126 126),Z775,Z775⟩,⟨Z1517,(R (R (R Z5350 u62 62) u84 84) u126 126),Z1517,Z1517⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z6269 u16 16) u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R Z193 u84 84),Z3712,(R Z7453 u30 30),(R Z193 u84 84)⟩,⟨Z1042,(R Z4840 u91 91),Z1042,Z1042⟩,⟨(R u43 Z1789 43),(R Z5527 u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,Z6616,Z2628,Z2628⟩⟩,⟨⟨Z351,(R Z4058 u84 84),(R Z7697 u30 30),Z351⟩,⟨Z1160,(R Z5068 u78 78),Z1160,Z1160⟩,⟨(R Z2044 u104 104),(R (R (R Z5685 u62 62) u91 91) u126 126),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u113 Z2937 113),(R Z6851 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4337,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1306 u91 91),(R (R Z5220 u62 62) u126 126),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2245 43),(R (R Z5860 u62 62) u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3321,(R (R Z7062 u16 16) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3560,(R Z7327 u16 16),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4741 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1580,(R Z5384 u84 84),Z1580,Z1580⟩,⟨(R u49 Z2505 49),Z6322,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z249,Z3763,(R Z7513 u30 30),Z249⟩,⟨Z1091,(R (R Z4887 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1866,Z5561,Z1866,Z1866⟩,⟨(R u49 Z2688 49),Z6743,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4102,(R Z7797 u104 104),(R Z378 u16 16)⟩,⟨Z1185,(R (R Z5105 u78 78) u96 96),Z1185,Z1185⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5730 u62 62) u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2993 u126 126),(R Z6908 u30 30),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4416 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1344 92),(R (R Z5245 u62 62) u126 126),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u107 Z2277 107),Z5978,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3378,(R Z7159 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R (R Z7365 u16 16) u30 30),(R u65 Z115 65)⟩,⟨(R Z930 u84 84),(R Z4768 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1618,Z5418,Z1618,Z1618⟩,⟨(R u49 Z2524 49),Z6394,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z289,Z3847,Z7574,Z289⟩,⟨Z1124,(R (R Z4964 u62 62) u126 126),Z1124,Z1124⟩,⟨(R u109 Z1925 109),(R (R Z5606 u62 62) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2763 120),(R Z6768 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z405 u104 104),(R Z4154 u78 78),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1209,(R (R Z5148 u78 78) u96 96),Z1209,Z1209⟩,⟨Z2202,(R Z5768 u96 96),Z2202,Z2202⟩,⟨Z3052,Z6939,Z3052,Z3052⟩⟩,⟨⟨(R u45 Z622 45),(R Z4512 u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1385 u28 28),(R Z5272 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2317 109),Z6114,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3434,Z7197,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z163,Z3672,Z7406,Z163⟩,⟨(R Z985 u84 84),(R Z4794 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1754,Z5475,Z1754,Z1754⟩,⟨(R u113 Z2556 113),Z6506,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z328,(R Z3980 u78 78),Z7638,Z328⟩,⟨Z1140,Z5030,Z1140,Z1140⟩,⟨Z1987,(R (R Z5652 u62 62) u126 126),Z1987,Z1987⟩,⟨(R u119 Z2828 119),Z6798,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z475,Z4232,Z475,Z475⟩,⟨Z1255,(R Z5177 u78 78),Z1255,Z1255⟩,⟨(R u107 Z2228 107),(R (R Z5816 u62 62) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3150 109),(R Z6986 u104 104),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4600,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1493,(R (R Z5310 u62 62) u126 126),Z1493,Z1493⟩,⟨(R u45 Z2336 45),Z6202,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3488,(R Z7239 u30 30),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32178 ok32178)
