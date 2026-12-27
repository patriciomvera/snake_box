import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s34218 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 57349) (lf 57349)) (node (lf 97318390292645) (lf 7822320290746845429784) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858267791) (lf 122608298491966) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127590573) (lf 127557308776552) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268778631) (lf 3309933) (lf 10268778631) (lf 10268778631)) (node (lf 93696104730989123407757334) (lf 109963377180726) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 116012436881464) (lf 1777753) (lf 1777753)) (node (lf 16846332147) (lf 1153052357899960362) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108257235091) (lf 1409187) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953575607) (lf 8265069186607118663734) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 936853185225015304) (lf 876647) (lf 876647)) (node (lf 1024123) (lf 140751448555582) (lf 1024123) (lf 1024123))) (node (node (lf 303139) (lf 1135014320695902262) (lf 303139) (lf 303139)) (node (lf 57730333745221) (lf 9298276029010826690656) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738633) (lf 114358739238926) (lf 66527500738633) (lf 66527500738633)) (lf 3244301))) (node (node (node (lf 1204363) (lf 3408201) (lf 1204363) (lf 1204363)) (node (lf 1450033) (lf 8855392002071987912728) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 1071979317867429924) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 792723698397610020) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13624270987) (lf 3228021) (lf 13624270987) (lf 13624270987)) (node (lf 9076626847213796245654) (lf 113263120072776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 140751649882174) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028083) (lf 1062963873080770608) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 188423) (lf 136350985551907) (lf 188423) (lf 188423)) (node (lf 141300197695665) (lf 9298059838636526469184) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990851) (lf 140748226920460) (lf 1990851) (lf 1990851)) (node (lf 141304224768245) (lf 1099008065410072684) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1876133) (lf 1008918479804039244) (lf 1876133) (lf 1876133)) (node (lf 8560262142083443769540) (lf 1099000913752653832) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241481) (lf 114359947919380) (lf 15638241481) (lf 15638241481)) (lf 3424537))) (node (node (node (lf 4630814725) (lf 3424597) (lf 4630814725) (lf 4630814725)) (node (lf 1466515) (lf 16107536496) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 950363986388828202) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 140751448342564) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 647183) (lf 3441021) (lf 647183) (lf 647183)) (node (lf 106115288719513) (lf 123159530176596) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 140753327874156) (lf 1827019) (lf 1827019)) (node (lf 2023543) (lf 8707718987882426777656) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560971784) (lf 14228676692) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 55531042086981) (lf 9298239982621621616704) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241477) (lf 1153029266142167052) (lf 15638241477) (lf 15638241477)) (lf 141304224686273)) (node (node (lf 11208532105) (lf 900814493675225112) (lf 11208532105) (lf 11208532105)) (node (lf 1679437) (lf 1044957718492545036) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 792727003643379754) (lf 15906726091) (lf 15906726091)) (lf 3162407))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 134152768077988) (lf 1008918478260535372) (lf 134152768077988) (lf 134152768077988)) (node (lf 12618104419557378146326) (lf 1004403883784994864) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 141303419314385) (lf 1153051258119880742) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1543675923) (lf 819744752580083736) (lf 1543675923) (lf 1543675923)) (node (lf 16845791403) (lf 9150449851752004452406) (lf 16845791403) (lf 16845791403)) (node (lf 193520556802136) (lf 1071944681372106760) (lf 193520556802136) (lf 193520556802136)) (node (lf 66528305946681) (lf 140750642249788) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 221195) (lf 918834384642531382) (lf 221195) (lf 221195)) (node (lf 1630279) (lf 9150666034429723279432) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1071944681774759950) (lf 7986798631) (lf 7986798631)) (lf 3227907)) (node (node (lf 15637815433) (lf 138548666662936) (lf 15637815433) (lf 15637815433)) (node (lf 130306155323533) (lf 140751649488910) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016824881924623630630988) (lf 882806692772347960) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3277107)))) (node (node (node (node (lf 155655) (lf 3522881) (lf 155655) (lf 155655)) (node (lf 130303739125925) (lf 9298059816646293913624) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532717199) (lf 130856850292846) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007368016167084) (lf 17181573280) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 110511187370117) (lf 3285391) (lf 110511187370117) (lf 110511187370117)) (node (lf 135802102669491) (lf 123157516910646) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385241) (lf 140752455139384) (lf 5973385241) (lf 5973385241)) (node (lf 16846315699) (lf 936849889374437424) (lf 16846315699) (lf 16846315699))) (node (node (lf 1253525) (lf 100067102187574) (lf 1253525) (lf 1253525)) (node (lf 35738356260913) (lf 8265096208204882935862) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892581) (lf 1062963870396416008) (lf 1892581) (lf 1892581)) (node (lf 16980599019) (lf 1044949475913433156) (lf 16980599019) (lf 16980599019))) (node (node (lf 1351843) (lf 954868685058244672) (lf 1351843) (lf 1351843)) (node (lf 12101532535098123534344) (lf 1004384089891045384) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 13282196222757368004680) (lf 936856484162600974) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3408145))) (node (node (node (lf 1597587) (lf 3375437) (lf 1597587) (lf 1597587)) (node (lf 16174686381) (lf 9150593950447406153752) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353737) (lf 1004399485067329574) (lf 132506252353737) (lf 132506252353737)) (node (lf 131957436268750) (lf 8560118002699601379364) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 5167489035) (lf 3375481) (lf 5167489035) (lf 5167489035)) (node (lf 66524816023607) (lf 136352864600136) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711884953) (lf 1099000917779185732) (lf 16711884953) (lf 16711884953)) (node (lf 16443662549) (lf 1153049059767681072) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282175639) (lf 138551552737404) (lf 12282175639) (lf 12282175639)) (node (lf 1153027620231119024) (lf 9150503900445091135552) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315726437) (lf 1153012773467504652) (lf 7315726437) (lf 7315726437)) (node (lf 140754468946156) (lf 1153051262549065832) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1324087979878400006) (lf 1008922877850550356) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 8560262142083443769480) (lf 122606285062156) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712016073) (lf 936853186030321684) (lf 16712016073) (lf 16712016073)) (lf 3359007))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 16308920467) (lf 918834391085056054) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632852) (lf 116012436766762) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363561) (lf 1153055656032239652) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13825597578) (lf 3383707) (lf 13825597578) (lf 13825597578)) (node (lf 136901614297241) (lf 131956428636256) (lf 136901614297241) (lf 136901614297241)) (node (lf 2056395) (lf 936825697433911304) (lf 2056395) (lf 2056395)) (node (lf 7986896951) (lf 936856486981173304) (lf 7986896951) (lf 7986896951))) (node (node (lf 88520954912905) (lf 16107724912) (lf 88520954912905) (lf 88520954912905)) (node (lf 97926681115943859833552900) (lf 8855355999663247949896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 140751448145932) (lf 15906676901) (lf 15906676901)) (lf 141303956119745)) (node (node (lf 15637815463) (lf 1080958478770372632) (lf 15637815463) (lf 15637815463)) (node (lf 12249124504285601153092) (lf 140752454778892) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943787) (lf 96767761154096) (lf 16040943787) (lf 16040943787)) (lf 3326247))) (node (node (node (lf 13355786375) (lf 3228003) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 1117005968829251662) (lf 1499191) (lf 1499191)) (node (lf 2023641) (lf 1004410480854859824) (lf 2023641) (lf 2023641)) (node (lf 9445818464107210014896) (lf 114360618287146) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10134659219) (lf 900803493190197272) (lf 10134659219) (lf 10134659219)) (node (lf 16778674346) (lf 7822320307239519846454) (lf 16778674346) (lf 16778674346)) (node (lf 141302345441489) (lf 1153011673687425032) (lf 141302345441489) (lf 141302345441489)) (node (lf 13872496542763149099064) (lf 1062977062656868412) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1310868) (lf 927848737836482614) (lf 1310868) (lf 1310868)) (node (lf 6912860231) (lf 9298167931624653324364) (lf 6912860231) (lf 6912860231)) (node (lf 15638257863) (lf 1153011674090078222) (lf 15638257863) (lf 15638257863)) (lf 3293443)) (node (node (lf 1044931881714614408) (lf 7822239225953552613400) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1062963875027697804) (lf 1004399483859370004) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13429788193594314358860) (lf 1098979474886524984) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3506487)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 130304007577741) (lf 8855355973274968883224) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297806) (lf 1004396186398179364) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007367613317292) (lf 1071986464424575084) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 105015642841255) (lf 109964048269376) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901705) (lf 129756532932668) (lf 8120901705) (lf 8120901705)) (node (lf 66528306159701) (lf 140749300006960) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1220741) (lf 113262785298510) (lf 1220741) (lf 1220741)) (node (lf 1441187619047669808) (lf 8855446061760190873654) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876131) (lf 1153049057083326472) (lf 1876131) (lf 1876131)) (node (lf 2072701) (lf 9003056050843736145988) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1080971125838446656) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 1004403881100640264) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145191) (lf 1071971070053826574) (lf 16175145191) (lf 16175145191)) (lf 3178773))) (node (node (node (lf 1409359877) (lf 3539277) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 9298275989428408090648) (lf 1466419) (lf 1466419)) (node (lf 1080987069898670280) (lf 122609506500646) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 936853187104063524) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13758472331) (lf 3473785) (lf 13758472331) (lf 13758472331)) (node (lf 1405189058732695606) (lf 123158993305676) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 761883) (lf 17181597904) (lf 761883) (lf 761883)) (node (lf 136905641205973) (lf 1062947375842558002) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1253401) (lf 12886237248) (lf 1253401) (lf 1253401)) (node (lf 581699) (lf 9298086860234290741312) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1153018271025725452) (lf 7852630117) (lf 7852630117)) (node (lf 210014909153342) (lf 1153055660864077932) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 10847144912192639614982) (lf 1135023667417153620) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7181279307) (lf 1004399483322499084) (lf 7181279307) (lf 7181279307)) (node (lf 8255283307) (lf 140751448211476) (lf 8255283307) (lf 8255283307)) (lf 3490079))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 12013838485) (lf 1080963977670688822) (lf 12013838485) (lf 12013838485)) (node (lf 1098997070630109332) (lf 1062965521945559082) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303419363505) (lf 114360349851686) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288457229) (lf 3506559) (lf 3288457229) (lf 3288457229)) (node (lf 1515673) (lf 138554572243056) (lf 1515673) (lf 1515673)) (node (lf 8389402717) (lf 936826796945555464) (lf 8389402717) (lf 8389402717)) (node (lf 16712130791) (lf 1153049060304551992) (lf 16712130791) (lf 16712130791))) (node (node (lf 119307817394313) (lf 16913031292) (lf 119307817394313) (lf 119307817394313)) (node (lf 117111478853765) (lf 9298086864632337252424) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 1153055654421626892) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 1157563659344150720)) (node (node (lf 12416589989) (lf 105563317338136) (lf 12416589989) (lf 12416589989)) (node (lf 12249124504285601103884) (lf 950352989393338382) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1941613) (lf 1062946279820984368) (lf 1941613) (lf 1941613)) (lf 3326251))) (node (node (node (lf 11208417415) (lf 3211625) (lf 11208417415) (lf 11208417415)) (node (lf 31339772698647) (lf 1135023665873649748) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728663) (lf 1071979318672736304) (lf 1728663) (lf 1728663)) (node (lf 9445818463007429755056) (lf 936856486041649194) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 46730922074131) (lf 927825091356811288) (lf 46730922074131) (lf 46730922074131)) (node (lf 173731159212093) (lf 9298059833138968330294) (lf 173731159212093) (lf 173731159212093)) (node (lf 1153045214564909264) (lf 792708305234821128) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141303956054201) (lf 140753326932028) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 157234323734550) (lf 954870335600754742) (lf 157234323734550) (lf 157234323734550)) (node (lf 13490512007) (lf 9298113889528636407886) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 1153014972625010702) (lf 16577781927) (lf 16577781927)) (lf 3449251)) (node (node (lf 163830118498314) (lf 9297978751853001097240) (lf 163830118498314) (lf 163830118498314)) (node (lf 1504262753983479878) (lf 1062972117538930708) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 139104127639725) (lf 129753110380604) (lf 139104127639725) (lf 139104127639725)) (lf 3309881)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 8707655931444491223180) (lf 8855364980474223640600) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573325) (lf 122606552842276) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584211047) (lf 140753461575790) (lf 7584211047) (lf 7584211047))) (node (node (lf 9597722763) (lf 3506545) (lf 9597722763) (lf 9597722763)) (node (lf 135802505322663) (lf 123158187999296) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 17181597756) (lf 14564368585) (lf 14564368585)) (node (lf 68727329300565) (lf 1153025970023153712) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1237015) (lf 123156845822019) (lf 1237015) (lf 1237015)) (node (lf 106115691323553) (lf 9298276005921082507318) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892515) (lf 936826797213990924) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675347516) (lf 1062977069367787624) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1315106069256880132) (lf 1008916278633300040) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912455598217) (lf 116012436488200) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803301) (lf 1153049057485979662) (lf 136905372803301) (lf 136905372803301)) (lf 3293461))) (node (node (node (lf 2483134469) (lf 3457359) (lf 2483134469) (lf 2483134469)) (node (lf 1378164161560985618) (lf 13691617356) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1745107) (lf 1004399485335765034) (lf 1745107) (lf 1745107)) (node (lf 1657386792662171752) (lf 1044949473765949476) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 918828891447050372) (lf 3219847) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515703) (lf 123159127523406) (lf 1515703) (lf 1515703)) (node (lf 1007691) (lf 140753059340392) (lf 1007691) (lf 1007691)) (node (lf 16980549861) (lf 114361557811256) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330573011789929414664) (lf 13691543628) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1613893) (lf 9298113881832055013440) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1062926485121630220) (lf 7852564517) (lf 7852564517)) (lf 141304224751857)) (node (node (lf 127005875298439) (lf 1135043456478969976) (lf 127005875298439) (lf 127005875298439)) (node (lf 13758980235) (lf 1004407179904008204) (lf 13758980235) (lf 13758980235)) (node (lf 7449960491) (lf 1062939682751217700) (lf 7449960491) (lf 7449960491)) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (node (lf 16443187365) (lf 954873083708735560) (lf 16443187365) (lf 16443187365)) (node (lf 729111) (lf 1099000916034355242) (lf 729111) (lf 729111)) (node (lf 132507057856689) (lf 1153029267886997542) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 149536802717708) (lf 107213927677976) (lf 149536802717708) (lf 149536802717708)) (node (lf 16711622809) (lf 7600923349557583544374) (lf 16711622809) (lf 16711622809)) (node (lf 1843423) (lf 87970057519112) (lf 1843423) (lf 1843423)) (node (lf 1117028513516142774) (lf 1062953972912341052) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 7969822186296669536392) (lf 900819985864507427) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7822338331541218279556) (lf 9298113886230101524552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 882793497424855054) (lf 7047274567) (lf 7047274567)) (lf 3162371)) (node (node (lf 15637880997) (lf 116558433779736) (lf 15637880997) (lf 15637880997)) (node (lf 112713566560397) (lf 1004407180038225934) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930661) (lf 828760198708920370) (lf 68727060930661) (lf 68727060930661)) (lf 3326257))) (node (node (node (lf 1677795333) (lf 3342697) (lf 1677795333) (lf 1677795333)) (node (lf 93694038668630720082395158) (lf 1117024660526923888) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023623) (lf 1004410480989077554) (lf 2023623) (lf 2023623)) (node (lf 7852679219) (lf 1071971071932874794) (lf 7852679219) (lf 7852679219))) (node (node (lf 1243039678052057092) (lf 1080971123154092056) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362592311) (lf 8855355989767643299894) (lf 4362592311) (lf 4362592311)) (node (lf 9445746397715736690848) (lf 936849886690082824) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 9187586568371679461560) (lf 1153029269497610302) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15100813465) (lf 1080971125167358006) (lf 15100813465) (lf 15100813465)) (node (lf 1646665) (lf 9150593983432754987092) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 936846588557803534) (lf 66528037642343) (lf 66528037642343)) (lf 3383707)) (node (node (lf 11611234443) (lf 8855301930079440338968) (lf 11611234443) (lf 11611234443)) (node (lf 12322920480632667160590) (lf 116010289201200) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507057823917) (lf 114362363936836) (lf 132507057823917) (lf 132507057823917)) (lf 3277117))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 90117) (lf 90117)) (node (lf 97318390292621) (lf 8265042148516679974936) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967695) (lf 14161674400) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307497500845) (lf 129756332032108) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 110511187370119) (lf 3342701) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015777091763) (lf 112162400469046) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288981) (lf 1044957721445335096) (lf 6510288981) (lf 6510288981)) (node (lf 16443662515) (lf 1153055656434892842) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220755) (lf 1409091) (lf 1220755) (lf 1220755)) (node (lf 12886466742) (lf 8855364996966898057270) (lf 12886466742) (lf 12886466742)) (node (lf 942183) (lf 936856483759947784) (lf 942183) (lf 942183)) (node (lf 1007731) (lf 1153049060707205182) (lf 1007731) (lf 1007731))) (node (node (lf 319523) (lf 900825489529700416) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 9298276037806919712880) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 1062927584633257998) (lf 66528037642313) (lf 66528037642313)) (lf 3293453))) (node (node (node (lf 1335435) (lf 3424585) (lf 1335435) (lf 1335435)) (node (lf 7583834161) (lf 9150539907251877609496) (lf 7583834161) (lf 7583834161)) (node (lf 123709085556937) (lf 140751649669156) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080995317913796814) (lf 936845490522554404) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13624500363) (lf 3277173) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651826838) (lf 116561655005256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272217) (lf 140752455188542) (lf 15101272217) (lf 15101272217)) (node (lf 16712114419) (lf 1071971072335527984) (lf 16712114419) (lf 16712114419))) (node (node (lf 450583) (lf 136350985904248) (lf 450583) (lf 450583)) (node (lf 141300197695649) (lf 7600977398250670227520) (lf 141300197695649) (lf 141300197695649)) (node (lf 1990819) (lf 936838891842076684) (lf 1990819) (lf 1990819)) (node (lf 139105067245805) (lf 140753327751276) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11611185285) (lf 1135019269370642508) (lf 11611185285) (lf 11611185285)) (node (lf 7969930299079227113608) (lf 140751649439752) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 936845489448812564) (lf 136905372803273) (lf 136905372803273)) (lf 3473689))) (node (node (node (lf 9463472261) (lf 3473749) (lf 9463472261) (lf 9463472261)) (node (lf 1990835) (lf 16644407416) (lf 1990835) (lf 1990835)) (node (lf 64327135043605) (lf 1004407181917274154) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 1153049058962374692) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9597698182) (lf 3473789) (lf 9597698182) (lf 9597698182)) (node (lf 136902151184567) (lf 131955623329876) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056415) (lf 140753461993582) (lf 2056415) (lf 2056415)) (node (lf 991351) (lf 8781505964177399201848) (lf 991351) (lf 991351))) (node (node (lf 88520954929301) (lf 15033172003) (lf 88520954929301) (lf 88520954929301)) (node (lf 46734412128261) (lf 9298276011418640646208) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241445) (lf 1044949472155336716) (lf 15638241445) (lf 15638241445)) (lf 141304224555201)) (node (node (lf 15637733541) (lf 927836091439497240) (lf 15637733541) (lf 15637733541)) (node (lf 59928551710789) (lf 1071979316256817164) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 114360619106346) (lf 15906726059) (lf 15906726059)) (lf 3211559))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 134152768077972) (lf 1117004869317623884) (lf 134152768077972) (lf 134152768077972)) (node (lf 1777875) (lf 122607358148656) (lf 1777875) (lf 1777875)) (node (lf 141303419314353) (lf 1153052357631524902) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1812111379) (lf 878301993096364056) (lf 1812111379) (lf 1812111379)) (node (lf 12752142506) (lf 9298023804341949300790) (lf 12752142506) (lf 12752142506)) (node (lf 193520556802136) (lf 1098966279136378888) (lf 193520556802136) (lf 193520556802136)) (node (lf 13872496543863466164312) (lf 127557308317756) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805747853) (lf 918841538581725238) (lf 10805747853) (lf 10805747853)) (node (lf 5302198343) (lf 9298276015816687157320) (lf 5302198343) (lf 5302198343)) (node (lf 6912794663) (lf 1098966279539032078) (lf 6912794663) (lf 6912794663)) (lf 3252619)) (node (node (lf 15637880969) (lf 7379517368183718068248) (lf 15637880969) (lf 15637880969)) (node (lf 130305886822541) (lf 140752454795278) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788193594314408036) (lf 114361558630456) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309875)))) (node (node (node (node (lf 548871) (lf 3547567) (lf 548871) (lf 548871)) (node (lf 130303739125901) (lf 7600977376260437671960) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405532684431) (lf 17181597856) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855504637150434525356) (lf 1062977066146562152) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13490004101) (lf 3309935) (lf 13490004101) (lf 13490004101)) (node (lf 105015777091751) (lf 131953610063926) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 122608297689148) (lf 6510288969) (lf 6510288969)) (node (lf 9224480056519836713138) (lf 1153022671488221232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295441557) (lf 100067101401142) (lf 14295441557) (lf 14295441557)) (node (lf 35738356228145) (lf 8855392018564662329398) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925349) (lf 1071971069651173384) (lf 1925349) (lf 1925349)) (node (lf 2072827) (lf 1062963874422947908) (lf 2072827) (lf 2072827))) (node (node (lf 1368227) (lf 954870336271843392) (lf 1368227) (lf 1368227)) (node (lf 12101532535098123517960) (lf 1004392885984198664) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13282196226605860044872) (lf 1153029266276384782) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3440913))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132504104607917) (lf 9298167903037351002136) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008921229322191048) (lf 1004403883113906214) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 131957436235982) (lf 114360215633956) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5167489029) (lf 3408249) (lf 5167489029) (lf 5167489029)) (node (lf 66524279136281) (lf 138551887888456) (lf 66524279136281) (lf 66524279136281)) (node (lf 9150593986187708924056) (lf 129756533751916) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 139104933028069) (lf 1153051258790969392) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159251) (lf 12214255651) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231119008) (lf 9298077853035035983936) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852597349) (lf 936842190377009164) (lf 7852597349) (lf 7852597349)) (node (lf 139105000128748) (lf 1153052362060709992) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1324114369164140578) (lf 1117009266760155220) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8560262142083443753096) (lf 1004392886252634124) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063176) (lf 936856484565254164) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408159))) (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (node (lf 12416606373) (lf 927841590339813430) (lf 12416606373) (lf 12416606373)) (node (lf 134704470204565) (lf 122609506533418) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 936842192121839654) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13825597574) (lf 3408255) (lf 13825597574) (lf 13825597574)) (node (lf 1581241) (lf 136354475212896) (lf 1581241) (lf 1581241)) (node (lf 137453853360330) (lf 1152998479547695112) (lf 137453853360330) (lf 137453853360330)) (node (lf 974951) (lf 1153029269094957112) (lf 974951) (lf 974951))) (node (node (lf 101715631349909) (lf 16643981347) (lf 101715631349909) (lf 101715631349909)) (node (lf 117111747322053) (lf 9298077857433082495048) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 1153049057351761932) (lf 16443547845) (lf 16443547845)) (lf 141303419248833)) (node (node (lf 12416508041) (lf 1116987275789402136) (lf 12416508041) (lf 12416508041)) (node (lf 12249052438445024641036) (lf 122606285078542) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846250155) (lf 855780696961564720) (lf 16846250155) (lf 16846250155)) (lf 3162411))) (node (node (node (lf 10134610055) (lf 3260771) (lf 10134610055) (lf 10134610055)) (node (lf 34638441930803) (lf 1008922876307046484) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777815) (lf 116012436815920) (lf 1777815) (lf 1777815)) (node (lf 8892402629997261095088) (lf 1062942977796046890) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013707411) (lf 900827138058944536) (lf 12013707411) (lf 12013707411)) (node (lf 137451705614506) (lf 8265042165009354391606) (lf 137451705614506) (lf 137451705614506)) (node (lf 123709622460577) (lf 936839991085285384) (lf 123709622460577) (lf 123709622460577)) (node (lf 141303956300021) (lf 140753058463804) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1310860) (lf 954863182198259747) (lf 1310860) (lf 1310860)) (node (lf 98531217785703672605851654) (lf 9150666036628746534988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 936839991487938574) (lf 15638257831) (lf 15638257831)) (lf 3318163)) (node (node (lf 1044936279761125512) (lf 8264961083723387158552) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1062962225558880396) (lf 1004410478975811604) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091627) (lf 140749837697080) (lf 139104396091627) (lf 139104396091627)) (lf 3211577)))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 9150503878454858579992) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 1004399484933111844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 1099008062188847212) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 3441009) (lf 1006739467) (lf 1006739467)) (node (lf 105015642841239) (lf 112163071557696) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973286937) (lf 129757338239036) (lf 5973286937) (lf 5973286937)) (node (lf 68727329415253) (lf 936853187909369904) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14295408773) (lf 116559776604244) (lf 14295408773) (lf 14295408773)) (node (lf 106115691389105) (lf 9150593966940080570422) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 1153051256106614792) (lf 1925351) (lf 1925351)) (node (lf 68727329366077) (lf 1153049061109858372) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 160531180961796) (lf 1135014321366990912) (lf 160531180961796) (lf 160531180961796)) (node (lf 114912455614601) (lf 122604673794056) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 1098992667818098702) (lf 136904835915977) (lf 136904835915977)) (lf 3195157))) (node (node (node (lf 2483101701) (lf 3359055) (lf 2483101701) (lf 2483101701)) (node (lf 1378131176212152338) (lf 12215222326) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1080987069898653896) (lf 1071979318001647654) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946225) (lf 1153025969217847332) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11610988677) (lf 3506553) (lf 11610988677) (lf 11610988677)) (node (lf 1405189058262908952) (lf 136353133035596) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 680011) (lf 1062977070374420584) (lf 680011) (lf 680011)) (node (lf 16712114405) (lf 140749434224690) (lf 16712114405) (lf 16712114405))) (node (node (lf 31337759301653) (lf 13087801408) (lf 31337759301653) (lf 31337759301653)) (node (lf 1614019) (lf 8265096213702441074752) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 7010591487311040937996) (lf 7315693637) (lf 7315693637)) (node (lf 210014909087806) (lf 1153055660998295662) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 12282290311) (lf 1080987068958376032) (lf 12282290311) (lf 12282290311)) (node (lf 5167996939) (lf 1004403881369075724) (lf 5167996939) (lf 5167996939)) (node (lf 7315742795) (lf 1153051256911921172) (lf 7315742795) (lf 7315742795)) (lf 3522847))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 16443138213) (lf 1116992774689718326) (lf 16443138213) (lf 16443138213)) (node (lf 1098995421161226388) (lf 1071972721200316458) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507191877809) (lf 1062940778772791334) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288457225) (lf 3539327) (lf 3288457225) (lf 3288457225)) (node (lf 2039993) (lf 138555109113976) (lf 2039993) (lf 2039993)) (node (lf 6241820749) (lf 1152999579059339272) (lf 6241820749) (lf 6241820749)) (node (lf 16712130743) (lf 1153051259327840312) (lf 16712130743) (lf 16712130743))) (node (node (lf 6789122479188201341064) (lf 864791188308672547) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125908377247941) (lf 8265096218100487585864) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 738678309348737038) (lf 1892455) (lf 1892455)) (lf 1157563658807279808)) (node (node (lf 11879620745) (lf 109961363914776) (lf 11879620745) (lf 11879620745)) (node (lf 130306155323595) (lf 1004399483456716814) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930667) (lf 1071953479075741744) (lf 68727060930667) (lf 68727060930667)) (lf 3178801))) (node (node (node (lf 7305658333200028598407) (lf 3228009) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424767508519) (lf 1080987067414872160) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827015) (lf 1099000916437008432) (lf 1827015) (lf 1827015)) (node (lf 1990771) (lf 1153029268155433002) (lf 1990771) (lf 1990771))) (node (node (lf 46730922074117) (lf 927831143637172248) (lf 46730922074117) (lf 46730922074117)) (node (lf 21207416893) (lf 7600977392753112088630) (lf 21207416893) (lf 21207416893)) (node (lf 1013431976446263456) (lf 936845488643506184) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 9445854497302812360920) (lf 140753461166140) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 157234323734542) (lf 1008906378532012067) (lf 157234323734542) (lf 157234323734542)) (node (lf 15503843527) (lf 9150666037728258162766) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 792711603769704462) (lf 15503777959) (lf 15503777959)) (lf 3482023)) (node (node (lf 163834346430498) (lf 7527136356769936703512) (lf 163834346430498) (lf 163834346430498)) (node (lf 1504245711217672206) (lf 140751649538068) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 130307900154029) (lf 17181179964) (lf 130307900154029) (lf 130307900154029)) (lf 3178813)))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 1138823) (lf 1138823)) (node (lf 1062946280693907596) (lf 9150512885654113337368) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178595533) (lf 122609506484260) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211023) (lf 140753864228980) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 3539313) (lf 11476770955) (lf 11476770955)) (node (lf 7010591510958326464662) (lf 131954281152576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885013) (lf 17181696060) (lf 16711885013) (lf 16711885013)) (node (lf 13724936103172250681444) (lf 936856486444302384) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 204823) (lf 123158389948512) (lf 204823) (lf 204823)) (node (lf 141300197744817) (lf 7822320312737077985344) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990891) (lf 1152999579327774732) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675216444) (lf 1071984268622545000) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1417381) (lf 1135017070347386952) (lf 1417381) (lf 1417381)) (node (lf 128106595131529) (lf 122609506254856) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 1153051256509267982) (lf 16175145189) (lf 16175145189)) (lf 3326229))) (node (node (node (lf 4630618117) (lf 3539279) (lf 4630618117) (lf 4630618117)) (node (lf 1499315) (lf 13825835086) (lf 1499315) (lf 1499315)) (node (lf 1728707) (lf 950357389318963242) (lf 1728707) (lf 1728707)) (node (lf 1657386792662171696) (lf 1062963872275464228) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 12416639129) (lf 131955220676686) (lf 12416639129) (lf 12416639129)) (node (lf 614427) (lf 1071986468652433516) (lf 614427) (lf 614427)) (node (lf 16980549845) (lf 1062950674377441336) (lf 16980549845) (lf 16980549845))) (node (node (lf 10330573028832560988180) (lf 13691805772) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 46734412161093) (lf 9150593972437638709312) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 140746884087820) (lf 6778560549) (lf 6778560549)) (lf 141304224751841)) (node (node (lf 1035927981061849222) (lf 1135043458626453624) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772278987) (lf 1004410478438940684) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 1098968479770247204) (lf 7181262891) (lf 7181262891)) (lf 3260709))) (node (node (node (lf 4764803079) (lf 3440993) (lf 4764803079) (lf 4764803079)) (node (lf 16443187349) (lf 1008916279237279816) (lf 16443187349) (lf 16443187349)) (node (lf 974919) (lf 140751649718314) (lf 974919) (lf 974919)) (node (lf 141303419347153) (lf 1071971071664439334) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 149536802717704) (lf 10200834072) (lf 149536802717704) (lf 149536802717704)) (node (lf 12819259563) (lf 7822284278442500816950) (lf 12819259563) (lf 12819259563)) (node (lf 1827023) (lf 114359947821064) (lf 1827023) (lf 1827023)) (node (lf 2039929) (lf 140750239547452) (lf 2039929) (lf 2039929))) (node (node (lf 7969822190145161576584) (lf 900819985864613942) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8412634141899923931268) (lf 8855446071655795523656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 114359947870222) (lf 7047274535) (lf 7047274535)) (lf 3187075)) (node (node (lf 15637717129) (lf 123155503644696) (lf 15637717129) (lf 15637717129)) (node (lf 130305886871693) (lf 122609506304014) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722662989) (lf 114361155977266) (lf 62129722662989) (lf 62129722662989)) (lf 3162419))) (node (node (node (lf 4899020805) (lf 3178861) (lf 4899020805) (lf 4899020805)) (node (lf 93696104730989123407855654) (lf 1135039059036438640) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1630359) (lf 122607895019576) (lf 1630359) (lf 1630359)) (node (lf 7986896947) (lf 140751448391722) (lf 7986896947) (lf 7986896947))) (node (node (lf 1243039678253408260) (lf 1116999920173121560) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 4362592311) (lf 9150503894947532996662) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 114358336585736) (lf 843877) (lf 843877)) (node (lf 9445854497302006923448) (lf 1044949475510779966) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 15101075617) (lf 1135007169977434147) (lf 15101075617) (lf 15101075617)) (node (lf 57729259987013) (lf 9150666041026793046100) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 1153019370671587342) (lf 66527500755017) (lf 66527500755017)) (lf 3178761)) (node (node (lf 15772000427) (lf 9298023787849274884120) (lf 15772000427) (lf 15772000427)) (node (lf 114912858300615) (lf 122607358967856) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091597) (lf 1044942876427747396) (lf 139104396091597) (lf 139104396091597)) (lf 3326269))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 155653) (lf 155653)) (node (lf 130304007577771) (lf 8855337958876459368472) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405532717255) (lf 14966980768) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127393965) (lf 130855843659886) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13490004103) (lf 3162479) (lf 13490004103) (lf 13490004103)) (node (lf 101717107957927) (lf 113261912113206) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 1071979319209607224) (lf 5973385289) (lf 5973385289)) (node (lf 16846348531) (lf 936846590839504944) (lf 16846348531) (lf 16846348531))) (node (node (lf 14295408787) (lf 1597612) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 9150512902146787754038) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 1153029265873731592) (lf 942187) (lf 942187)) (node (lf 1007723) (lf 1153051259730493502) (lf 1007723) (lf 1007723))) (node (node (lf 352291) (lf 900827140743299136) (lf 352291) (lf 352291)) (node (lf 12101532535098123534404) (lf 1004379691844468744) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13282196226605860044900) (lf 140747018305550) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3326221))) (node (node (node (lf 1597579) (lf 3457353) (lf 1597579) (lf 1597579)) (node (lf 167133284139057) (lf 9298113859841822457880) (lf 167133284139057) (lf 167133284139057)) (node (lf 132505178579145) (lf 140752454975524) (lf 132505178579145) (lf 132505178579145)) (node (lf 131957436268774) (lf 1153018272636338212) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 909820592747806859) (lf 3342709) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1515577) (lf 123158724870216) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 116012436979780) (lf 16711885001) (lf 16711885001)) (node (lf 139104664576213) (lf 1098992670099800112) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268893331) (lf 136350985551939) (lf 10268893331) (lf 10268893331)) (node (lf 141300197630113) (lf 8265060184905422045248) (lf 141300197630113) (lf 141300197630113)) (node (lf 8929278100447367282850) (lf 1153011673955860492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224719085) (lf 140753461969006) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15369347237) (lf 1135020368882270286) (lf 15369347237) (lf 15369347237)) (node (lf 8560226109437932765320) (lf 1004380791624548364) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712081641) (lf 1062930883168141332) (lf 16712081641) (lf 16712081641)) (lf 3490073))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (node (lf 16308920467) (lf 16912842876) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 950367284923760682) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 1153051257985663012) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 113259295359110) (lf 3506557) (lf 113259295359110) (lf 113259295359110)) (node (lf 12416639129) (lf 136353669906516) (lf 12416639129) (lf 12416639129)) (node (lf 1728715) (lf 140753462091886) (lf 1728715) (lf 1728715)) (node (lf 8121147447) (lf 9002866893062316474424) (lf 8121147447) (lf 8121147447))) (node (node (lf 84122774184073) (lf 15033172035) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681079912863791333380) (lf 7822338331533634011208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 1062963870664851468) (lf 16443613413) (lf 16443613413)) (lf 141303956250849)) (node (node (lf 12416589991) (lf 954857689203769368) (lf 12416589991) (lf 12416589991)) (node (lf 59929625468997) (lf 1099000914021089292) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846282987) (lf 1062942981286101034) (lf 16846282987) (lf 16846282987)) (lf 3227943))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 134152365310100) (lf 954876382243618894) (lf 134152365310100) (lf 134152365310100)) (node (lf 1827033) (lf 1004407182319927344) (lf 1827033) (lf 1827033)) (node (lf 132506789224625) (lf 936845490925207594) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3422724115) (lf 878307490654584856) (lf 3422724115) (lf 3422724115)) (node (lf 16778772658) (lf 7527172402059630149686) (lf 16778772658) (lf 16778772658)) (node (lf 23623114844) (lf 140748226887688) (lf 23623114844) (lf 23623114844)) (node (lf 13872496543863466033208) (lf 129756331606076) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10738630796) (lf 927841584031383587) (lf 10738630796) (lf 10738630796)) (node (lf 6912811079) (lf 8855446073854818779212) (lf 6912811079) (lf 6912811079)) (node (lf 16040927463) (lf 140748226936846) (lf 16040927463) (lf 16040927463)) (lf 3260675)) (node (node (lf 828759099600830600) (lf 7527091320773662916632) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1062963875027697860) (lf 950352989795991572) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13429734148749317144652) (lf 1062950677867495480) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3359031)))) (node (node (node (node (lf 155659) (lf 3178821) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 7822338305145354944536) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297862) (lf 17181696160) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368015970476) (lf 1099005863165591656) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13490135177) (lf 3342703) (lf 13490135177) (lf 13490135177)) (node (lf 105015777091735) (lf 136351656640566) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120967257) (lf 14966980668) (lf 8120967257) (lf 8120967257)) (node (lf 2007157) (lf 114361020940336) (lf 2007157) (lf 2007157))) (node (node (lf 10268876933) (lf 107214598930486) (lf 10268876933) (lf 10268876933)) (node (lf 35738222010417) (lf 9150539923744552026166) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990885) (lf 1098992667415445512) (lf 1990885) (lf 1990885)) (node (lf 2056435) (lf 1071971073677705284) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 1008911880586788928) (lf 1400995) (lf 1400995)) (node (lf 114912455614661) (lf 950352988990685192) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196226605860028488) (lf 1044949472289554446) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3457297))) (node (node (node (lf 1089541) (lf 3440973) (lf 1089541) (lf 1089541)) (node (lf 16174817457) (lf 9150666008041444212760) (lf 16174817457) (lf 16174817457)) (node (lf 1080978823360118984) (lf 122606687060006) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 131407344877774) (lf 1062939679261163556) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1207006482449645572) (lf 3424633) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 66524816023577) (lf 113263388508236) (lf 66524816023577) (lf 66524816023577)) (node (lf 761931) (lf 129757339058284) (lf 761931) (lf 761931)) (node (lf 139104933028053) (lf 1153052358302613552) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159239) (lf 12214362166) (lf 12282159239) (lf 12282159239)) (node (lf 1153027619828400288) (lf 7822347334334842257472) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7047258181) (lf 792710504258076684) (lf 7047258181) (lf 7047258181)) (node (lf 140754468897004) (lf 1153055660595642472) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 1324114368157466630) (lf 1117009268907638868) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1663051) (lf 1004393985764278284) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1153029266679037972) (lf 1925227) (lf 1925227)) (lf 3440927))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (node (lf 12416606357) (lf 954863188104085558) (lf 12416606357) (lf 12416606357)) (node (lf 1098997070630109380) (lf 1044951123436044330) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507192074417) (lf 936845490656772134) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 113259295359110) (lf 3441023) (lf 113259295359110) (lf 113259295359110)) (node (lf 12953526425) (lf 138553498501216) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 720654014831771656) (lf 6510321749) (lf 6510321749)) (node (lf 974903) (lf 1062963873617641528) (lf 974903) (lf 974903))) (node (node (lf 119307817394325) (lf 16644595832) (lf 119307817394325) (lf 119307817394325)) (node (lf 125907840344261) (lf 7822347338732888768584) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 1153051256375050252) (lf 16443547813) (lf 16443547813)) (lf 1157563659344281824)) (node (node (lf 15637880999) (lf 1135001674298916888) (lf 15637880999) (lf 15637880999)) (node (lf 12249124496039062568972) (lf 1004392886386851854) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15772246187) (lf 882802294725836848) (lf 15772246187) (lf 15772246187)) (lf 3195179))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 31339772796967) (lf 1080980470345105492) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728711) (lf 122609506582576) (lf 1728711) (lf 1728711)) (node (lf 9445818464107209818288) (lf 140748897353770) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 945853788350218387) (lf 918823944382414872) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 21206925373) (lf 8855337975369133785142) (lf 21206925373) (lf 21206925373)) (node (lf 141302345441441) (lf 936842190108573704) (lf 141302345441441) (lf 141302345441441)) (node (lf 141303956283625) (lf 1071986461069115452) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1212556) (lf 954863187500105782) (lf 1212556) (lf 1212556)) (node (lf 13893181639) (lf 9298239989218691383372) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 1153012773601722382) (lf 16577847527) (lf 16577847527)) (lf 3326211)) (node (node (lf 1044936280432230536) (lf 8855256894083166552088) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1062963875027648652) (lf 122609506353172) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507057873101) (lf 104464342564924) (lf 132507057873101) (lf 132507057873101)) (lf 3227961)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 792728653582860428) (lf 9298077831044803428376) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8781650092016033906830) (lf 950360687451242532) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211051) (lf 140753327358060) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885787659) (lf 3457393) (lf 2885787659) (lf 2885787659)) (node (lf 135802505322675) (lf 113262583201856) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901657) (lf 130856849883196) (lf 8120901657) (lf 8120901657)) (node (lf 68727597867093) (lf 8707718983484380266544) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1745045) (lf 116561320181844) (lf 1745045) (lf 1745045)) (node (lf 106115691389089) (lf 9298167919530025418806) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990887) (lf 1153055654153191432) (lf 1990887) (lf 1990887)) (node (lf 68726792364093) (lf 1153051260133146692) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 160535408844834) (lf 918844288233209928) (lf 160535408844834) (lf 160535408844834)) (node (lf 119311039013061) (lf 1004407179635572744) (lf 119311039013061) (lf 119311039013061)) (node (lf 16712016103) (lf 140751448162318) (lf 16712016103) (lf 16712016103)) (lf 3227925))) (node (node (node (lf 4630585349) (lf 3408207) (lf 4630585349) (lf 4630585349)) (node (lf 1378164161762451490) (lf 12886310976) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 1728595) (lf 140751649685542) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 936856485638996004) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13758472325) (lf 3539321) (lf 13758472325) (lf 13758472325)) (node (lf 1405189058732695576) (lf 138552156323916) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1007699) (lf 1071984269629177960) (lf 1007699) (lf 1007699)) (node (lf 16712114389) (lf 140751448457266) (lf 16712114389) (lf 16712114389))) (node (node (lf 31337759285257) (lf 13423108168) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 8855392024062220468288) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1153022669072302092) (lf 7315693605) (lf 7315693605)) (lf 210014640652350)) (node (node (lf 15503646887) (lf 1135030262339436640) (lf 15503646887) (lf 15503646887)) (node (lf 13893214411) (lf 122604942229516) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 792723705108496420) (lf 7315742763) (lf 7315742763)) (lf 3178789))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 16443138197) (lf 1135007173199233078) (lf 16443138197) (lf 16443138197)) (node (lf 729159) (lf 1071979318270083114) (lf 729159) (lf 729159)) (node (lf 141303419347177) (lf 140748628918310) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3288440841) (lf 94568200822808) (lf 3288440841) (lf 3288440841)) (node (lf 16711622809) (lf 7379562420672666271798) (lf 16711622809) (lf 16711622809)) (node (lf 8389369941) (lf 936830095480487944) (lf 8389369941) (lf 8389369941)) (node (lf 16577880247) (lf 1153052358839484472) (lf 16577880247) (lf 16577880247))) (node (node (lf 7969714099905612644488) (lf 864791194952532022) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 117111747289221) (lf 8855392028460266979400) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 792721504877281294) (lf 7449944167) (lf 7449944167)) (lf 1157561459784024256)) (node (node (lf 15637815461) (lf 112160387203096) (lf 15637815461) (lf 15637815461)) (node (lf 114912724082829) (lf 1004403881503293454) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722712141) (lf 1098975076840013872) (lf 62129722712141) (lf 62129722712141)) (lf 3211569))) (node (node (node (lf 1122313) (lf 3260777) (lf 1122313) (lf 1122313)) (node (lf 30239992635415) (lf 1117015864433901664) (lf 30239992635415) (lf 30239992635415)) (node (lf 2023647) (lf 140751649767472) (lf 2023647) (lf 2023647)) (node (lf 7986913395) (lf 1044949474168602666) (lf 7986913395) (lf 7986913395))) (node (node (lf 1243006692703223812) (lf 927825091357073432) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 173731159212093) (lf 7822338321638029361206) (lf 173731159212093) (lf 173731159212093)) (node (lf 1153045214564909216) (lf 1153018270757289992) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 9445854497302812360888) (lf 140753863868476) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 157234323701774) (lf 1008906378532118582) (lf 157234323701774) (lf 157234323701774)) (node (lf 13893165191) (lf 9298276019115222040654) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 936845489046159374) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3514795)) (node (node (lf 1342130965958639626) (lf 7600923333064909127704) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1504262753983479822) (lf 122606553661476) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 139104396091621) (lf 114361961283646) (lf 139104396091621) (lf 139104396091621)) (lf 3195197)))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 9298086838244058185752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573321) (lf 1044957720103157796) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503521126143666995278) (lf 936842191987621924) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13624254603) (lf 3178869) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925158) (lf 136352327729216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368537) (lf 116012436930622) (lf 14564368537) (lf 14564368537)) (node (lf 13724936101522781798484) (lf 1153029268558086192) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3691192343) (lf 131952939393136) (lf 3691192343) (lf 3691192343)) (node (lf 141300197744801) (lf 8265042170506912530496) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925315) (lf 87970325954572) (lf 1925315) (lf 1925315)) (node (lf 14020088513050138345532) (lf 140753059315816) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15369347237) (lf 954875284275494988) (lf 15369347237) (lf 15369347237)) (node (lf 128107668971721) (lf 1062972116733624328) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899593) (lf 1153052356020912142) (lf 136904835899593) (lf 136904835899593)) (lf 3375385))) (node (node (node (lf 2483200005) (lf 3375445) (lf 2483200005) (lf 2483200005)) (node (lf 12282388627) (lf 14228488276) (lf 12282388627) (lf 12282388627)) (node (lf 1990867) (lf 950360687853895722) (lf 1990867) (lf 1990867)) (node (lf 1657386792662138928) (lf 1071971071530221604) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 122891) (lf 3391869) (lf 122891) (lf 122891)) (node (lf 16711622839) (lf 136353267253326) (lf 16711622839) (lf 16711622839)) (node (lf 1007643) (lf 1099008066416705644) (lf 1007643) (lf 1007643)) (node (lf 16443547861) (lf 140749836877880) (lf 16443547861) (lf 16443547861))) (node (node (lf 84628054252196339615170568) (lf 13825761358) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 42336097181701) (lf 9298167925027583557696) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906709733) (lf 936853185493450764) (lf 15906709733) (lf 15906709733)) (lf 141304224751809)) (node (node (lf 11879637157) (lf 11543969816) (lf 11879637157) (lf 11879637157)) (node (lf 13893197963) (lf 116012436520972) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 140748495519780) (lf 16040960235) (lf 16040960235)) (lf 3309861))) (node (node (node (lf 2617368583) (lf 3473761) (lf 2617368583) (lf 2617368583)) (node (lf 16443023509) (lf 1080973873275338824) (lf 16443023509) (lf 16443023509)) (node (lf 581655) (lf 140752455024682) (lf 581655) (lf 581655)) (node (lf 141303419347121) (lf 140751448358950) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 149536802701320) (lf 10939990040) (lf 149536802701320) (lf 149536802701320)) (node (lf 16845889715) (lf 8265006136212335362102) (lf 16845889715) (lf 16845889715)) (node (lf 1843297) (lf 1044923083607834632) (lf 1843297) (lf 1843297)) (node (lf 66528440295481) (lf 114362363183164) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7969822190145161560200) (lf 900827140072210486) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8412670170696942895236) (lf 9150593976835685220424) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 1044923084010487822) (lf 7449927751) (lf 7449927751)) (lf 3195139)) (node (node (lf 12416589961) (lf 131951596797976) (lf 12416589961) (lf 12416589961)) (node (lf 130306155323589) (lf 1044957718626762766) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930637) (lf 140749435043890) (lf 68727060930637) (lf 68727060930637)) (lf 3195187))) (node (node (node (lf 4899151881) (lf 3195245) (lf 4899151881) (lf 4899151881)) (node (lf 93696104730989123407855638) (lf 1135043457082949752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023575) (lf 950363987328352312) (lf 2023575) (lf 2023575)) (node (lf 8255332403) (lf 1153049059365027882) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268876947) (lf 1135014318682636312) (lf 10268876947) (lf 10268876947)) (node (lf 532543) (lf 9298077847537477845046) (lf 532543) (lf 532543)) (node (lf 876645) (lf 1062924286098374664) (lf 876645) (lf 876645)) (node (lf 9445854496202495295672) (lf 1062963874020294718) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 123708011454617) (lf 1135007172595253302) (lf 123708011454617) (lf 123708011454617)) (node (lf 40136939708425) (lf 9298239993616737894484) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642341) (lf 936849887092736014) (lf 66528037642341) (lf 66528037642341)) (lf 3293449)) (node (node (lf 15771984011) (lf 7527172385566955733016) (lf 15771984011) (lf 15771984011)) (node (lf 131405666967755) (lf 122607895838776) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091565) (lf 1062957274937262148) (lf 139104396091565) (lf 139104396091565)) (lf 3350935))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 90119) (lf 90119)) (node (lf 95119232770189) (lf 9150485864056349065240) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813078204559) (lf 127558315409512) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368016167116) (lf 134154378543220) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10268778629) (lf 3211631) (lf 10268778629) (lf 10268778629)) (node (lf 101717107957911) (lf 116560447045686) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901717) (lf 140751649833016) (lf 8120901717) (lf 8120901717)) (node (lf 16577880243) (lf 7010591507102250238000) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876933) (lf 100067101294627) (lf 10268876933) (lf 10268876933)) (node (lf 35738356260921) (lf 9298086854736732602422) (lf 35738356260921) (lf 35738356260921)) (node (lf 106994141370981130044981282) (lf 1044949471886901256) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980599027) (lf 1153052359242137662) (lf 16980599027) (lf 16980599027))) (node (node (lf 417827) (lf 918841539252813888) (lf 417827) (lf 417827)) (node (lf 12101460469257547055112) (lf 1004380791356112904) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13282160193960349040712) (lf 1153025967741452302) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375377))) (node (node (node (lf 1335443) (lf 3490121) (lf 1335443) (lf 1335443)) (node (lf 12953460909) (lf 8855446045267516456984) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353741) (lf 950352991003951142) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080995317913796814) (lf 7010591500505180471332) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 35737953558553) (lf 131954818023496) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564270233) (lf 1062972120760156228) (lf 14564270233) (lf 14564270233)) (node (lf 16980549875) (lf 140751448440880) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268893319) (lf 138550009159804) (lf 10268893319) (lf 10268893319)) (node (lf 869299194036617376) (lf 8855355995265201438784) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876069) (lf 936839991353720844) (lf 1876069) (lf 1876069)) (node (lf 140754468946164) (lf 8781713156148537688168) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1368103) (lf 1008922875703066708) (lf 1368103) (lf 1368103)) (node (lf 8560262138234951729288) (lf 1004384090159480844) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145161) (lf 140747420958740) (lf 16175145161) (lf 16175145161)) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (node (lf 16308953267) (lf 900819992575541302) (lf 16308953267) (lf 16308953267)) (node (lf 102762089264516544363790356) (lf 1004410480452206634) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107185) (lf 1153052357497307172) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 113259295359110) (lf 3359103) (lf 113259295359110) (lf 113259295359110)) (node (lf 16711622839) (lf 138552693194836) (lf 16711622839) (lf 16711622839)) (node (lf 2056403) (lf 630578718649188360) (lf 2056403) (lf 2056403)) (node (lf 974963) (lf 1153025970560024632) (lf 974963) (lf 974963))) (node (node (lf 88520954929289) (lf 15033983072) (lf 88520954929289) (lf 88520954929289)) (node (lf 97926681115941660810297348) (lf 8265060189303468556360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 1071971069919608844) (lf 15906676933) (lf 15906676933)) (lf 141303956250817)) (node (node (lf 11879637129) (lf 1008900884732313624) (lf 11879637129) (lf 11879637129)) (node (lf 59928551661581) (lf 140751649472524) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 140748898172970) (lf 16040943819) (lf 16040943819)) (lf 3309863))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (node (lf 134152767963284) (lf 1008919577772163150) (lf 134152767963284) (lf 134152767963284)) (node (lf 1777863) (lf 950367285326413872) (lf 1777863) (lf 1777863)) (node (lf 141303419117745) (lf 1153018273038991402) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3422740499) (lf 900803493189935128) (lf 3422740499) (lf 3422740499)) (node (lf 16778772650) (lf 7600959378354602573878) (lf 16778772650) (lf 16778772650)) (node (lf 23623114840) (lf 936838891573641224) (lf 23623114840) (lf 23623114840)) (node (lf 13872496543862660726840) (lf 17181573180) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10738630796) (lf 927841584031490102) (lf 10738630796) (lf 10738630796)) (node (lf 4899528711) (lf 9150593979034708475980) (lf 4899528711) (lf 4899528711)) (node (lf 16577798375) (lf 936838891976294414) (lf 16577798375) (lf 16577798375)) (lf 3285391)) (node (node (lf 1044936280432230564) (lf 7600878297068635340824) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 936861435992506508) (lf 1004396185324437524) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13429788191944845590604) (lf 1071957877122252856) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3424567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 8265060162915189489688) (lf 130304007577765) (lf 130304007577765)) (node (lf 8191291231262545068174) (lf 950352990869733412) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298226494919463764140) (lf 140753058922600) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 900803497552822404) (lf 3375473) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 135802505339063) (lf 138550679928886) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288921) (lf 127558314950716) (lf 6510288921) (lf 6510288921)) (node (lf 68727597867123) (lf 1062946276330930224) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117108257235077) (lf 112163273670732) (lf 117108257235077) (lf 117108257235077)) (node (lf 1441187619047702584) (lf 9298113876334496874550) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 140751448113160) (lf 1876163) (lf 1876163)) (node (lf 2056427) (lf 140751448604740) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 1008913531800387648) (lf 1466531) (lf 1466531)) (node (lf 110514274869385) (lf 1004396184519131144) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803303) (lf 1062963870799069198) (lf 136905372803303) (lf 136905372803303)) (lf 3522833))) (node (node (node (lf 872488965) (lf 3457357) (lf 872488965) (lf 872488965)) (node (lf 131954281685164) (lf 9298239960631389061144) (lf 131954281685164) (lf 131954281685164)) (node (lf 1080987069898670284) (lf 1004407181648838694) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1974385) (lf 140748494700580) (lf 1974385) (lf 1974385))) (node (node (lf 11610988683) (lf 3449251) (lf 11610988683) (lf 11610988683)) (node (lf 1405158271937331224) (lf 116561923440716) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1007709) (lf 130856850686062) (lf 1007709) (lf 1007709)) (node (lf 16980582645) (lf 1153055656837546032) (lf 16980582645) (lf 16980582645))) (node (node (lf 819738705199775878) (lf 13087719478) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 565315) (lf 9150512907644345892928) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 936845488911941644) (lf 7047258149) (lf 7047258149)) (node (lf 210014909153390) (lf 1153052362329145452) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 10847144912192639614982) (lf 1135023665269669972) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302231115) (lf 950352989259120652) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 1062963871201722388) (lf 7449976939) (lf 7449976939)) (lf 3473695))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (node (lf 16443187379) (lf 1008906383632629814) (lf 16443187379) (lf 16443187379)) (node (lf 972894631594852500) (lf 1044957720505810986) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419363537) (lf 1153018272770555942) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1006739465) (lf 3473791) (lf 1006739465) (lf 1006739465)) (node (lf 16711688377) (lf 136355548954736) (lf 16711688377) (lf 16711688377)) (node (lf 6510321741) (lf 639585917903945736) (lf 6510321741) (lf 6510321741)) (node (lf 16712130803) (lf 140751448506424) (lf 16712130803) (lf 16712130803))) (node (node (lf 101715631349897) (lf 16912769148) (lf 101715631349897) (lf 101715631349897)) (node (lf 112713432342661) (lf 9150512912042392404040) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 1153052355886694412) (lf 15369543845) (lf 15369543845)) (lf 1157563659344281792)) (node (node (lf 15637733513) (lf 100065759117336) (lf 15637733513) (lf 15637733513)) (node (lf 12249124504285601153036) (lf 1004393985898496014) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9224444023324234301610) (lf 114361021759536) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244331))) (node (node (node (lf 13355835527) (lf 3178857) (lf 13355835527) (lf 13355835527)) (node (lf 34638441930791) (lf 1117009267364134996) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023635) (lf 1062972119417978928) (lf 2023635) (lf 2023635)) (node (lf 9445818464106941382832) (lf 936853187506716714) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1220629) (lf 918841536568459288) (lf 1220629) (lf 1220629)) (node (lf 173731159212093) (lf 9150485880549023481910) (lf 173731159212093) (lf 173731159212093)) (node (lf 141302345375905) (lf 1153014972222357512) (lf 141302345375905) (lf 141302345375905)) (node (lf 141303956185273) (lf 1099008059235991612) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 157231907782670) (lf 954863182198366262) (lf 157231907782670) (lf 157231907782670)) (node (lf 15503794375) (lf 9150539936938691559502) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 936842190511226894) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 1044936280432214152) (lf 9150404799263056248856) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1695823) (lf 1044957719029415956) (lf 1695823) (lf 1695823)) (node (lf 132507057873069) (lf 13959954492) (lf 132507057873069) (lf 132507057873069)) (lf 3277113)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 1062946280693907620) (lf 7822347312344609701912) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912858317001) (lf 1004403882979688484) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856929871) (lf 1099009161700474990) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2885804043) (lf 3482023) (lf 2885804043) (lf 2885804043)) (node (lf 105015642742935) (lf 116561118134336) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 17180549180) (lf 15101272277) (lf 15101272277)) (node (lf 66528306045013) (lf 8781505959779352690736) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14295408773) (lf 123156846370912) (lf 14295408773) (lf 14295408773)) (node (lf 141300197744825) (lf 9298239977124063477814) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892547) (lf 639588116927201292) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675347548) (lf 1153052359644790852) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1315106069256880132) (lf 927851479636181059) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128107132035269) (lf 114358336774152) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 9003056021156922195982) (lf 15638257865) (lf 15638257865)) (lf 3277077))) (node (node (node (lf 1409392645) (lf 3440975) (lf 1409392645) (lf 1409392645)) (node (lf 11289920813158002606098) (lf 13423181896) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 696403) (lf 950356289807319082) (lf 696403) (lf 696403)) (node (lf 62129722695729) (lf 1153029267752779812) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13758734477) (lf 3187075) (lf 13758734477) (lf 13758734477)) (node (lf 12953526455) (lf 116562057658446) (lf 12953526455) (lf 12953526455)) (node (lf 679963) (lf 1099005867393450088) (lf 679963) (lf 679963)) (node (lf 139104664461525) (lf 855785088431390776) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330428896601853558792) (lf 13423370312) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1663171) (lf 9150539929242110165056) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 114358605021196) (lf 7852564549) (lf 7852564549)) (lf 1720442135784570942)) (node (node (lf 15503515783) (lf 1135039060579942512) (lf 15503515783) (lf 15503515783)) (node (lf 15772262603) (lf 950363984375562252) (lf 15772262603) (lf 15772262603)) (node (lf 8255299691) (lf 114360216453156) (lf 8255299691) (lf 8255299691)) (lf 3195173))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1006706695) (lf 1006706695)) (node (lf 12416491669) (lf 954868685662224448) (lf 12416491669) (lf 12416491669)) (node (lf 974937) (lf 1098994318964588586) (lf 974937) (lf 974937)) (node (lf 132507057856721) (lf 936856485773213734) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 149534520999944) (lf 94568201084952) (lf 149534520999944) (lf 149534520999944)) (node (lf 16711688377) (lf 7527136373262611120182) (lf 16711688377) (lf 16711688377)) (node (lf 8389369933) (lf 738678308946083848) (lf 8389369933) (lf 8389369933)) (node (lf 16577781943) (lf 114361960480828) (lf 16577781943) (lf 16577781943))) (node (node (lf 7969822190145161576596) (lf 878307492667850806) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8412670172896167502018) (lf 9150539933640156676168) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986815079) (lf 87970460172302) (lf 7986815079) (lf 7986815079)) (lf 9482761497348356702400)) (node (node (lf 12416491657) (lf 113259898847256) (lf 12416491657) (lf 12416491657)) (node (lf 130305886871749) (lf 122605076447246) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478797) (lf 140749300826160) (lf 68726792478797) (lf 68726792478797)) (lf 3244337))) (node (node (node (lf 1677795335) (lf 3309929) (lf 1677795335) (lf 1677795335)) (node (lf 34638307581975) (lf 1135030262943416416) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826967) (lf 140752455073840) (lf 1826967) (lf 1826967)) (node (lf 8255348851) (lf 1062963872678117418) (lf 8255348851) (lf 8255348851))) (node (node (lf 10182981044251920580612) (lf 954870333587488792) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 8265060179407863906358) (lf 1564735) (lf 1564735)) (node (lf 1153045214564843680) (lf 936846588155150344) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445854497302812229816) (lf 936856487383826494) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12953329817) (lf 1080963977066709046) (lf 12953329817) (lf 12953329817)) (node (lf 15503777927) (lf 8855446078252865290324) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 1153018271159943182) (lf 1908841) (lf 1908841)) (lf 3547567)) (node (node (lf 1342130965958639626) (lf 7822284261949826400280) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1504262753983447054) (lf 116009886548010) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 132507057823949) (lf 140750240350270) (lf 132507057823949) (lf 132507057823949)) (lf 3244349)))) (node (node (node (node (lf 1597575) (lf 3375433) (lf 1597575) (lf 1597575)) (node (lf 1062946280693858444) (lf 8265096191712208519192) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178595529) (lf 1062972118612672548) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192090831) (lf 1153014974101405732) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11476787339) (lf 3195253) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925142) (lf 138551351017536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 1071979319612260414) (lf 15101272265) (lf 15101272265)) (node (lf 13724936103172250566740) (lf 1044949474571255856) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 188435) (lf 131954482970736) (lf 188435) (lf 188435)) (node (lf 106115288670369) (lf 8855337980866691924032) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925283) (lf 114359947853836) (lf 1925283) (lf 1925283)) (node (lf 14020088509751603462204) (lf 1071986467645800556) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1351813) (lf 1008918477656555596) (lf 1351813) (lf 1351813)) (node (lf 128107132035209) (lf 1071979315988381704) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016101) (lf 1153055654555844622) (lf 16712016101) (lf 16712016101)) (lf 3408153))) (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (node (lf 16308953267) (lf 15033794656) (lf 16308953267) (lf 16308953267)) (node (lf 1728659) (lf 116009885728810) (lf 1728659) (lf 1728659)) (node (lf 1657386792527921200) (lf 1098992669294493732) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 122887) (lf 3416479) (lf 122887) (lf 122887)) (node (lf 12953526455) (lf 138552290541646) (lf 12953526455) (lf 12953526455)) (node (lf 12765696388744587329562) (lf 140753327775852) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 9298276040563618513108) (lf 936853188446240824) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10330573028832560988168) (lf 13826023502) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 46734143692805) (lf 9150666030031676768320) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443580645) (lf 936856484028383244) (lf 16443580645) (lf 16443580645)) (lf 141304224686305)) (node (node (lf 12416508069) (lf 819749700382408728) (lf 12416508069) (lf 12416508069)) (node (lf 8634004080183119200394) (lf 122609506287628) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 114360350670886) (lf 16846266603) (lf 16846266603)) (lf 3326245))) (node (node (node (lf 2617434119) (lf 3490145) (lf 2617434119) (lf 2617434119)) (node (lf 101167016476820) (lf 1135017068803883080) (lf 101167016476820) (lf 101167016476820)) (node (lf 974871) (lf 1004400585250062384) (lf 974871) (lf 974871)) (node (lf 132507057660081) (lf 1153049059096592422) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1204243) (lf 13087473688) (lf 1204243) (lf 1204243)) (node (lf 16845889707) (lf 8855301946572114755638) (lf 16845889707) (lf 16845889707)) (node (lf 193520556802136) (lf 1062937482117349384) (lf 193520556802136) (lf 193520556802136)) (node (lf 66528306077753) (lf 1062957271447273532) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 221203) (lf 918834384642424867) (lf 221203) (lf 221203)) (node (lf 8412670172895966150788) (lf 9298167929425630068808) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 1062937482520002574) (lf 7449927719) (lf 7449927719)) (lf 3219847)) (node (node (lf 15637881009) (lf 136349643374616) (lf 15637881009) (lf 15637881009)) (node (lf 114912724033677) (lf 1071979316391034894) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792429645) (lf 101165807665208) (lf 68726792429645) (lf 68726792429645)) (lf 3227955))) (node (node (node (lf 9740205143286557491204) (lf 3244397) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93696104703966975552176150) (lf 105565330604086) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002143725928598) (lf 1004407182856798264) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577896691) (lf 1153051258388316202) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876947) (lf 1409059) (lf 10268876947) (lf 10268876947)) (node (lf 516151) (lf 7822347328837284118582) (lf 516151) (lf 516151)) (node (lf 942181) (lf 140746615652360) (lf 942181) (lf 942181)) (node (lf 2056315) (lf 1071971073275052094) (lf 2056315) (lf 2056315))) (node (node (lf 123158188531864) (lf 1135007169977540662) (lf 123158188531864) (lf 123158188531864)) (node (lf 57729259986953) (lf 9298276022413756923988) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227529) (lf 1153022669206519822) (lf 62129454227529) (lf 62129454227529)) (lf 3178765)) (node (node (lf 1053936882281627786) (lf 7600959361861928157208) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912858300559) (lf 14966587452) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057627309) (lf 140750643003460) (lf 132507057627309) (lf 132507057627309)) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p34218 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e00582591a19002e0df8ceb0fba1d7c3e1818303b2341c2ad81ad00ba334404f800b0fc21d9c43587db0eb61fcc0c4852b0cf2141c2d681ff041233ec6848fe78e260bca7f2c18903fd3f8e2aa86350b093e7638886091a1e18bc32186551a16341c36f8f9c9fc311042218d031fbf0ccc1afc3e306bd3f76197853708860d227edc3d709953f6645b87da8f4f04fc3bbc7770f4d3f5e1258cf69fab13241f44fd399920f1467d4fd186660d7a7e7c813114722244514fcd8bc6089443e8fcb91721f527e4c30d05d9220e3b788829f8f22dc3e04fc59f7a07da7e1c3c101593f063218d0e8f8b1d8c3e24fbf8b6a07ca7ddc62f0c493e8e3038b978b7e227e2e084ca90eb1d3c687480d8b7a18923ccc2250f8222dc3e947938a4a00ac0dc852500561b5c09682a28ef31de40f98cc90b6a084c6844779812a07c23b8c7c311721f32000c1bd00011a6e3ed875b0fe60bb233bc5c303fd137e0728232878b025417681f107573ef43f94001800234346758fbb03a233e40ea82531a0e33dc1368cd519ee03942ad818304661f743af87c3035500261168a34800333ac000800903aa341a139cfbd0efd00267d181d119f209bc6808cfb04e61c4c6848d0f06360022139c1d119f2156c36f852b1f7633541d5858906f21a6c34f889d0eb6074467c86df0a563eec66a855b075616241bc869b0d3e228c3b388130b0a09cc138826f0d1a1e4c02983c51a05014e19980530a9e0d6a1e2cfbb19aa0de434d8fa303a233e436f852b0d1a2e5c5cc832f067200fc1c0837b06921184424884d0ef21dc442b88cd08a61e6433b8d09078a137c5388d0f0e7629aa33bc8650c5e156c29581830a92182c2d685070cee1cc23cccfa314dd1e4e7dd8cd507821e4c681832f007e0d223c9c1d119f209bc6808fbb17320ccc029854f06ba114424d84970c5e343c18d87548d3711042218d030bc30ccc029854f06b90eae7d181d119f21b7c2958fbb19aa21c43af87f510fa227c34f869b0882110c2828d030666014c2a7835f07820eac2f38d08875733ec17a83051a1e002632e822e800333ac7dd8cd51f46074467c81d51a0e14ac36f855b000211042218d030666014c2a7835f06ba0f041bc858919f621c443a875f0ece21f43f78d0f101a18bc32e86511a12342c38985af0bc1000667581d51a0e156c0e88cf90dbe14ac3468fbb19aa2e643cc8d030666014c2a780010b0a1624317837906ba114424d849700120ac43f5875f113e1a7c3888d0f19b60c943ab40098c5e0c143aa8d0e8003060c43788710eb61d7c3e0879307560004004479983aa341c2ad81d119f21b7c29581831f76335401f87990c5e161443788710eb61d7c3e087930756002600480f88f333eec66a803f03aa341c2ad8fa303a233e436f81830f321d6c3e081aa901b33e41588305045d1e66197852b101a21bc44e83490b0a1a7c1e085dd0e221834684476b8ed61e627dec8b70f953eee0e88cf9037a0754128825d19d6341c67b8d0d0306156c1368679035608d47dbc7c311721f727dac009046d3e8e7d18d030a9e083c6848cfb041a33241008ced034602542da8fb519aa3edc67b82531a1a14c4686871319aa00dc04a85b517323eec2f380ad11021e0e42a87829f770ccc1e0835b06be3ee624c84509f6f00dc1998095030a03940fb87cb0eb61dfc3c880ad01f20f04220835e9f6b16d40c2825704a2097467c8cf71a1a14c4389867903ee1f2c3e7875b0ec61fcc44e87df05de1a6c15482349f470834664820119da02541078d090b6a06141e3803b03ee3e8c3e54fb38f02204645388109f471d6c7d14fb1812a02b27d7c22f1f5b0c6466d4fab90fe3ea645387b89f4f01b40614fa58a6a00f40cc4fa38efe02b2434c76310d2141a7d0ccd11a16027c7cfc5c903fd3e762aa85848c23125c279460d8c1a142c3084f9b830a01740d64f998f0e032e46487a88193032400d80ca9f2f03045b94f339e663cb27cac0590ab606b27c9c32f00820d24686844319a93cce79886311e653e462d581d50a7a08727c7c1a30222099a7c6c0a309953e2e341853f0d7d3e260bd82cb06593e1e23284630142132a458c46508c63ce40b648258ade16f431647758d861b9c3b9c311115a22bc401413d916222cc3b98775104a1e941c4845d02793e1644b88249f07088c4ee4f8189b210e424b847e9eff1364250874509e93d7626c8419076a103a634c4db1eb9319e2e48626977331a4633847e976f2edc5dc847e8b97172c0ff4f7d9eea188a7bdc2e91ef31c3c38685248757156c0d743a58756119c1d24f778666112c2a5835e9eeb171c2e284ca9ee70eec26585c508293dc625381589edf129c0ad4f6d90b2163645f883e8b17163427d858a9ed722fc42c4f699622177458a4f67875e0f2a7b2c189031607aa7b1c45f0e613d8626d836d076a105c2074f5f89b210747aec36d08253d6e26c842309e13d66385872a8c570ed41f246298c56144c3144f578e623d563d8886111a105760ff85cb0b9a132a0a9c15d08d6054a7a9c5550b7218720cec19d0b42079a7a8c5f10c0214927a7c49505561b927a6c2f91e893d2e2418f49899a138a7a3c4cf09c93d1609181709e87133c1e54f419a1634243198cf29e7f123c2734f3d899e3cee24784de9e7302742654f37830a07ca79ac181032d) (ReplayFast.packedGroup 6 0x1f2c40a8f371a16191c45282111992295c0f848a58002339c68685390c1218342a383c11f26340a189c285031e00046738b9917360c4c1e08fdb07b6340c664853b0082295c4524fc590aa2052452c00119ce060405688a50f01295e048809519da081433b4313850a00046738181062608141088cfb19da332401c80951f8a3f840fb85ad0b72342c7f28d0714ae1ee445387f705e63fb638886070a1218927f2c1df05093f860008ce7007206043e788a70f72093c7f04fc5840a33b41088cc9012a00046738039030219643238d071a16295c2dc889f9f8a1ed2189c18f17322e6c18985c31f1a07fa2facfc70f690c4e2fa802d19da0a141738313113e08ba7f0cd0d0a72066244fc00119ce060432c86471a0e342c52b85b90f6a22dc3e581f28beb227c0488ced050a000467381810bea183432c86471a0e342c2dc81f70f9e229c3dc8a571faf00f41268cd494af000437a8ce68beb0a14676889f14ae33242fa828505ce0c4c1174a5797322e6c79c489f99da227c05c8cc8913f00046738285030200e404a889f0c1a19643238d071a1614bc52b489f8002339c01c8cfb050a2e645cd87110bea3f5c44f860a9faf000467381810a4e06647e9c7b9114e1fdc17945f5812a000467380390302191c2fa85eb1a163f4c52bc5b914ae07da1edc3db09953f4e0008ce717322e6c29d852f1a06341c7ed86590c150f661ec84ca836307cc0f88501000e06c27e5c5670a493dde3188f769f430cbc221834694af1f3c452c8a70f720662142ccf314ae0a140c7800119ce22940dd81cd0ade341c685852f0c6a3e8467682db19f63f2c6804fa18002339c0c085b903e61f3c45387b9032922960008ce700da334467d8fa10f6a1ee445b88a70f961fdc4528ced0fbb025c3ee4f378b723cda7e5cfa106121edc7e5822494af295c45b87b51f4300046738f9d049e34321afc5450002339c0168041007a00e46818cd519920ccc225835e9f3b060429c819494af093452b8cfa9eef16bc2f14a578002339c0c08cf319aa00f40c987b9114e1fdc6758a57114a33b252bc7cb0f8207cc0f88501000e06b2452c2db1a020c2417648738f72229c3fb82ec8fbb06040f847798c5e181a3b7c49908fd1d9e000875b19cd1d8e3da800119ce1d7e01c875b8302064a37ec0390deb0604297819883b301447bb400183360002005c76f114900060ec800b19da00042dc8d0b0ade16d468485ad1f763f0452043c58dea11a437e4001800233ea0dfc8a710e500060d0800119e607640df8cf9061a070c683800b19da06140f987cb0eb61f4c3f9822505de18bc31a86370e22342c68485bd0c1107661e2824b19ee07643e787630fbe1d9c1e241d999d60f140ec8d070ab6002c676818503e607c42828007001a06b47db8238878b002c6758ced030a33e41e2877919ee09b40d587c30ebe1f343ee8fd70a0a07ca3bcc3c519f2002c6758ced030a295c680826f03561f0c3af87cd0ef2002c676818519d600041e28cf914ae340413781ab0f861d7c3e687c10eb621bc3f98cf3061607b42a1825319f634340f98fbf05de13f42d68f9d1a11295e0008cf919e63f941e2800b19d633b467d82531a1a295c68485b50e263fc47fa4a57800207b452b8f418aca16f4320862494af066c1e2800103da150c67c8fef001633ac676818519e62e6468585b91fda3fd43ad87d3044a3e847a0819f04a2094c66a8d0d1fa63f8405c8a5707c6114a7fac1850f821f2c0d6800703e93fb60008fe519e53ed61868224878b066c0cf8cfb0a02002c676818503e6000467c8fed03da150c675855f1a16140c28084fb001633b40c287cd0ebe1f0c0d480071f6a33dc1288253078a33527f6c00103da150c675855f1a16140c28084fb19f209b47f68cf719aa094c67d83c5878a34327f8c75b0fe60bd21e2c00119e60c340058ced030a0f140f98cc90f961d6c3f9886f113a0bbc7f885bd1fc23e7434e4fb5801633ac67681850a02140c2ad81f51a0e1f343e781d90ebe1d8c67c87c30fbe09b47da81a89fe71f3c3e28f9a9fdf0244012800b000233ac676818519e606240d081f10f961f3c3ad87630fe61f7c7f785030aa6157c2ad8d0b1a0e076467c8fd719ee094c1218cfb1a1a149418685bd05de3fc63898d089fdf02440058ced030a07c43e6875f0f8633ac0d58f9b19a202647f68feb19a93fb6128825719ee09b467c4feb81de05b27d0cfeb19b51d663ac800e8017002c67c800119e63e847f2c30d19f53e860008cf31fde3e8467581c3033600040c48ff303fe170c2e4866b14813e867d08d01001633e47f2826d05b633da7f2cfa11a02066c51a830114653e860cd800b19f206247f6875b0f823f94675818304de06ac0d4855f00ba3e827f2cfe51fe2066c5208ff38386341c0cd800119e6062431b86771a113f960008cf31fde3fb43ad87c11fca002c67c80010b861724685866b038633ac0c1826f0abe06aa7f6c00119e61f4c7f6862f04493fb67f68ff1800233cc7f7c09b013e3fba7f6c7f30fa600046798fed1fca17247a082249fcb066c7f24fef99a203446644fed8342066c2e186090e220bbc67d4feb863a343a7f4c5650c9218927ebc18304da08d23aec75d001d002e7eb800b0ecd1f863ca87db914e1fda3b3c1bf19d6060c12c82571a1a335433c80e50471)) (q (ReplayFast.packedGroup 6 0x1b9214ec8bf11550a6e14d847d053920fe38086c3086e121c34a883ea0df41bc37150a99eae05c2853c10b025212740ab50a5886e1a5422450a38d761142850c4a320db04a415d906c99ab05c466a8310a13f100c064509d8d861b9284dc23b0576098a41fc449107e211445f88611156232c46290998dc61cbc3188716a12f16344554f6b891a13447b54fb988723ee284ac43706761112849c04301711f9646487e4a12322ac372508f915a22bc42d84e68f5304ec3d4879ca11b407c45448499192212423047a991921ea44638f45211712f480650898872042c24e8450a10f1364214849f09e120264058808a10b1e7480a813aa107233c41cc8971071420603e813ea0ff1aec393506185fe4182810c7312042138a83ec231055609f283dc74309e941e624885830dcd41de1808326a0eb10f426550739e7200aa838c629181141be22d8388a0db04240ab506b8da61bda834c7012019419e21384f0a0cb117409c506380fa04e2830c70120a7414c7a2503b8916138242fc7ff100e232443087a910be40ec0b8505f9e76046c82ec86302e21ece40587b2a0b709f43f3c8af0fcd416642d9057915e1e8282ac6d10d9e1492829cf5520194146082802a9a0334040b8504f8e161c9a826c7ff100e232443087a910be05c4825c4b109c52e665cc88c69143229c450504988721142823c85709c9113621c844ca08b218442f504382161142820c2bd0ded40fe1b8847ea07b184c31e503b88b2138a81cc577206f0a9437d503580fa0e1a819c6a30d661492818c23b05c540be11d82e4a05b12a40ab502b89c6215c46487a9118e3eba814c17902d13fb624484371fd9409e0698174a04b12942d186fa9feb3fd441f500389b2128480150238e023d2c806902190ae407e46488c6a03b1c2c80dc5fb0e51406611d82bd053d405e36682fb0e6140560778168a027215c7a55011821205a2807c10b02d1403636682ff0e61400e0bd9002a0171cc446388c90ffe0c3a804c85909c503f608380fd0055343626c8d0ca00f0db41d45005917e22f2801c74909e940061c58fff907e3ff645f8820908322bc4204ffb886e120c2248f6d1e953fe638088750e6222f47fac8bf11953fb62248fe582763f0641f88bf0f3d3ebe7b181709a1b12846864f6b8e36138c7b588bc9f5b08ec14f4f938d421aac29247b190c21ec2686c73b09e9341e42f8861116534061878cd58f522e6646487fe90eb1c0438d461189b218420cbc041032d205624c844e8f9b0d2c22747cb855a125409f47b981363e7a2b9c5730ae211fa3d2c5c90c4916b6459835f90c21e92177cfd90f690a1629e860a833306041198005033106c6025802a83270a1467c819319e606c4680830b19f621cc1af41f384de157c7c941b18002339c0c082db05ba33b41af87b5116e1f2c0d88d0b0b7207ca0d8c28519f2000467d819319e633b4186835f0f72229c3fb82ef0e221edc45c88710f6a22dc3e58b9917361f342d685b51a123f047f681b107b608523e6c00119ce33b40c081f283630a1467c85ad09fa14042da8d090c1214242a2853d1a1a341c36f8fbb0b09064e0008ce7102a332401c87cd0362060416d8ced032602543da88b70f9607dc2da85b91a12342c3238fae902b1f340d8800119ce060416d8ced06be1ed43dc88b7114e1f2c43f88751a1214d42da81f70122025c6688815078217943178fae90eb1f3416d8ced0002339c1af87b5116e1f2c16e81b103022e645cd83db03e2024404b8cd1102b205405c47db8fb61ee23e6c7cd1a0206c41428cf919f60c1c51a47cd99b60c9468747c18b7a08720fac5b91fcd06c60c78cd519da06c467581f500da08ec0dd806d06be1ed445b87cb0ade342c2dc800119ce06040fb87638122030a0faccd119aa33b404b81f486bf0004673818106bd07d60008ce7030207c43e787cb114e22dc3dc8763032a332429a82111a1106c666a8ced050a33e40fa81b08ecf01740c08767035a13ec280819506263f9a3b3c1810f821f0c45b88b90f6a1f340ca84fd1fcd06c60008ce70302340413781b1116e1ed41afc1951f3a064c29a8d0d06be34220fac28500023eb466a8ced03ea342c43a81a71fea343a0fac00119ce06042dc855f1fca06ac45b87c30f6a22e43e681f500061d9a7d6cfad1fef09a41814ff59fd207aa7f8c0a1080e3fbe061806b08fd1fe644487f8913f1edc45c87ea90eb3354676800119ce06042d6889f19920844684853510ea33ac0ca87b5116e3f946858b9917363dd27f3c09703e93f962af8ff490eb0004673889f19920844684853519aa33b40c081950b5a000467381810f6a22dc3e581f70f72229c3fb87b711721fac1428cf919f6144c0c7809719a201b40dd8227045209a41488d01060e0bbc15887110db621d244fc5ad19aa33b40008ce7030200e404a889f0ecd3f863cb88890f753f6e3698fd7894a16a437c4cd5840a080c67d8d0919aa33227c9c181035533560008ce7030214d401c828519f206643dc88a70fee0b6c6808a57860e0bb2452c09f03fd06c63e087cb03610a160008ce71fae0a14684800119ce093c6868539030206643dc88a70fee3f9c67d43139f7a1ed2142c2850625205600880c2850b0a140c7800119ce06042df82e10e1633b4126824f19aa343401e853903321ed43de88b710aa) (ReplayFast.packedGroup 6 0x13241f55199836a1b5c2ba5197814e05b28cac049011d464e0548758a3231a34827518f8b52167c1ad518d8e1645f28c5c063011d46262c183630712207c0658833230d45e638086c322f1461e08d9185818244028c1c8cd023a11828c0c441067644dc78a517f90721eba81fc06b207d45f63948727099615142e0860aa1931a34864517b88be1b928bcc61b0e5d45de23c86faa2eb0b4c37d51738daa08fc345517189721cba878c33921e145be79c80b8a2db032c80f908ba1163d128b5c497214545a624b84f0a2cf14948b2c3bb0c3e10328b1c09b05c545862d785290b0e17948afc86710e1457689b8f0ea2b71c0489ec6c30e5d4036806908d1e9d206e21b83a9074a0d8419c881b0b1a11122d6d13d0b5a435a8acc045011d455e3bb88d29fff145435f423d87163ffc222412b825608f289fc0b1227d20de3d688372201455689e85ad1e9d454e2ec8716a2a30bfc899900ca29f010c05c801b011d4536247858307160e2422e845b0272110c371514b8d861cc2870c68d21c145267ba8409077d435e15590d6a28f0db420751458932428a8a1c33b225945063808716a27f0ee41f3513d823a0aac09f513b8d86408289cc36307e544de0248358a26b1a54837c58320dd22260968888a26723443d88174a26312843a284f0a25f128439d84f0a25b133434a8f6d9e963db42225009888e1634804512b822a1afa894c6c3224f1c0439851258aee1be211ec23d01d9448e2a5835aa2430ed4206509189121a5426a84491fda163422f9090a23f1284279511d8d8a122421b869509aa3d3c45488ab109216341be8444a237133434a911989c23db422451179ffe0e1a88ac45300a6099a889cfa90eb544463b4884ea21f166c0f7510d8a820d6a7fdcfc102713f9e3ac87909f7f1a547a74fa5875e0fc27bbc57703dd3dce11d829a919301441ad48bf814e0f2a45cc3d3099522de0d0819f1fa122be36986f8915b0db41d048a78d1a1c5a44bc0450092113a446c06908fd2226095802a827b124c09e415d831a0572442c4cd1ff521f626d8f72832f14ec0cb48798a523dda436c1831fcd137e0c384de90d706147df486183023e920d4c183035108de0c38236846b061c11a4239830e08e2119c187046506b60c181ac8357060c0d541f1830a07c20fbc18503ed0d161978344868f0cbc1a34349865e0d220cac1810329112621b8448888b10dc222481d90c22072413c861104d1d8645387608f2b229c3ca47ed914e1fb2426c8b910991d7645c875c901f22e440747f591721fd23dbc8b90f6d219e45c887c905f225c417478d912e1e32230c8af08c1212e45788ac905722fc42547fd917e20aa25fc8c9097d1db63fe876c90cb1ff444648558ffa21e240bc7fd102d0dae42a836a8efb21543be47ef91121fba3cbc8890f2d214645b88508eb322dc3ac4853916e2212283c86b0a0d21464328506909f21b4283484d90ce141a25fc851097d212e42984be88c32134230481d909e118240dc84b08c10dae40d836a903320641b5476d903a0daa007c76d001d1d963b2800e8ec31d8400750db8ab606be0c181ae9e9f1b147a750a18952436a83dc1792141205621c88149fbb136483d4fdb807e3f720fac18503e922960c688a499cf0b1c7ed47b9831a1ee22e5c18d0b950d5e199835686bb0ccc1ae468b887a1a2a076c43f01d906ee0c581ba89ef136427b44f589b213d2279c4d909e513c626c84f088a710e4229444f8872113a1dfc337077d0d66199835886b70ccc1ad440f89b6103a27cc4d909f107fe0c681fe8823136c208440d89b61032209c4db0825105626d8414800300046734cf7832633da877c49f21dd3d6e24f8f5aa21700ac07e812502a9442600980c482cf03bc0b35107814e0372882c4d109c5114624d8450a207129435786f7078a1c9c368859d21bd114621c811508a144060b790ff89760fca228c6b508a143f624787a1027d1e9e24787a71e9543ee1da83e8a1f304dc3d0c7a1115e216c79d47a78f4e218a87bd08d0dc9428e21c8115214543d626d836d08fd43ce03a8339074543c62bb83a0a1df136421184f2a1db2114462506789b2419a7fec3631ece0e1c7fe882aa1d704a40ac50e9827e16b437350e788320f92853c2bb214d439608d8170a1c71abc37b4b9997320c42870c0ef2091437e38487070a49208e4578822a1971ce486583c4a1bb136439f84f4918f232446387308fbf229c3ef50418da61abc820502ba056116422b90a8a1b71b4c16486faa1b31abc16a83c4a1af1b1437350d58ba21ca2867c49d219d111e21b8446a1a70cec78950d18c7e22b44578892a17b126c85e4769801e21543b450cf8d76410a7cfc18d1f3d433608d813aa19719043964f4585fe3d12864c43701de1122863cf850f4521164308844901703743c7c80b0f1d20ce4648832a18b1c2c35787268cef15943114141831a19da09bc14108b204da861c73f210d430682b8802a17b10e485e47cd88721f3244ac897112942fe6fb83091be542f63568450a1771ffc18850438872410a85cc739203531a603a83a8917b107c634429d853a22f2856c4952159414684b86e4822f045c82850b788f611e414f50b5876a132a859c3ad099540be385902ea04313443809020a16312f439850af81922f4a41fc4d5107d42b609d90ab8b5a))) (q (q (ReplayFast.packedGroup 6 0x9fc2528379109a27144e689cb1e961a543809206909b481413f8a350596129423584691f5a2132904c46b08d23eb61808faca40f481c42c484d9e7e215c065901f2416242c79f8857203e032c845884c921745b4529484d82363d2c42c90050ffa215c06584cd06f22954483890b0d2a44b488d884d007e03c40b79187241e292213fc27f146a0b2c90489c720fa440e3b68a4ea0fb046c48b891b0d9a0bfc385921720fa1c9c346910314ea3d167a7900d115212f40658f44a0fb1c2c18e873d05ca41f453a52178fd21f9c3d89215919a422a904c27f146a48244e28f4b10ae407c065908b0eda26fa904d2090eda28d2909d04f063a40ba3b6c301205d003e3b6800ea417422c52652099e7e47168e28a32a37f413c3859099849e0b92533c5450b7a149213fc27f1479176611d826284ff28d490282cb04fe29dc7a588590b1a215c80f80cb099a17642228449067203bc5338e291d2b0c0411d8329053606f412f4e29a1162952533c31d2116295411d829b216e097c0e181c1074d176653b8f4b0d1a471452a85d9060208ec1948813853606f413045d98d1a18bc673874c84ff481413f89c706f2408c4df8f4b10b24824346869519ce272a13fc27f147d0da605d80c114cd09fe51a920504fe0da42ec46178e021b0c84c45d989aa3d2c42c858d089203c4222803f065e40143fe885701960de408d91be86d31a6434986950d1a3d2c431878f10b6415c42b883301964814165862f02363a541b4427f84fe28d490282cb0c5e1d3451a831d064a3d2c42c90050b1a215c80f826909aa0de436d86d30c2e11142248701067200fc38b85dd0bb20d144098fc50fde1ef443082b119ce16a490580750f4e046422f82a30e5e07043188e28a423024c05651bf909a05bc05d80c1240646fc51c520391fe461a8dfcf611475248606091bf07e9185e3468ce684ff28d490282cb04fe248430b8a4ea39716a437d46178c2e0de483492091195185e34686950c2e29d28abd157027d24867a58859200a16343fe8857019609fc26a8a35240a0b2c1bc811b242a472c2228449065e00fc0788921120e461c524920f1249248626a8f4b10b2163422480f1088a00fc197811b10b6212c80287fd10ae032c1bc8fbf1241472e08d8f4b10c61e3c42d905710ae20cc065862f0d1a1a54349869906d3484490c8369027203bc2218267033e06848e5860d14c622dc2ee8f14a397472c0ed8d0f242634128e5d21724050da67a58857019620cc908811b10b2163426a91cb0aee0da290cc68d1e96216c82b813b1d9e3af407784430e26099c7658ed3033e06841ee8fd0a42b3d2c42c837924123a5634686178b520f1213fc4d5146a0c9418e827f149e047430b4a679ec2299a30bc62f0e0241a417f906122a2232c25d80bb01821ff45338f610c1a29842ee83cf01a23a5213fd20504fe185a907c0bb01823d8452549219242461c53192151249480e90783a0a30f177438f8717097a12e40b783cf05da024c05f8764924b05bc426c4bd240d185e7a5885906f2482213fcf4b10ae407c21b8a35240a0b2c34686950d261a6413f902314a6241c48582b10b521fac37c87010d82046c424872f0aba185442643699e96215c06588332422217444a88590b1a1ff426a807500f204d4223833907460da453185dd240618fa1b4c92512420de41e08417068a29a47e280c1230e0da40b7884f0976185c1fa520f882e05b49078a68a42f3f440b680a701ae485605d80c11ec229a2909c3df02d9472e03a8135239548461b0836d230e29a2907c0a7241b030406b4619818205ba13fc6990d261a543468f4b086e290c42d905710ae407c19283790b521be4360827f120e242c380872f0c36185430c884d023604fc4248077103109fe42d905710ae1f9408e813b027e03bc03a826303da08c40d3827ea41707bc1d38253216d48263809207a00a163426a844508921c6c38b803f05da17742ec87f710220d12902d205138a123c53552058912120c4e3520381aa034c8df83cea4033cd48ffc8170f7d47f62d283c4a3f7151c1ad51f9818244e284bc445212e1b8a8f5c84b10461184373838902320a948f551f780c6031a40ec81d116547d623088cca39b47340b751f38b4e10a41d451f185a2054a8f7c84b0dc947b68d8816ca3d701d40ad51e986da10328f3c4b9079d473e0408127239d47960278358a3c70d642a851e18a960d728efc4a90b4a0b6437d51dd899a120c19d9008a3b70d742a383e8a30b0d8c8c2462b883618aa8ecc075054a054a8ebc46708f605628eac6cd224d474e8cb80d6a3a3167c292503d8176034c81e8414a26b208c4259134a39f12a416c81589f17097c7c58266a397472c22351cd88ba0fca8e5c339074d47262668483238f13848e2d16d10ad442e093910aa3871abc37c51c18c360fdc1fa845d237f12ec0b751bd8aee18fa8ddc5bd0c1546e603381e6a29b01f48a651b789921caa800c33b09a6400422351b5a0a211228d9c6130e5d46c6027835aa35f1114876d0ed0e2d059e053816687e30fc4841872ea35b04540b451ab8236030409c91a9a0ae20da8a3c41f228d469e1b180c1234e20da7fdcffb0891469e4118388a0cb0e2c1c4844320c946961e784b90e2d468e12d8168a3430ae46f547658ff21d928cfc45d027d467626e817ea337) (ReplayFast.packedGroup 6 0x493e24a813aa1c312547a790e10275423638086e5211a1cba926c3bd00551f3624c87cca49717041df524981da00aa923c04b009e113a427c099018d016e25983af07622124427805b06d5491675380d51a91490e2c3924190aa1efa91fc46b08f60e9a91ec52f1e6a17d40d6523b8d9a408288cc4cd223148e63be8876a46f100c2175235875e0fd2919c5fd0e5147ce24f91f2a4631c2c172522f890e124450050518d2a414227cc49f085213e2828d051088948b60698d62a3570d8c8d5522b8d8a440a914cfa90f01489e2fe821e81d303a4097521f891a487a912c5fd042d488e0288fd0a35701f48d55221895e138a90fc487092a287a90ec4d308910e461ce839108fd15a62b4856708fd486e2668448a433120c244848514052de6511848f16f11f6e0c2819685eb1f6c17a5213823a04ea907c2ff161d482e19d8446a4133fd4834520785fe2a1a902c2270b9543de38090f70e61341e3728d0709c1480e34a91b4a38b0b942e582e2a37f1c2c394914d05d1461e21084f6a29b082c0a05135896212bc8545125844e087a883c1fb0a49440e243869509aa46d2847c42709ed41f624f84f4a0b71b3482d88cc9edf0db420f83a89e930be4091904d061d0d4604682c502523dba089c3510226205248bc917074138a644185e494fb0b0c369907c94f717ec1f24a798d2a1b9253ac4a50b460e82538c09f005529be042802a94d70c041944a5f8bba0f3a527c4030861247618086d30586482411d86f90536070c1304009946a05ec004427f8e024032004c27f146a00243b69205147e24744e291c9137d24765278a4d14da1b343a0891d14de0aac84791910dc9293e493870b149e1d0482787290d1a17ac7a588570196297c17b90e5097a290c8068a3294bf0b94173825502da296e04d81fe949f472452849cd8836104248ec73d0d5e0b3c8fe491780923f421b4c33709950026902827f146a0da40048917138a271c4e689cb099a1a547a588590b1a1124077891c922f28fc51e8a45099a10dc08d8f4b10ae216442d90051096290c34a912d0d8621d442486e305da14b42ac8916923b0c0415b823b05ca098c489c25f0e1a241e2a686be801300244e289c7139a408c4df400986d200245358a77149e29d43808695201900261b4920504fe00245388a6f149a1b144894009823628d4483891d14aa29f415586c505fe485c3d3828100ea01f400481a714be169c16581ec923b046c26684371e96215c42c885b203e242c802884b0d2a44b436187010e5e21d442486e30aba0bb4296891786f6161c0df87f6857f0afc48e490794f6294453c88b19f7e341c7a54369946a09fc1b489c5138e27344e48747204638a44df436984fe48141b48a3511623d2453648b1823628d413f9205120e0da4458891b14e6245c53b8a5b0e8e135403e86d30586141c90480ef0dee1a347fd48b191623d263a38e2985860c0448ec22d065122c6266811b123a247c52e807d116240ea1b4ce2906d228fa483ca3504fe3d24483507d8e8e40927a4c6d3058612948e587471481241e90289071c5329c45358a4d124b1b34489c2ff2041241e9028a3f04fe241c2d18a350e8e133425282d71e9240941e2885710b2218c23c868d0b1a40143c7844506720e9c1d08075083e10948b68a551496292438080c10e2e0f1c06b490794f6408c528427f946a05ec13f43659eaa1cd213fca35240a09fc1b28913138e296c881807d124e241c53a4913946a09fc1b2876d137a249c4898f4b10ae216c065901f1216212c4119057229a2492493c73d218924968458a469233167c1e24365947e26f451a827f06ca12ac48c82c3241124661b4891392323cfa1b4cf4b10ae032c80f8e29204628ca1b2d20506ca0da44e289cd099a3d2c34a85d990ae216442d901f200a212c30b4369946a09fc90283691226296479f811b00fa160c42d884b1046415c15f83890272116c07786e30d1a1762489c27f1e96216c425882320ae453451b436986d22964526807d120f160c2d643699e96216c425882320ae0da48a68a5e86d3212c7df8a4700fa44d21b2c27f240a26f451a836506d224544898a6f14b23cfc08d807d1163216c82b813901de141e16183010a0d0da65218a3506021b4c161811b1e96216c82b882310b240142668269146e01f43d3813906d203bc45882ed10ea249c494850784760b9414d82630e1e06d481943659e7e215c065901f2416046c51a8f3f10ae242c26682d7086e218c3c7885b20ae2164802858d0ffa407c41980cb124a1b044248331211629544838a470e0201f48c283650e5e1e9c09c8a4b0c2a03cc0788507230e111438b8a490672174431983b5220e0faa283c6930d32141c3f782b0924b046c2668f3f10b6415c4118859200a215c80f80cb21162954523870100fa1e9c1b4871b05da22c63fb87ed05610da6346912520c909fe51a827f06d2481445889c7124a293c7d6c2b72411249683e8315064646fa458c8b11479246642b901f0196482a458c9191e9621642c684cd24261a3422480ef08ca118c385830105ce132c45885cd03fd24668e28f4a909b173405181fe86d309fc2529205146a0b2c42689c714d629dc53a83692412293a1b4c11b0d2a135448c837905563d3c8aa8fed115222ac03c80f101961ff4802892506d2480c530484da40a)) (q (ReplayFast.packedGroup 6 0x19ec5d98005041613f45c88b8f08e60894616830506120c346178bbb18552e465c98b9d0c6608941828309061a2e545c88bbb85720c0a239c3ab051619ec5d9800504162e3c2398224971f136c26c862f0c6618d45c78431073e32ca239c19b07560a2c33d8005039e072c5d38473061a31fc5fe82db02c6097a239cc8f191a2ee41bc8472974f0c241858c7a9743136c95b44fd89b613f406992b6971f18cc65644fd84162ecc2398379177202dc019875b0f7e220c26d84d9085e18bc11280d309fa14d42d785e30e2232f418284d9061a13fc3a88661180e2e9c64144ff89b6306227eccb30cc23302239c0b709b61364215400587560a2c33d82210336085c00287b51f8e3ef427e84ff08e6136c5c780d317b60264062805500da2fd46184b898b7207da239c07509b611cc26c846507460e9c1f08657085d13fe5c48379177213fa5c4cb89171f136c26c83e108552e2626d8c4b173616e40fa81f717b602448fb44ff9e6e2e3c627839f189513f6002804f07c6151c7ef835b06f213f45dc84fe800b1d6c002819489ff151c02783e306b62e842dc8fdf0f6a1eec7de879703ee000c27f8115171113f61bc8bb9174216e401984fd06261d6a5dcc52f0c6a1554921819489fb0de4019875b0f761efc3cb885509fa14bc5dbc635176b15542c34ba980da213a27ec4fd1743313c1cb8c4a89fb110427e811517de0e5c5f644ff809e0f8c7ef835b088213f45c7839b189d13f60fb800d01f1001629c852f0a7613fc27e8527005a000c0028033007a2ea40fb87cf0fbe2e845f58ca904aa08e463c4ba187c60d6c5c481d9196e4a245d04b8997120e6c5f74bb383021f5c3e98fa91f7a065c3ad8195000600cc01e852709fa14bc29c8535170a082c0fb8ba9988e2f9c62c83e30896488a5c2cbf1196519ee14582210756066c10f8bb5170a18bc9138ba90fae3ea43ad867b03292ea626c822517920c14186875117662ea45d3c2d502fd2e165c281950f7a3f1426d84d9177e10c421783dd06f20f045dd804106892e1626c852f0a722f045e28bc90dda1c943a6467b8a722f142978bc10a762eec019803d170a30845d3428b8756066c239847509b211dc2328be90cf6307c3da8fc71772080c5db8c39175a2f2418d830305220a2c1308c4318bb1d4c35787549887199c5df4c398406136c9588ba500ba30a45e192bb0c522f041158ff721b530a602e8bf497730eac33d8c1f0f6a3ef45f484db1772310c6148c9f03ea03245ec4c2989b618a43288ca297730eac60f87b51f7a136c5d8822b06320c6c064907118ba07d45f14bb1a56a0c0a33dc3ab0336136c5d8867b042e30e45dc87b51f8e3ef462f8c7103ea2f4c04c80cd00da01545fa8c2898bf136c4128c290ece42ba33dcbe917620eac1058c6f0a6a06543da8fd918ca317c182830304d219ea62fcc6f0a6a06543dd87f905da318a33ecbfb063a31da33dc2db18be08d4119867b01cf19f4073815f21512fa61d5819b09860bdc17382e504762fa45d88c63041631bc29a81950f761fe417e82ec97d3081410182ff224a0bf453f4bb9830211cc23a847708ca065c3ad8f9d177200f463983e303b22fa265ec0c917ad329e115874c983f06040cb875b032a00cc01e852f0a7214d460f8bf104222eec5c28ba718422f125f8cb9d17e232f46538c2188964a3a60fccb304222f0260cc0c917c530463e281ac97eb157c0d6486789b6190431443ab8336219c1d58c1b256a30421d5c4d9075605fc5fa4c1189860c0c17343ab98320c1460884db01922f3404b82ed075607c260ec62f2529306e084817702d12eae2f9852490cf066c4338baa982f01745c5c55b0359219e1018c1309b6219c95c84db09b2034c5c58c1b073e10c43308c2490cf080c1058c19257a4a9c5e692bf183a30842aa8c13183e16bc294863709b613640698b8b1836072c60b830d044a1f5c3ea81bf10ce161c2f28379078210aa95fc4db25654af610184d917ea079c16582d102fd4ace2e492b2a577136c2e485650c594ae60648bcca56b130c95a52b781922f6a95ac23b05d14ace2b7862ca563136c06452af90aa1f22956c4db255718bc31452a9862607da953c4db013e09ee03680cc84f3128c27a414584f6117c13c40e9828a03a2952c2610896097a951c0331e6922962e1820511494a8629a929d1f56179294fc5550a5e490c94ec0391e694a6e1cc805289f713ec28085e4a53302540fb529782ee05920bec4a302fa055a94ac5bd0c0d4a4e310837308190d4e1da841b0bee0d4c1f252918c261052947c39b0a8201241ae528d8916139a82ec45508ba4174270528b816e05b22cfc59f0df14a26024854107360d6a943c5c30a92082430552858216113a941c89510b94a061bc85aaa4ff151c2a5872ca4fb05dc004527b83421ae413052798596089c19452778fee3ea479a52758f1e218a939c41909e149c60be8fdca4df0204015526d892e13d2935c3a103c60e8a934c48d09c5499e1fa9265895a1382931c5a71edd498626784e0a4bf034c6b2525d8856496e33884030cd149660c5818903d1495e2858626a4ab048c362848d05fe44d48e35253806243940ba84b702c2057c02b846101f20cc47f350e19096415c87052518f5e20e492887aca18f12542c1807d027e431c1c5525181820d8c23084b307e5) (q (ReplayFast.packedGroup 6 0x4556059811102c94546057816aa29b0ae40cd81e4a2930cd421d847ea287026c0b5510b9886127489190429d9711ac8854d359d963b4c1e38d34a25b090409280eca1db152430550e9877a0292873c18f03160a8286bc37100e542be1d483a3211b15047e8482b886e134c415507f8b0632ea838c61b0e6a420c91a4c6f890e31ba82fc08d23e106c60b48103036205aa7fcc6c305fa3fe263dd0050ffa1a545ee80ef18f5414624f841d09e540ae26b833b20a140263468fe0a003119c2794fe1892e04548244fdf89a6482a7e1c6c321193e5624a91549983122c8a145ad892a16b265ec12322a132ee2429000985f170c6174c2b859630aa5d0c0d3174132de297819496f3487c5bc4cb5890644b2659c49521ad2066198881886d70cc41b5444b8a96112a657c701202d03a603280e8832f125491741818302065a656c483099a4022654c497089d09e60bc8278993f128c93842c18e1641fa0bec2c1025205f264ac70105fa40aa600c41308220dd492641a184760684600476f88721dba647c0a122913236133825f0d061afa645c333190b04542274c838e8e0cb263dc4d70e2e12e41e780a702c931e624d844c98e70ccc19b90e6923f125c22649119222186c48f4c718666310a637c69517f93196084816498c73c6474f86331e353186312841491d723ec2c188ea98bf186c4a44c5988be05c262ac22d0659313e19b843b18971c2c2654c47883629ee199833714f5310e24e9284987320bc42e4a7586660cd453a4c338936113a618c4a908760cd4369812908fd30be102860a985b304c1744c2b8336089c0f74c21930e0cec4c54c1f855a493a600c29b036a3de41724bff833609825fec4d521da1122456c41f1159112e225835c8e3f16548e847198e3212bc38f4bdf818228ea5eec48d22352f4e0608174976312bc25e905e973f013c2a38fde973b186c0608bde972301d406e494f8ca218a233dc94f12a2149223bc0c1157111ce151800514690a8e0028305173a2ff460f847708e619ec1818bb104760a8c0d9809b03fe097c28e804b020600aa33dcb9f17fd11d660982e688e72ff423b8c0d0cf60c140ea847317a611d45e7447397fa11dc33d81bd060a094c239447797ba2e4428e8005098611dc5d2c1ff05d111de5fe8477174a0c145ed4bdd97fa11dc5d28b9d060a026c5d84b91983e2ff41828b9118022f7260fc4c31833063c0c682e89827026c8a6447797fa0c145ce8b9108ca11dc26c817f02b2074c12f823b031e300400284c306060b9c04d81ff0a3a2f72603c1831f29300623b824101d92ff616882b9060a130c26c830305ca09345fdc17f02d12fc604d91be97bb2e7418284d908ee11945c8817f02b2010c937447588ea1364232865d0e4a2f725cfcb9f18012fbe7f080f4974b2e946458c65061a31fa5f6c67904712fae1268be986060b92005c00b0f7d2f9e2fa81a8973b2e740b54bdd8df21d525edc23b06052f6607a8fe10ebd2e761828b9c97af1df43de4bd58a26182a5e9c4c30e562f3e23a84d908ca1d443a986630df12f36128816304292f260608bca978716d40fb42a388ea11dc15182a105b62ec25e0c11b21d10bbe11982ef1e692efe3df88830bc52ece30d8abe972b092c1724b8781822aea5c2c0c11529219e2d785e48cfb0bf417f8a7e89ff097c103816c800b219c5c28005014e066c11382cb042a2ecc33e84ff063a2f2a33ec0d10cf9219e5c28005014e066c8928227059608544338bb3172a2e1c60980d117992e565e48c70970f00143af87b70faa1ed47e3819b170a089c0539125042a0b2c4338bb3060a2e5493c8b870ebe03443de878300722f045df4bb3813e2f0a5c3cbd517a62ecc0f98bcf01aa073c5c34b9598ca2e5404f80d117b12e5626d80d117b20354062806317292f260688bde9787136c95391f703c92f0632d8c6c977f024c26d84d918da3f0c2174bb397a62f745ef8bad8c6a08925d3c5f518512e965d38c63060e31825cfc30717f9219e43392bf03cd2e1600280a7170a2e765c8816c97273f6411a4b9189b22e3e084817e970b0014412c0a702d519ee5ff8bfb061a2ff227ec48b238d11ce261847508ee0b941508302861306e4150428b80b22fd2002c28b000a0c2426d80d3174203245ef86290c9e2f8a1d5c059035d0c26002828b04420eac0cd8309042e08542398c55173e4ac45ef87671866073c65a852f032a1ed47de87dc88e7136c239867b019213f233dc4db09b20f84322842e89fb312c5ed8767186111ce26d8824861300141d5830904162f0c4338bc10a5e06543da8fc708e64afc5d6447389b6156c0d6805500ba2e94066c09f01990c26002828b07562e143db87d509b6136418482250c5e4ab45cf8cbb0c6e32d4657839f08610c2626d8305061211cc6498c95191614d42e492bf0c5a0c0c0ca8c2d0aa609a43da8fc7035511ce182847508ee0c34239830305b613f495f82b9054113f626c8c8509fa3022184c30509b20c245d3867b1725001626d80c9000919ee5ce8bfe89fb0aec0bf447389b230045ca8b9d18fd00161d5828b0cf62ecc002820b09fa13645c88b8f08e608941828bc9061a2e143da8fc718522efa5c2c181032e1d6c0ca8f9d007a14bc29a8b849793324c5eb853518522f162fa8194977f2f2c5ea8b9d829e05fa239c28b0756) (ReplayFast.packedGroup 6 0xaac24a805b236703bc4bc510f81de135c88790691196163408a921f214a287a887c6c501de0aac8818115158125e617f87a88baf0aac09190ac80ef016c0ce85d712f2273c0ce805b0bae25e403b876d13c141b614e86e480ef045403b89d89e7b026c05c4979891a03bc79e885710b6407c82b90cd054a41b44bc86c325860bdc11683290e822a3a4bcc11b091a03bc79e885b20ae04e403a90cd054a21642c684cf0602045411d876d05ca08b411d82e3031a25e44a881a108921a34130506d891a03bc79e88590b1a133c852906d022a1b0c9039020a0db3cf442c858d091a133c07790a50236216c82b813900ea43341528301022a08ec172822d12f308ec171818d053606d44a08f790342443a2efc1f905cd175e4ed85d715121db456645d780b604540778ac10abb1c0436184d70236125421b8695214a31bc41e858d1082177c2eb901f109222ac460872f0aba1b8c43a82ed0fee1fcc0df88530b0e0d8c30e405b92f2016c83689daa32728ac3a0870b0e5217f44e351639f724b2288ac5450d7d41b609182ff0f5a0b2c7b547ad8f5a48527b5c2ab0d8a212c3f38f4f04fa1a34660c23104c525fe18a8df292f3016c1e0897b1511222e3fe83ca80b73dac02d44e192f207ba1b5c07d16b1003e05e800e80b7067402d83c106d625ec27048158bde1492270c6c3091a133c270885b109621643fe8857203e0f040b4816d014e20548d884530d1a1aec37286e3054a15dc4bf89f1204208b417b888a92ff1b0c24684cf09c2215c80f92c305ee1b0c24684cf09c2216c425868d0dca1b8c1528577045a222e44580b31856066c4bcd1b9011d222e1e0914f03de067c1299163017120561e086bd222a114c191831f0672151c2a083cb0cd212e48d9436b92fe016c40a83391f721a3424684cf09c6216c42586c30dc60de40b689cf014e1b0c24684cf09c6215c80f811b10b21ff40658f431ece12ec25c84b3076205bc3978849017e15541b5888b0c3911d612f82e1042d016e02d83c112f62a1a02dc05b19820f044bd89cf091a133c2708857203e1b0c96182f712f21d04385816d08ea1ca24bcc97915e133063618bdd198241b24bcc07d12f1016e02d897f878225ee15b87e1860213fc15b83010d2113fe11d84ff05c51a4611d82e304be05b41a0c09b009a02e203bc6950fc1016e0b486c3099e12342718857203e016c4f492072585016e96b8437099e1234271885b20ae212c42c87fd10ae0de41a086e50dce1a3434b869125b227c44bd897f0236433487e8461088603cc07880770ab2161c02d886f23260f2a1a0c37906821a3454792d98e82413a710c2531d650d064e784cf091a138c42c858d088a0d041a1888510b6212c3718437026611842ac858710e221543db87f50fb23cd417880090456066c1128e20a5af0de45ee906d899e1a5465a8341086e1f8424684e310b6212c37186e510b2401409984610ab2161c43887f505da21d24bcc48d099e138442d905710463db419d9065070e1b7c22e90fc92ef25dc4bc802aa0bf0bdc8944f6b891a133c8e34bf1858a05623f0c701091a133c2718cb51ed621641a1858d078642940af82ed0fc203d2405c3fd085d067654d8bf1101606725bbc5472445202e0bb880b16b73eb4836482b86763c3a405c109252e05dc16684d70e221b6c3a6832d0442202c588900f20d22ddc46584870d2a1634222833b20be2d6a405c10902a601d405384d7091a138c4058862878740142c684d7090e1a5422283c310553db619d8f6c833b067456452d5882210541b68432a5a7407c89452cf8672114a0cec19d17e2123426b84e310b2163496792d181de04548528ac2a59f1c4436d874d1d294b3696690489d2b0adc74a43c387861c5a0cec19d17e143861d68f42833b135c24684e310b6415c0ce80ef022a2f745108b0b144f0aac866419d8596135c0ce8a27091a138c42d884b0782046c54582ab1e9e438434692cd89324452576c439093220541b690490a961aa443e8524833b2b0c66089dd0e221b6c4588aed14a2089c0cd8c8d1f1614240ce8c2b2597019c0dd4bf197e22b42964c05308a52fc660d8bf0a58f062412f4bf18eda289c3b6870b0236125436192c516220aac90b82ff04fa1ea411880ef05d20b940b4816d063a2fc2962d2551515474e077813523a54b0e5d88730944f289c92a89eca5831e8486652bf8706037295ec72b25774a1c13052b985fa1c0489488cb119e234c802889510121c5c31f86df062140fe20e849f09b23d7c8f484c5077a40fc06152b78022004c06152b5893e107480352b185fa231c22c8774a55b45fc1f950d1a1a21b9a790cf211d5549be065901f24dd4a9e17c811b055a3e547a788a9116a032c40492a6a04f046c15682fd118e44a446688d120ae1ec481387ca9a030bf468084bd20154a9e0ba80d306211ea608e87a89d4b3abc6ea84ef1d493c866e884ef1d4136be7908daf08863c2a913d2271bc9490e9218df0a50b223c448901f0ffa1cc48f3c4af23cd49c636b83731f01231e36182fd062233543ff84bd118d29be24f841d06da0e841d4804914dd49be17e924da29612f487252439de213bc772522f9d1213bc74552279da613bc76651f781b21e1c8f8c0cb203e05cc25e914aa3a3125c64251bf892a0ab43734bc1892a2f0214ec29d0e2d))))) (q (q (q (ReplayFast.packedGroup 6 0x328e26284148a2714242894c898a1e145c2d54c618a2e0cd428e833718c1321e20a864f081d31fe04c8696982b12e41e54005983600124d4c2050c191a5e03180c284ff05dc8074005800a09fc34b89a9182a05ec3a189bd18fb0b2c113832c982b001413f869713c226a64d48c15059605ec7ee874308c613645e683c10c5e089c8c64c15982a089c5224c1582f60b2c1938c1505ee12540bd907702d203bc3d48a8e982b0aac83b8a8e962f160c8694a5d86b20d5c02980490a8207ba4d4c9a902f630547ee8743093e0f0458b822d044e29746ff833b14d930564d4822d15a126a64d48c1505962f3260aca2f0e963e224d4c2cb13512c5e93f8356935312540bd8bcd20ee05a4193832d01de0bdc3a589a9162d2f360bd874306591a5e165869693d71c2c4f58323062a426482749eb82d205ac1268c148d2f2f3434b8ec1060a016c31783c10e1627ac64382e718fe31f410283250e51321e3858319063605a463e904f04aa0ba263fc70b05ce31f41928ca3194245f263ec16902d6012c97549eb8eda27aa5e6c6971d820c1402d862f07821c2c5e68c7d06320c6c0b58c89190e1ca4108917c98fb1c2c1738ec7064a450c0b5820318f92f363b68bcc98fb31f463f8ebe8d2f276c8f692e31d8247b48dc800504fe0c1402d921f0d2d34ce90b82ff04f91a5e3618bcd0d2e0c74827868d10171b9445480cb203e42c487246978e1618bc18283c106520b9c63e8eb710162b043928c13250e3b146998e2705e21a5c01c9276a3db1db476051b984fe41dc0b480ef25c60c9c17b921f0f522a22892c19b04cd09fe13f868d1fc209fc34691251eb23b02892c27f0d1a0f0408a90b388a63ee496c91ec9e8b1b5c36a8f509d87138404281ee9d8300145664ebf82ba0b9a743c115259909fe13f817b2359379624b9049224632a2672c11502c909fe08a827e982b1c2c17482e518260c5c3944a2b86e21dba4bdc189031a085213fc005078205a44bd8a2b04fe0c8c1604a2b94563d1458a4bcd85fe2a221e6c3cd095a0f42405c62f1d8231fc74384cb0c663afc4058ec2934f160c78e427f8d764b32002c005242a33944d382cb02f61a54346827f0bba2f344098c151bca2a1c15589c4982b089c5ff819b064e0b6c10b4bcd82f605ac34a868d04fe18bc38883050782183496f821320ee0c9c17b8bff05ba2f3454382ab13b12f362ee84d70e0244a446587fd200a1c7417687f71f523e7460a90b293530aac3d449a7a42a339434a89a9134e287c346800504fe17743178711060a0f0436d82cb179a46e40b19124a3730b2c40992c916112f3608881030c1a089c5ff819b25de2f340fc85c30056181c29e91b8a5df1d3419652d3a412151c265870f0c0d44361cb910ca42b001467292ef02f609fc2ee92151c260f0426b827f0c5e1774165817b0e22183411392d2a5f3121c852521584fe044412a817b0db61c440b583c10c5e44542ee92f9044e3cf490a82e2a5f305ec16585dd09ae4b4e9698326a5df001497c816319ca0c1497791258012066c89252ef800a09fc2ee862f09ae1c441e086db0c1a1d3411382cb25dd4be697c800504fe18bc38886db0e9a386a97cc00504fe177426b825b0c5e1c4436d874d25a60caa96dc62f0e99497e1ff84caa413151c2e0860699cb04540024c55892241ba585c0410a7648041a349ed8b86181a289c5130c0d09fe165827e8baf339492f8dd684ff0454182805b02f609fc6f492db0bae03bc4f68c550d2a204c5108979161527b608a830500b605ec13f8de925b6175c07784d7102627b26f4c74b04560cb213fc0ef060a016c2eb81151bd24b6c0bd89c904fe1a544098b0b25f625e213fc0ef022a37a44e4830500b605ec2eb881325f609fa409c30120ee08ec4094de98bae0c1402d817b0e96461c27b832d0cbe199497c8de90dbe3bac881c7131e5137a60648bdf1b3d3156182805b02f637a22ebc11504b60954088868d060a016c0bd80ef09ae315496d85d702d6440c13f89eda5f628844f6920921494bee155855d1615440e180907704060b8a13fc6c32206288413f8b0a8baf0c1402d817b078205ac79e82e306021b0c4e485d714a1315612d830500b605ec3a58c54a5f303245ef8d7ea15b046c85652f582364bd297bc0c107e54bd636190aca167136405390b3079d4bce361870120d94bc6109860ca5c3142c28d86bea5b7121c24a8a20800b0a54002521586363852002c2cb242a4b84002830504ce066c004521585961b6c00287110782485488a868d25c20c1402d85dd09ae4b6c76992ef06323c144bd89eaa5df4b4c19451b9a37230aa976c1e7259607ba970c2cb25c14bae1018f3ca5d3152c0278fd0a22b4b5c88a4005800a0a560bd816885270a54149847ea227444c3fb400585960012973c25922c5001696d830500b6177490a83c1259a1af40028e9525cd27ae97182ff13d54b9e76992e593b64b8e1558a88a5a70bdc8a0400588721c443068607000a2e5a8a0d2d311764502970c3c125b60c1402d85dd242a1c4419681651c2a4b7e108860ca5bb119426552dba42a1c4436d874ca5b315142a38452a5af143428d8606a5930aac6f25215860a18bc02d817b0e960b2c62a5193942e42544ff4077890e12445a9405b80ee495402d510f8d1a221202dc07700b60674887919300ee) (ReplayFast.packedGroup 6 0x1a3435c88a90dc615dc48b45818c5e127c08d86db0e9e13c420e92c9152915761e882ab054a04ec1b3811b22d61b6c317849f0e9e13c420e81150eee4b2456c43d182760d9c08d84950aba1b0c1e892c90b022a523d4cd9d0ec336442778d608b03127c08d849507820db420e92530b0220b43468f590ba24a9c48b857717821d8486843d18d8618bc24f86db0e9e13c420e92c9165a0f44598476180ea03541d183390799160608d8495215a1b9407788b302da0d7c09f8075215e013c1d1455d827618bc1b3849f0236125436d91451fc2474408a874f0d1a0ce40b684f1014e107436186e511561ff41e685dd25922cc209dc367092a0f0409d82a505561ea42ae870b21862cd456f902f04760bdc1748e27257a20f4346921d01de16040b6455d855629fc15282ab0f522a5c11d86c30aba2d0421485a70ec21a345ff8a348ec3134c24f811b092a1ddc40d80ef00ea3fea2aec23b0aba03bc3b047a9822a29fc3bbc23b0ec320c412f413b86ce127c08d84950ec22a5c21b877721861b0c09d8adf05fe1eb43d4884b20ae11840778f4f0dce04fc1b081690d1a15dc03a83a909de413a09dc6c302361254817823b05ee389c454879d0dca04ec34680ef108d1dde54b84d3086e127c08d84950eee1b0c40e8b4115c610a43d6884b20ae2084230481d893e046c34a8701103a40342148ade8eef127c54b84d30eee10a454d47778d8610dc08d8495103a1a344a980ef249e1e743cf87771092163445a8361088e43c437349538476211e15c8262903b10dc24a90f30dca0d8440e482186c21b9c09f857718d11d8624a8fe10d1a1d8436186e5115219f47134761822a3f8434684950d861b944548e27146a0bdc15c84fe8e3704540898439093e43d481f88890c42026457643d189a6177434a92030dca41b407788ab02da1ff405391e686cf0f0497d849506ce1c6c3b082a505562a5c41080a702da03bc1e88ad5205e08ec51a82f7108e2ffa410ca9109a612542c1833b07a204d41c5823d10421a343fe8f59118317441e6476182364bf48638a908e371c6c0778a970ec220fc590476180fa41fa38dc6db0c5e1d3c1e0816d23ca1c6c15282ab152e134c3b08b21130a260c56a85dd0d2a450411d82f70342097a3b0c2a50db62c5c19d8f8b1b5a076c09a8d048e37046c24a92fd09a6431c59085dd0d2a4bca1d8c70b047630b21b3c3c125f612541d882ab06ce1c6c077876107a22c7c56a873f205e413c17b88478d1a389c41e921c87a3134c08d849507a11d8608d849516362b6c03e902f02720bdc713879c8e371c2c15283c102da160439f87290bfa1c6c09a8bf325fd1c6e1e0870b0e7e1ca42fe914f17464bfa2c0cadf0476097c174834183360d021b3ca9107824bec1d882a505561604077816d014e04d454b80f101e6134c24a833b06ce2b8c11d8ffd04be2cc40c8819b229e2d04210800086cf1b0c19d84d3086e046c24a86950e02111441e88431082389c424882f11820bdc19883670e3628d417683cb09fe1fdc1d989530ec120c60cd8a348b03046c24a9301152e134c1e8d20b108e1ddc83143b187824bec08d849507621604077816d014e3e141e88b1f0e7e1b0c827868d0dca22a44258e270f5a0bdc8178ad487a3134c24a833b1f9a1a347ac85d100fa0f44418813e9f9b125422288470eee42027c2c49521562cd22c0c3b107824bec08d8f8509a63f3458f85811fd93f36269811b092a3f949054f85966a4bd42c0c73f23210ec61e092fb023612541d880ef2602493c3cf858d2606424454b43b187824bec08d849502da029c7c28b2116720cec361807d09a604fc5e0879f0f4616043fe878d07a20f2c06e83b11f993e1654b8a910d2a135c24a833b2056111422d88431f0a40d297dc11525f54c0e7ef8b38a6032c842ae8b1aa5ff13647c68bdaa5fb4bf458d50ab96361cfc03e86c3209e04fc34690aaa5fb160c03e86c317814bee0b68497248e3792977c2ad02364b8e11188c6a5b322a483c52cd8d863402964c0c10c3648d441d88390f66233c0b784bd2279245e20e836d093e245c95a52a78a8e14f41d050f3892a1b9445588b30b1a0d7c22290f3027d494e24a884b20ae1b9c09f857700ea4ad2863c33b218d49361118ad0a42b200c188480b855a125436182fd101545f6057888890631ddc4184f5f8176184c7af4f999f3203625f6cbed13b543962fe8f589f1b3e340ae4fb78d2a08ec36182fd2252232c466858d10964be437280ef054a32ce0cd825e8fcf1b1415486e484730ab442590570fce32cc7a78c1f0f9609f4140867901ca08e25f6cfb722fa1c4484c82ad023600147ee8bfb01de493c3ce90570eee032c3f28803116a4394187815f05e61fdc3ef8a890d8a09f45f68f4ea10b48a43ad4fb7a2fa4264156811b092a001481782f702fe389c842423984723edc60351ed822a1af28bed099000a45f40bf91ad159a2a245608695254d46e613385451919468634a871aa2fb426415680050db605fc3a891a0a287304c5edc2e917b60b9a869c17f23591af635e9048a133001454c4fdd85f22a223e3c7690f8d3b16156811b092a1b0c17e87010e62389c46688d111521e743d886e50f9604ec34a92529d831adc300872a9d7f1b0c08d84951c4e22a43ce86e502761a3407790b30e55389e065901f2499)) (q (ReplayFast.packedGroup 6 0x220c29985e28ee70b44660471b8d86231c22c8772861f044c253909902620c3c45a86c31fba1c6c346904302121b8647882a90dc22c544b9897507862c22478c68d11e2135c3808b410d2a402c46588d316121c4c3fe880920c232f418884bb01a20f3a478cb15024634cc1188265033629da38dd099116a3f741878113094e23c41548b1509ae450438d808d1ed2498c58048f1a13222d47ee86db000a0c3c3a8811305a20c0c76348db8d1a235e084909a916b235c089430f822600141e086db061e1a3446d47958246231a187c113061e121c8678ac0832f03041d78196861f1c2c84c8113000a0f0436d830f0eaa413c39485d111e21b0c7ee808d0f2a0a941548b1104460424867816d1ee2029c9749285237a48fa3cacfdd0d861b943b9884b04461eb4588430f8226129c84c88f10d863f7404685a71ede0c3c3ca86e50552433c5844795909622a43d691f101822c02187d09911e2169c089808d1fba1b0c38884a7026200141e086db08820c3c152810911b605b47b892e9247d0c3e2698437236a1b9445488ab116a16344048445061e0ce41a182f3074e1fdc1b08795109223ce08f80f491e3044c084870b02260f040b68129057608ec7b882e904be0224473c2071e7923860ec904e91b704240b68473219e1c2c253904f1eb21d5432a85fd173e196c1d283a1011211b48b748d782121ba2456c109093a442c923816c912f1274885889702b1224e2a3835690431ee4173480185fa1b0c680830f08b247bc40146e9825202341628f70871704a45f84113800a044c5f641218d721a9c292411391c22084089813b07820e2c3748121054a0aa436182fd1f062774456870b13a620044f389e911ce23cc24388a9111e15dc371863f10371a342e88f5890031c2c11d82e9257a1a344eb86c311ce23cc454857711261b8a090c6c305fa277411192b1118e0c442be8579023e04843ff8801203e47c43fe914b0e6a02f425784b90e0a1c0c31883c9079e0cbc01d88db22211ba609d81130716430c385877713810e2e4708821022604ec248881b0e161b0c17e89d909a60cec4ee82230b061ba4478868d0e56174431f8899250a209c067838a9037238441081130276235c210870b0eee0bf44e2881b1385235e39f8cb111ad0e1624884d30676111436f8384942f03044eb48f58e7e10848b448f386da107424f89170742152c953872a91e3121c84b48e98d1a1b8a473c6c3203e47c47af873491c345ac08948d78e161ddc97f48d5893e107427848ad818241c240dc0c123e220a440f84d3090e0d8c19d86e9070e03547b346e9a3e220f4269848724160d9c8fb4113822604ec4f04197a55a05d2089c13b02262c7c08988210276206c3748197093e1b6c20e874f09e11dce3b986e48dd3044c410813b0dd2206e38d88f111ea206c50b46e9832e044c410849f09ae04ec1e088ad054a0aa43618b41119623342c6884b11aa224c37186e90672111446b823b13d1235e3718577122e152c5ff48d5938a235446b881a915b1b0c5a088cd10961b94449c48713b1206e24383c282274024089471b81820ebc17e8b41119e234441c87b107e611740ba46bd85ce0d962e683be82270d940cb849f1916044c26b8821027613647f091d1022a1af435483390e360aa40b680a71682232c3fe8f6711e6279c40d89c28e37135c0b680a70e022d0446588cd0ffa212c38d4365a012065c20e91690db61d3c0cb841d06da127c645882109ae04ec8e8811506721c045a08a2b119623342e887fd109605b4053871b054a0aa41b288e1137e169c11491f3015e19ac34b862115d90d9608a823b258e0d9238dc2fd0d861b9422c90a909760f2a1b2c11502da3f84354849f0d7a10e426c871b08fa1b5c1b287199ef2132a374c5771159065e410813b162e065c3748a0111ce23a41e1c69509ae1b0c17e870114563fe45a088cb119a16341e1884b25f211140af81610dca00fc07a83c7061a1e448fb80bf0eb11ba637487190d2a285c4238839119e2d0238cc19709ae2d0446588cf0b1a20e442391928dd3065c26b88930dd21a5451082230bba4ae2374c4d70dd21c645104bc1a03e2d0617e9128912710844498b1f8d2a276256fc23b17fd260e06783869127065c26b83c115be1b0c17e91291ff2232c46688cf0b1a212c3c686e50dc60a941868893078e4afa449c445138a08a452e8e9a8e330cec4c146e9844617742c1863f1126212c44c8827112240143fe888f0196124426b87190e2e315437484bd23ce033c1838172962f0f0497d4adf89ae28ae17e914093070bf48948ff50889211e1d791f8904304ec4e84287850e11fa40ec49720911f2e22d8fa48abb127c1b6841d07450d961dd92710a4904ee09d82ad02364b8c2ae837902760ab408d86c305fa231c813880b259a49bc17988a90f3a1fdc8df87cb037e14ac069858702ea15541b2481b815e08ec0958889005628ac36b852503f63dea2aec13b055a046c971855d0e1604ec156811b07820bf4463880b24de3afc346879d1052413c39587cb183e1cfc2e8807d01aa0f342218b548eef1cfc919458184721eb22aec13b0236409c937879d0f9601f455543d18ffa40148d2436781de465a09dc367023604ec1e8855d0b024b2454a82a5055618bc1e08a7f0e161b0c24a823b205e0ba417b92bd1c4e) (q (ReplayFast.packedGroup 6 0x15140b18718801f003c96284dd001e123436d82f10e221344882874d10b216349688e9485e3003c3b68ad082df03048e0400f82ee123436d84dd001e0bc438884d1220a1d3442b885910b6407c2c690051096119430b86950a623da408a857d02dd14c692a89e888cb3a540778115214a2762178c6db02ee003c178836ba4aa273a178c4dd06021db411d82b70e9a0a6c74a8329037a03bc08a8261221e2892007c48d06d60bc400784d1220a215c42c885b203e40144258465022a185c0b7c6db09ba1c443a6868d21663ee42198530801f0dac007816f0d1a1aec79f885b10963d3c547416f801e0bc41658e86801f0bc41b5848d02de3cfc42b885910b6218c2c6884b10461e3c7a78fcd0d861b9437185790d86046c5418a87125624b4964921d086e03cc07891d3001e21220b7c2f106d6046c246868d1e7e215c42c885b10ba032c3fe9057112a3fe438589eb209e3d6418e85d105ce4a1c13380ef219a04e415586df0c7e034c06a816f096212ec1e78a8285e30dac24686db09ba0bc438884d1220a1d3442b885910b6407c802884b08ca3da408a86170afb1a3422983e307be14c677387131e451196246910510b6212c42c900510ae407c2688617091a441442b901f0d2a481c89442f186d60c142be83d9022a123436d84dd09ce0bc442d884b1e9e3f721ecc70b0d76428c23283d885e304547b4844107821a3422983e307be3d643a68ee71e460bc429887f70ff62284441869d0a0a179a2bec36b091a139c42b885910b6218c2c6884b10461e3c2ec8fcd0d86389c37286e30af215f490383c1023610dc2668885088a212407991d3068a030405f88188bb30dac2ec8ff9a4aa2a3a2ecc70b1ff10dae24686db09ba0c043b6823b1f5a0adc3a682e5053642dc74a83290e1a06f4077811504c21a3435f854b0a7e0dac26885d922090dae08d84e710b6415c09c8075074e22141b550098336085a007c0bf001d206640788189ff31a340bb83051ff13ff623c80729ff31cac3028008996b13442468437214a32d4424803f0a5a15641bd8587068a3fd640788709fdb03bc94580089fcb1fd43e14fdda51629521ecc4391ed204541ec84528257040c0954fcd80fa41ba2a7c0b70c06087c2a783ea9f6f0ed420b91e887e71ebc065883910ae49941f94fa589b64a4c7c2471989920fa421284c91d7e05b21a9c3530e313e6620d83b52526136c1b691651f0a17dc1a6862a9f0b14947bc9074924305bc49084b11066215c79d4f6f8f5e032c41c885724cd3da608a816c9ecf3fac2244af9a4aa2be27afc471024e41ca7a6c37308fd23a647487269d8f151c7e848b3916637aa762c53503293afe1f58df780a2112a62ac1b300e525d6361926f25b122ce4ba8dd6915322a462a88b29bc3113c8919048867f0cfc8884ddd86c64a3442b88331f49376607f912c98ab407c8228c549b5b4a0c31e49fd800a27f2699c1b321ad341e05d8f609a03063c0c682e299830d8c1c34cb18a8e15142264c8190761ecc0b74c6982124a5a5f6c6630ead29e626892c091b7018c0154153890e29e2086c4912055039e46d8bed021a41ec08680e705720c1436d875112ea375c11d810904be074c0a94975861a37ca086c0e7055a25d44f040e781ce1b6c18282b91bd61d3c3a88975214e128c0868351163e0d646f08ab515560cec56340e792ea039c08d89e081cf0ae436182fd04d208ec6ec80e71fb21fcc4ba86c305e6340262ad22122952fb618282fd0db61d445f640e78466039c11a4c15a3b60f9a5f9ccb70bea436a086c087021a054a5f8c3df23c9236e26e800512ea236a5f6c3031bed287e0608abe938f3e640b94975860a1b6c4ba82fd0ea237dc1819011168223448228a2b047637740c38ec5235a487c50f84d51f6e271a4bad01112e92c7e21384f2962307e417449759682233482b8975055a046c80a924e92eb0c1436d8b1f162225d40b580b713892c4658f84dd235a2c4258fcb411196163426a901525f12c5e11d825f033608ba588c00514192c2629d8f3496033ce41df4aed891a0bf4361811b24de2ec453bc857209642a2515c48d2209279e26a92f893870d2c62149758c2249b4213874e92e711b426548f18832400489047e9883213ca13ec6c5024609f43f490450f6223c23f3c7e7115222cc065904511e3412c7a648db956a291445ac0b702d522ae2ff80b707d1225e43287be90871234683480185f22a3a370c45922f50f2e17e90208787046c0b74113891a0aa47a440058226067c0024077867601da187c2d12249067e0bc901080ef121c2698444800b0c3c84c8113026200141e086db0d860bf41e58077055225cc4ba8aeb092204244568b0909a60cec1e18b150e1605b405391e5033e111434686df0e4e3d643aa86550cb63c220cfc83d1086407c4178c150e6101de1e5909905fa1b0c1878113026200141e086db00ee1a34844810905461b840b6870b0e4e3d643aa85fd0cb60b44133819f190245ba03bd09905fa1b0c08983c1115a01dc37288a91156212c80f858d0f5a1cc45848aeb095e42521e5c3cb054a044c084823b04be066c51f471b9a6233d40678d768797044c46d81130252426417e86c3061e0f04400871b0446042415d889700ee1b9445488ab203e47c43fe91290e62034417984af09721c148f387fb0796) (ReplayFast.packedGroup 6 0x210a19ec48d115109f605388c0823f2ec408d848d0d86389c53b41138ada1b6203dc7e7001e0e1413e875d021205b43858913125604240b680a70e22123403d84cf09c6215c08980cb203e047c25382fd229612f40b882d1011a04640ac411f891a133c27188590ffa1c2c19e811f06763db440d83cc823f123426784e310b6212c42c87fd10ae407c065895b12b21b0c17e914b0e6a47c425e84b90e061c148f380bf017a05c47a185d10a66047c1a1833e867b123426784e310b6212c42c87fd10ae407c06586c312de25ac57482fd22961cd48f884bd09721c0c38291e7017e02f40b88f430ba214cc08f833d067f1cac888868d0aaa1b8a03dc92d1e96215c065901f05fa452c25e817105a2046403d85d912ad01ee7a5885b10961c2c24684dd00f60dac57c4113891a044a03dcf4b0e22123403d811385520be4373811280f73d2c42d882310b2163442b901f01961334246895f12c21b0c17e914b0e6a47c425e85310e061c1430980bb017e02f40b8905d15e60b4408f807b07120e1c296857b067d01ee098807500f6475c3ac84130f22200407a88e892af4954572492da4aa2bd2495c1150d7642cc7ac47e7870a1d74084816d0e1609f400787e7122708ec15d8bdb0682097a3f3c3850eba04240b690cf1bb21c2c60c800f08e6313c13e848d0d8624ac4968f4b10b2216c2c6884b17b60c0c609809b05ca1cac127868d25d201dc37189130aee210c04487e69087129c91f815890031c2c7ac865b0e4d0e16007838509ba2e3a3e6c2b903dd0e1613e800f09ba05fc3e68957091a2ad426784e310b6208c42c858d0ffa215c80f880105760a8c46b84ff0d1a0bdc3618731108612f437f905d12ca1ba4563838515552006400848d156a2a3c26782a902261b9c27149578bda1f3654f848d0f9a255c42b49658872310c7b484cb0672029c8704957a03e255c15d905f09fd255e24686c30cfa40824aac9831e8524b692a8ada9257495456b4913a4aa2b523e6d10509c6133c59546e5877202921c5c60504390da621d836886d7160c3e6427d86d61b943ae827d001e0a8c0aec10902561c2c0b68c4f18324a2c05880b517b600ac0ae846307151b96372875d06d624ac13e48218576042441088d70476244a483c90704bd24ae24684e705fa1b6c42b901f22961bfc410c10911ae05b411d92e1016202dc5d246e584fa1d741b590cf18860ce4844868d1386042c24e86e486ab0aec0958c4306aa0ccc085849d1ed208ec05892a503122082372c48d09ce123436182fd204204a442b885b0196407c425882322961b9425e82a502e2056422e8075070e2aaa474c68d243522862c18638910f118c21f882180560e2e040838a903302dc41047fb831e4b1a3f3c08300551f3636d86c30eaa23a23b9c3b508211b9e362812310ae216c06587e5109605d414086e705e601742ad8c110fed09f692a827c8ebb003c8ce45e78236307a13ec4dd001e05fc13e85e68c570ed44b984148bcf1b6c084816d08e6179c38580b70c5628d2348c78f17220562315c4dd05fa1d5439483db060632822f3c10902da02dc2f38a348c2f088c52845e7891a1b0c17e9021151d09f6007848d09ba185c2f382a905f21f9c13e868d046205fc08486908bcf185c2f3800f09ba05fc867810925160bf42fd848d149a3d2c42b862b203e1a348a586ff0e5518ae42b862b017e47c2315c6c30c5e215c42c885b0196407c8f8858d1096452c39a80bb018202f437184bd095e1c1430985550c3a05c4443811f0b962bfc4b28967088a112401f875c8c2f495400785e709ba05fc4aa89570bf61234867810915b613347a586c310b2216c431858d10961e3c6ec816d1eb2029c05880b50d1a00ac37286e3088a049c15283390c562b6406080d700ea0e0c7b88ad48bcf179c26e800f02fe0424246928b0c2e295415482f90fce09f434687728d230b441314617801e495457145ed891a44145e088568bcf12348828857203e2d041b545d9811a3dc21b5c00f09ba05fc1b0c109251628d202dc07502b1003e26e830502ee003c317805b24aa0d841b589e50bb21db450a45d989ba0c1402d925513ca1b0c24684d1220a408442c82f70b1a0adc2f684ff141a03bc852436b86d6003c2bec74120390dae0bb800f06c217641b54361801e13740bb83050c5e016c92a83610afa1db4541457d89ba0c14317805b0d86179c08d84dd060a016c557857d1569179e2f385ed86020adc08a84ff89fe1a422f3d25515050d860078177060a0d843a085fb20361cb438c80b700121aec39643618d8613740bb8305001e18bc02d848d0bce17b41b091050e02408442b82f7203e340439786130f9a045494586168f9b106c1a983352241185e3e692551502123488288571066032c08d918514950d8608d9255091a25f44c08353160e03042738857019620cc8c2910115e20d84212834b0932169c1d045ed82361b0c92a862f1ff215f454342f186020bc22f3c00f0bb30c0436d82f1856e3eb417845cb876a27322bec48d220a216c42588590b1a215c34a8cb50dc50d4e21c84db076a106c94983528af3136c85a4531818220cc06584bd09724732232c4db076a106c949862b0bee17b47c242f184760b8c0c682e50e1a0bc428780251916172c35f8bfe85e308ec14d82e5034206d4130825f1ef2)))) (q (q (ReplayFast.packedGroup 6 0x215a2fbc3f305e206840bb807b0bee0576239815c8bef1c2c26e83550bee15e41b5846d0eaa4484394810907c205b22fbc5f710ae3d2c94684ad169e270c5b744ad8182260c27384b1095a11540b9917f25ed17de373916d16090fce178870b034205dc03d8a9d07e612e62bc846d0972448227ec09f1f4d12e6385810902da1abc1f0872a87e7112c38590b90972215c7a584e5166a2cb425884ad0c36139c22c83f289732a5441980cb02de2a6a225c10b21790fce0608c8107e90f2e40c8361821205b21aac2f915190bc60d0817700f60bc41b0835507962a7c4f5845107e612a46ec810905aa1fec0b6928b014e02c405a844b22da1e1c42b8f4b09ce2df4245822316b2341c06c444b9302185c587802b1e96049c348886287e72dc48e48b06879713743a989eb07e6114417e87010896120c7a590230796215c360845f0196407c0ba87330176184c25c84db076a18ac20a870f066a0dcc254810905aa1fec81986f689732694525444b89a2139442b916d134a29321f9c45109a20fcc8118a7e87e725f4823435587e6112c42b916d06aa2c62225cf4b251a2dfc4e18b6287e70d54268890b09c90d8626e875307de0fcc1b0844b02521b4c16490a1097208ec15080c9249a07240608d7689730b24369812908a22ce411d84cd09f9112e528895710ae270c22582fd130612bc506444ba51a2c821b0c4d10bee0d821f9c4b906aa26221a9c36307e50bc6382844b05e206840bb807b137626e45ba8353104226ba382c2f1034205dc03d84b908970684178844b02ee1c1452c45cb8bfe0faa25ccb4305fa260c37384b910ae270c9468b6285e30684178844b0b961c1636991de8b9701ec0d082f10b96248c41045cb825213441aa86d3059208ec27ec29f05ee260a1aac35510410bc622581a102ee01ec3ae870508a213f42e5928b060627a40a582f08b970bf438085cb1e96441422c845709161cc446887b102ea02ec4b645cb85fa1c0442b80cb203e45b43998f630c2605d405d85cb14951c163ae89230e0a242e48589a582124a2a382cf4b220a26b44d58b6f09161c12485c90b10ad248e0858c71251629a449183528ebb1d744c4c4d113120bfc4c1498995c217de17e8982889706840bb84dd0ea217dc52c81a105921b4c09490e70952114453289a5139a12a40778163020e262422585a31f321be48878b70931311945b888850d1a2622225c44b06ba166437c49a5a292136c4d24a65834205dc2288a651e962ce417e84e709ca116422b913494cb215c51281a102ee2a7a52cc451135f255c52c88571e9626bc4d88b711f324a345ac4a59a2da2a3a52ac17302ea12f47b1495794a2215c7a58b0f241e255a528d16d15c6289617e86e6941b030465e928d15e125b653283b512d917de0d0817709ba1d442fb89eb821227324c1c98309c92736254812905920564369823b04be070415049898df2198432a83ec8bef06840bb84dd0ea2273437f84c90e1e11444f584fd09a217dc4b9d16d208d25b6532914714b117de17e85f709063d2c1e5885708be032c80f81750e6602ec30985cb13d117de4b8896d15fe106c7d285f707d202dc52644fd89a225cc53f90231312262c7cc84fc93d706840bb84dd0ea21d76228875c939b06840bb84dd0ea2114418189cd0eba27a655b902315091d76380867d0eba260c7a5475d8eba2a1a4e6c3b508360dac321881907d1260e373885692fb45b456d4973965a408c56c44fd95b613f458d496f8b4a1bea4b5c85712cf032c80f87330e6a12f462c480785fa1ffc403904d203e41149108f6292cb0a9437c4961858e1be24afc31d05c9255e0608cbd0dce12bc823492d8b261bea489d059027123a6386870f0e3e3de436886f88e3b1c0438e42f19a020bc2460cd1901aa35d240dc2cf1631068640d81a09153123c1538f4890371374182817e8af70dcc20744b989a213345bf42cf891e046c17f86cd238e2ec425890a8834306841ec807b09ba05fc3b6892713be046c1678f3b0af6215a167c4b1095e133458682ff0d9a42a215fc48f14f1068615f881b09ba05fc18082b700f612e416789df04760b9438788df03410b3e42d905710b2163426e817f00f6046c24788a908a2123c180823b05ca1c3c17182b7034200948e29205059e066c93c8bff00ea1bb40f741a184760a6c0da8d01034240cc13048a9860208ec15b829b09ba1d3474a832901de04540de8ac511d2098240dc07b0972215c065901f1036422c4e7481b891e01ec15f84b910ae15ec2288857203e20cc065908b103601d403e8a8b150205bc25285a9150a0db420b83a89037046c42d9057059f3fb409c42bf857e0b3a178c4db076a106c94988010fce3e142cc85f7078a152c1f242bf89ba05fc18082f10e8e0afa3aec0c119790b3e03d82cf097312e42288f4b09ce139424784d114491c167cc835316ad0b3e26e817f00f6215c2bd8747059e114438283b508361f9c400875d003a008c00b87fb0186058c8a38c1490031c3c30f836a8fcf007c01283350186103a3aed2931f4a40cc2cc83c48e0b13740bf901f0196422c38282f7070a08ac0044705950a1b9e41980cb018217660ba817308ba43fa2bdd16d151915b608d81748a63123c88244b989ce139424784d114610e163a382cf06510dae26d83b5083625cc890433f811a) (ReplayFast.packedGroup 6 0x13e4519875d148a28d417c82a70236114451e848922da1c043ff879d197a0c44069813e8ebb05f48628a4289f305f452186d302362954250845120820af451e8a450dee1bec24484d50d1a15dc2d48a3700fa469c11e8a39083228ea1f8c3f102fb055c0bd817d146a04c409d8a3920ce125c80e823882fb04c40be813b147108e651e8a59148905f651a8a41055a055c7ad8a370b0608bc03e8223245e3aa40f18cf482af055c4de817d21de28dc24984f9148208e427a84f70942106403e8a43231228ea11cc4f9148205f411c8a4309421d2427989ab146908e627c8a4104721d7452244f982fa423c64f8f7f0e7e28d40738a4282fb05f427c8f7f148513e60be815709f226f20beca3902ae26f4520817d14861dd4522823924da41f451e8a370b0601f480a8cba8473055c4de874304711dd60be8a4314821d7645089ac82fb290451c8d0d148a18342ee89b9146a1d2470a415782ae290c3ae8a33094605f458f8a4109e613d420c87490c5228ec51a822f05f6186c11183031d2d05f60ab8a4302fa1d1413c417d82ae290c52089b902fa28d20abc9af02ae28cc520817d146a0bec154877511e228da3bac223114228f424385830ee926be25190dd137613d20abca410eba290c0be815714691d76251875d148205f451a89af137334344dc8a448ebb1b4c3a291de82af0d4451b83050252128c162815701de056c03a8f3f148208bc11188a1147a41fc3ae8a389e7f128c86e80e69e5b41845664a6594ca05a277fd1031e593bee77a86df1dd53a5690083449d0f177c015423d867608f23efc4a905b2472a177c0310a560e0c22183471fea16220ccc1990f9e07dc001800d05dd06667d487df03310eae01983ab1a0f17d479a4cc18a6a4a7265accb51c7614cc71a4cb58a7614d478547cb9066407c3e54ca183f200aa532c73d0e160fdc827825514c9327e3a5908e992b123489d4c8182f2039a62cc2d303361c7c0f34c118e7643125e0c6d320312ec616c8fd6974f016c8084ba58212217e16a902c900f1ffc403885f203e115c8584b918e7243125bec4a10e7641025bac6b30a7a0f125b8cff310d92dbe29b84431f423f3c34f4b599f563cd25a7cba71e692c863198866963719fc3438264963314e401e8f34931309b44c447d18f921f44587c1ad000e07da586c2a724252c1624f84f09607124c8404aff822202cc0b64af981ca03d257accff07063b82579c3bb08292b8631a86371e5d2b561e392a094ef3d1c93a80d893133f1c7ec83ab0a0608da4bacea90dbe3aba483cea70c6a3c72455c3b5083622aa407c52d180e0d1440787c288bb1edc79a445988b211741c44239946a08e451e88a115da28fa11cc239146a0ab44788975146d23c651a862f20a2241a11cca35055a18bc36d8a3f0eaa37ac7a58239057228ca450c62f0db649b44788a4511421d3a478c61124da18bc3a18a3511e228dc20e8907845e241a478d26d0e8628d447890cf137923c6156897491431c044d68611131241444788419146e184c51c913d0bba233c44a88a0931318bc31480c9131129a651f84b314852996616816a94b31a5440547cb8f961cba52ac4a109e129462e185bf05cd2936206841106ea030a512c4a90ded1cde02e81ac85031b3414043f78e161ca207bcfe701ed0fd61fb83f508b645c211cc85b0d86047417d823887f305d40b9845d08be12ec25e83f921061cda506c6e7124624ae42b892a93d300bc29483c7139b0e0c1a249c3812e07c23aec4a3163e13cc20c875d148113e624a8a3909f24374861873f092e28dc8c38a3d067601f451d8cc1103e20cc42344f989f228f493689bb8e96039c51a44f9948a125434a80e7146a1d2c27c9187146e28ec19d807700fa0d8c88b49b9860a1c4451c8a410c1a08bc2ee82231ba126be520830509e626ae1178419120f088c3aeca3b0c52186c6e944b380f612cc80889bc896712cc5768a34896701ec24691ad147a0b3c519876d148a1a542594263920e098a259d015223105f60be83f1a006290a0becc9f148a1c0425186c302fa28f430889ab21de106451b8a3b0b06186c8bc8363119a0fc4259875c935713744d5417d993e291426a8695107e121c077817d14661b0c17f9069228223342ee884b14721b8c8778583146d26b651e9015107d23c626e874911e2290c4d5c005147126265ef8a3b0c3635824c1c0b1016e47124abc2fd12ad25b609486d312d925f6302872a92db0b2487349698d661be24abd01f01962952495c17502e6116482549238f5e3dbc41c845507ed242e26884e4895b1b9c42b84ac90eb007401180c287b30f6449548218906486a40cc3d7241120062428fde8ebb12448f5470589264192348c3792301185e08e911c8bf7134464a423d890a08f22fbc4891ff50d4e24580c106a512e6233917688cb12c443a444b85fa0bc630d89668343030455e415d9dfe3bf43188efa80b70bc40d0817702ba016a1e5c0b70c0a0fa202dc05b05e21c2c0d0817706060f2a05ac3b50e16306405a43f38ade1e9205ac5fb08362004232872b0a963e9202dc2f1034205dc1f985f713d6112c38590b9095212e402d8f4b05fa12b457f86cd024644d4272405b8e16215c43188090f1e185c17e916d160625a41118311054a30646ec8473021205b405380b501ba3d7c02d4617944a)) (q (ReplayFast.packedGroup 6 0x30220b7c8e50e1605bc81f89b282df147428b862302de006449f861b11f21b6c74b8c4e91cb01ec00c416f8032003c472851d0a2e188c0b7817b136505be0b7893e91cb147428b8623003224fc012801f0e86313c00789b3018a2e72471cf311e2a110c6d948d38d2a3f0a458cca904b6247a3d9c2ad0552238a362c6c5023a21223b0c9a312c623bc458899c82df186c47c4019803205bc4a6893f0a3a009428b801f0f66234c3a289910c46186c06280c10ec1234e3d988e5127e0064060801f004a03140b7894d0666234c823904b130a30846c548e5803225340b7893f0666009400f8ca901de09e447280c50182234c8258fdd1309234e49f851d0a2e2644311861b1b391ece4a6900302dd00664a6816f09b2006449f890b0f66234c62789b691a71364618904b208e40d447e89a31fae266a3d9c70105fa05bc4a68019205a046449f80c102ea1ecc46991270e66116c0cb8c5f208e24ea485c3f9127d00664a6816f127e00640148025003e242c48883f912ed24468238963209625743a283630ed209e4471490b85f2048c0b784d9127e313c4a88caf11a21ec45e9416f82de251a47cccc5189d05be0b7894d127e23e4488851d0a42145c287867b01821c04256890b197a0bf442b88331276211c499892f14fa24da488c8f9003e0094062893f01821ce45f18c4e91f31374217801f004a031449f851d0a2e188c0608c5f1b210d4e25283a682df25340b7805b003e0094062893f01822f2c618893f018224bc17f8a0d06a6186c49b8a75129105be4a68911127e248447b8f4b10ae20cc0658025003e016c06280c10dce05bc6b2895705ee23e4820838511c924861998115186524464a6801f004a031449f80191222023c02d80c1199a01f449b491180b629d449f88b51222248253ac42514e9365e42b901f195d248e42c8f3a9243046c06089231241322664585210a1e1afc0bd907d19120b2c60f4d638182358a47dc005134123ae290850f0d7e322447e88fb11f223dc06088eb0d2a365a4b8c33320b225c2820c6670cba410282cc11508a5322e24b8c8a8b970ccc19b80b70b95413625282d723953db62418f6ca09710a453a504789421d148335043819e33fa820c333066e0f9281fc4d906d140b6369902c85470a8c627503589b2313a816c4d909424522261c4c7098611fa7d5c5af0a6a178c7d592a29f9b046c7e648158bf22052815c52b07063ce2813c5b52531408e0688d84a03b0bdc64a501ba20a115c89342cd859a3e623e5c61b0f95406682b8fde935704744d55013854e0aa44e545818d8a0be40918580935701f424982a7135604fa581c11b22da0a9c58147078d4e1c1a806c4ef1d2525be36982c712dd402e36985a5058e1bea7fdc0ef0bcd3fe603d90109fef20d48094b038f3a2c0a7f9c123242e0a027f6c2fb22da0a9c85d496f89421d144b7449b893641221fac61b07e90fe630d82fd07eb0fd406083f89eaf116c7ab4fe789ba00b2409c2b7102518669288461096e18627efc49320c53f7624991aa9faf0d8c3b44fcf81820d8c08d91a916053f36249807d234d3ee60c5818903cd3ece1cf843292570fa404c8a4c88931354224435381820d4c373892a846f00d411b4fa1803e00a40979148889312142244f9982121fea7bfc05106b13dd620f91e8847b134c11e4c2d985a05b27b8ca4d01913dbe1ef910c9ec715048d84f5f826a00c403f4f4f86b2448c40e8de1086610ac233865308293d262ad8587255e3e6a3acc185012e015c3ac4f3f90a6187279cc03f1f4126260728988913b3f1c44e4f0d87321eac0474e9789b21d52742c04f06b63ee47e842858cb20a12685c04923f51bce23c86f299db162491c807e997704548b14c1f9c36383c36f8dea963f0de404747098c1a182c3848f3892cf17f41fb483585fa259a3d7cd0b07063c323d5d10b06b10fd63d988d30f5e20e4060861b07e9176641a87ab0bb12c3e25286d3058e472a520d1ff030128fe22b813e9477042c24e8158939b12a416c815a937b121c34a86c321ed1c1e3839172937718141fb46e1855a1b8460f49b9a18204da436c5a910d926be1bc833b1a3e47946fc49ad8d6a4222463c07d01b9171e08d82ad118d0efe2e383be9357415c90a490582c6087a481c4a521e92406092902c91e33b2c0ad48a1816e0f9a436c4a50751140e20186288537063c0c5829a846f14b44e6400d801a001c13682370a0606ba42fc55f0b722c3a3f1c7e31c7608346a247e38422083c69147759f8e3ef47cd850110d91da617e811b032d1d766c68cd1070636223a4ce71070633b22e9c07b0009154e29e860681ff049407f885e89f306f419342eb831e063417543f1964e001459f42399f6602b20becf7507fa0efa016ca3f02ae00b40bc89bc805b28fc0ab811b005a290c0bd8a35055a05f4463880b04461a345208fe10e7e08e2016c15702fa13b427784d90e761d143a48a45148228d4117822305fa3a4c7fb8a33146a088c08d8451147a135411d82bd02561b4c24482fd0e0224144808e9318d63a24742802d0f0e20f445d823317b63994386870f0e3e1be4346903308921c5c2a981b5026a174c7268b7101b508ce16f8f8c805b241448188ff1202032c373896702e205d451d861302c2057c05d80bf046630043f1802d0ed105f60be8a4307e2) (q (ReplayFast.packedGroup 6 0x940b1823b03360ae45ff8369128e053488a49478632251c11746e9863208bc18180a102f21ba44d284328dd30c64162822f0192100484f8025256e3edc04686e9094e0e9c0b188b71d8e251e10e84fd128d25768f4900712a30ef434b494d894e02348034947863208bc012821d121e07aa443c09902c6221c265414d8a1e1bea0a1c5450439028618c80c90606050c0a6817f09ba13c4233846908d608ec1508fa701423e1c206870f0ade18944a0c229005924be16e892e829b0c64181823b029924ee26d846d080e132a0a6c3190606050c0a6893782520424499c15911ea1a5a0a6c12908d20534497c2a111ea3e9a41ac09f01851f9e94592b702da23d497580c305d201bc26143698e160fdc45282e882870c645dd40258632009433286630392050c18184f108d211ac11d81df0541050e0648319004a1964332864d02864adc1b484c902fe0d84371d2eb17b50da618c817f004a199432680c9149a02641b04143876a24aa012c31903be08bc0e480c909b60c0c0a1818d013e0b7c16d81fb01860da403582a10dc600920a1c319060624cc497816303aa077c0f0822f0392032426d821d0a7a24dc3f3817f028624ec26588df05ba20d423c82a0927711bc236843b087a439c206893b128216a438f85f3086525063aa8c5b012a2f1a49dc941086616a43aa893a928318143a9893b9746330c62d841b18691f9e0b183190fce131c5ed47e786320754117821d0a7a136c26588df083220d43f38a4d06e6008c7bc4937863213245ed46e383be1b8a499c92f02c60c640ea822f0aca1f0631287a50f8124be18c81df11d60c0a47ac09902d923be019875b17ae01fa46fc4cb0e163e8a41acfb7063208bc26d840d083205fc0a6814308fe15a42878f909057157c1d547718f6e1d2e019875a8dc714fc5ff45218b5e4a8228ec1a90a2f1dc4435441b8b72106a287c6d30605106e145877103ed0e1616f84ca80ef1d543a986ed0e55009636a8fca803f0e144a68077128e003c47c87e7083624ec267841f126e136c19b851d0a420cd401285170a1e007c06184152076184c42b901f22b6313c33d438580ee251c00788f90fce106c49d841f126e122c19b8335004a007c93088570dc624cc061916d082a24bc329830107091b8e03b894711f2003c3f3841f126e122c20d893b24c2215c0078337066a009400f883501864a4203bc8f900ee003c370c421226101de00788f908420ccc03b8a7b11ea1cfc861893b128220ac49b4077801e23e44a686c3066a0cdc210840d0c26143c4a8870122b6232c466858d200a212c37089410d2a135438b85d111de121c371893b0aee01dc48b89368dc3003c47c894d066a0cdc210840d0c2625448ad88cd20ae212c1999169123e32a4638874b0d1a03bc46f86e1126501de34a807692930e0c684493f83364bb247cc8f91253009400f80c2924324cc111894885eb0bd479a427b8132100c13d491b8a52155443c915f0b0d24563299236900f0bf4403480f807e2dba01ac035101d12ce259802c8e8301043a04911892a289a487c09f0d2d242e0bd8de891fb133c7b643498a760d2247dc5371e711f9e19b87e68f6704b43d940e78e22039a47ccc61001d23de2628c8e86cb028c1b248ef98e6003a475c301162d239608e8f6a8f270a6c3c948878876221a05acc47016922860088ec28d230f0434847e78fce003a409c48f21991ece0428d328eef0454973434980820d223b0c13500fd1d0629d8e948afb14d479a44e9812e2f0a213ce03078e37e2212c53525450f9629a8b4e854705ac1b0817e83ff08ec5ff81fe82df066c7c540c59e3a3c8c3188f24801f003c15140199b1e13bc6cd400f82de006449f8025003e0f9460d8427018a251c246800f02d203bc212911b09d246b447b44e99456216c82b800f02d203bc246911b0db61484287912b14f2289c152897120ee0c0419590410e99109624686db11fa03048d58d5b1aca266c212874c884f0064213800f235a05bc29080190db6143c35f8427001e24fc012801f018a358c60d801f004a03140b7852100321b6c28786bf084e003c246893f0666204c3b0926110b6415c27489b111fa26040608a2708863562274c01902de109c29086db0a1e1afc00788130d2a49544b8442787ca23ec00c43e5833e006426e800500321b6c290851702de143c64586bf02f6204c36c84d91f42127c240816901de24fc1f288ef235626521f2c6db0a42145c2878c8b0d7e05ec40986d909b23e8419983370a3a327c45a860907ca13a464442a382de006436d893f0a420094287801f054615f44c9898f19161afc4c58695000a03144c380c11b3e1d3c2138d928afb0a8c0b780190afa039c00289a102fe0d8405b891a8afb0a8c0b78019000a320400f8025018a006436d816f1916136449f85210a2e1d042be86d90f663e8424f877711ca22d427588a091cb3f3c4ca48a186660cdc450477791de172c475474182de006449488d914b224522bec5210db6143c35f8951047615f43a08a5912811d0647b82fd137915f61528bfe8547006436d816f09ba24fc012801f00f6031406087511ac905be00c893f004a007c0b782a3206a15f44c78c4f00f603145e4457d8e8215f43bb890f0ba6303462747778e82259a311c70b0eed05be28e85170c4605bc49f8c4f18be) (ReplayFast.packedGroup 6 0x3d2c3d3885706fe1b12162c65b18910abe388872510f2314208ccc5b00ee30f43778119184e078c1658b8d00660abc629828b0f861edc3ad42af8c923f9c3aa411980ee073461e407780ee309c162811908121eec3f782ae867f0c7462d42af97ee30dc19f82af17a10cfe06981cf17190abe61f8c37061a01b42b581bb039e09a45c682af01aa04d43b78bae82330b1461b8c3f061a313429781950f6e1f5408c8c510c6e089208cc33f02322fda19fc439008200e46228b9f175d046646d8b8d058a30dc626852f032a1efc42a888306d601dc61388db171a019c1628c37187e313429781950f7a1e0c186818b054a064421d8439087e311408c8baf042a002462d808702920cfc0158417012202b208cc077184e062c0bc816317ca237c1bc8c4907c2046462d48df858a30dc29781950f7a3f1403b8c27031610f421d8bb911f6314c62b856f14cd236e16282a5032201d40f748878b7a189a3b7c16317c91c663338c48858b0b1462d8719054a11bc2318bf71892199c277875523861d4a162c2c517ed1c6603b81c9184d1ba61bc8383188a2fc4624441787820f1c6248c5109de196c219436b8286012421c91e1226e0d7462b83c10a8e1b7c628863709f6161218ccc37175e03545c641438732312208cc4c508da13bc2158c87086501de1b5843900ee14ec29a852f188a31446268b9f251e1ba45d7407786d601dc08c802517ed04662048c3f0f761fe408c407797ee102461f87bb0ff201dc08ccfc9186d01de03b8409082e31140208bd106d61c645d7831902860844628811903c2313203bc409082e31140208bd1169e314c1b58719175e069c1528191098e2e340698c4917ee30dc18c8653045e08440f58c5b09de01da38cc71908121eec61f82a50ede315c3fc846f08c60bb41798305061a1c443898c3718b6314432e81e10df21d3a3b7c19106d610243da8fc70e3230fc3b78c3b014e21b612a816c8edf09b41b38be5014e10e40b581090ede085461b830d00111dbe0128bd100ba078486d8c4c8e331ba41b546e38e561c4c5224417882e2ebc38c87bf10aa10e462486e3171a4a3c1cc9137189a47841ae83dd0ab6315c284850b18a21b7c2c2862f0c62189462946e38dc60daa38cc36b00921ba65c686e3819e03545e88bf7004a30da20bc7bf10aa312402784391ede0f7c62692e906b2156c62b83790dbe1622204c409087214ec29a8c4518a22e7c3af8bae88133cd401e803917ca2ebc1e5c16317ed0dae26382e682330464162c32518b5046626381190547009417341198aee14d40ca87b51f8e1744152846f08c62f4408c805d18522f9486d8c5304da30ec12a8f590df2316c141c6510e9d05e6021843b087e026446d4119807a14d407782a5032213142368bd1169e0464629826718b618a420784ef18b9050e11781e1189a04662978b4f18a6194462d40b588c64b72050c9890ef5009605080c906320bdc05d80b506da00941da84171f6e184c32882c510da0c0c28782c7121e071c11d8bdb05421bfc08c91330e65009606480b506da028401284db0632050c0bf841d256a13b41d0895d18fe07740e984090ca205b44a392a716ee10e446f4143819202d41b680a1004a4adc26d831902f2129c4a68667079602341d381430ede130c7e88ec70a962ec439587568287143c3aa40b5925200940648319016a050c26e817f0546143c25483cb0506130c1818373059225b44b48f78850702d40a184dd0632032426d817f0546143c254836b256e0c0c1418c19110d0a0e05083190546143c01280b5028613740bf84a901920dac18182c90df21b8c14186130d1a4adc88582f702da03bc442896b1e8e4a345a246e38cce10ca1e5c12906050dae26d84c51fe10da61e38ca485474adc05a83190286137405087510e161b8c26e82a2850724ec20640b58142032418c828306d21d5405a875086d303241da80a106321064162865d0ca224aa162c22f07961d3a141c0c9076a028401283190a1e0a0c20c84ed208e0c0c117928b016e0b1c1f38df70df10a0e18c817f0952143c05080250dd20b244b681290df20a0c385892f0ea6058c32e871885070c640bf80c9076a4adc26d82c50506427c4438c1485070c6406483b501420dac1178753016e181475f928a82870c6418180a11252032449984ef02860a0c32e865111ea132416f9293149a008c04c8f7906d200b247ac0a105061944064831912762f6c206822910990a0e05083190e9e0ae4385828282874adc0bc918b014213b401283190e8a143c11782c71eca1be40a1829711e9050e18c822f02860a0a16ec5090a1618920a1c92901920b7c16e84c3125e0a841b98163037a050c7bc493381420c640bf89330ea212a4164893692674adc18c870b12661b8c0b6493386322e3a47ac19b03d51f9e04c8fa68dd30c641814369834a0872162c43909950a0e18c822f256e2f6c0cd88a525d6251a0a6c4852129028618c8303019202841ff840109b6053421c84cb050605fc20c841d25f50a0e094810b093a130c1478932829b0c6406480a1029a10840bf810906320c0c06480a1084205fc09483ff09b60b14499846308d224bc265414d86320c0c0508025045e1ba40bf84eb029a05b447a8c7f041a3e9c06181eb00d60a0c14787e6829b028418c817f09d6032420c822f0606)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3af246dc41921f519c611486708c4f42fc6eb451b8a2a146c31346718bf2166c33846238c463f9a2bcc4630af1227617d89aa8b9f0eec2e748938daa0a7a447c5a5127d21de70a82111a41056e093815a90cf18dc7004831956e186c561480f89920b923f8c4c907cd0c8e1918dec8a9b150c2a686f88f4f105400741ed83da2e540f4479b87be087a3cac2a90f291dee80b82a717311dbe1b28384869329041a4476b99520f7c8b446d98cfe1b623b0c46708d215d238cc9751d151bce38582e88dd30cd419b840d001d1b8e12082e48c5b172431646df88ce1bca362c5910a490536269814c867b0cf484e469f86760f32005c00b0d3d1a869228d0e8d37088406988c08d1714247ff4617844e0c9a2f0c88f0c75167e385816b0a6f080c17344f782d608441fb44df84861a2a248c4f309ee12843a74471a03e411480d4435a0ae2394077891082f305e48098a528243048486f8726884f12a416a90e2882f124c4119057233e0e1a204c063080603321e5c63110cd0dfe299803b06890dae318916086d3373c66d80d51a3d0cfe3c08fa90de90c862848bd48633025420d42ef8d421a2a122c2450d150ad63808cbc851b0a3423f42af884e347a135cb79243e120c2448a2884af156c5b84251891a120c5bf424b86d232aa10cc53516b217920d7c2d30b3d06461338725237105e61569013137d053e1898bc2828714e479a411984da03962af81aa81433f14440887709f6161a03bcff50b0d00c601883cb014100c661f8031186e01dc60784c701ca0c3461e824b05d1039607280771062303a072cbe500ee303c050843908e2118c1658c3d01ca094c62b81190286053c62284430a6e0644109817902b227120bcc0a100ee303c0c4817903b607045e88c4d184e1b7c60b889d0d3d06465f28077181e03941298c570232053c6228443098e10e43958ac6829f01dc60780a1087222dc1ef8c48828730f403b8c0f087204d45c6814f188a050c2f0414f98ae01dc60784c7029e1cac0cd8a44829f01dc60780a1026a2e34624813104260f840ed914f189a0de436f880e8233315c1658c3d060a028461f8077181e10e43898c5104260464098800917ed04660508077181e30fc3898c5108722e7c6228443007e316c38880fb0f361dac40b87f11fb60ad41e086df25e2195462640e5987e2f9418282cb187a30ec072826b0d36137a050c119014201dc607819b059607040ed816d189a309c61e8077181e11bc238846304ba094462b86f918760a8436f826d14a50466018831881cb2fdc19f8c40814300c461b8c3f00ee303c0b68257187a0c34418403180ee303c0cd80e5171a01dc607811904ba2f9401881bd03a207546138c3d189a01642ad80a1188a0e0c3b0877b1f8e06bc13682531875028602c8077181e09745f28031087217841bc82530ec2028461d411981ca01dc60784c7087211b42318c57023206f40e881d5184e30f4626852b0dbe053c45b85e107520f7461f86e318a1053e626855b171a016403b8c0f188a0e0c2c4886f1f8e06bc13682511875046603b8c0f0232074461e411981ca2e345f2803100ee303c21c8135037a07546138c4d00b2156c29586df05de31142f0837919d9039603b81d3181d01de03b8c3d023207740a78be501ca06441e58214829f01dc61e8119029e2f4401e82af189a1d6c3da8fc7182e0c820a7c03d055e3134297811901ca01dc61e819108da118c10c8bf7029e0dac61b875b0f7e215410a804302f2462c0c5837924d6309c5db8409058a314c317837f246d0dae03b8c3d03ba046210cc077187a046401e81dd023201dc61e875b04320c860e58c26863f01247634219855e31342ad811900921ed47e380e5032210e439b8bd10432050c1ae42198a22151c0bc8218858b14bc2ad8586855f046403b81e31879046608c836b186e01dc0ef8c3c82332e340728191189a0abc08c8c49058a0872157cc4d171a00cc3ad87bf10aa14bc1b58c37055e01dc61e8c49063e314c2aa85870b1218bc36d8c5b06421d5218fcb8d00661d6c3de877d06d630dc1578077187a105c5e8805700fe2fdc098831f02fd105e1b58c370ca60abc072819108da118c2019237086210241d383dd04390dae6248b8d06d6034c5e8436b971a088421a8417189a0dac3258379055e293a1b5cb8d044210d420b836a886b2e3421a80d5175d10d65c680d317a20abc21a8c4d08120dac21dc64b246d0dae6268b8d00661d6c3da8fc700ee30f4629828b06d510d6019875b01a62f443df88550f6a3f1c2978bb718a609ec6038c26882f03940c88119058a0862204c3c107be1d04622437f89de316a1b5c1cd184d0abe62482af18b50b1621c8379070631141ee8892855f13bc5fb411988721ba2072cc5b01ca1c640728119045d00d61c180348233039403b8c3d063e2fda072cc3700ee30f41698c3f00ee30f41658c5b098e0394629811918ae0abc3958fe70c861d52157cc5b148a1d3c389864318a1046603b8c3d098e093c17440e5823231342978077187a06543df885511061eec3cb87b51fb2316c31a85551772161415c82d1058a1a3412d824f17ca30ec01e82af01ca291457c80f909be185c7ca42c598b630fc21c8c5706d62914389869518a20b14536436b8922316c263843508721cac7f382c5139229b45458a73023a) (ReplayFast.packedGroup 6 0x10ac0e083ef08023954098803b01a23614031852d02fa326464b8c9b1be605240a881471b4e11fc360867901523d1c42b901f01c22edc43788551f8e214c3ec80e50c3a2eb42db901681c3060c197848b06f60cec424805f01c203da33cc0d11b0a1d8c05642398aa6066469d807700a63a4411687b50f7a3ef43c18ee70c8a3bcc0688d850cf202a45c482388cf300ec290c0d11b0a02b404a8239921e39b2116ce2f0a7600ec79a41999a7601dc0298ee70aa60664748817d09ba10ac81181af83b6496a0ccc5531a76014c0be8e2f1de20f1c748862f1dce137421580d11b0a100c2908ef280ef014c74889a11a75014e2a9819900a501ce11c834480a7154c317805302fa13747788ee70ca610ac77985af03a638bc03b8ee100921eac891918b232a08a411681dd00e628d475e91fd02f101de56a8d3a80a734ec2a981af0c5e05f426e8ee70cca194c779805307de10aa029c5af1dd6155467f80771dc2014c71784251e7e1ed203bc5550a520e0c03b89e8862b025404983151cd9154e0be84dd08663b9a28ec547236114161e38ee707323b821d5cef306323952161cef30812361209ac13501f50a6613790da8523034c6c242359b4e058c6f9422f81aa34ea0bec2c3045e05f2119c0991b0908be016822f1be605ec4db89c4845f25047488df3045e0c2c15c8678845f08bc2fc8233033639b48438e2f042a46c477087db0f6a3ef43ee8d85136e0322119cc99193626dc3b7422f860a402416d8303057208d20d7cef10333197c773417d858608bc7c4822f1d220b0c13c817d11aa03246c28b851f06066458789bf11c9066646a80c91b0a19e45c2417d845e3a4416189950332268c49089b10942295436982c70dee1bec2ca853f1932326c0be84cb12623de20becc9b09920eec1de817d18323e4c77985531de218cc54d41999be60bf476d8e9104f23e0c13489211932326c15c823b25f63af452e8eb3055a3b844b684a10da643140d786fb1f46165411a82331cda3dec0cc81891c5d08d60cd8905196508be161899d0522289c161899d132a37cc28e822f075608d2148c2c3133a08bc4ca8df311d60de424f88d509e218a40648ef31b0a08d41348c9919361dbc736850503ea38bc3e78fa90f8a06046148ee11caa0e341488299052e24a2475c51d12c10eae1178269075624fc7b984ff03b2272228ec99d045e09e4475450583a606f41078cff1caa3bc402b851c833314ec0c081990f6a14145c949fd87f611fa4e4c1c9038e2722475c9a3004a01cc6c2826907562bfc475808f02c627f2039c26900aa04b40d983751caa01cc0f081d31dd62fcc7174a2791aa27160648b851b092656181867d1db519e6182830312663b6a11ac269047640c475982050402080c7788e2f1a7605b429a80391e6a1ed43de8fd91f8a08d41bf86791dc2076477a47df86f210aa1d5c1dd03a2077c0e28cff1c5e3bac72a852f0ab60eaa232c0cf1a750c762b1806103590c5e60b8e54862b22946c242c385861f7a16bc04302d90b0e4e28a2705ae0c0419482c313550b5e513831506520b5c4d543159be605dc17b8315062e26548fe868d151245b445d90c5063a11945664995936626541558aca944f08b44e2c99b138a2ac40028acb0a1e477a506c40318cd25fe29a83aa8fbf25fc3ef89c59db60bf454c47df92fe266c558800515963b9c28787df086525fe4bf8a0d13560b5c1948301144e36144e28c9919362a2465e8ee70dfe497a513c2d71d22034c7738cff08660e7c0cd904d0da24bb2506c22712ff326464d918d12fd27f68218d3a93932bd477549c5885e3b9a4dfc11b055a4b324dec9fd140d26de2108ee693672bdc0028b1293632a4c0028a9c935f275400289de93572ac40028aca92ff18344bf8ef0934b14bc68349a3885a3b9a38ec4d70e39268606a8cfe933b05ec6f9497f92fe29124cdc17f1be509ce1398b88932b283c0028a2892ff29cc2ee8a608657010c270431d9e5a2a2218bc31706390c8e653832a862f0c8c18b897e863b377c75e831d1d6d264e17f90528c37186c91a49918c362a52191c3231db525d67bc8974931f08ac3a38328931708ac6414987833608a40f449859f5232da497c23b125d26067b08aa48b5733c40678d7287230e442d548ef80b223ba4bbc8150452066c0fc821692eb441c173491b8c62246a4b8c2ff1fe525b64728a9c8c3b157c30e417d898a05f2374c6e9180106be35981ae879714a41e5496b80661bd21bfc3c706fd137e38684de92d3013c7b748f7898223da384c0af0e11259622089ae827704c409d462b89b618aa1b5c55506d51e9e36b84790daa459a362c3b91f09173e0688cd2866f187c0fd85ce85d7136c36b8f4c83db0bac0f6859b0d890cd619a83370f4d258e09681b30541258617e8eda92bb088c561477b85f61dea4a6c6d312c1251e21c8cb11f4507fe15c81fe927f0ae456f492b92560982184c1fb03f2149401586d7061117ae34688fc884f1c2c39c86af05aa109c86c859921961cb42f5865718321ba482a493b8da21b3c40a488f8452223a49bc68d12c924ce182867c85df1c2c367824305dd178673384ef1cc90bc630d82f10bc124be0cd8bff1257432412f492989860ba2488cb11111123ee0da81e691eb180c5d548e584462b3a46fc5090b364bb2185cedb0616)) (q (ReplayFast.packedGroup 6 0xde41cc8bb71dc221c43db87da80e7013477586350856342c1f78ee11ea6225c3ed404d8cae3eca017cc99193600bc039804d0a923b9c07bc2110cbe1c2405c40739dce38bc017821109ba197c2178321101a33fc96f80731dd6084407b854524fe3bd43938ee109924b5404c80b90096369c58c91ff205503de1088c9919360462039c2111932326c5cb8284805f01cc01740778c8a46ea039c04d04263a4467f80b901320a42017cee719fe3a4471784dd005e3bac039837912d614bc3df885501a616da039ce2f0a5e3a4421986451de614747708af5176e21c43db8180805f38bc74889691dc214ec26e865708660de42e880a725462c2c3a087b5099a3d2c7de885901a61ff46c283cf0aa60ecc7798b89182639b2007c00902fa003c01781d31c5e3bc426e8ee700864bac73685350b6a014c775807306f20e6477083ab03023bcc3df885501c101ce0298eeb0866194c779855500864bac73681c70452395405c8b710465014e3328fb2805f0024007817d00a613747738e9100863bc494d8ee10a66239c736807306f20e7c07b8eeb1b0a18dc7a4802e80e7010c4738e6d1de210cc21581af1b0a076c2748eeb0f9e1f140e0831680a73bc47488e2f001e00240be80531dce0de429a8c9707320e7c7708eeb0082060458586370f761efc2418f4b0f2e220c42a885710b6161c2c5884b0a02155c2ac85e310922f740a9813311e5014e773804300a6453c3d58c431dc228f451b833b1471014e26e843308563bc40218e2f07de014c33483fd00ee01cc77087ab09c20b2c4cd40739b0a3bac71781810f6a3f1c60b8e550396326464d8df302c611d426540538c5e4a243258ee11de606042d787b510a618740e78e54801f002400780531de20754775820d009a4bac05c8e6d013216d46c281bd04ae3952029c009001e05f426e80531dce3a4467f807306f20a4407bcef11dd614a47488637009a026405c82071cda16d407b8e5504f63bcc3348bb70aaa10bc43783ef1e7d03de2ad858710aa1f42039ce9100e633fa03bd25d0865014e7788ee71d2233fc14884dd19fe013404c843b01723bcc1038e6d00a6145c145405383863952007ccff1de200240be8e2f0a6a003c74884250f7e2154029837901a6361403b8eeb0c6e2edc1628ef31caa09ec77340779dce034c6c2809909ba10ec779842501a636143da8fc705163e9c72a405399fe05f4004800f09ba3b9c0298e9100e710cc215925b0521014e0be80091c5e3bc42128ee70f6a3f1c26e8f631dc2014c5858441086618bc3258ef305163eac72a87110b4a07346f981631f15014e7178ef11dce00247b18ee1084a1efc44187bb0f2e14d40be84dd086618bc3258ef30b5e179419d803300fa37cc0b180fb1b4d003e7788e2f0a6a33fc26e8c991dce109400787b50f7e25a4027885310aa3bac9758e6d00a60de41c680e11de6194c48a842f1b0a1dd472a856f10fa1892029cee709ba10cc215862f0ca60fbc7a98ef2801f3b841978ee70a6a33fc01984dd03021ed43de87bf0efa2154007843306f22c2c03980130166012c6d380771dd6038477989151f3e36140298e6c81c318c45da40778392077c72a8ebd00b23d7a039cee11dce137467f853503021efc42a800f08660de458587bd0efa1ed419780331dce4bac7368f4b10c61e3c26e843306f2088405380d900a7015c3ac807f01e208d2007c62f0cca194c7758ef307062ed2004c05300123b8403b800e805f070472a400f99fe34ec07b80091dc2003c45b8d3b19fe00bc65d81bd03a201ca007cd3b19fe003c07b8e2f1a76038467f4121819e3612007c0091dc2014c007807787323b9a007c00f1de101ce08a80731caa3af41298da70f222624759400f80123b8469d8053001e3da445b407388821ddc08a8ebd026a369a007ccff01ee38bc67f837902fa137477383971dd6033c6c289151de618c494f400980a601dc1bc8151033234ec74880731de23b9c1cf8eeb0a5a05f426e80091cda02540688d850aa63bcc5c487cf037e2eda004c39f072615240c485c3250e0824307841f0c8a45145c8800f011a075c0908ebd233205ac0bc800880e70de4282853306fe3f1403980d111023b9c04a8d85028e39b20ccc15103a601da0a8c0771a76014c1bc817d09ba38bc29d81511de206647488ee7073e3bac37e87bf10aa03442dbcbb71b0a3bcc2a9c645246d066669d805300ee05447788e2f02fa137464c8c9b1dce197c0cc8e6d07563bcc0c087b51f8e3ef4200c85f038e39521d5c915038e361472a82398eea1ed40c04199840a46344d44073807601ca0a8ce2f0a7600ec1bc920106fd051e1cf84091dd60f2c77940779a7633fc03b80f781aa3a4203bcc99193601dc07b820f0a923b9c32f8119972e182a07bc0771a7600ec02983791de20f1c1bf88170f0a02b404a8e6d040228e203bccff1a76014c1bc8e2f00ee3bc4070cee7062a05f426e80e11dd625ac3da8fbd019e361448a88a51de62e2473640e18cbe05f426e853d185e39b4067842f1b0a100c0e483aa80ef38bc1e3874080a734ec0298e9100ee038477091370092442c068918b1b09038603b80531d2234ec0cc8553047218bc77386570c8a3bac779852d01c21e040df87c51dd615540eb81c11d7a161472a81191c423bea070c04702fa13740688d852316) (ReplayFast.packedGroup 6 0x19da0a8c5ab1a59051e2b287a482832c04265404d809a355a09ac32b03dd04ce44482a08243048466380d1199d048606980d51a2d046606a8d3881c73ef442f405f8f320a2a026c0d319b100d61bc842c805f0de41ad400fa4822eda004c04d001204cc00483c1001e00bc0e98cff03aa3bac0de80351ca900be7178ee7009a00bc00780090782326464d83dd07c23b8469d805f1cda02e4914818080bf16f432382051f1a1c2c16e8608809b046400780e31dce01347758009001e00bc778805f1a76048400780e5005d04667178009001e00bc778804d1dd6017c69d8039078233043de8783015a024c6c280e51dcd017e02f8e2f01c6017c71781bd1caa3b9c1e083df006b00d477040e58ca6140a02fc05f19fe071c72a855b00a639b42da8b711b0a018c072884e80bf0f044b587bd1f8a08dc77083df1dcd0136007804d03aa38ba026c009001e00bc0268e5500be34ec2b2864d1de20f0401c8cc10f7a1e0c05c80ad1cda024c6338d8501cb100c773405f80be3bc2066c04101c9017e0ea8e2f00a639b429a80cd1b0a1dd43da842500bd03360ea8e2f03be3af40668c7f19fd033695187b51f8e01646f980251db609bc0d440538b9201da017c00f00120f04029802f03a633fc0668eeb0232395401a8ee102670f747734119801e06f401740cd801e075401740a180722d3a017ce2f00a600241e080cd1dd614bc0508e6d005e34ec07bc0b924524a72050ce2f019a02840298e2f1dd600241e08c13028234ec048803901eb0cfc05640cd9c5e014c0078009019a39b477981e1039233fc72a8319051634ec3e183e30f6e060477040cd801e078406640e59f522c22066c053001e22946c28cff08ca014c01780088143014c779800f00120f0410882051a7639b418a85b901721dfc7de81f680a73bc400780531dd6028406680e383a633fa066c0a11de600241e083cb10f63f1c0668c071ca903360de800e81433bcc00483c1079621fc7d4887b1f7a3f1c0078e2f12d633fc05084011cd902e601c8fb0814300241e083cb10fe3ea4717896b19fe06fc43d8fc70c6206340508e55058a33042be8c2903020de469d803d1b0a3b8404d8da700c60ccc07e9194814338bc4b58cff038e003a03bc20314b5014e00781d5001e3bc4029805f83c233fa029ce2f0a6a3bcc029804d1ca9014e95187b51f8e0a2a026c1c9001f3b9c0268053001e00241f08d3b07ba3b8401d83c100be3bcc0ed8eeb00ee39b404a80ad0f021f140e08e55182e427c6c24077801e017c779804d00120f8469d80cd1d21017e0268053001e00241f08d3b07ba3b8401d83d30782326464d805f1cda08240eb83850171017e04a82730159014e026800907c234ec1ee8ee10076003c74883c1045a1ef43c18520809b3b9c77880771dd614a47488637009a003c00483c100be34ec0508ef3038239542ad80531cda0336204902281433bc4004800f009a01dc7488eeb0c6e0f042d78555079621ec7e38fbd10a6070472a8c1710be18740d68d851cda0fbc02a80cc80bf3bc477583c107be017c2948e910c6e0f040e08e550ab6014c73682070f71017e7708ef11dd63a4464b8ef3038239540c185550b5e0cbc294863706d60f2c1c0837b10f621fc4418fc710a206fc3ec80e5035a1b243818585044a0bec02f91f5229501de02681db001d01360268ee680a716d471487d0809b3bc4717804d1a7600e47488535001e00241e0857d0f6a1efc7de8883204e034459082c31cd901367788e911c5e14d400780090782325c02183df1dc201040268eeb0c6e15f43a083490f6a1eec3df83791f8e1e5c4418855079613ec2f485e51de6161426a85b50b6216cc73691a1081222ec4628d85097e211460b89e71caa038c07a80670262023a026ce2f00823bc474885350aee073c72a857d0e820d243da87bf090a3f1c4418b211de601340298e6c809b01d464b84091b0a017439b831d035215841c4881f109209dc13a8edb05b63aca007c00f19fe3a44773800907c208ba007ccff1d2208bc7738ef1001e33fc748800907820f7c7708533009a3bac31b8af5014208da026ce911de20134779864b0aca01da05cce9106160ca451a40779932326c0698d8508063df2029c7b51f7a21aa026c3df1dc214cc1e08b2110f621fc7e38811051608dc72a81c31dd5003e67f8e910012003c117802f87c23b9a007ccff1d2208bc773800907823a447788e2f0a6a33fc019857d0f7e220c5908ef30f7a3f143da8fbd07be3b841a2823706f23bac007802f009a361427487b91cd901362018fe7086100be05b8008801f18bc32585e50b5e3bca004c17d0012003c017804d00a6074c71740539dce0134108802f008602e404c8d8525d639b426e8c991936197c02980f725be3bac93f8ee1038e010472a855b134a3e6a026c02f009a084c0ed8eeb038239542a4804309ba326464d88e7017239b404c87091b0a18bc60b87c910ca3b9c0ed8eeb0a924a6c03b8ee11de614b47a98f4907de1f7a026c02f009a3b9a039cb8900063cd2026ce2f1d22010c2e880a709ba046479e80b91cda02440268ef30c8a46ec219860d24fe0de4039411989ba1744053820b1cda01347798645246e10cc6c283790732025c039cee10fb62c2c3a087b5099a3d2c7de885903ee1ff42dd83ce809b0134775852f00e6))) (q (q (ReplayFast.packedGroup 6 0x89e07f8227059605ac18090770e1614da113c0ff0596089c5e6874309ed089e1158227159508ae1138a8d044e45b442b8f47116a2aca113c0ff059608ac1138bcc84570a1411588b5136508ae142848d09ce215c80f822b2022273a115c6c304564b0a142d255000a22d4558422b85ee0ca2083c33b158903fe113810701fe0b2c0bd907682ef02cc0b18de0824302cc8be410782ee04840838aca8243041c090817715a50486090817781fe0b2c180829b01fe04ac1658301131e2f0481888f9025a2bfc650412182ee134408380ff04d20b2c18283010aa613fc7b99031064603bc0b184fd057e147403a82b10fd61fd41768009064a04820bbc107050a08ac0bb4285820e1d340b38c7c82ef03fc165907702cf05dc4ef410782ce041c36d89aa82cf059c05b8f6882cf1b6c07f812b05960c04818823b15fe07ec0fc82e5101e1c340b3822b0b96153c3c9416781fe0c0411d82e50e1a40c40fc81fb15fe04ac05b82cb0e9a23e42f28793040a08048cd8261069a478208fc58d023d041e03d8106826b0fbc7ef411f9fd6279a083c0ff05960c1408388b5023e059c2dd411f916a041c07f82cb060a047c09a8167845641da09ac19d16c9047e36d901d0645041e31786db0e9a31f207fc0ff023e400c54680ff023e05ec26e8107000a22d457e410781fe0b2c485811f1516137408382910529047e08f80ff20062b4c07f811f09ba00140bd88b51569047e07f811f026a059c801817b02d203bc08e9069119a4064554416781fe047c0bd8169092a0aac8d9413581fe400c0bd9051026a1c040d08cbc826b03fc08f817b20a20aac165890b02f605a431480ef245604544188de6823f03fc08f82cb1216400c0bd84dd026a09d43808285142641a426b85dd1196233c3fe858d200a20e438b868d1fc2288c1668a1b20a226f434f816710010b36060861a850b047c07f84dd20060b2c485813504ea0a14148c0ef107e04541484285852a03fa09ac109205203fa08fc0ff020f05ec45a40ff820e2a3c0838a8909a2041c08f82cb060a03fc24784e310b6208c82b813515161d1c4c7898b05ee4084360845f08b64094540805b00fa3f7c541838701de0ce419d8c33150d04d6268848f09c6216c82b8859200a1c0436d855315061774142871705da1a343fb87ed0562066c1f7881281ff03fc4e74107820e2b34166811f065a04c4165898f0e8e08ac44785a50336178c61588a1026a456416d8cb2865b047c0838451060a0cb4129870122da418465e894512862b245588ac1105222ec25d815f02c202fc2ee834305090cb608382cd065a03bc945432d8e0204748b68cbd065a1e7405d8fdf13010cb6380847719790b36083811f01fe276a083c2cf020d05360a6840123b9041e08f80ff065a278207fc2cb02ee041c6348ba5059a03fc4c580af024e23e4015434387920bb41a18764865b13444b943298596185a17fc71b01ab0ca406980d51a35047e08f8acb065a047c2ab84d10ab22a342478924823f047c544841705960bfc21a4417823e0cb44ed432780f646b208fc07b082e0b2c63e874d04560c9c17b811e882f0cb44e7832d0b0a407403d832385960c8a196c177201e089c084817705960cb420b874c886b10d43d64135826a0852124cf7900560b94124897482b702040ad460984ce03ac13045e99f823f7a2f2c2cb14d5178e36884a51259173e16e841486470c8c19345c5899e133455741078166041c94b45bb833a2db22dbc00516d1121e24388d28b6b0f743cd40e981d211fa2d9cd9b0c6236622d8cb69000a2e022d5cd4d0e2635422c5c7a11025161692a8a30853b1b0c3808695053a054a2b0c12305fe416c834455992e627ba2abc81b1461154e02d88b48a533364671871319bd14866808e868a3b123c08d89131e75145e8e38a8a8a0b471c52945019b5a138a27cc23b06020adc7b984f9125513ee022826689d3063c0c4892a897f1a648a9442b8d66099a131c42b04c511d60c7818904c111c63188ea28877063c28881890a461afc130442d85a6099a215c23f1125109607792ce882f066c46f8c8c88031a341f7c0ef04cd0f860248f0c876711bc1d940e18a5203821e9c12d18a90cde38783368613063418443cb80461b121d9c46322e90eae1e089648727137c38f86f887132ecc5684381882e216a1b5c2fd06d50dfe2b7866e86f722ec23888c486d71ffc40380cb203e12c42578fae868b01f4382433f85a61acc48c43338d4645ca195c1dd0df50c76698831d1d5508f62bb868d04790ca62e78cca8643341466583c71a250c761e38e9c862f3f3c81c8fcc862b367c0688eae86170d8c24a811b01823f3c7e688370dba1862162c07d1a1d0b0e0348f5c84a71354129427384e628c2032c06500d23e02148c005155d04f62c1807d027a41e2146c2c921d509d613a8a2c850b177438e4277851e0a3213ac005142109ce0028a1484af1b348c18cae84a7135c5574237a002104a11acd91019e351a119cd2b019e35ba112c0af02c64922105c20b044908be7718cfb07063b72116c3ff06c9089604d9092835f02c407e816880e708943eb87d31f523ef40394151835e3362090c12102a1075e23e8ffc809b01346e441d186f210ca0e6ced9004a37c20d7cd1d019e355a0d6c065111906668cd872882fb171431241798b92) (ReplayFast.packedGroup 6 0xb2290c52100590896112802c866f0cdc0164679930e00b233bd0e5005919c6497802c861f0c3c01645578aae00b2326c96700590c26184802c8aa7154c016454f8a9e00b2323c93f005914de29b802c8c5721dc01646258ce200b230ecaff0059186e3e0802c82df05bc01645258a4a00b230cc7e30059141e283802c8c2f22d401644f789ee00b2307d14d005918368aa802c8c172ffc0164605a51600b2301cf8f00591116222802c8be717cc01645f18be200b2109c2130059083e107802c8347068c0164207840e00b2106c20d00590846108802c816702cc0164209841200b2100c20100590816102802c8407080c01641fb83f600b2057c0af0059066e0cd802c8bdf17bc0164229845200b210fc21f00591806301802c8bff180401645f98bf200b20d2c1a50059085610a802c83f307e401645fd8c0a00b22f3c3ad099243541e745e5831e062408482d504bd178e0cd81f9042a40c401290e886fb0df406e45cb8212158e016823b0ac50c8e191802c8b7705a4385816b05ce48c460982551eb1161629986f88ae70424357830e81c73f1c071456383360ae412f444388863bba090c5c90869007e00f81208603007c1804249803e0922290c01f0a41089600f8224835f007c0d74133803e04ca2acc01f0f4d155e00f897683db007c0f64309803e0c222a9c01f1275153e00f88f48a6f007c4884533803e4152292c01f1029147600f88f08a0f007c62c4505803e3e1227cc01f1f4913de00f8f448967007c76544af803e29ba0d8c01f0361125600f8888891b007c38f4477803e437a238c01f206503f600f80fc822f007c08b445f803e3de2225c01f1ef5111600f8f50886b007c292402b803e00aa1e5c01f0795109e2b982a0882f0c4c0f8440189521be21c9c2fd15210e1e2fe802c867b123417e833c8703489401643518aa600b219ac97b0059085e10b802c864b1c2c60c4315a2a200b217dc50924ad0ade00f818d14e102de05b802c84ff03c43a8421d81e2434a10dc5ff0059060e455802c82af37ec2778f12828b0c546a840ff8e021dea079c21b005903c607f802c80b70874016403f8306061c0a2402d807e28f401684dd08a203cc51a80f102fe01ec62190cf067229142fd84bb00b63da453180a71e8e30e47a140f3807e28f408a802d03fa00fc51e80f304fe114401689cb059e3eb452940f3807e28f413f8115005a428c52284d101e60adc0ab81fd80f605a20abc03f147a11441c3802c81e700b401f8a3d21462914268827f022a1144078807b1396016c24787e10a0903c601f91ad147900fe192802d090613340788a3509c621643fe8857238e3fdc309803f01e61c04522816902d603bc05388850d1a3d6482785d10e720ec437f895701762a2c22591e7149618ac52440f3872603cc34680f1146a0bf40168483099a138c42b901f0e621b041928ff70c26255c05d833510b2163401f82bd09d20bec4268157057a08ec4b1838103fa06c217dc02d01e228d47fb861309061334271885712ae02ec19a832505fa407c39886c101e61a3415e823b10b2163413084e917b6132417d854d11d10bee0788a35005a120c26684e310ae255c05d8ff70c26055e233841517bd03ce0168483099a138c42c858d007e4054410403f81e6055c46b803f0d5e0c9201fc15701e6235c522868d005a120c26684e310b216342228701200a1c5c299832f104200fc0788a3510ae0bf47fb89570bf640842d780bd017e057c36586c711fe44420abc0f3005a120c26684e310ae407c0788a3509ba0bf417d8157148a1c048ea9021192a1ccc484890d148e1b04282861312ae1b9c16a80bb149622f41b6875315e6178c8198a2482af0bec079810901e228d417e802d09061334271885702ae291c03d8ff700b6255c37385050c2602ec52582d50d5e109c1b68f5904ce2bcc87642fb805a03cc08480f1146a0bf424184cd09c6216c41188590ffa215c8e3805b12ae292419d88fd0d1a09f452285fb204212ec22d895484fb05b413e8f588503120c26684e310b6415c42b901f0fca0bec36682810e6903ce016919d01e31104182927d005a120c26680f3072603c427c8b5b0b1a248c4e040f187260d441928393005a120c266840101e23cea200c40101de0e4c15b87fb11b2141a200c02d221e24741c9ca3302af472401640f381e600b4266903b10ae407c0ab90691465055e5228a6502ad03ce0168483099a40ec078c39310b101863808489086e0a9c4b8825712f2418465e80610ac603c407981610f8e1cda1f7ce270f3a179a1c9c58d09f10e2e6cf87131b350e1e4e5848f0a090e0616983928503123c91d811d054e22a4140813f05e63f94145437b80fa0e0494643439682202c466868d20ae3fec40e432d8e162e4411d82bd0d5e2f6c95d8f5886531abc1d88f588537088414d8c6282af055c53443258966290a191c0b707150c060c691068597241c79242bf9d3e11c4750429b8c6a3c7a14ac07b16510a461db83e8850b03bc28e422789a21c041bd8716805307e43794015802a00a4075813282f735f46bc826d1ad5059e396821102d503fe07f892701fe1db41428167044e05ec565428582ce089c0bd80ff044e0014558870b251626ec4be825512bd059e113807b151a089c03d82cf02cd08ae2578992844f03fc113873d18f9)) (q (ReplayFast.packedGroup 6 0x63410b45858d7a132a2b0c4a120d51116383844487b72e5c1ed8140852b0a5459245578da6128437d44fd80662d3a25fc1631b7912f606e878d10ba3d1a25bc0c115b10cae0f0832a87d702dc1f544b5810200aa125c24b177901de263807705d112be4ae8a96890302bc01540a5814a00aa0d7c1af02d5116e3328657043d11561838e92866f1a342fb433193720c4218dc11b05fa0c4466a87ff100612f480f9057147e1cc212bc12304ad05de05b8176862f11d42c2401580420052182c4d5097d0a0e18d8282858f1654163429d89aa0a7213cc0f1060504860c6812084e717bc19b4225831e1a0c21a41a7857219c20c3c0b3044905d6011855680c312240ba82a70ac20cc40c38060832f188436e403f807e101c26e8273032e2b4c0028ab4832f09cc0cb803f0686421c13c84070dc225bc4f88b0715e23f5c57e419785fa00fc1a1908704f2101c09181a709021154278842104e60c1450a819714390c165818b4b0ed22d420d3c1a704e70d0c32641a7807e0d0c8438279080e13740d3827316062d2c0028b62834f048c12b803f0686421c13c86e10b4a069c50483631439069e3d6905702460a9c09f897100ea069c33c425784ae12dc25a899284af1b3423087ac82eb418425b8256807f05d41a190870db600fc25086e104f2101c18289d5155a2c0c18b86d315050c160ba834309420c148058932860b05d41a190870db600fc25086e104f20c1422d8b031fae402c542445b8192285c6c3900b060505d61a1908708b600fc13c840702ea4bec1a19087080e13f408384ae89fb3dfc8f2816c895f3c3c21080c90342362a0bac71102e9116e388834304f2101c26e800502e90d0e25781830e8a0d0c26e8005157a1d14257818309ba0d0c00281a105fa13f4203819f08b626ba27ec7450e7e0d0c26e800515a512be1828bdb09ba0d0c002819f04521d1420384dd095e10842778429019206846aa8d57061a26bc55e8fcf155112be3a284dd080e0d0c25786ff09fa06844d78abd023615b47ab819689fb08a4386870f09924a4c2cd84110c86085c0c484fc8b374a4c43a84fd89f214940d28216895f0bdc818893288b71da42b6845b09f90d0e0cf873f0e8a101c0bac4dd135e2acc55a8a5906862aba01fc407095e09e455486e109421c0401f89ff018232f480589e2807f114401f900b02360bf45728ae70ed2030422d817509fb3d54893403f85fa1c0465e82a7242e030401f899700c22d32257c7451551101e10d80b704520dfe0cd821e868315ac1bf43338cfe44aa175ccff1a2a1c4c68942499b9e356c0698cda8307092404f8305084206340c183410992173447b869709fa08a41758c130666090c3078be8866719ac2c8870285d70d042108249013e05b411484fd0d2e13240c188f70b9a0c140c682eb0cda08243078beb03c90bae0b580c300d61a5c203818311ee1314182842109b213b47f784af06060bac2ac86d50a4a0ccc10f44af8992203c34381ec86831084124809f1ee208a41a08421031a172427c85f907550d062108249013e060c0c68c7f068213f452685c909f2189432481e88757069410f424987560dd42338421031a13c41248651040612ba124c4210756119c2788375031a09246098643095f10441de82e18e1205b2124c3ab08ce1084278837306ea0c140c682e10c9210441de81a30b361ba4124812b06050b86210846709e60dcc1ba846d08f619ac20285c909b2132c0c681a309b2141417081a5044a087a1d5c4211eba103c2098621075613c432886430c9212ba0d1c0b30346087a257c421077a13cc2648305031a187438d819b043e058c2b1830325da203c3718243049e12bc8f183008e373f848f686a906010eae21091311eba188c26e849f092e128c38e84ed02d626bc053871b15662aa41d58ac48e3b10848988f5d0c46137425189af092e127c38d8ab315522b1403e833b22ba343a38dc30502762ad452c8aae85af456416b808e8e130444081802a8e0b045c6f242b78206044415b46dd86e61b72381c525086a166c33546dd8b224662199c54906651b2620986c588ce13c2359c5fd07d904862b2812087fb08ec15d825e877f0ff41df42c380c60b0a200cf230c663c92163c2c711f50b6616c84008d37373c68f80d11ab50406080802a8bc71c2c17345438d3623040678d2e89cf0b4c24683c4857f18fc94184e685370afc14d863718c50cce2a1866a85bf15d421a429f8da60af414f823b05be0ccc29b83088a9b15343598260853f08ec14f8579a06207e424a45738af21fa227fc6af1eb109d605b85fd11b505ce2b984ff159203c483d8a2f144227e424b85e3145a1d3c13a82fd168249cc7ad88cf11a2286450288390f62030489c84bb02e5178e27f8ac920f6114451044ff8ae62b0c4ee810b135a429c15d85e309fe325456744ff85ee3da411d898309fd178e03d8b828ae706741ec8a20833b03c40cf819d0ae61d5219ec6cf0da20b0623b84450e550aa61098266833b09e48628ac90bc6067482783f705820d841d88a8b05521a3419e42c187ee0b041b083b116f64724545419d964e067459f45e382121812016c5e3005915ce2b9802c805300a4016416782ce00b22cfc59f00591a7e760802c803f007c0164301860200b20bbc17700590926124802c8b6b16d401645df8bbe) (q (ReplayFast.packedGroup 6 0x11b42628c03193a07cc63543b1860a0ec4218819f07f22a8413a86af13790ec6078868d09ba0ec444280ef17f60c1426e803687630c1426e8481006e281c3568a00860b03c454840e58bfa0fa201bc0f1090210c407283b1099a120c7a5885710b2032c80f87fd200a422c2b787010d121a1c4ac895b05fa17ec7fb89570aea04245d390210976057c0b08753151610cc57286cb0d8e0c1430a8db1017e17741e7803722211a2624089eb155115be072843107623d2c42b901f019612048458b6313d62bc21d8c3b10216181445643b1886215bc24089eb16ad039625a80e508620f641d8856e81cb12d4192848108621334241810907621a1c16a86af09fe0bbc13385f10a920392343d1c715dd0ec6078836113d60ec43aa83f68aeb12d421884510aea27ac2fac9d315562a8c29888590b1a134424781a68b3716340d3457b8b4a0b4c0cd86868aeb10c4228856f1e96215c065901f21162a022b7c10f15d112d62408b911551120621885ed155603c403d870b02d6120434691431eb1120603d816901de2bb4442901107b22802218c0f108622c7222ec0f102fd10c622e8a0308622d742408feb07dd10c622e8a03086212d45af845116a615bc0308aea8adf02bc05989990da608ec15e812b026606cc22144b581e204c4218817f016e2e4456484330446373c10884fe88bb0d8422e8b5d0903001405b8b4688bb04246ec83611332473c221c0b3090110c6078813102fe05aa1f7c2fd07dd0d0e1a1874e881303c41a8832c87c313bc67f436b8086011c10f42d98d121a0413240038a5e3f8c43788711f7a1edc5c480030de90a560cd842c85170bf41b5831084f702dc74241f581e22a7a04cc099101a1dca0f9c025081d073684f8d5e837b0f1437d86d108e106ae01e8eeb0c623bca0c7c09f1ee1062e6a68d9b019e344a08cd27308320ed424b8c1481cb123429982d881330ed42bd4071831e099202bc37708fe01c42ba40539bb212d201ec0531d1e015c6c180d11a7202dc02b8d8300a63a3c0688d390132081c7358ee501a633f401e8eed03b63ba46f892431de2193c078843325360de476f852d0382394c2ad87751e9221bc11185890db6174c14a4099807a3bb40298e8f00ae360c0688d391dca085c04d83d51c5a37c40698cfd24863bc432780f11922324c04c843306f20e640b184cb1dbe36943a98b0b0e42110a04cc0531d1e015c6c180d1016e34e202bc03d1dda3b949218ef10c9e014c201923708620f041bc80991c5a087c1ef805681333b940298e8f007a3bb404c840919fa081c08c4099807a3bb49218ee51de2193c91b8053016e03ca02bc7411dbd014e0298d83007a3bb40728ee480a7014c69c80571ca601740678cfd03a634e4716805b007207840ee8ee91d7607cc3da8fc70532436c76c826d05b63ac2029cdf1013233f40d580571ca63aec02c803d1dda014c735820d1c5a062c77481bd1b06009476c826f03521dc43e141bd84723b7c4b48ee48357077c04c8cfd041a38b402b8e531dd2062e4b587b51f8e301a04ccdf1007a3bb40298e6b00ae394c1068e2d03c20774774855b0a5e026476c80250ece360a04ccebb1c5a09bc5e281aa80af00f477681c719fa3b9432981bd0132360c0678d391be200f477681c719fa194c0de80991b06015c71681c91dd225ac3de877d038a3aec05780b70166058c1ea8da51ebe0de41c18f4f1dbd02662b7827b141a016a01ec19b039a394c04c821f007a31fc0c58cfc839b00f404c87e7043d062e04c821f1dca38b414585f50dc5026604c8d391c5a062c77481c903be394c0e687c30f6e1d7a0e6cebb007a0734716418b807a026402d81f519fa38b44b587b51f8e027c41a8fa700aa2fd4729409983ea33f4772803d1c5a03c437182030f6a1efc735885501c6394c0c5806d03923ba4297855504523bc404c85890db6490c3aa409981320de41c18edf07be013c1ac8705086507d60f08ee91c5a14bc01e81950f6a071c72980e3121e39aa0f9c75b1c5907360f981cc807b360c0fa8e8f007a034c67e403d8dba38b4772803d00aa019c7298bf50f861edc0c08edf12d232dc774403d9dca0f8436e804303ea3a3c71686b71dd21174047859b008638b410b809b0056037c09880fd1b4a00f437a803d17dd0f8677286dd03ea3a3c7168703039e019c774852f016e0f8476f81810f7e21545db83790d791c0e36e8d831c5a394c02e8bf50f861edc0c08edf07be0e6435ed243086511761bc83990a5e2edc76f8871008211720fac6dd1b061c0c67e82031cd607d43e787c5038e1af2381c0751b061b747168cfd1dca080c73581f50f9e3ea4371c96b1dd225a40c08ede8dbb360c69c86dd043e078469c86dd043e071c7168ee91a7200e472989a518511b760678cfc8dab0de46fb46bd9852394a35bc6611de10b7e23782de8d4b340c1e38d088d0f08a40f74679870639f2336c379119119963328f2b1e5218cc75443d587aa0efa332cae11d5618c431b8eac847f0af4238823f04c1195e288851f0c0e166a326c3f7040a178a324c4df086918960678d948c1f27ec57182cf1679056e35286b708690406080849d02b50b7e236843d05bd08ae6ae8d610c62357a087c973096208aa080c10f020110062008ea68b9b0c0c12a82e48a7314e429d8f108b931c4c1c4459b8312) (ReplayFast.packedGroup 6 0x906120825e8e3f2524785435388be05da043c3530059014e04380528e3b334c6c583831b310f5674d83831d3d027604e83d48e0b33ec3828d808e3711442194705819e34da1d3c3a700591c0e10f85450d911b8e299827e8dc309fc459455b8ab648f2117c3a5045e00b236ecfd3030116ee13c85ba8b9b05a438585cc8d970e0c016427d9e9621643fe91dd01de09f233bd04f0cee0c0a13ec8fd06761a3413e46c9843e27b410a46c7a56a00b2042c08500591b16095823b053e112a35ec70117fa1ade0778604866f03bc19b4687809605aa1b6c36d005919f6481802c8cbb127c0164641960a00b2311c8db0191060e10d85fd0779010e02181830c461b8401b4623880e137400282448c1f110c12081868087066c0218229042d03c6078860e896f03c425b45cd81e217321f8c0f107e10cb6078832c8beb03c44c845c781e22e12248c0f10921143e078850e8b3703c45f6413b81e204ea239c0f108e515e60788bce8aeb03c433e457381e226322b7c0f1164515660788b2889f303c456b44f781e22c92270c0f1165d137e0788b2c898f03c454a44b581e227d2257c0f115b1128e07889f6890303c456d447b81e22cca234c0f1166d10ce0788756886303c4598442781e22cf2210c0f1167110460788b4287ff03c459543ef81e227ca1dec0f10e9d0d060788752860703c43aa424581e22a4a11bc0f1152d08960788a98842703c454d420b81e229fa0f6c0f113a106460788b3e831f03c459d408f81e22cd2023c0f115b9010e07880470842010c32a86410d920c0c11d808f081a132427882e908d208ec15c856312c60ada047c4210086195436240478842010c32a864111aa1b2429e84f108ce128c8b2808f00c6078c8ac859103b6011a047c0430c82108432a84f108ce10341de84c922ca1b2432c80c300da0b9412181ec808f099c112825e8087023c2648421008e306402182e7101e0814337862104861492021c0f10086023c2648303031e03b410482050f99063e04784c90842011c60c84f102ee1494102862106821d820bbc0f117b503b607882e905ce091c181408f8842011c278846722ca103c43a85f909f1011e02184210cba190c023819b042a17e4047818f0821023e19a842109b2131426483bd02d605b427681ef01e218743848103049a0dd43748fef0ab22fa2023c0430cba011c10987e703d1011e2108043256a190c32e8413082208dc1ba83730992496423c847b08ce084c2fc85ef0e8a14940bb816308860644122825b044a03b2021c421008e010c105864307de067c04743ef808e082c3218c7f1179082e02385f90415011e21084070bf2011c8b4891703360fbc11483350cde1884292816d008a13c4270846904b6137a1f7c421094613c2023c5f90842101c32e8643066a0fbc023819f011e22f448b8f7500c60ef408b816c811f023c8c5837508250fbe32e82150c860fbc022816c87df243c21088bd08260dd40cf808e8417101c10585ef0422067c210866f0c42010c8b48407122e023c00e84350486112a1d8c0f1171d0e4e294865b19b506261d2802c80e3179428881890a461afc038434389921ca20dec2d303790236046802c865343bc0164305a01a372a16bc0f106850a061da8275a3d200b20dcc313138504660cd81ee806f03c454e402d806e00b4182901102d646b40dc8a01023210c42409219099a471c503832913c50466182811913ba00dc385802d09ba34344de857307f22a820dcc03705ae00b40b480ef235a05ac18283ef03722d545b08d0d065210c41408a8a837303c41828037005a09d416b816b044606e46e78e09042213fc3aa4275806e0b5c016861704ea10cc5a484dd1a1a00145b042d7860a188c25a4275805a185c317843303730c141118037005a34342e38fed05ae191c5774037837200dc0cf89d280971b4c11d82bd0a9a012a0dcc27507261b4c01b84a104760af42a6802d02d624d4025c1690206012c18a8133857a08ec3698443053e04cc0dc844a87272a040788119155600b48d6816901de1c041828caf0ef62334257905709122c3213acaab005a0c140738aa8806f00b48d6803708622aac182839310ae407c13a8caf150109d65558431006e00b48d6839310ae407c13a43939e9614c4500427581e200b41c991ad1556406c42c89d3154616341d8411982320c1201bc0370609046601f84810aea2aa2016c119154e0c14111802c82330464182803f0ae900b6078811909ee1b4c13a8473057a08ec09583ff094215341c9893507ea2a8430e829f17b6112c2638427003e00b424a44098af22f021ffc11909ee10c4204845107fe17d227bc4f7060a3fb454044f793a60ffe182819f006d09d6182827502320c142ba8aa68763122426a81a682ff3d2c2cd885882330c140bf811904eb00fc553411981e205fc30e819f09ba0c1431783b1137a0fe405b8aa1023209d43a743b1860a088c18285c7155105fe0788305006e05fa16bc3b1060a088c2e382d7225e2aa216bc30504460ec41fc8aa109b204c42b78c4b07fe0fec34383f70d1213ac07883f7064a1c2c26c86ad02da173427b847f025a0b5c17f864d040a0a4c37946ad81e2450a344c16b0422375a343c3050446171c39d8aa88adf03c4385856f09de05ac5fc820317b515be1fb8c75040a084443686f283e7))))) (q (q (q (ReplayFast.packedGroup 6 0x17c0cd822100c2087c3218e08801f0184110805f06d2037c04f809b1c0a018c00740df8412076c14d400f80be08841b4818d043e037c080800e813708841b4804502c9017e1018dcf1826380c1038db71bde017c1868de31d8a1eec3fc82f30e26468c703405f81fa31fc04d80fd0406081c0a38cdb00c2373c06480c306ea01b48b28dbf03d2382402f8fe91c09051e1018dcf1826380c3178633028e219a07ec2031ab6373c1248207182636dc7018ec50f6a1edc7e387d501fa36fc02e8c17035238040f18de304da09bc6ed82db1be903f66f781cb039e378c4338fb481bf2c7c0fc81311b6e347c0c6802b01be086c07e8da0843700e45ec41018d360da40318db71a3e151c024810100c2086c944802f253e3802080c049005618bc31a8e011c12078c9479289054218442fe8b1f020210ca2b0c35100c1003e6db8e091bf2195432181810a7638040078e048abb1974279431386263cda14dc29b0cd6018224fc31b093d147619d868d0a3914e61cc8289005900fe01f80608a630f543204523834e02141cb451d89aa46ba0d7c40700c102060408737035d049e085816c824b04940938442885722dc2158fd0858f01841a682c68a2f11740b444cd8af60182146c4a9051912c62a5835c895702dc01741379006201482b878d026e0d9c06e42c7872a08fe1b683988367066c163812b05a616940f381b30886085410f85c3047e1492252c22900c1127e0ce8398893315dc1cc448386da104a20fc17308130db401643f19b2e14c21e8c02d211a0e5a0a6c19b029a05cc21486f887530db420743a389ae0f421d0c75d031103b638680ec873f3404204423f8a4608fa16bc5ab1a7506c618a81b0804f0b5c13f4015804e00521cec04f0e6902c605886e4873714bc29c437986f212aa1abc37906ad0d761bc835c86b30de41ac402d875200b21ccc3a100590e5e1d1802c872b107c016438f872e00b21c6c39900590d2e1a5802c869f0d3c0164371871e00b21b7c38d00590d462d3802c869b168c016408b811600b219bc59700590cb61a6802c864f1684016431b8b2600b2167c59d00590aee1ce802c85430e6c016423d873e00b2109c3950059020e041802c8113022401641b5893200b20d3c371005906761b7802c82e7129401641719f321472047c2a7034d01860b8821302e6067c4ee808f0912067417e832d09aa018454581b51eb60ef405b8ce70d1a3d9c35e883d0ba2032c46d8b870ad906d6047817304260cb40b881b5033e2774244806115160af411e84a1005a01f408d82a10d1a25342bb91a715750a860cf89dd00fa135408d86b70bed08f62208419076a02dc46d8c150ba2180c34686bc836b05cc0cf89dd011e084c1968a59159d05c6109832d011e05cc0cf89dd02e201845454171825605cc0cf89dd02e201f4016849f00ea023c220819d0572066c2b1864703b2157406487b3036a10ec2218709222a07e402d41b584760ae436985a90a9a0ae47b2819b0c3a07ac0da86c482e3084c0b9819f13ba05c41538a8b011e067408d82a116da134c11e42a18426023c26a8173033e277408d8171054e2a2c11ec563066e191a099c12b016602bc0994171842605cc0cf89dd011e06740b8823c834f32bc08e915682e3493417e811b091204fc3ce80cb02e212c43cf858d00c2069a11ec21302e6067c18d89dc83870af42ab823d0ac10646830916d097620a445f816c811f0644047817309ba067422881c307e106465618173033a06440e1c451022a3da41de876a832306740b9819f05fa277422891d11fc23da497d83bd06721a3405388d510162dcc7cb8b6b170617641d784d7111505ce0c881c3065a2b240b98131059e17b410e8b7a8323070c56482cf03220c9c04741c3865a2b240b9848f220a21642c682cf05420cb45648173091e441442c858d09a20bf491d81a7834e2a2a0b9c9dd03862b240b9810f1515070e564832d059e3d2c42c858d03860a860c889e700f640520e1c32d059e2b2424184410bda0bf4810923b0d822a2c09488d702120aec11d8ba70d1a0ff41508b6b116e070c47e81c1108600b2196c19d15a10b3e2288ac3159213342418517057a2b247a588590b1a120c2668670833302dc2fe81991eb618146fb872c833b084c0ce89dd0e7a0b3c564873b065a2a2c2c08ace865b18743858c19047604ac0bb853705720c26383823b24f60c22167c19d13ba13741a882cf06060cb4545473d8e7a413a3a1c45d02d51cfe22e86168e7b06744ee873d0d5e2b3a39ec68d10151cde0a4816c8b93392472385c91c891a7e39b8d0e8c7b13241b282e68203040448042638db61c445ee8c9501de0bdc131446d913618f21f0c46d194505461f08150885316a40164423885200b2029c2290336014c0fc821487ab108c016435b88fa11ac37c87250df50a26024828906b644dc385869e85130f5402491451fa21ae47ac428785120a1a1eac31f228a342a1d2c3a5005a0f54679473987ba3b1a39bcf1d07063c3a39ac3df1fa11cce7948d1307063c52398cd3f1992350c365c3a50d95107620e802c860b0c1474c45e9892617a4223472999a613bc66843e187c233ea393cdb519ae034c6a9464999c648b46ea44a7894e00b2238c4710a661922001cdcf1c0a38046e180031b6d1c8636983bc8c67380c70286331b9d) (ReplayFast.packedGroup 6 0x117442a80e11c310b5e06986670316058c70a40d38c5e087c0b185d70c92193c7ce87bf10aa161c2aa80d2855f0abc10f8163009a19243938f9d0f761fe417987131c150abe31786530cce390c7758eff1e5234447d58f2a821700440cd839d0452087a063cd6919d2033c692405785d60b5c067838a8023151c063839d022a015c0088547073a07ec1ca83dd1d0a1c9438d40c7818e11741ee816d02162dda063c3dd055e0592008c1fb00ae0e541ee854706de031c5cf87390022004c06181d707a2181a0ebc5bd15e5031e0fd8057072a0f742a382130872136c8518fa280af0f740fd838d085e197c32d80c70e7210e40fd838d07ba10bc32f865b018e1ce4322838f06de084c0cd80c905fe175c220847302c600741ed82d90a4a015c2b881d688830bfc2eb8163216611cc2eb82ff08da11fc92c844088db058c23e84510c1e146468087fb051e1b62063c0110026013c06382fe81a7358467080d31ba51106092845c883f085c5cf821487c73c0c78386311e090f46470816c83f707ec1e883e3083e110423681ff0a96422410e44ab84ee09e2236c19b043e05b42a3866c8883066c1c083570bf2087a219c1270e85107e11483d087c70f440cd82290b690f460fd81d1072702dc15bc2b70c2d0da65e38ba3019e2f820fdc1fb0a8e0f740ff802f06ab01440b642ed9a9636640678d1083f707ec2a586d502da07fe02784aa83f73f841c0816b09de1cb40cd8fe10702016c0c681f903f618741ae83590a1214342a08407083218b403081ab1e66139c0ff82790b923e743dd87f905da0bcc77f83690b060d521c0c04f016e0d621b4c7131e090d4635d84b0869b1ad4258405f866e017a165c2cb00c10c6650f8d5d1ac2246c6af430d87261c4c0698d5e820b04140b642f5872a0182162c53307790ade1b0845c84df09bc0c442af822a2dda141c42300c109be3a48e74849304541ae421b8dde1bc41d281d1074d08661a68395083d080634f8188839f14bc07b41a9891a0cdc1bc8568833b3b4c76886311da9051e2cd820503c239746878e7b1a920c64792406b80d6030a08cc65d092e0d72080cd911b1a18c46c7408985a20402041c08901050406046811881fb080c106832281f7306423840e38cba0db41e8404380860182041c0830055037e27882c50cb902e600d8b1e8137088c2634073855a12da02fc19d0059009e29d8b09169e1ed407e8f26801f1994334806080171d046de40039c12000c007800b05ee178c24883408017009c6e78003001637e4007819b1b6e370c6018c051bea01cc702809b0646017c6df82391ab623dc625405f8016017a04dc283223e0d02039c19b1b6e002c6fc800f03021ed46e180e31b7e017e0e481c700bd009e00180270136447c03983408137009c00183bd00e7066c6db800b1bf214ec0208def0e220bd2013c00304460182001c19b1b6e002c6fc853b001e370c31782291b9e085c1c0809b1c12190c702800300e61b6c013409b8336003c11482170caa3822005c19b001e002c06f80fb013602e207dc21707c6085205cc061001e066c06f83c1001615dc6db8dc3044207840e48cdb1b7e00cc3b3875b0f6a1ef40718783017203643c7846c81bf066c00780df042e002c2a0805b009e3f443088e090cc6463c18140df801615040cd800f01be196410a804f005e0d4206fc00b2512336c007819b1b86037c1088d1f039236fc18c8e050aca186a06fc00b2512336c007819b1b6e37bc10a874b009e2e7c3dd918f0c221fe470484330e220bca005c00f033636dc700852f0016373c10b8215173e151c1f1804f005e2ee40ca8e091c0a1eec321929511460a2492c80fa8017066c00780df00b6151c0058ce52446059207dce09036a11040cd8db71c0214bc38885f10e4a14e4703819d0d3a19cc21a400b8336003c700822900c2002c19183290682382206fce0104520184005800f0336382406f832306520d0206fc2290422380c0308e010c62381470482dd009e002c7e88611036a253c1a0836d0a71002e0cd8db70a5e37bc2c180df009e084470180b7005e0d642a584411c0e1c4c0058f9c81bf003c0cd8db71b86016c68f8547253a1eec3cb80df078203da06fc19b1b6e00e4017835700a201242208da119b601f407d409b8cc6382202fce0119b61b2c6fc400f80be347c007809b1b6e1d7c3dd87f901be18bc6f782f30e22382416983bc81bf017c007809b01be08146e78db71a3e1d7c3dd87f91bde3f246f140df801e026c6db805f1a3e380c66087bb0ff2003c7018def01be177417940df80be1ef43c187bb0ff21ed47ec8fc7001e026c6db821f1a3e00e405680df1b7e040470081df1bc600346ed8def05b6295c6fa41018f7a037c6df878300be003c04d8d1f1b6e00e405680070f6a03f67e38b8a81bf017c0b28d1f01be336c0678d5b00da0ada06fc00f0136017c10f8e031b6e347c0f081c7198238046df87b51f8e243c60b8d5a8137017c10082091b9e0da470181db10cd003e02f800f0d36080402f800f0d3608147048e0300c2347c6db80391bde194470285af0136381c10c83c1055e07640b2409b8a6a1c4c5df8142801f018402f8d1f1bde003c6e788a51c0608046db809b1c0a16bc70486631c02330495081650f7e0f04157888303b221e43898e0681371944704400f801e)) (q (ReplayFast.packedGroup 6 0x2c7a02bc05700ef0e4c0cc84ef02d5015e0cd80d50726106409e80c9033e0f541e080c703163b143de878300ae285c03e8ccb0072484202bc01101aa18141c98419033604f40648077043e031c0c58ec50f761fe4179805704aa096c1ea8d1b0e3a00e40e4810a81ab04f41c984070832066c06480c705fe081400883d500c203ec0e480e9029603542e885770c7e2264413835f112216340ef85f323a2067c30280ef01da20c41c484d5090a047c22484e9068a12344ef414b9b3a3a043b38e62827b0e4c277861682170e4c20c80c90336067c1ea83c1018e062c2be87b50f7a3f1c7ec87830216285c03e92111995042e6bf8d1b1ada35ec00680ac80ef01dc0a84071821201c2080cbc717c2034463a40fb87820bb407d857f01ee35041c18cca81f739cc33c8cee81eb3a7467a83831d5103a62b2888681830bec28d85650242221c06040e5898a0f9a069c6ef030503060cd805a814b06a421a409382e6127a00ac0510491000600a80b7033e0f0400880a501761dcc50b807d0182000466480390126421405640c1802a02dc0088049018203940a58351236d030600a819f00922c7c00880b7014a02ec3b980c100c202c40cd80e901ea151c2a580d300b60774305864705b615d40ae407380fa160c2d68073027903d600e804902160d72074c01d0a82042c94740c180c2017c0cf8a1714aa068406f89a703c23a9a052c061016e004405285470a82188c080406f8ee6448403783730796030a058c0b70be60a42052c0b7002a0d547b4835c80f306b458f4015816e01841e0801106520a0406480150a8601e46ba8d910e5218d41508d8c80f3004406485430336017c6798d2f1c460a84049803901ea3a7a02fc0c10135005605b801105020324030819b0442029417b807900b6174400a82f1127900560cd80b700f2016c2f983d70646004414080c90a620cb432e834f09b2005402f8504802b19740ee81c703c202141b882df002901e605b8011031a08141f483b900f202141704079816e004414080c9014a08141f482db076e0ee47ea818d065a19740cf82e10022017c06481a7005a0f4c07d81c903be01e46688cf719f233ac50b81a1055a09b425b4079819200440cd8235030e157c03c8d6702f625fc6c74079942e033c03c8d2307ca3512052c32d0cba0d3c05b8011014a063410283e91faa0edc0b682e501d61484042824300be10d2052c32d0cba02dc00880b103f60214109401589b20294162816d002a03a2109c16d1a021c220fdc05f1a02117c17341eb83fe10ca0dec45d0005025611a8233030e106c04b80951a31061e6b580cf1a4d052e2fe8288825b19bc1654127892e127422e410b858a0192069c5470a820a6a008c1fb0012108c030841d071e0e3400884ef0192042c0698439197e0da465c839d0c620bec66140d38216034c004801103f610741ea84d9071e0dbc1c682130336032413c827705261dbc0f58f6500b60f4c14b8186821707ec004841d00220324277842307aa13641c682130216049c1e892d281a707ec004841d00220324277842307aa13641c7838d0426034c085812705fe19349694127973e058c1ed90490e46251a085c439173e0da2069c06101a632fc65c86310c52330a069c3f709b2013203bc4651b09013668080c900c218a431e84cb0e1e01dc0de85b3009a174c0d0407781923cbc6ce804d0bba287a008c077002207ec004841d08460e3c31480610b8e034a03bc1fb0426002418a8423083a0f5426c807681c304b4390847e802307ec1098009062a107421183d509b2004403bd24b02d62e7c21c8c4b128d00460fd80090846084c0088061083a0f541c780770c52034c50b822309ba001406081a1127a343450f80ff0d0e2a12069c0c9045501de0648061009a18a4115404d81822ab2008c19f001307ec004838d043a049c1688f99024a28ea004c1fb071e004400482290111004606980111eb211740858077073a034c00881fb071e0e340cd814b0a5201347068e131b7625ac3df885501c2385c32782dc809b07ec1c6838f0022034c22e810b02960abc03083950cce03240268713061a3742157c45d021609963178340829711741a083950c9e032418c410b80ee0e7429380d30022066c70a8dbd1c3637cc0ca87131fa500260858077073a1444057804f01a607ec1c7838d042612cc0aa8171139a093418180091c1d042e03b80d308ba058c187407780ee05b2069c54b073a0adc0ec816c80ef0ec40b5400981a600440fd836f0426066c00480771eb20d0413c8c25184609dc13040778012034c030801103f60e340cd807705c60d0472286310c6e391c71285030406031a03bc0111eb10026008852f1eb2042c0fd838f06de0e34109819b0012032426d814b073a02bc101850b018601b40f582e300ee12aa0a5c1fb00220e3c1c6819b00b6027c061806d03d605b40b5814b08b90026069801103f60e34132842f07be0022132c0d3021600440fd838d04ca00261a0800900ae3f4c0ca426583f60dbc1ce820305d213242e7410b81a600440fd838f071a066c2da821f085e09947ac806102c6042c20183410cc9042e7ac83410bad034e00881fb071e0e340cd839502160324293854b04ca0abc06982d70cce12fc06342d7843e058c39340d384ca0b5c06982650ca6199c0ca81090f7e) (q (ReplayFast.packedGroup 6 0x3f3c1858fcd054a15642bb815d0aae095c27c402f8506067c02184dd005e12d4002807d023613840ae803109be134c19d85e901de07ec0e18431032212ba018c043005e1374002845109c100be1418847050620ec0cf81ed0f1e01f47ee8367241900ae03b809a804712942b08088804300040278359005e152c40e401d83de079c0338b1e802b02841d540078002001c27b400d82e60b1a003c005031d00060d78007016e0254018800d0192008c00083ed0056081400a8d911aea18d46c64015806202dc003802300020fb40158205033605ac0b6800d0192136401080450c0203940cf80b101fa017c00a82c509da007458f402b816e00c40038023000205b400680c9004201141f68601227e1fc4058809505d20b9c60c80eb005601a413c8247233210d2011c00701fa099400ac0b7012a00c41e0812d018a352478e819b040a39040e78e7a801b00c40588007016e136c87d860100dd001e07e801504ca008c00a80b7000e0cd4040873e800f00c404a8f1d016e352401183c10336071c0ee8e411cba3b3c01c852f0dfa03dc3da87bd1cf63f1c7ec8783015a001c00682991d6a0b6c78040238c0a008c00a92ab006202541b6802d094e06f2011c015016e025407e8031022a008c96d80990401008e0118095014a0b4c1e240a5802a029204cc05106ba151c87d82808047005404a80fd00621b54132869e804302dc04a803107da1fc41d0873101a2033c1d28193040a0ba200ad2ab006202dc1da83e711b6180400a8049023213cc27882c3033617cc07e80990816067c0618021004607e40e8821502ee01cc01284c3073e04ba04cc031013100560608031016e0ed41f388db0c020052060c0950062197420440958182025405b81df06fd030604a80d303be02dc04a81e300621a8200ac0150c09029607e8264812b02540d7409b818e11c204ac0b702f20294102819b0136185c01880c118320b9c17480250392051c1f383b50129051e29e85f30a66081417480fd07ae02d40a385150d0614142bc86f6828f17cc24640c18c2e05b42f980310fe21c34028848d0bca11d422e86ed069a14c2052c1790336026c19a85f30a7a1654238409b8c2e05e4018814707ce1fc41da809b040a072417382e9004a025601881e1018202540c9409b8062051c3f88c1907ce0ed426080e502da03bc30b81790be614f416b829b0a2a159c2b581e50102011403c846b1ed20294276809b1d4d0b5e018913f058a0b5c08b81b50a450b5e111803701fa07d4018913f01de08dc3848bdd034e0214112839709da1a82162c0310782388c3a08e9a828f05b40bc85f30a7a03f41eb8015069610ec0a38031066e0a842828c6d17422e6a0a3c1791e82072407e80310002051a0bcc0fd00620fb41bf819b00b607840b690fb02f2032400082c50b3635243128d0e858b01442a0842908660d7207ec1af00620b1407e85fd21f61acc16b92ab00010b5e01885fd058a03f41f491b70d5e01941a142cb8cba0e62162c5fd016e0dfa018c0b700610ade0d383a6803b18bc00e41798c5e05e2060c62f018100063178000809b18bc02640e18c5e03820e8c62f058906ce31781d0806b18bc01a40618366018210dc62f0435086610c8060855f18bc217405380a6018214dc62f25010a5e3178702852318bc364417d8c5e05f204cc62f01310a263178656850318bc17d427788b601820cbc19700c109ce2a9806084e309cc030426d870e0182124c62f07e5090e317839082eb05d403042358c5e251a119c62f092108ae31782dc845318bc30d421d8c5e3e8a109c52500c107ee5c88060835718bc28941a98c5e20620d2c62f25ad06763179114833318bc96f4187a26201820c1c62f0f4905ee2f7806082bb1d1403041578cc201820a8c65b00c1052e3278060827b192c030411f8c8a0182085c61f00c104062d2806081f7188403040e98b220182063c58f00c102862fc806080ef166403040738c5e0ef2032c62f0605007600e82c50359015e0ed81e1043d00c6008839307aa067c02b801700ca00c42f983b707d501961c983d50832067c02b80c700ea01dc203806100220f042938601034a0bec302816b043e03bc0ee804509de07840e38b1f0aa206ac02a868d033a019450b8a1f00e63cbc7238e631e2e3cac38a8bf304e217dc1a4407380e618c47228d4d01423982039c1571c86352c72f803b169d01966cd8d990c62367200bc01d002e2c7a018c39301f6015c074839307aa067c02b807303c2074c09e807709b200441e08b1f02020814085832b00f2019421e80310d7e308c5e3839b01ed042e1c98407083218a403b853308de01cc08082050ba2015c1ea819f038e074c09e80c709b200441e0860501de0ccc45c844d0dfe042c1c48831090a31bc5fe81a10d32346c6b480f71ae1042e0a58e468203015c1c983d5033e01cc0ee81e103a604f403b840700c2106426c80110c0a0fac02d84c500f214cc1998629033a3ccc0d585c904c23e7416d87bb07c61fe452b4073827a0e4c20c8057080e01840808073043e18a40ed866482030e4c07dc4eb02d501ce02b80e907261064203806107aa067c063813d0202136403c86c10a66181407788b90d0a153c36b809b1aee285c03981a08137088c04d8fdd03d903a6022860481ab076c1048d990c6e366a063c0632212) (ReplayFast.packedGroup 6 0x60c004413d8002076209cd2ab001104d630a8008825f088c004411f80022bf208ec5db001104662ea8008821b18dc004410b8bba0022080c0010ef2002207ec0011fa103ee0008a0e81ef00045b340eb80022da2074c001155d03960008a1281af000447640d380022792063c00115f5030e0008af6818300044cf40b78002282a058c639001102b631d8008814b160c00440a180022852039c07300110276132800880cb019400440958c7e0022045c001150501de000824480c3000449c405380022df455a404980022ac200ac01500870004559802fa5de0022011c001156500560008003026211748978ab4801b3eec004c049001a08dc011801500121a34098802f08ba4054442401f836a113a00ac00d00ed0026006802f001215cc01181310336129400f818f05a604042668603003a021400a401f805e00242528061004604c436d827f003e191c972401f80021b0c006802f0012007c23d84f700c2109c14e8487021a17443098561001d007e08a800d005e002424d80068013018400680230086007c03e800900a643e4212837a80a700240cd82a5022a099a004c19b0012018400f8095004601f4006848f0086138c42d90571046014c152826701de04e422c84a51eed014e000802300fa003487e837b023a13e419d84808013008c098802f037a0004030801f012a008c252808b00fa00bc00680430012014c0cd827703ce0a9487e837b023a13e419d90590901014e000802f003e1f7c26d8009004604c400b8053013a03ec085811f027a066c2a8850480a7000400f8023026201840598b1f00d200bc006848f0086138c431878f00fa029c06b80bb00a61f7c20a83ad0336007c011806100fa0034247804309c6216c82b8823014215dc0f18459026902860008023091e003402184e3014e129442c87fd001e17441e7824480a70004017801f0fbe136c0308009004604c4252808b002e01f400680430296055c0a8836b163e01a40318af30336079c2a882a50dc643e402980ef0de2114c1bc4095801a007c011807d00c2010c14289528117008c09880670382072c27d8b1e803f007c030800d0e0207d200fc4a5015a02540508061005e09fc006808b03ea008c247800d00c2010c271885b1096215c80f914b05ee3404361801120b208dc7df869502a6082c0a282a5003e08ec13140a18142008c247800d00c2010c27188590b1a004463c80a5046d02b60118131005e06f2050c001001a0912045c00d006d0226126851680c309b47ac400d804604c4017845d005e00340fd81690cee0c940b581b10d721a9c12a91a304ba1bcc1018301036e03a40f3400d801a01268d6802f004604c422e400d80922b1c00080610116008c24785c509c621642c688570092022456980a112ae003450f408b8002012455a400d80020864006808b067222dc7e88cad0a9603bc21640a191fa2004346808f81de0a52030c049011200bc5c0808f00c22c52047c049005e2b34000808f00460474153848f0b8a138c42d9057015a04fa047c04901122b4a024c089005e023c565804907e2008a047c04900460fc4024802301421224011808f015b01d426640a1805e2b02049c27905c5012605082d30336012408182408093000408082d3094a066c2668fb903ce019c0118131005e110c10f831f0092007422e860c8093040416984a51f72066c26681e700ce0054351821f042609cc0b980490125005601181310c06182458f844302e6005410f817b062d0296266810105a612940cd81e700ce3ee414a814d0e121b443678174814302840448a8c8143008c098802f05720184252845d0dc1018608082bd094a3ee403040898112008c098802f0a2d025617a80c8811303bc01182ad01120004011802f0b6e17142c54089804604c4017845d01cd01be08a8011089d014e000802f163e1f7c03c806307c10126252810105a6066c37d8151043d00c60b182948057066c00e4023806200ac0118dd90bca0424024402380a600bc388802300de310c24e91ed03d501be08482d102de066c252830f03ce07bc34585632595014e02981fb0111014e0008dd9021200bc4da85b10093473c266844300a500ae018806f021e025401585cb0bda2a32015c0010062043c01589eb150500ae018809500de043c4f58933095a2a1400089eb05aa11442f2810904e200ac0508219001a012421540a185aa1144254848b20421b0454385eb0df10256087809503f627ac5474095821e042404a81fd151a026e084816d0e160ff411d820705d1025603782fd012a026c03d8ad2813704240178c65014e026c11082d10dc1026e7a3886310120c448ec84bc812b00040878095202201ec559409980022ad204ac00103f627ac57e4089800200bc4d5406f80de01da040c109174a04940b24077805e0892037cff9006e043c4f5820a80bf45b410540438002134426783fe806307b4018802f13b500c601888dd021e129403089ce806300bc22e800300620bd417e803f1e8e215c37389d6806300bc22e8031007e000401780030fbe4a3442b901f005e277c46e8b41032e278433b827102b609f44ec403f80022752018c4a5005e1174018827f04f2189a018c02f08ba16ea017c03f005e061c26e8031000a00da018c001007e0912017c03f00020a0c0cf8043005e15bc1f783630926)))) (q (q (ReplayFast.packedGroup 6 0x38ca005c00b08ba008e011802f057a128411d86d30a9a04ac30e871100c2066c09986c5053e05d402d402f80ee04bc0cf803f01fe022a011c023008600bc03b404380ee04bc0cf84dd01ca010c5a080c31196158c2c680ef022a279c074400b80961c440018011036602740058dfe809701bc250816b00e20204030804a81031c0403b812f0ef6022a037c06f00ee01c40b480ef025e0704074871100e613d43448df30cba385408d807d0e2617da037c49700de1842038c0ad02d201c422880e880e303bc040807700e203ec05684d5086e447c25080d7025e06440b5804b016e029c069841d02461eb4366916d090a1184420878706fa111a056c0ad010301c403b819f0102039c07b4081833e0304040407180e200fc2f2808080e3137400181b3015a000c0088711094e310c0388c650212376409280af01060552056c07701ce0392005c19b0015027e04e83c480f7075c01dcb750201007e01d801f159500ee002801f803e1c4413f803b00f6042c38885d3015a30346f580031c2a004407180f5013e024a07ac4a302a60aac323848081c7403c0a98c1f021205ba056c4d724d221640858c7a80f700dc01dc5ed05fa3d1c42e889510b21ff442b901f09ae042c09780ad012a15542fd8957224e04d411384bb02c2057c05f86750a560f241e7832f0076252c888401f81c61c4413f810b000e007c01b823709ae49a442c810b0d2a2f741d180ef014e01ec0b2401f8e2201ac08a801f02ae3c8a071c2b901c603d416889da81eb038c5448701025e1dea071c2a509ae04bc272886310120c4415c893281ab014411140a38192171c0d781391b21024e226891f036606d2043c36d083a0b2a035c08703be021c29f82d308e6096c12c809304fe01ac354809f042e007c090822c80d7024c12c825b010e14fc169868b0d7e078c168843d1636117410380af0a7e09fc23985d700d606c4001409384b2081c23980870a7e0b4c04992e102a61a2c35f821903c610f434081a301c60502049c259040e021c16988b112d201cc8b44087810e096c0b6408784b60b4c043847304b2024c04f827f042e003c0a280a3003e1a2a049c08705a609641278203038a09fc17182e902d213240128093045206cc00f836d0d1605f420a40939b2a390473d87671cb9007e0d98011003d021e169809303ba02bc26c809f00e6003c04380a3002205ec8e884cb0d1605f2051cf231d4e043478e40938572093c12c82d30146080c04940a389b2027c0f4821700e606f4007409f8a8a054c21c8192810f31d465c810d197d01e60d9808680db1514080405d8a5a215426e8555000a162200ec2050aee04b40088e9d041238942978ead0aaa304c69880391d2231d463b801d00da393c37e87b50f761ef43df8fc70ff23f1442a8c291aee06dc04f8c4b040e3abc17980450d2e03d2022c3470d2a162200ec2051d2208247128577025a31d463b8c13003a004c04f80a31aee0bfc0ae841508ce11e41b681b3033e01e200ec2051d2208247128577025a31d463b8c13031a050c0c1816b036e0fec0b68d7705fe0524022845d092a13ac02e80d5003a0a3c143880e828708241028c1318ea31dc62582070c8d01b62bb8205025a31d463b8143036e01b40dd8c4b02e9057601a805d0451050e1028c131a6200e417f92cb02fe05d202ecc13040a050c727805d1a6200e42ad414382ba02ec6098209040a0bfc6988ead007215540a1820702ff1c44297927705e5050e29785771d4a050c3df885503961c642c4415d802205740bf818b040a06f4727418b807201742ad417f8022057460982051a61057660980d11a8206043da8fc7182e06f4694411f9e0a00940c540e3883a038a075c54702ba053413a40d5898a27f40f740c79d4e390468781c910563972050ce8908aa3a32043c22900220db4043409986da08a2024c4dd04d204bc032804904f2014a024c26912650056024810f0029014e3268e98809301240cf8015025e014c00a812f1fd9014e0218c110141010e3ca8fed01c9005600a809900a6010c061c0c3033e034a029c099002a014c06984dd025e0a2c15280d500ca031c1fb807b0d11035608483610d5e0aa427f405381320054021c09b007d005600a804300a6035408f80eb08a20794074848f02fd03560d9808b02e60af43578475018b22bc18d82cf08ee111439540538086014c608811e80130354004404d818a0022000c00900020132070c0e1001108b620080088457297c00441b3800206cc00440358012000401a421b8002086c004422980120004157422380020d6210ec00106ad086614d800881c70004071421380024232103c00900020a5a100c00900020a420bec17d001107f60048001051107ee000858483df000492541eb857e00220f3c0010b61079600085c483b30b3400441d18a0200220e7c7cb001107060008252837b092400441b7800208b20a0c001028106c61218008835f17d400441ab8012000411a41a980021dba0d2cbb3001106761198008833308ac0044197845200220c9c009000208720c8c3f90011063e0008b76830f0fd4004418380020d920bdc001077d05e60008ec682eb002400081aa82bb06a4004415b800206940044157800242ca0a9c001033a00220a8c001033200220a6c009000230720a5c0012445051e81e8008828b) (ReplayFast.packedGroup 6 0x7c1309227060e0b6c77e40478016007c0858d4509de3532022c00b003e042c72284ef1c750076005801f021639fc2778e768027002c00f810b02d236bc27788e2801b1c440ba800d0025006e005801f09ba00145624013808e151400f8547123e14f42a485270a22017c00e82050422004c277801b008a391c71b8e1f1c9216e42aa832f030a01743e7833f10d21a3c3498ac4808b002c00f891f0a4e012c3da87bd0f7e3ef47e2885500ba3a047418e730aaa0104022833f014a041a02ec00b1e6e07c40548d4e80971bf40c08d408037002c6a58e431cfa02a420b929c8027004c78d8f091c72012c73a401380160004097801f033e247c08580131c6a38f470e86191c7e0cbc2dc8555030a3cdc05587cf0c8e06fc4088869008a1a4c4ec889d150d004e005801f033e018c030801b0026024458f81950f6a1efc7de81f11cf201747384063831209bc39887af06264a72030c1c7032a0b843da80551f8e3ef45c58e5b1e6e392a00ec0010016007c02f812f008e14f42a385490a22018c3da8fbd00d63cdc0308c13003a13bc6978e9f1c460e94055806d03f20b82036c05500ce156c726401d803a3aa2035c01f1d5a13bc7514063803e018c2778e9b0302388a031ce9d03023892030c5e1003d017e00080470a8e1524388812f02d605446098dcd1b82374c6da804b86260602023c711020205d428f85c306a500ee0978000803f1c4404e801e804300840d98016803f002c00f804705aa012c005800102161c4413c89331e0a294401d404b8b96011e0058001025e042c22e86891c29010e1498278801b16f40064037801634dc1e38edc806b06cc021403182e2058c0ac402f9e8e002a016c09d1d4d00ae2bb871f031100860d98098802f129c0468006801f17fc355872a801306cc33e822880030004808800b0002005c192800f044a3d1c08785d310ae082c01b88330252433c36982c903b208dc263827d0cfa002421f80ef051a05b40578082802f002c00b800f008d005e007800113d6000411281f50016133c0858701041641a446588d1200a411438b8f4b0d1a422411b4001800207b2007c001033e07b2004c325041608dc01b888502e61a340624007805a00441d34001800204c422e80068003002c03084a1005e012c00384d90002124c01084ef006a00242e881ab001e01c438082d316ea066c10081e1078a147411b400f82b604c400b80b304222c7c1ba806300ce075c283400980160084003802f000213bc0088061094200240b1844f001e1a4411b400f801e002a004c00b000e00bc000802109de01842508009001f042c038400980ae00d46a6802b1d56003c079821f01a2100c004402b80161a4402b832b03a6077436886cf046e016c1e286b1060100860178131000e000402f8061094213c4018802100d60dac015406b801600bc0e98071021600f471d8f1910e632da018c6ed0062015a02fc02f0262000400b8061009613640ad805f03c2123429e81db040216fc2de85c10996028c63f83e080bf0084038802f0262000400b80610942012c08d806b00da017c3ce808f1fbd01b6005870109ae1744346871700be22ea035c175115e01b42a285c30476112a010c2d300c1000603084a100960004214806b004208fc051406b80c210a4000804b000e1364277806b05a62dd2035c3b30325008607580a2800301c40308429000e000427780a30016046c003810b000213bc78c806109421b6c017807506da08fc19c806b0c26008425d906105a6066c7668e3b056214bc44f81948043002c38084d702160f24010882d105e1cbc82b88c30d82115c09f89370e2d01ae1b6840d12a2120a000c04b03ea002c003802f00c2295411e841d0942012c26c810b197e000426382f7030d01860118036805f002c025800700d601f4037807301be01842758011067600ba037c00b000e01ac03e804b00de13bc0fa810b08a2342411b833b1a06151c10e406f80161284003806b00fa012c26c84f100223414037833b0216344c0d5823680df002c5d18d050676108461980930d62058c0c9832080d7008c01b806f000e13bc008865d009610a41d386df00d612e2038c04b03e901be02580df00e6028c21486c680c313bc0088d04805f3214017404b8016001c60885d3006d008600588cb119e1ff444a83c901620ce424c40078016001c01086db0046011e00f81f4804704ec00540218042008c263800b0e02135c1d781cf105220941154023800e07d2010c00b000e046c010802306da0274001806102e6012c03a823d00de042c3808e1500e20b4c04e807b0df602ec36982b5008d01c600584d70216123c93090fd10b20a9480288a7013d01be005809d0262109c07884cf21fa1b4c81b40618016007c208404b8006010e2148078804300840d980028043046c26d8007033a01f401f802101de3f7c3d1878d02d6029c463822103fa0c5400882370872125c9368093022e06ac03986eb0dda06b466e810d19bd00860b28021195208da01fc03f0015001e0058007002a04ec01b403f89a60cec08d90150bd100be005813b08d1008e20e855c800f0054003800b026200541ec826b00ca133c93088590ffa05ac05385e7181a302c62540158e1605ac35684fe801701dc00a802300ee1c4400582fd013a172c13c8f01002206cc0cd8ef90e82)) (q (ReplayFast.packedGroup 6 0x542ba800709520c9401d802f10c6202401082a500260d8200ac00700923fe454640138076029c05980af024a014403a80308023004422e8013000a004401d802f10c6202403280371bae0084152800702ce0c9400685cc8027005400340058022005c0028041157100160028acb0026000a00bc01113b5004e0d9808d006900460088037000e00ec39d805316fa09e2008c4dd000a067c4ef400b883a000a003c0070026067c012807d00761374002804f003a007c0018011008a005c8e88019007e13bc0054013800e06cc001801b003e010c01e4007804e004c02181390192001c3d44027813a0154015802d002608a40cd80571cba3c8c0138e4104423b143de877d02723c9402682a103be031c6878ecf007200cc02c807e80af015401680130452066c02b805b1752001c6ca405784524acc0e4804c80ab00ac00982290a8e05340218f248057004c114819b1c823c3c77381810f761fe4015402d802600ec114802c80030284000404980920002005c1c30015014625e800a809f00047eb800a8097092c0054007800e287a023c3310001011644e80008087001c0d240418322000201ecddd00150016002800a80730a9c000402b800e0bca013c11d0015009600389e080430c44000401f800e2afa00ec00715a5006e0038acc8033001c5634017800e2a3a009c00b0036004c001841d06da027400e8175003e083c10281970032005c05480ab08ba383c6de8dc71c321bd42dc92a8803b000c20e801b013a004c010801d1c290086005802100220f1c00e8dfe80430074690401b8026000c20e801b013a007e000812f1bae0076010845c8037000c0538013083a0db4106820300330004003800b025e005c22e801900ea01e413f81e70c56383c6de8dc714ee25ac04b814e8033002c0038001025e12f456640138006107411e838f002600640038001001615dc097842904fe079c26784e510ba225404a85d1078e0c741908dff0392075422e8e591c6e04c447740198006107411e801308660004003800b0aee04bc214827f03ce09446988ccb099e29dc0e881eb0392075408e8d2909fa3492009c0010016001c05380030aee04bc20e836d0026080c2148337064e079c26784e514ee12f442e8895028e0eec00380ed0cf5004e003800103fa004c00182bb047a04bc20e842904fe079c2eb845d02c604940ac82a50515004e000800b000e029c001812f083a02ec53b842903cd0036095870b047605dc30e85370611000e0cd800d0006004c08a818e8027000c00c821102d9000e000800300320034097801300b6029c0b180370036132400e80bb004a271c0b0801e8037004c001805b02c6006400680270546120c00d8412804f000400184db0026016c097803703e6132c006840505d20b9c01381270085009e027819901f9007e77e8e6f1c6236a40a78860803b0ea4207801b83fe0e04233854b2091004e00c801b001a080c0c68013003a04540cc814a803b01443748483020a0352009c00100060bf4009401b8032080c0b64019800e00040068003025e3a34711801b0032304c0b68f69031d00660008547025e136c20f8215024e058c13d81ab0e4a3a9a006c007000204bc00680188037087c75081631b463f4c430400d803a007c1088027001a071c015400d803a007c0138007040a0034179801b0fe639c43ba8e56806f0bf4000402b83920e8439880cf0036340a013c01d003e08141088edd1c5636043828e69038e08e4728401f8016007c76e8e2b1b0200f405e8119006e080c73481f7019a1f3a00fc00b196a000c00d8e351b123c2c05f80bd003e34fc05580cf1e6a1a943da81e1038e3f1c7848b8b1cad007e005811902c6080c6d58e712552218200dc00705e61fdc3f98fa91f7a060400d401d8002000c012801d1dba38ac76b82f9003e08bc67d81c91ca201645f38180803f00040058003004a3b5c17c8e2b1dba02ec097807503ba036c75c87870f16032c82b85d303c2002c02081810f761e5c3f782b30262046c1e1845d02be021c19d80f91fbd007600380010006009417987f70fe63ea47de801b03023bdc00e830703ba3b2200ec1810e96340a00dce350036348c30c820310d6387200dc00b01520f1c0f88e3b040a387200cce8d1d361b7471140138016001c0cd821f004a38c476b8d3d1dfa02ac7e9857c801b0004003812f1aea359c6c0800d05e607843fb89851b1900360038d811ace334417980332225001e000800b003e042c0068007014e00640b1812f1e4208341018045003a009c3c487fd07460f343468339123e0a54009801a804f000409780dd01b206e43a5401980160004003810b001a04bc6e88e03041a080c0088db91b8a37f40208b090f6a3ef479b89c3039a3842003c16b00160004085800d007a007c26c80470336087c02d8045000e06340fc8039197e3c8c00884eb1e2a05b43848055005634d41838f05023e0e14012805700ce05ec00c80271cc100ae005810b03be077439982b6800f0004005801f09de13b4003810b1956011c01e84d90e22087c02d818d03f200ac913804b060e3bf40d4802505b6006412f80cf0d4a0444384810300d206b437480e10cfe143c089402b8016042c0ef81dd00563c62003c19b00b606340fc816d1ed2044438480d5042602140d380068097002c000810b007a) (q (ReplayFast.packedGroup 3 0x3c2cf864d040a080c2778f59000604f402581fa801f001c007902f0ae9000600380010e16178c0b682e51826093c7ac4001800e002401d85e302da05a4609820307ee13bc000400f801200ec1824009800e0014009870b001e0c9401d86af07b213fc86282ef0c3a0b040bc800905d200a41728c2d040a082417b80ef0e1209841bb82a5043601d40234009800e0044192801305de13fc2f88015046202240044015891a004a004c007000a004400984ff0be20c94385800f0d5e0cf430e835b062e118c0b980b5001201f40018cf7017207ba009c0110076019422e80070d120fda008c131000b001400880070136) (ReplayFast.packedGroup 1 0x38009000a3044011800105ee00ec00180210ffe04dc065807d0ada002c0d04003854a09e4003832500190006004800708e6000438585df0bc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34218 : (runProg 6 (evenMask 217) (s34218,get4 s34218 0) p34218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h22 h23 h40 h63 h64 h78 h79 h84 h87 h90 h93 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u93 (R u90 (R u78 Z1551 78) 90) 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34218 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1122,Z5023,Z1122,Z1122⟩,⟨Z2029,(R Z6264 u16 16),Z2029,Z2029⟩,⟨Z2778,(R (R Z7383 u16 16) u40 40),Z2778,Z2778⟩⟩,⟨⟨(R u84 Z175 84),Z3816,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1385,(R (R Z5523 u23 23) u87 87),Z1385,Z1385⟩,⟨Z2242,(R Z6546 u40 40),Z2242,Z2242⟩,⟨(R u113 Z2924 113),(R Z7631 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z489,(R (R (R Z4314 u22 22) u23 23) u87 87),Z489,Z489⟩,⟨(R u93 Z1599 93),Z5688,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u49 Z2495 49),(R Z6857 u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R (R Z7807 u40 40) u64 64),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4508,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1851,Z5866,Z1851,Z1851⟩,⟨Z2642,(R (R Z7139 u40 40) u94 94),Z2642,Z2642⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3653,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1201,Z5043,Z1201,Z1201⟩,⟨Z2083,Z6340,Z2083,Z2083⟩,⟨Z2819,(R Z7425 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z233 65),Z3845,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1410,(R (R Z5552 u23 23) u87 87),Z1410,Z1410⟩,⟨(R u107 Z2274 107),(R Z6626 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2973,(R Z7674 u40 40),Z2973,Z2973⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R Z4357 u22 22),(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨Z1669,Z5759,Z1669,Z1669⟩,⟨(R u113 Z2518 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3185,(R Z7838 u40 40),Z3185,Z3185⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4632,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1884,Z6024,Z1884,Z1884⟩,⟨(R u84 Z2670 84),(R (R Z7182 u16 16) u40 40),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R (R (R Z5427 u22 22) u23 23) u87 87),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z2155,Z6418,Z2155,Z2155⟩,⟨Z2867,(R (R Z7478 u40 40) u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3876,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1445,(R (R Z5572 u23 23) u87 87),Z1445,Z1445⟩,⟨(R u109 Z2319 109),(R Z6700 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2999,Z7744,Z2999,Z2999⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4400 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1748,Z5784,Z1748,Z1748⟩,⟨(R u113 Z2551 113),(R Z7021 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3305⟩,⟨⟨(R u84 Z1018 84),(R Z4957 u22 22),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1943,Z6084,Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R Z7320 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5483 u22 22),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6456,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2883,(R Z7563 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z408 1),Z4074,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1510 93),Z5669,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R Z6776 u16 16),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,⟨Z3068,(R (R Z7781 u64 64) u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u45 (R u15 Z633 15) 45),Z4483,(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨Z1784,Z5811,Z1784,Z1784⟩,⟨(R u49 Z2590 49),(R Z7065 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3321⟩,⟨⟨(R u84 Z1034 84),(R (R Z4977 u23 23) u87 87),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1985,(R Z6166 u64 64),Z1985,Z1985⟩,⟨Z2755,(R Z7355 u16 16),Z2755,Z2755⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1128,Z5027,Z1128,Z1128⟩,⟨Z2038,(R Z6284 u16 16),Z2038,Z2038⟩,⟨Z2782,(R (R (R Z7387 u16 16) u40 40) u64 64),Z2782,Z2782⟩⟩,⟨⟨Z182,Z3823,Z182,Z182⟩,⟨Z1390,(R (R Z5527 u23 23) u87 87),Z1390,Z1390⟩,⟨(R u43 Z2246 43),(R Z6568 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2937 113),(R Z7646 u40 40),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4322 u22 22),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1627,Z5693,Z1627,Z1627⟩,⟨(R u113 Z2506 113),(R Z6870 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3139 109),(R Z7818 u40 40),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4566,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1862 u40 40),Z5964,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R Z2652 u20 20),(R Z7152 u40 40),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1240 84),Z5048,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2092,Z6356,Z2092,Z2092⟩,⟨(R (R Z2837 u87 87) u127 127),Z7448,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u8 Z251 8),Z3858,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1420,(R (R Z5556 u23 23) u87 87),Z1420,Z1420⟩,⟨(R u107 Z2278 107),Z6648,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2982 90),(R Z7681 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4364 u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1673 u94 94),Z5765,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2523 49),(R Z6958 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7845 u64 64),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z4676,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1888,(R Z6040 u16 16),Z1888,Z1888⟩,⟨(R u84 Z2674 84),(R Z7266 u40 40),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1299 93),(R Z5446 u22 22),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2178,(R Z6426 u40 40),Z2178,Z2178⟩,⟨Z2871,(R Z7488 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3881,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1449,(R (R Z5577 u23 23) u87 87),Z1449,Z1449⟩,⟨(R u109 Z2325 109),(R Z6725 u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3015 43),(R Z7748 u40 40),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z602,(R (R Z4408 u23 23) u87 87),Z602,Z602⟩,⟨Z1756,Z5792,Z1756,Z1756⟩,⟨(R u113 Z2555 113),(R (R Z7026 u40 40) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3309⟩,⟨⟨(R u84 Z1022 84),(R Z4962 u22 22),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1964 u40 40),(R Z6100 u64 64),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2720 113),(R (R Z7334 u16 16) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1360,(R Z5491 u22 22),Z1360,Z1360⟩,⟨(R u107 Z2229 107),Z6468,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2888,(R (R Z7599 u40 40) u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z434 65),Z4087,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u93 (R Z1517 u77 77) 93) u94 94),Z5674,(R (R u93 (R Z1517 u77 77) 93) u94 94),(R (R u93 (R Z1517 u77 77) 93) u94 94)⟩,⟨Z2478,(R Z6792 u64 64),Z2478,Z2478⟩,⟨(R Z3078 u64 64),(R Z7787 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),Z4488,(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨(R u43 Z1801 43),Z5830,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2604 113),(R Z7081 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3325⟩,⟨⟨(R u84 Z1038 84),Z4996,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1993 u110 110),Z6188,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R Z2760 u22 22),(R Z7360 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1137,Z5032,Z1137,Z1137⟩,⟨Z2046,Z6300,Z2046,Z2046⟩,⟨Z2786,(R Z7392 u16 16),Z2786,Z2786⟩⟩,⟨⟨Z194,Z3827,Z194,Z194⟩,⟨Z1397,(R (R Z5542 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u43 Z2250 43),(R Z6586 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2949,(R (R Z7659 u64 64) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4344 u22 22),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5698,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R Z6877 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3158,Z7825,Z3158,Z3158⟩⟩,⟨⟨Z883,Z4576,Z883,Z883⟩,⟨Z1869,Z5992,Z1869,Z1869⟩,⟨(R u84 Z2661 84),(R Z7160 u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3679,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,Z5054,Z1254,Z1254⟩,⟨(R Z2100 u72 72),(R Z6380 u40 40),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2841,(R Z7462 u40 40),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z282 78),Z3862,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R Z1435 u20 20) u26 26),(R (R Z5561 u23 23) u87 87),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u45 Z2301 45),(R (R Z6670 u40 40) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2986,(R Z7701 u94 94),Z2986,Z2986⟩⟩,⟨⟨Z565,(R (R Z4382 u23 23) u87 87),Z565,Z565⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5772,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6981 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7851 u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z962 u23 23),Z4688,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u45 Z1898 45),Z6056,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2686 49),(R (R Z7282 u40 40) u64 64),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1341 90),(R Z5450 u22 22),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2204 u110 110),Z6434,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2875,(R (R Z7533 u40 40) u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u8 Z356 8),Z3885,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R (R Z5582 u23 23) u87 87),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u45 Z2332 45),(R Z6742 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3033 107),(R Z7762 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z609,(R (R Z4416 u23 23) u87 87),Z609,Z609⟩,⟨Z1772,Z5800,Z1772,Z1772⟩,⟨Z2574,(R Z7036 u64 64),Z2574,Z2574⟩,(R Z3313 u127 127)⟩,⟨⟨(R u84 Z1026 84),(R (R Z4969 u23 23) u87 87),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1969 u40 40),Z6118,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2734,(R Z7339 u16 16),Z2734,Z2734⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1368,(R Z5497 u22 22),Z1368,Z1368⟩,⟨(R u107 Z2234 107),Z6484,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2892,(R Z7612 u40 40),Z2892,Z2892⟩⟩,⟨⟨Z463,Z4093,Z463,Z463⟩,⟨(R (R (R Z1542 u14 14) u26 26) u29 29),Z5678,(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R (R Z1542 u14 14) u26 26) u29 29)⟩,⟨(R Z2482 u110 110),(R Z6820 u94 94),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3097,(R (R Z7793 u64 64) u94 94),Z3097,Z3097⟩⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u47 47),Z4492,(R (R (R u15 Z747 15) u16 16) u47 47),(R (R (R u15 Z747 15) u16 16) u47 47)⟩,⟨(R u107 Z1819 107),Z5841,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),(R Z7106 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3333⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z5000,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨(R (R Z2017 u40 40) u47 47),Z6220,(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨Z2769,(R (R Z7366 u16 16) u94 94),Z2769,Z2769⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1144,Z5038,Z1144,Z1144⟩,⟨Z2077,(R Z6316 u94 94),Z2077,Z2077⟩,⟨(R u63 Z2792 63),(R (R Z7396 u16 16) u64 64),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3831,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1404,(R (R Z5546 u23 23) u87 87),Z1404,Z1404⟩,⟨(R u107 Z2270 107),(R (R Z6598 u64 64) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2963,(R Z7666 u64 64),Z2963,Z2963⟩⟩,⟨⟨Z512,(R Z4351 u22 22),Z512,Z512⟩,⟨Z1659,Z5705,Z1659,Z1659⟩,⟨(R u113 Z2514 113),(R Z6895 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3180 u64 64),(R Z7833 u40 40),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4602,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1876,(R Z6006 u40 40),Z1876,Z1876⟩,⟨Z2665,(R Z7166 u64 64),Z2665,Z2665⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R (R Z5423 u22 22) u23 23) u87 87),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6404,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7474 u40 40),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z296 u72 72),Z3868,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R (R Z5567 u23 23) u87 87),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u45 Z2309 45),(R Z6686 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2990 90),(R (R Z7735 u40 40) u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4390 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1731,Z5777,Z1731,Z1731⟩,⟨(R u49 Z2531 49),(R Z7005 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3301⟩,⟨⟨Z982,Z4722,Z982,Z982⟩,⟨(R u109 Z1925 109),Z6072,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2694 49),(R Z7303 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1348 90),(R Z5475 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2214 43),Z6444,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2879,(R Z7551 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z4064 u22 22),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u84 Z1459 84),Z5665,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6770 u16 16) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3047 u127 127),(R Z7772 u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z615,Z4477,Z615,Z615⟩,⟨Z1779,Z5805,Z1779,Z1779⟩,⟨(R u49 Z2578 49),(R Z7061 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3317⟩,⟨⟨(R u84 Z1030 84),(R (R Z4973 u23 23) u87 87),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1976,Z6140,Z1976,Z1976⟩,⟨Z2745,(R Z7343 u16 16),Z2745,Z2745⟩,Z3551⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3800,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1381,(R Z5503 u22 22),Z1381,Z1381⟩,⟨(R u107 Z2238 107),Z6508,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u49 Z2902 49),(R Z7620 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4108,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u15 Z1578 15),Z5683,(R u15 Z1578 15),(R u15 Z1578 15)⟩,⟨Z2486,(R Z6842 u40 40),Z2486,Z2486⟩,⟨Z3102,(R Z7802 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z816 78),Z4500,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1837,Z5854,Z1837,Z1837⟩,⟨Z2633,(R Z7122 u40 40),Z2633,Z2633⟩,Z3341⟩,⟨⟨(R u93 Z1076 93),Z5017,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2022 u47 47),(R Z6246 u16 16),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2773,(R (R Z7377 u16 16) u40 40),Z2773,Z2773⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1124,Z5024,Z1124,Z1124⟩,⟨Z2032,(R (R Z6270 u16 16) u40 40),Z2032,Z2032⟩,⟨Z2779,(R (R Z7384 u16 16) u40 40),Z2779,Z2779⟩⟩,⟨⟨Z176,Z3817,Z176,Z176⟩,⟨Z1387,(R (R Z5524 u23 23) u87 87),Z1387,Z1387⟩,⟨(R u43 Z2243 43),Z6552,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2928 113),(R Z7632 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (R Z4315 u22 22) u23 23) u87 87),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),Z5689,(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u49 Z2496 49),(R Z6863 u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z7811 u64 64),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4554,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1853,Z5869,Z1853,Z1853⟩,⟨Z2645,(R Z7141 u94 94),Z2645,Z2645⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3654,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u8 Z1221 8),Z5044,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2086,(R Z6346 u64 64),Z2086,Z2086⟩,⟨(R Z2834 u127 127),(R Z7428 u40 40),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1411,(R (R Z5553 u23 23) u87 87),Z1411,Z1411⟩,⟨(R u107 Z2275 107),(R Z6628 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u90 Z2976 90),(R Z7675 u40 40),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R Z4358 u22 22),(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨Z1670,Z5761,Z1670,Z1670⟩,⟨(R u113 Z2519 113),(R Z6940 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3189,(R (R Z7839 u40 40) u64 64),Z3189,Z3189⟩⟩,⟨⟨(R u90 Z926 90),Z4644,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1885,(R Z6026 u64 64),Z1885,Z1885⟩,⟨Z2671,(R Z7232 u40 40),Z2671,Z2671⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R (R (R Z5428 u22 22) u23 23) u87 87),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z2175,Z6420,Z2175,Z2175⟩,⟨Z2868,(R Z7482 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3877,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1446,(R (R Z5573 u23 23) u87 87),Z1446,Z1446⟩,⟨(R u109 Z2320 109),(R Z6706 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7745,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z592,(R (R Z4401 u23 23) u87 87),Z592,Z592⟩,⟨Z1749,Z5786,Z1749,Z1749⟩,⟨(R u113 Z2552 113),(R Z7022 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3306⟩,⟨⟨(R u84 Z1019 84),(R Z4959 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1949,Z6092,Z1949,Z1949⟩,⟨(R u113 Z2714 113),(R (R Z7326 u16 16) u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5485 u22 22),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2226 107),(R Z6460 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2884,(R Z7565 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z411 1),Z4076,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u93 (R Z1513 u77 77) 93) u94 94),Z5670,(R (R u93 (R Z1513 u77 77) 93) u94 94),(R (R u93 (R Z1513 u77 77) 93) u94 94)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6777 u16 16),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R Z3073 u64 64),(R (R Z7782 u40 40) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z708 78),Z4484,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u43 Z1789 43),Z5814,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2591 49),(R Z7066 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3322⟩,⟨⟨(R u84 Z1035 84),Z4993,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1988,(R Z6168 u64 64),Z1988,Z1988⟩,⟨(R Z2756 u22 22),(R (R Z7356 u16 16) u40 40),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1131,Z5029,Z1131,Z1131⟩,⟨Z2041,(R (R Z6290 u16 16) u64 64),Z2041,Z2041⟩,⟨Z2783,(R Z7388 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u84 Z183 84),Z3824,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1391,(R (R Z5528 u23 23) u87 87),Z1391,Z1391⟩,⟨(R u43 Z2247 43),(R Z6572 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2942,(R Z7651 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z498 78),(R Z4323 u22 22),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1630,Z5694,Z1630,Z1630⟩,⟨(R u113 Z2507 113),(R Z6871 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7819 u40 40),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4568,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1863 u40 40),Z5972,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z2653 u20 20),(R Z7157 u64 64),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1242,Z5049,Z1242,Z1242⟩,⟨(R Z2097 u72 72),Z6364,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7455 u40 40) u94 94),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u8 Z260 8),Z3859,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1423,(R (R Z5557 u23 23) u87 87),Z1423,Z1423⟩,⟨Z2294,(R Z6658 u40 40),Z2294,Z2294⟩,⟨Z2983,(R Z7684 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4373 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1674 u94 94),Z5766,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u49 Z2524 49),(R Z6965 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7847 u64 64),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z4682,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1889,Z6044,Z1889,Z1889⟩,⟨Z2675,(R Z7272 u40 40),Z2675,Z2675⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1335 90),(R Z5447 u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2201,(R Z6428 u40 40),Z2201,Z2201⟩,⟨Z2872,(R Z7495 u40 40),Z2872,Z2872⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3882,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R Z5578 u23 23) u87 87),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z6730 u64 64),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7753 u64 64),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z603,(R (R Z4409 u23 23) u87 87),Z603,Z603⟩,⟨Z1768,Z5794,Z1768,Z1768⟩,⟨(R u113 Z2556 113),(R Z7030 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3310⟩,⟨⟨(R u84 Z1023 84),(R Z4963 u22 22),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1965 u40 40),(R Z6108 u16 16),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2725 113),(R Z7335 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3771,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1361,(R Z5494 u22 22),Z1361,Z1361⟩,⟨(R u107 Z2230 107),(R Z6470 u40 40),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2889,(R Z7601 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u65 Z440 65),Z4088,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 (R Z1518 u77 77) 93),Z5675,(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨Z2479,(R Z6800 u40 40),Z2479,Z2479⟩,⟨Z3079,(R (R Z7790 u64 64) u94 94),Z3079,Z3079⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),Z4489,(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨Z1807,Z5832,Z1807,Z1807⟩,⟨(R u113 Z2605 113),(R Z7089 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3326⟩,⟨⟨(R u84 Z1039 84),Z4997,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1994 u110 110),Z6208,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2762,(R (R Z7361 u16 16) u64 64),Z2762,Z2762⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,Z5033,Z1140,Z1140⟩,⟨Z2047,Z6304,Z2047,Z2047⟩,⟨Z2787,(R Z7393 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z195 1),Z3828,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1398,(R (R Z5543 u23 23) u87 87),Z1398,Z1398⟩,⟨(R u43 Z2251 43),(R Z6588 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2952,(R Z7661 u40 40),Z2952,Z2952⟩⟩,⟨⟨(R u78 Z503 78),(R Z4346 u22 22),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1656,Z5699,Z1656,Z1656⟩,⟨(R u113 Z2511 113),(R Z6880 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3176,(R Z7826 u64 64),Z3176,Z3176⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4584,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1870,(R Z5996 u94 94),Z1870,Z1870⟩,⟨Z2662,(R Z7161 u40 40),Z2662,Z2662⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1275 u26 26) u29 29),(R (R (R Z5419 u22 22) u23 23) u87 87),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R Z2101 u72 72),Z6392,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2844,(R Z7467 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u78 Z290 78),Z3863,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1437 u20 20) u26 26),(R (R Z5563 u23 23) u87 87),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u45 Z2306 45),Z6676,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u90 Z2987 90),(R (R Z7704 u64 64) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z568,(R (R Z4384 u23 23) u87 87),Z568,Z568⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5774,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),Z6993,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7852 u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u84 Z970 84),Z4696,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u45 Z1899 45),Z6064,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2687 49),(R Z7289 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1342 90),(R Z5451 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2206 u110 110),Z6438,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2876,(R Z7535 u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u8 Z359 8),Z3886,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R (R Z5584 u23 23) u87 87),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u45 Z2334 45),(R Z6747 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3035 107),(R Z7765 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z612,Z4473,Z612,Z612⟩,⟨Z1774,Z5802,Z1774,Z1774⟩,⟨Z2575,(R Z7053 u16 16),Z2575,Z2575⟩,(R Z3314 u127 127)⟩,⟨⟨(R u84 Z1027 84),(R (R Z4970 u23 23) u87 87),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1972,Z6124,Z1972,Z1972⟩,⟨Z2736,(R Z7340 u16 16),Z2736,Z2736⟩,Z3545⟩⟩,⟨⟨⟨Z139,Z3795,Z139,Z139⟩,⟨Z1369,(R Z5499 u22 22),Z1369,Z1369⟩,⟨(R u107 Z2235 107),Z6488,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2893,(R Z7617 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z474,Z4094,Z474,Z474⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),Z5680,(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R Z2483 u110 110),(R Z6823 u40 40),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3099,(R (R Z7795 u64 64) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u47 47),Z4493,(R (R (R u15 Z748 15) u16 16) u47 47),(R (R (R u15 Z748 15) u16 16) u47 47)⟩,⟨(R u107 Z1827 107),Z5847,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),(R Z7109 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3335⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z5013,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨(R (R Z2018 u40 40) u47 47),(R Z6230 u64 64),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨Z2770,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2770,Z2770⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1145 u94 94),Z5039,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2078,(R Z6328 u40 40),Z2078,Z2078⟩,⟨(R u63 Z2795 63),(R (R Z7397 u16 16) u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3832,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1407,(R (R Z5547 u23 23) u87 87),Z1407,Z1407⟩,⟨(R u107 Z2271 107),(R (R Z6600 u64 64) u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2968 u26 26),(R Z7667 u40 40),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R Z4352 u22 22),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨Z1660,Z5755,Z1660,Z1660⟩,⟨(R u113 Z2515 113),(R Z6900 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3181 u64 64),(R Z7834 u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4616,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1879,(R Z6008 u40 40),Z1879,Z1879⟩,⟨(R u84 Z2667 84),(R Z7169 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 (R u90 Z1281 90) 93),(R (R (R Z5424 u22 22) u23 23) u87 87),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6406,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7475 u40 40),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨(R u90 Z1442 90),(R (R Z5568 u23 23) u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2310 45),Z6692,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2991 90),(R Z7737 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4392 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1742,Z5780,Z1742,Z1742⟩,⟨(R u49 Z2532 49),(R (R Z7008 u64 64) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3302⟩,⟨⟨(R Z988 u87 87),Z4724,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1930 109),Z6076,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2700 49),(R Z7305 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1349 90),(R Z5476 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2222 43),(R Z6446 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2880,(R Z7554 u40 40),Z2880,Z2880⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R Z4065 u23 23) u87 87),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u93 Z1503 93),Z5666,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6773 u16 16) u40 40),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3052,(R (R Z7775 u64 64) u94 94),Z3052,Z3052⟩⟩,⟨⟨Z616,Z4479,Z616,Z616⟩,⟨Z1780,Z5807,Z1780,Z1780⟩,⟨(R u49 Z2579 49),(R (R Z7062 u16 16) u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3318⟩,⟨⟨(R u84 Z1031 84),(R (R Z4974 u23 23) u87 87),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1979,(R Z6148 u40 40),Z1979,Z1979⟩,⟨Z2746,(R (R Z7347 u16 16) u40 40),Z2746,Z2746⟩,Z3553⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3810,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1382,(R Z5504 u22 22),Z1382,Z1382⟩,⟨(R u107 Z2239 107),(R Z6536 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u49 Z2908 49),(R (R Z7622 u40 40) u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4112,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u63 Z1579 63),Z5684,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u49 Z2490 49),(R (R Z6850 u40 40) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3103,(R Z7803 u40 40),Z3103,Z3103⟩⟩,⟨⟨(R u78 Z819 78),Z4505,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1840,Z5857,Z1840,Z1840⟩,⟨Z2636,(R Z7127 u64 64),Z2636,Z2636⟩,Z3351⟩,⟨⟨(R u93 Z1077 93),Z5019,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2023,(R Z6248 u16 16),Z2023,Z2023⟩,⟨Z2774,(R Z7378 u16 16),Z2774,Z2774⟩,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1125,Z5025,Z1125,Z1125⟩,⟨Z2034,(R (R Z6272 u16 16) u40 40),Z2034,Z2034⟩,⟨Z2780,(R (R Z7385 u16 16) u40 40),Z2780,Z2780⟩⟩,⟨⟨(R u84 Z177 84),Z3818,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1388,(R (R Z5525 u23 23) u87 87),Z1388,Z1388⟩,⟨(R u43 Z2244 43),Z6560,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2930 113),(R Z7637 u40 40),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R Z4316 u22 22) u23 23) u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1625,Z5690,Z1625,Z1625⟩,⟨(R u49 Z2499 49),(R Z6868 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z7814 u64 64),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4556,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1858 u40 40),Z5956,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z2650 u20 20),(R (R Z7144 u64 64) u94 94),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),Z5045,(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2087,(R Z6348 u64 64),Z2087,Z2087⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7433 u64 64),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R Z244 u77 77),Z3849,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1413,(R (R Z5554 u23 23) u87 87),Z1413,Z1413⟩,⟨(R u107 Z2276 107),(R Z6630 u40 40),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2978,(R Z7676 u40 40),Z2978,Z2978⟩⟩,⟨⟨(R u107 Z542 107),(R Z4359 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1671,Z5763,Z1671,Z1671⟩,⟨(R u113 Z2521 113),(R Z6945 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3195,(R (R Z7841 u40 40) u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u90 Z927 90),Z4668,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1886,Z6032,Z1886,Z1886⟩,⟨(R u84 Z2672 84),(R Z7261 u94 94),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1290 90),(R (R (R Z5429 u22 22) u23 23) u87 87),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2176,Z6422,Z2176,Z2176⟩,⟨Z2869,(R Z7485 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3878,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u84 Z1447 84),(R (R Z5574 u23 23) u87 87),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2322 109),(R Z6708 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3009 43),Z7746,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z593,(R (R Z4403 u23 23) u87 87),Z593,Z593⟩,⟨Z1754,Z5790,Z1754,Z1754⟩,⟨(R u113 Z2553 113),(R Z7023 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3307⟩,⟨⟨(R u84 Z1020 84),(R Z4960 u22 22),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1960,Z6096,Z1960,Z1960⟩,⟨(R u113 Z2718 113),(R Z7328 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5488 u22 22),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2227 107),Z6464,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2885,(R Z7572 u40 40),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z414 1),Z4084,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u93 (R Z1515 u77 77) 93) u94 94),Z5672,(R (R u93 (R Z1515 u77 77) 93) u94 94),(R (R u93 (R Z1515 u77 77) 93) u94 94)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R Z6778 u16 16) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,⟨(R Z3075 u64 64),(R (R Z7783 u40 40) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u94 94),Z4485,(R (R u78 (R Z718 u77 77) 78) u94 94),(R (R u78 (R Z718 u77 77) 78) u94 94)⟩,⟨(R u43 Z1792 43),Z5828,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2602 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3323⟩,⟨⟨(R u84 Z1036 84),Z4994,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1990 u110 110),Z6182,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2757 u22 22),(R Z7358 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1133,Z5030,Z1133,Z1133⟩,⟨Z2043,(R (R Z6292 u16 16) u64 64),Z2043,Z2043⟩,⟨Z2784,(R Z7390 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R u84 Z187 84),Z3825,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1392,(R (R Z5529 u23 23) u87 87),Z1392,Z1392⟩,⟨(R u43 Z2248 43),(R (R Z6580 u40 40) u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2946,(R (R Z7654 u40 40) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u90 Z499 90),(R Z4324 u22 22),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1636,Z5695,Z1636,Z1636⟩,⟨(R u113 Z2508 113),(R Z6872 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7820 u40 40),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4570,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1864,Z5978,Z1864,Z1864⟩,⟨(R Z2654 u20 20),(R Z7158 u40 40),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3395⟩⟩,⟨⟨⟨Z35,Z3674,Z35,Z35⟩,⟨(R u84 Z1245 84),Z5051,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2098 u72 72),(R Z6368 u94 94),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7457 u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3860,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1432,(R (R Z5559 u23 23) u87 87),Z1432,Z1432⟩,⟨(R u45 Z2299 45),(R Z6660 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2984,(R Z7686 u64 64),Z2984,Z2984⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4375 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1677 u94 94),Z5768,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2525 49),(R Z6973 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3210 u94 94) u110 110),(R Z7848 u64 64),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z4684,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1890,Z6048,Z1890,Z1890⟩,⟨Z2681,(R Z7277 u64 64),Z2681,Z2681⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1336 90),(R Z5448 u22 22),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2202 u110 110),Z6430,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2873,(R Z7506 u40 40),Z2873,Z2873⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3883,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u90 Z1451 90),(R (R Z5579 u23 23) u87 87),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2330 45),(R Z6732 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7755 u40 40),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z604,(R (R Z4412 u23 23) u87 87),Z604,Z604⟩,⟨Z1769,Z5796,Z1769,Z1769⟩,⟨(R u113 Z2557 113),(R Z7033 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3311 u127 127)⟩,⟨⟨(R u84 Z1024 84),(R Z4964 u22 22),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1966 u40 40),Z6112,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2726 113),(R Z7336 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1362,(R Z5495 u22 22),Z1362,Z1362⟩,⟨(R u107 Z2232 107),(R Z6472 u40 40),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2890,(R (R Z7604 u64 64) u94 94),Z2890,Z2890⟩⟩,⟨⟨(R Z455 u77 77),Z4090,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),Z5676,(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨Z2480,(R Z6812 u40 40),Z2480,Z2480⟩,⟨Z3089,(R Z7791 u94 94),Z3089,Z3089⟩⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z4490,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨(R u107 Z1815 107),Z5833,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),(R Z7094 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3327⟩,⟨⟨(R u84 Z1040 84),Z4998,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1995 u110 110),(R Z6212 u40 40),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2763,(R (R Z7362 u16 16) u94 94),Z2763,Z2763⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1142 u94 94),Z5034,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2048,Z6310,Z2048,Z2048⟩,⟨(R u63 Z2789 63),(R (R Z7394 u16 16) u64 64),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3829,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1399,(R (R Z5544 u23 23) u87 87),Z1399,Z1399⟩,⟨(R u43 Z2252 43),(R Z6592 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2958,Z7663,Z2958,Z2958⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4348 u22 22),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1657,Z5700,Z1657,Z1657⟩,⟨(R u113 Z2512 113),(R Z6883 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3178,(R Z7829 u64 64),Z3178,Z3178⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z4592,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1874,Z6000,Z1874,Z1874⟩,⟨(R u84 Z2663 84),(R (R Z7162 u40 40) u64 64),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3682,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R (R Z5421 u22 22) u23 23) u87 87),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨Z2102,(R Z6398 u64 64),Z2102,Z2102⟩,⟨Z2847,(R Z7468 u40 40),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z291 78),Z3864,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1439 u20 20) u26 26),(R (R Z5564 u23 23) u87 87),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u45 Z2307 45),Z6680,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u90 Z2988 90),(R (R Z7722 u40 40) u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z579,(R (R Z4386 u23 23) u87 87),Z579,Z579⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5775,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7000 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩,⟨⟨(R u84 Z971 84),Z4702,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u109 Z1918 109),(R Z6068 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),(R Z7295 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3488⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u90 Z1343 90),(R Z5452 u22 22),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2212 43),Z6440,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2877,(R (R Z7538 u64 64) u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u8 Z365 8),(R Z4061 u22 22),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1455 90),Z5663,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2335 45),(R Z6758 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3041 107),(R Z7767 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z613,Z4474,Z613,Z613⟩,⟨Z1775,Z5803,Z1775,Z1775⟩,⟨(R u49 Z2576 49),(R Z7056 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u84 Z1028 84),(R (R Z4971 u23 23) u87 87),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1973,Z6132,Z1973,Z1973⟩,⟨Z2737,(R Z7341 u16 16),Z2737,Z2737⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z3797,Z141,Z141⟩,⟨Z1374,(R Z5500 u22 22),Z1374,Z1374⟩,⟨(R u107 Z2236 107),(R Z6490 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u49 Z2895 49),(R Z7618 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4095,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5681,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R Z2484 u110 110),(R Z6828 u64 64),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3100,(R (R Z7796 u64 64) u94 94),Z3100,Z3100⟩⟩,⟨⟨(R (R (R u15 Z749 15) u16 16) u47 47),Z4495,(R (R (R u15 Z749 15) u16 16) u47 47),(R (R (R u15 Z749 15) u16 16) u47 47)⟩,⟨(R u107 Z1828 107),Z5850,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,(R Z7112 u40 40),Z2626,Z2626⟩,Z3337⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z5014,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R (R Z2020 u40 40) u47 47),(R Z6236 u16 16),(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨Z2771,(R (R Z7371 u16 16) u40 40),Z2771,Z2771⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1146 u94 94),Z5040,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2080,Z6332,Z2080,Z2080⟩,⟨(R Z2810 u23 23),(R Z7417 u40 40),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z227 65),Z3842,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1408,(R (R Z5548 u23 23) u87 87),Z1408,Z1408⟩,⟨(R u107 Z2272 107),(R Z6606 u40 40),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2971 u26 26),(R Z7672 u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4354 u22 22),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1661,Z5756,Z1661,Z1661⟩,⟨(R u113 Z2516 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3182 u64 64),(R (R Z7836 u40 40) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z922 84),Z4628,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1880,Z6016,Z1880,Z1880⟩,⟨Z2668,(R Z7171 u64 64),Z2668,Z2668⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1283 90),(R (R (R Z5425 u22 22) u23 23) u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6410,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7476 u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3874,(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨(R u90 Z1443 90),(R (R Z5569 u23 23) u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2311 45),Z6696,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u90 Z2992 90),(R (R Z7740 u64 64) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z589,(R (R Z4394 u23 23) u87 87),Z589,Z589⟩,⟨Z1744,Z5781,Z1744,Z1744⟩,⟨(R u113 Z2549 113),(R Z7010 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3303⟩,⟨⟨(R u84 Z1016 84),(R (R (R Z4952 u22 22) u23 23) u87 87),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u109 Z1931 109),(R Z6078 u40 40),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3761,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1353 90),(R Z5477 u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2223 43),(R Z6448 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2881,(R (R Z7556 u40 40) u64 64),Z2881,Z2881⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R (R Z4066 u23 23) u87 87),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u93 Z1505 93),Z5667,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨Z2435,(R Z6774 u16 16),Z2435,Z2435⟩,⟨Z3061,(R (R Z7776 u40 40) u94 94),Z3061,Z3061⟩⟩,⟨⟨Z617,Z4480,Z617,Z617⟩,⟨Z1781,Z5808,Z1781,Z1781⟩,⟨(R u49 Z2587 49),(R Z7063 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3319⟩,⟨⟨(R u84 Z1032 84),(R (R Z4975 u23 23) u87 87),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1981,Z6152,Z1981,Z1981⟩,⟨Z2748,(R (R Z7352 u16 16) u64 64),Z2748,Z2748⟩,Z3555⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3811,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1383,(R Z5506 u22 22),Z1383,Z1383⟩,⟨(R u107 Z2240 107),Z6538,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u49 Z2911 49),(R Z7626 u64 64),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u78 Z486 78),Z4116,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u63 (R u15 Z1582 15) 63),Z5685,(R u63 (R u15 Z1582 15) 63),(R u63 (R u15 Z1582 15) 63)⟩,⟨(R u49 Z2491 49),(R Z6852 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3104,(R Z7804 u40 40),Z3104,Z3104⟩⟩,⟨⟨Z822,Z4506,Z822,Z822⟩,⟨Z1841,Z5858,Z1841,Z1841⟩,⟨Z2639,(R Z7131 u40 40),Z2639,Z2639⟩,Z3357⟩,⟨⟨(R u93 Z1088 93),Z5021,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2025,(R Z6256 u16 16),Z2025,Z2025⟩,⟨Z2775,(R Z7379 u16 16),Z2775,Z2775⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1127,Z5026,Z1127,Z1127⟩,⟨Z2035,(R Z6276 u16 16),Z2035,Z2035⟩,⟨Z2781,(R (R Z7386 u16 16) u40 40),Z2781,Z2781⟩⟩,⟨⟨(R u84 Z181 84),Z3820,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1389,(R (R Z5526 u23 23) u87 87),Z1389,Z1389⟩,⟨(R u43 Z2245 43),(R Z6566 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2934 113),Z7644,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4321 u22 22),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1626,Z5691,Z1626,Z1626⟩,⟨(R u49 Z2505 49),(R Z6869 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3137 109),(R Z7816 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4560,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1859 u40 40),Z5960,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R Z2651 u20 20),(R Z7151 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3658,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1238 84),Z5047,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2089,Z6350,Z2089,Z2089⟩,⟨(R Z2836 u87 87),Z7445,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1419,(R (R Z5555 u23 23) u87 87),Z1419,Z1419⟩,⟨(R u107 Z2277 107),Z6640,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2979 90),(R (R Z7677 u40 40) u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4362 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1672 u94 94),Z5764,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2522,(R Z6953 u40 40),Z2522,Z2522⟩,⟨(R (R Z3207 u94 94) u110 110),Z7843,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨Z936,Z4674,Z936,Z936⟩,⟨Z1887,Z6036,Z1887,Z1887⟩,⟨(R u84 Z2673 84),(R (R Z7264 u64 64) u94 94),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1293 93),(R Z5445 u22 22),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2177,Z6424,Z2177,Z2177⟩,⟨Z2870,(R Z7487 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3880,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u84 Z1448 84),(R (R Z5575 u23 23) u87 87),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2323 109),(R Z6722 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7747 u64 64),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z596,(R (R Z4404 u23 23) u87 87),Z596,Z596⟩,⟨Z1755,Z5791,Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R Z7024 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3308⟩,⟨⟨(R u84 Z1021 84),(R Z4961 u22 22),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1962,(R Z6098 u64 64),Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5489 u22 22),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2228 107),Z6466,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2886,(R Z7577 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z420 1),Z4085,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R u93 (R Z1516 u77 77) 93) u94 94),Z5673,(R (R u93 (R Z1516 u77 77) 93) u94 94),(R (R u93 (R Z1516 u77 77) 93) u94 94)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R Z6787 u40 40),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,⟨(R Z3077 u64 64),(R (R (R Z7786 u40 40) u64 64) u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),Z4487,(R (R u78 (R Z719 u77 77) 78) u110 110),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,⟨(R u43 Z1793 43),Z5829,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2603 113),(R Z7076 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3324⟩,⟨⟨(R u84 Z1037 84),Z4995,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1991 u110 110),Z6184,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R Z2759 u22 22),(R Z7359 u16 16),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1134,Z5031,Z1134,Z1134⟩,⟨Z2044,Z6298,Z2044,Z2044⟩,⟨Z2785,(R (R Z7391 u16 16) u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z189 u72 72),Z3826,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1393,(R (R Z5530 u23 23) u87 87),Z1393,Z1393⟩,⟨(R u43 Z2249 43),(R Z6584 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2947,(R Z7656 u94 94),Z2947,Z2947⟩⟩,⟨⟨Z500,(R Z4340 u22 22),Z500,Z500⟩,⟨(R (R Z1648 u16 16) u64 64),Z5696,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z6873 u40 40) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7822 u40 40) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4572,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1867,Z5980,Z1867,Z1867⟩,⟨Z2659,(R Z7159 u40 40),Z2659,Z2659⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5052,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R Z2099 u72 72),Z6372,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2840,(R (R Z7460 u64 64) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z281 78),Z3861,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1434 u20 20) u26 26),(R (R Z5560 u23 23) u87 87),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u45 Z2300 45),(R Z6664 u40 40),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2985 90),(R Z7687 u64 64),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4376 u23 23) u87 87),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5771,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6976 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7850 u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4686,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u45 Z1892 45),Z6050,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),(R Z7279 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1337 90),(R Z5449 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2203 u110 110),Z6432,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2874,(R Z7511 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u8 Z354 8),Z3884,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1452 90),(R (R Z5581 u23 23) u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2331 45),(R Z6739 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3028 107),(R (R Z7758 u40 40) u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z608,(R (R Z4414 u23 23) u87 87),Z608,Z608⟩,⟨Z1770,Z5799,Z1770,Z1770⟩,⟨(R u113 Z2558 113),(R Z7035 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3312 u127 127)⟩,⟨⟨(R u84 Z1025 84),(R (R Z4967 u23 23) u87 87),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1967 u40 40),Z6116,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2731,(R (R Z7337 u16 16) u40 40),Z2731,Z2731⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1365,(R Z5496 u22 22),Z1365,Z1365⟩,⟨(R u107 Z2233 107),Z6480,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2891,(R Z7606 u40 40),Z2891,Z2891⟩⟩,⟨⟨Z459,Z4092,Z459,Z459⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),Z5677,(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨Z2481,(R Z6817 u64 64),Z2481,Z2481⟩,⟨Z3096,(R Z7792 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z4491,(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨(R u107 Z1818 107),Z5840,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),(R Z7101 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3328⟩,⟨⟨(R u84 Z1041 84),Z4999,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1996,Z6216,Z1996,Z1996⟩,⟨Z2764,(R (R (R Z7364 u16 16) u40 40) u94 94),Z2764,Z2764⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1143 u94 94),Z5036,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2076,Z6312,Z2076,Z2076⟩,⟨Z2790,(R Z7395 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z206 1),Z3830,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1403,(R (R Z5545 u23 23) u87 87),Z1403,Z1403⟩,⟨(R u107 Z2269 107),(R (R Z6597 u64 64) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2960,Z7664,Z2960,Z2960⟩⟩,⟨⟨(R u90 Z505 90),(R Z4350 u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1658,Z5703,Z1658,Z1658⟩,⟨(R u113 Z2513 113),(R Z6892 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3179 u64 64),(R Z7831 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4595,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1875,(R Z6005 u40 40),Z1875,Z1875⟩,⟨(R u84 Z2664 84),Z7165,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3683,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1278 u26 26),(R (R (R Z5422 u22 22) u23 23) u87 87),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6402,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2853,(R Z7473 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z293 78),Z3866,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u90 Z1440 90),(R (R Z5566 u23 23) u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2308 45),Z6684,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2989,(R Z7733 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4388 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5776,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7003 u40 40) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u63 (R Z3237 u47 47) 63)⟩,⟨⟨(R u84 Z972 84),Z4716,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u109 Z1924 109),Z6070,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2692 49),(R (R Z7301 u16 16) u40 40),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1347 90),(R Z5467 u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2213 43),Z6442,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2878,(R Z7546 u40 40),Z2878,Z2878⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4063 u22 22),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u84 Z1457 84),Z5664,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2337 45),(R Z6764 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3045 107),(R (R Z7770 u40 40) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z614,Z4476,Z614,Z614⟩,⟨Z1778,Z5804,Z1778,Z1778⟩,⟨(R u49 Z2577 49),(R (R Z7059 u16 16) u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3316⟩,⟨⟨(R u84 Z1029 84),(R (R Z4972 u23 23) u87 87),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1975,(R Z6136 u94 94),Z1975,Z1975⟩,⟨Z2742,(R (R Z7342 u16 16) u64 64),Z2742,Z2742⟩,Z3547⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3799,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1377,(R Z5501 u22 22),Z1377,Z1377⟩,⟨(R u107 Z2237 107),(R Z6492 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u49 Z2898 49),(R Z7619 u40 40),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z481 u14 14),Z4100,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1572,Z5682,Z1572,Z1572⟩,⟨(R Z2485 u110 110),(R Z6833 u40 40),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3101,(R Z7797 u40 40),Z3101,Z3101⟩⟩,⟨⟨(R u78 Z815 78),Z4498,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u107 Z1830 107),Z5853,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2628,(R Z7117 u64 64),Z2628,Z2628⟩,Z3339⟩,⟨⟨(R (R Z1067 u22 22) u29 29),Z5015,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R (R Z2021 u40 40) u47 47),(R Z6242 u16 16),(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨Z2772,(R (R Z7376 u16 16) u64 64),Z2772,Z2772⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3652,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1147 u94 94),Z5042,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2081,Z6336,Z2081,Z2081⟩,⟨Z2816,(R Z7422 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z232 65),Z3843,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1409,(R (R Z5549 u23 23) u87 87),Z1409,Z1409⟩,⟨(R u107 Z2273 107),Z6620,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2972 u26 26),(R Z7673 u40 40),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),(R Z4356 u22 22),(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨Z1668,Z5757,Z1668,Z1668⟩,⟨(R u113 Z2517 113),(R (R Z6926 u16 16) u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3184 u64 64),(R Z7837 u40 40),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4630,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1882,Z6020,Z1882,Z1882⟩,⟨(R u84 Z2669 84),(R Z7172 u64 64),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1284 90),(R (R (R Z5426 u22 22) u23 23) u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6414 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7477 u40 40),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3875,(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨(R u84 Z1444 84),(R (R Z5570 u23 23) u87 87),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6698 u64 64),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z2993,(R Z7742 u40 40),Z2993,Z2993⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4396 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1746,Z5783,Z1746,Z1746⟩,⟨(R u113 Z2550 113),(R Z7016 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3304⟩,⟨⟨(R u84 Z1017 84),(R Z4954 u22 22),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1939,(R Z6080 u40 40),Z1939,Z1939⟩,⟨(R u113 Z2712 113),(R (R Z7314 u16 16) u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5479 u22 22),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2224 43),Z6452,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2882,(R Z7560 u64 64),Z2882,Z2882⟩⟩,⟨⟨Z406,(R (R Z4068 u23 23) u87 87),Z406,Z406⟩,⟨(R u93 Z1507 93),Z5668,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R Z6775 u16 16),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,⟨Z3067,(R Z7778 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),Z4481,(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨Z1782,Z5809,Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R Z7064 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3320⟩,⟨⟨(R u84 Z1033 84),(R (R Z4976 u23 23) u87 87),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1982,Z6160,Z1982,Z1982⟩,⟨Z2751,(R (R Z7353 u16 16) u94 94),Z2751,Z2751⟩,Z3557⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3813,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1384,(R (R Z5522 u23 23) u87 87),Z1384,Z1384⟩,⟨(R u107 Z2241 107),Z6540,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2921 113),(R Z7629 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u90 Z488 90),(R (R (R Z4313 u22 22) u23 23) u87 87),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u63 (R u15 Z1591 15) 63),Z5687,(R u63 (R u15 Z1591 15) 63),(R u63 (R u15 Z1591 15) 63)⟩,⟨(R u49 Z2492 49),(R (R Z6855 u64 64) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3105,(R Z7805 u40 40),Z3105,Z3105⟩⟩,⟨⟨(R (R Z828 u72 72) u79 79),Z4507,(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨Z1847,Z5860,Z1847,Z1847⟩,⟨Z2640,(R Z7136 u64 64),Z2640,Z2640⟩,Z3372⟩,⟨⟨(R Z1091 u87 87),Z5022,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2026,(R (R Z6260 u16 16) u94 94),Z2026,Z2026⟩,⟨Z2776,(R (R Z7382 u16 16) u64 64),Z2776,Z2776⟩,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34218 ok34218)
