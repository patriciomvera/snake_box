import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s38902 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 57349) (lf 57349)) (node (lf 10671579283) (lf 1134986279256293392) (lf 10671579283) (lf 10671579283)) (node (lf 117111478853765) (lf 9372080988917983051816) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 76974940848136) (lf 7315726437) (lf 7315726437))) (node (node (lf 79791760533807327459983364) (lf 3424599) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412490009117514285188) (lf 1144008873553674264) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947140) (lf 116561655005256) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726093) (lf 1098955282677628940) (lf 15906726093) (lf 15906726093))) (node (node (lf 918828891648401540) (lf 878307490117713936) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040583339) (lf 954862082686615580) (lf 16040583339) (lf 16040583339)) (node (lf 729159) (lf 1004384089891045384) (lf 729159) (lf 729159)) (node (lf 1135041812513849524) (lf 127555698163816) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 29139004465157) (lf 1008913530995081268) (lf 29139004465157) (lf 29139004465157)) (node (lf 105565532782744) (lf 9297969747952281223198) (lf 105565532782744) (lf 105565532782744)) (node (lf 2056403) (lf 1004407181514620964) (lf 2056403) (lf 2056403)) (node (lf 2072801) (lf 1507376) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (node (lf 10551960982613777399822) (lf 9371756716550672252944) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893165191) (lf 1008916279237279816) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 90169080578056) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187435657) (lf 3309923) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112241161) (lf 9297996766251510611992) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806735) (lf 139653010145376) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438291535) (lf 855785093800116238) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671480971) (lf 286748) (lf 10671480971) (lf 10671480971)) (node (lf 1369129474381381648) (lf 927843783054671900) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1777815) (lf 87970326142988) (lf 1777815) (lf 1777815)) (node (lf 2056315) (lf 134151156957264) (lf 2056315) (lf 2056315))) (node (node (lf 954862087049461892) (lf 14227767363) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126002723126591642) (lf 7527136360068471586846) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389369885) (lf 1004410480452206634) (lf 8389369885) (lf 8389369885)) (node (lf 3227913) (lf 11946033202) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 106113677910161) (lf 7527172381168909221904) (lf 106113677910161) (lf 106113677910161)) (node (lf 128107668906181) (lf 8264979113515059462196) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 1044936277747367944) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962468516) (lf 9298167903037351002136) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535523123217) (lf 7600959383852160712768) (lf 44535523123217) (lf 44535523123217)) (node (lf 1958121) (lf 101165002260500) (lf 1958121) (lf 1958121))) (node (node (lf 44533509398537) (lf 10603749406) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089973376418857106) (lf 954875276826345500) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510288969) (lf 122605076348942) (lf 6510288969) (lf 6510288969)) (node (lf 16846250171) (lf 1098979475154960420) (lf 16846250171) (lf 16846250171))) (node (node (lf 1261021641035644936) (lf 954868685058244672) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12819325087) (lf 7822230227550390878248) (lf 12819325087) (lf 12819325087)) (node (lf 1826975) (lf 14161428530) (lf 1826975) (lf 1826975)) (node (lf 3277077) (lf 12751339582) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3440973) (lf 13355786375) (lf 13355786375)) (node (lf 1368227) (lf 6198817661073102192664) (lf 1368227) (lf 1368227)) (node (lf 99740291179273090748661770) (lf 9372080995515052818484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960491) (lf 639588118269378572) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887797105876965343236) (lf 3506557) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15771984011) (lf 11274616860) (lf 15771984011) (lf 15771984011)) (node (lf 1744981) (lf 9372081002112122585152) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 90170691551268) (lf 8389566565) (lf 8389566565))) (node (node (lf 3422724115) (lf 1144021519011135528) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025317) (lf 7084306415907579953182) (lf 134702591025317) (lf 134702591025317)) (node (lf 680011) (lf 14966587440) (lf 680011) (lf 680011)) (node (lf 14093884496544365527102) (lf 1044936279760633894) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 119307817394313) (lf 1135030264486920288) (lf 119307817394313) (lf 119307817394313)) (node (lf 565315) (lf 7379562412976084877352) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1826896) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 134156257230956) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 1106053) (lf 1106053)) (node (lf 12550627467) (lf 7084261372214724771856) (lf 12550627467) (lf 12550627467)) (node (lf 8412670172896167502018) (lf 12886310976) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 81372987424776) (lf 7852630117) (lf 7852630117))) (node (node (lf 84122371432583) (lf 3539291) (lf 84122371432583) (lf 84122371432583)) (node (lf 10847144904496058220550) (lf 7822230218754297856024) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886871749) (lf 116561923440716) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980484325) (lf 10738581518) (lf 16980484325) (lf 16980484325))) (node (node (lf 43432789811215) (lf 1144021517400522768) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040386703) (lf 12482723868) (lf 16040386703) (lf 16040386703)) (node (lf 974931) (lf 1004396184519131144) (lf 974931) (lf 974931)) (node (lf 974963) (lf 1310800) (lf 974963) (lf 974963))) (node (node (lf 83418980840616371454885892) (lf 12483584058) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 67623924949035) (lf 109961766567966) (lf 67623924949035) (lf 67623924949035)) (node (lf 2056347) (lf 1004396186532397094) (lf 2056347) (lf 2056347)) (node (lf 139654889996480) (lf 12751192112) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 872488965) (lf 3506491) (lf 872488965) (lf 872488965)) (node (lf 105014166282395) (lf 112159850332176) (lf 105014166282395) (lf 105014166282395)) (node (lf 57729796874309) (lf 102266661453876) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 828753600028393480) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379382255801213173892) (lf 3309929) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128457) (lf 7600923333064909127704) (lf 57727649128457) (lf 57727649128457)) (node (lf 100948774286038799349235726) (lf 9371810782835944980538) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1648386740300070990) (lf 129751902421006) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 13892837519) (lf 102265520603164) (lf 13892837519) (lf 13892837519)) (node (lf 11289668610479358230546) (lf 1144016568389681180) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1827015) (lf 1004393985764278284) (lf 1827015) (lf 1827015)) (node (lf 8389615675) (lf 747687703466000420) (lf 8389615675) (lf 8389615675))) (node (node (lf 2080579607) (lf 15033172035) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956091) (lf 9298023791147809767454) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832804045) (lf 1099000916034355242) (lf 14832804045) (lf 14832804045)) (node (lf 3195149) (lf 1507408) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454617) (lf 9372080975723843518480) (lf 123708011454617) (lf 123708011454617)) (node (lf 1044953874296258756) (lf 7822284277342989189172) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7047274569) (lf 9127460872) (lf 7047274569) (lf 7047274569))) (node (node (lf 10403045515) (lf 3424633) (lf 10403045515) (lf 10403045515)) (node (lf 1044936279962452104) (lf 810734797835190300) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 53331750395921) (lf 9371846814931498893376) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896691) (lf 12349243412) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 864777994370547742) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412501) (lf 954876376337989660) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973286937) (lf 122605076611086) (lf 5973286937) (lf 5973286937)) (node (lf 14020088513050675347548) (lf 127554355527716) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1261056275853246472) (lf 918844288233209928) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1144019871287689374) (lf 112161460944936) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1585320401457348696) (lf 12348710992) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375385) (lf 134153170223166) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 11208417415) (lf 11208417415)) (node (lf 10773132748219717271556) (lf 6862900447727854010392) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893197963) (lf 113262180548666) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 1098966279404814348) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743115) (lf 3408255) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125901) (lf 918826688060915740) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632852) (lf 9372081006510169096264) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 1044926383753330726) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013707411) (lf 112163273670732) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319140) (lf 9371702681051725103134) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 614427) (lf 116011631378500) (lf 614427) (lf 614427)) (node (lf 17114816703) (lf 129753513033766) (lf 17114816703) (lf 17114816703))) (node (node (lf 7969714099905612644488) (lf 83572547584016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630403) (lf 9298023796645367906344) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 15839518828) (lf 1876131) (lf 1876131)) (lf 3490079)))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1597573) (lf 1597573)) (node (lf 1279072873654468628) (lf 7822176171160722800656) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8412670172895966150788) (lf 14228488276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 10738532360) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370119) (lf 3440993) (lf 110511187370119) (lf 110511187370119)) (node (lf 15503515783) (lf 109961363914776) (lf 15503515783) (lf 15503515783)) (node (lf 130305886822541) (lf 116562057658446) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484269) (lf 90169483231246) (lf 16980484269) (lf 16980484269))) (node (node (lf 87420906365067) (lf 878307490654584856) (lf 87420906365067) (lf 87420906365067)) (node (lf 130853293572238) (lf 13825064988) (lf 130853293572238) (lf 130853293572238)) (node (lf 974919) (lf 14966390792) (lf 974919) (lf 974919)) (node (lf 17114783987) (lf 16375873652) (lf 17114783987) (lf 17114783987))) (node (node (lf 99516071190661) (lf 12886237248) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911211163) (lf 138549069316126) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 14161330214) (lf 6510321741) (lf 6510321741)) (node (lf 3285391) (lf 15838576688) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3277119) (lf 1409392645) (lf 1409392645)) (node (lf 8191075032088930599054) (lf 138548129792016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877828) (lf 113261777895476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927751) (lf 93467615510536) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379454317793767399556) (lf 3244397) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716168335497) (lf 9371810764144247308312) (lf 101716168335497) (lf 101716168335497)) (node (lf 999912930287337614) (lf 9298077849736501100602) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 747685509006147604) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175854093) (lf 116559171977244) (lf 26939175854093) (lf 26939175854093)) (node (lf 102816485367955) (lf 954868679756480540) (lf 102816485367955) (lf 102816485367955)) (node (lf 1630359) (lf 14966423564) (lf 1630359) (lf 1630359)) (node (lf 17114833147) (lf 90165322580004) (lf 17114833147) (lf 17114833147))) (node (node (lf 10256524826167014998022) (lf 16912449603) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1432213955031851066) (lf 9298086841542593069086) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1826911) (lf 1728560) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 16376070260) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7231862348606289805445) (lf 3375433) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1008911880453079184) (lf 837753097467166744) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1044953874296258696) (lf 9298077846437966217268) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257833) (lf 134149546344456) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624500363) (lf 3539321) (lf 13624500363) (lf 13624500363)) (node (lf 1342130965958639626) (lf 900806791724777500) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 12396644407632368042000) (lf 7822347334334842257472) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577880243) (lf 107762072190996) (lf 16577880243) (lf 16577880243))) (node (node (lf 720655664502898824) (lf 1135014319085289502) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1387172460461588500) (lf 1008922871206674460) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14564368537) (lf 14161182740) (lf 14564368537) (lf 14564368537)) (node (lf 14020088513050675347548) (lf 1044925280483409956) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101715631349911) (lf 954875282128011340) (lf 101715631349911) (lf 101715631349911)) (node (lf 175926223028272) (lf 138549740404776) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101272225) (lf 130856045183086) (lf 15101272225) (lf 15101272225)) (node (lf 3490073) (lf 130855037943876) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40133315338247) (lf 3342673) (lf 40133315338247) (lf 40133315338247)) (node (lf 10773348927598900822020) (lf 9371657641756916432920) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551710789) (lf 139650460008506) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 12349177868) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787525) (lf 3539327) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 1144006672784883740) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 9371900865823608832078) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576181) (lf 1310768) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220629) (lf 12080021539) (lf 1220629) (lf 1220629)) (node (lf 1098979476296204436) (lf 1008900885134966814) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1810643) (lf 130856850292846) (lf 1810643) (lf 1810643)) (node (lf 140204578889919) (lf 11408900138) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 7969822190145161560200) (lf 711647907975233552) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97926681115943860034904130) (lf 9371846801737359360040) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 16376389748) (lf 1892515) (lf 1892515)) (lf 3227941)))) (node (node (node (node (lf 1597575) (lf 3195187) (lf 1597575) (lf 1597575)) (node (lf 1302559) (lf 98965710602256) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 900822191598796858) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 1098966279136378888) (lf 15638241477) (lf 15638241477))) (node (node (lf 110510650499205) (lf 3539297) (lf 110510650499205) (lf 110510650499205)) (node (lf 22542605918217) (lf 123155503644696) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472097464460) (lf 123159530176596) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127393965) (lf 9529851918) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113809185431687) (lf 1144021517937393688) (lf 113809185431687) (lf 113809185431687)) (node (lf 1369129474381381648) (lf 17046683676) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1777875) (lf 1062972116733624328) (lf 1777875) (lf 1777875)) (node (lf 206716105818216) (lf 107762877595716) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 810731505810817156) (lf 13691805772) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855786745484361882) (lf 8264979101420431556638) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389369941) (lf 1044957720237375526) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 134148203872304) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 4630683653) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 9371783738148436525072) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485861384) (lf 139650057355316) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 1044909887320358920) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033271307) (lf 3211631) (lf 5033271307) (lf 5033271307)) (node (lf 128105521160357) (lf 9371846792941266337816) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535523156041) (lf 9371900854828492554298) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718439) (lf 1098966279941685268) (lf 17114718439) (lf 17114718439))) (node (node (lf 44533509398543) (lf 139648916504604) (lf 44533509398543) (lf 44533509398543)) (node (lf 837768498751226002) (lf 927851479636181020) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6510288981) (lf 1099000914021089292) (lf 6510288981) (lf 6510288981)) (node (lf 17114816755) (lf 12349374500) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671546515) (lf 17046683715) (lf 10671546515) (lf 10671546515)) (node (lf 106115691405471) (lf 9371954882630858309662) (lf 106115691405471) (lf 106115691405471)) (node (lf 778271) (lf 14160625712) (lf 778271) (lf 778271)) (node (lf 3522833) (lf 1062953978012991550) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617368583) (lf 3490121) (lf 2617368583) (lf 2617368583)) (node (lf 319523) (lf 927825091356753944) (lf 319523) (lf 319523)) (node (lf 7181279307) (lf 8265096207105371308084) (lf 7181279307) (lf 7181279307)) (node (lf 1049465172316979368) (lf 720654015100207116) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42333143932939) (lf 3391869) (lf 42333143932939) (lf 42333143932939)) (node (lf 102815948431499) (lf 1008893184392282140) (lf 102815948431499) (lf 102815948431499)) (node (lf 1745107) (lf 8265096213702441074752) (lf 1745107) (lf 1745107)) (node (lf 8389566579) (lf 765702107344224292) (lf 8389566579) (lf 8389566579))) (node (node (lf 87970662170760) (lf 13087604776) (lf 87970662170760) (lf 87970662170760)) (node (lf 99517816152213) (lf 1144037459110920220) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008925627771322520) (lf 122606553661476) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1139548161054703836) (lf 1044926379994775590) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 119307817394325) (lf 1144026468625399884) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953575585) (lf 7822257249148155150376) (lf 12953575585) (lf 12953575585)) (node (lf 827459) (lf 14161576004) (lf 827459) (lf 827459)) (node (lf 3440925) (lf 16375513168) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133852274697) (lf 3473749) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517145063557) (lf 7822176175558769311768) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535388872717) (lf 116561118134336) (lf 44535388872717) (lf 44535388872717)) (node (lf 1639378441399517284) (lf 104463000387596) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 918813498284261508) (lf 9663963152) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819194023) (lf 837768490630152220) (lf 12819194023) (lf 12819194023)) (node (lf 9003002018649834406036) (lf 9372081013107238862932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664330421) (lf 129753110380592) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15944596496389) (lf 837768497676632116) (lf 15944596496389) (lf 15944596496389)) (node (lf 106115288604825) (lf 7379508364282998194206) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827019) (lf 122606552743972) (lf 1827019) (lf 1827019)) (node (lf 17114833089) (lf 129753781469226) (lf 17114833089) (lf 17114833089))) (node (node (lf 3959660571) (lf 837748699420655632) (lf 3959660571) (lf 3959660571)) (node (lf 117111747322053) (lf 9371873823335123632168) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 1099005867393450088) (lf 1990819) (lf 1990819)) (lf 3211559))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 90117) (lf 90117)) (node (lf 10671579275) (lf 1143993478645252112) (lf 10671579275) (lf 10671579275)) (node (lf 125908377247941) (lf 12081004596) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 720654014831771656) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760605864921497911300) (lf 3359067) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526037914533249156) (lf 98966247473176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344237589254090412032012) (lf 123158724870216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726061) (lf 720657313769357326) (lf 15906726061) (lf 15906726061))) (node (node (lf 1171471) (lf 900827137522073616) (lf 1171471) (lf 1171471)) (node (lf 16040419471) (lf 1008905279020367900) (lf 16040419471) (lf 16040419471)) (node (lf 974937) (lf 122606285029384) (lf 974937) (lf 974937)) (node (lf 1103514964915290292) (lf 134152767930484) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46731190509573) (lf 1135014320561684532) (lf 46731190509573) (lf 46731190509573)) (node (lf 864792845361676440) (lf 9371756724247253647390) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728667) (lf 1044951123033391140) (lf 1728667) (lf 1728667)) (node (lf 2072769) (lf 104465953177648) (lf 2072769) (lf 2072769)))) (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 10551960982613777367054) (lf 102264245534736) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8486430125394151096454) (lf 1144024268058640456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 7010501413119470108680) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261177481) (lf 3342691) (lf 110512261177481) (lf 110512261177481)) (node (lf 26940786647049) (lf 9371783742546483036184) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028197556295) (lf 139654889193596) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648386740300103782) (lf 101164599869454) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 13892706443) (lf 1335324) (lf 13892706443) (lf 13892706443)) (node (lf 1369129474381381648) (lf 954865381221548060) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1728711) (lf 116009215295500) (lf 1728711) (lf 1728711)) (node (lf 8523849851) (lf 747687701318516772) (lf 8523849851) (lf 8523849851))) (node (node (lf 954862087250813060) (lf 14228676692) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9224227823600260169882) (lf 7600923336363444011038) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305045) (lf 122606955659306) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 134152364916786) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 123705863954577) (lf 7822320286348798918672) (lf 123705863954577) (lf 123705863954577)) (node (lf 119310502109321) (lf 9297996781644673400884) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 1098979473275912200) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3252619) (lf 10403029131) (lf 10403029131)) (node (lf 1044928033423917192) (lf 9371954879332323426328) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750412305) (lf 7822320312737077985344) (lf 53331750412305) (lf 53331750412305)) (node (lf 1941737) (lf 9932505108) (lf 1941737) (lf 1941737))) (node (node (lf 10035389073414974177288) (lf 13087522846) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1482805) (lf 1008918473160097820) (lf 1482805) (lf 1482805)) (node (lf 794713) (lf 116010825924622) (lf 794713) (lf 794713)) (node (lf 9372081034555501134010) (lf 104464611000356) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10330573011789929414664) (lf 1008911880586788928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325179) (lf 8264952085320225423400) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 1728696) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 127556100358206) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134610055) (lf 3457357) (lf 10134610055) (lf 10134610055)) (node (lf 1400995) (lf 774706007527112728) (lf 1400995) (lf 1400995)) (node (lf 13893214411) (lf 105565599039546) (lf 13893214411) (lf 13893214411)) (node (lf 16040960235) (lf 87970325856268) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797112474236461066) (lf 3539325) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8633913990596238000266) (lf 837761893560287260) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135043605) (lf 8265069196502723313736) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 11141382182) (lf 8389566549) (lf 8389566549))) (node (node (lf 82814444134824463330082835) (lf 1409059) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025301) (lf 7379454321087469649950) (lf 134702591025301) (lf 134702591025301)) (node (lf 1007699) (lf 1310803) (lf 1007699) (lf 1007699)) (node (lf 14093884494345342271550) (lf 107763280150566) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 119309428072601) (lf 1144037463741677664) (lf 119309428072601) (lf 119309428072601)) (node (lf 581699) (lf 7527136365566029725736) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 15570985064) (lf 1925349) (lf 1925349)) (lf 3408159)))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 1138821) (lf 1138821)) (node (lf 837756402512576650) (lf 9297870661063897497616) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7822338331541218279556) (lf 13423181896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 747685508200841224) (lf 7315693637) (lf 7315693637))) (node (node (lf 92918464454791) (lf 3318163) (lf 92918464454791) (lf 92918464454791)) (node (lf 10847144904496058220550) (lf 9371756720948718764056) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713566560397) (lf 123158993305676) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 855771899660582926) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961376916589078724614) (lf 107212584484888) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040583311) (lf 12885426204) (lf 16040583311) (lf 16040583311)) (node (lf 679959) (lf 122604673695752) (lf 679959) (lf 679959)) (node (lf 1040503) (lf 15570567272) (lf 1040503) (lf 1040503))) (node (node (lf 99516071190675) (lf 12482797626) (lf 99516071190675) (lf 99516071190675)) (node (lf 11585104751532957909018) (lf 112160789856286) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956932425629850) (lf 122606686961702) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162371) (lf 13153894448) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3162431) (lf 1409359877) (lf 1409359877)) (node (lf 88521357582479) (lf 113259361976336) (lf 88521357582479) (lf 88521357582479)) (node (lf 44535120437257) (lf 105565196386356) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 91268592222216) (lf 1892455) (lf 1892455))) (node (node (lf 7379454313395251101828) (lf 3342697) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335525) (lf 7822284261949826400280) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644900102929465358) (lf 8265042167208377647162) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718443) (lf 130851414065166) (lf 17114718443) (lf 17114718443))) (node (node (lf 7600770206283894702214) (lf 105564055535644) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11289920815357093109794) (lf 900825483422728220) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 2023647) (lf 1004396184787566604) (lf 2023647) (lf 2023647)) (node (lf 8523833459) (lf 8560036937906308562980) (lf 8523833459) (lf 8523833459))) (node (node (lf 1677910023) (lf 15033983072) (lf 1677910023) (lf 1677910023)) (node (lf 69823350956063) (lf 9371810767442782191646) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353237) (lf 14161477680) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 15570763880) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 11074183301) (lf 11074183301)) (node (lf 864779649745617040) (lf 756688302966538264) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 972888033719779464) (lf 8265006135112823734324) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7047028777) (lf 127552476479496) (lf 7047028777) (lf 7047028777))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 10603446300) (lf 1400875) (lf 1400875)) (node (lf 53331750363153) (lf 8265060184905422045248) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846332147) (lf 1062950677062189076) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520417992845) (lf 900827138461597726) (lf 88520417992845) (lf 88520417992845)) (node (lf 64324987297813) (lf 1008919572671741980) (lf 64324987297813) (lf 64324987297813)) (node (lf 729113) (lf 1044957718626762766) (lf 729113) (lf 729113)) (node (lf 1711436586065756268) (lf 129753378816036) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 88520954929301) (lf 927851487487967304) (lf 88520954929301) (lf 88520954929301)) (node (lf 1581121) (lf 113260972589096) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 14161477712) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408153) (lf 13153992772) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 13356032135) (lf 13356032135)) (node (lf 10773348927599102173218) (lf 7084261376612771282968) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 15772246155) (lf 116560715481146) (lf 15772246155) (lf 15772246155)) (node (lf 16846282987) (lf 101164465389580) (lf 16846282987) (lf 16846282987))) (node (node (lf 112709673787531) (lf 3441023) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739076749) (lf 927833887449874460) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771141) (lf 8265069198701746569292) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329300565) (lf 101166479573034) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013723795) (lf 139649520787582) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319124) (lf 11544018974) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1007643) (lf 14161281104) (lf 1007643) (lf 1007643)) (node (lf 17114783983) (lf 130853024677926) (lf 17114783983) (lf 17114783983))) (node (node (lf 7969822190145161576596) (lf 7084234350616960499728) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1663171) (lf 9371810772940340330536) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 15973638254) (lf 1925351) (lf 1925351)) (lf 3522847)))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 1138823) (lf 1138823)) (node (lf 1279072873654468620) (lf 11543904272) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1630279) (lf 15033794656) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 855771899257929736) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111943) (lf 3473761) (lf 110512261111943) (lf 110512261111943)) (node (lf 1035920284480454790) (lf 112160387203096) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1062970472097464516) (lf 123159127523406) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906480301) (lf 91268994875406) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731956875) (lf 918841536568459288) (lf 9731956875) (lf 9731956875)) (node (lf 130854635782286) (lf 14227767324) (lf 130854635782286) (lf 130854635782286)) (node (lf 581655) (lf 1004407179635572744) (lf 581655) (lf 581655)) (node (lf 17114783975) (lf 882809991307231294) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108257235077) (lf 12885450816) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001528610987) (lf 139648580960286) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389402717) (lf 14966636582) (lf 8389402717) (lf 8389402717)) (node (lf 3293443) (lf 15972810800) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3309887) (lf 2483134469) (lf 2483134469)) (node (lf 8191210140627843104918) (lf 139647641436176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135164195684672269221896) (lf 116560312827956) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 101164196954120) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 3309933) (lf 1138699) (lf 1138699)) (node (lf 128105521160359) (lf 7822320290746845429784) (lf 128105521160359) (lf 128105521160359)) (node (lf 1071978770998050958) (lf 9298086856935755857978) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1958119) (lf 87970862727188) (lf 1958119) (lf 1958119))) (node (node (lf 44531361898509) (lf 116561319460892) (lf 44531361898509) (lf 44531361898509)) (node (lf 133603213615283) (lf 1008911876090232860) (lf 133603213615283) (lf 133603213615283)) (node (lf 2023575) (lf 1004410478438940684) (lf 2023575) (lf 2023575)) (node (lf 16980599027) (lf 1044925280483147812) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893331) (lf 16913031292) (lf 10268893331) (lf 10268893331)) (node (lf 1432213955031851038) (lf 9298113863140357341214) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 794719) (lf 1826864) (lf 794719) (lf 794719)) (node (lf 3260687) (lf 882809992917844030) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1105927) (lf 3408201) (lf 1105927) (lf 1105927)) (node (lf 8265006124671624741008) (lf 864774695634042904) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1044953874296242312) (lf 9371864822732938641460) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638241481) (lf 8707718961494147710984) (lf 15638241481) (lf 15638241481))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550774955) (lf 918821190502694940) (lf 12550774955) (lf 12550774955)) (node (lf 696403) (lf 8265069192104676802624) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 9932767252) (lf 16846315699) (lf 16846315699))) (node (node (lf 720655664502898824) (lf 1144001175226703902) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101716973740197) (lf 1135023662652096540) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272265) (lf 14966489108) (lf 15101272265) (lf 15101272265)) (node (lf 1711436585663037532) (lf 101166210220070) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 101715094462601) (lf 954875284275494988) (lf 101715094462601) (lf 101715094462601)) (node (lf 21475369008) (lf 139649252048936) (lf 21475369008) (lf 21475369008)) (node (lf 1013431976714764448) (lf 14161526846) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522841) (lf 15570108496) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133852209159) (lf 3375445) (lf 40133852209159) (lf 40133852209159)) (node (lf 99517413531813) (lf 92369177608216) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336231399437) (lf 109964048269376) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 855785093665898508) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552868493) (lf 1597475) (lf 112711552868493) (lf 112711552868493)) (node (lf 129753983303820) (lf 1409052) (lf 129753983303820) (lf 129753983303820)) (node (lf 134704470204565) (lf 9372081009808703979598) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706483601589) (lf 104464342564912) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15944596496403) (lf 12080930868) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115288703145) (lf 1144008873956327454) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810635) (lf 134151156957267) (lf 1810635) (lf 1810635)) (node (lf 9408965512754617893054) (lf 12349423658) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269787) (lf 756683904920027152) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 7822338313941447966760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1044957721847988286) (lf 1990891) (lf 1990891)) (lf 3309861)))) (node (node (node (node (lf 1204363) (lf 3227955) (lf 1204363) (lf 1204363)) (node (lf 34636696870935) (lf 6862999522521609830416) (lf 34636696870935) (lf 34636696870935)) (node (lf 15503794375) (lf 954865387127341114) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 6125057697579801018376) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001325701) (lf 3162467) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112241189) (lf 138548666662936) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854107422429315212) (lf 138552693194836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 78070694674446) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671497359) (lf 86863767650332) (lf 10671497359) (lf 10671497359)) (node (lf 167130062790696) (lf 864793387331960860) (lf 167130062790696) (lf 167130062790696)) (node (lf 1827033) (lf 1099000913752653832) (lf 1827033) (lf 1827033)) (node (lf 206716105818200) (lf 127554087092304) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 954846693886673028) (lf 13826023502) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126004372998078634) (lf 9297996769550045495326) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241820701) (lf 122606955397162) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 12349489202) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 4630814725) (lf 4630814725)) (node (lf 88521357598865) (lf 7379562399781945344016) (lf 88521357598865) (lf 88521357598865)) (node (lf 128106595147973) (lf 7527109350565335220276) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 97865662087176) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 3244399) (lf 2885804043) (lf 2885804043)) (node (lf 128104447385737) (lf 9371873814539030609944) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412365) (lf 9298167921729048674362) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 828752501322055700) (lf 17114718415) (lf 17114718415))) (node (node (lf 26939175837705) (lf 139651063988252) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089973376486105250) (lf 954873077803057180) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 5973385289) (lf 122606285078542) (lf 5973385289) (lf 5973385289)) (node (lf 17114816747) (lf 855785095276511268) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671546503) (lf 17047249022) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117051) (lf 9372080983420424912926) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843423) (lf 14965932080) (lf 1843423) (lf 1843423)) (node (lf 3391763) (lf 127555697705040) (lf 3391763) (lf 3391763)))) (node (node (node (lf 9597689991) (lf 3293515) (lf 9597689991) (lf 9597689991)) (node (lf 352291) (lf 954846689523630104) (lf 352291) (lf 352291)) (node (lf 5167996939) (lf 9371900851529957670964) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 639588116121894924) (lf 7449976939) (lf 7449976939))) (node (node (lf 15944059559941) (lf 3416479) (lf 15944059559941) (lf 15944059559941)) (node (lf 129205167038635) (lf 1134993975837704220) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728707) (lf 9298113881832055013440) (lf 1728707) (lf 1728707)) (node (lf 7852679253) (lf 101166076919844) (lf 7852679253) (lf 7852679253))) (node (node (lf 87970662154376) (lf 918841537642201128) (lf 87970662154376) (lf 87970662154376)) (node (lf 134702322573477) (lf 1144052852273938460) (lf 134702322573477) (lf 134702322573477)) (node (lf 761931) (lf 122606687879206) (lf 761931) (lf 761931)) (node (lf 2089087) (lf 12349390886) (lf 2089087) (lf 2089087))) (node (node (lf 101715094446217) (lf 1008922877850550356) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526433) (lf 8264979106917989695528) (lf 12953526433) (lf 12953526433)) (node (lf 876647) (lf 14966882372) (lf 876647) (lf 876647)) (node (lf 3473693) (lf 129757942218856) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926016521) (lf 3490133) (lf 40134926016521) (lf 40134926016521)) (node (lf 125906229469349) (lf 8264898033328603856920) (lf 125906229469349) (lf 125906229469349)) (node (lf 59928820162573) (lf 123158187999296) (lf 59928820162573) (lf 59928820162573)) (node (lf 1639370194860933196) (lf 9395896332) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 7527046280383705464964) (lf 10939924496) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11476983951) (lf 864790088797028380) (lf 11476983951) (lf 11476983951)) (node (lf 9002984002601856041108) (lf 9372081019704308629600) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134705544077493) (lf 134151156957232) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 29139004497941) (lf 918841538447507508) (lf 29139004497941) (lf 29139004497941)) (node (lf 105565532881064) (lf 7527082316872943042590) (lf 105565532881064) (lf 105565532881064)) (node (lf 2056415) (lf 122607895871524) (lf 2056415) (lf 2056415)) (node (lf 2089185) (lf 130853293113386) (lf 2089185) (lf 2089185))) (node (node (lf 2080595987) (lf 864770297587531792) (lf 2080595987) (lf 2080595987)) (node (lf 125907840344261) (lf 8265096200508301541416) (lf 125907840344261) (lf 125907840344261)) (node (lf 1597603) (lf 1099008066416705644) (lf 1597603) (lf 1597603)) (lf 3227943))))) (node (node (node (node (node (lf 90119) (lf 3244331) (lf 90119) (lf 90119)) (node (lf 12550660251) (lf 774706006990241808) (lf 12550660251) (lf 12550660251)) (node (lf 117111747289221) (lf 1144013272942362676) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 78074452492296) (lf 7047258181) (lf 7047258181))) (node (node (lf 79791760605869320014209030) (lf 3391835) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8412526040113556504708) (lf 6862999526919656341528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939109294114947084) (lf 138551887888456) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 81373390077966) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 17043571204107) (lf 1008913528579162128) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819161231) (lf 1135006070465789980) (lf 12819161231) (lf 12819161231)) (node (lf 729111) (lf 1004392885984198664) (lf 729111) (lf 729111)) (node (lf 1135041811574325428) (lf 12751994942) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 46732801187861) (lf 1144021519816441908) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 102265185058846) (lf 1531963) (lf 1531963)) (node (lf 2056395) (lf 1044957720103157796) (lf 2056395) (lf 2056395)) (node (lf 16980385985) (lf 12348686384) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521357615255) (lf 105562780467216) (lf 88521357615255) (lf 88521357615255)) (node (lf 1646665) (lf 1144030865128407124) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 8560027915313891016712) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261243017) (lf 3178857) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727649128485) (lf 7379562404179991855128) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028197556239) (lf 7379562422871689527354) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648378493627318350) (lf 107761669537806) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10671480967) (lf 548892) (lf 10671480967) (lf 10671480967)) (node (lf 1466419) (lf 1008908577555300380) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 122606285062156) (lf 2023635) (lf 2023635)) (node (lf 8389615731) (lf 828753601907441700) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 15033172003) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 7822284265248361283614) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1044957720505810986) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 12752191550) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 10000375941) (lf 10000375941)) (node (lf 106113677861009) (lf 9371900831738748370960) (lf 106113677861009) (lf 106113677861009)) (node (lf 128106595131529) (lf 9371783757939645825076) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 104462731952136) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 3375481) (lf 11476770955) (lf 11476770955)) (node (lf 8560118005452542083208) (lf 9372080980121890029592) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 53331750395977) (lf 8265042170506912530496) (lf 53331750395977) (lf 53331750395977)) (node (lf 15973843176) (lf 828760197903564820) (lf 15973843176) (lf 15973843176))) (node (node (lf 10035389090457605750796) (lf 864777994168983582) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 29140480991253) (lf 1135019264605519900) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288921) (lf 14161133582) (lf 6510288921) (lf 6510288921)) (node (lf 2072701) (lf 107763145932836) (lf 2072701) (lf 2072701))) (node (node (lf 1261056275853262868) (lf 1008913531800387648) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 140200551866527) (lf 102265856147496) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600517712) (lf 1827000) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326229) (lf 129755123646526) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 11208351879) (lf 11208351879)) (node (lf 1466531) (lf 6641539518842936737816) (lf 1466531) (lf 1466531)) (node (lf 15772262603) (lf 109963645616186) (lf 15772262603) (lf 15772262603)) (node (lf 16846266603) (lf 10738565132) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887797112474035109892) (lf 3359103) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 95119232770189) (lf 864783491727163420) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632900) (lf 9371900862525073948744) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566517) (lf 855775199403425830) (lf 8389566517) (lf 8389566517))) (node (node (lf 10134659219) (lf 1409091) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 8264898036627138740254) (lf 134702322458773) (lf 134702322458773)) (node (lf 679963) (lf 1728672) (lf 679963) (lf 679963)) (node (lf 17114816759) (lf 11140726822) (lf 17114816759) (lf 17114816759))) (node (node (lf 119309428007049) (lf 1144052856904466556) (lf 119309428007049) (lf 119309428007049)) (node (lf 614467) (lf 7600923341861002149928) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 15571083368) (lf 1990885) (lf 1990885)) (lf 3440927)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 1279038238836817932) (lf 92368640737296) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412634141899923931268) (lf 13691617356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 87970057420808) (lf 7315693605) (lf 7315693605))) (node (node (lf 110510650499207) (lf 3375457) (lf 110510650499207) (lf 110510650499207)) (node (lf 11342766215) (lf 102264782405656) (lf 11342766215) (lf 11342766215)) (node (lf 130306960629957) (lf 138552156323916) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676909) (lf 87970460336142) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961593089371192508422) (lf 107213927677976) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 104465014505614) (lf 13422362652) (lf 104465014505614) (lf 104465014505614)) (node (lf 778311) (lf 122607895642120) (lf 778311) (lf 778311)) (node (lf 974951) (lf 15839002732) (lf 974951) (lf 974951))) (node (node (lf 117108257235091) (lf 13087752250) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957843482) (lf 116558836432926) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810525) (lf 116010826121254) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 655408) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3211583) (lf 2483101701) (lf 2483101701)) (node (lf 105014166282391) (lf 116557896908816) (lf 105014166282391) (lf 105014166282391)) (node (lf 57729259970569) (lf 109963242962996) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 7010510420318724866056) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454317793297612932) (lf 3178861) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 92919941079177) (lf 8265006119719660945432) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929432590) (lf 9371846811632964010042) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958123) (lf 134149948997646) (lf 1958123) (lf 1958123))) (node (node (lf 1187857) (lf 109964249595932) (lf 1187857) (lf 1187857)) (node (lf 11289920812058490978322) (lf 918839882200645660) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1826967) (lf 122604942131212) (lf 1826967) (lf 1826967)) (node (lf 8523833451) (lf 101166076002340) (lf 8523833451) (lf 8523833451))) (node (node (lf 2080563219) (lf 16912449571) (lf 2080563219) (lf 2080563219)) (node (lf 69823216705567) (lf 9298059819944828796958) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980353229) (lf 14966784048) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 15839199340) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 13221666949) (lf 13221666949)) (node (lf 1008894837821472912) (lf 810731499300290584) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1044945627757707400) (lf 9298023803242437673012) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282128667113555558440) (lf 129751499767816) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624270987) (lf 3473785) (lf 13624270987) (lf 13624270987)) (node (lf 1342104577679573002) (lf 837756396002066460) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 12396576851988690042896) (lf 9298077853035035983936) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443662515) (lf 1098979474081218580) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520417992841) (lf 954870333990141982) (lf 88520417992841) (lf 88520417992841)) (node (lf 1387137825643986964) (lf 1135020364117164060) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101272277) (lf 950349691261059092) (lf 15101272277) (lf 15101272277)) (node (lf 1711436586065756252) (lf 130852890460196) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 101715094462613) (lf 1144024269602144328) (lf 101715094462613) (lf 101715094462613)) (node (lf 21475369022) (lf 116559507521576) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401457315920) (lf 127557510299752) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424537) (lf 127556503011396) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3211601) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10773348921001831055364) (lf 7379409281792660979736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634004080183119200394) (lf 123157785346106) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 9395634188) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835723) (lf 3473791) (lf 112711552835723) (lf 112711552835723)) (node (lf 95119165653132) (lf 1008898681950502940) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311307415701) (lf 9298113888429124780108) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329169461) (lf 11409817642) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013756563) (lf 139649520484419) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 900814494077878302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825608356753915930) (lf 127558315409512) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783935) (lf 134151559610406) (lf 17114783935) (lf 17114783935))) (node (node (lf 7969822186296669536392) (lf 7822104113566684741648) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1613893) (lf 7527172394363048755240) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 15973736558) (lf 1990887) (lf 1990887)) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3326257) (lf 1204359) (lf 1204359)) (node (lf 10478164980977407000588) (lf 837764098355052560) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5302198343) (lf 16912842876) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 87970057682952) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432581) (lf 3490145) (lf 84122371432581) (lf 84122371432581)) (node (lf 1384489) (lf 113259898847256) (lf 1384489) (lf 1384489)) (node (lf 990904631520952460) (lf 138552290541646) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127590573) (lf 93468018163726) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 87420906365063) (lf 954870333587488792) (lf 87420906365063) (lf 87420906365063)) (node (lf 130854635749518) (lf 15033171996) (lf 130854635749518) (lf 130854635749518)) (node (lf 974871) (lf 122604673957896) (lf 974871) (lf 974871)) (node (lf 139654554599654) (lf 104464342712382) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 117110136316053) (lf 13087801408) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816351084699) (lf 7084387480700872769566) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 1004407181648838694) (lf 6510321693) (lf 6510321693)) (node (lf 3318163) (lf 16375513136) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3326271) (lf 4630618117) (lf 4630618117)) (node (lf 8191210140627843104910) (lf 7084387473004291375120) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527523827993837576) (lf 123157382692916) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040927463) (lf 9127198728) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 3342701) (lf 1006739467) (lf 1006739467)) (node (lf 128104447402121) (lf 8265042148516679974936) (lf 128104447402121) (lf 128104447402121)) (node (lf 1071978770998018190) (lf 8265096210403906191418) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2089199) (lf 10738630676) (lf 2089199) (lf 2089199))) (node (node (lf 26939175854089) (lf 123158389325852) (lf 26939175854089) (lf 26939175854089)) (node (lf 133602810945683) (lf 1135012667535654940) (lf 133602810945683) (lf 133602810945683)) (node (lf 9076798002143725928598) (lf 1044957718492545036) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980599019) (lf 828760198977306660) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671562903) (lf 17046683683) (lf 10671562903) (lf 10671562903)) (node (lf 1432213954964701214) (lf 9371900839435329765406) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 778319) (lf 122608297689136) (lf 778319) (lf 778319)) (node (lf 3293455) (lf 104465953325118) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1006706695) (lf 3424585) (lf 1006706695) (lf 1006706695)) (node (lf 1008911880453030032) (lf 900803493189877784) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1663051) (lf 9298086853637220974644) (lf 1663051) (lf 1663051)) (node (lf 15638241449) (lf 8781505937789120135176) (lf 15638241449) (lf 15638241449))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 927828389891653660) (lf 11611234443) (lf 11611234443)) (node (lf 680003) (lf 9298086860234290741312) (lf 680003) (lf 680003)) (node (lf 9224480056519836713138) (lf 129752305074196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724123619464) (lf 1144001175226966046) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973740181) (lf 1144030862041055260) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272217) (lf 1044957719029415956) (lf 15101272217) (lf 15101272217)) (node (lf 16980599029) (lf 11140464678) (lf 16980599029) (lf 16980599029))) (node (node (lf 88520954912905) (lf 1008918479804039244) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691389089) (lf 7084387486198430908456) (lf 106115691389089) (lf 106115691389089)) (node (lf 843877) (lf 14966833214) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 15838576720) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13745036271621) (lf 3391829) (lf 13745036271621) (lf 13745036271621)) (node (lf 95119098552453) (lf 7084306412609045069848) (lf 95119098552453) (lf 95119098552453)) (node (lf 59928551710733) (lf 112163071557696) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 101164465651724) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 107212047613968) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 112161729380380) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406084) (lf 9298167936022699835476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461525) (lf 107762877497392) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 29139004465171) (lf 12080144436) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115288703129) (lf 98966650126366) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056413) (lf 1004393987374891044) (lf 2056413) (lf 2056413)) (node (lf 2089213) (lf 107763548586026) (lf 2089213) (lf 2089213))) (node (node (lf 2080612379) (lf 810727101253779472) (lf 2080612379) (lf 2080612379)) (node (lf 97926681115941660810297348) (lf 8265060171711282511912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1062972120760156228) (lf 1925315) (lf 1925315)) (lf 3326245)))) (node (node (node (node (lf 1335435) (lf 3277107) (lf 1335435) (lf 1335435)) (node (lf 10551960965571011592206) (lf 8264952072126085890064) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13490512007) (lf 1008908582655885370) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 738665108900970504) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370117) (lf 3195235) (lf 110511187370117) (lf 110511187370117)) (node (lf 26940786663433) (lf 139648178307096) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097415308) (lf 139652204838996) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 97866064740366) (lf 1957999) (lf 1957999))) (node (node (lf 113810124972175) (lf 86865915133980) (lf 113810124972175) (lf 113810124972175)) (node (lf 167129056083984) (lf 900822184887795740) (lf 167129056083984) (lf 167129056083984)) (node (lf 1777863) (lf 1004380791624548364) (lf 1777863) (lf 1777863)) (node (lf 206716105719896) (lf 129753110380624) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 954862087250813074) (lf 14227767331) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1126004372998078618) (lf 9371783745845017919518) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369933) (lf 14161362986) (lf 8389369933) (lf 8389369933)) (node (lf 3178761) (lf 1098979476094484530) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (node (lf 106113677910169) (lf 9298023783451228373008) (lf 106113677910169) (lf 106113677910169)) (node (lf 110514274869385) (lf 7600896326860307644468) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 12349145096) (lf 16577847527) (lf 16577847527))) (node (node (lf 2885902347) (lf 3285391) (lf 2885902347) (lf 2885902347)) (node (lf 128105521160329) (lf 8265096191712208519192) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535523155985) (lf 9372080998813587701818) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040960233) (lf 90169885884436) (lf 16040960233) (lf 16040960233))) (node (node (lf 44531361882121) (lf 10603487262) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089970077883973778) (lf 1135017065582231580) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 729173) (lf 1004392886386851854) (lf 729173) (lf 729173)) (node (lf 17114816699) (lf 101166076264484) (lf 17114816699) (lf 17114816699))) (node (node (lf 711652314142883974) (lf 1008913531397734458) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953575583) (lf 11544100904) (lf 12953575583) (lf 12953575583)) (node (lf 1827023) (lf 127558314950704) (lf 1827023) (lf 1827023)) (node (lf 3178773) (lf 134152767570000) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3375437) (lf 10134560903) (lf 10134560903)) (node (lf 417827) (lf 1134990677302804504) (lf 417827) (lf 417827)) (node (lf 7181295691) (lf 9298167918430513791028) (lf 7181295691) (lf 7181295691)) (node (lf 7315742795) (lf 828740406157099020) (lf 7315742795) (lf 7315742795))) (node (node (lf 42333143965709) (lf 3441021) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550758539) (lf 1144001175226662940) (lf 12550758539) (lf 12550758539)) (node (lf 1990867) (lf 9371900858127027437632) (lf 1990867) (lf 1990867)) (node (lf 68727329415253) (lf 11007164452) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1204243) (lf 954855485616971816) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 92369580261406) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007709) (lf 122606956314666) (lf 1007709) (lf 1007709)) (node (lf 14093884496544902529118) (lf 855785095410728998) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 119309428007061) (lf 1135023667417153620) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115624272032) (lf 9297996775047603634216) (lf 106115624272032) (lf 106115624272032)) (node (lf 843843) (lf 680016) (lf 843843) (lf 843843)) (node (lf 3490077) (lf 134155988795496) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134926082057) (lf 3539285) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517413499013) (lf 11543969816) (lf 99517413499013) (lf 99517413499013)) (node (lf 51132458639373) (lf 138551351017536) (lf 51132458639373) (lf 51132458639373)) (node (lf 1639378441399517260) (lf 129751768203276) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 918828891648401546) (lf 13087408144) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040419495) (lf 900818886352863260) (lf 16040419495) (lf 16040419495)) (node (lf 9003002017000365523092) (lf 1004379691844468744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980628) (lf 11946688562) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 46731190542357) (lf 954862082686615587) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565532881048) (lf 7600869293167915466782) (lf 105565532881048) (lf 105565532881048)) (node (lf 1826971) (lf 14161313828) (lf 1826971) (lf 1826971)) (node (lf 2089153) (lf 101167015542832) (lf 2089153) (lf 2089153))) (node (node (lf 2080595979) (lf 900799095143366672) (lf 2080595979) (lf 2080595979)) (node (lf 112713432342661) (lf 9298167911833444024360) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 720652915320127496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309863))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550627475) (lf 86871082516496) (lf 12550627475) (lf 12550627475)) (node (lf 125907840311429) (lf 12483657786) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258149) (lf 7010402333927667777544) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760605869320014209028) (lf 3490139) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1324080283297005574) (lf 7084360455804573614104) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 100344827939107644646129676) (lf 139651399532616) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307900154029) (lf 87970460073998) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43431850270727) (lf 1135014318145765392) (lf 43431850270727) (lf 43431850270727)) (node (lf 16040583335) (lf 1144013269854748700) (lf 16040583335) (lf 16040583335)) (node (lf 680007) (lf 1004393985495842824) (lf 680007) (lf 680007)) (node (lf 2023543) (lf 13154648132) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840614172431630340) (lf 12482723875) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638576115755) (lf 105563719991326) (lf 34638576115755) (lf 34638576115755)) (node (lf 1663131) (lf 1071979317867429924) (lf 1663131) (lf 1663131)) (node (lf 1843393) (lf 127555697705008) (lf 1843393) (lf 1843393)))) (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 88521357615247) (lf 109960827043856) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729259986953) (lf 1144037462198173792) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 747672308155727880) (lf 15369543845) (lf 15369543845))) (node (node (lf 6198790635083801870468) (lf 3211625) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112224777) (lf 7527136356769936703512) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465414) (lf 8265006138411358617658) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1648386740300103758) (lf 9530114062) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 13892706439) (lf 1597468) (lf 13892706439) (lf 13892706439)) (node (lf 32439150206995) (lf 1135009369000722460) (lf 32439150206995) (lf 32439150206995)) (node (lf 1728663) (lf 1004392886252634124) (lf 1728663) (lf 1728663)) (node (lf 8389615723) (lf 91270471270436) (lf 8389615723) (lf 8389615723))) (node (node (lf 1677910035) (lf 15033720928) (lf 1677910035) (lf 1677910035)) (node (lf 35738356244511) (lf 8265006123018195828766) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980386013) (lf 1071979318270083114) (lf 16980386013) (lf 16980386013)) (node (lf 3178765) (lf 13154844740) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 11074117765) (lf 11074117765)) (node (lf 123705863905425) (lf 9298167898639304491024) (lf 123705863905425) (lf 123705863905425)) (node (lf 128107668906121) (lf 7527136372163099492404) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 107761266884616) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3408249) (lf 13624254603) (lf 13624254603)) (node (lf 1044936279962468488) (lf 756691601501437980) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535388905489) (lf 9298059838636526469184) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852679219) (lf 97866467393556) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389090457605750792) (lf 864780749256523806) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64324987412517) (lf 1144026463994478620) (lf 64324987412517) (lf 64324987412517)) (node (lf 729161) (lf 14966439950) (lf 729161) (lf 729161)) (node (lf 68727732084845) (lf 11006509092) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1261056275853262856) (lf 1144019869408149568) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 17114325151) (lf 105564391079976) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 116011228921918) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293463) (lf 130854635290686) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 13355835527) (lf 13355835527)) (node (lf 1351717) (lf 86871619387416) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 112162668904506) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 87970326118412) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797112474236461060) (lf 3383707) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 130303739125925) (lf 900812289282998300) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762089264516544363790356) (lf 9371954905720602493000) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852564565) (lf 91270203179046) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403094675) (lf 1597612) (lf 10403094675) (lf 10403094675)) (node (lf 828761849185206420) (lf 9297915704756752678942) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1007691) (lf 1826976) (lf 1007691) (lf 1007691)) (node (lf 17114816751) (lf 127554489745446) (lf 17114816751) (lf 17114816751))) (node (node (lf 6789122479188201341064) (lf 684626310076760080) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1614019) (lf 8265006128515753967656) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 15839420524) (lf 1876163) (lf 1876163)) (lf 3473695)))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 1335429) (lf 1335429)) (node (lf 10478164980977407000588) (lf 7084306408210998558736) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 13825835086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 101165808287752) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001325703) (lf 3408225) (lf 92919001325703) (lf 92919001325703)) (node (lf 15503532199) (lf 105563317338136) (lf 15503532199) (lf 15503532199)) (node (lf 121509793800333) (lf 139651667968076) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484301) (lf 1098966279539032078) (lf 16980484301) (lf 16980484301))) (node (node (lf 9961593097067841052678) (lf 13087473688) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 130854635782310) (lf 13690830876) (lf 130854635782310) (lf 130854635782310)) (node (lf 778263) (lf 14161084424) (lf 778263) (lf 778263)) (node (lf 8523800691) (lf 15973220462) (lf 8523800691) (lf 8523800691))) (node (node (lf 117110136283283) (lf 12885426211) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104749883086422042) (lf 123155906297886) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321749) (lf 122607895887910) (lf 6510321749) (lf 6510321749)) (node (lf 3252619) (lf 15570108464) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 3244351) (lf 4630585349) (lf 4630585349)) (node (lf 105014166282383) (lf 123154966773776) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729796874249) (lf 112162266251316) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 8560036922513145774088) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793767399558) (lf 3195245) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447402149) (lf 9298023787849274884120) (lf 128104447402149) (lf 128104447402149)) (node (lf 1071978770998051014) (lf 8265060181606887161914) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17114718439) (lf 882783597659455502) (lf 17114718439) (lf 17114718439))) (node (node (lf 9346855575561) (lf 112155286855708) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031319405306755432466) (lf 927847081589604380) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2023623) (lf 14161117196) (lf 2023623) (lf 2023623)) (node (lf 8523833403) (lf 11006246948) (lf 8523833403) (lf 8523833403))) (node (node (lf 2080563207) (lf 16912769148) (lf 2080563207) (lf 2080563207)) (node (lf 1432179870104240158) (lf 9298077834343338311710) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1135030266232471756) (lf 679984) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3162383) (lf 15973417070) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (node (lf 1008911880453079192) (lf 10200776728) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8560262138234951729288) (lf 9371846808334429126708) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257865) (lf 130851011411976) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476885643) (lf 3506553) (lf 11476885643) (lf 11476885643)) (node (lf 1342130966965346338) (lf 864777994168942620) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 12396644407632502259728) (lf 9371864829330008408128) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16846348531) (lf 104463537258516) (lf 16846348531) (lf 16846348531))) (node (node (lf 88520417976457) (lf 1008913529518686238) (lf 88520417976457) (lf 88520417976457)) (node (lf 1387172460461703188) (lf 1144027563506122780) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14564368585) (lf 1004396185324437524) (lf 14564368585) (lf 14564368585)) (node (lf 1711436586065690716) (lf 134151425392676) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 88520954929289) (lf 927853686511222860) (lf 88520954929289) (lf 88520954929289)) (node (lf 175926223028272) (lf 123156577386536) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101304993) (lf 127558315606120) (lf 15101304993) (lf 15101304993)) (node (lf 3473689) (lf 129755526299716) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3244369) (lf 1122313) (lf 1122313)) (node (lf 88255274414891845003001860) (lf 9297870665461944008728) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679437) (lf 138550948364346) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 76971183046668) (lf 16846250155) (lf 16846250155))) (node (node (lf 95117487743109) (lf 3506559) (lf 95117487743109) (lf 95117487743109)) (node (lf 129753983303844) (lf 1134999473395925020) (lf 129753983303844) (lf 129753983303844)) (node (lf 134705007206597) (lf 9372081008709192351820) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 12349341744) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7748434236364146507923) (lf 139651064365182) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 954857689606422558) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827037) (lf 129756533358700) (lf 1827037) (lf 1827037)) (node (lf 17114718399) (lf 1044926379995037734) (lf 17114718399) (lf 17114718399))) (node (node (lf 7969822190145161576584) (lf 9371630615761105649680) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 46734412161093) (lf 7822320299542938452008) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 16376291444) (lf 1892547) (lf 1892547)) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 1335431) (lf 1335431)) (node (lf 1279072873654419468) (lf 1144008873016803344) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 6912794631) (lf 17047060606) (lf 6912794631) (lf 6912794631)) (node (lf 16443580645) (lf 1044923083607834632) (lf 16443580645) (lf 16443580645))) (node (node (lf 92918464454789) (lf 3514795) (lf 92918464454789) (lf 92918464454789)) (node (lf 26940786663461) (lf 116558433779736) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062962225558880396) (lf 139651802185806) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 130307497500845) (lf 101164599607310) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9731956871) (lf 1135014318682636312) (lf 9731956871) (lf 9731956871)) (node (lf 35737416572945) (lf 16912449564) (lf 35737416572945) (lf 35737416572945)) (node (lf 103367511432038938879508502) (lf 1044957718224109576) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1693418338862825560) (lf 1044939577892864062) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 117110136283269) (lf 13423370312) (lf 117110136283269) (lf 117110136283269)) (node (lf 138001260109995) (lf 7822257243650597011486) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820749) (lf 122606687223846) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 127550328799280) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 8191210140627843072142) (lf 9297996761853464100880) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877768) (lf 138550545711156) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 855758700152225800) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 3162479) (lf 2885787659) (lf 2885787659)) (node (lf 101716168319113) (lf 9298059816646293913624) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092016033906830) (lf 9298113878533520130106) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958095) (lf 1044923084413141012) (lf 1958095) (lf 1958095))) (node (node (lf 44531361898505) (lf 138551552344092) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213598867) (lf 1144019866924613660) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777753) (lf 1071979316256817164) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 97867541135396) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893319) (lf 17046986878) (lf 10268893319) (lf 10268893319)) (node (lf 12953575611) (lf 9298167906335885885470) (lf 12953575611) (lf 12953575611)) (node (lf 1040479) (lf 122608700391472) (lf 1040479) (lf 1040479)) (node (lf 3326223) (lf 1044939579503476798) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 2617319431) (lf 2617319431)) (node (lf 303139) (lf 918817891967795224) (lf 303139) (lf 303139)) (node (lf 5302231115) (lf 9371873829932193398836) (lf 5302231115) (lf 5302231115)) (node (lf 15638012073) (lf 1098953083654373384) (lf 15638012073) (lf 15638012073))) (node (node (lf 15944059559947) (lf 3375485) (lf 15944059559947) (lf 15944059559947)) (node (lf 15772000427) (lf 954849988058529820) (lf 15772000427) (lf 15772000427)) (node (lf 679955) (lf 9371873836529263165504) (lf 679955) (lf 679955)) (node (lf 2007157) (lf 134150351650836) (lf 2007157) (lf 2007157))) (node (node (lf 87970662170764) (lf 1144021518340046878) (lf 87970662170764) (lf 87970662170764)) (node (lf 134702591025331) (lf 1135030259721961500) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564270233) (lf 1062972117538930708) (lf 14564270233) (lf 14564270233)) (node (lf 16980549869) (lf 91264834207782) (lf 16980549869) (lf 16980549869))) (node (node (lf 101715631349909) (lf 1135019269370642508) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953575609) (lf 7600896320263237877800) (lf 12953575609) (lf 12953575609)) (node (lf 876645) (lf 13154017348) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 15972810832) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3424597) (lf 22541666230281) (lf 22541666230281)) (node (lf 125905692598437) (lf 7527028270378879615000) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928820162629) (lf 113262583201856) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478797) (lf 1098979473544347660) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 774698310208405636) (lf 878288798419763216) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129753983254668) (lf 12080021532) (lf 129753983254668) (lf 129753983254668)) (node (lf 8117540287063797563540) (lf 9371954912317672259668) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461493) (lf 10738073648) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46731190509587) (lf 13087703092) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973658265) (lf 6862999530218191224862) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810587) (lf 1004396186398179364) (lf 1810587) (lf 1810587)) (node (lf 17114833121) (lf 11409162282) (lf 17114833121) (lf 17114833121))) (node (node (lf 1946378251) (lf 9663905808) (lf 1946378251) (lf 1946378251)) (node (lf 97926681115943859833552900) (lf 8265069178910537269288) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 1062977070374420584) (lf 1990851) (lf 1990851)) (lf 3162407)))) (node (node (node (node (lf 1597579) (lf 3309875) (lf 1597579) (lf 1597579)) (node (lf 10551960982613777399830) (lf 9297969740255699828752) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503843527) (lf 1144016571477246010) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 828752500516749320) (lf 15906676933) (lf 15906676933))) (node (node (lf 92919001391241) (lf 3228003) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128487) (lf 8264979098121896673304) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 138553498501216) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 12349194254) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13892722831) (lf 107212987154460) (lf 13892722831) (lf 13892722831)) (node (lf 167130062790672) (lf 918836583665713180) (lf 167130062790672) (lf 167130062790672)) (node (lf 2023641) (lf 1004384090159480844) (lf 2023641) (lf 2023641)) (node (lf 206715971502168) (lf 130852622024784) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 7822230218758660702340) (lf 14228414548) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126004372998013082) (lf 7379562407478526738462) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241755165) (lf 14966669354) (lf 6241755165) (lf 6241755165)) (node (lf 3211529) (lf 104465550524466) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 123705863954585) (lf 9371810759746200797200) (lf 123705863954585) (lf 123705863954585)) (node (lf 128106595147913) (lf 7822257255745224917044) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 855785093397463048) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033517067) (lf 3342703) (lf 5033517067) (lf 5033517067)) (node (lf 828755251310133384) (lf 9298113859841822457880) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 53331750412361) (lf 7527172407557188288576) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958125) (lf 91269397528596) (lf 1958125) (lf 1958125))) (node (node (lf 44533509398541) (lf 10940039198) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929061900174174208146) (lf 1144024264971190300) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5973385241) (lf 1004393985898496014) (lf 5973385241) (lf 5973385241)) (node (lf 16846315707) (lf 1044936279626416164) (lf 16846315707) (lf 16846315707))) (node (node (lf 1253401) (lf 918839888039215168) (lf 1253401) (lf 1253401)) (node (lf 140200686117023) (lf 98967321215016) (lf 140200686117023) (lf 140200686117023)) (node (lf 2089183) (lf 130856849883184) (lf 2089183) (lf 2089183)) (node (lf 3227925) (lf 107764890763326) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 11208302727) (lf 11208302727)) (node (lf 1351843) (lf 1143997876691763224) (lf 1351843) (lf 1351843)) (node (lf 5302214667) (lf 9371954894725486215220) (lf 5302214667) (lf 5302214667)) (node (lf 7315742763) (lf 78074720927756) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887580933094851559428) (lf 3473789) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15772115115) (lf 810740295393411100) (lf 15772115115) (lf 15772115115)) (node (lf 1728659) (lf 9371954901322555981888) (lf 1728659) (lf 1728659)) (node (lf 68727329415221) (lf 855774099891798052) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1543675923) (lf 1134999473396146216) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 6862945487022662680606) (lf 101716973625493) (lf 101716973625493)) (node (lf 761883) (lf 14161281072) (lf 761883) (lf 761883)) (node (lf 14093884496544902398014) (lf 101166210482214) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101715631349897) (lf 1144030866671910996) (lf 101715631349897) (lf 101715631349897)) (node (lf 1597507) (lf 9371783751342576058408) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 1728592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 130857722298476) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79790579942186610048679940) (lf 3359063) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229502117) (lf 837764098891923480) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551661581) (lf 139650862661696) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639378441399468108) (lf 882782498147827724) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 918828891447050372) (lf 864780748316999696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819193999) (lf 927840484519739420) (lf 12819193999) (lf 12819193999)) (node (lf 729171) (lf 1004380791356112904) (lf 729171) (lf 729171)) (node (lf 1135041812513980596) (lf 1507488) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801155093) (lf 954870335466537012) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716906541208) (lf 7822230222052832739358) (lf 101716906541208) (lf 101716906541208)) (node (lf 1728715) (lf 14966620196) (lf 1728715) (lf 1728715)) (node (lf 17114603713) (lf 11945787440) (lf 17114603713) (lf 17114603713))) (node (node (lf 3959676955) (lf 918813493921284112) (lf 3959676955) (lf 3959676955)) (node (lf 125908377215173) (lf 9371954888128416448552) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 630578717843881992) (lf 1876069) (lf 1876069)) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p38902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17228bfc75f223a17227fac5c1078a3fd28bec19509f145ee26e858aa2f33fa401251778a2210da8bac17b042143e61f78f18a1bb084486e90f8a2e317048b851738a82132c2e3517187723fd28b7c5ab09f145b62ca9116a2d7046c12a51698d3a0c4a896c839107e239c44b87e1112a44b410f50bd89b242f28b3d1170352226410f87eb90861faa8b2c5a50ba5458e2ca8545222e07148b0c89122bf232c3e650e9a1d2087a872d0e511c945762e083c11fe9456e2e091598782436a893d1270fc1455e39d87390bf9455626e87390da9454e2d984c50b8d45462df873d078a1dca8a7c4d90b5213e28a6c4d909f1452e1fc84f4a293035410951478426451606a8150a287136427a5141912e225289fc169067144f689085c8a27707e41085139842244de87787caa1c307d40d490e1043d44d67fe81c4a26706a488640b18376107429a40af815e002405851318fc2239c897c839079d44b628285c8a25705f487bc4d321ed44a6394874c8d5f1aac35785fca24b16dc892512791ce223287cc5b721f144962e4888d11ce43e63f088e521f143ee2d090faa1fb14fc26990fca2473fbc890c3cd223f225444b883ea23b223488dc8e711c9446616f85fca1f70eac87d51078422441c3ee51178a8a172288ac75f11ca239c889c8390799444620c8450a21f236c46c510d8b720e9c0ff821ea217237443b84e8a21321ec883c89711c21d32882c87511b6214a881c74d202a3fba43bc8cb10ed4406269853909d240947f750ff8b6e1c8c871875f11b2236c47450fd89d2071443a88db0f9543ee2db872321c6236446d87e311d243e610f85150ebd43de274887711961f6410850f58e9a172480ad01511b143ce2b5874ca1e31b5c3a647e9912e1fa2877c8db0fad43b638d90eb912a225c46750e9879a439e3f090e591ce20e2871c7230e99438610890df8fc2437647387d4a1b706d47fa446b88d6162a82cc5bb20b109b601d826ca1b316a41fc84f6a1af152c0e347f781061fdc469879ca1ab190c3208534a143098432190a0a1a7183433d50d185ae17f2867c8cf219b225c3e8480390062354407831ea197188c2798704a073186481c8658a1931fbc46a88b5901e0c72171c669018a0ba41714101916a1fba07ec0fd00160402854c2650da242a414950c78c6e1b443b68714a183099486050c58c461bfa3fcc661217d0a2602c82570ff20a242ea85db04d642e485f47f984ae1fdc3fc88d311aa1fb4401826b0bae42fa861c0630a6943060b4835d20c942fe05d82d0a17b168c27c50bb87c211fc1fb50b990021fb285bc26506ae1b3419e484d9116213285ad07b0fd942ce20d8450a16305a40228198a15f122c2c550ad891e162a855c41d004942a600a8340a14f0e9c5ba4fe784ca3f9a852c1690341428e2a78534a14301ac149502b809a40aa84fc209040e009284ec3b707311ea646a87a8a13720143c790568f171e2c0035099901a0c6a84bc13106314256103839ca127011c24880fea123230c458441187ce1244208508f87c2183c27183f6a11b153c27c508b891a12242c548178f7a1f4e46988168f37071c3cd87d2a113161424c50879036230c40246798cb618b433c85df115a234c44d508580ce14d2841c3e7082142060358534a0ff22d4457507d8f5222d646a880e8f331e6445a507b91a61fda83cc25f009e189c14147fb915a19ea3c7c78f0ff5228e2ef87991145199633286670b1541de18d90758fee234c4065073901a0c72838c6cd0dfd41be05b82cc903b2354401432982c20ca23c8c79110391e9e40087a6a0db0f9c0278627081941ae1f3804f0c4e103a3e1c1870f2b1e543e1480191a6200240cc7f911aa206224ec0530525125e24e8573092d41a623384988f5b222c3d647ab8f56419e4618848a0cb1b3419f506384be013c3138280a0c322c43f8c8c30fe1417e306803704e1417618186c4913f1e3c44f85dea0b7200446988aca0b3168c2a685d2a0af096c02c8288a0ab239c3f050538d9a0d6c381505186ae0df2827c34b1c1140b602b902ca09b03442c5504b8d9a185c37e50498a36146406480cd0b15411e385871d208b0f4446488cb1079410e46690419182215a81fc5bb0aa6174a81ec5bb09b2153429a4e25853e0a5c712500d8b76403281dc5bd200540e6220843b0a6940de29a858b0d9e17f439d8714a06b0e84819c7410e7e17f2818c695047240be1018024a05b18bc145445388a61474226502b87ce13cc3118410a053155c0f650278aae07ba812c88f2047236c43a50218406034a80fc59b09ce4076107901b90ee232c3ec50198b2a083c2e390178fae405646d888ea027115c24147718b7e14d43b8858aa0230ddc0ca81ec8a1f1454287875ea01f16f420c900d88c612c2805c2d30625402639b900785a60e7a802c5bb2007106425a50018e6e1d627ffc46309253ff63f088e70f913fee2dc81ff0e5e0884436c75f0fd2225c47741f183f20e2a0f3c1f10a42079a423c42b07e613441cdc84711aa21b21ccc39b0b120e627fcc65f0cf13fde31686610d491a560dc820104711a1634286950bf93fd610282329fe702942274ff183d207ac04f837a9fdf16cc29c858f0b913fb62c884c909053fae2c885b3099217162a285c49fd3030c063858a9fcf05a419e4fe584ae09b27f1c04501f1) (ReplayFast.packedGroup 6 0x1d623f0c8cb10a9139e269817d2276406c27347d7a2c20702226cc090fc22ef43eb87750a6e14744b785530aae153c2268a170b66165491b8a81184a46040be8875913244ec3efc8430fbd113660f8a7f183a306c385859509a605f47f7888f112a224446d8897119621d446787cd09ce1c740e083ed0c8e01bc226496f92de491450a923f0a9a46ac5408c23184a01f460cc59b02fa070489b913a942b491429b8c1f14fe306460e870b00fa192c2a6871d1836233c0be88970fa207024b7c5370aaa30842d9896f24691f5e60487e1142a1dd43c08c27180e16542d991812356223c54088db0fae44ec8e6817102fa30148b78c2498434904610523fa47e3082922d2350b66150c8c09237112a22445408c23112e232c03e864b119e1f3491cd21d038d48d691a8c18942b30243f092390eea28525b9c1b5047602840f44a15977a1e0450a8c270b66150c8c08895112e20fc5b98c06942b1e0450a50038d6e400a5b9d237079a0e9c5b94a15942a309e60e8a17a356309a50ac5b30a86460444a8897107e0f4c18b9245142e48dc50a524584760284921c11b02b148e63ba8bbd0fc2302491c9243184630648d5c5b72355490e60487e1177a1e04920d23f183946ae39791aaa47f309c32585470e161cbc1d4923d8e3a2314472c8e70b6e23943af52398eea48e46118c192477150c91b52398b66150491a896fa46e25bc4b59181112a225c41f83cd07a60e9c18b8b73245a285a91bc595227b16cc1d4913c9037230c40d52358a8216cc60f91810c961c2c875871ca4671654397923183f20eb4892d1250a0a140c436522f81ba399a916c23b036a170408d81590462022404a922b840240ba914c1b50b8215dc08d8230a44f150c39783ad224910e6325807b07de10e2531c55114c5489606a848490a3072442850038b82400a911c0f10049400e0949002a443134c27351fda3fa0f4a90fc17b0b361ba487e51318b7244c290ec5150e39486e877883a8fc31e043f04437882a10da8e4c59f239143de2cd90f6a4330fbc2185217830a08428f8c18521ed1f863f08c12a3870eac38585b90352152c8f891c28f27001c4458792a42716540fa91678b72459a531c6f914c521ee0d481c489f313642d584f88fc321ec6048bbd04321dd4909824f0fc2094290ac3ab07991f862dc9181111a239c3f08895112e233c472854303ea305c38583ab0ec61c74110911f0d3a192c08182a918160284724903b0942303a909c77510f616e48c0888d11ce484c2dc8a7d182e06a438583ab2385484e3ba887b177a16e48c0888d11ce1f8444a8897119e150c0fa8c170e160eac38e8221223e192c08183171816284c908c0a102b1483e03b81c6a41b284c06e8c0ca417134c0b884e8a413223c46d87d70425481e1bd81e6a40b05c406a820ea407155c050815b02b2030407f8049008a112c8bec53103d1281646488cb22f921ee3c08a0490cf225c43d47b990861ee20e4c8e710cd07060e48505038145662dd823f22b148062b5855d042147fe1a48210a3fb07148fdd15f107947e6269853d030a1ba42cd84e8a29713648a550d989b243628fbc64b0a8e01ec20a84c1086d47d642083d2a3df16cc8909180940b1dd4502511f8b66447a8c3c3ff09e945f641e83d2a11b13642d586f921192db629f918694c713642d5917c940b305c5de85b70e1630248f791f516e2150c8c088951122225c465883f119e1f3438d871d0dae192c5b68a05049e0f4c5318bbd05520a9477f8d651dba07241c1906306be0d4c0be91b109fa2dba502c3d30c8e2ef418b82a9054a2814050845320c638828fac2050b822ef438585b71826150c8c088951122225c465883f119e1f3438e86470c96302c8fa838114fa47dc7778255023608e429081a50a62071c0378450a3ef170418b82a91426435c08d81a5047147d62e090db0476284c8f9c31707a547c64738839118a1f241e8871d0552071a8f7c3c116d5447e88f9180a3db1a3c2d68758a3d71ca438591d8a3d305f410850e98b7243a28f3c4d922f9479687191e38e3646f68de88d8a1cf0e9c0d483cd21ce44328f0c3cd236e477e887883aa3bb16840bd917523b744dc0e251d9875a21b62db886ca383152c8e051d7a3461c6a88ac5b72229475639191cea35b134c0be91aca3a747441b586f30df617f28e8c197031e00928e7c6e5233147360fc9174a39716ac3ac51c981ba083a8e3c4630b1547162a18fef0dd243b28bfc5b30b261c8c8bf51c38fc2239410f856b0ebd47060e290cf0e3546fe0c2859b0dd243da8dec8db118d441e3729106a3771f7444b88e0a373166c0be81a921f946de39491b58dca1d328bbd1770e2d21b6436821ea36715440f551b18aea15dc1ce51af89a646b637184e8a25716842a586e3225546ae38583a9222944c6898821ea1cb43941e751a982e208428d3c551229d45160819144a34b028481351a3a046231a8d0c095011200928cfc72922114676374871aa3371c2c87f51998b66150c2c990f4904f236c4135197918e1c6a8cad11b1189464e20a887f91ce21fc28b51918e221c4c2fe511fa23e0f4227cc55109f121064218840a31f23b4435c8c110d546360be86e321f93fb67f6918b8ad2084a8c4c079038d461e0be81c4a30b0dd40f351838dca1c6a8b7c4d90df245ba8c0c5430b2a)) (q (ReplayFast.packedGroup 6 0x12420752c58b3e43bc42f820f0ad2120a961d1f90dd2475a960c46509254afe2b3875ca57b15ac3af52bb85ba0e7a95cc8e9221e460295bc54b1845442639185a10dc644248d652b58cf6222445352b38e461c2c3ae52b1872e162a957c20504714ab601f80a8a557006c0cc52a9807a1252953c5ed0df94a9628981c6a547144c21952a18e5e4a7e385875e942b1b5c50a529d87de4a0a94dc30905814a66385917ea52f1054254529590b6229a949c04308154a461e38238a51f11942c5528d8146195c0ad815908a6012406080fea517047c25952898b4205f480e91aca50f06a40fa821ca50b1adc25952838b1e1b8c7f79281a04a139293fc5950b9207d444690550439437e86f821ca4fb408c44785c8a4f708d429985890ee521e64318878a4f348848119277911e171a935d26b0ee549d60dc8024a4e71c2c938c7230ebd49be2c384b6a4db48043a6526b8d3a12b2934c6230819499e8d184e48e0b118c25747018e0a179438052658a7e1b8c2cc919789d243f48118515232d498e22b84a8a4a715a425452418c0e3f92913c1b902dd44168828432a43b13f48368370a3e31e4c44051eba2be221c2a5921d16d946062d09128a2e745cc38b51758f161ef28b9c5110861458e82a888d0b9922fe87788bea25b191c1645103a28645340cb840ca203013420650e18c32102285fc419089142ee0b8914ea12700fc02184f6a0df018429a505f82e213ea818c6d70cea1d22816c5b524a5211e1f08846a03f166c8f850198b26440a808c5b322c53fee2dc90e09c4b16cc89648e785d6424a24ec2610939236e2e0903091ab134c80f48d38b664062465c557248123260ff91ea918707fc91344398a7610e2460c58f220122fe2d09174917b0eb47fd48b78b6645ca136c61304d922be2d991808163170405848ab84b242fa450c60b2175227614e8e2486530974194489b854240b244bc25b20dd222e12b905e9087154480842218b720882143c259050d17362d985cc865b0974196432b84ba0caa197c25d065d0b4612d82d0859b096c16642cf84b60b3a1f9c3e107e50fd61f083f487e30f841f843f787c20fda135c25704d509c612b8270895316d425444e989a613a2272c4d309c9172e2d985ca8ebf16dc3af421d8b720872111c5b904451d862db87608ebb16dc3ae44ad8b6a12b2253c5b5094d12ae2da84aa84df095c137426984ae09a2411c84310451f1e44b87c68fbb225c3ee4859912e21623c6c8c30f191efe46187be8f43230c3d0485b91aa216a3f7c8d50fdd222646a88ae90c7230443145179196145a443c8cb11911e5e46d879682c7236c0b1485f91b6217a410c8db10411eee47387ba904b239c4124837906e22fa442c837115521c641b8870909f20dc4274461911611820d8c88b03611ed644587b48f47222c3d14831917a20c23e0c8bd0f81177e46985de8f17234c3c5488391a622da415c8d310551ebe46987ae8bbf226c2ef48819142177a42dc89d0bbd15b6444856c8f8f221c2b647bb910615b23cbc8850ad9145e440851688c3216c23041b18f8e06c20b1c7bb02c5001e3cb80068f1b1e3400352618e16476639781ff23b1497e317828b84b20a2a10fc5b9043d171e2d985c6a297153c2d4914aa4bb06d411947638b6e1d8a8c3c5ab230d2dce2ab8b72a27f099489f50a98c8242a2847c039211d1fe612d87f8a0a71894829506584ca4192142c25f05090a0e12f828288130f9c204440f87ce103a36ac4dd0da905be26f816e8503097c140429384c20a4a2e9c5bb0ba513f626c84fc89ef136427b44fb89b213ea236c3eb08d9102e1f3840a881b0f9c20644b18b7a12c2211c3e9084512ce2de84b2895f16f425744b58b7a12d225bc5bd096d1dce2df8772867f099419f434184ca0d0219ec26506790ce613283388677099419d42378b8208da118c5c1046108ce2e08232846b170411a525b8aa645928aac71122a90b8e13182e28d2b170434a5259836607a221cc4c70871495e0918024a4ab010c05342398b8208e2929c21d0ad212a20cfc015033d17162a285b3038e45842e2525188c612623cdc79b113146568ca871aa49f00f405348d98b261c8c38588d8a30f136437a918689eb192c27a524d8c6e1962925c34b1e71492641387e2a48b19d424b47d18dda1f428b2c5bb22c942462d090f4909319ec8488848a46b168489d516d8dda491288bc8e110cb225c43247d189a616843e8510b90ce238287ac1f50421225639185a10e99215e2d990f48fa31d340c2910a8f9b16cc88b88951122225c46588cf0f9a48e23e7c5b322d913d626c807d0a9648d428a8511038e1f3c3e888c1112e215c46784350e3e0fb436b84f4822b044408a8024a48f1ad48a851ad8a9616848d652398a9601f43259238a48b16848f84ff5836a3fd22e4c5b30b91490605081e90a62114246cc54311b148fe3949198a46f44e40e051eb835247aa91ac4d90a96192c867871d0a26233446788c1112e215c3e8843503820fb40b884f6a19f152c03e864b038e433c38e516f88c6436e2d28492984f16ec11f90da98471c2c39185a10dca2362610c70b0e46168460fc53d0dc6236638d88c711b623643a64c1d918e1c5a60dc5b90352087a53fc59b02fa44ea50bc895112e20fc1e94a1582e245324b7c7350e6617f242ac5770b12) (q (ReplayFast.packedGroup 6 0x50d411b8235037640baa20d4352812046c0dd823502a2080c04b8024a7af044c08b8024a32f025c04580248f2b011c9eb46778cee1e0c8cb8373186d19de33b9441232e0dcc932817d15ed19de1b99197186512062a285c881b3179419d4073898a164c2a285b30b8a0714015842700e610b443f856109ae120c240867711021e5406c544581460562a21c64d110a1fd2a20c373232e0de4541543f84825022a1ec3ef0b1e404c42f9276a86f1cbc9ec542f8b0a124a9fdc20504692df62908531089d0466210811909612dee5bd84bb16f94f4e1b98af6a32f50bc1bc93fb157a50dc9e986e90b1e05fc8cb53d386f24f4c527543b8be61c0a9f8c0a327e150e677e8eb5068a3b72a1bd3d316254926924838aa86b08040dc823291831bb4460527d8b1e49f2a19d35907e5489e1009226a8631c6c8de8752a85f4f4c9fd8b14a85b43b42e4542b83524e32a0ac2d305e54fe634c849aa717036c9c553d3a7f20de41b983db282a4f4c3bc870127663c429e9c37927f62a5c55e86e9030a4f4aa14c64d0106509e3d188a8a84b223c3e751db82f616548ed91cca84700f407c53d395324f149e9518ba31612129fdc3db27f5508636b91c0a58714f49614e7981ba39e2a0fc53d237d4fce0bf93f2a83b0b4c1cc541b8aa64cf2a0cc2070679505e0d48b74a82b05ec75a54138da60cf293ac1bb24e9503603c81c0a817046c11a53fba81a4fec1bc940b152e1ba42cd81850a7a1dfc9e292f0a82314f42a38ab2a81b502c1bc8a4ea817502c9fd877f0f0a2c4c0bf940d281f1c2c58c540da76a2c5aa05d3fb02f64fe475a5409877a501e08d8236a80b154c2285403877a08da8c9c5b52325475e37191d6a803221c38e53ff81ba167c10953fd8e521d3a9fdc37318661e143bf837906e62bdc5418c37221230e28ebd1d709c94fe61bc837303394fde372923ea7eb164c9d753f38b3243f2747c1351d1d4fc632b8452a7df1c2c65153af8dca4eba9f6c6e50dc631629f5c69105ed4fa62f68702833f00240cf53e78c4a0a1255ec54315794f9634882eea26b06a489a8c1aa7c7013484153e18aba17229efc69905ed2af629e854b15794f7631c86370a694f6e2c784e8a77f4efc78853d9a73a171a9ebc62105d60a129eac70b14654f4e2c792f0a7a31c2c9da53cf8a7a1ba42cb92f0a79b0fbc91053cba216438a8cac6e50e4646543af53c98e1632729e3c71b21d743ac2e353c58e162a729e1c70b19414f062a5888722be1c7428a81c490f30fbc43c53bf9dfa0d1c76e53bd876e401a9ddc2d305d94ee616983a0a76f0b6c2fe53b58a7a1b8c2cc92f0a7671ba43728abea7631b8c61b53afa3c646da40ec81d101d03660c480d90f254eb60fc85a10425380e72c8e0302763a1a9d5c54311a54ea62ca8543267143d62ca90f4a6f316549bc88aea7034e046085377a6ee11229d3c7990cf5416e32f86090cf6416c16853a583f2084a9d1c68f1ffd4e069cf9380a74344e40e1539f8f0e30229cec8e51119409681291f8a73701dc0e041a38b5a1a3c249419d834600340ce434f89d221f4411834ea733132406e88d2a72f05f4808539580ee48da9c9c6e30e354e462cd93791fdd4e06604878327014e3e371874ca7034e04579538d82f640429c5c0dd01ae0fcc9c4c84f000d4e1e02380f6a70b032c0125383825212da9c0cc13182a29f49bfcfef111e408c8d6537da02e1f3a9bdc17d0b361f3c9bcc88f21de43d29bbc04321054dd61f5858aa6e71b8c8cc53718b1e171a9b7c53304714db6385871aa6d70a3415f53698cc617f29b3c881109a0fca9b2c73d07394d8e86681c6a6c319b42fe52f782124bdc255535f85be0e7a9aec10904394d6e88785990e994d6642787f4a6af187c206535583ea087a821c43120861c5a9a9c4230a694d46084929690f3165c809887909c94d3e27291a3a3461c5a9a6c7290f754d2e101812104614d2628b88eaa68f1f5482a81c925f34be410e53458842049c8064e7f87de39fa9a1c21d0a2a1d729a0c5ed0dfd4cfe05286570aaa4cf4229902b26054cf632b8450a67714f437190f6a673405c2e45337919e4cd68a085c8a6671b2c37f533182123a32997c68f0d121032996c8870e354cae39e8772a65314bc2285327883212ba992c08f264706dc0f45321911e49b6877910f24d945ce2d4914f09ee1b5c1f69172a63f221c3f09172a63b115c3dd531b8a3e14cc0f453198f1622b298bc53303d54c562c38498a6270124311840ea4f3163c29c84c507de49e293ed27d09d14c46207861f09314c3e11c92e382420494012528588c64a123fdd2e30eb1177e2ef87faa61b19743dd517780f6192c8bb530b8d6e12d2984c28d00d9449e89385c6a60f027c0f3530583e608e2981c51d0a6207b2980c1a504394bfe32b84530592013497ec6272105412e1b3904b06e14bee0da81eea5f3144c25452f78ad2087297ac05f05814b1606e92c4a5e70fe485f52f1a3ae13a2977c04908194bb63698fe6a5d71ad43b952e98a2a1712973c7e108654b961f6817109ed4a962a486d709fa0fb49528432a5c7161424d52e1808602a296fc10304714b7624292db90c61f6a96cc05b01514b5e05492d5802a0662969c86b0fcd4b460bf90fca59f25bc2c5520b8dae482a966c1c52597145438d52c9808600f424b52c78926) (ReplayFast.packedGroup 6 0x482468f4d579aae36fc183830b1b160a246a04d578cc21fe41688d41000a0c145fb8d8a97bf01645fb4b5f97aa2d7c1d58bde9a3334646ab8dfb1bea4826279948ca1332fdc6c9508f80b20a2a5fcc7ed20f60a1a5fbc63305152f7618c8d7e97af016492f431986320b946984b658c66526218cc3191a612bae0fa8595041d28362de85bb17ee12f45fa43199b66359c139831915d62d942de8a0d179603cc0a58bc9097635225b2c2730b762f3a575c31904e616ec5758b6517ba2f3c0ff83ad0442415444685bd17962f5c45e4bdd8b7e2f4a5ecc53926e12d9613985bf17a609cc2dd8bcf05d609cc2be857b16ca0e941cf8bc496cb16f45b28515044641544468bcb17af140c26185cc96cb16f45b28bd709862f645ee85930e464e742e54bd98b7a2f5c261857b0ade1d6437c8bd90a86163c8b1856b27b12d962be857b0ade146c1d0835906b61d648a68bd122fe14e45e64aeb84e617045ae43199b3e359c139857d0af61704847814f063204e4a5993bd21322bac56385c10b762d940fc85952412172a575c5bd0b7e16ec0848bf917ee48cc57554b39ace52c62dd85c104a12f960848be4a13316f42e08b5f02122f5a18cc2eb0b76170418c8250a11f359c6cf908f079602ec1758319026a346432f82d11002426218cc3cb01760c6432f8de8a11f16ec2e0825105d609cc13f827d0b7617042b7851b025a03cc12794b106c20d7c8a690831bd234446f08df11bb6354c02a8477211d52c6294852d0a3607b40ca93e3089637a46888de11bb610ac23b8beca95f1e84408549d80b604aa18cd49d063152b601982689b9f373c6d682a51af552ae15282a71c6552a60168fe48d37188417387830d35529e830867aa94b18b4a51549f816e527aa51c607288652860198fe4a93f198418e949d903a0b42a4dc059293541f618e907d01c1526e3179499863a41d414545d58baa176c33d508f805610ac8478083109e1e92a05c3bd2815525e2aa824722c9458e08484c322c60882a4ac415097e12a24e8c9d313a20092a05c2412815524e12283dca9231b3419e41f7807a05240fb548f8d62107c257468b8b52118c345840309254b3e2d692cea91b111430c8043081d522e298843f03d1522605088cb03d2194c29890830895521e2a084bf0b8d03260b380c9004951b62a0946ca90b15042e646798c0219e2a41c59522421722a1ec0430c3211142064f2385ca011c07f4e278b5616b48414e1d898a50f270dce1d054a0a7c1548e1a9c3b3874153829b1c4d38767918e1ca90318941b08702a8ff003407c547d86e251ee0b48340a8f3002400a819aa8ef26244c69190a8e70a6c14f8f2ea8c70754053545180824f4e3108280a41b483457953898f722262979c23d0465208e3748822a5d319dc1bf5127826204fc893821ca58b1f2c877820ca4ef43bc93b4823a3f2061443e882306a143ae875871c9e470a8479151dba6fa47327cec54523b53cd67f4944701ed3b167ce8ec506963cd2951c0210046464210bc04503410836106855f042d454e31b871480e70de41b9807315052df62a185c892eb12ac2ad85c692e3195c888407380e64f4a464c5910b8d01d62c8915280e70dcc03980751431171602481f7818203e203ac78728c61f3c447885f21de16541ed88c90cee0dcc5ba92e9254630bc06e947309c216543e7888f112225c44ba92a3185e01d40b888990f72221c0fb85770b5630dc5be8c2d00f251442e28103034a08c25bec7cf1122457c44385450a9e13ec36b871f0e3648fc32385151852071c8b8806f16f901d606e90ef00ea4b12951c7cf1122457c3f088870b2a151495152e98992132c2618c2f185a4bcc61852a38b524a8c0fb817128d6070428a80790e3630b436b914aa54715141f683f9185a01e495185c483ef151427b84fd0a9e1b5c616871b00f24ba203ad15f28d6083c9e081c1034e06ac0fb860500ea01e49c44fed911e217c87785951fd951d606280f8a8e70fb47f65389a7120fd294ad2950c9951c6130825f058551be02584fca813012c02784f6a2eb17a400785f903321bfc8a6407380e6232433b837312ee25cc5ba83bf281101ce3c394630a8a232433b84e106e625c44ba897712e62dd457b8c3904821f3c385888d111e224488d885f110e457c38d871d0dae180ca1f8521034a40440b8914f09f6453461785ab186e1c8c8bf86d90eba0e94316811500e6100461641fd87f24fc20fdc02b1836088c2b281f503fa07ec02a851703120f8c8ba48c987ae1e1ca31854304320de41b98a83282e1e0c3be8c371872164c38588c90e461724614888d20aa446c3ae869d15ee07d410e81032016300a324c64900e551b62c985c6a5e7195c2a792f28ac31f9c43587e50b72042420a85170ac212a2a35c54b038951a62a685a328ba1b347f3945ea8cf187437f54658a9a168ca2dd14328b64532a31c373186951862d484fca8bf1bfc31184f6a8bb45348a1816928b701340cc54598aea15dc1cf545785a60bbaa04c241281151561478644a8a725bc9995409a8120452a28c0dd098e050aa27c4690049513625a84b30a62161c11c544b8e2a18dc22850d98a9e4362333c66708d951262a78450a883191c38e5409877a046ca048235288214842bb9447808a012427b4115a86a0452976c39f25da0e6208ac115205f)))) (q (q (ReplayFast.packedGroup 6 0x646fb86830d2617f484186d506aa453268bcd191a2e0a8c6c24d19854a368a05fc0bf1b65274616a8024817f02f414a8b691b8a356c6db8d5306ea15f4296856f0a360f5c05f86c30d8209f41a9835f1a320c3c18a914d02de0b54172805b13a1356e6ad8dc507ae2da26adcd5b017a379414f8b691b8a0dd405e82950afa14b46bf8d9304be09f41a9835f00be05bc1498d6d05aa434a6bdc63f052535b602f8293014e18fc86981130625356e05e8b691b8a099c1ed8d309aa7371405e829506c236cc5af8d7f1b6e425a698c2951ab20a5c1528d5b1b6e35b205fcdb70d861b0417b80bf062934366d68d7b0546343268cc5790ade1114a1e80af01e61262689c57b0af21ab433949d18ade15e424d8d531a6237c46f489d11bb52da66b38b691fee16fc2e08d13079236d2689cdc516d23fdc05e82950af614ac2df85c11b2a098468c81df07923684689863b05460a4c6c0801900ca09fc1a983610daa17f416b86ad062548c60eb824e9b2b37145b48ff70b7e17041e480bd1b2a0a7468981df1a31482668182a31ab1434e2f78291004936f66bc8d0b054e36f285cc63b052537de294851b0c76112c32c4b698b7617045b48d1a9a03017c02d831096d337dc2bd857d05a60e841988265017a0a542dd852d0b82146c85c835903d607b41288d01029a2da40a785ef05e60a4c35f8310a17315ec2be82d307420ccc13280bd052a373c1778d8f0c2a18ec85ac2930032426634185fc9bef15f42bd82d3074216fc2dd83571bee1e2284bc2a51bc93fde2be857b074a401c68f4dfb8d0a37e616b82ee9bef15ec2b78df58d221d625b4c57d0af2053c5b44df383f244aa68fcd1f0b7e17046f6cb871bc331fc6dfc3ad18c536ee85c82709b1f36b46c782971af52746271847f13a136de31d8da980be0a4a6d2c65f05a1368e1548d049b43344c1548df29b33341c6c58d0b053235e2683cd07052e0a746824d079a0e0a8c6ba4d978cb619ea6b8c4a11fed34662dd85c1049d2d7e6bf8db3052e364a35ec6bd16be35d41528d9896bf0a7c14b8d848d7b35e46de829b1b1502f668c80bd01aa2d7c35e82ed04e615ec2be93bd1b2e375268ccb5f07b2359a35ec6bd16be02f46ea82ff05f20c041ec8d611a76356c6b8813116cb01645b246bd8d7a17045ae8da10d7a34626d0cb5f0af615f49de86bd1789365e2e08bc516ba34662df83ad17a51af61d282d516be09cc1b983dd1a321af46bf4d198b7a170417d82bf029a527235ec343017a52b43f7880f16be0dcc13980d505ee0f2c35e82fd0d860b246cb90971b7e36f431686930d1a528c68c8425008610326cfc12d0499365e18d8d408d7b0b0435e831497bf42d45ef4d4984ca0a34a3d85f7004934e62dd85c11a6b0ddc1274d15851e0b02661c54119852d7e05e80d516be345268fc5c11a3e34a61d583a91709347e2df85c118e20e9c5c94d199af236ec6de8db70852529268ac5bf0b764fac3c44b5f8afa15ec5af8d1506a64ee268acb5f04e609f412f80bd01aa15f42bd8d1507420d641988d670afa15e42dd852d0b82146c12782511a0207b40a680d312b2009268ac2d316bd34062dd852d0b82146c1278251011207b2675c0190bf92da60a691a105aa034a5afc27316be16fc2e083c91ba92d7e2df85c116be16fc2e08b6916c20eb45f54b698b7e17041d383a916d1338e40d832c97bb0e9c5e24a0d8b421ca491847f380ae2fda18cc0bb05a102f65ee8db3017a0d0c01682690fde203c18e81411bc102f605e8db317ba0c641a187f305de0bb45068dec817f16f42e080be941b283435e8de4941b34442de85c1141a02fe06080be941b181c13587ef101e338c18e47f3817a2f741a187f305d234dc35e8d350c0e09ac3f6907b141a0bf46944a0d8c5e0a2c02c83031a391fce6d98bdd06861fcc3f7880f14191fce135860d1bd102f61a18bdd1b6634c468c80bd0fe6283669c831b079616ec2e08d111b8a28346b34ce39a8e04e46f04a0d83be094a3f9c343018a346469c8343005a09a43f6907b0b7a170418e81351a8e04ac17d8053213118c632d90d2817b0d0c5ee8db31a62346418c82ef1a021fb43f9907b1002220c4268d1f017a16f42e0831d025a04d40a08d49018204ac029806517ee365a2d8c66105a102f66ed803b0c2619d468c80bd0b620fcc2d885bd0b760c7409686310982132c3498cea8c6316f42e086308b6316f42e0831d025a16c4318cda31a2a19843fc82d11a9202cca4e45b18b7a16ec26484bd098e338a05fc149293902f66ed842507ea0fcc269859708de367c33087f9059e0b4405f80bd0b6214a428d831d0c6228342244631890a21740e487bb0e5e1a9c35186310951283626486571419347e68083430092124430f840d084a355468f4d01868609a4680826a9a3f187c0248491081a347c33087ed10020b4405980f91a7304b418e4d1f9a72347a6aac6070c5a510c1354d4f8c5a193269ccda302820c72699c12d01f1347e68484451b49346e1278d669a03184430386130bfe009c01680371bb612442068d01205637e4a1e8d1a9a0334042228d549a33095c408880d0fe22004136826904d6000c01680370bfe175c30386110c1a346417482d11b42353c6d4849109e64f8a68ccd191bed33f6134826b0c2234e43038d350c2634cc016803719fa) (q (ReplayFast.packedGroup 6 0x34a66948f59173952ce1e690e9107615ac88791b4a963477c1e754a58e421dcaa51c5532221411e1d588e50a0a411a889c3ab2226526e82a911b293552761d590e90ad64452472c70b07560f4489888390ad62392a4dc3ab29174a7c2b58c1a9ffb0ea48728dc49aa70e9c0d48d531ffa435aa44d055223608842b5929ea8f7152c38e5463a37a1d22a27c6510caa455a66dc70b18fd312666d86e50dc6312266dcc4d0dd2336aa08c3e909b614d259cd41109762ce2a21c0e901de009292cc551031a4962a08c4b9098a2d2a907c53d241d4fee19893d2a7e7147c2998ff08bd7178c2f58658a7a706cc0b753178a3e4c5a9dcce1d05254e760db806ca7231b0c3ca82c89f7f3b3c7df84e31f9145f628e917c9b030eac1d48b769a9702846c08d4a9eb30e9c7ac537188a2112c30c9082a69b0f0c35a932aa5e7155c0f481eb014a0dea8cec53d23394a7626985970f2d24c6498893300494a0e49389230049021e0ca91e4810b021400080868e331c64281871ea4cf1adc993525f8e16167437290fea41f499c38f520983fe4d328f2c377260d467e1b883670d9a0d024a1c93f128600928c6c1b7012207a28c3c0a506ee079a8b6c3c127f5434e1d490d2a24b1c2c1d590fea1f71adc81d50db8e220cf2869c70b0b2e1b8c87f4d938dca364a85ac237046a1484851c5770ba5425e1d48b18a03314742e94ff78ba6147429084b10b0e08c27f9c59727993d661d48b929aab0a946aa4f33853e526a795c6ed27e53c8e2a5920e9c73150494e4e2f8dda406269ac3731a69387613090d29c3700fca31469b8cd21a6a6fbc51d2915135e29c928282c7135c0b1446187ca11826f8c1f521f51d4e31187529bcb06d49794ddb818a3c8a136c54b2821095e12b826c914300d44504da1836a3682695c54d1a5537562a791869b8b1cbc1d4929e9b7b0c941c782cb05e536de2d0918c9b6b14f46c44dad830a4e426d3c723075644926d1c4b509661084a274da1847a45c26cdc4d92145129e25f8415094d365682a85b90e5244340ff850b0f75364e38591e49b17018421e84229a37346c1b84d89a2da15ac3e84d8788ae52526c2cfad1ce211fc7d34d7f9afe25fc37189829b0317bc2f38d3d0cb135fe37486e513b935e6376919f09d135de474910f0e9135d61d283dc9ac315342d191429abb0f9c1f590da9ab70f9c2fb85e70aa213dc8a181950dfd35663a1858a9aaf1c2ca1b4d37820601bc0a8489d9c3634dc44e8f2b054638ba6a5c3e707d2155c2274d47875a1d7c6a0c515043d0e461c8858a9a7f155c1f383e90cae3fca4e7c7370b15272e4e784bb098a272a4e7c9cf097e27220d1c3e707d6068a69ec3e707d202842ab844a9a770f9c1f585ad0d1e126a69cc557291134de70d8e391e660a647ac4d3584e60b224e6c9d9139a0fbc4ef4d3184e60da2696c2d305de0d6c1cc4d2b8b4613da3a9c4f3081d1d2e3a5855d0ea5349e2dd85c1049934960fa91249a3f15742b591669a3b0dc430e8d1b86ce1b3437e4d178c2e1962685c57d017a3022208c0490c3e1042684c08b26d5341e35986ad0bf9340e1ac839c8afb15f46e24b5f8ce617f22bec5bb0afa0f2c1bb85c11a35226e02c9498912f096444d457d912e34245af8d03079615f41ab83811a0e077c6988d609a0f0f2c683857b0b7e16ec2b787890d861d62683cd171b7915f62be857b1a0d3426681857d0af60d4c683c39d05f20e825afc0bd1779225e44b80bd16be00f40238d0696bf02f45de83cb0b7e16ec3c48b5f06a60d7c1b08d089a070f2c2df85c10792340a684c0bd0af615bc3ac836f0d120a02682c04727a533f60a78250912f37146ad83cb0b76170444b8d3b049e0f2c05e85bf0b760ddc579844d0f11225e67e88970afa15ec682839f05f6359c1e580bd1afe34e4683cdb31a0e2ef2682c8971a070f2c68f4cfd912e0f2c2be857b06a60e7468f48979ab6351c44b8353079615f42bd85bf0b820f2417f83a0912f356c1e583430b7e170444b8d251a3a34b46938d09079233f417f830b070a1fb46958d3719ff200433082ce912f341401988971ac235046bf8d0b19fe0a641828d8a99ff0d0c13487ed20f6200417f8d571b35225e05e85bb0b82225c69d8cff1a6a2ef267fc2a505460a5c6a58cff0a3634fa44bc897054634246988d029a1335fc1828d06912f00cc1a185bf0b8209a43f683c920f6200417f830b060a0e1444b8d5d1b12369c6bf87f31a1134162df85c11ab234f46bc83c905fe0c2c18283851aee361c6ba8897100a1e3c6bf8d051a0e1fca6bfc5bb0b82077c0a682529adb0a945de4d5b9b8a359c1e581031ab5347e68f8dd49ab716ec2e094b1049e077c0aa4d5383fe306a689c5471c39344630d82bb00820a025b4c6c50a370ad46db40bf8afa15ec80340bd817a2da46e280bf0a360d846d983db2411146e6d980bf017a146c68882f70d86345a688c51b017e371405e82950afa15ec295852d04be09f413f835306be1b540b78d11053a0aa46c98de519d618ec1798295216933ae16b82d521a633aa28dc0bf1b8a02f428d8d1904be09fc1a982e51a220aa4689829d1b25344e295857b0daa02f414a8de50c760a4c00c8d130bf933ae67582929a3335fc1518d108a3702fc6e280bd052a15ec295856f0a360bac68382611a2e18ec30a82930012) (ReplayFast.packedGroup 6 0x129c57c557b8b3a16e40fa8d632b4e1ca4ad885430b92223444790ef221e55ec10955b18ef62c9461a55a7894e2c94614557b8b3a1eec23a874ea8031454a005541a3562c9a592cb251b0f0f2cabd90590f112c96253877b1b0e2c945ab85430b22172444c88412b162c9a592c59d0dca5504aba83a5164a150c2e4919911221c8444395850e35361e3bd84a71b0e327c8f793f3874e31ba862c4f7218a45326c3c77b094e167c0fa86e52a82522c2a185c9111e43bc88782130e9611ec78444a7894e569c9f9859d2af641646c395af83ea30d46d38c389b0f2c0c2a185c9111a446cab58b06894f129cad38af6894f569c9f9859d03ea1dec61a85430b9222344479055039243bc10980d501ba129c50c815714f2040c54181a90439129e50c8c03185a129ca768c30894f361c22b84a702061a741e1900aab5746ec10955a7ab4e0f2cad595ad8b861e22ad5d3f32a82569cabd90592a85569e9f986e50b3a569c2a195a98b922244443957f0e35569e9f986e50b3a0f2caa083a50ef62c540fa91dd269a2a6428f85330e0e1ad4ad387d50fb24154443871b0a0a304ca70d4e10439569e109821101ba05c47f88a2ea68f042422b93470425550637295412ad20f328eec1f50352152c8ee5569907a1414ab453f3986e569c2c885430b92223c87783cb162e07d48f7937904260eac0b8817b01ba328c54d8a3127e64d32ad3d57b20b2327aad2d21b07a5561638392eaaaf75614abd87011866568e3728f10ab4305c40f4558d874a4baaac2cc9b2af755ec380958d0dc6135c2c885430b92223c8879584ab3f1dec58c501f8a7a1ba480f52dd81ba4b749ff559d835205ec0fa859f2b2744e4a35557bab2655ec61955998e160eac3919114aaf75664ac986e52af63264acdc77b19395666ac98c9aab2f0284a21815aab275634ac98c350dc61dec57b8df11871564eac685970a7a36246c98b190ef62c52ac6d58d2b2556561699458ab2730dc29e8b17203f07d480f55918e424baaac7c37d1e05563637493b0ab170e9c1e65589862e0f42ac3c37b2349498e25d9262ab0b3c8423b874aab070e9c614558185f60bc29f6c3ef27d933d61d58cf4aac7115cab1552586ee54929f6c53d0b2e13926e5c1b72a3136ae6e58dab0272350a822c0a512e133d638588e50a0a411262eccf527da317207dc2e501f555fe383934ca2fb45f4257557d88324dc2abdc3ab0e1652741e68505265a20f267ac34327da1ba467a55798dee1bc42fe557583fe0e9caba850521d155de22b81092ac555d61d381ff079a43a4ab4883ca69f14f49a755738c8e1b5c38b50058e16446ca4490050ec5489617782ed0cea4892822d0450e35477e1d3912923be0f32ab8c39f2adf19c42365013897a404aab6d0330b1555ae1d59272aad3221c965556787da10c2ab2c6e31aed558e25e84a8aa9f553c2435351898e115c9a855618e1622f2aafc6d10ee542f62a690bcaabb154c20c844aaab709cc1c0555984fe0bba855c3e92155555e2138516aa5f1b94a9755558a9a511ca8d55538e1652729bbc4190aa64ddca5152bd8a961c2c1d592bcaaa31adc362500582061a74802554f87da553636b8d60aa97195c36255498e461ca465455478d6a0c42aa2c4572539550e1d58ca0912f439c63647f7912e015c3fb548b874e31b20fdc6f5229907160d4854b0b721c2c1d587230ebe522c47588ef118a1f243f4871b21ae071437181faaa831674a59548ba0aa446ca4546898dea1a243ac553fa4c2337aa9ec5e92a7717e437f5539808e53a29a0c5e1268154de79c8f9b068a3b22a9ac5e70bee1bfaa99d0d5052554c62f785f70e2a50426acc5f70bea0fac6ac552f8dc6316a978c53d25e135e629e8d7894f302840ad49ed94f201ec4f6552da2361d8a97ec04f25f954ae385872f075a48f2a94c35f2a4f012c14152bd8e36231482a911b257a306aa92c27306e151f6a3e8368aa4705a419f5521a0da3582a8fc6c90dfe54762f08714aa37153485e92691a55546620e8d9aaa2f097c13182ecaa2b31b41d68ca0aa2709cc176551184e60bdaa87c16906aa0cf2a86c1690739542e29e91aeaa13188414155078d961d0a8e0c1a92381541614682c28bc7178c2f986feaa0728cc1d68a22aa03016c0534d778e4635daa7fc049210553f60d4935c9aef35dc93954fb8d9a5312a7cc61d0c3e13f2a7bc51f0ee548262dc9208a9eb107422854c78dca531aa79c06f02b153c625d88c8a5ff028c97f54ef8c420a1207dc0c501f550b6372942ca9db047c0ab54eb8cea0bcaa74c6250505539e33a82f6a32b1c2c8ca54e58dae0c941b554e3884212daa70c103201552d638594b4a5171adc94554df85a60c3aa6ec64b0b2e0fbc90750cf8e16433aa6dc12700494bd697a82c8a9b3150c2c886e92501535e64280791461535663280791445534e80a9128a9a3141c25454cf8dc61b9461954cd84fa0bdaa65c6751a594bd697a80a8a9930dcc1ee54c78a861724448888722be4b32238d10f2046167429e86e309ca11c494e5281898a0fbc94085c6a98b189437f521da43a4532238c4710e9148762a7921ca98713149ec543b8bc650eaa60c25f06cd52fe3238450a97b09ec1b854bb8b221202a1bc3ad286d458643d9161090152e684981e8a96f46f438c54b5835247627acc3a718e1))) (q (ReplayFast.packedGroup 6 0x22644208891110e0f4c6b6934d0e0e4c5c38d871d06ee1b8c5e683170c9628b453c8c809adb05c42a1819f0aa24d3438393170e361c741bb86d7229a13ec87690631ada3b72893c16129612afe0cf85432b66223c8118593157e05c40ca950b16252afe55f865d0a8656cc4488887269a1c1c38d86e316252afe32e85432b6622644208891110e2afa876c3c32b292afe2a883cd074a4d34383871b0dae56da32ec19f068619746fb8abf18d61b8c2a195b3111e443c2c9874d0e42226442083cd21da563255fc19f06861974584937902e2164c0fa85432b66223c8778213113221044488887221e37dc1e683a5157e1b5c87695910e992afe2a8914f229a319c2ba80dd25d6288c383931b013e1c740508bc50c9631920e2cdf7033e53740fa8abf153232840d4854b21ce44ac0e290e918da32640b883a5269a147c6099595283a3bfc1ab914c957f53740cf83430a8656cc9bc865d112222640b8888710822afc5468a9d079a0e949a6851f0e0e1c6c36b86e3152e4534aca8a7c957f16840fa85432b66223c877821311322104448915f111a41540cf83430cba37dc1e581a924260f4c10e90d7224e1e241d2810300de2afc51186b506260b4c50954dd9bee2c5452794dd1632150cad9889122be21ec0b885432b662244443934d0786147c383871b0dae1b8c58995b7a29a565457954dda9ba293aad7c21d038e040ca79559f8df6566620184fcab171bcc36a465d8a8656cc447910f111a209482a859303fe1972544c1f50e523c84848815f0b42562c8ef88390db22094196838a82bf057c0b08a88a9bb439c5844df7ab3237da9c9c53d2725483e2ce8c889e431f7c47187d5104a41542d081f50cbb0e9c39491291b2a44341c6822107161d3c36c865d035a02ec8434df7ab3e3c842aa9165033e3c842aa95af0a7a1b8c0fa90f702e216643bd8c8f1bee28cc06e82130fb21f7c43b88e309ca1d2c23b8f089bef47945e994dd190e232c05086471bee112c1f6920eab5f4164acd558f87865072a58c7c3103d3c86acc8f20a7671dec54e5245a1de443c109874b01aa491296dc2232493040c0ac519d874e52c2790c77b20b22a7458c81a91b6e327268fcfe908d933c6a2380f899db1004849944728120142672c2131573040c06a8156902f061c40b832c95134924886448388ae4b6c24141c590f644dc848419f833e071461b46818a860eac38581a92936347c44695b710d907160cf8681038a55ac4779141186a11662a195b2838b1a040cf8459038a15548b28c2e92fb1664a8541c5833e41640e286e31be24af452641c592fa071454446818d02067c6728681033e2ae4510845918a6496c82c8c4f0e0254bc79084c12b1e315a55cc681033e2ae4672cc5f0b2656bc5834abf83ea084c55dd14504392ae63408459033e314ca4b90591516316c0d48db7160d067e34083cb033e1e22522c64b0e3109b61fc80a108a5067e67685a529661a0467690590e02496c1368abf233a444c67c8ce914921ba40bf80791d7238640cf92ac84db2afc34093b30b4a416438094b324b6416413695c30dca3c8455c81a91e56291467284c12b1e33c255cd25b13de2ae42608abb2b1f1adc80c53b38d021164acc8c8e957f1a0482c95c519da525c55f519d8e020f2c9d9958e957f2afc8898cf9203e2d6a55fcabf203e2972676d5c50d02416422c8ced19de1c2c8ce88c7204647e45a255c5a0b21b943808f10ab870eac8ca5323a3424c8aae0c78f17ed3fc62cc91288d033fc43408c36ab7f03cc0ad46819fe21a043bd9583185207fc61a85931c4a562aadec17126f152c639494b10e9940662d290190e0956ee89095b2a96715542e946818e7a3fc422c94b30dae30bca67897712e61a02a59c77b1fe252cc61a55b9a13e162a8bac02122e947162018d609fe31dec7f891c52b76327a8e2cff1238a56e436b83a70ef632ec22c8cb10dd232dc593937902e205ec8a78551154156e68e28ff12aea31ba973d2e7112147167f88459238a1b5c37495b8ab7747bc58b55b98e7a32344d789b319361a069a685a90a3e1c44389914308061abc2fe86812b63119416f8672a38b3fc43bd8459238a151c64f8c8d269a14bc383871b119e1ad48a09485097e1c1464a51c5a69a1c44383852f0a3e3fc422c95b9238a323464295b1193556e67f8877b193d56de2af85c89fe31dec3728b252aea0e947f890ed2b6e31b2ab4c7010b0a15d499984032ad143b63838c6d0a8643b4ad955b7ab224662adac5850aea452c1fc93332ad3187424952f38e4246627f8c4590ef61b94aba956907964bcc2a395a7269a147c299852f0e0e1c6c46388cf21de4504ad98ff10d6a28bc3828f090982324a7f8cff102e2424458a455b8ace156c8da55b38b261722ad4c8370fe94bce22c877b0dca55d4ab483cb2b4e56a49a685570a6614bc38892f32b621c04781837b03b64cf2ad8d14b07f21bfc30b8448a78f164c9e355a9a966320aad3c3cb2af70df477f556998ce322ca59c5430b2656a29e3c543278d4b2e41e8d87910e1c62592c6e5079a20f444384a72966157c87444a78a0a4b2a22dd56921d111666c38b25186e1dec592859d2af62c0c2a185c9111a223c82a8825221e129c0ff83a70e523654886912907160e3422c845b035a1b64843c32d210e0b42253cb252af6) (q (ReplayFast.packedGroup 6 0x296c2c886f92296295a58fc893248a472c3408b1f115e2c6258fc5430d0206a4448915f10f62c7c96d938d272e316a96dcb0702fe2d5258fc543010e2c7c448915f10f605c42d5854f09ee100486c81a9038e01bc446905525b64c2c0ac815b074a07cc060900901fd4d6e13282630731491644980872396150c3409245251a22bc7f78b54a51b150c340888d112241548af930b03ea2c62922c1a90df242348a5817110f640448af8b47112252ea8e5c775010d2c7e8738b1f0352472c9c68b08a3972be4ac1921299cf1a449464b1fa1ce021c67394bb115e3fbc58f8b230df2452a673c5431122457c43d8171010e42340d48b09272e31aa590c6f923952ad659084bb163d224e0438893156a06a43ba955319cd224e9228893115e2234448905522be07d4548930b835256ba922c5430a962ad2449c08714aa1a043ba8b3e88e3047c985426da082224a043c15f18fa4f34238950b292e021c0af8c7b03ea1b8c2cc826d1fdd2aee394935a84db135c44783ed2489021e0af950b18f211c4a4b815f18f6021c0af847104da4f3463985470b4207d4ad98abb111e0dec877809f2292056a043c15f08e2525c1368c730b5215440438195229a31ec36b854702be56cc4488d870c962f1a136d0d90326065413651618d260bda136d14b04da458430b953aa35f16f4231868b291e40cc2c58119213d45862a885a909b243641fc80a12b6a0634225852921563fa4233916088e3057c2388c748e3f044c0ac44718e3e46bc0af877b18f214f43718cdb0b722c2c0fa871b118e11c43918c7ea503105425c8432a35f416438fc15f18f61c7c0af950b18ea150c58595b32502223c81185930a86155cae38171235e31e2940c5430b2631e4371928118e54c061898d3780ca0a4a30ec61f0c3a450a55dc1f51a6e057c2a195b3111a223c448905521de221c54793010aa2027c98381ef02e2069455d8aeaaacf05c487a471f8e3e4f340af8c7b1a6e057c2a195b3111a223c448905521de221c5479301013e30ac2d081f50dca084c2538abaa60316840fa837b2ace02848d29301228d559e61586e5178e2914639550b9a6e542a38fd3cd02be31ec2a195b311221f844438d3702be2a3c63a8551010e06545e395c718e61314325871f0e3a1b5c288956709f5571e44790ef111a41542d081f52b8b0284ae1d14703d24c060819300ab6f01140cd4d3782be34dc63e4ab98b3e07d43e487cb20aa43bc10e8ab9041d564689b887a9a6f4f340fa815f1a6e41648958c789a6f34dc0af8c7aab1b09cca2b51bba3761d3a69bcd3702be31f2abfd44305d934de9e685432b66223c87781f51122457c44690550b2634daa85c15f151d52c636b84fa9a6f452469b53cd82be2c2a69bc1f50352071c69b821ca6fb4df49d64bc18c962f0299dc09f02b54c8e34e92b2a437101424a51678dc648fa8b0c3f90929430e03390c29adb164c8b342cf8b2645820cfc05b0049057e0cf815f1ada0eac167933b264652c48e18c8d162e07d42cf93cd146203741e7921b04254f368e18c8d0aaa0ddc82c91e5013e326c0b881ef0a7a0694298821f0fc6408c9e69221190a0fb42255323a6760b3c6b683ab02be067c99191c3191a2c5c2cf81f52a1628c406e82130faa522409c8f08aa1707d42aa91e5013e05c40ac815b0ba6040c06a858d29121f5410754dd84e60b4c16086c305dd4c8e6b6870b02be4c8ca4e54b191ca4c8e0d48a9a91ab03741f788d4a38715548b250058262084a5a9cb53167a0fbc5a24eeba3562a82167c15f17a24cec6b683ab0e16057c16783d1208e20e4325911b291232143b19005192a128477b42cf82be0c5c518933b02be35b48e18a9b2962155482c85d3070a35b41d5815f033e15d42bb89af1366305458b8c9b05a607d4269853d07420cc49918eeb059e06940f581ef06b2468407482eca64730542bb857505a60e841aa83e30aee15d44d789b3182a0b4c1d0835305da03a49919442a963057c6b693fba35631ba9f0d3e1253d4cee6b687eb8eb6145e1e5878887c7081c9fd42cf84b61c2c2dc821f10da1f943f5872d0e56221c28b88f1059e1c6c38e83e30ec6202c30193118c5a228a8efd311092935b66b6815f21db1dec6514f2187023bba6b6cd6d1bef057c64f4d6d82be328c2a18df7157e35b26fbc15f1ada31bc6fb8f2126994246ade93169e431c1c457889910822244443854302be067c38e95bd262e4c6c1bb8bd10c96321405091f3146137de2a1815f1bee2afc58b4df782be150c6b688af1122221c54d8c6f03524e5c90990110e7a326c1d2817125d6147c383871b0dae45348768c149adb057c58b4abf874e520a0afc3cb1bee057c3ad87889513022432ed44302ad07162cc86e32251057e6fb865d194219740e28df7033e2afc0fa815f02e206543e1d33b1931057e0cf83431bee071432e8abf02be07d43e18c992afe1b8c29e85a123ae1c6ca1883ed118e19d4877821301aa11fc24b8c8a8f87067c1a18df7038a197455f815f1356269c2a887c3033e1bec544445b88b60f32544d34d07864c5c8c8835705be0e623e1d14d21da304a0afc1bf291631b40fa87291e4242440af85a1042600c454491df103e1b8c3e14abf8cba37dc58a465d838a37dc1e587890b262afc0fa85432b66223c877821301aa4de40b8865d033e) (ReplayFast.packedGroup 6 0x4f8c362862706120b0a6eac55706f6481c0f7853126e201342254153884e31d467381528d1316ac6f0415381fe021c2d595af01424964ae280ff1a7a021c2d595af0142496426c8557084e0dec0f7852d0a6206dc228864f0d12337c39b899102a51a2607f8d3d010e16acad78dd50142496426c8557084e2cdc495868912de054c58d46898e1616442a194370d1254aa6f0d5672299339e2138c7b19ca165467385470b9222443f08887084a03fc0438a63084e31e463a9279098a05c48f28bc70c964864288871c99cf109c63d8ce5157256d407f4cdf98fe48cc6314c4ba13e4aec0124bff8366062c0f446898c8e12ec8888b2e81ff1a240438781084e31ec625808701fe16b4672842719ce337c36b8bfe99bf1f3c44790230b2a152c63c817d09d1312e672854b035207d42138cdf1bc2312c0bd887b0f921f2c82a90ef043a040c0ab80d5041937860d4938d1855337e8e581a901fe109c0438cdf2a7e339e8e58ce5084e37849094cdf8df24f82653c1a9243d03fe043878101fd2ae62138c728d13109c54740ff884e2a3c6728427219e472c07f95bd18f6152c67284270f9e223c8118c7902fa3fcc63a40ff8a9606a40fa8427010e339c212930b138a270c6658cdf24c2329c07f8c4b02f621ec89a9145074a022c04b909f2012302207fc7370b5606a437c90010d121a4407f806f012e4cbc27e81711572070a07fd10302b2056c82492ef01fe065c27e4ce78a9606a4213808729e6332c66f8cc524c2028c65395c30b561be46739000a9e706a4213938d185607d40d487cf111a415410e8103010e16ac26c86f929e61cdc8008d0b0d2205640ab80971fd203faa79c1a90f9e223c8778427010e53cca8555c3989605ec43d91458b3e07d43e487cb20aa43bc10e9145041d53ce2ca81f523524232867c1a9084e472cade94f317ce433c66f553faa7e329aadec42719ca152cae194f3199633640be95bca9e7152c67281f503521f3c4469055043a040c448915f29e6071aae1c087084e33942a5930b19963314ade817102f6423462555bd83522ae443d530b8f9e22448af888d20aa152c0fa930aab431b5c9b6447388e64a72aabd14d09fa153c836550b9992498465254bb880a13f2a4dc82707194d2630f9082a43331cc90c8c7899cb109c58548938aa24c9427b84050049109e44984272692339404391cb0f02027c0fa949b21d20f340d28515107e450445795d319421544ad0928ca93707d41d59543187216544579379203e22344478171193a415487785512b854a3688a950b0799224e21395bd19c91d4e07992ee884f021c3c091cb2692224c3a9842729762a62213d213084e32823a9c3ab2a862a7494688ae84d718341354563809a1d4a213c1a90a8e16e438583ab2936158c46287c90aca15ac213871ca80338941e753e18b5a2ffa9a4c0870f022c5404387752b9541d646293e1119d109e86b929f084e4d22143c31d20ea0a1a99bc8370ffd49160b8913a99cb4914043878119ca2f3a922d245115e22644208ce5010e1dd490a8bd2a66b13dc934914c916b216c45a524595c2339644985470c9649140fa9131010e1e0444985470c9649140fa91cb2a861654457888d111e224482a90ef110e1c7428a8ce5043949263608314a26344c41e65245810e224c8e587812b8e2c5432585471c1e2c6291ed335107d44c687494011079383e3858c1b0e3a157499b4c1b8e1648f2436c3a707562ca22b1c1a90a8e16e4385949b075621b446287c91836158c38e90d72aae1f9245cc88911712ffe34790009127224c3c080869127224c92292492b9a472c5ff8e0f2b9e574c4d380a1010e16ac92c95af22615716050865728e244c62ab80a1288a29e499e80c12155383e5ff8557014257125ffd5d5162a574c0fa80a1240e05c40438dd50b5656bc141954306f62ffc8d28e0f1db60694151913097ff554c5ff4153804a427c7f4858b019a054aaeac3e3010e298c6a589a71a7302840ac8d3902b6044c08b922324050f8e0c583e29a7302840ac811702b656fcacb80ef031634e2ae9cc992ba3407c61a55cf962a57369248893239656d4ae5d5c716325726abd83ccab8f0eac58c557b8a8655eaae2c377234a14c499e55bd86ee3bfaadac8af111e43bc44690550b2a56f40fa85572b8956be2ab819319d949269248c82ab1f46a48a6557b907220fc9f0d11b22824f82924d1cb161a321c1d591eea48b224c922924918da028458a83a703fe155c87483cd034a20ec41e81e921de221c0b8913b094e166c2cf86d71932452c6455553879a1c2c88a950b907643bc9005249912649142a191cb24922afca9d858f0b22542aa9dc8c31631542eaba91ab0dae2d548a58b46a4932c2445780a1111a31c41d59249291152ee0fa859527993d661d58f58a79b38941e652459906150c6328abf1619224e9228893010e169c81f8a90a48b06a444980870b4e40fc9228b0d25b707d48745245810e169c81f83ab0eee321a58fc6d72179224eabd8b1f11262a6244bc27d05d9224e4498b1f010e06a42a588972a86328458a949b03ea1f2489a8b6d02e2423464c4c5b853a1fca44bc893163e225c0438b151dfe304cac78355211a3ad40be8c98912f2c7c44b8a98963f55ec58f8893010e316c44c884123960f341d58a9c98b7150c4578fef0b92))))) (q (q (q (ReplayFast.packedGroup 6 0x2d0629e84e910ee237464f912918d92ad612280a103ce56fc00b92fe8fa3005c12280a12b7e1f4433b92ff03cd1f4612280211a961f440db81b32b2d29e62c785910b2a2d023e8c2450fa203bc53c47d18fa21a3455a8245014246941ba92110d8a114c181907905dd2ad632987d1848a46941ba82830fa20bbc050855703d2005cadf93e301421b0c22947d1848a46941ba80a12b7e155c0f4801727c6068400d84df02ce57ec06a82832afa05c42e182e926e2114c29486470f0616bc1eb877d286a515c16b846d0b161c843e88543281e1c74467914116f6437c55a93b527ea2c025bdc54311922c3a3e8c5950a86270c3e890eb2c024fba3e8c54316f62ec437288d90fa22ed2010c017048a0284adf85570bd2003c01090832b960dd457581a103d12bae050855715d5572e0508557204e2bae298844a802f091405092592bfa29e490880d50206580cb02902703ce572c0d28171002e2bac4914017801e007400b8942ac0b0914afe837512e617e4131825f0bd2099417786910dfe4efab01c2452bfa41644d355fd9a7a57f2875c54321d5437e5a284bb16992bae0fa90df15d557f6050824524b257ec07795fc97632ec425d8baeac03150c2c985c71122221c38c95ff8dca2dd2afec24527ae4842afdc24514f14f1e37293c6abf3150c93f5185848a02848c25389848640fa878d5c5028b4e240a24eefa1e242f276dceef1db557de3858c38abeb405c91a55f3808257c630d8282a80706d411e9402a97315440c994b8abdf1b3419d55ed836a50fa93bc59d01ba49dc9d6552786ca549aaf5c6010c5e10bc32655e983be029aaf3c4c325d157968e890bcabc747e40c2887d0fbe08328f3c55123cd33b62a78cecabbf577caf0d11d1b89577e2a185cc8957072488d84aaabbb152c38d55db8b4243bc8879235163e44a2aecc7d511ae48d48c08b1f82e22c7aa2fc5510b52517c8a750159fde40548c055d786c253a2a50c2a52941575605a80e0aba7017c15680ac9e033cb479f829f1e493aee75d83491e813bbe77782a51e01573e86a9352ab9b0edc1be55cb836a08f481355c7839241544ba55c58b2213242e555c38b6a164498e52bf82ce06620a3c4cb028d3fde08d823902aa1a540dd94428947141c2518796895712b42558511257d047608e8ff7048615cc2bb84b10a6208c2973c6b725cd56f60068009067a17b414954ef85ce53ba9fac54327e956d62ca85c89ff705f47fd54bd83fe0e9c11048cb824e52f23f3c1c920aa4122280c7e7119621ac28084aca5d3164c2e54f59a5d20df2694cf591a513fde1218ff6a7b714e49ed521f8a72487a7f9c53b1fe546362ab918ca2e7151c8b94ceb84c233aa79ac4d91e6945de2a39176a59b152c9664da78b26369a6a4c1691a9115862608560a63f151c98f4847805e211aaccc593116d561e2328672a9a7164ca6995b2aadb164c93c4d4783fe446c82a872f1a8d559e1d58c9ca90b132ca4242238986172c111888caa7f1b0c24b552d8af214d22b2c56510fd4cae1e1932aaa57415488d87610ec615ac6a04bef8d265052508ca1100f22fba9f3d3e72b320a12a85c3eb07ce126aa79c7230e9d3a6e730813b1d35538e26f84dd0679034e16e80d2a97b118ca71525386e652f2167c545059d088e0e490550212088c110851324a5536e2a295b2a0eb150c83a54d988aa499c63b51cb86ee472aa67c63d0e29530685c8314a677194c99d40fb808e03eaa4dc6c1062150de82582c8a6eb164c8db533b8c9e17f299cc4db26e94cbe3498498a65b0754163530baa5a223297cc59321c51c0e26e8702a05b0424261902ca5ef0994a605029812240a2973c11f23454b3e34c8758a5771ca42c995b324f340543a7484ba99e326c3748c368f831f04425521f8b1e139290cc4df09ba0d02903c28d2739479618b8bbca397029481451c78cae11228d1c4630965339e26c85bd08c6523c673517b8b7a471a8bcc4c3021245160e490550ad6159c97c4405880a13da888c46324cd440e86c914b02e25082867c12329b5412608492f70a2612b2812c463264d051e03c81469a73130c2c885c7111a41540e48cde99cf1a2cab64ce58bfa40cc8bd4cdf88ae25d608492f891971f9c82a886b111a25d221bc41f0969109e20c847084db09b421b4153897e4b9ca43408781fe054ca4b842718f6109c04381530eea336c34788cb0a8e16b466f8ce49573526c47449c38b2a4ce4575492ba34613a2465cce702a603fc04381a3157202842ab892b13864fc4a228657267a4ceca3883fd07f6122c46585230a52106c20e80c9259d270e2ab80a106f6481c8d285310366112c1fe81a0925703fc55c85570142021c0a981a30d1e339ca4b842717fe24ac3ba9025138634e2812c42719b6021c0a985ad0a86337e2ca8cdf0b92400444886d7265924ae07f8ab90aae02845ff808702a6068c6738427125634e2673c0ff0aa2021c5318153157202841fc844b0a6207f4ac346898a4e06dc8bc415382a6021c213878118f5054e2138c7519ce1a242e18153084e536463c4de1a04a3fba344c42718ea170c0a98543084e13142c885c7111e2244877888723962c2c043842719b603fc2a885430d12375636b871a99cf109c2e18ce71855054e2138c7b23962ae407f8ce702a602846ea93f1288a195c99d88cb0822) (ReplayFast.packedGroup 6 0xa0ab49ce21053a3c9ab48c26304c2046c1de830ca2db090c8b6568f8f023052b46c3ab182d5a2e0949284ac1305ec2cd9608ad130c0c257568783525272b42c58709255a0e0bd90f4ad030b2c1c7567fa3f63ea2b3ed6712b8959ee06e95c5202e0832b3cc19509f559de0da823b22b9217642e8484aceb06d408d8230a52b1b9c36d9294ace7037443c55cfa102573ab38d01727fd4e8e2d693a280431b34010566f8aea19ca79ecf851ebe0a5c79e5137a26e070a88cd11906254b5e01f92d6acdb03047f14b6da26e2db219dc71106751aae3558672acd73d841528f52acd3087444685050b8d339e87793fe83bb16a467341cd83ba073429a54038aa217040da9403297254c49715667803e008c1059338accb185c37e96638bda19627fdc59b1ff5415e2cf93468f6f07d489a47b580b2415c352c10b0f6a1ff2086c6330942043435288370f6d020602a802f0c1610ac97f8137010159861c28340acbf15448a1565d837e0e02b2dc04326ad290623c813d1481596621280a8acaf091c04355a5ab4a0832b2ad2e311b549960be9264aca7418c27d5651a54a129ab27c19521794d661d5952a8a1f23a43f1872f0a1e44321fac61307ea4d6412b564d8a9e02baa37c04f28dd592e12a8251036a4abab24d2750a6944be1d58d47225d591e20a84c10959577e26195dea2470e94891522182fa488207fc24f01fd5916120916cac874ea453f530ba6161f3ab20c0550356070ab1fc6e324f958f608d8115288e424c0a8554f8fb61f7c43188e30e9e1d2c2b3954eac7709041ee54c7a0da4d5c17b52b18b4205eca634395872a4ac2b1cc78d105e0ec28fdc17b23f608343ec90ef22be20ec0e0814107a547ee09f813d07a647ec0e05615918e233c46890ef219a2104b0a563787da10cab0ac17b041a58540e0563583ea4ffab19c171041958c69568e48ac5f166c0be820eac5b130494b562b8b3e037480952a5a54a05c40e0562983f24ffab13d1d1229958962d5858a9b4f07d46d35623a0aa4d52b10c7d521de446c447875f0a061722b0fc1b507824abab0ed5ab21c521e62a386e310f1586e04d81ecac3346a486c4ff187320e7c1039490942f285c45747c78e52134c37187c711c23fc29a3c1f501ba12f49a35617813e07b2b0ac13b07a545b608d916cac2707fc6b647fb8b5a1a643fd53f98b5a4fe2a93c6252a4d5846102873d078a0e7a3b1c70b0ec5583e325870b21d558362d483f9092512de1e381290ee616142c484b70a6208e2b05c5990dc6466a872c72321ca4a7aa71d4e31fce1b4c2c547d78fae1722b04c6e925e1581e16482c704f20a346255121a2421f3ab02c12f0385580e0b890bcabfb030c07c4b7fabfa2dfab00c26504c60e8a5c0c15f140d2dfe5bf8b80abfb1b943748bb2909f398c0978e0c8103213c3d2808096ff1b8c5bf4d1f9a3e162aafdc26104c60c42344c1b30d11572e1d581f50e46445428a90e8a2171b8c8c0910b12f956fe1018230a497492c76455bd9e720d1c7cd524ba4963ec290bc59b242d565e15990b8a317078c0e8853490cb168406e94f311c21f74432918aa86f026c0c88279286d55f61ed8ef0a22f121488b875083e31ca40f854f9840a53e294cc543253148f691e83cea9ff1b5c44a528fa51e17f2a7cc3c1201144f62a1913ca7c71c2c88a536fa6de1dca9e7c52709be15fc11c84930932012497153b58f2620220a9c541082a054a9b3d093266945ae2d190932a35426e07680f50049232625d88c92b8622325afc23322d608e2559c3e126cd22ae84d88aa948753e427e914d0922153c9774a1189b613742bf858116bd27b64f68a1100fa01dc52149ed93da2aca18cc65f06314bfe23b842b07e548462508cdea4071284266518d8a423e8a8c4cf05070e3bb286fc7d31a95429630c94fea0c356f4141503f8c763e8a813c693092d3e8e850829300d214d27a7c3b728393cde830827097bf11145ed426f97be09ba688c2e71a213b1e76e8ef1052e3b8a75ecec71d7a3d3c1a48f369d8f3e8c76383471dad3e8e1a583451f4540760998e629fbb004c00580a68f8300e43e04ed19fba00dc01d8ed09fbb3af401c8f449af31b24368836e830f05840c34d4b8d8e0cb266fc0bb0ff204343da880898bb1ffc405828b000a0b425fdc5c503ee112a5fac3c70d7604a4a2647d1848a1f449014bdb8c3219625d8c54923112d062ab90ab004a02442254aeb840208c255ac1c920aa07d466f44838b3e42f46b0817107da120c10647c1830e1f041fb404b8c464bba010c35d1fcd005e00b8b41156a0f5ca0e401796822ad41bc8d4b06ea008400b82450142155c5d8804b03d22bac83c93ba8097091400b8021156a0dd41bc8d4b17622d040b481a100964eea5d8c0ef214a2ec25a0cab50fa22d041ba8bc38f0e30d25a0c24500422ad41bc8d4b2bf62ec40b880a12b7e005c3e880d501de2f0c5a08c8b0f0a40fc2c68c89191a35e46334bb18142155c8c681e90366510a5a0c37506f22ec45ed8779193231742cb8b4097b74f0c9e78c98976302842ab85bb0f0a1c049b88531083a2f6c64d86e517612f6e3748bb097870dd41bc878717f62fd45768bc317b6165c0c291f903f240725d8cdef1ca23e54154829d1fba3db49ee8292956b008412280a1204e06cc0db8ab51a96565a5bdc3b707b9)) (q (ReplayFast.packedGroup 6 0x16a488790ef03f208440be93fd13b9165e2ca888f21de473488783e713ae25ec394923f22ce4eb491a86d70e9e274c06a817109f619d42a789c90f9a256ca8889688adf22340fc8ddd2b861df4843456da21e43bc2ca81f90e524eb4464874f08fe375a23ed6a90a920f7c3be856d07be57b423e454993ca26aa23ec9e5135611f41ef8549124e15b43bc899913665aec8b389a28adb16544a188c3137515261ef80110bee008c2f3823d0a9237942bb87831ab61bf4b5484e7034235fc91f8eb913ba06144c144e786ea0f7223ec9e5133611f40ff84e70a8634e447e44e7926a415c482447d88fa155c4f283df133615b447a88f7120a07e42e08c1d0a86139c48385770e52356c46484d3145915b62b6847d0aae004400f846f01f227941ef85f70bce15bc49a894f01ba17042738577183a356c37e89e113b61b8c734456f88fa155c008801f1336115c1ef85b5004600642a194f1111e43bcb14891f0b8215bc273857703e64a744988c191ab5139e27383bf877e37922b7c72f0e5224ec3bc89368adb266c4f283df047a5abc48f894f0a8659c4a78447d93ca0f7c4cd801f003215b411e96af025611f448f88f71296253c06e84bd0a8e49dc68989511832253223ec011003e11bc07c845707ce23f425e81092b8e3984757888d08fa037449688b7126915b64f2899b07ce007c00c856f0ada08640958d3f120a240c25d90f88adb15bc4f283df133614f426987830efa421c2b688f5120a07e4464456da10e138423785af0b2e14f42698457070a16d426d84bd13b217046ac81f30ada23243ef893513c203749d6456f93ca0f7c4cd8011003e34ec2a88d530f061df46ad90870ade139cb57891f1a4223da6a9c99b003e006410c812b11fa34fe25e93309a77004400f846f01f2276c4998a2d097648ba60cc9e513360f9c2a885ab09ee05c460e88f7097a306260ec3df0b8206d43bc953098335abc48f894f01ba4eaa4f2c78707bd276648f88f7129659cc4a8495793be1b8c4f24909857254a2324c5750ee515261de83df87be26544cd89570a925aa40fc88af0b2a223c877821102e2192448489a31a7a2762324c3e709ee13ec2d586d7247e26ca2a4c0110046007c00c9283135619243bd854892c31b8c60e46498ef619224abc5570aa6153c4d589098022008c00f8019250622bc44790ef121e29fc4d1464987ce00441f480191212154c7a086492d7124268d589e28c930f9c1f485530f02112c324806f235630646a989df12ae168c9c4454983f246ac69f8d3d121216d44f1878101ee59e44f28c8f0a92277a484cd3b0b2a44f448489611abb0c5c50b4d3b91ea577c49d48f3847606d447949d588ae27524ecc58f03f222bc8b3888f21de084c47e80d501ba0f9c1f589b313324fe44b349cd8b4248d43ef88e3225123ce1e394068fb708eca03475f8b765ad2273c1b52a610f7e4ca899b07be265c27396a88a93165c22b87c689cf1d7c3bd84e70a91192648b85a10fb515262fb83850bea1e043a185bb07ce19242d28d5d2cce1b0c1218f071e1610a478444e78ebe1dec479854909ce46ac87390590486255a479c77b0f02167c22b908703f216d43ed82470aaa595cb3c85d30aee23cc4ef87c713c923ce22b85b51b8a23a494e967512991f6e1f38919122e0ea438592b921fe553448a44e7a356277c2cf83ef09cd1d7e3bd80f70ebe46ac4ec475f81ee23f42cf81f907ce4ffc3ea87db2236218c6e2962b139a34ac0b8870f12321e04b3c470f80f248da324d1ab191d03de1f3801107d6007c07b43df932e26544cd89ab0a8234ecb5481f90ebe26ec2a094f1097e1644446888f21de07e4109889122be1f84887885f082a0f9c1ef88f30eea26cc394923f239e459c36c86e10e1e1d3c36b89771346142c284847f2c6a10c4324890e8ebf53c4446911b0e5e0ea43af85091191542e03d8e489a7726644cd89ab097e1504b5481f90b2a173444790ef221e084c06a8d3aa6334c6433d4d3b9a7626cc2ca872922ce1d3c33a950b0b52268ab5ec3c702360c4a813c0f3204d5aee2d48d5aad73029c22556b78d2658328dec6e3272646f48c056b5836a5ace2aa9530ad63090c82c51c78b86093a60ec74d221e307207bc5a5092603dc24a4f4187ce0fa42a991c681ef1a4c07b4ec5897e240a75dcf411d8a0d1c75d55bdab7a3ec2b57c1ff03f2247ab56c3bd1bc95aaea058a2c8f4f1ca42d093ad246a1d3c01880b701c21e9c6d24d21825a16d423784570b3e4ffc06e80f90faa34843dd50878e5e1ca44f249438022008c00f801912851c3e25d95c3111a4ba21c5c88d223620940fc83a907160e343b0875f016e19843879086ad530044011801f00324a0ab53c73726715a96127815e95774e4c3718abb118d4ce62e08205267158fe2a1963eacf3168c6ad56358aa259e27a0cec51d9a0d147a055f3857657ca4e5cd3d13951aa687796348b8f16042bd8534828b05142e346a78426050c0f992de8bb71a9c2ed86a8ab23564410656a38b56450a84cc68d21315a8641b880a821b196c08653218f9e05ec990569f856e575ab4ec19521b154760988dfca5031b24a8e86fc90a310541f784572502214425452b9a4e61b8c95c51b3832a46cab4dc5952d331cbc94f911d16f95a5e1d29298ad2b43bc9d64503ab66140c93840d981b2) (q (ReplayFast.packedGroup 6 0x1ca43a7867522521b5c87791cd186607e410980d5111a209408d899f134636f48aa86b50ee60c4c38982d70bfa09fc17b44ad878e1aec09484b70eca4dba22ec4c30b2a07e42e5888f113243bc420821308ba04c41e9445d8b2a07e426185cb111e43bc109910f111a4154a5e8b8d08ba1dd464d91810e524fdc370835d0e9d11763e78595111e43bc8e6913b02e60e2c64e803111322104887888d039215140fc899d13421dd435a8c9b0e52460437086d907a6304422e8a2d0236140464484bb08ae5344464445d8f9e22448af8887111a07242ca85b501ae130c09d90d70a16144c28a81ab0f7612b4a3d800708ba4c422f7c6bb036a0f1c09484b7047214bc937438b8e5e0e2a2bec77d1939157e3ba8c9a8a0303cc34990270d8a52340aa435d8e8e223c877888d104a07e489d93ad27fe00c406b835d0cbe0e3c0c3816121be1ef21aec67b115a22c440087bf05a2061c1c7420fa39e30ca06dc59b01b6060c107422384e60ddc15f40f78abe26ccb54899b06ba157c11180f7115e22444438543117e15f428a918312ee07d4457888f21de16544ca821301aa369c4dd85c30432057c128888d20aa140488783e707864d3428f8d3d132e17bc4cc8e391346259c4b496348bdf0f9cb5d8497134619d448b457dad5203dc1ae899b117e157c111899526f205c46d385c3043207d4457888d20aa4d742be8251043e0e94afc81030a02224444385430bde00644dd934d0a3e14cc383918312ee1ad418a82930b4f0ddcb0b457d810e057c48045018432471c043815f122253f448040f78abe26ccb5480f70a02243c93289a28a030d74b5485a10abe088c07b850103ea0f9c6958d6102e21b5c10887d9110e457c966890e8a030864b5289c481ef26ac4cd835d0abe5aa4111965711fa26cc2d093471332595c07b422386ba5aa42af899b0f0e169c3be8501044626cc0fa82450afa54d44bb88af111e43bc1f38de1239e1c8c90085f513bd15f6a9a85b513c2278c4c085a10e4636d437289db21c635ccb5d88d713aa1eea280c55f0b4e0dd43be8787135626ec4d98223253209146ba4223ad521e1c4d5859506ba22fc10c899b003e006409588fd0a02088c1d2857c8ebf1a7480545f58aa2417a2d3c35d117e157cb5487870efa243c4d581a903ea1f9c1d289bb115e223488d95f9020626cc959857d8d3a0c4c16989668adb09cc825455f8abe1e0c4ca455f8f0222fc39b835d13360fac26d87751356150c2b6857d13761c2c1d586810b4e07cc2af856b03ea162c11193d9121623d42d689ca8b4f0d743ba89ab0ada259c45f835d133626ec1d5854322c6068c340869111fa243c4cc941514c634f406a89a31a26265a2b6c9ab07ce0f7c4c2893b1bc24de44ef817102f616ac27b855112310f7e1d595c88747115c912435d87be26341ae8943040a169c2b683a30be90d8e69583631ac115b62b689428beb243c4d989bb0a960f9c0088023003e00649419265122a55344d143a3928617040da83a32d660d761ae89aa8747250c1d1835d078a309c4d543a3928606d41ae85c107be17d42f389bd0aaa5044a3b875e86bb250c498835d1b4222fa1aec8bf121a266c1ae8241129e0e8c47b89371265253e2618ec4926f0f6c008802303361b5c1b585c30ab20ee42a185c10b9a223488d89370e421cf439b953112ae0e5c115894d8e1645a43ae4937840a0f2c9de938092670e8c4a748f7877208142fb802312661cdc47b4933874635fc487894d12fe24cc95889dc874724dc4868241077208141d18966924f450c1b284f687470f9c008801f05a651641cc83a3124e0bbc176869301f10e8e1f380110bee008ca9a833d03320e8c2ba84fc924f0d641ad84fc921b0ee41f391710a42243449b8951124e13ec8a191b106aa0f72486c3b92c8a0d740088019015217bc2f3890d07ba19dc149865912b222741a9941d050124367ac8b7a86bb22fc102940b06ba1b5c1f380110046007c00c890d0a9e256a486c35d0f06268c37189b286bb22fc1dc83e7129e24dc2a7895106ba2434aca914312d35074aca802109ed0d761dc820506ba502c2a78969124f0f9c011892709ee0d8c1ee4927a36242dc1ee435d8a9e0ee410285430b82266c1f380110046007c00c824112d20d7486c84f701f216348d885c906b6223c42f928311fa2664261845701ba1214a73896686bb05c41ae839d0e7a54c40d29011124d25ee037912c92d3153c1f380110046007c00c895ba29613ec0b8928311fa59ec4cc495187ce004401181992a6a13ea4a7c90f134625362a18927129705f493e49319262250a3edc1b50fb524c649888be926f16acb5349318ada24c4ad649358e464dca498c205078240244b3456d8ada259a496c3c5040a4d3448fc53316bd245e371874a922b1c2c8f1889492270a4c18a45a78b760fac26d85a7139d241e0fa8220920b22643dc8142920719d4a0a48f7867a0e7245fc3df13191f9e9098d6d126d16be45f888e8b2f138c76a456f874a0f32280c59503ea130c08485010fce59a22b6c73d26720f14aca45498b2a47a223ec1710dae27321efc54908fa0f7c4cd96a90f0615bc48b859503f2150c1f39167247e116448a86d7111e43bc2b68211122605c4a30456f8f9e223c2ca85af0b2e12ec2b745afa1de07e41f383eb0426035424b84950cea) (ReplayFast.packedGroup 6 0x16c06a857f09b215c44f0807e85c309e413d828104b20b341388d9d04c6137426d84df0a461494293849d1b860aac322806d0bfa0b84012449d855a0adc6e88d431b9a3634316813111350f5614082cd04e236742918525093a19141558dc2850303542b882810afe16c424d825909b217d415d8de71aa2376423f83d517e605f46b28a7703be370a2fac0d5050216c412c82cd00fd0f56574827315e901fe6f38d0f1aa237ac6ec813b0052182c23f85f5116222cc83387a10f5a228407080e7000a05f403f428184b209c46ce826301aa15fc26e84db0ae219a424e82e71a22194499d9063092a343c6ec8ddf085611e45f6425984e2367414a8281053a09641ea82e70c210f5612c82810d860f5212cc281052e35f41408259059a03546a88dc31bce37ac1a983610cb618cc2d88dc11bde3764363860909c60f84440884d11411846a288d0e85030a046c845f58cb611fc33d4281850217d431d8d7d054a378a2fac281052a0a4c02f8d7d0546343a140c295050236a468785d904e23674140849d1aa200c406a8de71bde370c1a982fb0b6237046a28dd904ba058405a805507c2138c3c58845114117661b08dc28b6315fc26c857113c1127613184dd09b619a431085fc850318ec14082a91bc50a0668785e1052a09c46ce826309b6137c020805f13a20a02166c2711b3a0c0c16643d5852e1e421c4c29f17ad0b361388d9d059a0e241c383d5052e35f21eac3431afa17d46a243899b860d841a982711b3a098c336838906860c0c17e8dc11bde35446f18d451b22058414f8bd71032352a1c4c4dd09b618d430d85fc859b0bf46c8428982623cca138c2710512370c1a98d7c851309c414482cb0686160c2c082cd100a1fc4a56829724320e7c1838d90859b09c405b84dd09be0b321c3c03300623532194c13f219109c61388dc0859b598416642899aa209c405b8343006237046e1835306ae37ac6be8def0b6218446dd42719aa2127401980b704b60d0c0b082890b62201440487f104d209c414a82a5052e17643c980531b2242e46f14289893a0ca43da8deb070e0e241c2828907aa371c1858d4287ab00cc0b08267059603546c882ed1ba635941ea876085130a2414b8d9085130d0c1448d90893b02dc3c78d7d0f6a19842d888051012370c3d680b704b613641b082ab1aa237bc0188161093a376497e846f01c2183e09f8dde893b1b1c1f0860f0f26227c315849c8f6b0ca41c38dd3060e37aa3c7c78f1af91e4614f8d828f1f0ca41c38389070a370c6a88dd302c21e3c1ea8d648f1f364401880b705961e4434e85b1100a1e3c62d8d0f1aca010415b81df13be0c423c8cdd304be0b2c06a84dd09b637ac3b0827f05e6198c4eb85fd1bc618ac14f876f016e0f2418582191a8a04c43da47619bd6374c05b825b18121dbc1e4830b043235140988059079a042c41c87b122361e343b0896c865302dc1a18d5106521e4440382cc93c7010415b95e893c3126497e49df829a54024eec2b92be1276e021934893b3181c14d862f0c99275e31a84dd09b618549b4408380aa04d4041419f807a136c26f80c1033d13361f9839b099921be09b847710dd26a64d491f093ab131c73f49d3885629021c9c88722be48e21c8c3930721273e014813d010521be4c0842b20ce21bc90149cb82d2066a2e6d56d0b9927261029364938b447495949bd8dc64fb2286c5332319128e28684a29337132493b49998a86383a4a7c599129d23f601d88fc929714e44a546ab8e761aaa4cbc08f240d0fd601d83f4930b14fc91049838a9a45aa4c0c60b25fd0fde30983f692ff0104ae949698e8a057a4b3c0412d3d256e1758d0481a30344ab748938b52224a4acc3e12715255e2a59134925714f4495494f8a7a475a4a1c5a927cd24ee2a59182926f170c59c493381e64582498c0a3267924662d1955492230eac6df43f780760fda487c75d231e591a46fc2c103be0b0a431c4c921e112162cf84850ad2159c8dd93fe890b167c06e848525ba218c2b588df0e9d243606e859d21de443c9ff820d0ad6242e0b88eee920307fc2c9940091fb184ca19825691ef0124208849128924d5a47ac60d1fc910162d484049193232447a8f31053e3d4247ac29b052e3e5a464cf6f1eae0a9479448bf917e38a47a982a91ec122fe45f829d053e390245fce3305423e1a3f3c8bf0fce3c0245fd66b1e491f9e14b829b1f0d1ef678e847f1e31197630694a88beb01645fc82688b971094211445d96260e2e2ca81f907161974516845d171a157e1d38e25115e0f3c446888f20aa43bc80294bc88bb0e2c32e8a2d0b2a117464e855f1922130caf085ca8abf165422e8c9d0e5e0ea4b1081290716197451681f927fe32248078c812bc2521222ec38b0cba28b454b845d0bde32421c5c1f90b2a1f3c446888f20aa43bc899913b042647345c68173071632743de85f50abd1ef63e78595111e43bc8e681f9042644ec0b9838b193a223482a9133171a11745fa8c90896f1aec25b465d952e07e42ca865d171a1d1e1d393cc8cbb48ec4798c9c8beb3044516811b133e268c2fa8c79077a0904a1f8695037619722faca2d0b2617d489e8c9c8beb0f2c2e1899f13460f1c2fa87db1626162454b8b5f0f9e0694448915f21ae01bc7fb45f598222c4c1e387db152e1f3c447910f0b2a)))) (q (q (ReplayFast.packedGroup 6 0xe7a689c7371a0b16b49674c3f8bca0a0a618c5ab2001307e1a1837500e602ba60ec1b72051306639b8c4a97e73e1c1518f3e8bbf18242ef4bed8c1211d42ef490196ba2b845e78bc50b4207d43948459111a223c82a882521de443c9d6874f17da2f1c1d389011b2a52f41c6813108ea1e9a5f6ca0d0efa2f4a2a0c891110e223c8118541243e10b438b4bd98e4e4c343a74905920a2f625ebc1ed03ce06d41284b998b42564a5bbc5990e461c2c60f4b3986ee0daa43ac59510ea3fba0fdc5ab03f512b61e08533255e1c1c28f8205095a03dc39e96011b42302460795e70a86224444c88871082460c60183e325c606441e991e515eb0ddcb0d45118e0e1444935474783fe1d1a574c5a124d9272680d8ff2878b0f144e44aad86b653a21f9c60b006a0fca520cef71c2a04ec7334a158c0e0a9c7f247f785421fda4f2c5ad09311fde01487f693c316a48bd49d78b5249424e8c42b11f91ef63de8e66903b04d418c881d063925e637d914c92db5024a2382f692bf07e42d095ab230122ae31788aa92bb492ca9195bc92af1534a2d48b7a3123bf2450c26104c60c3a445c5052c45083e3be820e8ac315849ae488180124b52422c17b2729201ea5b91808f1f06140bd8aaa877f002c95542e1a98a5482107c78f05c20efc10788071856168439c87310aea46dc6da88e10fba48d40b8838718f1201e3c782e1077e07e42d0820f0e422114440880704221f7c47191b6910321143c782e1077e083c39c87310aea16848db8db511c21f748e69235155605c42fa4845841e30aa403c17b239e2ab23c5c8072b790efe10783bf0e7a318a1dfc3bf0e7a30a21dfc2e10f1e168439c87310e7a162439085750f1621141df877f17321b940fa874d11c21f7443391f9196a46a41c348458f16168439e87210dca1d3447088dd219a221c422817b259921163bf8a9e90334fdc58a480783ae3af23c7c78f162a1dfc1078b0a82ff05fc598478f95ee0b843c5c6e525e51d860bf86e91d990b863988b170b121d8417083bf0f1d0b86398878b0e620b845c847918c32185c8a142e18ec20b849d487390e6215d40fa90f5242e05c41c38c9a8f171e3c3bf8c9e8ec3083c3c587910efe0b843b087310e7a1ed62ca942521de473463747a1992a130c51847918e622a6a3c7c20f0f171cc463e47618e62327a308c59523b5152600680aa86bb165445b42e18e6230da107c731041e30dc308858905c212b42a4876924ba08ec10781bf0e421d841ae8a188ec30b842a485890ed2497411f820f186918462c482e1095a03dc2a481b50ed2497411f823b0aea083c39e87390e621c844bc8af91882286c61e85a12bce223c887874d0dc630fc1c385cd83260634987435d8b262bdc6189199115e150c8b386e109860d742e642e18a92083c3bd861116ea1cc439081f5186a4664457884b05c2223a308c20f15ed15263bd873d041e0f2c2c48c29186a2bdc54187cf03f22234447905521de44cc2a48b7518660f1c5af85210c1d1276853958316ed0fd60b08031224e352a170c5510c1d083e308820f05c21cc439c87210aea2c9437283cd1076443c8da85990b4212743b081d703c643141fa47618796083c1be849c8c23083c30846ff8dca46d447088dd219a221c96645f58a9a43121facad7047e46645a843878aa24312107c3a505c21cc439c85890e4215d42fa8387041e569c92e8acb0dca46646da89cd171e2e340b885552189083e39883cb05c21ce41d283870b121c842ba877b041e138437f837d049e2d7c29081b9218a0664372803f07e9083e3b086e5041e06144e6420f841e326237fc73105c21ce42ba84e10aa243140eb81d50dca0fd671e8fb121961bfca6286171f4e3ce47d5842d054e0fd23b0cb151c5e2c4a334c1b5047e08ca330c1a527190e1e39e83a50bea2e1439e82e116120e1c54685a10cc21b5c3bd932118d919861e582e1070e0df4315c6e51f610e1e39e85890e4206d4119823f070d17d62fa82e08c1f1684390857521de443c1088a150e9917d639e83a70e421dec1c3d1cf18d90b861c3873105c22e44398873d27e50b861708731070e183c0fa85f5153647bc3988c9f203e1cc464d86110aaa1ce43988575218a075c24e46118ed23c12307c731172117d60bd8956893b1da47d2445d85da30521eac27705da0bbc34b80f8879f20ec1e74387878e0e1c17083cb093a11741be8731153616241ea8c9f048659fc51843d58796170c1ea8b5e88bb1cc411f823b193e28c422e85ef192a130c7d4445d847e1cc439c8c9f03f215d40f181d70a8646fc862845c893b1cf43988c6e870f1cf43988c6f0b120b84398838707aa1da411943d5834a06d47ce8a9a870f16243988575193e1da411985210ba50b863988b16859b0a847c74281813e0b22138c463258e4942083cd4124e103961e0930e81c302d43d680e101ca041c0bb879284d3183479b867a84b31834a53888a830f0dc43ab8d1c80ff09641a1807f070e061c13487ef101e183c18e41879afa01fe03f825904e236745de82e71bce09c46ce825900fe2ef4173857105020b341a185811b860d4c1b087591aa237bc6f58dc11bc61b1c12e865b0c1200c426c862d05c21b8c4ae88a30f8a35940c383db2cb90b864af867880ff0f5413c8259059a09c46ce826309b6137c17080cb004a) (q (ReplayFast.packedGroup 6 0x1b7e2d0817b0dfd1aa6354899d0746320436f8788933b1aa41d1892d0af91aa61d186a918f22e34ab38a9724263262354c6a91fee1dd45c683a31782326a354cff7145a0e8c5558cd9174a26743548fea9fef0e8c12783a3010e2e326bacc9d2b962e326b1cc6b23563272640c3a30afb31ac2be8c9898b30e8c63c4bc18432092c4b443a396262f041d18c591b422e325e0c7831fee32246ba81f51ac640a47fb8c89074631646ba859f048a1f443be8c81098a326c9e48b7b0cee4f1c5e090eaa0533fdc6448d7520ce40a462c5067945a5714354c6a9111d417e0c382eea0530e8c7f9c3751f3b0edca494f319e6240027c3d47505dd33e60db81ee98b331ac3c18d75074631643be823d1fee322467c95ed145933e606e95c51fe6223cb4a8cf89aeb1e1c64c4c5998d61e1c62c8f9d193131663c3877d1f0e33da55acd7527590e8e3c383a290bb03742cf8457156a217255ec4c71c911d7e3bd8cf887472c4c3c18a9719362af43af82052d563fdc3be83a3191240a462c92b719ed40a68148c3287472a5c7fb8c990ebe2af464487cf111e217c1dc82050b3e502c51684c918223d3c9de833106661604169935b13463c0409492e3192209f41d14f0185a617049578313061a148429986b31e023e8a814c17b2cf51d7e54b877d19322af464d83b7193a2e343e7888d223615140d4927f020630443af92b2a02305c4808501b84e63424abf4d63acfa28b255ecabd0f06326a55ecb1318d632647fb8c89157a266c516877d1f0e2a5c120872903f216cc644859d0f9e223c877910f275a1d3c23a8d630f2d3fde3c38ff6a01f16142c393bca00b0dac90282f29fef11bc4ce8c98984b0ef41ee4bef859653aa4cec4ab162520a6a1a92e3046d12ae25588290af9157e0fc85950abd216e1818154905312ac4ce8bef0b2a1de461283751fee20a460888af111e216c64d4ff7a28222ba612c8af1096223c887918119352fbe255899d1f0e08f47f98595115e22344478825184a1e0c5f78cf9233254bc1ba885a9fe71654397878319365a648cc83a509ce212a7ced23317193d066de836c933b26742be84aa9a9701e40a9485ba21e43bc39492350e9a34fc0fc885b071d26763be899c9343352c1c7499d8b862af42558783152e32743e78891110e223c887888d22362fbc2ca89a1133a326c9e4923f25661d3c38e86d90cb63d027c3cb8d246632725f7c72f0e5233e244bc3db1e09216e16588968afb0e2c63c44ab962631ac42d857d17de12aa7b7c37704f23dba7b0cf3f181112ae2e18c8909560f8c5c6915b2cee0f04b258c111a6f04a407b83c11f0e4d6c97144ab99123d842e18b8d040a456cb3b83c12c9628b4081812901ee12ac9a68d37095a305269bc7110e7a580435a86b90d26537cad88d370bfa3e5e32a86c49f0f1a4c7bec0f529993dbe04d82be9ec32e3436fd4f91821177ea7c8c088957327464d89a1133a30cc64884c325d2223425586a10d3e223c88787230b2a4be43a786df0bbd2fbe64481f50b2a22bc44790ef042603545f78c109eb3409c83c89328afb216c2be8c889e6f45241794897a1de443c109874f01aa53aa2bec57d1e6e326c22c8723253222348e783a5223630cc95983e30d3a3044169869329be0c4c44b94152b1a019407693b89e6f0edc79b8c108d2f17f434b95589eaf232c92b8312912f03d444b4f418c5a177a794c3a51e520842343c68705ae0bca79bc6991a2650741698f31a0a60bba42dcc891e623cdc42d8c6b0b86326c7a08f51840a0f047a88b5e9ea703cca0a4f518a66491c3c44f4198f2170c127896917192536075922290b731ac54b8c9b129a081442d8c9d0e7a4ef4608485b929a268c42d8f411821216e4a68205281628b410c83cb10b52f3616992af06260c340dd8d7a90b72f343ad85452b6622448af8887111a446c4ce89a125664a649e48f2324721a741d784a70e3a3204812882d0db21b843168c910d3e216a4a6c57d171a06a42a28b1324fe040cad9888d22361c8c1db8c1105a625327a0c3b926b608147a782d304e60cc417680f501da49d40724f3f85a6584279bcb13152e3cc464d92b118653cc66448b13152e31ac798877519393cc63e78891110e16b434790010dae1c2caee4f2983e62d7a792d10f22513c766de836a9e034264ac64efd84e6029416443f583f207c42d09181246a4eb48ff83f49dab00c440bc161102d3b1683689269d83573c86a87149d7316948bd4eaf84c6099484e46b19d220d2c74244378d6210da3c7c0472be105fe3c7817f14a539fe0ac803d02ad39a635b944c8faf15143eb4e618aa2076c9b34e398d921c52717cd7b061938a62f296629c4b09141bc93069c1f015c31794289b9b0fac6e64deb855e379e31d8d369bcb371c1874de387d20fac25780f69ba754545c74dd184c6371a6e6c3e9096203da6e3c6b701ee341a6e0c69128ad2db60fa81a916da58ba6dfc5b52a8936ee26c96248343005400481a09b3b4b8c8174d9588c6523a6c8c16d041536369ee86589b0743549ee87e69aff3cb476083451ef935d66a387d49ae7075401f81989acb05ec2a595909ab3050409a8e9a9aa717849534d4d89c62c0235cc6b90e264caa6a1c07714a935060f581b3233d34fe0b894e496c701e45b14d3d8e721b243b94d3b803651fa690c3992826) (ReplayFast.packedGroup 6 0x15342028d2b04860f2c0ee917512a21dec1be8fa903fa28c49f783f711a221041e9813902823a7c96c8e3c83fb0f2c1be8fa9048607f47d292e31d3e08b409c8f80845b43e451941fd9f52090c26c83a5045a08bc11483cd207a3a7c75c883b1b16576c71e81371445077623785c309c20f2c55b824b025a077421290d907f207f48a541dd87962adc125839b0a9a25442d1917503ba1dec2b7817109a20b122b7c3cb07361dec9f78ab7049642f436b83f711a221042b78942956f360c86c8171229608141cd877b28d22adc268c3a509a1360e102839b079615344a885a322ea07743bd85bb09b251a41e08ab712ae47140dc839d0e7e371c76094df2d1d2adeab4839c89a34fbc9468ca287ef577438d8547156d0e6e1e5854d12a2168c8ba81dd08de170c2708d83084a43641fc914b2406092c09681fd83fa0e0ca938f391f523e9c268839b07ed480e10283cb0a9a25442d1917503ba360c8a5956928d20f041ce41dd83ba1624102928f0495360ea3483cb06fa15342d1917512a21dec2dd84d91b06090c102923925ae0f041ce930d0e7e35844ab91c51b8e01340dc92031d824f74a6f82851f523eac71e95bd085e30b291ccd8328d215342d1917512a216ec69590bd080a489c20193410bc655a496d92049b071dec1e5824b247205c45df83a505892efe2d083cd1a1220e441d86e5223643bc939821103ea2e0a162d46906fa168c2a6917512a216ec26c930d1ac2255c8e2804d040e05941ce873f20663b046e393dd29be0c54142814d2b7a360c1628bbea61b168c2a684f32ad20e742c392bf288e125291cc3cb04961dec85e86d71a120e944a1d0bd2ad251a44a1839c9a130f3441c883b107a415488d8ae9110e49cc25393552471250e2a684050b4645d44a8909f217a547c9a08d2b08061534202946906fa16ec26c8f5312863424a9b8bbf1f4619643f352db8412119c67249078756554c1e692db02e220f428290bd110e56821e7d5d9074e0f3c4af90550262241a983ca071be228ca980c23f17214bfe0fa8b74a58f4b1c6e252f3988632c4ace8b9aa5d311f4548490b921644ea36fc6e50dbe05ec2b58ae91732231c25352e58b4613642dd858b25bb03441cf5205a4ea481296ac4bd09054b4e34982d3283a34b417792cf86b242f2963d11b2bb14aae08d91c72c794a9e1239058a4331cf41e1839ca1bb257c25e92189cd304a47344df18b4207d41d58df10e461b5c85e817121b94a76972820ca52f1b5cb018210879f0e9caed83cea51f168c26c84631d720464103894d2436427a93ec0d524a13bbe2d090ef221e58cc7775277a5a6591a937c68f24db58345a0c46721b20fe40c68b40a447115c911515b832a154426c8205036a0f8ca0e82d3213a0394aca83332b5e25e47608de48bcf179c2fb915aa37f04848df92e2817302e423a9318a4d71ad4b5e5257a2ae1dca923c51f0a66478c5af523b87f2125a91cca7102f62e0a917d345213e3ae2914c2d30d7534c66988d0504ca25ba912d225145942ee36b90baa44b59f425551199b8e44627f5c2d31fd5488e25c9296a443064c202521f873250641cf4cef87522622422ccbd158a33bc6008c6103f2167c42252198dae120a879c0dd0905405e877910f21e64ffa1aec5a9131a26240da8595229a452c0c6819318ca4c3c1ae901723c5485eae28fed2cf6223c1f68171221e53fc27d5205840a0f04902497180de25c2905d5c52cf659f47f6888f02e215ac1f6910f29621d327f6c0dd1fda5712903c6d7229d4816b00930ea40740cc94751ff831a064c97151e9880213ea8f1c57703e6563a8edc18d27a51ed63da8c3688fb436423e914aa3af2a748e6cc710c2230e28e3c26104c60c328dfd1d1080946ee2558c98952f2a5c2e948518a7612e4428518f8aaa463a8d4c5a5265d463e91485d2a31b45ec46b51898d6e1c128bdc5b52639198633090289beb15dc2c48df4a1d743ac1b450458aae41128b8cdad185145ae3489414a2d3064413e8366a2c7045c9eb944304fa4eea7a9c6931ea5458627184349b4f369c53346a181ba1a828adcdc707d64e0c07b514998d2400c63249c9862e2f3a451c2f905e11a864e4820c8d3f1a7c35088a2a2870b4c13e82eea2671b04a60512d81e61fea893c0dd19154476189831505aa352287cc3a91445406e04f9087203543c6a7c8c1684e3169413850eba4160d9a86fc2732775429e09491a2a00f08141e09006a13b04a4b0f5067a0ce2e4a843c26104be0afa274d3cb09d1369e6d38a9aa0cf419c9bd8a9ca0cf550c7fd8ac2a05308141e08b5e9fef4154a5e48d58a7623527fac23f1fe9169e28f85330b4d3fae98094de95eb064457a4f418b4a49426bac695067912de1e384b7286a03dc6ce44b7878e12dc0948533046d358e1e383149a6f0f1c189485d897a217266cc2ef0f1e0bca648c01503664d4a35dc2ef2a720bca357c6bb01ee1aba640c6751e8130ce2c18230952f15dc11849a392022d9a460c1851181267e4f48a670abe2a324cec28f22ad1aa63d3838e890b1aa43bd84850f021aa2242cc59090a35d464d44858d521e042428a968dff1a4c36244858d521bfc64d916d145a327410283c1256e267c4d18c3318220b4ca0e839f06620ccc2c08f01025234dc9718c91191209f425e82ef0cea121237fcd6318b1))) (q (ReplayFast.packedGroup 6 0x4d720bac77b03ba08fc95393070b4259e42d1854d0b76136461c83d30dca20ec41e90ef221e2ba44868887236a1d2c0b881750302323c38c856b0e421c9c33a86011a5642f41c3922108064364109867b2a7a4d042f1951f0d9a035406b88b1245e324496d8499004a161c029839d074a2c944aa89530f1907761f881dd03fa4fea0eec1fd058a0fc42688b91048607f40ee83c1050a5a3a1f8c1fd21d90b160fe8a9a850b4b4c16241fd83ba1dec0fe83f1050a10146f891ab1709101663890e717250a162a58243050a245436b90bd031e065c39193e3074a39a42a589150dae35841f391ab0b42288c634898925c6101463380dd25a910167348c69217a05c48a58c6529aa1c3c2608e4903e602a402e8238850b10141e683a51cd2108c6478c7114660a1464b4423880a0f341d28e690b4631c4aed847d118e214c3e58a33192e321c03c8bb109825942202c83b107a576c443915f1472243464784050dae42f48a58171281a32b2202cae9094e05c45d890d919590fc60fe93b3258e2a32142c0dd21b907f60ee877b079607f4142824b07e2152c48a86d71ac20f9c85e872327c60e946f8893f16d6507416983bf06b21afc17743f183fa0f2c125854d0b760fc400c8023037a54c21f8c5a30a9a26dc5c981f5035208245cc83a502e242f44bc86f31a0e305c1dfd41d05a60cc48b18312850b1dec0ee81fd0a9608141428723122a4f8c36b83a51ac242f41f38171031e065c1df8e6925ca16149ad820525c64c3c0d2927528d60b7481087cb01aa3bba1dfc54b122a1b5c85e8197031e05c46b083e70e464f8c1d2870b0b6e0814121914b2d164b4c1df8a2b11f6289c20a930f034a51ac5cc85650f910efe0cb818f040a4d6c6058c0f261e01e426081bb2c610a16121877b03ba0a1460b82c58782081473492e50e7e03dc2d1854d09b25074169826506623c0409092e319e2502417642858ef607741e0822da5a6305a104c1f50b420f34874883b107a141428a90ef110e4a5c38d41fd83fa2a746f88a6683fb090c0fe8a9d13d20f047348a95152612f406e88650906532c53e41fd87824b4c53e41dd8ef607740fe8209045a0a1497991ab08090a163bd81fd03ba08241168243058a1c2c8d58a371962310cb0a91fb050a0374aee83a50dae39a42418cb2858b1dec0ee81fd041208b42a68c61149232f464783bf02f621140fc859f0dae1c3c91b842312e233a2116ceeb1589082611682090dbe0b1438587231b024452162cc4521ce2e0a104c2090dca34241628df1235629a2162caa3074e29c2116c243058a152c36f822d0e161c8c8d58915222a30ec50d86d7074a037473492d5187908b66228c8f1442576c06e822d12be0e9473486d725aa315a162c243058a0fc41d48a8c87e31c2c2d0822d21fe576c3728a84858b2a8c6478a8b13de0374372895e83fb07743bd81fd07e20b142028b9109a3152c0fa92bd07561b5cb019134880b31845dd959d191d0fc60fe81dd04860fc436b82c5078239a46468a31186e101464a44238ef631845248c8f19e610168fd90f287e31dec0ee81fd04860b142a583bf26da231c42f90ef078239a42d1854d07e2287c6288c5501ba4a74b1543f18ef607740fe8243058a152c1df936d2c2a28c21dfcc611492323c0bd9615259a037496242c583fa2a6a142c70b079a445441d856b19cd08261628a8a83fb07f41048171050a1b94541941725fe2e62142c77b03fa08240b88bbf074a0f2c1be824b03ba0efc5748285118e1c643238fb106fa15342dd84d9268213cca8f93f108a6549c7d1814d029e1f9c18a8a770d7e3612104d4690ef607f41e5824b0b4615348ba89510b7642f42fa86d72a3e1cfc68483a5077e0a14676839d0412081c84f90ab27ae5464046940500d249221dfc54b0dbe245461c42859522151c48a8a9c83fb168c1f889570ef6077412181fd02e20efc3728423074a358420283ff037201342a6945d110208148ba89510b7613641e5837d073a1d0439f90331b8e4cec86a841b08a2537c05382850581108e1e6822d107243bc88d820d24e6323c06e8a20880b168c0fe83f11ac2077488085e50bc2255c0dc88810ef61c5481e842307ef0f0473443bf8b460fc42a681dd048607f41df8cf102e22ba441d88c70f960f4c96683cb06fa39dc7de813f13d10fc63bd81fd0bc64d040ee85a30a9a45d44a881710dae2ba446387190c8e08b41d287cb259a13cc1df82050b4615342dd83cb06fa4f1438d8547152242fc2368ce50c3a189436284531102090c2d1854d2126029c6b9929b0d2908b641d83cc83fb081412181dd0b461dec85e85f50dae1cfc36681fd074a0e720fec3cd0b4220e441d911b21de443c939874d191e15ac9ff89ef0dbe28820eec77b03fa077411642c59be22992116c3cb06fa0f246948fa483fb07f4440817104860f2c0ee854d08de168c3bd84e106fa3ea41168a31073638f484980a725ae195c21283f91f563e9c30283f1109a22cc33f8c150d263eb2116c54d07960df47d4888102e211bc2d184e1058a08b41cd8e3d2126029c96b82950cae109423e83f922963eac7d386d70c0a0fc4574884d118e1f2c47488a9259a353c9598aa28737050409e95a4858b0f3441c883b2236576c57492730dca31120fed0bd0b4617d436692270d9255a49a086d721b2) (q (ReplayFast.packedGroup 6 0x1e041a781c10756572c0ba83cb0066595c3844033869e0704ae5870b02ea326c518859b006631bc1f8912f117a43bc09893a480670d3c0e095cb02ea326c518968f135a00cc61b89b1120e04145188c9b03ea0c5c5e8837721be563413984230cea1a4c68e80f9191a05c4063885d11aa32549338c84820b0eac0fa88e519ea411c1e881ad035e1b6c37388391076446ca95948921de4a7c316810501b61cb48f849078756572c384c4851ff62a6a0e0c70903822e4247dca8902b107061a78709038245649fd475f847e470a0e0c70917221c240e0916d27f60d3a0e0c709069e4fec0e083c10ebe1c244d789b32d1e0b4cac6941d200e1a3419988d1a06621361478de483831c240ba8485153628c44d681c110470c5c5e8475f8e1200cc61b47098e120d3c3af817518422e323afc34f02ea45643af44e98a7a1b8c274475f984246ac6354709869e05d46108484869f0f2c1a788d10e110d3e3af834f0b361c240fa884c8e131d7c5c887091046090c1e3811b21692346b2b8708909b2a6c0be91390a7a05f443d47098ebe1c24518482399461d7e38488230ebe0f2cb2b877b14651d7e1a7877b0ebd208e3bd8709104628cc4268b9290471d7c1a747098ef6328c3bd834f1046241c638834f104614f40fa86e321ee05c41e5812d178200cc0ba8709062e30e45e98c1706ee56341398d1c8e130d3c41188d10e12323a468c6e30b36405c41d83d28e1326d40fa85b908de23ec212853d0dc643dc0c1859b09a60f4c468883910761c343849023221e139448b8bd90c162aca47dc3cb025a2f040198c3907c61b8c643890d17a623ec2989189192e13047c648fb806630e41e5812d17820ddc6438969136e26ec29e81f50dc643dc0b8855503da2bd4047802511f603b460b490d8c964b2c1e949078dc6166c0e2919d12be235c0988ff691f705d42e788fb191e4a4c06e89d491f7119c8ef483d82fa20f2411c77b104520f687e851525e1208e6518823069e1b8c41e8b9291a3281438d483d8aaa08fc8b28c8f01ba257c8ac8c70838305f42cd853d23fa0f4c28a81a7035620ec41e92f121de408c8af91eb0dce083434481c1085a2562411c34f19461d7e9328a9c869f1dec0ba8c9c80671e040ba8033203e0d3cae58c9a869f05d4019901f2b3500ce1a7803302ea1c2c9618a2d090a21345c6434f8f0205d41a7875f06861c04411823f1e211d7e374875e904705d447d859b23f2507c43b856b11ba46d4411434f8f0205d424281850dd20d0c0ce83cb069d00ce3c0817500661c2c961848523560d0c3808907047e2344ad18cb6920f1c2c9618b8c91a305d438592c322b21212019c03311a21e041a181750e02241c0c286e91dae3c440eb8fb0920f0d0c4838175191203744868b9716fe257c5d9490d82ea0d0c380823f1e221d7e372875e920f241c2cd91f9283e578c43b856b01ba237464791b51fea2eba483c17522b223ee3bd8bb491a300cc1a181750796067424281850dd2578c06e8c8f0eee0d3e380837d1d9900ce1a181750b4a00cc38592c3090a15542e98781047e2dfc5d98723112a235c46e911b110e1d7438c869d0c8e1bfc5b7403382ea00cc1a7859b23f2507c43b856b11ba46d43c08555104608fc8b248238ef62eea1a7c55522ca1dec11f8bb4806711bc1a1817507960674242853d0b36061437491f91046507caf1834f10ee00cc2b5832511ba46d4b4788d10d320df41338ecb0c1a19fc45887f111ea0c5c6bf48d184ce0d0c0ce870106fa3aea454c7db144521e69db839e82eb1e040ba486fa5ae260a432cde31b45214e1f4922c909f03ac834484d8476463a422c6011b2d1f26017886e8a1b149c28645e7854257aa1f4c3e90bcd1c560168a1487e711fc1f9470f86b653ea344c59b1309183e01789808beb181ca50456f87462cc22b2c5512441143e843960689a308f4a0144838ae24f3a211c377286d10169ad8c4a821b016408644038a5a1a221f8c3ad0a1d0f3e25c88788737380c42781352a390b162d1854d05ee0bbc142c0c519e105d60ba905883fb040c084928519650776855845082eb05d448381fd26020772116cdcb213d07f60ba81dd047e37c49638b8502ea077411f92a70ef607f4983823f0b46479c36b889511c6210446e88871be2245438c83d30a8e191c18b8b6b17122d741bb8efc83fb077411f92a70ef64c1c0ba8df103ba08fc0fe90bd02e207540eb95ff1c860e6c7de41fd8a9a0774b3c823f02ea37c4391870b222a0e942d186d72a7a4d0444a88d711c2237488d87dd110e4acc38c869d0c8e1b1430e946728a61b341ce81f327fe2dac3498b8a82eb1dec65181dd047e4a9c3bd93070ef6077411f817503fa168c8f386d717260f3c63841fd83ba08fc0ba877b1a5207f2104c6cd070d07f62d08209170647845ce41819fd233c20bac1dd047e4a9cb3c877b0b4605d48f386d70df61bcc9838b93136e07d41048d07074a06043f188c7094e538460b4181921a08b4647417583ba4a9c3bd823f260e1684b3c81750302323c48680dd118e30e45c986e503ea415c38c93ff192e191caa786752aa10606953823f260e16842a684d9244230e45c989b7182e1b940fa869324da321c0c088c5118e43bc887860f042646d4917813f0262451464b4181894e1c6432386c52aa21a7464b810924ee) (ReplayFast.packedGroup 6 0x55e2261c35d095b22bc0728891110e223c8778595227a150c38581b500660f2c614898d131247bc961936d074a15f436b85510b56145a1aec8af01ca223c8878595227a00cc1e58c6f0e464be494c938f0dae0e942be855106ba485c633449b9aba03942ca913d178903961e58205213a587c1e080f7024a10cca7c87372c0203941f18c19073e0bec7b7844c81cb10cc4578891110e150c1e082050e6e5804a7c870b18064b0c9b680e5182110ce01987ea886316b434793a3204a4944989875887171a44800436d81360db401991ab18d90db63ad803307961c2460942f18066304a0a9ce35025e3a62072c6d70ab5038610280e481370d24219838b0eea0e2c1e385ef11e612b4457888f21de22340e48595036a00cc1e5809b144628c451581f922ce2454394923f0afa28a436b855122f6478c28382390206498a04dc4ad071617341e385ef115e22443f0888f204643bc44688250b2a150c0da8033079603840fc913b274a3574b3e817101aa060c60a89af192a2f4464684c304e60ddc8e58c85082a126c2be809b06da0bc4271815312f610c2178c0f709ca0fb41e386b50d260bc46de82d70e421dcca9f86292321026e2f780f7078e06d435a86931a7a0bc437e865505820b2414682fb0135060e457888f21de16549d280d5227605c40fc910f111a209448a8729247e30345e4874f0dae09cc1bb8c8081c322bc44c87b911221f84447910f204643bc44681c90b2a150c0da821900660f2c6348987131631bc2618d5d178a1a9c2be86e312fa4e3c80b8171030615ac2b391cb04263194a4a813101c248f441983b48d4f06d40ca8843239601bc63286a7082a037424d8c668b9b0f1c47988af111e443c2e68a1914464dd451845cd841e22bc447902300660f2c3e391f90afa15442e647c78a8630dc6148915133630ba2e6c8af1122221c44790ef0b2a150c35a87730e0e1c6c8c186d718de07e489d967d02e2453c646438b895a305c1c58a33137626dc916438b8a2222bc44790230b9a0e2c8fc8c3921de165463881f9274a3574b3e80d517a6323c13993de87170e2c65c45cd8a2222bc44c8841111e43bc2ca85510b560f4c8f783a50fb628cc63881f922764e94348967d02e2035409d8c8f09ee494486c83ed192e054c6434517a3c617348a645118066145a256c5110eea59dc9a68f3f182a12b45094511a1e214422add09d01ee587c2a885ab23fe4532288c3c12cee156c2888a328ab70994a0e896a8a2314442ad8c17115e223c8878595200e1c84651938f1939156e10281b5213a03dc1f180e52c3e049408183c10b8215448df8af5191e0374431915b23c91446b3b855b136e1444519455b994630e44608c9c8a23587c081909d01ee22bc447910f111a07240da85c109b215448ff85112a3e14d464b8ca31872104c261855b095114468a784fb191e0fb47f6443392a2254c1a488f3006628bc3ba803318260d2446a89590865126e2a888430b5201bcb1b84f6886700cc4c08985193e16842f78c930b6a269c0fc83c707960f4c35a843308de037425e845712e21f1c2be443384e60ddc0198c9f0e5216840fc89571916235c47088dd0d2620940e487dd10b2221caa58213246a320c06a8131027604fc0b88547082a36f4b16843306da11541f686d709361c6c2ba8510930b47cc5e7497186ee03dc0da855110862bd404788db03ee39d24acc34911aa20ec877910f130207e49ff89578066327c64585a1038a44a44ab8c9891ab23cc0198a2f0066304c1e385ef0eea00cc4ac820f01ee1ad43b988a10e0e1c4c388909912e207e46498c9f186a168455d872911aa1b949d78c9911ae273427f917b02e2517c64549718e0e00cc6208cbb258625c446391830a8e552c6554981806631b24b8c5a1221e43bc0198c41196a46d43729201202e05c4a2f8cae92b30f2c1bd89c91f01255e36b890c92a300cc4a84955801a1c441c3945f0ae603e433982f104ee4a8a4a8c95112a700cc65049519e7e304a4a1c057127f18cc14593370d45245e07e85a91e692456457888f21de165489d8171221e00cc1e581c5247e24542be409b8136236a48ac6d7234d24362d491e6920f09cc46f48e583ae4cb246ac5a1236d20f68a7906c87e31a3c362434994fa20f41f883490b2a44f4546483d87e20d2401991ab153d0fc601983cb107a093c1f8808714cd0fc61f88033079620f4127834913d2369c46a88e5052a0c5c79048e594e61a44ac648d5806622f61e5824f2b4d20f61a4875b00660f2c384d4f90f1114263488c3086930d2428483f1043200cc1e5824f010e267a284c3490e1222bc44790ef0b2a14240fa869105a63cda384c3490a1200cc3ba8ac28a1300cc1e58219049e25a454d434986921dd454e434f8a121c345ec8bed0f2d0d261a78a9d06921c241f88a67115e223c877888d104a0d0c54d8a8d24d607e4394923f22ce48d49d682cb071e1b6476a470986920fc453383c70a8600cc1e582550d6a228425b8a9b13d22a344cd923f22ce0e2c54986d7032e16a4a5d43f180662a621a4c0330796569c1be8a67041e095454c85430b2a22bc4478891113243bc4438841079a0e9408d86b50d2a4dbc3b9833903e61c1c7cd82110e360d24541434f80660f2c533892d1539070635c86b51fd505d62cd859f191104162cd883c8067)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd76457888f21de165404d81bf00660f2c9c691ef02f606947944105915e2244443888f2046223488d85950136152c0df803329f20a040c18485272e4dec0be810520ce47ac3448515127a250425687d7085a40241a4c3a5223e4c2c94f82a90c5a1cb494a42818066026c0df88bc83f7026c0198ca118da53e48898b8e83071be428440e58796093c072409b87ea1dd41ae81830a862afc1ae818307ea22bc447910f0b2a150c04d8b9129061ca41d2874f0d6a19d422681c18c8e1b120c1c45b0692060c0fd84c306ba070404d83f5115e0ddc1398281170a4de40b885a7111e43bc2ca81f5042603544c6809f0446421ca2786b50ee61b0c45144c388b607045e2818307ea07041ae88af113221041a48a17079a0e9435a877518de1134323864b0552319421386ff014231a463384bb1c9111361fa81c103f60d744578891110e150c1a4803307961c7438c87070dae1b8c3b9857d0aea479a0c1c3f506ba026c01984c30306157c3ba844c83070d24283829506ba22bc44790ef0b2a130c9d280d503f207040fd809b140e59f45b58183171609cc9ef8b908a0f0d742618543157e0d7404d8b5d1aba281a261c09b00660f2c12884c312d20fd40e0877518dd130e04d81c11709116e0e08c0687eb026c0e0835d115e22644208d29079907060198349013607ec0e0837706ba0f2c2ad937902e2116c9a6850707e9116e0198349013607ec22d81c109865a342adc1c100660d2404d81fb09862daa283c5a704a1130e1bb83e307960b4c86f8eff04a2406c0a58dcc895b37d436b855a8383070422d84c30756305c3ba835d038222bc261845b0756305c44c88411122221c2a1809b069200cc1e984ad269a147c29787070e3a191c2838bbd0c96302a261c55d0383116c1d281fb00660f2c0e087890d22130a2aec09b16d5156e9b68b928a2f196436244c39a5a0db222dd1ef06b90fd61ae909106910db66fa900883f707ec1b6835d013647bc3ba8d2886db0d74457888d03f6223c88790ef104a026c1b68c29093a0fd461b436d83f60d74457836d1122221c2a1809b23de0e9469493f3041e56148c1436d83f60d7445788991082026c1e68d29093a1dd41ae88af111e443c04d8b8526ea2e420fdc35d115e226442084c3242a116c1ae84c326f205c4457836d1122221c2a183490eea26ec4db8c3923de407c1d295670aa213e40fd86d70dde129c6e3927f02060c54147911888b70d74457888f21de1654261937902e20db444888870a860d2428b8c3912e64d341e1851f0e0e1c6c36b884b23c6486486d845b1805145e1b6835d09864de40b888af111e43bc2ca82951122221c2a1834923de0e9428b934d0d6a147c38388a10e36460c36b884b23c6486486d845b1829145e1ae88af113221041e9888f1122221c8878543013600cc1e589b51372328c4b491cf23061b9412887270e4a1c343a58719025a180445a44c386ba22bc44c88411122221c447902321de16542a1809b06920f341d284c326da2dd436b91f918462e345c8855123c640245b544c38986026c3ba8b9289870d7445788991082026c1e683a51122221c44790ef0b2a150c5c9820f269a147c38387110e3a1c6c32386d716fe478c90c9601067a3f9c27d80230e221ae410786b5243e0b7c2fe861f0d89116e35a802300361c44299851f0d72083c16994df2132145c4aa436d86da0d744578891110e223c8118543013647bc1d58b7526da47e461186d716d62e342848b9086db0db422d87751872407c64e8c170b56126a22dc35d07960db4019809b115e285c256808723de0e9444790ef0b2a07d410980d526f205c41bd854306921e249a686b90d6a147c22d814d0112244a256c3cb04a211344b4882288b707b40d2927f02060552226c3cb04a22e021b6c36d0796116c226835d115e2264420809b079a0e941e5837b1122221c44790ef0b2a150c1a480330f124d3435c8eff0a3e14cc38387110ed61c6c36b8b7f23c6486419e8fe7002a07b4149814d0629116e04d835d115e226442083cd074a07045c9436d87960dec04d803304a23bfa1aec35d06da0eac0fa870b006644541e6949d251a116c2ae872d0e5620e441d8505035a06bc9ac948921de44c410986030c5a00c405a89a51351126e348922907150d7624d835c874f1d5c6fc957886bb12b41ae803306da254c64f80330136130c0fa83490ab631b41d385cd0799156e019934d0a66159c35c83c30d6a156a2e6c83910762094877910f07e9159e04f85a7108605c43e143f5838a0fd2256c35d01360d24019895306da130c2b38033291612b22b3c6b500660f0c35c934d0a3e14cc2978707193e168461a86e50ab624c46418547230650c4463867515d2304c0b8851729bd156e7f58c128a2f027c0f682b30d89141e050845089870f2c1288969148d12b661a8b25193d0d761ae849b806610ce3ba8ca086db00cc04d8b8e86bb00cc04d83cb025a0944072cdf7171d026e1a4809b06da10cc24d8a6306ba03942ca913d18d6448c454449b86ba03942ca913d18de5a5c4544433895a10ca1aec35d01ca165489e870b0986126c1bb8a63115e2244443888f204616542a1898d131231ac603827321d6141c36b952528fa05c42f285ed2cf634c4633450784e60ddc2a1871727b6191c0b882c1233e549414783351bf6) (ReplayFast.packedGroup 6 0x9c2cf85a1199908562cd897d10fa21dc3ef88dd042a15ac9c744ff8b721e5c3f1886912e913a62d0961c8987009c670895f195112b60cc92bf2a190d3601e92f485e3009c5e3425d8aca49b2082d4b905e102e605c810504ba300c60991dd2d1d09761a68bc304b90d3605c810504ba130c256834d296a31b21a6c3b705a65074192817b03523594a3580d50f960bb44108267069912b68ee84ad194e0e8a256c4ad0f0a13a2256c1bf095913a6a5a8c6e898730e405c810504ba130c65044d18e1e5172261d1dd0f0a328a256c2d3076e0e643c2946884bb02e40828027006631ec0138c2b037e009c0bd901f18f2168c2a6854b296a336c8e087b718c61b5c1d2945d283908b616a8e2f0625041612e8c13020a08b41d1825d2ba202e2116c10504ba02e411683d987b2545426143d9aa2a0f6224ec4c307b108b608280b904ba12742568737076e0b4c757822d0bee487a261c3d7112d12b665081f5186a0edc1699459073208240b88c9f0b421c8c88342098aa20822116c7370b5615441164209841245321ecceff07b23e9224ec25d1531041612e810488b703cc0ab425d8f0209720c0c4d9030111360138c7284bb02e43c3825d064d10ce6a395d887eb2a3cb2b8a2484bb00cc0fa85b9004e0394b2b81790b421c8c3728c23112a141427f8547144a235c63990550f764d74a6c40b981721e0c12e80b887c30f84507807d14750f8603c807717c10a068e48c7481730a043c380b918690f4e8198878876b03545f740b981720a043c3835d8dbe327a1a7c17d0d410d261dc963a864f009c61542818172009c615802700664adc63e40b981721e0c140422d85a60edca0e9009017e487c2f286d10dde344c8a696a3032608b488042f1877a20a2140c0b904bb1e040824207804e318a0fdc207216d02e605c8105171e2a64b5685770402269c26883a31942327c61a85a1030a13a2082c02718f502e63c380e5017204120bcc02718f902e60bc81fb074a02e20fdc23f0aaa428c3344179847e4162082c027170d026e372809a81cb009c54740b9804e31240198c7d013716848cd403398fe009e019809b037e0f2c0138219049e06a40fa80b9020a1654457888f1122226404390ef22be210410990d707a604ec509402781ca009c0fd877502f202e412e91ab182d097605c8c0683f705e42888105013602e40df8c15180e499491f84850dae12720bcc09b037e00cc1e59029034a05e40829397095a12142d583f482f3026c1e581bf00663d42082c0b905e1009e01380e506ba02e460140e581722daa013c033186a026c0bd81050eb60f2c07281bf00660df4ad382811d9209541e3913f025a046c0d58fa51f363a7c6b9819904ba38f40138045009a01547388fa7016a0f8408587b10f661e344188327076904160728033130246ac65040e581ca02e40198b71013606fc01983cb125903960198c35013605ec28881bf00660f2c9e19609090a16ac5c781bf205214840d281b92842516a05cc0b90eea026c0df810501ca22bc44790ef14fe121405c85ab0a96520c1d290e723560e1401983cb23ae2e4c2568df508b502e608280e503f6026c2ca88af111e43bc89d817902e606fc53f8485113221041e981f9042622448af8887221e152ca4183a5111a16cc873838500660f2c2888349093a093c5c8893d12821ca491f874f069e1b8433a947b0172191c06a806f02760aa450389a302a209ccac0850886931ad4450854b0dae1bec28387190e36129c4d986470e0e435c3b9806f0552455c5e8828f0a1107ee04d8595115e223c877913b02e206fc53f84850a96520c30891ab070a473461b844d0dae48fa072c105235600cc21980e4835706e41008b5e81cb026c0df81050066327c6f984850b42039426183cb0d6a06ac40386d703f605c489d93c10fb106ae08284c30d6a026c0df803301ca0f1c4d389ab0796191c0d581a516be16243b987130e22426436241ab8c8e041426186b5013606fc0198c9f1be6121436f8c3501ca0f1c4d389ab0a960d2436b86fb2302238446e88e3219a221c42090d70e360f4c03782a90e0e2f3c3b9899d0a1102e60e3850b03562f6405c8796869f1b64887834f0e9d142613982c2898746ac4a944ad813606fc36b86f912961212082c4ad0eea0412256c1050136152c0df8033079612b44578891110e130c6378989256249948908c29090a0e94283849d049e25a45c2449d813644841d288af111e43bc2ca81bf00660f2c24e924725d5141e36b86f30df61c6c8cc86af0e0e5292261c8af1122221c04d81bf00660f2c49682d3269a0f0c39e851f0e0e577436b839f098612149bd92651721130e457888f21de16548f144ad879631b449680e4893b026c0df8033079615d42c4845b87ea2d7a226c09b037e00cc1e5849d0d6a07ea1a4c09b037e499424283c700660f2c35a81fb02e2065c0c78b9925c607cc189823905aa49d20fdc3c703f62d7c29085330c9245320fdc5770b1253dc8a641058136152c0df8033079614440fd8595115e223444788912236408c443810518e2261c4c5870b0d024db4a3d8b850dae0d746148df5089a12149cb817d0d1206943eb842d06922d7a226c09b115e2244443854b26da1b5c446911b037e00cc1e585ab07ea2d7c1d2929f0e421a4459043f5813614840d290112299)) (q (ReplayFast.packedGroup 6 0x29f2413c5450b2a07e4394899b29a61f3c5c1937d0dae2234447817101ae0dac412910f064a1d3c82d838e83e31ca494f88e921de209c88781f09683150c56bc595247e2e0c69f83b495730aa4abe48d3851e0bf492b41438a8609cc0a188d300de05c469a957306e1070e2a2814302061a548cf81710386234c0d29304876b07e49d687290e9e0ed41c74a098b422b5a49ec59316991c9e2a88ab88acb0a7c49e429b85361c9a1f5c3eb0ac9068e0d18bb48e4b0aa4392470987462822337c1490cdd1436296850c8bf7124438443e98bf60fa226dc8a11ead120e26d84828acb15945a04bb58aca49ba5d9c4df19210a861508e0e976304a407b92e2975f09f41b8804505d91d063a0935e871b373473f811483e31c8c0fc81f121c653cc1c683250dae19d41659004975714848a64ba9a46631ba51ccaa114725a6c52e4ba78d2603cc46a4b81970231ea56ecadd004e2eaa5cfca252cfa31d25cec59311862daa5ccc30b0d892c6e265807916352e3629c8b8c95b32e9c0138ad8972f0eb45c74b5b99c2009c5ad4b8d82fa2e0eafa95b29703009c58a4b7f8a72330a42bc59310ad2dc62bb85212555135603c92a487cb0f9426a8ad696df2c2c5128c79133606542a8914f18e92cce599896915b12cc60ca8b3081ff086407f490d8dae1b8c48683a296c7065c2a791e8969b49e422c4b318b52567a593c459247e132c03c889116371f848af92a495d747e461547518faa21cc46b84e50ea211fc9d64ae98dd24b42573c5e127d12b6e1f784b91e312b5e39481f90f752afe55f86a100f62952568c72f1b7d2afe0df80770d412aee391872f164d23ce270802702fa23ca55cc1d526cd07fe0ff8b1a956f2d340138cd495672ea40138ada954b34a46f64a9fa5c24aa254ac06120192a462cc920e9517152c0e28abb11c214549b14a89a2f621ca543c18b27a514fe29f817d03852a166c588a494ff16ec6958983087a366a116d1c7045a009251ac027161128265d2802715ad27e651a802713f127c6504802713e129de5cf802715a129d64fb8a3b804e28924feca3b004e27f24a6c94d092d29b629f817d226e48d2530c1f51729292e7408e5702763e622afc55f1351291e3978ab893df28fc4f78a08922324445c34a3995420eb45374a37a21e26a2515c3ad16110fd61fa8a6a945350d46ce4a27804e2c32510c02715ed287e8f38b12943706548b949ab804e26aa50bc82106a128560138b0e94271e043c38c7c940f119c07691a8940b170c05c8b0a93df0eb451a49ed92d227660138aca93af009c4fb49d5804e2c624e7c781135d27260138af29377009c52749b7827a396a4d7c027162d26ae1d58aca8adf12142b749a98b324e3a4d2ca5f2c16296a4d1c4c7167d267e25a84b30a3a15cc2e945118a7a144232cc4250cb12676173906292f706a42a2927e916322c44bd498d831e42324c4c80d1106176a454c8a9098a12ec66044cd894213324bec229049d25ee7e98e49085a3f2a4b8c97b12e225f24c2c041050526060dc8aea92f725ec72f497d9d3204cc7c6497b9cda04e473d4975801a0ce24b8c13f02623a9a434c8691b61218e4318e351cda04f47c6496b8972324a454ccc50972334a3e5c8a90f963d524b0c6c92989201e4038f808fb31f647978e35054e3e3a4a8c10112a238d233fc24f1e1919f6b508d708baf19f42eb867e82a721640a949598cb624fa4abc14f2845179e30085e70cbe4ad24aac0c505ca4e1a4a9c60b08ee19ea4a8c8a71f190d361a68ef092830174837493da0ee0e22498c14f1e1924b62bb968491531f2c4548f2e922b41e437c92fc922715d484448f382fe2a1a46ac577262922f60da8238916b122c85642999eb638f414c8f38916322c47e6842f1c8d22c6214842b1c9522a614c8e3482a7054c73648a7826e3a62452c1e1039e14d2451c3530da9002e009800b015921b683689d720d5218e4368862912f3e847a383451da5225619c86d490fb06a479548798b82592243bd27504711c3632f86010e1921b60a0813b1cf5208e3678742872f3a4474e83451d0904060808e49027238121a6c8231d11039e1cb86d30681038e1a682c88007038c00180e6906304ac418908490d301fc69744e39eda3d8c2718ebe90c7380409f8e4890b3356470081311c0920ce14f8e2a9063018c09548299bde37642718d50904704d470848079f560aa471e47eb902a0c7a3ecc7d91c420aa47a447d9854a0a8c72547cbad260a8c14b8e2a8f8f1834a53865c8f8710942064725885a1c92080c141026a3a9a06fc10101bd1ede22284968f67017c1568d7a8f63197c9d38c5c8f5704e444d831d20fe17523c2c2970c1a365c45688b120f61fc45fb800111e91cb60ef82548e4f181c31789d9114a229c83d87ef051600047f24725805e181404194271a9d1c36317864d110a317206fc135063900a601487ad0f461c3406f43f3806a11fc1f987ab01cd1c3600289ce8e13187c97746a7851e1a3481946a193e6292c03c8ae68afb15f452d468f89c627b2340d07b20e519be01e95008cd32c2c84b8b088c9327ac552807b14e917de2fb8a6d00f62982316c171130517de03b8b628b9b582c57745a7ac162d122beca5f2c1629722b3c86d16360eb459b455f8dc652da2aec59d29e5156e33787428a231c2c39189608a0f) (q (ReplayFast.packedGroup 6 0x4eac0a2890502ee0c6c03881b110250ebe08280271322214c0724393a1de491486c438d804e31da1c3c027064f459c63e417b83f2009c6158185244902c62e094111762595411c85830161051e7c382f6820b1df43c1810501ca05ec6d0814718e104163c181f901ca05ec11e81b50b2a22bc44790ef042205c41f496ad0aee04140c283a3070e52e42fc80fc820b0fa44578891110e150c0bd80e52bee1c6cb568577047a06d44b98105109505ee072823d06ea30920a3cc6f23aa30a20a1cc3927ee328a07ec3bd1451039607e814301ca170c01384728287009c0728a8e81fb0e34072c77d0f060c9c07280fd0f9e22448af83bd028608140a3839302f60fa4518939b182a401c169935b0e7e2f44690801b001a0f544684393828e03f461b4147864e4ac40a180fd0d4e30e419380fd072608141c283bd0f9e22643dc888d223608642ca802725324acc1d7869d10562034601900705a615d439f92ed06264314081854f185a1f3418d814687271f3c4479023235a0e8a0a1c32701fa1ed4193814307260c9c2a280fd0ad2198407e8c2902e61c8c3e7888f221e43bc446911b104a15142ca81f913364eb48c080d729e61824959865b0cf622b440087d31b4a26821c9c3930d4f039407e8a188cc32e0c6144569a5621f3c447910f21de15142ca8c4526fe266c5c193ad23020e8c6298171180a035436b85a908fa13f43499251189e0fb46a58c5687270c9c072861114450c9e07e8393041e0c9c10293bd14f9132626c89e087271e0c54e839323aa2a6a254c8af146e223a193ca8d0f060e4c9fb8a9a830b061443a40e58482170c01380e5064e11ce308866118c5039612080e4864f03f41208326872703f4541438d81fa0c9a0a1c611256231ba07ec38d01fa53e41c680fd1e7e0e4a07ec0fd004e050c631428186de556c1b5414385021dd407e8143071a009c63e87cf111e443c44688250a8a07e42ca872926fa2e0c8c080d50e9e05c436b86752a220e0478e4281871a03f401383930286336c34883e908e60a0424286f90b562c846fa872118fe03f42ca85c3004e5a642548991074a04940908b5f23a22eaa140c7cf111e408c87781f9004e252c0be86892c5e1b5c1f680d5144a1fec140447387d20e341c98691004e03f40a18cdb023611cc24286f90b562c846fa872118fe12a63e7888d22360e3407e85950b86009cb4c875d13220e9434e8b5f062614840dd82d52c4d11ce3e7888f204643bc0fc85b3004e252c344962f0dae0fb463f912d0e5e11cc63a439381fa56b21c6c02701fa30220a1c0e501fb03f41c6877d0f060e4c54d81c30286328a0e1c3e906e63abc353414386e60ef43c1963b14621f3c44c87b91122221c446911b0a8a09cc637870b03f21cbc3ae869d0386323426480dd2732050c0b8810308bb1a548cf41c386e60ef43c1963b14621f3c44c87b91122457c139968b0d261e84a88954b01aa535c0e1438d8f060e4c07e838d0766151412083bd0b2a2054757900705a656547a7872106621c2c5be888d111e22440e4911b21de221c3ae871b0d3a1b5c189810302522ec48a1827d175e11741aa80d514860e8c9cb962f0a2615a43d084a9192920562a2859514621c2c5be8891110e1c6c36b8bd10b2a2df4448915f111a16cc3e6939b1e463214637817d0a16400c0fc872f07461eec64a914b08ae3232120d69104810e3607e8a9a84830ef4120838c87671df4651439381fa1e0c60a40fd87660ee49ad83e907260dcc07e86a7a00e563435394dc81fb0ecc1c98373040a502c3be8c1708b22244443888f221e223488d8543052a0e1410c8595004e4a6495983af105a20d44158889101a0c6c40a80fd241a39aa40ac96312ca1c2c391846f2d16303c3708749108a1c5a370c6e10db21a7a1c9c3b30efa0ee42ca8393200e0b4caca8f4f0e42150c40a835706aa0d4c17782ed0cea290c1d186e30e92443c4a588c7278a1c6a40acf4f0662401c39f872105a60ee49ad8603062611645d8888f22862ebc88790308c071afcaac8dc687270ecc3be8a7d182e0e143e7888d22361c2c391875d0a8645fc44888870432009c5de83930e3a1c6c30186d9075e25944b18c0b106a400c34f8c0e87671df41f489e9076631c422c888f204646b41d1888d22360ef40138723256620541b991990d3a228436b8a93180d205622c8891110e15149b68459111a446c959929911221b8436c8219130e262c1d78bc5106a0e4c34f9148876715141a182190b2a16cc0fc872910ae1f3c5c6937d170622344478891074605cc41290ef221e457c5b8874f0c121b6405b957d093a0ecc9ff80d70276071c2858bd90cf622b440087d31b4a0cb41c743b38f9e22444438545004e4f5418f871d101a205441583b30a8a1ca442b86d90b2a1f3c447910f0e9e18242d9888d07ca446c95988f90cb64c4205bc5950e521f3c447910f0e9e43bc44688250a8a2e0c0b888570dae4df40fc85b3004e209c1b58325071e02dc3d38da508ea2004504880d063e36ba4f4c9e91519038e54986d70e921c5c33a86472a22552c0714a9384e60da41b88169032e2ec488e49e987d20d0c0fc8b4d00e6150c9e2845922ce22441d188870e3a2dc44f4967d14e62a4c32592e896e309041de943f16e2502a1c6c11b07192d3622c888d111e2094877910f1682) (ReplayFast.packedGroup 6 0x88418d9286844306b42a1827b170605c491f86d70b2a11f4308846f0346170c110832517121f34480807306d62dd213dc1a304f628e43be8ac484f7150c23781ad09c256d49fb923f1706223c36c90ef04f64eb218dc7a7071e0cb440f87ad2ba909ee0188729111e443c877888d104a07e43d38817071d08860fc88af111e43bc887888d104a1ca435441b1a9a642ec5c141af98522a342d787ce835b1e0c00341799a8e30a20bbc2f705e609fc86840db8ef211cc54e40d788e62a8a059c0150a91001e1d180071b5a0e8c00388c102c5001e3be83a3000e0ec461c403585a6487a003c77d006a0e8c29c859506560dd406b85c9111e43bc0bc81f501b63abc1db80b307c626c465189ad13664fbc0d68bd1084606141108c85138605dc0038c950d6e06c413d8024800f132c44681c920aa4124ae3810926ba117c48281af0a82001c37386db0d3d06b619580d701660dd401a83a30a7216542e4888f21de05e40fa80db111a0edc1f181ad0d6e0c6c6429267201e305218dc9b30a7216542e488910fc2221c265843922ee305464686d705a62ebc26d41ad935a26c40fa9055025a32543d095c71a724d7422f8c8d035e06b43c988b3182a175c3498fd484f70b740918312844303541c9418587c6029432b82c70592143c147827b206505e60b180b38efa0cac06b8035074614e42ca83750b92223c877818503ea036c44690551d5e0edc1f18385004e05e460b89b513720b4c7a7963f066605c40bb860320be537c189827304fa019408193b924fe088405981af2c7105e60bc83a2830b0e8c29c85950b92223c0d1831b1725041e0c8827d07d5035e06b8c29030a035e06b8c6f01ae041c168d2330765035e083832b06ea0e8c01a80d70efa14e42ca85c9111e0c6c63840d78a7216542e4888f21de07d406d910f111a0724412905509a616cc80a8b830e520f944cd9209275a1b5c37586dd02e205dc5ec80d706d60c941c7825b05a22014404878d113e11840d7841720590fae1b8903105dd041e0b1832b07d60e8c29c85950b9222340d18825111e443c8778375020d0fae0d18b6a86570cac1d18fef0a7200d41f58a9b074614e401a8fef1122221c1f5877d278a4e4a239d23315190fae448915f111e43bc446905503ea05f40d492872c0a58ba195c3a302c60fac3ad832a87d70e8c29c85950b92223c0d19023235a05e453843d5849a2dea083cad7170900d61d181071b5a1e0c1d1803507621df461c43b19fde223c18d8c36820f0e8c01a8de103462dd201ac77d074600d45198fef111e0c6c3c18a30806b041c3be8ff307460ec43c18343070a0f5401a8ca287ab0e8c1d88fef111e1e0c18d937b15350ec63be8783074614e40d185951fe617244479023076229c48d68bba87630e8c3c1817902c506c609381b08727437c60a432b83462e4c533877902fa58fc5c8403f808200fc1b8421f876e0dac929837106660cc413c840527ae022c146850f062a0c3431a936082c7068c5c840359fde22448af888f204643bc446905503ea14e401389b513722a740be92130352252c943962f0d1259041d886dd006a02d4417881b02c61e32083c77d043e0ebc1ea821f07460ebc0838a228637443c2ca86e321c5041e3c1831b1fde223488d905503ea0cac1ba824507ba0e940838c7086573fbc447902326e61c8c8d68aa2843f1e0c10f8185830a0e8a10fc7830efa0e4c19583a3043e48cc23986e31491087e1ba81f9074609141ee83a51fde48cc4469055043e08840d285130a2a040c8d2916719d23fbc44887e1110e14e40ab815901aa01bc04f89c31802192c8b0871687271e0c19583a30efa0faa195c7830efa0e8c0d1832b07260e8c0d18b9103460dd412283dd074a4ae45c94473a46640545244185830a4ec480a8c368727459c505432b8346459c1c941638656058a1f5d2332c86459c56243d5a2e20e8a1d7c1a317090e4eb218a6e86372ea465e41a383461dd418d41a380e2068c08280271ec10c6e0828027063631fa1c3c4c9084248aa193c02715d50c6e08280270636177c038431b8eb6068a0d8c421132d068e2e181050f1105eeb4e81a282f31c8c25441458b2a482a072c4c528d901c6013810518c607e40828595004e0ebc038817901ca23fc457967d111e0e4c4df40e582f605e403883af020a03942e081450347155c0d185a907f2452c1f584952ad25adc48b417b836205e60bc817b0eea22bc447807103f204140138c75200631e463f8ad118ed05ee0138105115e30244488887111a05e43ba8cdb2236150c63f872f0eba1a74a2086fe82f30ebc0fc8105070e4892038c071020a039418d817b0aa205e43ba88af111e43bc0fc8595004e08440b8832727ee31f20bcc0e502f6009c0828595115e223c8778891110e150c0388cdb18564fdc89d817902e2375427c432783f2009c626967d247e481c623417b80e20ebc082817a863704141d78a3a80e301c40d8c105075e0394531854309c2009c0d886d716de05e20d8c105247e05e2038c071020a051601383af03f22e7a038c105004e11bc25580710eea0c9a038c105004e2dfc23784ab18121a4cb458105004e0ebc512844d19b631fc01381050b2a172460484cb11221f84446911b09a607e407281bf043216cc39787bb0eba31dc25291f723262f1c13982f701aa)))) (q (q (ReplayFast.packedGroup 6 0x9ee7a183451f3d070601a83d70cee0de41b981c0806b1e0c01a80730efa087e58a8b1723aa2c6201ac03506e607ee3be80b881ef07ec07b41c1a8d2507201ac37900e600d410f83bb04420de40e08072843f00d41bc8073044200d410f837900e6070439e81fb85a64ef40fd8398843f00d41bc8073043e08860d18a670a8a068c2ca85c91122221c533938d0a2a24ec5c8421f806a0de403983db2856568c54d41c18a8656d4447889121de221cb418a9b278a460a07bd45d212a516a01ac3b70cee16ac39b837906e600d48008d0503821a6c07b41c18e6e07042568045277507062d5900114864eea01ac7370dde00d20d7d0792a4e53a427b800d292246c20c2c55120f2597c27d91b1032630fc7f34143a8b21544b2f914d20f2013497682ed035e0bba06bc0b7076e035c05b80bd035a068c2e183dd049a0b4c7a9839902861c3c07b4143a776515c0a7939081ef516413a9557257e4bb206bc0b7076e02dc05e81ad0346170c9ad83dd049a403c169928b073203dc06b86bb0d9a4d0484c40d785a60e64a2c935b02864bb4440816901ad050e16994590285058e19e95bc828713f483c814281af427ca21946f277502f60e0816306ea06b405b877d076e02f410f819525ee1544b1a837106d60f9c0c280d6817b06542a880bd043f1b5c46c8c168383058c0d680b702e70dd40ca92f70aa20edc1698f4f2b2a3fcc19991e709ee180c696870f06261a4c2e282ec817b0dc405e836a82c7058c53e8173016e06b40bcc3b705a63d3caca835706aa0d4c8a684fd05de0bb42a785fa82e7058c1108a7c82c716540e084811122058c0bc83730a8a1df40b98bbd110e01dc9ea8ab90e3905ce2ca8481111e43bc0bc806f12f6040c0b941c1816e07d46b6897b074a040c9ad82d31e9e0c4c199860282c7058c2ca806f02f1058e2e1822112f6040c0d181f51ada0e941ee824d1b9a02dc3be85950902223488d81ad04f60b3c0b88163043e1a749598c1682c72ef42ca84811122221c2a2807d05a2058c85081c085a3302c0b1854f297d087e9ad831506260a3c14682dd05be474c199833101ce17f437d821e84f716540bc4221816e170c0d181b08383191c45f41b1876e3abc5bd900f05a63d3c126928b066603dc30183be835f1244afe417383ea16540b941798a8a06a43cd848082e70f6c8a341638e3a1c2c60b414389fa45349dd94570c3e153c3a940d786b220f427d40bd86b2594a05bc0b703462e4405e80b705a102f663780b7817a02dc06b8459111e43bc9d685b3111a1ca449e816308ea11ec6ee8a08817b068c5c280b7817a283405b877d028502f60d680bd0aa202dc06b81a308b2319c446888f112243bc443817921ea05c40b98145144505ce37285c30fa231945228e25120102f60d780b783ea035c05b80bd141a05cc0d8967d0efa28ca0d8ca0d0efa323a0b9c375035a06542a88245230a3504273906d074a58d436b81c0817b02dc1108459111a415405e81f52cfa288a05ec375035a09148d981a5065502de3be834301ae165401380bd141a02dcabe854308b248fc36c8c8f153a2e0c4cd888d111e05cc18f882521de443c60b881119c60ed205bc0bd141a02dc5408459111a223c41290ef221e2d0205ec221115e2234448915f151a06c49099503180e415494381030352150c05e81c700de0f6c0ac40bda0aa4a1c0819213074a471c6e681a3223606b42ca831b06260c5416b82d5017a0cb46348471086e42842fe86fb04f502f605e85c30bda1bcc13d890121420a4c3e6806918ca0b3c6cd81710da20daa13dc273051a09ea196cc71097607d43918dc92b850c6e34e92b318e109ee8e883708443035c63341c1a302534c44588d6835f0ebc0fa81ae82c7068c5c540d78efa058c06b8c6e82c7035c0b191d518e1058e06b81631851035e3be80d702c648cc0a140d7875e068c5c880d7044206b206bc16301ae06b42d481a308fa4fdc5bc8b2714c9058e0e0816304f6058c0e082d082c707040d68163032a16a42a884f707da43648f386f30dae2cc40d180d7175a22bc2658891263e3054323864b0d262d9c139831a8383058c1ba81ad032a4bdc86c85a923ce1bcc36b855109ee035c598923f115e22441f68c070d26371c63284cb03824c7a18dc2ef03fb3744362416381ae0c6c0b182d1154206a40fe95f882c7058c18dc0d706360cb40d8c8af1122457c2e181a3025a0934546921303520e940d8432d835a16a423e92330efa22bc91f8891153a2c6c643431b8346035c5c285c3034604b412681ad08fa0c6c1b98c1f0bee384218dc1a30efa209c5388543115e22344478b9d104a43bc8878ad683633c8ca64890081af06c4637831b0362035c51185432b6a2234196817923aa1df4638432d848a150cada8891110e223482a890d094e0cae9aa83a509cd0c6e1d781b1835a035c2a88543063648cc0d883b28637068c5c881ad01ae08862a885430361035e0d1822101ae2e6c13dcba90efa32f206bc0d7044222bc44692b1075e09ec0bcc1790efa311213dc3af242609ec3be950284f71df40d681a30b2a170c13d87cd1202301c07986932a2109ee63881a90e16440c63240d783460884534877d01ad088611082d102c6088613d87cf111e443c877888d104a415430881f90a8611bc394923f26fa2e0c36c803102e6) (q (ReplayFast.packedGroup 6 0x1c40038031036101c603380e301b6038c64f800700ce05cc0d6400780ce01c4071877d03821df403380b900ce001c01881a307a9019e0718b16800f1df407181c7000e0edc010833d00620f742a884d9201e0b4ca0e80bf28b208247f38d5b29c6072c0c986d1213e14d41468067061907060e0823d816e2c5a0e3c35d162d070605c8b56800f038c58b8007193d038e3c380e2835f41ac24982eb23bd051604994f4828740cc84f8025073a0cdc1e94123811e33e2071c0e30246050c05b877d035e008401881c1067a08f40a28031074a071c54c81711be6273491a83a319421b5c3ea911b26462a4a0e3c72903f209cc1b38371064a1b5c8c0895f11ae035441296812a2507060718143016e31b20d7c0e3028602dc09180310efa374c636814583e232820a1c3b7035e048e071877d06ba1df407180b906e6008419e877d01c606b40d1824d02460edc61c897706561a74a6f900b201e0b4ca0e80bf051a516410481930192538a091c1ad0aa2048c0a281a30b42475445791cf1726323c446888f0ad645e434985a921de084c93e8c968247475451940e3962a071c0e0877d0246008458c8143077a00c458c87230b260cf4139940f0a862df4446888f1122446c887888725661a7449a80e30745050e0a18b08838f2c540e0823d0b2609240e3423d806208f46124249961203f4b4c41c78efa2c620e0c123076e06be010833d00625074a6e958d06660a3c0d3c6bf1bc642620d2c4591122293c44382d08247048c58a414381fa4a62091c77d0381041e1b8816906d1041658a8379159500863c38021037e041c1bf824d024604145e74021820e0dfc010824914e50086083837f0246008411e810514f50086083837f179e0084126412395c2041e3c381070246041464f81230062041c082837f047a050c54c9265074628bc03b8e3d015e3f74636847d2846449c7384143820e048c08283bd00620cf41bf823d200e2f342ba812515321b7c93283a302863e040d280771c790696803873f05a60e1401881050796287418f8603101a3dcc67f8fae828702bc4ef8e1b19d9048e083837f049a00843be8031024602e45c78c9f18da3284a8a81f08247041c1bf824d00421df401883b71d5e0b4ca0e8a2f171e02e41f181730666180c7f5831329be354c5d78e1d0182048ca0a8c930cea1a4c42e8c8a804302dc0d683b705a65074a2c81730286008410441078f0e2c541bf8107049a0ef43be803116322c5c4fb8a4f0b261c8c03b8545281e11643e687d7111a224458681710392446c443915f20061d7438e936d272624ec0e38b110d3a191c36b83a315ee069428986ff161e069c90e410786fe08f4565877d06ea2c541db82d300621df458c8b170b261c8c0d7888d111e446c88792b30d3a537c7f5831303820f8c0b981070746387437180c112061d221bccb1906f2164c58b439383521f948af853e86ff00c477f437991862c220f8c5a103e10dd65848b15035e22346a38b1886e700c45bd40d988c612c2039c5912d3100c63c38783006100d64ba80d880631df401a80730062090405b83d9171d0d7605b80b881b702dc64f407380620904039877d162e2c5456585932a7501ce01a8b0880631e1c01840718efe0d5a018c03100e2036c1ae8bcf06e601cc64f8775017101ce36f807286bb036c01a8783016d036e58a803501b601cc58493f70f062c5a06dc03115c101c6018807106e60dd45394071806a00c41ae837f075e0de41c9807101b6299a1d7c03500620d741bf8bcf178a01c45ae92330ef22f4a1c9c77901710d760188035075e02dc1c983b106ba01ca1d8c0b7179d0ebe01a803115c201cc5848819162d0e4e1bf8393016e2a621c9c0b706f22f3a1bfca4f06f22b82018c78300610d660d180b886af170c05c433d803a003c12f82632a2e03e434982ee80631e1c01840fd875a2b2a018c031067a1df405c83db006a0dd4636835707d228bcabe89a7153203f403b827d1c223b7476382a50a363c2a1abc49d2a2a2e5c5dc433d80622c520d3c57725be558a018c035016e2c5c01a80b7067a1df41ba8b090686164c1ab89251242293c58c854b00ee1f34461940f0fae56cc5868acb02e2223444788912006446c42f888722be2c44959939326da1c740e3869d0dc20e8c36b8647034e1bfc3e2854f09f62c3c0c483ed0062404a1abc0b713ed0cf63be80b7162e02dc19e940f27ea2bda19ec0b716110cb62c38577092a0bac24940358f0600d2167c35f2aad00d63c3803482f3173457840f7802a0cf201ac0f7193e0b3c07b877d07720b4c1cc8da1006a0dfc65082d302f20d4c1d182ef0b3219d416f42d18e1624ea167c77d05a603dc58a83b707320b3c16880b902f20d4c1d182ef05da166c33a80d505be2edc5b68ac085bf1c2c39182de85a333ec5dc8ac323ba06a462f8db702f233da167c77d01ee2c541ba80b881ef0b3c00380f702f20b42195c9c5115d0c6e3f188e9268503de0bc83b705a60e64a2c803501ee0824177950f0bda1afc7f542cf962e1df41db82d30732164c167817906a60e8c177867516321c8ca0782df8dc6518c9c942cf859e0b4601a837e859f1df41ba8b170383164c57b8543281e50b20d7c459162d03de2a880f6830b0a7c70540f7835e061201ac67706e60de401a854d0b460f5c0e0873701ed) (ReplayFast.packedGroup 6 0x3a6c0a089b6854f2fcc34d82a71e591a7e15188fc8c6b18d431d830e8d370aa45f946999dee399c0988e8c8d2f009c58845bd8b221d1a280c6b50625116e0c6802487e3009c52f423182de0092097cd591d3604bc73740eb969229643b08afe81af0f74118400b84be046c00384a50d0a116c07986970486055406b800b01d60aec20285d70ede1e22005c0d7023603cc0aa845b0476090c34b8685000e097c1f8800b080a0f1c3c443f1894a03cc00c82d5023603cc27e83f90a02129400c86970d0a097c177c3010809035e25280f31226046c0aa869709fa097c2e085ad01ae27941ee857f08ca0bbc83c8b210eb2140483583e50c7a03f2177c68504be046c34b84a501ae10141d280f302aa001c13982bb0eea0fc434e835916160f3441c911b0ec62c62075c25f0026006c075884f05de05542d485bc8d2f011c02081548d17186c36245bd814641aa18fc645069104661af8353244d005e2d4868b08c60464a4785bd06fe0c7c00b921a8d27040cab040bd92da02f20a1c14301790cb619680bc835f06bc05e4691a83a02f219ec33d0179118623080bc8d1b3df405e445f88be02f20a3c14701790a0614080bc8d13531c05e4687aa2202f2301c60301791a165d380bc845b08b405e4683940e02f222dc45b01790e9e1d380bc8cef241c05e45098a1202f2332cdf501790db61b680bc87170e2c05e449b893602f2330d16b017917f68b480bc8bf3549405e4183830602f2201c403017917de7f580bc8bbf437c05e42c5858a02f21dfc3bf0179175e37f80bc8b9b544c05e45afa28602f22ccd0070179160e8d480bc8adb3cc405e456b99b202f22b4c6bb0179152679f80bc8a831a1c05e453f9eb202f229ccdc1017914562b680bc8447088c05e45018a0202f20d3c1a70179143eb5b80bc89fb409c05e44f7a9be02f2273c9330179136ea0a80bc8993563405e43b9877202f2258cd2d017912b667580bc89574fac05e435d86ba02f2175c2eb017909d613a80bc84fb09f405e42e585ca02f2174c2e9017903d607a80bc85cf0b9c05e42d785ae02f216dc2db01790b5616a80bc81db03b405e427384e602f2254c6830179129634980bc85ef0bdc05e427784ee02f224ec68d017909fe13f80bc85db0bb405e40e981d202f2077c0ef01790b6616c80bc892b1a6405e40f381e602f20bbc17701791206a7c80bc88fb56fc0124473831600920b9c1a90a961c2c82a911b23264a1c95984a11bb900460088172802f004400b41438022050a0bbc01102ed11c600890ce870f00441c344618022426a22fc0110d2d10e600888d2886f0044514422d802208b220bc01110f110160088876874f00441d3425d80220972201c01111f50efe00883be87d70044b2a43e980224c3a070c01101c10f9e008919687cb0044abc43dd802249d21edc01108050f66008840487af0044af243d580224cea1e9c01119c90ef6008889287770044a2743b98022510a064c01101910ede008909e822b004408a43b5802240ba1d9c01112dd0ec600891a0875f00448e843ad802246421d1c01122ad0dfe008903286f3004481b43758022236a1b9c01120690d760088684869300442fe40258022009218fc0110b5213648d742f5ac162cf2179c5992ac90bc630c81c285df00444a642d385a602f216ecba1004e2b4a168c2f115c1093609f949e84930bec0a84245a44e2ec2120c691017908f69f280bc83f707ec00389908443009c49c421f84c609941d2839919dd07ee013892283e3545c05e41c785de02f20e1c575285d008e00882632709007e86095230da61d62008c011000f001c05e401985e602f2008c0110046007c00c8995004e4a0a0d8c3c9154a3bca086c2f5017904162328665092502f657980bd021a02e457981b1004e04120d8cc13021b2bcc0138c09017a300c0868c1523aa1df460b410d804e1e0c60440bd821a304c57981a3004e30245b58783004e302405e8c14835b0eb452392a0834b164c3a3417385ba4812086c9c9273d04163bf8c0881fb10f4221853481e3332c0138b4281c702ec08640d781d6119c4f240b796c2009c5634031806204c409c8e7480633a8c09f8e5c802f13642d480f12b71001e3c18787002e327c003878701c6035c00b80b70efa09046e9803101fa07c463640fd802e1df43c38ca081c7071c0b940b7820a005e0038241002e1e0c0b9823c802f1e0c0b980b7002e1df42a18b190e1645fc0d680fd1599005e0d2872301ae001c12284e7074a05cc3be8783002e02dc2c985430e164f6458680e3097e4b9c58841a582e61df43c180b7163105ce06b80310f0e070c0d841058f0e2c52071cb0d161e150ca0794c281af035c0fd810481af04140038783006202dc7ce80d71536038c61b40d78062001c3c18105016e3e740d1877d01ae05cc2a181a318462e4a082c1050f0e2c0c3be87870f06087a082c0070f061df408283e916e22c5c1d18b77163104163c187870efa041400387830efa00c47ce8b171632069457b41c7800e00c41a441c3800e00c47ce40fd81fa2c620d6cb19145606b20e0c5951a4906b65278acb2c262c220b9c03116ea035c61b40e3a856088206dc55120f25024a74965e817f27dc0d18a2e80e3293c0d18a98800f1e0c00340678a964652010c1711a39001e3c3806701c6036c01080070386))) (q (ReplayFast.packedGroup 6 0x1e1c07d8129035a11542098271048e0b7c013829b14aa297c0bc8a5a85bf009c14d8a5684e31adc09391a30ef643ec4cf84b5084212cc2b984690f021e1c07d8129035a086c013895700de11542098271191e32241d5847284e3009c1388b3f1676434c1698b1c84e3009c1388a0316aa131c2a383ef220a26f2138c97102f228b210dc12721f61adc8d180fb0ef6267c25a8421096615cc23487810f0e04a40d69293004e2d1459e8b530436091c50084c71f95086e5598027043506b601382630e4e260c1d781ad1566086e14d8a5c835b009c0d68a5705360b720d6c0270b3a27640d6829b14a906b601389d90a8e0a6c52f8d93149904a63c38129161505e62a3870b0e4616dc2ce84d3137a21cc88d87bb10fe086c93941298d6e049c4cf91a3096611a407d89570f0e1e042b984b50842147487d877b0a0e04a408e823f015202bc13a909305ee121433a8c7d12e20b7c51f41298d6e049c3c3878102522acc3bd91a30966267c23480fb12ae12d421090fb0b86098c1698b9503f202e44b889f1048e29ac8958179174904a63c08787025231f20bcc3af130504a63bd81270f0e43ec0948cc90a8e07d435b812723461e1c3c08507133e12cc23480fb12ae01bc87d877b05a632a44b88a3f048e2ac40d48a6d274218b466e4129859604a40fa81ac81f71dec35b8127234612d4259899f0f021e1c07d815521f610842348247048605e44ec802704c60a6c52b8a5514be29742ce85472ad6364c4748a4d204626f41388a5a8537009c873911305a62ca2138c3af123105e65c38a8f035231fc930812985a6318a07dc0fb0d6e049c3c38781133e12cc2c384b5083e14c48d190fb0ef605e41388239047e0be41c08129053204dc507427184e20b8c14d8a0f17d62fa45f18b6101ba2ad41698bd485c727f453b8cbf1992331c06e8ab505a6329214dcc7505c628fc51e87230c96151c60d82d313dd09c64fd8b2d16560b8c572417981f61adc09387870f02468c87d877b004e09c41fb817905360bd423982e380f62af2138c0270d6e049c25984690ae612d428e91a30ef609c417183f7874a39a41698d2885c703ec09387870f0243ec3bd8153053727f44f98a031402151c3258723183509c60138cf105a6130a07dc6b7024e1e1c3c0899f096611a42c384b5084214c428e91a321f61dec13180fb04e209cc14d824b04720e9417c85090c8e1b0c17b82c501aa0b8c1fb80270afa12bc261cb2323562d52257c2f500f2392426384738b4e323a17ac2f5167d0fde2b78b0b0a0e0fdc6648511198d0fde29d8c7d2a921b8c60d84c285c727f44fc8a2d05c6009c0fc8a3d251227aa171c9ff14020fbca07894e853714c428e837715ea11cc981427187ee092c1f18af5004903ee35b81270f0e1e044cf84b308d219c42c28573096a107c297851d23461dec07d823f04e20b4c55283c90ec62892138c2d304c62a941e48329025e03e4678800d0e022252097c12f1c921a9c70340fb8d6e049c3c3899f0966161c25a85312346092c11c82f906fa0afc07d8a7510b238cc097c12f0d3504de71e8fa9026e3a7a094c62105ce145a093c2d7095e04a417d811f0d6e098c17181270652107c328948f0c8a15cc28f868b0ba5049e169812905c612bc17d82ff023e049c35b85e50f021d8413880070ef62a943bc90590efa06c478a8ee51dbe1dfc3c1955105864ddc78b965b053610a478947838cae0af48708e131e26050421589fc8eff0afc160904b0cae4ab23bec3771ede0b0436181468ef3001c12582230cee41141bb8f6f03aa546c82542718bca001c2529019204a09c4125876f8de6593a3b0c0070ef62a943b084a50d8a3e9415e87630b8602e47228f891f8205044fd4763804e39147c48fc1028227da3b0c781000e1dec5528f05000e1dec552824b11be170c36182f7058a051c024966d0e02003419c878b01723efc580468b800e237c1254329834e3e5c1a442e385a6001c2578129023e032c35b868b05c61b1417b878106520e042fa9059203259b482545f5800e092a194c78105ee1b142aa83290b9e17d438290251ffe107c5ed45f585ee33c40fb81471fc61714006955d1c5259941a0836e865315548b285d303ee3f8c2b9917c85c70b4c257812905f60bfc08f8103094a0b8c36180070ef62a941948fa50bea22740ef8ec68ebb280450182f3145917d62fa8ae315e2558456345f5804e2f8c73c8a0e8653001c1c087e71e7639cc7db8f831f6a0ca42fa468b800e0b4c3bd8129154a0bfc003837b1f4912be09482ff023e049c35b877b0c420b4c17386c50f0e0b947a08761095e15cc2bf85870eba2a943b1837b20f257ccaae868a8ec70b94065826304fa008c3b185210366092c2e947638ec6147c8a986c90da249342e983d702de386c9b847638b7614d481e85530aaa4bf405683810d151d7635b877b023e0bfc09482d305ce1b143c382e51e82552c3ae476185ce0b947a085bb0a3a14c429184191b1a1d7643682b905762a94345cfb51ce638fc4e98fb28c4318843454753892a125a3a3c0c100ca0092397c3b707411bfe63d81a316151bae18181568dcf1fc447a46df8c2e363236ec6dd153e02a236ec05b152918fe31f8fa28db71b4c3a146d99e760a947c146bb884a02b2354c3a30ee51a9e09c81331bfd04be09b812e8d37) (q (ReplayFast.packedGroup 6 0xea40754133804e3c24b4583e1004e2ddc17a8b2881fb009caa08b5a81d7009c4d240b181d602c40bc80330f0e1d7c096897105ca254407e834325ae04cc09b81391e5e3b0c1a583451f2a3e048288f7e826f3d1c769834b068a3f647d490511f4104ce1cb86b11d5a414474f40fd80661e1c3af80b101fa04b40bc89510152014c02f8133052a03ac4b882e5094a11bc0cd821d1d263a4409b8ea8843b04e47ea8f471eca09ac3f687f520f61e642ea908e8337014c02f84a508de3cbc7c88f55026f09ac3f687f520f61e642ea828a826704b409940eb894a02c40bc80330f0e1d7c09681c701d609cc099c0af043a040471a40eb894a05e4019875f0266066c0758101114e38d2075c179094a1e043bd80330f0e1d7c099819b01fa04b414a81c7003202c408480a9055a0aec15b92d7061a08a409b82e306b21c0426080ea83370a540e38f8d1d4e3f547bb81010cbe0ab415d8f6511563f4a0bdc0b9166d04de26c85a50b760054440817b215e34aa07ec0330ebe1294346825d026502c62a980330ebe04b42dd84a5049604cc19e80b10a1e452c1c684650de60f52058c7810ef600cc3c3875f049604cc252868d0d0604b419e83dd0aa605e407e864f0ca61b0411580b10702066c21f813683371d7c18d83810aa604b42d285bb053614d424590c72502112c1b59479249d02c69578695062a02c40cd90a925020a0214dc5bb04520c6c1bc422b8f6e054a07ec0330ebe092c09984a50d1a1a0c096833d07ba05e436280fd11aa0064180823881fb129436286b30f021dec01987870ebe092c099868d0d0604b419e83dd0aa605e42d285bb07020c6c14d83fb1b8e08ac07e8136845714bc94086d104560dac10095b6871b136491d83f905350c6e1c08daa84971a0c25281790aa6109401987870ebe04b432b8145067a0974aa580250d2a0a541838301063505e601987870ebe1294125829502f2109432b954b06120c0c18dc1c704e60b8e1be8fad1ee63eac3868f5a84571124245837882f300cc09684a504960cf411782270456120c2e880330f0e1d7c09684a504ba4b640bc83090d820b1c284837c82f300cc092968b0ebe04b4252825d25b216ec36281790ca24d4a12ec0f5025105e601981252d16129436286550ca204b419e86830f021dec3c3875f08de2ec40a1825d038e0bec16b82bf06921b44364837d244e0f5c0b881791c920c6c3348027090a0b8c2608ab727a2335a18dce531c6e395471687851c4505e63c0877b00661e1c3af831b004e19a40bc80790af90c6e3c0877b00661e1c3af856f05c601e45298ab10a222aba171c41f27a2332212ec2af061e0b94431424b894a00cc3c3875f04960e0471e8f8102823ea2125d2c913bd087609682e3004e2afa0d7c5ed0bc221320bdd56928c900ce019812d01f6444425281c7067a05ec2d284630b0603d40d784d9094a3ffc31385550b76462494286b70a6211c42eb818d1b1a0aec15c930282f71e1c35b824b2031042623185a50db900ce3c384af02121dec0194109895e0fdc096877b02121b8c26186d7004e170c05c964f18f10426257817b07ee0e34084872303ea16e42d08027025a1694252833d082a113492d824b04ba131c34e92b3063623bc81187e9043a1414285879708aa124c1f684e518f1131e19e84a524b6092c12e870b0b42009c2eb8647098e0fb49a78c78898f07d4a9f80d509d110563858109098210542a38561121e142c34e84ff0d8a1154323849307da169a0bdc4af004e04b43bd85bb0b86131c3c38ba315ba251c05c870b0a2e2e940bd8b312c9e065453b86d70de634ac26084151b8e0fb42d386470bad169e2a390428a2f1dec3c38add095e0fdc288c5a10e4626a428888d70c8e446c99185d6898f12bc01383f7025a130c932878714d5130e242878704964162257c78715962c2c1c6810907ee1dec58c89ab29122c94ab0883915ee2c24252958909922b821c6c787071a2c42239c0a52835107e59e8027198d0fde3c089af14250f865a484c116750bd639489a91516238c0a091f485bf01b4012421b8016139a099c2df094a0bdc3c082df000e1dec1c182f507da0f841fc819d0e02492c0998b051602086c58341338e0206740138485189204ca1f0c2df09ce001c1ab83e107ee1a844f3807d13f90d5e3bd835687ef0b7c2738abf07c30b7c27380af000e0e0c71e42f585be139c17a80af000e0e0c23785c30ef602e47d48f391f4e38f430988470d4210ac6a142f5800e0e0c16f84e70f0211bc212877b24b6092c17a8d2b1102493c79c8f811f4e1a7c71e42f5800e0e0c0ce870124960d647d88fa71a9a3b2216fc5a50b7641e4252853f092e124c3c795390afe358416f855305350b7e0ce800707060b7a171c3e10c910b7e0578fa71c7a3ec43478ec88537114c224924f0a5e2502099c3831d9a492c4798afa806300c47358e9702663e1213ac05b004509c634c82711cb204fc74342718272407210dc70b129d06b681d80b310c905e617a8b3a825309d417b4127949a091c4fa411d9dee3be423b8ef481f71dec35b812721f612d4259899f2346147429884210ae6161c234878101f6255c094802702f2047411c823f01520e94057827521260bdc33a89710eb905e609489d904361dec35b812721f6267c8d184b5084212cc2b984690f02) (ReplayFast.packedGroup 6 0x3da21e5c2fd1ed1057e1e5825502be02fc4f844e38dda3f6218fc525063d0b86ade82e0835306a457442a7854e138a162c03d01820b122d3c67d0ff1167640183188b070adc4c2457d86060c0411b4561849e002c12a4527836a497411c82fb11bd148e2f685e5076647b228cc51f2651145e013807916aa297c43e8adc8a2351a4348450f9152009c49b419b9e1a3b74768819a8a171bbc37a83488a0b4bf492d906a89ff2bbc0d18bfc89d31bac36244e585f6055218fc52309ba0c7a271ce412956387a263c0071615130e0eb90b085df0c0c177445b85f21a520ffc1ff03f229820ffc1ff159d064e0c9845a895f027ca11421782ce085a241c3ad0ee50cee19d877288e7001c5c0412981de04a2238c0791405033e067904c88d73c1c7878e111e163bc43928e8886fb001c1be44558d6a1e22227cbe7004e2bb2226ce211c760d1c728401fa002007a20fc25f04c6071a20ad5710b150fd61b78d7906810f861568da8877f0efc3b5934c877f001c1e1935b077e1cf42cc877b04a10ea68bd875084a7094c1cbc3811dfd0e562718f630f823afa1c6c47110c90de6a9b8367026d0d163aa874282c70dec0838163026d0cc628f852f0896493218dcd1b0e010bd62b9966e85c70f04a2c42e186d204da05bc0b717ba283c5ee8be485bf19b433181c6858b016c012428b93ae001c512426f8c0218bc3d8425d89b209746e182c5009e189c4ee835f051621a4208825f09ba371c13742c584ba189c26c92fd04be13746e385d685170b9417385b084bb0974145835f1b850a6e1208758851709742ec828a84b7096c05d831900aa4ed2145cdb1051620a4162825f09be148c28c829b08950b1612f84d90a461464516844b1bbe067c09c8d44853702341dc428b90d20976291851904ba001c6e185190a46113c15c837a84df193c508425dabe61122125c4d90e05041e10d810702d256f409b422b86aa548a10fc36f1d7a04da10ec97f0621086e1b8924b026d084604685591281082626f8167211506be4a080a6833718347718f0f04de3a220bcc5270a46137c16f406d8a3a1484036417794422bea0b9c03d008a079a09bca210267001c615410d821a0dfa008c2630021049e1a1895c821b17c40d74109829659b2080c2610e8d03f613286cd069103ae3ba8668805304f401440b1834e05da03cc0270f02005c058855500f2168c9539059047e03f40758abb0eb634a49f140fd803a097c1318cf105d903ae01989cf0b3a1c8c05880eb00f2416411f964f0dae168c26c8555002e16ec4d580fd2812511c93988e9221e1d24080867503a204342fe80fb01a20e52080c5a30aaa5024ad7859d2c9e1b5c95384d9002e16ec57a86df02021afc16240fd816203ac03c85bb002e1d6c2aa85a30ede0f8c07e89cf20b206544bc84d9266a0edc01281270836193c22881cf0211049e1bf846b06910426058807901d6416411f89ab0066167439181951a56593c36b876f0eb6005c53f943d0e0e533c938810191d2443c3a486750d8903f60ca800900264cd485580912896372a075c0b10066009c4e7859d01fa03ac08086e30a7a364c57c8109224a2b22084cc27074a582a080c59d004e2c0459186e524be44941d28c270e1103ae05885550b46174c2d180fd0066273c2ce80b10aaa1e0411f80eb041242f469586d702020eac92f8d770cea02f40844101804e2b24566925f074a1a42075c0b1047e26ac2dd8781016215544e780330b3a08fc0eb8101024e064c2d180eb025a009c00b927324be23b44788ac910d62104ac48adf267e051c57e82e126a21b2c57f818101f60062093c6d70cea26ac6bb4101816206346b981d7032608fc07589cf0aaa00cc01380171ac218ac56481092ad61b0c9ab88ed294611444358100821302c411f80eb025a273c0198027002e2b241d5956b11da23c443588412b122b7c0a3906d208a11cc080caff082655da07ec70b01d600cc4e7859d0162009c86983a924be43fc58086d7217a063482c823f1ae643945648693020103ae01989cf016215540df802701d6049c4fa8969254e2b242e98b010aee582c1d2925c81d716741e586e524be2ddc89283a5075203ac95389f122b227e2075ca2d0fb61c22058c781004e2c5c019859d137602c4013854b1b262bda058c0b1139e1c8c9f140b180f215342d1875b004e0f2c00b83a50756087c4ec96b10cd21a4416983310666180c1898121176233c4a0482ec80f31e040138b1716ee2c4a019c027161e005e019801701621e1c51240178f0e1e040588c7d00f203f40d480eb0e161e1c05891d9161616840fa910918f22644631801718ee042436b90e311ae23840b987dd2c3231ca084c1f50b4242f48a5817118e608440b987d481fb1e1c0588079037e03f42b796b1170d03f63c380b10f0231f45bb80eb8ef61e1c63f80b18ef6275403c870b01625a1c4ec40b18436009c01989f680f31e1c03c8027006602c4a4b89f681631e1c4dd807980661dec3c080790ebe27ac5588aaf2d622ddc555407980660fd40199497144900ce01987870ebe03ac54780eb0162496c82c87810ef600cc3c3875f0ade01e420f8b2b2212332203cd0590ade496c09680791e1238442608109165e2adc8848cd681d7009c05891650a42496c82c87810ef600cc3c3875f22ba03f40998a5f14a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6a129c2c1041f0bf40e3410d87820b4c0868598840f001c16841d1800e31d20e5c77b004e00cc03c89a2833706dc84041738366062c0f6415d84524bea09cc027281d04a612f82630105043e10283c1073d042e0d9802481bf118ca47850b086102de1038b08816b068c58440b384f63b3a041c495038d01a61f183b080cb1e1c3bd806480b3016403482a9106501a6034829d0d823d9a034c6c11c9501667aa8e350d820b3202bc5512c9900dea398f8f052e3d22000c0010ef61d6c00186b5083e0bdc0e380b500d202dc05980590cde1f2c06f80371e9a388432d8942806f015c7278e090cb618cc01b80830d45015e02b8bf90cb9037e3e58f6b1eaa3c9c715865b0cba1f1c3f687ef1106203c2ed831d097a3d92059c76906290166001877b083e0bdc0e380c5016a000403480b70e621ce439082d7000e1ad406f821b06f21b5c073800d00b202cc085825081670a643f383d50165037e35a8003000202dc003875b06f60d0c06f8f0f1dba3b1c771865b0c661a8cad4826a81bf001c35a81c70ef6107c17b80b505fe1ce42c4858105ae16fc0ef81e303a2037c08780f504a20fa436283d527ba1d945d9410f838e000c3bd841f05ee031405a800100d21cc439c87210b0215d400385bf0eca20c469d828501ce087c36b86fd0c2e1f64085c44f233213fa06fc0070ef617bc12840b7816a083c0e382f905f6000c3bd8001083e0bdc05a806905a6001c05b82530702117205bc1c705f602d42c482f9117a1ad4001877b0002107c17b8069018a001c12880590012012401e90b908d501a62c482d3000e031435a804500d20be417d8405041e037c0c580251fc6094402f88cb1de23b747828e891c220a8c05b40df800e094a034c6b5008a1624003820f1fc60d0c237806904a209540e583c70177062c1f440699e1e3b74763865b00d102d635a81c705a60b5c00382f7083e00043bd875b00061b1405a825104aa0f1c0df87730e220eb42ff86170c32058c1a1947d0e5a075c1fa821f02ba34ec854846f072a02ec7c98f4d1fa2393c7eb829713a102ee32d86330cf622e435140b585ee071c062875b000602d47f1846f1e1e3bc476e8f090f0a18c477188ad05f6220c74484a10bb502d60038397038e0bdc062800300b2002485c82f7007a01240e3817326360dec3b9834305fe3b1c0cd4059800e03e42378f0f1dba3ad432d825906860dec77f40018002071c17f841f0d6a0b5c02c806b8caa0eec24140598d6a1b12000c1c70d6a0bdc3ad800300d60be40008f931d563dac36282950cae19547eb87ab08de11dc9778fd080030a5432d80591d223a4c319893f0d460004041c6e71175016614a80591eaa3d9409c84a113120c7202cc05912b101ae20f86b500d61dcc1dd86c480d71ad418a828f038e107c38882d7065101a630694a704d50196512802708e1000e003800280a702d402c86a50711000e029800314e9014e0298f911faa04fc73e81391d520504726801703ed014e7c88fd502823934786800700061cb47d6402f884a158a016c61701f9000e7c881291c9a000c7e78fd5085600bc06f802d025a014c754815500ca393402a8fcf1faa10ac0178fdb08a61b141548083060e0bf435a879d1f8a3de45f887af0176139c1d5810a80cb01543608fdf09420a24041879d0f4a1e8c3d7888310e2204c08785db099e0f7c19040538252037c1e58256800704a4726805301be00b4001812d1bd201940358069050e3d2c15081c6850f41b497e85191b3501966bd86c480a7037c01690b9050e01247c886c11fbe3f540948e4d01be0984016812d002a014c03288651d5212845e5828985463d2c1728cdf1ef10a1e09480df04af139400c412982522da406f412981be0bf4498801881bf000c7b480df1c9a04a47e7943d1fb63e4414f862f025a226c21641299ed204a47ed80df1c9a3e4412b8ea902920534274801884af0a7c302862f07121ffc442864d08523f52094cf69025a04a47a58f91052e432412b41299ed2037c726802d000604a44988e7c8253001caf98fd507da11e47d6896702523224b1a8380800b41f418e80052b822042094c96706be165c7f040df81be0a747c840df825a015c1438f90805b000c14a8f9102523d2c17b802d1fb6195432b92ef1faa3f3c01d80df1c9a10ac786814b1d52020c3ce907b1f5a0acc7b48c5b0a49037e09484fc805b04a417b89311c9a0a2475481291e9600b47c8829501be4902144c12907960bda094c53f1cfa3e440948e4d055a0aec7b48fdb051210b6754814d1e1904a629f8e7d04ee04a4001812d1f5a0ae41558fdb1ed210b43fb453f9f2204b44988e4d1f5a0a5415c82ab1fb63da43178057293114963608fde885b1094216840d1f9d139e19094af01050f2e0a58f0c8007000c27342a1805a3f547ed86c5085e181c15083ca89fb24c417b4003802e002c27e8f91000616c227ec00b04be005c07984fd0d0a244c292853f1fb652342d48b210b62213c8f3870f032a4f4c1d8453f9f2203cc00c812d0c8e1b141818ea91e660f2a292cf9101e600640968e4d02aa417429286c105f63f7c7b4868118b5149614e8524800706fc7ea846f025a03cc29f8e7d052a027c72685b71fb610bc042879f0f461ea44098003004e0c8a2dbc295055e3da402b82868b63001c33f452585f6) (ReplayFast.packedGroup 6 0x18bc0e387cb0fb218b417e863b083e000c32986311a1e0b5c1a4838106f642840eb8d79231518c631d850d05f2081c1518f471d2235f47a687c91e8a01243184633822a052c103814f0c5e071c3e587d90c5a0bf431d850d05f2000c6d98db11f1a38d474c8f930f923e2c02486190c6340e41c0913306f6075c00a8d79095918be4ad86c30fb118b671e8f3905463e0208ac2071de204544ad86c309cd045677882070c5a384408a86c51e16139c14f87b31dc50456001862d1c223c2401e841f040e1b04787862f05ca3b1c07982f9287a04547838477010e0b72317c0030cb63c240a48e891dda03cc3fc943d10163c1c3cc89528c5b3bc4103806f05460aa414e8edd1e163b8c6f581588aa706d423e453f9f563e0414f8f5a8a0b0a747b542d18292260401e85c101d20ee41ee8c33128100de01b82d11ecd139e76e82a51e1510a67d38fa908523eaa271c6c3116111f64c0847c899f41642824279804a09e48cf4419870209cc1be409381260e5a0d7c419072d015e26c803d00ae06ba1a0c3811dfd099606a85de81cf154c1cb40b58a06009c56a400b80020f1c00580998ef611ca005c1a3098e026411d85c3016a1cf4102800a816b02d43ba83bb026e039c04c823b0346150c2e186b524d6046c0d58b171ac64aeca6986750dae1b8c36291551626195c3298b630959039e2e1809904761ad493581ab01ce557c1a0409983460264132826326b622dc4944099822a0264921446994ae009c27243ef969e009c29f40fb857a0e02032c0fb00c90d3e2b783ef069e03e654886e30e1603e2213c04905ed0d3e23484e7069e138a1f7c42709aa0d3c64740f9a69e24ac1f784e502fa133a032c0f900ca071a2b0c6c506060062003c0070ac1145e00385168a1f001c28741ff800e07fa310c00712f9058e003816282ef001c0bb417b800e05ea309c00724610b7600382dc8c1b001c56c41b1800e06c2078c00701e10c9e00383268503001c14040eb800e03aa303c00715b918160038b3281ff001c07f4601800e2aca2ffc007122117f60038aa48a0f001c28345fb800e19a22b3c0070acd06ae00381aa8bef001c814417f800e05fa2f7c00716bd17ae00395488bb7001c66d45d9800e342a1bdc00706f5094600382508bab001c4a445b7800e2512127c007049d16c60038c7e8b2f001c4c94593800e263a2b2c007199d158e0038ba08abb001c668453f800e335a292c0071551140e0038ba289ff001c63b44fd800e334a274c0071381139e0038ccc89cb001c55344e3800e2aba26ac0071561133e0038b2c88d3001c59a4427800e2cda1c1c0070705108600389c68793001c5c343ab800e29aa1c0c00707010cf600383c88463001c63d40f981f20194aa840f980ca005c35b80fb003203e481d84190aa6109c5fd40f981f61adc12f80f90622087615783aa81f3005c03280fb00321adc12f8047071a006c08f80f8839703f41bc40658d8601920d6c0072a52003414195d706a64f4c140409b913a0b0c103406580ca528c1cb8017035a026a054c3330e5d026e054809a835b41b445840a980ca528c1cb85fb1161019600b8065007a1afc05481f71a760cf443240a98292053c4cf40658136010435f849d043a005c0d6806526ee02a496c84210969019600b85a30a9a0194762886e80cb4164032903b00b6278c7d48e71027e3e020d6c09b008207c435f8241002e06b482c85a303be073c0ea8727217a3074993870f0b0e11a411841ad800e026c02081f10d7e1274120821d00ca1dec00b9377035a09cc09b8701099e009c03c81cb16b6138c5aa44cf83e201040d68273099d06b6055805b0359133e003877b1409087604d86bf05ce109ca76811f048e087204dc0fb05d9019e003809b00ce294a0c6c18d0b52064c230906888f3107c24881f088e3001c3aa878888d70ecc1d18463800e1e2222ec4d904ba41aa1a5cf111dba0d2c75a4455800e05fc75b8e831d661594758445381420e5a227c8550dee1bc46e84431916210b6229839687d3001c22a86c4879b02941cb427d8d6a1cf435c83c305a60f3413e921e87bf1f9c10343cd8d720f0c2fb4087800e021a1e5c007151d00063bd800087774fdc4d743b19d3e08bc77f4001800e1dd40e480271702000458b43ab8bd638a431d861b069109f613981a7038d072600386fe82bf001c63140bf80f6081a05bc27d05ed01c600380b680171ad416640018002152451a4001800e1ad41e388a10b26170c3a28027072e1ca41d59487111e443c8db81c50e9a1d3c0bb86d70cea01c434a83151a6e02fc000800b149e0bdc3e68207051a0ee2005c007004e002c6ed906d161e36141398380800300044aa815f12fe054a05fc027117a15dc50f4071800e0eac2c99487111a072408192230236009c447910f236e05dc394874d038a22448af87e1097e1b5c2e18027017e2c3c58985a923ce135403843ab97ea1a5a1cfc273038d0e5e513800718e509560038254872b001c63e43898b4652ca190c03d00820bda168c0371eaa0a9479342cd800e0f1c48f87728543001c1588380851303f41b94287800e33f2142c007029604245eb427b800e2c2c58b8669079a20e441d883f2236443c8a0827b168615745ac427ba9b6140c52f426b85f2149a07bc0f705250966188822f061d095e00380790a2e)) (q (ReplayFast.packedGroup 6 0x71c343808b018a0f5c00040af80864a4c05786890002053c82c41818482015c02181992106060437b836913960dc20ccc24100ae2c8437c87370e6651f41208057008606061c080a3028d015e120906d25fa189c12f80430332015c051808d050626341dc4057833241b402186271c4e4bf402b82290eaa349c2a78180845341b402b92fd0332153c02186271c4e1d546b3818080af0664836843d0086189c71392fd04be50f43ac95570af60ecc12e854f1b36015c0b2827328b5066683692fd0086189c713825f00320664051808d122a0a0caab82d5075d0666836843d0086189c71392fd287a06644b3828b0ac200c20ccc54f04be1d64aab83b3045206640b285c704bb18f436242298516096c1399501006104f67068a41027a398a113c57f08ba124a112c225044e08a41ba41398272176a126cb17004e0e52123c247051509267e48f43068e3e7a056c2d70159064e084814b0326049400b82508327052c084821104e61e54060908704920c2c11785f504a204ac0c9902520d645ba124c211055e0b94360830e84230afc17d81c71dfe129408441cb8ca219540e58106828b1a5c27f411d9c323a3c77d40ff848209cc328808707c903962ab8396816b09fc24e81c681530d241bf80a8815b12a40e3408785ae071a034c2c9054e081a025cacb004e0f22000c0690d820bdc0798069287a012c0fb81c7018a255c096841f01fe000414a944507ce0ad41cb898105ba183408e84c51e3e3a345b28ee68003012c17b80ff01e601a4a1e864703ee071c062895700de03bc20f85d9010e1b5c30b80ad002a0234432924d00021d54590855904220b446b48d6f1ad611dc16e40ad81fe0bdc07981f7038e03144ab80ef083e0ee4056898120760b7430680b50a8653c46c38890810f081c32380f303ee255c0778087077203ec083408781fe01bc00a808d10ca0e5c000885501ae0b7430685910eea181c0a2960e80030e5c2a3846300020b7430680b50c0203940a2826c80d30bdc07981c7018a255c077841f0d8a021c03441dd85820f7a043c3dd0af901a617b804b01fe1b1407981f7038e03144ab812d00d23a3478d8ef71e660bf477340698c1a0bdc07982dd0976554405a404b85ee03cc0fb81c7018a255c20f84030142062c0348087287a4a4c02584f907d101a60e382f7018a03cc4ab81f7083e100c0c584df095e03bc04485530366028403485d91b220d9c1b781e50dbe1b1422786b508c5021e17b80f303ee071c0628957083e100c0c593d3066a021c36282df1ba21acc35a862903130f94231408785ee03cc0fb81c7018a255c20f80ef0112154c25790b901420e5c0e382f7018a12bc1038957010e0b7430684c5023a3b9c14b8ee0828b1094287896a8287150c29e8b5082770be421c40c989fa009c5a54085804e0f2a01cc13b1cc9002e0c4825d001605542b08431031209740058039040e0b0c83692fd0a9e0514859842504e6013c31382c702aa056c0f8812d0cea1afc12094ef034e09240648143022202120a1d0b3084a04b40ee8085045e050c1374085849e06fc04287a3049909be5b9822f244e1b4c19d826e8193075c81580c9033205a4309837322aa09be1ac827a84d3120c23140398bae129442d8018801703cc01c82c7058610c483692fd0a9e114429882690f2a239c1af91cb211a1c7c127800b08c509a601c82c31bb609a40ac86c5086241b497e854f21660b1c313947100921ab41a486b5061a106411d8463067a389c377900084d31b1401c82c3086241b497e854f028a42cc31394710092052c060811b0d6a2e6478281430bf90976218828b12a2218c04d85c50862218c4a880c111ce000c23782e504ba09a47c78f551f1a179c7b8426982823d947e9826f1eed09767158e4b04de38c20c4c01708620624103809b058e133c97e82470b9e0df412dc361059d0936409824d063a3e4a126c7fd10261fcc18e8f54849338d47248e4f1c620934700421d86060b9c362418988620a2c4a88863002e17120b0c74508c505460ab82710515045617f82ec80ab054402a40e384920bec02ac39b051500ee1c0947c807304b410381150296053c01d8039100e0b947d486c11c7a3a7c02a8e9f1ee648447d7407d8a4240fa01cc03b040e04540a7862f007210c422e907901e61764362906d25fa016428c854f0c7d00e601d80472bae081c08a814f0c5e052c096861b0f1e0b94a94835301e600e43608343083e000c103807d01c6393c2828f9281c7186c00180e3031241b497e84410c9e42f48a6816108d60bd4299958b0691038e7028e3101c638aa01cc3530686186ca94841f000618ec10e850d0d82109403e81610072393c7e88f7b0cbe096a01cc1891c8e3814704860b08ee00e426641898cb6062412d8ea500aa484212dc60b08ee212430741899eea1f2474a416184ba176430d92fd2072110485e914d211a0bd4040c3ad08c501f67c68ea71eee3f5c7248fd91da63e8432f83190b3a1824363802b02c22014405802704b6206c3df8799106e1774497832f03123fe486986a28077081c08a814f0c66052c31781c70f960bf431887d90c5a1f2c31d862f00060e5c68b8bdb00760a8c03e8f471d2202047a2403b800638847248e4f1ca2391c32d8477007609a41a1844d0986413a318c207022a053c3198d190296) (q (ReplayFast.packedGroup 6 0x11fc23a82f70f764bf46eb40af804e02ba0dfc027037e01c4057c0af18b106fe0a992330eea09b2099c1bf074e068c12781ad074e1f3c44790ef03461654013820d00e207fc308821301aa0f9c139813287cf151417b867525760996255824c841b0e9c0df81a3049e1f3c44790ef015e0f9c0be8eb5041a09940ce43e7874e02bc0df848487b31cdc1b682d309923fc20e4c02703910e9e0138230869b075c12a434b899603220a0c2c7072d04fe02483d880733bc401c8e10827b3c2409f813d0282056a17ac6b707190b161a58169277d0b0e1cb842d05860b4497e42a9823e055a141c7c301de0a0a152c1c709220bb214ec2cf12820e5a141c15b0146025c3e141eb8dae098c16986b300e20e9c09b819d08aa46acaba8606835b081c02ecef1006a04c414e8ee2806b384414a805d026200d436186c1003206143378310833f107c235958708be0eb4364852308c5061601a805d052a1b0c2b581c70642006420f86c10262176418783111a020524162819f015606cc0c583e305ea0c2c0f585350232100202ec05d030a384209fcdfd1c1a056c09f8e14830b04c4771829d1de104f609e815a80bb01740988ec682a30314699405d80ba0a5401a82e50082344417a815100b61aec2a88555291a125c15a8473098a1ef202ec05d00820b940a88275006a57cc03f8295068101fe0c581b303d5017601a95f300820a54172861b07ce01fc141805d0616054402d82750196046420c81ad07e2161cb44812a80bb01040c281d300ba1aea141c1e508310616af985d90c364f7432c407f9abe01fc6914131806a04c428d80f6826300d414a8de681ef0d340ac40359de2139c01a80f7030a0a541738130830b03dc01a8295030a0b94098418581ee006417e86c481ef0a9477840359de23bfc14a835301ee06140209509006903de1a980f720c100d677f8353052a0a0c00c82d300690a0e14a8eff06a63bc402382830bc210ec07b8185887a0aa40c240f78bca178407b443d9dd20a7470b443b9de20a546d482a59dc60a7c785413188720c1474484391de204c4708813502b104c628d8f0b054a146c183813108763c3c2d38f0888773b644ad86c4826339940988156887322dc1cc8070835f06bc1b84425894a244a210c04307350d9e2a5888722be4db458f887a82770eb409d4237823608dc1e3927a80a3511c0cb909328120d9c028441d928214d405583468837044c08b83ae881f046c0ac440d81e60fa204ac089012a06d408d847c8817188c1dc4409859e14d2201c0e507e207a2200c76d06790ffe33a81c6846f0f1c08d8236872b0b1c1ca43fd835e12d21fdc3dd004a0b3c98443f980ae056c08d824e825b04b4b2c40ab825a02aa053c12d014d04ae096812a84a304b41284255825a0952145c12d0be9056e0ad828a82af055c145415982b20a2a051c0a305150236046828a87e3114c14540f381e60a2a0a5c14b0515025e04b828a823f047c145411b82360a2a121c2430515022e045828a829305241454117822e0a2a088c111051503a6074828a81df03bc145414f829e0a2a044c089051508ee11d828a812b0254145411382260a2a0a6c14d05150bbe13182ee868b01e423140538262014a087c6cb06890046008810e844f15c411343e9892a27921f3c61b121102ae21280aa87ab109420443b9884a103a1cdc42508150e5e2288396872b11241cb437188960e5a1b3c401072d0d7e1fc839686bb0ff41cb435988820e5a1a3c43d072d0d0e21d83968677195c1cb40a381460e5a197c64f072d0c761ff839686330fec1cb430d8ca60e5a185c43f072d0bd6223839685bf11141cb42dd88860e5a046c08d072d02460488396813b02741cb42d18a9e0e5a167c41d072d0b1e20d8396858307ec1a442b5942a0742151c9bb07950a6e292802714b10a5e2b28027168d09be1f884d484db27542d8425d8b6e009c48d422184421082115c5d5004e247209dc261027508a615582b90015070616983a0833316142c392dc815f02bc0cc85c308c506661e1935b269a1c4413e40af8b86054c3ba8027030602bc09b4181a30e0e5a0afc0270c0e46e426a4155834e1b120a9c0270392012a04fc09f0515051e39183f681b751e468d40af815e1cdc2ed8543115e37844488c59110e16ac1c586d70e2e036c1d282d31fe1036e2c985970b6222bc44682410e8a0704a95872b0cf2000a057c4c7115e22342d88d4702bd02961d9835d0eb1007e836801f014a195c48a40a5809e189c713829b20da007c12f87350e660f5200fc25f0c4e4bf400f86ef0eae371c362401fa5fa013c3138e2720da0004120801e8143054c02bc1550515007e12f854f0eb242cc1d940018086000400f862725fa41b47138a63014a036a00fc0010086007c934875700ad007e0008043003e298c20589db00ad007e12080010086007c02bc0a1028d007e00092930b56398427c801f05c10006a1e804300ae090400080af0816060416a81c68303051c0c0895705ed06060518228815f000402b943d015e06040cc814f0453081c1c18eda8333015c2554181815e081c0008057287a495402f83830fcd02be12080570086051c2d5800103f6090402b80430146022c20692690d120ee42f29001029e04dc08393bf04560d2a000c24100ae010c0c0840d24d24a4c2f480af028e) (ReplayFast.packedGroup 6 0x44ac1d484e48117134c8d687231511002604a86c3012a0904126802100120a54070817d0112091c00980270ba2173c3bd808b0c9613d427284b907023eea04ac0b7012a093400480e1004202241238013004e17442e78149012e022c27a86fb075609bc3e18433124e01c416981c6812f008404485cf0ba2038404a824d001205f41238013012d02de07780b6812f0084013864b011602f427a8d6109ca1f0c25c87911fa5022e3258027090a03e4371815e8013081c13980e100420224004814f0116025c0f882f705da0b540c0827305da0b2c17b86750bbe065c04a824c830315342d1861d075e1f0c6954009840e09cc0708021030e063c2a685a30c3a002407480ef03021f0c1b19086801300842d184d904e602b4070817d093e004c2dd81f105da177c06882d50302002400683d70416162c0a4810e831f19d4139818f05da177c1658265032f009c00981ff00e203840ba80210112091c394874f11ae238441287dd10ce0e3c91a832502e20a0424286d727da07420c7c41109c5061e103827301c2008426482f7083e01c407480ef03020e6c04a824d0042022412387290862191c2af8484830306043e18d2b06c64dac1d741818b46153437d87912a0a0f5a0bec14500ca00820a9c3bf00e105263bd80208233004c0254103a37211a2044c0950112040c0ac802120b2093406a8027035a04641bb8485042a05f41e5411984e60b2410885148207022404a824d01c2046406a802120b2121410a817d0206008482c842100ca054a044c15b0112040e05181ac8113056c037815702060aa4070802120b2004c04481190042416401381491912157425c8f088293009c0a4815307264a1a0a9c02709ca2b6c14d41498a0621442b140958f020082044c421073603bc0ad4013802602240a980ef02920084121841f07ba046c23e8159011602541a041538042004c12180da82930084121811101d2055a044c01302920224120824c829300841219059004e13a408d8159012a1212086c24302ae2a5c07480ef07b9022600980210486022408d90b48113004c0108243081e19d41d282f300260084121808901b7046c0ab408980261d14010824320b2008400982430292260417482eb01de03a424e8089004a0984aa382208113022c044838101b5038600b802081bb0f0434840a98a9201c201fc3dd0d2a0dd404983fa803b024401240138042009c009823f07121e04126915900e21dec2ed91bd18b1004e010801d007e42f46b08171031e065c01080170f02141c12685a30a9a009c00780a917621f0c2e9877b01ba01c42f59235015e25c43ef80131a660314471827307fe1d3a06ec01101c21cfc1bf85310a6606ec6e3832f072e515405340a98c3a189c0e3815105ed00fe36b8021002e1e04283824d00ca009c27f81d1097a037422b877b12be16c403881470782445c33a84b0803b00842428781049a02a4038801d05a602d200ec48500421e0412680a900e2007400b800f0b320b4c086873f0c0634041c086fd007e029a00ec021002e003c24280650b761dec3c0824d015201c410283c105a606641718741016a0f4c00e82c70c6a039c1cb41338bc21794058401d849a008400b800f090a009c1a7864b040e02a40868070801f00740078d3303e102e61698070815f254443181211a65004e0108017014e277c009895712e102a637184d30b42008400b8065004e07e46f9872923020a6c8c684e48043072405481370172093405786e30a7a04cc01080e50b36134c0138153046216e40fa8fef202a135c446888f112201c41f68887030209441f883bf035e129c2ed85b109fe21fc39184a30655060605780b9049a58fc0b880a9026e00840998181035902a605780b91b6a0932010c0b9049a02bc29d8d89026e02a40df805d040e02e412680af0dc604cc2cd84e1004e09cc1bb818700e209ac26480211255061e0df805d040e04cc1bb80a90172093405784e122163c2c0b88514815306fc02e82070172093405786e30a76362409984e10c8e04dc211827306ee02b40348d1503f6023c05480712216257c0b880d5030e0bda054c2d3016a02a20dfc0b9049a02bc371853b1b1204cc2708027074e3fbc8b3889100e2221c0fd826b0e2e04dc323864b037e081a135c7070e164d342d841bf86ee09cc211867700d2017c0ea809f1a3a09440e3822504d5046604f81ac80ab06d49a580e502322ffc0f481911a662ec402a4119836a4d2c072809d012234cc21b847d004a045408c807e834706d494840b98eea04cc05780b9074e068c7f7888f204610041f1873705a6090429c8661016a107c26485af040e01741288287037e052c07482b5004a06dc1b2866507ce07041998dc7062219cc70e834886cb138436b86f106ca52049f680e503d9102612883f088030e9c038826d015e166c461815287cf15cc2c28758864f0c040e340b9817202bc7f7888f20460c9a1b5c4c900e102be057813382660a8a106c1b7081102be1d38027015e154462c4035806a081a0dfc49501e6136a057c5950346009c2a188af111a223c41290ef221e06fc12680af00e207fca698b830e5246dc9d692bb0dae05c406a8675041a13ec8f181fb026e006417b82cb009e0e3c1928b3906d64f4c103805d05aa09440ef8025022e0282106c67501aa16542d991bb08de)))) (q (q (ReplayFast.packedGroup 6 0x64050846505fe09a40c7c3e523d9043e0278627013a097c0c781c10772043c2eb832f08d5043e02784a512260b94313809d006a097c3b386c10cd606dc0a0810f0a46117a0e0c273032a06640f381ed036a09420dfd1db004906de2c4804f094a064c313809d006a176422e825f0cd61d9c36d95070e862a1c8f386cf07720834230891281f30b9407c41afabae228a0c9c575091e12342d285a90b5a064c00c8863291a1b1418189708327189c02783b904be0fc400c80a10606118c17f87730a820eb2065c0190196028203fc627009e027403f81ae806b00d41f18273094a064c0d780ed05b200620d7c627009e027412f8025036e067400e83b9033246ca0cec1e92a5207ba0c9c017009e129401a8627013a06740c985d908ba094410288b500320f8c0d781df04ea00c20d7c1af045e02820d7c1b5040a340c1ce835303d9068612a805c806b064c0ce8273006a081c2cc828b1c2201dc151403584e606740378193002e16646cf8034833b03cc25284da8333575ca94914e832f013c313809d036e479c0ca836103d9064e39e8737002e118a0c7c0f30849039e07280e7049d061e17d851b0141017e02f80a682871b3c2ad40098012050a0c0c00904f505f6004860480530024014417780120fca0bac0090bf5058e004856682bf002458941498012131a093c00916a904660048b5882070344333801881bb037403840f98606028207ac0e70a9a0ee2052c0eb0bda00b43289341014a1e3c0b140a58206125a016c02d014a03d4328811881eb029424a802d0bda17840fe8018814b00b46ca8495014a0cbc07540a5805a125407a80f30bc2005c2d6877503f6051c0528ae7049611c407c83db0aa21acc36286510c764f743c7820706f6363a052c0f5005a178424a91ed03860ee405290790ca203ae35986c4814b47b42bd858127c200b42f685e1026e125404181271ba21b1432886390c6e0e0c0e691a6805b005c2d6849503f600b429191ed07ce215405289130386103420386270c3203b418c80830d8a554406bc2ef01a7051c01bc2511e1100b624a81fb006e00b43a983e908ca142c205804f05ed00b624a802d0d8a1ab424a802d01ea03cc01b85ad002e07ec28581372aa2051c06b95ef081610c4214896701a6076c44b40d78eaa1b140fd82d3090214e424d856d02be0e841cc872f04a2085c5cc8307011e01b4992402d81ea00dc24a81fb0c2e0ecc36080eb005a142c06b83b9125a0702075c49501bf0b5cac340d783f6185c1d986c1002e00dc32c864701ea03cc36b85ad0eea04dc24a802d0a16037c16083b90d92124c496857901d6035c12a8149028e225c0ea834d032625420a4c2af05ca096206bc0f501da10dc06b82ff048a1c640418171118e099c50b40eb8012185c1258659026e052406980eb067a02cc0d085cb039a3e920a4c2af05ca0cf4187414789820d2a01bc017092a07ec01b830d0676092c0a3802d0a160b042b581190d920b9407980d3092a16b400b833b01ca07ec18683b3023203d41ed814901da03cc2b581750686105c12881ac82eb039410380f305ca24b41b882cf08c24f4c0d6834d0c5905265ef830b2a5a124a01bc49503f61b14356850b029205d4a9c8569040e0bf401b4175829203d40768017092a1b143ba81fb02ea020c17e83030602026c01f83cd050e07aa0bac14901ea03cc24a8755002e16b40fd822705ca057c1e680e507b610b41cb848b0a520b3c2c58461042e080412881e882bf414c12a8eff0872259c5cc80f68293125417b81190ac2028405189670061051e2d6849528760d7c9604119892a1d4c081d07905ed03e612a8f0881a700240bb819d01a5038692c83bc81a70954a1c409d81ca15441dc40978b9614d2029c2191f563e041d88e7100a63d6a04ac2550071022eae6807081130aac005408584aa3bfa010c3c30d21002600483570041002601080170011007604e801c80a314c40e78396804f54cc8508091072d002608c80090042019401381d120ae13fa009c27306ee145468e82c905ee071c06284ae8013038415a8021004e1dec2d8802101160214385800907da004a004c02101161c2c04280090027358469586d702e2470408c400981f20084045870b010a152c3c0824d02fa115c2cf85b50026009c04b92b3001201c4a5a95d9141208ac12e94311b5e1b843f54009804200240458781049a025c93983a500a203e40a3817d08ae167c2d180e7012a4d6c43088dd090e1d2406a86d700ae106c8a6405181f200840a3800901161e04126817d0b3e039c2d1805101c2127c0448013029a053c04681f1012e49cc1d2810303320edc04a88dd0e921b5c06983d6812b008404580950109040e01385fe812f00840458097010903e60458009063a19d4010800901161c2c0a380850a961e04126859f0b461364070817d01f21a743628647065e1c7460d88c7074a43bc8878103121601c2081c41f0b3e127c01085bb09b60dfc06a80e9082a07cc10940f98042022c3c0824d010a4acc04bc8eb012b0d9c08c408b80420fdc0108089048e12140708013004e1b8c04581030ac5022e04a80210112091c24280e102ea05f40098027010a16c402581f5011502160108089048e021204ac0210112091c24284d30a7a03840ba817d0026009c1df877700e207fc12687290dc6) (q (ReplayFast.packedGroup 6 0x71c20882ec8067359c29a402b81c60bb2013c00505ed007e0b183c8803b188c20587c30df200b2002c027003a0014028802b28ca006c0278003003e41e400b824d026e1b9469980331f7a0adc525402b800a0144267802700060a2c2e78627009e03d42dd801d003e41e422e825f09e613444b085e32666489c005835f00ca0cec14e8225004a347c2c580cd12e1002e00b87c2800b007400f8701003a009c00f824d026e0df43154003803a014426790790c4e013c00282eb05ca053c0a580f30f860cec14a800300160aac71e8f731f02207474f4029876e0dca002c01d004e0df4002801d003e093409b86e500a2133c12190790c4e013c07a85bb052a117412f8fb11f023ea4738896120e24ccc00b877b0f86028c14e8e3d014200a410e88130e5e0c8c2fe8b2513b1001600e801f20f2093409b86e5052a099c32382af2be638f438c88c71042443c0428f810e963b247ad8fa91ce211ec01580050d823eba042c13702e20d4202ac09507f10146042801d026e009c00f90790c4e118c028907100aa023c1e2807101b311cc1dd814880a30a5411480510499032e10081b902de1a541e095ee811f093c77f40858c4e00742c18fa90c4e00742c18027010a189c00e858320f20ab415d8295009e028c3e180f308de129400c86c500063d6c7c087ab06063a7a044c231097e13fa03bc2cf01260a34161404b8a6a162c1c887710285009e06c804b003a007c12681370c4e013c04e907908ba097c01380cb0dca02241dc85a9234e063404780db0d8a118c2df876b00ee430c0cd80f311ca047206dc01d20f2012c313804f01120ee412f80cb004e469c0c6808f003e03642d480a5013a11744ee812301b6118c23586c100ee0b94079848b116a1aac128815d00d501de03b80a10e22430a044c01d20f20cec00e9079079a012c06580a5004e0364313804f013a007c22e825f072e14a416785d708c611ac3579155011222d407c80188197129402540278096129400e8627003e432c380933312c21c3c00e804b014a009c2d480d90c4e013c04e907908ba032c99280db2186050605080e192a203ca06dc5c10af209440798498804f036400e9079013e009c06d85c104a1032e12f80cb01e603b423080e1244e0942065c25f11aa032c0df40db81b2012c00e9079009e117412f809f004e2294542838704a101de05280770931036600b804a811323540b6846080ef1194160405585720aac14a800a80a318ac09b404b8096007483c8627009e1f0c1e6801f049a04dc04e82950dca0cec02880891f6240ac0f6404b803a41e4313804f0f860f3400f824d026e0a5411486e503ce40ac781401f805a007a013c01d0c4e013c83c83cd0f86027c1e682bb1e12051c25295508043081c0a483171f01007600e92fd009600842d1825b20b209cc1038627009e1f0c16885d908ba0154a1e81cf004d015600e92fd009600842d1825b20b209cc10381950c4e013c3e182d104be07b40cb8173004a0b5402a88bf0d821b0c18880c10195015685c805080970084025825f003a189c02787c325fa065402a801f04e606d416885d900ee07b41a9825b048a15dc0d1846280ef081c97e8627009e1f0c168845d287a077c013c0270a7d01560da80550805012e13981ad003a4bf401081950c4e013c3e182d1003e09cc12f84090096191c0a083970a5e4c0c12d8575035e371c0aa404b849a0524239854308b22244443871d0272012c1df81a500e1017e06d811b01d226040ac808d0049008600e92fd0c4e013c3e182730042081c06c82550b46096c019818703260f2c03b8e3d00be3d7c14f8f84832709cc10383171f0900ce3bd8065032600cc03c84bd07dd064e0e884bd09fd061e7dd82df1c7a3e1403b8317079503661398021099e00d2010c01d003e09cc103802108c6032408d83c70d6a358c280899d05ca061c36240cf81923ea408d8bf50d6a3a7c7d784a102890326127805c8043013c00e92fd003e0084038905900ff090c037c14923561dec4ec90e704dd0086139820700ba09cc037824f00fe0084048c149068a09b203fc35b259d01be12183c10bee046c0d581bb0459007600b8007803a001c13981ac80c3549c1ad9226806b0684103401d84be033c01a809105be0fc400b8273003a0bac2308627009e02742ec845d03661074362863d0c4e097c235876b08c638e48f6401d819e00d41f880170326189c027809d04e6176422e825f094a109424c88d508ca119c00e8a8703660d6c20e91ed010100d60c98627009e0ee48f386d704e602740cc819514c6005c067806f006a01c42ec845d07da081c126864b00c203cc06480d900fe119c252849881b3192c2a3806f114a104c21a87e11122116423940c98a8e1c1c98b87170476231446688cf20aa41048a0843508b2144c118910d0c1901861038627009e192c2a3809d0bb21174055894100b601843838717119a233c820914123ee521406c80c8819f005c067410f8ed20cf2067c1930c4e013c04e82730bb2117412f84a5021e06741dc8199032e05cc2308025019e00620cec10f04e6013c2528627013a176422e825f033e1b0407c8397003214c416780f3116a06741128250833f043c139804f094a064c2ec862708ba097c2eb832f036e235417283db033e40e20dbc5d90c4e117412f88b50b16) (ReplayFast.packedGroup 6 0x68479e8e49013a074c20e4023800a0a9423c801d0036002c06d80ad06b20b7c1a18023065e0d2425282f701e6122c247846b03420f6c01485c11b320bec05740298a6a162c04086c910a9008e26e832f0691007600280568037005c00d80db000a0cbc36184270f85006e005829501b6001400d8017015a0d245ef86c305ee4294316837b0ede0e0200dc6c3083d002e00280ad00522284103803300d6081c06d80330016001400d804905ee12941ea833a80370ee419d400b840e036c019804b00360034005809506be0074231400b80160cea00dc0330036081c00280ad01b600a418788a1062a13dc01f804b09de13ac16a80230b7600bc01286c30179008e18a88a1061e01345d88023071a00e408b80d306bd0136279804910c60fe47b7813720ca05d4059404b8036081c00280ad00520c3c4508315006600fc15f82d50096013485e806306b2154403b804900a901de5d88023071a093c0498116809b01345d88023071a045c03b905900720d7c049c1471e1101de0eb828a80c70b54002914f217a00e402bc0490d860bda01ccbb10046045c1288d330071012e00280ad01b6006c014830f11420c5427b8207006600fc16a800d0096025485e80150b5245348d3851d0356093c382813d025603ca025c015075e05a409b8175049100fe021948d057a09d408384f3039500ce103801b00520c3c16a84f7062a228406d8005015a1b1418f809b05d2010c02d8241094a276c3e182d1068e0f340518033007e14ac04085a30ba6019414582250206208c2c5403f80660c7c20b812b00ca118a019c3ad0c8a038a017c4d900c6430c9ee83ad1c7100a6017801b000a081c014803f00660a9407982ff12a100ce014803f0092001404d80db012900a62e080db000a02b4021805709b200cca1e800100521f0c03b81f105da0454168834707fa0b5420b80d101020f7401285a3009500ce26c80430b82036c00280ad054a11e485382d507ba175c15e803327ba362c1a484170d921b4417040578086170406d8005015a013ca4683b92106098c16a86c5063e0b741a38093091a122424a83dd004a012e100804a805f006c06d8005005e013c17f820700ae010ca4683b921061b141e680a30922025a02bc005009e0bfc04d803f01c2429201fc00505ee00fc176402f80360014103802f00ae0a9417f814080af0014017809b01b6030417f80570141030604d80db05da015e0248094807f0ba417f80a0805f036c0028043005e0bb417f80570f8600fc1e68097851609c202bc005005e129417b402f81b600140568029054a124424582d305fe1b1425982bd005e00ce27584ed043500be1af84790086136419e80f30b7e0eb44a08461025a06cc9ee80968053010c06d87c303ee028c0a883108037036c00280ad04c200bc02f805705f2013c17682a509b21f0c16880291a0200041a38207079a028c1458d3320b2006c04081bd006500a6002805f00ae00bc07a8207060a001402f82f9015a0a3c14680db000a0a943e183fd009e136417682610052030c07480c7015e16ec2d18d1f07a6043a057c25101ed00a606d826106920a943e183fd009e0bb40e3802508da02bc47b85310a5e14a406080cb066e00a2065c34900e20cf41d180cb0aee05b4521958b0a1604dc066c24d0ef64fdc23940cb874601c41a484d902de162c6dd83350b1a093409b91e1029103060b4816709e60dcc8aa833c815f0a9404ac7c30675017e024804305da0bec050405781ea00140568207051e015c02f82e90d8a0acc7d2405f81b609841a482a5062603040808d33029610e407e8335058a04da02bc00505da0bec05082b11f4900fe0518056805f03d413080db000a02b4103828f051a0d24017830505f20f1c1e081c7009e0bb4152867500921f0c1fe803f01d2017c36580ae80bf0c1417c82ed0092036c15287c307fa013c130828f069213742e080cd00be0252057c261051e0d2436982e100bf0ac4057403f80921f0c1688005015a09841a484dd0b8234cc012846d00be0434100823b007e032c278858b07660602065c7c305a245347138180807f13cc37980ca805f036c00280ad04c20a3c1a4813b01f21b340178049008604ba017c28d04c200140128135244e00bc01f40f982760a3c06d8005015a09841a480f90b32047409180430562352410d4123800a036c0568261051e0d2407c811d02760a34091803f026a0124097c2ed05f604bc02b413584c210dc11281348277048416a8312826b0984202811b05f634cc176403f84c20014152835d05aa0bec01f41238b32036c00281230566086c0268d490f860b5415241238b32036c00280ad04c20a3c1a484dd0b821b140918339001a080484587c28247001416486c501b60ddc1aa84a50f860f5402490bd005609541fc411d851a170413080db04921b5409b851f0a6614bc6bc83692b2e013415886c507d60e5c10487c281f3001436986cb049204dc1b482b305623e247e38e451f863d0c7e0842f1aa903d613080db000a02b41d280f5040e0a3c071817506fe166207ac0f5051e081a07ac3a504c2036c00280ad0692038c103828d0bfa0b4c1cc837f066e04fc17640e3875a1aa206dc61f0c321b12066c0491a66030c68f409589de13c410d408f843e0fd4368833e810b098c09d40519de6384c09a8e8a809f))) (q (ReplayFast.packedGroup 6 0x49a08463026e170c1218d61049a145c0bd801f00cd000e0a6814f002e000c0058241003a009c36186bf08c617441238243040e00a417683111a0201041f086bb072900a617380b9012e012436c8fb6804f001c0028001287a0bb417e83de803b077c1c0400b8006053c0a68017003a1acc013801905fa0c0417b80b90052025c005402983be1062013c00700320c0419082f703e250f430d865901720b541f8808d004a1a5404e80fb1f723ecc0bb8e72803b001c0a78019002e05343628647287a02e404b851b062a0124121823b01f6361414b899901e1000e0a78003003a00fc362401d8482005c0018027029a053c00e82b1062a118c1218048803b025c7d286c300920074029400380520adc15d80a3000610a2014c14f0d7e0bda013c14f029a009c05c86bf0031009e01382bb055a1b141738310804f02e41764017829a053c013809f0ef607c412783c7002d009e013824703be0fc40038fa9056a13142394027840e0e040138243019d009e3bd80c8803b0be415682ec802f1ad4189831505ae0a3c04285e50651002e7ae8ea11f063edc0188f32800f005c00384630d6a002a00dc1dd03be026a005c00b0bad0046b30836e8017002c00e8381001600440ef801d030a081a008c017000e118c00883c70d8600a400b800708c6107c360801d040e006c724807b004d00a6361841f00221b0400b800708c6006cb4583c7028e009e197830d08d6037c071401d802e006c01382550039009e0058007049a191c00d8377026e1b9438c88cf22820cecacc84728017006c0108011002e006c19d800b2d16051a005c0170036007412a84730676001c126800b0c8e4fdca368137111e224488788870fc2009c0e2815e804f154450d401d8676005c00d8f09099611ca008c007049a005c008801a8017001c00d801700160934008c03704a20174103833b099605f2005c1fb002e001c014800b05ca016c231400b802e1b0400884a5000e071c013800a8023186c30b86150c32041c10d81c3092e0114008400b88c6020402b4007802e125400580ed005a1a34094801b000e1b14aa886ad0d660f940c783b30cca070c05a80d70631001e00e84950016005c3ba802d0d1a17642d681290036010c003827305ca0cb401a82270926070c7ff820714c604141f3818f062e00245568635065e02241188c590b6201341d2858f1aad010e00b8495005a1a342ec85ad0036021c04186b30ca218dc31d832f1b2a0004103807b028e124c0d08e491e7a15fc0214083892a04a4068802c803b1254016868d0bb204a4041801d010e0294068c18f05e20eca052c0170036194431b863b065e3654103807b028e06847248db91e7a010e0f28042803b020c3ba8017092a002c076802d0d1a17642d68129000e09cc172832d044e124c0e1810507ce1b041f28aad003a18d431d804d004a0124092831081071dd400b8495001603b4016868d0252006c36280d104e6020c139836b04a60c9c181844f06ee101412a80a481a312543628017025200b400d82072aa21ab4359818f0766070c13f80b506320bf40a388c8819727b40a4401f870a007a047c385011d01c61ec8070818f0e1413c403b870a00ea061c28900e1030613e8070817b0e148cf40b38a2201c2057c38b00e102ae2cc8070814f198403840a5870a06c2008c01100e102761c285fc812f0e140ba409586da01c2049c18300e101f629c807080ef1ae4038406389b601c2030c38528f9017e995807080b758440384057a2a201c2027c20500e101361d0807080970f040384049870a0cf2021c941015500fe15d82f68057016c0a68111286a0092014c4a50015009e16d80708037129400d402381ca0fc41b8401d840e0d6c0308a870191006e079800b804e125a000c0050016006c000804300be2272000c01b0d8a002c14a80db000a02b400e85ed0002190c3208029004600fc15388f70702462c015403f800a002c00d801d015a00040118291052a036c01f82dd013a1aea01fc01b01b6002c14a801d0bda001405680010052190414886430be214d402482ed007e009407480a7114a04c2024c005095a00fe0d9816502d60a841bc4029800a137c26c84ad009d000614a8005113a1f9c01486c5000217c406d80810702077c01f4001892a000201fd1c30712420a014c6c501b6191416384a50f85007600d800b052a036c00280ad003a1af444e87e700520e0404e81d3007e07ec18f403f8a6a10741a38d8b0f86047c8d1402981b60dec1c081db1af20d240f895fb08f207da011c2950bb20dec6e7401d81b6006c362800b052a129412090830f860b44011801d0b7616fc23140238a5e36a41cb401d80361b14252801d01b6420c3e182d1000a02b4130834909ba002c29a83470fb1007606d90830f860b4400280ad04c20d2426e800b052a14b42998fa28037002c14a80db000a02b400d801d004650f484187c309b200a401f826106920124025852d00f9012e26c8295207217641bd8d0c80931b44364821f05c213c41c091e706f500fe1a18359000a02b46cc86c3083e071c1a4846b05aa00fc29a80810d92389c3ac403f9b3214cc019820d021500ce14a802f87020a62014c01d01b6008c3e1832e8047007400d800b052a036c00280230cb20ee431d86371b2a129426c82f7014a03cc2ec814700f6) (q (ReplayFast.packedGroup 6 0xe940389538800b150c00080050c8e04e438e40058012001436b85c3000200340078ffd00160e9404a8462801f1b5c0018317040e09cc09b86e50dd246ac12680af0b56057a006c00104d9002600480048017001c001800107a220fcabd91412b8a0a5a004c6d70a86170c000800900fa118a004c0070006170c00080972b7609341208855095608f40628d33007a026c17c82fb00a2094445e8254800b150c00081390e3500060018775049a1dec00082510195000600380010ef6000c00780310051000600383c70ef6000c00786b5000a00042988533036a06e402b87730342095439c873b040e12dc11a966100d610e4a2a82fb002e00f42844005800e0f1c001800f0d6a1624027820304021dcc3888713002e069c6998047008a02b404786c50c2e0d22000c0a9000e000c00783c70ef617bc00081910175000600386b50002000c3ba877b17ea0f1c11985ef001208e40028121024a003c00581df03ee003413980c70b9a02b40e58526801b0084001400b83da0ddc0038207078e2fd43bd8003001e1ad4005842d06620cbc23587728017051ca854009800e07840ec80e50aa2051c00980bf1c91001600381210ef6000c007813304fe00140848d3303c6003405e4005800e1794001800f026602d413f89571a660bec142800d0036185c00840038292000c00480050eea27b4126400580120f1c00380050006002c0fb803d238e0ed2005c0050012000c0f8800b008200ac1da400b80060bdc35f8236800b000c0058005067606b2002c00b000610b4002805d1de238447858edd21921c52005c003002a0174103801d003e0014005809a803f00540018f06803b000c78380070c32056c07787c28017000c005830902b100560018f09000610ac708400b800e036c1414009801211cc005814900061e0403c824d12d2046c303400b800e00240018015052e04643c0806520b2055c12683ef024e03541e7800b03590056004814900f211ca005c00301460562004c007056a000c004815900ba3c2410384c50145002608f814509763c24001c00b002a000c0a980908007001c0058003003a170c00a82410eea01f4049836b000a29e400482070272172444888870e3a191c325842c803b052400cc47300f20264136401580321b040008015048e01fa00cc003003a006404d86bf041d0076001802680330004218401783e202c200ac017061a000c19d8331065e191c00585d90d86107c00c80151b8e0d2416b846b14220c441898673074a161c7d1853701ca039c16681390e3a231488d92a104d90056001801706760cbc18683310d86006405080e9001602dc20f8207002a0cd401282cf00460e040a491ab019e09b200ac5f30006005c19d832f061a0cc436180190142002c05b841f040e191c00f8015003a071c017818b043e42e40168188805f081c127845b005d007e00380e9004a0b3c1b8802305a256dc14086d707ca1c6412688c715223c9200ec00306760cbc361801901420b941038015217201641884019801602dc20f80030226045c08d814b004a093c07380b105ee0cd40b98a870b1206ba00bc00309c6000c00b80e901de052c323800b083e006400a801d003e08ec11182070296000c0168049226500b600395471bb61f2a00fc0070a8e093c1ee8375074a0f1c09c871d118a233c88d91412542323c03a8118803b005420f800b0006007412783dd06ea0be41cf90b8803b18ec00a818b0366007432c82730bf2210c15980ff0635007631d86550525006620f8003002e03a4077814b0016009400c801d051a19642f2827f0c2e0184008803a803b000c00b814b01de03a420f801905ea151c00585d902f2007400f865904e602b4003824f0c8e1b0423583151ac60e9431081391a3e1c742c688c5119e446c8a092a10059007e2f2827f0caa185c01d401d8446081c32c85e504fe185c14c801183ae004200cc6b30c7218ec31b801f0621005e001800b03e204cc00b801905ee09cc32c86390c7618dc00e82d5016e007e0038039004a05e4036939d082e093a00ec6370c72002c00185d909be001c02a918b1b0a0ad200bc00309c5002e005813703f6000c00e801f017200a400b824f0f02093401980350166022c01b80690d86071a01bc54d0b4607ec0028d611a5650242f192bf018500d6003824d1522095c62c83cb03520f22019c137093a071c3128277070618aa00bc0dd01561b4c00b401f803e090c0188149235609b2018c1370eea036200fc01d00de093a00ec23b048e007400f8247000607ec0148161049a009c03e402d8b920462013c0050861007e123823b03f60074013801f00531ad4060871100bd009e05c80a7048201f40a5856b055e526a00fc24708c5007609b8029049a1dd4003801d003e07442d880730461007600380328017001c005823b048e009c016824d0eea00743238031006746ac64781190b7a181a018c01f0b622664118401d805a0074126402d804e002c123823b026e00a69fb86e5046255d430640278016091c03b84630d66029c120807d0d8a19443c7400b801601dc35985ed0002005c1278781049e170c09b9341049a358412b817b0ade05fc9e84017823603740258d74801704dc00587750199002e005863b002d002e005801d848203aa00bc00b00061e0432883f90f1e00cc103400b8d66) (ReplayFast.packedGroup 1 0x1490032001c2a180030002001446288cf22364504ae295b30b923fbc14b8c89049a163483a8dc5048201f40318093015e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38902 : (runProg 6 (evenMask 217) (s38902,get4 s38902 0) p38902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h22 h27 h28 h30 h60 h64 h78 h87 h88 h91 h94 h104 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s38902 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z657 109),(R Z4766 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1772,Z5417,Z1772,Z1772⟩,⟨(R u49 Z2523 49),(R (R Z6722 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z163,Z3719,Z163,Z163⟩,⟨Z932,(R Z4965 u22 22),Z932,Z932⟩,⟨Z1964,(R (R Z5674 u27 27) u91 91),Z1964,Z1964⟩,⟨(R u120 Z2763 120),(R Z7025 u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4012,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1189 87),(R Z5121 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2212 43),Z5964,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2995 u124 124),(R (R Z7357 u16 16) u28 28),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z476,Z4452,Z476,Z476⟩,⟨(R (R Z1464 u91 91) u124 124),Z5245,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u109 Z2323 109),Z6320,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u120 Z3304 120) 128),(R (R (R (R Z7643 u28 28) u30 30) u88 88) u94 94),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z748 u16 16),Z4837,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1828 107),(R Z5476 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),(R (R Z6784 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z185,Z3773,Z185,Z185⟩,⟨Z999,Z5010,Z999,Z999⟩,⟨Z2006,(R (R Z5701 u27 27) u91 91),Z2006,Z2006⟩,⟨Z2804,(R Z7129 u28 28),Z2804,Z2804⟩⟩,⟨⟨(R u87 Z340 87),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5141 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u107 Z2230 107),(R Z6037 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3105,(R (R Z7386 u16 16) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4491 u27 27) u91 91),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1517 u94 94),Z5269,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2339 45),Z6424,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3353,(R (R (R Z7699 u30 30) u94 94) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z811,Z4868,Z811,Z811⟩,⟨Z1877,Z5603,Z1877,Z1877⟩,⟨(R u113 Z2616 113),(R Z6843 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1037 u88 88),Z5049,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2056,Z5754,Z2056,Z2056⟩,⟨(R u128 (R u120 Z2871 120) 128),(R (R Z7228 u28 28) u88 88),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z372,(R (R Z4207 u27 27) u91 91),Z372,Z372⟩,⟨(R Z1306 u91 91),(R Z5166 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2247 43),(R Z6124 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3151 109),(R Z7451 u28 28),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4566,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u87 Z1612 87),Z5346,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6498 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3417,(R (R (R Z7770 u30 30) u94 94) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3674,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4921,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1913,Z5652,Z1913,Z1913⟩,⟨(R u49 Z2694 49),(R Z6895 u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3878,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u87 Z1084 87),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2155,Z5788,Z2155,Z2155⟩,⟨(R u60 Z2957 60),(R (R Z7301 u16 16) u104 104),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4312,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1348,Z5198,Z1348,Z1348⟩,⟨(R u45 Z2306 45),(R (R Z6248 u16 16) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3235 u64 64),(R Z7526 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z609,Z4704,Z609,Z609⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5373,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),(R (R (R Z6580 u30 30) u94 94) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3460,(R (R Z7792 u30 30) u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 Z664 109),Z4774,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1778,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1778,Z1778⟩,⟨(R u49 Z2527 49),(R (R Z6755 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z172,Z3741,Z172,Z172⟩,⟨(R Z959 u23 23),Z4985,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1975,(R (R Z5681 u27 27) u91 91),Z1975,Z1975⟩,⟨(R u120 Z2771 120),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z309,Z4048,Z309,Z309⟩,⟨(R u87 Z1193 87),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2217 43),Z5980,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z484,(R (R Z4470 u27 27) u91 91),Z484,Z484⟩,⟨Z1484,(R (R Z5249 u27 27) u91 91),Z1484,Z1484⟩,⟨(R u109 Z2327 109),Z6352,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 (R Z3313 u124 124) 128),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z753,(R (R Z4841 u27 27) u91 91),Z753,Z753⟩,⟨Z1849,(R (R Z5587 u27 27) u91 91),Z1849,Z1849⟩,⟨Z2574,(R Z6796 u28 28),Z2574,Z2574⟩⟩,⟨⟨Z189,Z3799,Z189,Z189⟩,⟨Z1008,Z5014,Z1008,Z1008⟩,⟨Z2018,Z5716,Z2018,Z2018⟩,⟨(R (R Z2812 u23 23) u56 56),(R (R Z7141 u30 30) u94 94),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4146 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1275 u27 27),(R Z5147 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u107 Z2235 107),Z6048,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3115 45),(R Z7405 u104 104),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4495 u27 27) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1576,Z5275,Z1576,Z1576⟩,⟨(R u109 Z2360 109),Z6444,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3373,(R (R (R (R Z7735 u28 28) u30 30) u94 94) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z822,Z4903,Z822,Z822⟩,⟨(R Z1884 u104 104),Z5611,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u60 Z2636 60),(R (R (R Z6850 u30 30) u94 94) u104 104),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u65 Z231 65),Z3860,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1041 u88 88),(R Z5060 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2064,Z5760,Z2064,Z2064⟩,⟨(R u113 Z2921 113),(R (R (R Z7248 u28 28) u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z380,Z4215,Z380,Z380⟩,⟨Z1317,(R Z5172 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2251 43),(R Z6148 u104 104),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3179 u64 64),(R (R Z7456 u30 30) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4592,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1621 u91 91),(R (R Z5355 u27 27) u91 91),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6545 u28 28) u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3432,(R (R Z7774 u30 30) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z904 u22 22),Z4926,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u109 Z1931 109),(R (R Z5656 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R Z6930 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z276,Z3882,Z276,Z276⟩,⟨Z1131,(R Z5080 u78 78),Z1131,Z1131⟩,⟨Z2178,Z5816,Z2178,Z2178⟩,⟨(R u60 Z2962 60),(R Z7315 u16 16),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4340 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1355 u94 94),Z5207,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2310 45),(R Z6266 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3241 128),(R (R Z7535 u30 30) u94 94),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z613,(R (R Z4739 u27 27) u91 91),Z613,Z613⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5380,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z6588 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z4793,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1782,(R (R (R Z5448 u22 22) u27 27) u91 91),Z1782,Z1782⟩,⟨(R u49 Z2531 49),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z176,Z3760,Z176,Z176⟩,⟨(R u87 Z981 87),(R (R Z4993 u27 27) u91 91),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1988,(R (R Z5687 u27 27) u91 91),Z1988,Z1988⟩,⟨(R u120 Z2775 120),(R (R Z7073 u30 30) u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z328,Z4084,Z328,Z328⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (R Z5131 u27 27) u78 78) u91 91),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u43 Z2222 43),(R (R Z5996 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3037 107),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z499,(R (R Z4474 u27 27) u91 91),Z499,Z499⟩,⟨Z1506,(R (R Z5256 u27 27) u91 91),Z1506,Z1506⟩,⟨(R u45 Z2331 45),(R (R Z6366 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3324,(R (R (R Z7656 u30 30) u88 88) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3610,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z772,(R (R Z4847 u27 27) u91 91),Z772,Z772⟩,⟨Z1858,(R (R Z5591 u27 27) u91 91),Z1858,Z1858⟩,⟨(R u49 Z2587 49),(R (R Z6809 u30 30) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z193,Z3813,Z193,Z193⟩,⟨Z1023,Z5020,Z1023,Z1023⟩,⟨(R Z2044 u104 104),Z5730,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u120 Z2819 120),(R Z7174 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z356,(R Z4166 u78 78),Z356,Z356⟩,⟨Z1286,(R Z5151 u78 78),Z1286,Z1286⟩,⟨(R u107 Z2239 107),(R (R Z6068 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3134 109),(R (R Z7428 u88 88) u104 104),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z533 u27 27),(R (R Z4507 u27 27) u91 91),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R (R Z1594 u23 23) u27 27),Z5296,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨Z2382,(R (R (R Z6458 u30 30) u88 88) u94 94),Z2382,Z2382⟩,⟨Z3385,(R (R (R Z7739 u28 28) u30 30) u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z87,Z3652,Z87,Z87⟩,⟨(R Z827 u78 78),(R Z4910 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1888 u104 104),Z5630,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2661 120),(R (R Z6854 u30 30) u94 94),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3864,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5064 u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R Z2075 u56 56),Z5768,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u113 Z2934 113),(R (R Z7258 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4248,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5178 u78 78),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u107 Z2272 107),(R (R Z6198 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3183 u30 30),(R Z7474 u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z597,Z4626,Z597,Z597⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5361 u27 27) u91 91),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u128 Z2480 128),(R Z6558 u28 28),(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨Z3437,(R (R Z7779 u30 30) u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z148,Z3696,Z148,Z148⟩,⟨(R Z908 u22 22),Z4936,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1949,(R (R Z5662 u27 27) u91 91),Z1949,Z1949⟩,⟨(R u113 Z2726 113),(R (R (R Z6992 u28 28) u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z286,Z3886,Z286,Z286⟩,⟨(R Z1144 u88 88),(R Z5087 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2199,Z5842,Z2199,Z2199⟩,⟨Z2979,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z2979,Z2979⟩⟩,⟨⟨Z459,(R (R Z4421 u27 27) u91 91),Z459,Z459⟩,⟨(R Z1359 u94 94),(R Z5217 u22 22),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2314 109),(R Z6284 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3250,(R (R (R Z7569 u30 30) u88 88) u94 94),Z3250,Z3250⟩⟩,⟨⟨Z617,(R Z4751 u78 78),Z617,Z617⟩,⟨Z1752,Z5389,Z1752,Z1752⟩,⟨(R u113 Z2514 113),(R (R Z6596 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3555,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z724,(R (R Z4826 u27 27) u91 91),Z724,Z724⟩,⟨(R u107 Z1815 107),(R Z5455 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),(R Z6777 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z180,Z3764,Z180,Z180⟩,⟨Z992,(R (R Z4997 u27 27) u91 91),Z992,Z992⟩,⟨(R Z1993 u104 104),(R (R Z5693 u27 27) u91 91),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2780,(R (R (R Z7109 u30 30) u88 88) u94 94),Z2780,Z2780⟩⟩,⟨⟨Z333,Z4120,Z333,Z333⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R (R Z5137 u27 27) u78 78) u91 91),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u107 Z2226 107),Z6016,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z7377 u16 16) u104 104),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4484 u27 27) u91 91),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1513 u94 94),Z5263,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2335 45),Z6384,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3328,(R (R Z7676 u88 88) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z776,Z4858,Z776,Z776⟩,⟨Z1863,(R (R Z5597 u27 27) u91 91),Z1863,Z1863⟩,⟨(R u113 Z2604 113),(R Z6824 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3820,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1030,Z5028,Z1030,Z1030⟩,⟨Z2050,Z5742,Z2050,Z2050⟩,⟨(R u87 Z2831 87),(R Z7186 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z363,(R Z4186 u78 78),Z363,Z363⟩,⟨(R Z1301 u91 91),(R Z5158 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2243 43),Z6096,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3143 109),(R (R (R Z7444 u28 28) u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4511 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1601,Z5306,Z1601,Z1601⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6470 u88 88) u104 104),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3399,(R Z7744 u28 28),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3658,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4914 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1898 45),Z5638,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2678 u124 124),(R Z6885 u16 16),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z256,Z3874,Z256,Z256⟩,⟨Z1076,(R Z5068 u78 78),Z1076,Z1076⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5774,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 Z2947 60),(R Z7294 u16 16),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4268 u27 27) u91 91),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1341,(R Z5186 u78 78),Z1341,Z1341⟩,⟨(R Z2294 u124 124),(R Z6236 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3209 u94 94),(R Z7507 u88 88),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z604,Z4648,Z604,Z604⟩,⟨(R u128 Z1661 128),Z5367,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2493 49),(R (R Z6574 u30 30) u94 94),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3454,(R (R (R Z7785 u30 30) u94 94) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z159,Z3712,Z159,Z159⟩,⟨Z923,Z4946,Z923,Z923⟩,⟨Z1956,(R (R Z5666 u27 27) u91 91),Z1956,Z1956⟩,⟨(R (R Z2756 u22 22) u56 56),(R (R Z7001 u30 30) u94 94),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4001 u27 27) u91 91),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1185 87),(R Z5116 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2204,Z5862,Z2204,Z2204⟩,⟨Z2991,(R (R Z7339 u16 16) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z470,Z4426,Z470,Z470⟩,⟨Z1456,Z5238,Z1456,Z1456⟩,⟨(R u109 Z2319 109),(R Z6304 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3294 128),(R (R Z7601 u30 30) u94 94),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4757 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1768,Z5402,Z1768,Z1768⟩,⟨(R u113 Z2519 113),Z6684,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z659 109),(R Z4767 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1774,(R (R (R Z5431 u22 22) u27 27) u91 91),Z1774,Z1774⟩,⟨(R u49 Z2524 49),(R Z6732 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z164,Z3733,Z164,Z164⟩,⟨Z933,(R (R Z4979 u27 27) u91 91),Z933,Z933⟩,⟨Z1965,(R (R Z5675 u27 27) u91 91),Z1965,Z1965⟩,⟨(R u120 Z2764 120),(R Z7037 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z300,Z4016,Z300,Z300⟩,⟨(R u87 Z1190 87),(R Z5122 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2213 43),(R Z5968 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2996 u124 124),(R (R Z7360 u16 16) u28 28),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z477,Z4464,Z477,Z477⟩,⟨(R Z1465 u124 124),Z5246,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2324 109),Z6330,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u120 Z3305 120) 128),(R (R Z7644 u28 28) u88 88),(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z749 u16 16),(R (R Z4838 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1833,(R Z5480 u22 22),Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z6785,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z186,Z3774,Z186,Z186⟩,⟨Z1001,Z5011,Z1001,Z1001⟩,⟨Z2008,(R (R Z5707 u27 27) u91 91),Z2008,Z2008⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z7131 u28 28) u104 104),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z342 87),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1227 u22 22) u56 56),(R Z5142 u78 78),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨(R u107 Z2232 107),(R Z6038 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3108 45),(R Z7399 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4492 u27 27) u91 91),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1518,Z5270,Z1518,Z1518⟩,⟨(R u109 Z2356 109),(R Z6428 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3357,(R (R Z7703 u30 30) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z812,Z4870,Z812,Z812⟩,⟨Z1878,Z5606,Z1878,Z1878⟩,⟨(R u113 Z2617 113),(R Z6846 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3854,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1038 u88 88),Z5050,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2058,Z5755,Z2058,Z2058⟩,⟨(R u128 (R u120 Z2877 120) 128),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4208 u27 27) u91 91),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1307,(R Z5167 u78 78),Z1307,Z1307⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6130 u28 28),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3153,(R (R Z7453 u30 30) u94 94),Z3153,Z3153⟩⟩,⟨⟨(R Z587 u16 16),Z4570,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1613 87),Z5347,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2435,(R (R (R Z6534 u28 28) u30 30) u94 94),Z2435,Z2435⟩,⟨Z3418,(R (R Z7771 u30 30) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4922 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1918 109),(R (R Z5653 u27 27) u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2708 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3879,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1093,(R Z5077 u78 78),Z1093,Z1093⟩,⟨Z2175,Z5797,Z2175,Z2175⟩,⟨(R u60 Z2958 60),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z429,(R (R (R Z4321 u22 22) u27 27) u91 91),Z429,Z429⟩,⟨Z1349,Z5199,Z1349,Z1349⟩,⟨(R u45 Z2307 45),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3236 u64 64),(R (R Z7532 u30 30) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z610,Z4708,Z610,Z610⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5374,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z6582 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z665 u78 78),Z4782,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1779,(R (R (R Z5445 u22 22) u27 27) u91 91),Z1779,Z1779⟩,⟨(R u49 Z2528 49),(R Z6765 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z173,Z3756,Z173,Z173⟩,⟨(R Z960 u27 27),Z4990,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1976,(R (R Z5682 u27 27) u91 91),Z1976,Z1976⟩,⟨(R u120 Z2772 120),(R Z7060 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4052 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1194 87),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2218 43),(R Z5984 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z488,(R (R Z4471 u27 27) u91 91),Z488,Z488⟩,⟨(R Z1489 u30 30),(R (R Z5250 u27 27) u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2328 109),(R Z6356 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,(R (R (R Z7653 u30 30) u88 88) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3606,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z755,(R (R Z4842 u27 27) u91 91),Z755,Z755⟩,⟨Z1850,(R (R Z5588 u27 27) u91 91),Z1850,Z1850⟩,⟨Z2575,(R (R Z6797 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z190,Z3800,Z190,Z190⟩,⟨Z1017,Z5015,Z1017,Z1017⟩,⟨Z2020,Z5720,Z2020,Z2020⟩,⟨(R u120 Z2815 120),(R (R Z7142 u30 30) u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z348,(R Z4150 u78 78),Z348,Z348⟩,⟨(R Z1276 u27 27),(R Z5148 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u107 Z2236 107),Z6052,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3117 45),Z7406,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4496 u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1582,Z5276,Z1582,Z1582⟩,⟨(R u109 Z2361 109),(R (R Z6454 u28 28) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3375,(R (R (R Z7736 u28 28) u30 30) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z824 u78 78),(R Z4905 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1885 u104 104),Z5612,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u60 Z2648 60),(R (R Z6851 u30 30) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1042,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1042,Z1042⟩,⟨Z2067,Z5763,Z2067,Z2067⟩,⟨(R u113 Z2924 113),(R Z7253 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z381,Z4220,Z381,Z381⟩,⟨Z1327,(R Z5173 u78 78),Z1327,Z1327⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6152,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7457 u30 30) u94 94),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z592,Z4596,Z592,Z592⟩,⟨Z1625,(R (R Z5356 u27 27) u91 91),Z1625,Z1625⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6546 u28 28) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3433,(R (R (R Z7776 u30 30) u94 94) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z905 u22 22),Z4927,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u109 Z1936 109),(R (R Z5657 u27 27) u91 91),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2718 113),(R (R Z6972 u28 28) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z277,Z3883,Z277,Z277⟩,⟨Z1140,(R Z5081 u78 78),Z1140,Z1140⟩,⟨Z2195,Z5818,Z2195,Z2195⟩,⟨Z2963,(R (R Z7322 u16 16) u28 28),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z446 65),(R Z4366 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1356 u94 94),(R (R (R Z5210 u22 22) u27 27) u91 91),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2311 45),(R (R Z6270 u16 16) u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3242 128),(R (R Z7536 u30 30) u94 94),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z614,Z4741,Z614,Z614⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5381,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z6590 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R (R Z4801 u22 22) u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1784,(R (R (R Z5449 u22 22) u27 27) u91 91),Z1784,Z1784⟩,⟨(R u49 Z2532 49),(R Z6771 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z177,Z3761,Z177,Z177⟩,⟨(R Z986 u91 91),(R (R Z4994 u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1990 u104 104),(R (R Z5688 u27 27) u91 91),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u120 Z2776 120),(R (R Z7086 u30 30) u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u87 Z329 87),Z4092,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R (R Z5132 u27 27) u78 78) u91 91),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u43 Z2223 43),Z6000,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3042 107),(R Z7370 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z500,(R (R Z4475 u27 27) u91 91),Z500,Z500⟩,⟨Z1507,(R (R Z5257 u27 27) u91 91),Z1507,Z1507⟩,⟨(R u45 Z2332 45),(R (R Z6368 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3325,(R (R (R Z7657 u30 30) u88 88) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3611,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z773,(R (R Z4848 u27 27) u91 91),Z773,Z773⟩,⟨Z1859,(R (R Z5592 u27 27) u91 91),Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R (R Z6819 u28 28) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z194,Z3816,Z194,Z194⟩,⟨Z1024,Z5023,Z1024,Z1024⟩,⟨(R Z2046 u104 104),Z5736,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (R Z7176 u16 16) u88 88),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z357,(R Z4168 u78 78),Z357,Z357⟩,⟨Z1287,(R Z5152 u78 78),Z1287,Z1287⟩,⟨(R u107 Z2240 107),Z6076,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3137 109),(R Z7429 u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4508 u27 27) u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1597 u23 23) u27 27),Z5301,(R (R Z1597 u23 23) u27 27),(R (R Z1597 u23 23) u27 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3386,(R Z7741 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z88,Z3653,Z88,Z88⟩,⟨Z828,(R Z4911 u78 78),Z828,Z828⟩,⟨(R Z1889 u104 104),Z5631,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u120 Z2666 120),Z6859,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z244,Z3866,Z244,Z244⟩,⟨(R u87 Z1070 87),(R Z5065 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5769,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),(R (R (R Z7259 u30 30) u94 94) u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4249,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1335,(R Z5181 u78 78),Z1335,Z1335⟩,⟨(R u107 Z2273 107),(R (R Z6200 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7502 u28 28) u88 88),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z599,Z4628,Z599,Z599⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5362 u27 27) u91 91),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2483 u104 104),(R (R Z6570 u30 30) u94 94),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3439,(R (R (R Z7782 u30 30) u94 94) u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z150,Z3707,Z150,Z150⟩,⟨Z920,(R (R Z4940 u27 27) u91 91),Z920,Z920⟩,⟨Z1950,(R (R Z5663 u27 27) u91 91),Z1950,Z1950⟩,⟨Z2731,(R Z6993 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z289,(R (R Z3926 u27 27) u91 91),Z289,Z289⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2201,Z5852,Z2201,Z2201⟩,⟨Z2982,(R (R Z7335 u16 16) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z460,(R (R Z4422 u27 27) u91 91),Z460,Z460⟩,⟨Z1450,(R Z5221 u22 22),Z1450,Z1450⟩,⟨(R u109 Z2315 109),(R Z6285 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3263,(R (R (R Z7588 u28 28) u30 30) u94 94),Z3263,Z3263⟩⟩,⟨⟨Z618,(R Z4752 u78 78),Z618,Z618⟩,⟨Z1754,Z5391,Z1754,Z1754⟩,⟨(R u113 Z2515 113),Z6612,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3557,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z736,Z4827,Z736,Z736⟩,⟨(R u107 Z1818 107),(R Z5458 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),Z6779,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z181,Z3765,Z181,Z181⟩,⟨Z993,(R (R Z5000 u27 27) u91 91),Z993,Z993⟩,⟨Z1994,(R (R Z5696 u27 27) u91 91),Z1994,Z1994⟩,⟨Z2785,(R (R Z7112 u88 88) u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u87 Z334 87),(R Z4121 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),(R Z5138 u78 78),(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨(R u107 Z2227 107),Z6024,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R Z7383 u16 16) u104 104),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4488 u27 27) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1514 u94 94),Z5266,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2336 45),(R Z6404 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3339,(R (R (R Z7688 u28 28) u30 30) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z808,Z4859,Z808,Z808⟩,⟨Z1866,Z5600,Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R (R Z6830 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3821,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1031,Z5041,Z1031,Z1031⟩,⟨Z2051,Z5745,Z2051,Z2051⟩,⟨(R u87 Z2833 87),(R Z7192 u28 28),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z365,(R Z4188 u78 78),Z365,Z365⟩,⟨(R Z1302 u91 91),(R Z5159 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u43 Z2244 43),(R Z6108 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3145 109),(R Z7445 u28 28),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4512 u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1602,Z5312,Z1602,Z1602⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6472 u88 88) u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3403,(R (R Z7754 u28 28) u104 104),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4915 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1899 45),Z5642,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2682 49),(R Z6889 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z258,Z3875,Z258,Z258⟩,⟨Z1077,(R Z5071 u78 78),Z1077,Z1077⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5777,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 Z2949 60),(R (R Z7297 u16 16) u28 28),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4284,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1342,(R Z5192 u78 78),Z1342,Z1342⟩,⟨(R u45 Z2299 45),(R Z6240 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3211,(R (R (R Z7522 u28 28) u30 30) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z605,Z4676,Z605,Z605⟩,⟨(R u128 Z1670 128),Z5368,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u49 Z2495 49),(R (R Z6576 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3455,(R (R Z7787 u30 30) u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z160,Z3713,Z160,Z160⟩,⟨Z924,Z4947,Z924,Z924⟩,⟨Z1959,(R (R Z5667 u27 27) u91 91),Z1959,Z1959⟩,⟨(R (R Z2757 u22 22) u56 56),(R (R (R Z7003 u30 30) u94 94) u104 104),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z296,(R (R Z4002 u27 27) u91 91),Z296,Z296⟩,⟨(R u87 Z1186 87),(R Z5117 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2205,Z5868,Z2205,Z2205⟩,⟨Z2992,(R (R Z7341 u16 16) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z471,Z4440,Z471,Z471⟩,⟨(R (R Z1461 u91 91) u124 124),Z5239,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2320 109),(R Z6312 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R u120 Z3298 120) 128),(R (R Z7602 u30 30) u94 94),(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4758 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1769,Z5403,Z1769,Z1769⟩,⟨(R u113 Z2520 113),Z6696,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3521,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 Z660 109),(R Z4769 u22 22),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1775,(R Z5442 u22 22),Z1775,Z1775⟩,⟨(R u49 Z2525 49),(R (R Z6739 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z166,Z3735,Z166,Z166⟩,⟨Z934,Z4980,Z934,Z934⟩,⟨Z1967,(R (R Z5678 u27 27) u91 91),Z1967,Z1967⟩,⟨Z2769,(R (R Z7044 u30 30) u94 94),Z2769,Z2769⟩⟩,⟨⟨Z302,Z4032,Z302,Z302⟩,⟨(R u87 Z1191 87),(R Z5125 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2214 43),Z5972,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2998 u124 124),(R (R (R Z7362 u16 16) u30 30) u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z478,Z4468,Z478,Z478⟩,⟨Z1466,(R (R Z5247 u27 27) u91 91),Z1466,Z1466⟩,⟨(R u109 Z2325 109),Z6332,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3306 128),(R (R (R Z7646 u28 28) u88 88) u104 104),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z751,(R (R Z4839 u27 27) u91 91),Z751,Z751⟩,⟨Z1837,(R Z5498 u22 22),Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6788,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z187,Z3793,Z187,Z187⟩,⟨Z1002,Z5012,Z1002,Z1002⟩,⟨Z2012,Z5708,Z2012,Z2012⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7138 u30 30) u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z343 87),(R (R (R Z4143 u27 27) u78 78) u91 91),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1254,(R Z5143 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2233 107),(R Z6040 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3111 45),(R Z7401 u28 28),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z512,(R (R Z4493 u27 27) u91 91),Z512,Z512⟩,⟨Z1572,Z5271,Z1572,Z1572⟩,⟨(R u109 Z2357 109),Z6432,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3359,(R (R (R Z7733 u28 28) u30 30) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z820,Z4893,Z820,Z820⟩,⟨Z1879,Z5607,Z1879,Z1879⟩,⟨Z2626,(R (R Z6848 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z226 65),Z3858,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1039,Z5056,Z1039,Z1039⟩,⟨Z2060,Z5756,Z2060,Z2060⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z7238 u28 28),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4213,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1315,(R Z5170 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2249 43),(R (R Z6134 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3158,(R (R Z7454 u30 30) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4572,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1614,(R (R Z5352 u27 27) u91 91),Z1614,Z1614⟩,⟨(R Z2456 u64 64),(R (R (R Z6536 u28 28) u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3420,(R (R Z7772 u30 30) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4924,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1924 109),(R (R Z5654 u27 27) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2712 113),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3880,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1127,(R Z5078 u78 78),Z1127,Z1127⟩,⟨Z2176,Z5806,Z2176,Z2176⟩,⟨(R u60 Z2959 60),(R Z7312 u16 16),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4323 u22 22) u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z5203,Z1353,Z1353⟩,⟨(R u45 Z2308 45),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u128 Z3238 128),(R (R (R Z7533 u30 30) u94 94) u104 104),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨Z611,Z4732,Z611,Z611⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5375,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z6584 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z4787 u27 27) u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1780,(R (R (R Z5446 u22 22) u27 27) u91 91),Z1780,Z1780⟩,⟨(R u49 Z2529 49),(R (R Z6767 u16 16) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z174,Z3758,Z174,Z174⟩,⟨(R u87 Z968 87),(R (R Z4991 u27 27) u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1986,(R (R Z5685 u27 27) u91 91),Z1986,Z1986⟩,⟨(R u120 Z2773 120),(R (R Z7062 u16 16) u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4064 u22 22),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R (R Z5129 u27 27) u78 78) u91 91),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u43 Z2219 43),(R Z5992 u28 28),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z489,(R (R Z4472 u27 27) u91 91),Z489,Z489⟩,⟨(R Z1490 u30 30),(R (R Z5252 u27 27) u91 91),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2329,(R Z6362 u28 28),Z2329,Z2329⟩,⟨Z3321,(R (R (R (R Z7654 u30 30) u88 88) u94 94) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3608,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z756,(R (R Z4843 u27 27) u91 91),Z756,Z756⟩,⟨Z1853,(R (R Z5589 u27 27) u91 91),Z1853,Z1853⟩,⟨(R u49 Z2576 49),Z6798,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z191,Z3810,Z191,Z191⟩,⟨Z1018,Z5016,Z1018,Z1018⟩,⟨Z2021,Z5724,Z2021,Z2021⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R Z7143 u30 30) u94 94),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z353,(R Z4156 u78 78),Z353,Z353⟩,⟨(R Z1278 u27 27),(R Z5149 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2237 107),(R Z6056 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3119 45),(R (R Z7424 u28 28) u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4505 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1588,Z5283,Z1588,Z1588⟩,⟨(R u109 Z2363 109),(R (R Z6456 u28 28) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3378,(R (R (R Z7737 u28 28) u30 30) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z825 u78 78),(R Z4908 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1886 u104 104),Z5615,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R Z2651 u56 56),(R (R Z6852 u30 30) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3862,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5062 u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R Z2072 u56 56),Z5766,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u113 Z2928 113),(R Z7255 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z384,Z4232,Z384,Z384⟩,⟨(R (R Z1328 u28 28) u30 30),(R Z5176 u78 78),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u107 Z2269 107),Z6174,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7458 u30 30) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z594,Z4620,Z594,Z594⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5357 u27 27) u91 91),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6550 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3434,(R (R Z7777 u30 30) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3690,Z139,Z139⟩,⟨(R Z906 u22 22),Z4928,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1939,(R (R Z5658 u27 27) u91 91),Z1939,Z1939⟩,⟨(R u113 Z2720 113),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z283,Z3884,Z283,Z283⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5083 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2196,Z5826,Z2196,Z2196⟩,⟨Z2965,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),(R Z4367 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1357,(R Z5213 u22 22),Z1357,Z1357⟩,⟨(R u45 Z2312 45),(R Z6276 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3244 128),(R (R Z7537 u30 30) u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z615,Z4745,Z615,Z615⟩,⟨Z1731,Z5382,Z1731,Z1731⟩,⟨(R u113 Z2512 113),(R (R Z6592 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3551,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z696 u30 30),(R Z4802 u22 22),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u43 Z1789 43),(R (R (R Z5452 u22 22) u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),(R (R Z6773 u16 16) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z178,Z3762,Z178,Z178⟩,⟨Z989,(R (R Z4995 u27 27) u91 91),Z989,Z989⟩,⟨(R Z1991 u104 104),(R (R Z5691 u27 27) u91 91),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2778,(R (R Z7098 u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨Z331,Z4100,Z331,Z331⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (R Z5133 u27 27) u78 78) u91 91),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2224 43),(R Z6008 u104 104),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R Z7371 u16 16) u104 104),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z501,(R (R Z4476 u27 27) u91 91),Z501,Z501⟩,⟨Z1509,Z5258,Z1509,Z1509⟩,⟨(R u45 Z2333 45),Z6372,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3326,(R (R (R Z7658 u30 30) u88 88) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3612,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z774,Z4849,Z774,Z774⟩,⟨Z1861,(R (R Z5593 u27 27) u91 91),Z1861,Z1861⟩,⟨(R u113 Z2602 113),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3817,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1025,Z5024,Z1025,Z1025⟩,⟨(R Z2047 u104 104),Z5738,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z359,(R Z4172 u78 78),Z359,Z359⟩,⟨Z1290,(R Z5155 u78 78),Z1290,Z1290⟩,⟨(R u107 Z2241 107),Z6084,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3139 109),(R Z7434 u28 28),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4509 u27 27) u91 91),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1598 u23 23) u27 27),Z5302,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6464 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3388,(R (R Z7742 u28 28) u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z829 u78 78),(R Z4912 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1890,Z5636,Z1890,Z1890⟩,⟨(R u120 Z2667 120),Z6860,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R u87 Z1071 87),(R Z5066 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5772,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2942,(R (R Z7261 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4251,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1336,(R Z5182 u78 78),Z1336,Z1336⟩,⟨(R u107 Z2275 107),Z6216,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 Z3185 128),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨Z602,Z4632,Z602,Z602⟩,⟨Z1657,Z5363,Z1657,Z1657⟩,⟨(R u49 Z2490 49),(R (R Z6572 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3451,(R (R (R Z7783 u30 30) u94 94) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z152,Z3708,Z152,Z152⟩,⟨Z921,Z4942,Z921,Z921⟩,⟨Z1953,(R (R Z5664 u27 27) u91 91),Z1953,Z1953⟩,⟨Z2734,(R (R Z6995 u28 28) u104 104),Z2734,Z2734⟩⟩,⟨⟨Z292,(R Z3980 u78 78),Z292,Z292⟩,⟨(R Z1146 u94 94),(R (R Z5094 u22 22) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2202,Z5855,Z2202,Z2202⟩,⟨Z2989,(R (R Z7336 u16 16) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z465,(R (R Z4423 u27 27) u91 91),Z465,Z465⟩,⟨Z1451,(R (R Z5235 u27 27) u91 91),Z1451,Z1451⟩,⟨(R u109 Z2316 109),Z6296,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u120 Z3292 120) 128),(R (R Z7598 u30 30) u94 94),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4755 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1755,Z5392,Z1755,Z1755⟩,⟨(R u113 Z2516 113),Z6640,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3559,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z746 u16 16),Z4833,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1819 107),(R Z5459 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),(R Z6781 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z182,Z3767,Z182,Z182⟩,⟨Z995,(R (R Z5001 u27 27) u91 91),Z995,Z995⟩,⟨(R Z1995 u104 104),(R (R Z5697 u27 27) u91 91),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2787,(R (R Z7119 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z335,(R Z4123 u78 78),Z335,Z335⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),(R Z5139 u78 78),(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,⟨(R u107 Z2228 107),Z6032,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z7384 u16 16) u104 104),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4489 u27 27) u91 91),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1515 u94 94),Z5267,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2337 45),(R (R Z6414 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3351,(R Z7695 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z809,Z4866,Z809,Z809⟩,⟨Z1867,Z5601,Z1867,Z1867⟩,⟨(R u113 Z2612 113),(R (R (R Z6839 u28 28) u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3823,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1035,Z5042,Z1035,Z1035⟩,⟨Z2053,Z5752,Z2053,Z2053⟩,⟨(R u120 Z2867 120),(R (R Z7193 u30 30) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z366,(R (R Z4205 u27 27) u91 91),Z366,Z366⟩,⟨(R Z1304 u91 91),(R Z5163 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6112,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3147 109),(R (R Z7447 u28 28) u104 104),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z559 u91 91),Z4536,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u87 Z1606 87),(R (R (R Z5315 u22 22) u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6476 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3412,(R (R Z7757 u28 28) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3671,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4919 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1904 45),Z5645,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2687 49),(R Z6891 u28 28),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z262,Z3876,Z262,Z262⟩,⟨(R u87 Z1082 87),(R Z5072 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5778,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2952,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2952,Z2952⟩⟩,⟨⟨Z406,Z4291,Z406,Z406⟩,⟨Z1343,(R (R Z5196 u27 27) u91 91),Z1343,Z1343⟩,⟨(R u45 Z2300 45),(R Z6244 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3232 u64 64),(R Z7523 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z607,Z4688,Z607,Z607⟩,⟨(R (R Z1672 u88 88) u94 94),Z5371,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u49 Z2497 49),(R (R (R Z6577 u30 30) u94 94) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3456,(R (R Z7789 u30 30) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z161,Z3715,Z161,Z161⟩,⟨Z926,(R (R (R Z4954 u22 22) u27 27) u91 91),Z926,Z926⟩,⟨Z1961,(R (R Z5670 u27 27) u91 91),Z1961,Z1961⟩,⟨(R (R Z2758 u22 22) u56 56),(R (R Z7005 u30 30) u94 94),(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4004 u27 27) u91 91),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1187 87),(R Z5118 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2206,Z5956,Z2206,Z2206⟩,⟨(R Z2993 u124 124),(R (R (R Z7344 u16 16) u30 30) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z472,Z4445,Z472,Z472⟩,⟨(R (R Z1462 u91 91) u124 124),Z5240,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 Z2321 109),(R (R Z6314 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R u120 Z3299 120) 128),(R (R Z7633 u28 28) u88 88),(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4759 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1770,Z5410,Z1770,Z1770⟩,⟨(R u113 Z2521 113),(R Z6715 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3522,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 Z663 109),(R (R Z4772 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1776,(R (R (R Z5443 u22 22) u27 27) u91 91),Z1776,Z1776⟩,⟨(R u49 Z2526 49),Z6740,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z167,Z3739,Z167,Z167⟩,⟨(R (R Z957 u23 23) u27 27),Z4981,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1968,(R (R Z5679 u27 27) u91 91),Z1968,Z1968⟩,⟨Z2770,(R (R Z7056 u16 16) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z307,Z4044,Z307,Z307⟩,⟨(R u87 Z1192 87),(R Z5126 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2216 43),Z5976,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2999,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z483,(R (R Z4469 u27 27) u91 91),Z483,Z483⟩,⟨Z1477,(R (R Z5248 u27 27) u91 91),Z1477,Z1477⟩,⟨(R u109 Z2326 109),Z6340,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R u120 Z3310 120) 128),(R (R Z7647 u28 28) u88 88),(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨Z752,(R (R Z4840 u27 27) u91 91),Z752,Z752⟩,⟨Z1847,(R Z5502 u22 22),Z1847,Z1847⟩,⟨(R u113 Z2558 113),(R Z6794 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z188,Z3794,Z188,Z188⟩,⟨Z1005,Z5013,Z1005,Z1005⟩,⟨Z2017,Z5712,Z2017,Z2017⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R (R Z7139 u30 30) u94 94) u104 104),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z345 87),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1260,(R Z5146 u78 78),Z1260,Z1260⟩,⟨(R u107 Z2234 107),Z6044,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3113 45),(R (R Z7402 u30 30) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4494 u27 27) u91 91),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1575,Z5272,Z1575,Z1575⟩,⟨(R u109 Z2358 109),Z6440,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3372,(R (R (R Z7734 u28 28) u30 30) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z821,Z4896,Z821,Z821⟩,⟨Z1883,Z5609,Z1883,Z1883⟩,⟨Z2628,(R (R Z6849 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z3859,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1040 u88 88),(R Z5057 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2062,Z5759,Z2062,Z2062⟩,⟨(R u49 Z2902 49),(R (R Z7239 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4214,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1316,(R Z5171 u78 78),Z1316,Z1316⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z6136 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3163,(R (R (R Z7455 u30 30) u94 94) u104 104),Z3163,Z3163⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4586,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u87 Z1618 87),(R (R Z5353 u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2457 u16 16),(R Z6538 u28 28),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3428,(R (R Z7773 u30 30) u94 94),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z883,(R (R Z4925 u27 27) u91 91),Z883,Z883⟩,⟨(R u109 Z1925 109),(R (R Z5655 u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2713 113),(R (R Z6926 u16 16) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3881,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1128,(R Z5079 u78 78),Z1128,Z1128⟩,⟨Z2177,Z5810,Z2177,Z2177⟩,⟨(R u60 Z2960 60),(R (R Z7314 u16 16) u104 104),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4324 u22 22) u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1354 u94 94),Z5206,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2309 45),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3239 128),(R (R Z7534 u30 30) u94 94),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z612,(R Z4733 u78 78),Z612,Z612⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5377,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z6586 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z693 u16 16),Z4789,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1781,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1781,Z1781⟩,⟨(R u49 Z2530 49),(R (R Z6769 u16 16) u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z175,Z3759,Z175,Z175⟩,⟨(R u87 Z969 87),(R (R Z4992 u27 27) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1987,(R (R Z5686 u27 27) u91 91),Z1987,Z1987⟩,⟨(R u120 Z2774 120),(R Z7066 u16 16),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z325 u23 23),(R (R Z4076 u27 27) u91 91),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R (R Z5130 u27 27) u78 78) u91 91),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u43 Z2221 43),(R (R Z5994 u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3011 43),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z495,(R (R Z4473 u27 27) u91 91),Z495,Z495⟩,⟨(R Z1491 u30 30),(R (R Z5253 u27 27) u91 91),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2330 45),(R Z6364 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3322,(R (R (R Z7655 u30 30) u88 88) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3609,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z758,(R (R Z4844 u27 27) u91 91),Z758,Z758⟩,⟨Z1856,(R (R Z5590 u27 27) u91 91),Z1856,Z1856⟩,⟨(R u49 Z2579 49),Z6801,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z192,Z3811,Z192,Z192⟩,⟨Z1019,Z5019,Z1019,Z1019⟩,⟨(R Z2043 u104 104),Z5727,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u120 Z2818 120),(R Z7152 u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z354,(R Z4159 u78 78),Z354,Z354⟩,⟨Z1279,(R Z5150 u78 78),Z1279,Z1279⟩,⟨(R u107 Z2238 107),(R (R Z6066 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3121 45),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4506 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1593 u23 23) u27 27),Z5290,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R Z2381 u78 78),(R (R (R Z6457 u30 30) u88 88) u94 94),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3382,(R (R (R Z7738 u28 28) u30 30) u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z826 u78 78),(R (R (R Z4909 u27 27) u78 78) u91 91),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1887,Z5624,Z1887,Z1887⟩,⟨(R u120 Z2660 120),(R (R Z6853 u30 30) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3863,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5063 u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R Z2074 u56 56),Z5767,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u113 Z2930 113),(R (R Z7257 u30 30) u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z390,Z4236,Z390,Z390⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5177 u78 78),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u107 Z2270 107),Z6184,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7459 u30 30) u94 94),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z596,Z4624,Z596,Z596⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5358 u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u128 Z2477 128),(R Z6552 u28 28),(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3436,(R (R Z7778 u30 30) u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3691,Z141,Z141⟩,⟨Z907,Z4935,Z907,Z907⟩,⟨Z1943,(R (R Z5661 u27 27) u91 91),Z1943,Z1943⟩,⟨(R u113 Z2725 113),(R (R Z6976 u88 88) u104 104),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z285,Z3885,Z285,Z285⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5086 u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2198,Z5837,Z2198,Z2198⟩,⟨Z2978,(R (R (R Z7333 u16 16) u28 28) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z455,(R Z4368 u22 22),Z455,Z455⟩,⟨(R Z1358 u94 94),(R Z5216 u22 22),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2313 109),(R Z6278 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3246 128),(R Z7552 u104 104),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z616,Z4750,Z616,Z616⟩,⟨Z1742,Z5384,Z1742,Z1742⟩,⟨(R u113 Z2513 113),(R (R Z6594 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4812 u22 22),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z1804 43),(R (R (R Z5453 u22 22) u27 27) u91 91),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2550 113),(R Z6774 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z179,Z3763,Z179,Z179⟩,⟨Z990,(R (R Z4996 u27 27) u91 91),Z990,Z990⟩,⟨(R Z1992 u104 104),(R (R Z5692 u27 27) u91 91),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2779,(R (R Z7108 u28 28) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u87 Z332 87),Z4116,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1218,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1218,Z1218⟩,⟨(R u43 Z2225 43),Z6012,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7372 u16 16),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z505,(R (R Z4480 u27 27) u91 91),Z505,Z505⟩,⟨Z1510,Z5262,Z1510,Z1510⟩,⟨(R u45 Z2334 45),(R Z6380 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3327,(R (R Z7673 u88 88) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z775,Z4857,Z775,Z775⟩,⟨Z1862,(R (R Z5596 u27 27) u91 91),Z1862,Z1862⟩,⟨(R u113 Z2603 113),(R Z6821 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3818,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1029,Z5027,Z1029,Z1029⟩,⟨Z2048,Z5741,Z2048,Z2048⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7183 u16 16),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z360,(R Z4184 u78 78),Z360,Z360⟩,⟨Z1299,(R Z5156 u78 78),Z1299,Z1299⟩,⟨Z2242,Z6092,Z2242,Z2242⟩,⟨(R u109 Z3141 109),(R (R Z7435 u30 30) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4510 u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1600 87),Z5305,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6468 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3390,(R Z7743 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4913 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1892 45),Z5637,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2673 120),(R Z6872 u104 104),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z249,Z3873,Z249,Z249⟩,⟨(R u87 Z1072 87),(R Z5067 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5773,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2946,(R (R Z7263 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4252,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1337,(R Z5185 u78 78),Z1337,Z1337⟩,⟨(R u107 Z2277 107),Z6220,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3195 128),(R (R Z7506 u88 88) u104 104),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z603,Z4644,Z603,Z603⟩,⟨(R u128 Z1658 128),Z5366,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2491 49),(R (R Z6573 u30 30) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3452,(R (R (R Z7784 u30 30) u94 94) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3710,Z158,Z158⟩,⟨Z922,Z4944,Z922,Z922⟩,⟨Z1955,(R (R Z5665 u27 27) u91 91),Z1955,Z1955⟩,⟨Z2742,(R Z6999 u28 28),Z2742,Z2742⟩⟩,⟨⟨(R Z294 u78 78),Z3984,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R (R Z5115 u27 27) u78 78) u91 91),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2203,Z5856,Z2203,Z2203⟩,⟨Z2990,(R (R (R Z7337 u16 16) u88 88) u104 104),Z2990,Z2990⟩⟩,⟨⟨Z466,(R (R Z4424 u27 27) u91 91),Z466,Z466⟩,⟨Z1453,Z5236,Z1453,Z1453⟩,⟨(R u109 Z2317 109),Z6300,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3293 128),(R (R (R Z7599 u30 30) u94 94) u104 104),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u45 Z627 45),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1756,Z5398,Z1756,Z1756⟩,⟨(R u113 Z2518 113),Z6676,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3560,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z747 u16 16),Z4836,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1827 107),(R Z5463 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),(R Z6783 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z184,Z3769,Z184,Z184⟩,⟨Z996,Z5007,Z996,Z996⟩,⟨Z1996,(R (R Z5700 u27 27) u91 91),Z1996,Z1996⟩,⟨Z2801,(R (R (R Z7128 u28 28) u30 30) u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u87 Z336 87),(R Z4124 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),(R Z5140 u78 78),(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,⟨(R u107 Z2229 107),Z6036,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R Z7385 u16 16) u104 104),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z509,(R (R Z4490 u27 27) u91 91),Z509,Z509⟩,⟨(R Z1516 u94 94),Z5268,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2338 45),(R (R Z6416 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3352,(R (R Z7697 u30 30) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z810,Z4867,Z810,Z810⟩,⟨Z1873,Z5602,Z1873,Z1873⟩,⟨(R u113 Z2614 113),(R Z6840 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3825,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1036 u88 88),Z5045,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2054,Z5753,Z2054,Z2054⟩,⟨(R u128 (R u120 Z2868 120) 128),(R (R Z7206 u30 30) u94 94),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z369,(R (R Z4206 u27 27) u91 91),Z369,Z369⟩,⟨Z1305,(R Z5164 u78 78),Z1305,Z1305⟩,⟨(R u43 Z2246 43),Z6116,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3150 109),(R Z7448 u28 28),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z565,Z4558,Z565,Z565⟩,⟨Z1608,(R (R Z5340 u27 27) u91 91),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6484 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3415,(R (R Z7769 u30 30) u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4920 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1905 45),Z5646,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2688 49),(R (R Z6892 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3877,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u87 Z1083 87),(R Z5075 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5782,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2953,(R Z7299 u16 16),Z2953,Z2953⟩⟩,⟨⟨(R u1 Z408 1),Z4307,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,Z5197,Z1347,Z1347⟩,⟨(R u45 Z2301 45),(R (R Z6246 u16 16) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3234 u64 64),(R (R Z7525 u28 28) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z608,Z4692,Z608,Z608⟩,⟨Z1678,Z5372,Z1678,Z1678⟩,⟨(R u49 Z2505 49),(R (R (R Z6578 u30 30) u94 94) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3458,(R (R Z7791 u30 30) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z162,Z3716,Z162,Z162⟩,⟨Z927,(R Z4955 u22 22),Z927,Z927⟩,⟨Z1962,(R (R Z5671 u27 27) u91 91),Z1962,Z1962⟩,⟨(R (R Z2760 u22 22) u56 56),(R Z7016 u104 104),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4010,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1188 87),(R Z5120 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2210 43),Z5960,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2994 u124 124),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z475,Z4448,Z475,Z475⟩,⟨(R (R Z1463 u91 91) u124 124),Z5241,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 Z2322 109),(R (R Z6316 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3300 128),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4760 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1771,Z5411,Z1771,Z1771⟩,⟨Z2522,(R Z6719 u88 88),Z2522,Z2522⟩,Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38902 ok38902)
