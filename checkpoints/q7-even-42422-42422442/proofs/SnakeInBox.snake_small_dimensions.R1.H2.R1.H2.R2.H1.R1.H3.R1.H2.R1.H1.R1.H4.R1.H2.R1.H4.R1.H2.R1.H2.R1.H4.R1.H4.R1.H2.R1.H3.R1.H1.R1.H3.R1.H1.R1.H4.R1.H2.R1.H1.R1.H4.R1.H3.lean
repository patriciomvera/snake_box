import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s20793 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855301925681393827856) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 738678308946083848) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322920481182758518798) (lf 130857453863016) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 16980549875)) (node (node (lf 84122371432583) (lf 138553498779678) (lf 84122371432583) (lf 84122371432583)) (node (lf 8707709976289488486564) (lf 792721504877281294) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15101272265) (lf 3293453)) (node (node (lf 10035389090457605734408) (lf 138552693817416) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 132503030800529) (lf 1098975076840013872) (lf 132503030800529) (lf 132503030800529)) (lf 15906676933) (lf 3244369)) (node (node (lf 972865490711134344) (lf 950363985986175012) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115624304800) (lf 882808892198256678) (lf 106115624304800) (lf 106115624304800)) (lf 15906726061) (lf 116561320067102))) (node (node (node (lf 1597579) (lf 6346436649659320827928) (lf 1597579) (lf 1597579)) (node (lf 57728185999369) (lf 91268592222216) (lf 57728185999369) (lf 57728185999369)) (lf 14027448465) (lf 2089207)) (node (node (lf 1006739467) (lf 138553498861608) (lf 1006739467) (lf 1006739467)) (node (lf 16040419495) (lf 765699907515662356) (lf 16040419495) (lf 16040419495)) (lf 1827023) (lf 3522841)) (node (node (lf 97317584773257) (lf 138554573062256) (lf 97317584773257) (lf 97317584773257)) (node (lf 134153036513444) (lf 127555966599272) (lf 134153036513444) (lf 134153036513444)) (lf 16040911047) (lf 3195245)) (node (node (lf 8191210140627843104918) (lf 1098994318696153126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670170696942895236) (lf 846774598292095024) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175194347) (lf 1080971124496269356))) (node (node (node (lf 10000343173) (lf 1080980469002928152) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 720657313635139596) (lf 1400875) (lf 1400875)) (lf 1728707) (lf 1144052860663513322)) (node (node (lf 9731940485) (lf 1135020367338389548) (lf 9731940485) (lf 9731940485)) (node (lf 26941055115281) (lf 801730904363253796) (lf 26941055115281) (lf 26941055115281)) (lf 1892581) (lf 3309863)) (node (node (lf 10268876947) (lf 1071972718918615048) (lf 10268876947) (lf 10268876947)) (node (lf 16980123837) (lf 6494001601647080685604) (lf 16980123837) (lf 16980123837)) (lf 15638257833) (lf 3187075)) (node (node (lf 1008911880453079192) (lf 130856044576824) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135754527527676485877768) (lf 882808893003563058) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129856716849) (lf 131955624009840))) (node (node (node (lf 13355786375) (lf 1135001674700914718) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 846767998806310924) (lf 59926403915789) (lf 59926403915789)) (lf 2023641) (lf 1148553160883421374)) (node (node (lf 10671480971) (lf 1008919579114192960) (lf 10671480971) (lf 10671480971)) (node (lf 12953460909) (lf 792727003643379754) (lf 12953460909) (lf 12953460909)) (lf 1876069) (lf 3408193)) (node (node (lf 1253401) (lf 116011094409236) (lf 1253401) (lf 1253401)) (node (lf 140200686117023) (lf 882808892064038948) (lf 140200686117023) (lf 140200686117023)) (lf 16846266603) (lf 1080953530431176720)) (node (node (lf 11611218085) (lf 14161576004) (lf 11611218085) (lf 11611218085)) (node (lf 15906513099) (lf 1044949475376562256) (lf 15906513099) (lf 15906513099)) (lf 1085498367919587536) (lf 7084261372214724771856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371846788543219826704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 801728703729385480) (lf 31338833174537) (lf 31338833174537)) (lf 8781650092566125297806) (lf 16980549875)) (node (node (lf 92918464454789) (lf 7084324435803647606824) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879669927) (lf 846770197963816974) (lf 11879669927) (lf 11879669927)) (lf 14564270233) (lf 3293455)) (node (node (lf 114908697059469) (lf 1135039060915388488) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308920467) (lf 1044932980823097394) (lf 16308920467) (lf 16308920467)) (lf 15369543845) (lf 3490135)) (node (node (lf 86871821664394) (lf 1071972720797663268) (lf 86871821664394) (lf 86871821664394)) (node (lf 1614019) (lf 12617826342) (lf 1614019) (lf 1614019)) (lf 16980517101) (lf 138551552622622))) (node (node (node (lf 1089541) (lf 954857689203441688) (lf 1089541) (lf 1089541)) (node (lf 97318121824393) (lf 96766150443016) (lf 97318121824393) (lf 97318121824393)) (lf 132505178595473) (lf 16577896681)) (node (node (lf 10403029131) (lf 954868685662060588) (lf 10403029131) (lf 10403029131)) (node (lf 12819161231) (lf 103364831641620) (lf 12819161231) (lf 12819161231)) (lf 123709958062288) (lf 3440927)) (node (node (lf 6493974569610265067656) (lf 950337595827666952) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4228325427) (lf 1540256) (lf 4228325427) (lf 4228325427)) (lf 9076870068535266164902) (lf 3162479)) (node (node (lf 88521357598865) (lf 14161412144) (lf 88521357598865) (lf 88521357598865)) (node (lf 15503794375) (lf 11811618864) (lf 15503794375) (lf 15503794375)) (lf 16175194319) (lf 927847087293972544))) (node (node (node (lf 11074117765) (lf 138553498730520) (lf 11074117765) (lf 11074117765)) (node (lf 15771984011) (lf 792721504743063564) (lf 15771984011) (lf 15771984011)) (lf 1098997070630109380) (lf 139105000128700)) (node (node (lf 43432789811215) (lf 1144030865128407084) (lf 43432789811215) (lf 43432789811215)) (node (lf 62125695672337) (lf 1071946882005975076) (lf 62125695672337) (lf 62125695672337)) (lf 1876131) (lf 3244331)) (node (node (lf 14295441557) (lf 950340894765252622) (lf 14295441557) (lf 14295441557)) (node (lf 1564735) (lf 91270471270436) (lf 1564735) (lf 1564735)) (lf 15638241449) (lf 3383707)) (node (node (lf 319523) (lf 116011631607876) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 114361826410552) (lf 128106595131529) (lf 128106595131529)) (lf 62129454063665) (lf 16913268899))) (node (node (node (lf 7305658333200028598407) (lf 8855301933377975222302) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304007577771) (lf 846773496364531724) (lf 130304007577771) (lf 130304007577771)) (lf 1728663) (lf 3195139)) (node (node (lf 1187857) (lf 123159530963008) (lf 1187857) (lf 1187857)) (node (lf 11879653521) (lf 882798996190953514) (lf 11879653521) (lf 11879653521)) (lf 7047258149) (lf 3178821)) (node (node (lf 10330573011789929414664) (lf 1062965520469164052) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356228145) (lf 1071960076413943844) (lf 35738356228145) (lf 35738356228145)) (lf 16040943819) (lf 900827138058944536)) (node (node (lf 11611185285) (lf 1071986467847127148) (lf 11611185285) (lf 11611185285)) (node (lf 14027366541) (lf 1062977068025610344) (lf 14027366541) (lf 14027366541)) (lf 1085498367650955440) (lf 8855193839290336739344)))) (node (node (node (node (lf 1335429) (lf 1144030863249358864) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 936836692550746120) (lf 26940786647049) (lf 26940786647049)) (lf 62127843434569) (lf 2072821)) (node (node (lf 110512261177481) (lf 7600923341861002149928) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819243175) (lf 882808890587643918) (lf 12819243175) (lf 12819243175)) (lf 1728715) (lf 3391763)) (node (node (lf 114909770817679) (lf 138553499172942) (lf 114909770817679) (lf 114909770817679)) (node (lf 16443220147) (lf 104464342564920) (lf 16443220147) (lf 16443220147)) (lf 7449927719) (lf 3228003)) (node (node (lf 157232243326990) (lf 116009617260582) (lf 157232243326990) (lf 157232243326990)) (node (lf 1459205866317692932) (lf 7010555475006696325162) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 15906676909) (lf 864785697394393132))) (node (node (node (lf 4630585349) (lf 9371720692151699734552) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289445) (lf 882808890184990728) (lf 128104984289445) (lf 128104984289445)) (lf 16175079633) (lf 135256306680024)) (node (node (lf 11476787339) (lf 9371810775139363586092) (lf 11476787339) (lf 11476787339)) (node (lf 855780697633505422) (lf 9932570644) (lf 855780697633505422) (lf 855780697633505422)) (lf 1013431976446263456) (lf 3178789)) (node (node (lf 7674638256168252850312) (lf 950350789967396872) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4362543145) (lf 1062957274937262148) (lf 4362543145) (lf 4362543145)) (lf 13282160193960349040680) (lf 3375473)) (node (node (lf 123705863954577) (lf 950367285460631602) (lf 123705863954577) (lf 123705863954577)) (node (lf 8486430125394151096454) (lf 1062952877964492848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17114718415) (lf 123158390112320))) (node (node (node (lf 1105927) (lf 6346436652957855711262) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 855771899526365196) (lf 26941055131661) (lf 26941055131661)) (lf 729111) (lf 210015244697710)) (node (node (lf 87420906365067) (lf 9372026947921477763116) (lf 87420906365067) (lf 87420906365067)) (node (lf 62126769446929) (lf 792724804620124198) (lf 62126769446929) (lf 62126769446929)) (lf 1892515) (lf 3178801)) (node (node (lf 204823) (lf 116011094360078) (lf 204823) (lf 204823)) (node (lf 4362592287) (lf 846773497975144484) (lf 4362592287) (lf 4362592287)) (lf 132506789159081) (lf 3539327)) (node (node (lf 1400995) (lf 129756533588076) (lf 1400995) (lf 1400995)) (node (lf 8560226109437932765320) (lf 882809993186279486) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507192107217) (lf 1144046257687216240))) (node (node (node (lf 40133852274697) (lf 1135017067863932958) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304812884139) (lf 1044938477039058956) (lf 130304812884139) (lf 130304812884139)) (lf 1630359) (lf 3350935)) (node (node (lf 26939175854089) (lf 1080987068757049408) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686353) (lf 11409817642) (lf 16174686353) (lf 16174686353)) (lf 7852564549) (lf 3293509)) (node (node (lf 88520954929301) (lf 122606553661476) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926223028272) (lf 846773498109362214) (lf 175926223028272) (lf 175926223028272)) (lf 9224444023324234301610) (lf 1080971123154092056)) (node (node (lf 10847144904496058220550) (lf 16376291444) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114362766885004) (lf 15839232108) (lf 114362766885004) (lf 114362766885004)) (lf 16846332147) (lf 954857688666570768)))) (node (node (node (node (lf 1335431) (lf 1144052853481914384) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 846766899026231304) (lf 57727112224777) (lf 57727112224777)) (lf 12396716465226540187664) (lf 16980549845)) (node (node (lf 7379454313395251101828) (lf 1135012670488444968) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040583345) (lf 1071960074937548814) (lf 16040583345) (lf 16040583345)) (lf 1663131) (lf 3326229)) (node (node (lf 114908697043081) (lf 139653010849918) (lf 114908697043081) (lf 114908697043081)) (node (lf 16443220133) (lf 1310776) (lf 16443220133) (lf 16443220133)) (lf 16577798375) (lf 3228009)) (node (node (lf 88521357582479) (lf 950373881725190182) (lf 88521357582479) (lf 88521357582479)) (node (lf 15369576645) (lf 1044938479052324906) (lf 15369576645) (lf 15369576645)) (lf 69826572574799) (lf 116561320181804))) (node (node (node (lf 2483200005) (lf 1135012669414703128) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881915957412) (lf 1071960074534895624) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 132505178546321) (lf 16980599027)) (node (node (lf 1155085) (lf 8855337969871575646252) (lf 1155085) (lf 1155085)) (node (lf 1071961176731336846) (lf 12617678868) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 942183) (lf 3326245)) (node (node (lf 12013707411) (lf 950363984107126792) (lf 12013707411) (lf 12013707411)) (node (lf 4228276267) (lf 1062977066146562152) (lf 4228276267) (lf 4228276267)) (lf 13282160193960214593576) (lf 3277173)) (node (node (lf 123708011454617) (lf 14161428530) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729259970569) (lf 114361021104176) (lf 57729259970569) (lf 57729259970569)) (lf 62129856946257) (lf 1144021520621748288))) (node (node (node (lf 4765048839) (lf 7600833264370896437278) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964941) (lf 10738565132) (lf 59926403964941) (lf 59926403964941)) (lf 1540295949652901910) (lf 1720444884563640382)) (node (node (lf 113809185431687) (lf 8855337980866691924032) (lf 113809185431687) (lf 113809185431687)) (node (lf 11216124835161333661712) (lf 936839992696242214) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 1990851) (lf 3424567)) (node (node (lf 10268893319) (lf 950349691261059092) (lf 10268893319) (lf 10268893319)) (node (lf 8523341855) (lf 103365099323428) (lf 8523341855) (lf 8523341855)) (lf 7449976939) (lf 878307490117713936)) (node (node (lf 10773096719422698307588) (lf 1827004) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1695947) (lf 936856487249707076) (lf 1695947) (lf 1695947)) (lf 132507057856721) (lf 1008889889078575120))) (node (node (node (lf 79791760605864921497911300) (lf 1080980469405581342) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577741) (lf 114358605185036) (lf 130304007577741) (lf 130304007577741)) (lf 15101272277) (lf 3293449)) (node (node (lf 44531361882121) (lf 9372026958916594040896) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751766673) (lf 882802294725836848) (lf 106114751766673) (lf 106114751766673)) (lf 16443580645) (lf 3539273)) (node (node (lf 119307817394313) (lf 950350791846445092) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115691323553) (lf 103365233541158) (lf 106115691323553) (lf 106115691323553)) (lf 139104396091627) (lf 878296495940796446)) (node (node (lf 1384489) (lf 720654014831771656) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 127557308317776) (lf 1695823) (lf 1695823)) (lf 2007157) (lf 7379562399781945344016))))) (node (node (node (node (node (lf 90117) (lf 1135012668877832208) (lf 90117) (lf 90117)) (node (lf 31339370061863) (lf 747685508200841224) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405666967695) (lf 130857722298476) (lf 131405666967695) (lf 131405666967695)) (lf 16443662549)) (node (node (lf 92918464454791) (lf 1144037461258649630) (lf 92918464454791) (lf 92918464454791)) (node (lf 8707709976289488486540) (lf 103364831592462) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1843417) (lf 3162383)) (node (node (lf 79724190736521) (lf 1144030867007455304) (lf 79724190736521) (lf 79724190736521)) (node (lf 132504104607889) (lf 11812470832) (lf 132504104607889) (lf 132504104607889)) (lf 15906676901) (lf 3408215)) (node (node (lf 972865490711117960) (lf 950367284521107492) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115624206496) (lf 936852087726800934) (lf 106115624206496) (lf 106115624206496)) (lf 139104396091621) (lf 123158389833758))) (node (node (node (lf 1335443) (lf 954855490180153368) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 846770197561163784) (lf 97318121824421) (lf 97318121824421)) (lf 123709085573321) (lf 2023655)) (node (node (lf 2885787659) (lf 1144052855092527144) (lf 2885787659) (lf 2885787659)) (node (lf 12819193999) (lf 792721505279934484) (lf 12819193999) (lf 12819193999)) (lf 2089183) (lf 3391773)) (node (node (lf 114909770817673) (lf 1144046261780856944) (lf 114909770817673) (lf 114909770817673)) (node (lf 134153036513428) (lf 129754989854828) (lf 134153036513428) (lf 134153036513428)) (lf 16040911015) (lf 3244397)) (node (node (lf 8191210140627843104910) (lf 14161330214) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 103365904629808) (lf 1630279) (lf 1630279)) (lf 140203907735783) (lf 1144008874291871788))) (node (node (node (lf 11074084997) (lf 138552693424152) (lf 11074084997) (lf 11074084997)) (node (lf 10994736873683535806474) (lf 738678309214519308) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 1990867) (lf 139105067245805)) (node (node (lf 11611021453) (lf 123159530799148) (lf 11611021453) (lf 11611021453)) (node (lf 62125695672361) (lf 90170691354660) (lf 62125695672361) (lf 62125695672361)) (lf 1925349) (lf 3326247)) (node (node (lf 14295408787) (lf 1098994316682887176) (lf 14295408787) (lf 14295408787)) (node (lf 139101174472877) (lf 747687701855387684) (lf 139101174472877) (lf 139101174472877)) (lf 128108608430249) (lf 3219847)) (node (node (lf 1008911880453079184) (lf 134154579509304) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99135754527527676485861384) (lf 1044938479589195826) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 62129722695761) (lf 16913170627))) (node (node (node (lf 11208351879) (lf 9371720695450234617886) (lf 11208351879) (lf 11208351879)) (node (lf 11068532859376786292772) (lf 91268860657676) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1777815) (lf 9408965512754617893054)) (node (node (lf 13892706443) (lf 8855365002464456196160) (lf 13892706443) (lf 13892706443)) (node (lf 11879686289) (lf 801734202898137130) (lf 11879686289) (lf 11879686289)) (lf 7315726437) (lf 3440961)) (node (node (lf 31337759285257) (lf 950363984912433172) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325151) (lf 936852087592583204) (lf 17114325151) (lf 17114325151)) (lf 15906726091) (lf 138551552507920)) (node (node (lf 125905692598437) (lf 1071984268823871592) (lf 125905692598437) (lf 125905692598437)) (node (lf 15906463941) (lf 1062963873886077008) (lf 15906463941) (lf 15906463941)) (lf 1085498367919587504) (lf 954849992085061648)))) (node (node (node (node (lf 1106053) (lf 1135020365459341328) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 87970057486344) (lf 57728185999399) (lf 57728185999399)) (lf 8781650092566125265038) (lf 16443662549)) (node (node (lf 110510650499205) (lf 954857690277183528) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819243179) (lf 846773496498749454) (lf 12819243179) (lf 12819243179)) (lf 1777817) (lf 3326223)) (node (node (lf 88520417992841) (lf 1144052857240010824) (lf 88520417992841) (lf 88520417992841)) (node (lf 133052920774802) (lf 1098976176351641650) (lf 133052920774802) (lf 133052920774802)) (lf 1892455) (lf 3318163)) (node (node (lf 172045) (lf 1098994318561935396) (lf 172045) (lf 172045)) (node (lf 1630403) (lf 129753513033766) (lf 1630403) (lf 1630403)) (lf 139104396091565) (lf 1144021518340046878))) (node (node (node (lf 872488965) (lf 1008900884731887640) (lf 872488965) (lf 872488965)) (node (lf 128104984289447) (lf 103363220275208) (lf 128104984289447) (lf 128104984289447)) (lf 15101206729) (lf 135256306680024)) (node (node (lf 11476770955) (lf 1008911881190506540) (lf 11476770955) (lf 11476770955)) (node (lf 16040583335) (lf 855771900063236116) (lf 16040583335) (lf 16040583335)) (lf 1013431976446263456) (lf 3473695)) (node (node (lf 7674566190327676371080) (lf 950340894362599432) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825623079) (lf 936853186835775550) (lf 3825623079) (lf 3825623079)) (lf 1908841) (lf 3244399)) (node (node (lf 106113677910169) (lf 116010422566962) (lf 106113677910169) (lf 106113677910169)) (node (lf 13490512007) (lf 882808892869345328) (lf 13490512007) (lf 13490512007)) (lf 17114718443) (lf 116561118781504))) (node (node (node (lf 13221601413) (lf 1144037460855996440) (lf 13221601413) (lf 13221601413)) (node (lf 1053936882281627786) (lf 801728703997820940) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 972894631594852500) (lf 139105000063164)) (node (node (lf 9961376916589078724614) (lf 138553498894380) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 35737416572945) (lf 1098968479770247204) (lf 35737416572945) (lf 35737416572945)) (lf 1925351) (lf 3309867)) (node (node (lf 14295408773) (lf 950349690858405902) (lf 14295408773) (lf 14295408773)) (node (lf 532543) (lf 846770199440212004) (lf 532543) (lf 532543)) (lf 128108474212521) (lf 3408255)) (node (node (lf 352291) (lf 116012436914256) (lf 352291) (lf 352291)) (node (lf 128107132035209) (lf 127555966140472) (lf 128107132035209) (lf 128107132035209)) (lf 13577312605488242360368) (lf 16913268931))) (node (node (node (lf 1122313) (lf 1135012669817356318) (lf 1122313) (lf 1122313)) (node (lf 103915460059301) (lf 7010555458514021908492) (lf 103915460059301) (lf 103915460059301)) (lf 1827015) (lf 3252619)) (node (node (lf 9346855575561) (lf 1080980471687282752) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686377) (lf 1044928582776586282) (lf 16174686377) (lf 16174686377)) (lf 7852630117) (lf 3195205)) (node (node (lf 10330573028832560988180) (lf 1071972719723921428) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047669808) (lf 12617809956) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16040943787) (lf 116561320017944)) (node (node (lf 15369347237) (lf 15839420524) (lf 15369347237) (lf 15369347237)) (node (lf 15906513037) (lf 1071984267280367720) (lf 15906513037) (lf 15906513037)) (lf 1085497268139327664) (lf 1134999474738102288)))) (node (node (node (node (lf 1597573) (lf 138553498664976) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 1044923083607834632) (lf 57727649128485) (lf 57727649128485)) (lf 44535523123217) (lf 16443547861)) (node (node (lf 110512261243017) (lf 954868685393625128) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879637135) (lf 936852086116188174) (lf 11879637135) (lf 11879637135)) (lf 2056403) (lf 3195157)) (node (node (lf 114910844559503) (lf 1135039061318041678) (lf 114910844559503) (lf 114910844559503)) (node (lf 12013838485) (lf 114359947362360) (lf 12013838485) (lf 12013838485)) (lf 7986798631) (lf 3342691)) (node (node (lf 157234323775510) (lf 116011094556710) (lf 157234323775510) (lf 157234323775510)) (node (lf 11953940559313576148996) (lf 103365501976618) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16980484269) (lf 878307491996762156))) (node (node (node (lf 1409392645) (lf 7379562404179991855128) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 936852085713534984) (lf 128104447385737) (lf 128104447385737)) (lf 15101206673) (lf 16510681304)) (node (node (lf 11476885643) (lf 7600959372857044434988) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176731369638) (lf 882808890990297108) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 843877) (lf 3195173)) (node (node (lf 3422724115) (lf 950357387037261832) (lf 3422724115) (lf 3422724115)) (node (lf 4362543129) (lf 13154648132) (lf 4362543129) (lf 4362543129)) (lf 108807456308923179341512744) (lf 3408241)) (node (node (lf 123708011454623) (lf 1044951123972915250) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 1071960077219250224) (lf 1646665) (lf 1646665)) (lf 9372026984762366017742) (lf 1080971125838446656))) (node (node (node (lf 1006706695) (lf 1134999475677626398) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416811) (lf 882793497290637324) (lf 59926672416811) (lf 59926672416811)) (lf 974919) (lf 210015244697662)) (node (node (lf 9731956875) (lf 7600959383852160712768) (lf 9731956875) (lf 9731956875)) (node (lf 11215908654132547092496) (lf 801732003874881574) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 1990891) (lf 3211569)) (node (node (lf 253975) (lf 950363984509779982) (lf 253975) (lf 253975)) (node (lf 8523358271) (lf 7010555471708161441828) (lf 8523358271) (lf 8523358271)) (lf 15638012073) (lf 734170311808974864)) (node (node (lf 1466531) (lf 130856045215854) (lf 1466531) (lf 1466531)) (node (lf 8560262138234951729288) (lf 1044939579771912254) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507192107185) (lf 139654889758846))) (node (node (node (lf 40134926016521) (lf 954876381304045598) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739125901) (lf 1062952875548573708) (lf 130303739125901) (lf 130303739125901)) (lf 2023575) (lf 3178761)) (node (node (lf 44531361898505) (lf 138553499058240) (lf 44531361898505) (lf 44531361898505)) (node (lf 106114751766697) (lf 801737501433020464) (lf 106114751766697) (lf 106114751766697)) (lf 7852564517) (lf 3342661)) (node (node (lf 84122774184073) (lf 116010423418930) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047669808) (lf 8560081975002093977638) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1941613) (lf 1144003925751349272)) (node (node (lf 11342766215) (lf 720652915320127496) (lf 11342766215) (lf 11342766215)) (node (lf 129756332376204) (lf 15973449838) (lf 129756332376204) (lf 129756332376204)) (lf 16443662515) (lf 8855211853688846254096)))) (node (node (node (node (lf 1597575) (lf 954849992621932568) (lf 1597575) (lf 1597575)) (node (lf 31339370061833) (lf 7231862342004387381256) (lf 31339370061833) (lf 31339370061833)) (lf 14027448521) (lf 2023543)) (node (node (lf 7379454317793297612932) (lf 8855364989270316662824) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040468623) (lf 12617629710) (lf 16040468623) (lf 16040468623)) (lf 2056347) (lf 3375385)) (node (node (lf 97317584773261) (lf 138554572963952) (lf 97317584773261) (lf 97317584773261)) (node (lf 16443220117) (lf 104466222415934) (lf 16443220117) (lf 16443220117)) (lf 15638257863) (lf 3309929)) (node (node (lf 105014166282391) (lf 1044951123167608870) (lf 105014166282391) (lf 105014166282391)) (node (lf 13490495621) (lf 1062952877561839658) (lf 13490495621) (lf 13490495621)) (lf 13503521126143666995278) (lf 123156846370860))) (node (node (node (lf 4630683653) (lf 9371810764144247308312) (lf 4630683653) (lf 4630683653)) (node (lf 8560081976655523119240) (lf 12617580552) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 132506252353681) (lf 16980599019)) (node (node (lf 3020038157) (lf 1135017068803457068) (lf 3020038157) (lf 3020038157)) (node (lf 1071961176328683662) (lf 747687708834709540) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 843843) (lf 3162407)) (node (node (lf 12013756563) (lf 950367282642059272) (lf 12013756563) (lf 12013756563)) (node (lf 21072691250) (lf 1099005863165591656) (lf 21072691250) (lf 21072691250)) (lf 16175145191) (lf 3342709)) (node (node (lf 123708011454609) (lf 14161510456) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729796874249) (lf 127555160834096) (lf 57729796874249) (lf 57729796874249)) (lf 62129856946225) (lf 116562058567758))) (node (node (node (lf 9597689991) (lf 954857689606094878) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 846766899294666764) (lf 26941055082509) (lf 26941055082509)) (lf 1777875) (lf 1148555360443678942)) (node (node (lf 10671497359) (lf 1135017070145634368) (lf 10671497359) (lf 10671497359)) (node (lf 11216124835161333628944) (lf 1044926383753330726) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 1990819) (lf 3391803)) (node (node (lf 10671546515) (lf 950350790772703252) (lf 10671546515) (lf 10671546515)) (node (lf 8523341855) (lf 1044925280483213348) (lf 8523341855) (lf 8523341855)) (lf 7315742763) (lf 116559172468752)) (node (node (lf 88255274378863047984037892) (lf 1071972722542493758) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1925323) (lf 1044942878306795588) (lf 1925323) (lf 1925323)) (lf 132507057856689) (lf 1134990678644949008))) (node (node (node (lf 79791760605869319544422404) (lf 138552693473310) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304812884133) (lf 127552744914956) (lf 130304812884133) (lf 130304812884133)) (lf 14564368585) (lf 3326217)) (node (node (lf 44533509398541) (lf 1144052856703139904) (lf 44533509398541) (lf 44533509398541)) (node (lf 132504104607917) (lf 936845490254381104) (lf 132504104607917) (lf 132504104607917)) (lf 15638241477) (lf 3359055)) (node (node (lf 720660063086346376) (lf 950357388916310052) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115557105825) (lf 1044926379994841126) (lf 106115557105825) (lf 106115557105825)) (lf 16175177963) (lf 864780749256523806)) (node (node (lf 26940786663461) (lf 846754804398145544) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028331806735) (lf 129756331606096) (lf 61028331806735) (lf 61028331806735)) (lf 204517015437412) (lf 7600923328666862616592))))) (node (node (node (node (node (lf 90119) (lf 9371810759746200797200) (lf 90119) (lf 90119)) (node (lf 26940786663433) (lf 765699906710355976) (lf 26940786663433) (lf 26940786663433)) (lf 8781650092566125297862) (lf 2007283)) (node (node (lf 110512261111943) (lf 1135039058096816158) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707709974640019669132) (lf 846766899428884494) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 15101272217) (lf 3211535)) (node (node (lf 88520417992845) (lf 138553499123784) (lf 88520417992845) (lf 88520417992845)) (node (lf 8855301943827363070096) (lf 103366039699506) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 16443547845) (lf 3424599)) (node (node (lf 10671579283) (lf 1044951123033391140) (lf 10671579283) (lf 10671579283)) (node (lf 106115489988768) (lf 1044938478783889446) (lf 106115489988768) (lf 106115489988768)) (lf 16175177957) (lf 1080971123556745246))) (node (node (node (lf 1597587) (lf 1008898685708599320) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 846773496096096264) (lf 92919941079177) (lf 92919941079177)) (lf 132506252353743) (lf 17114783987)) (node (node (lf 2885804043) (lf 7379562415175108132908) (lf 2885804043) (lf 2885804043)) (node (lf 16040583339) (lf 801728704534691860) (lf 16040583339) (lf 16040583339)) (lf 1826975) (lf 3359007)) (node (node (lf 114910844559497) (lf 139654889996414) (lf 114910844559497) (lf 114910844559497)) (node (lf 134152365310100) (lf 130854501482606) (lf 134152365310100) (lf 134152365310100)) (lf 16577781927) (lf 3309933)) (node (node (lf 8191210140627843072142) (lf 14161362986) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302198343) (lf 855780690384846896) (lf 5302198343) (lf 5302198343)) (lf 16175194343) (lf 900825489529700416))) (node (node (node (lf 13221568645) (lf 1144030863786229784) (lf 13221568645) (lf 13221568645)) (node (lf 11611234443) (lf 747685508469276684) (lf 11611234443) (lf 11611234443)) (lf 1728659) (lf 139104664527037)) (node (node (lf 774698310208405636) (lf 1080980470345105452) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605713) (lf 103365100175396) (lf 35737416605713) (lf 35737416605713)) (lf 1990885) (lf 3162411)) (node (node (lf 10268876933) (lf 116011094343692) (lf 10268876933) (lf 10268876933)) (node (lf 16980091053) (lf 846768000416923684) (lf 16980091053) (lf 16980091053)) (lf 16175145189) (lf 3416479)) (node (node (lf 1008911880453030032) (lf 1728568) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 128106595147913) (lf 12617924658) (lf 128106595147913) (lf 128106595147913)) (lf 62129722695729) (lf 139652205404286))) (node (node (node (lf 11208417415) (lf 7600923336363444011038) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292645) (lf 846770197829599244) (lf 97318390292645) (lf 97318390292645)) (lf 1728711) (lf 3162371)) (node (node (lf 10671480967) (lf 1135020368680566848) (lf 10671480967) (lf 10671480967)) (node (lf 16174686381) (lf 93469226237994) (lf 16174686381) (lf 16174686381)) (lf 7852597349) (lf 3522881)) (node (node (lf 48932092846089) (lf 950367283447365652) (lf 48932092846089) (lf 48932092846089)) (node (lf 139650863194270) (lf 1044938478649671716) (lf 139650863194270) (lf 139650863194270)) (lf 15906726059) (lf 1144021517400522768)) (node (node (lf 11342749829) (lf 1099005866588143720) (lf 11342749829) (lf 11342749829)) (node (lf 13624713357) (lf 1071971073140834384) (lf 13624713357) (lf 13624713357)) (lf 8892402629997261095088) (lf 1134993977179881488)))) (node (node (node (node (lf 1138821) (lf 123159530569744) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 103364831543304) (lf 57727112241161) (lf 57727112241161)) (lf 8781650092016033906830) (lf 16980549861)) (node (node (lf 92919001391241) (lf 1008900885805629480) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879669903) (lf 103363622928398) (lf 11879669903) (lf 11879669903)) (lf 2056415) (lf 3375377)) (node (node (lf 114908697059465) (lf 1080980472626806862) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685041829) (lf 11946688562) (lf 12685041829) (lf 12685041829)) (lf 7449944167) (lf 3514795)) (node (node (lf 19059081228) (lf 14161313828) (lf 19059081228) (lf 19059081228)) (node (lf 1663171) (lf 130853024677926) (lf 1663171) (lf 1663171)) (lf 16175177901) (lf 878307491728326696))) (node (node (node (lf 1409359877) (lf 8855211858086892765208) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 9127264264) (lf 128104447402121) (lf 128104447402121)) (lf 16174948553) (lf 16510779624)) (node (node (lf 13624254603) (lf 8855301941074556616748) (lf 13624254603) (lf 13624254603)) (node (lf 16040386703) (lf 1044923084413141012) (lf 16040386703) (lf 16040386703)) (lf 123709958062240) (lf 3490079)) (node (node (lf 7674638247921714299016) (lf 116009215262728) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4228325415) (lf 1098982773421408318) (lf 4228325415) (lf 4228325415)) (lf 62129453998121) (lf 3285391)) (node (node (lf 123705863954585) (lf 116011094655026) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503843527) (lf 936852088397889584) (lf 15503843527) (lf 15503843527)) (lf 17114718439) (lf 116561320345664))) (node (node (node (lf 11074183301) (lf 1135039057694162968) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 87970325921804) (lf 1417261) (lf 1417261)) (lf 1098997070630109332) (lf 1139548161054703804)) (node (node (lf 9961593089371192508422) (lf 1144037462198173740) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62126769446953) (lf 11007164452) (lf 62126769446953) (lf 62126769446953)) (lf 1990887) (lf 3326251)) (node (node (lf 954846693886673028) (lf 950350790370050062) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362592287) (lf 7010528450110397169700) (lf 4362592287) (lf 4362592287)) (lf 16175145161) (lf 3473791)) (node (node (lf 1351843) (lf 122609506680912) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769540) (lf 130854501072952) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13577312604388730732592) (lf 139653010710654))) (node (node (node (lf 22541666164743) (lf 9371810767442782191646) (lf 22541666164743) (lf 22541666164743)) (node (lf 95119232770189) (lf 882808890453426188) (lf 95119232770189) (lf 95119232770189)) (lf 1826967) (lf 3285391)) (node (node (lf 26939175854093) (lf 138552693751872) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953460881) (lf 1062942981286101034) (lf 12953460881) (lf 12953460881)) (lf 7315693637) (lf 3227973)) (node (node (lf 10330573028832560988168) (lf 14161182740) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047669808) (lf 114360215797796) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16846250155) (lf 123156242300952)) (node (node (lf 8412490009117514285188) (lf 1099009165123027054) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906414733) (lf 15570796648) (lf 15906414733) (lf 15906414733)) (lf 1990771) (lf 7084324422609508073488)))) (node (node (node (node (lf 1138823) (lf 1135039057157292048) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 1098966279136378888) (lf 31338833158153) (lf 31338833158153)) (lf 62127843434513) (lf 2007269)) (node (node (lf 6198790635083801870468) (lf 1008911880922071080) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040468647) (lf 1044938477173276686) (lf 16040468647) (lf 16040468647)) (lf 1728667) (lf 3227925)) (node (node (lf 88520417976457) (lf 131956429455472) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443138213) (lf 127554087092280) (lf 16443138213) (lf 16443138213)) (lf 6912794663) (lf 3178857)) (node (node (lf 157234323775502) (lf 950363986120392742) (lf 157234323775502) (lf 157234323775502)) (node (lf 1459221259480481796) (lf 882808892466692138) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 9298240007368016167084) (lf 927836092177694764))) (node (node (node (lf 2483134469) (lf 7600923333064909127704) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289417) (lf 1044938476770623496) (lf 128104984289417) (lf 128104984289417)) (lf 16174948497) (lf 16376463576)) (node (node (lf 13624500363) (lf 954873083708637228) (lf 13624500363) (lf 13624500363)) (node (lf 1071953479747289230) (lf 936852086518841364) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 876645) (lf 3227941)) (node (node (lf 1234013787166769171) (lf 116007603994632) (lf 1234013787166769171) (lf 1234013787166769171)) (node (lf 3825541145) (lf 1062963872007028816) (lf 3825541145) (lf 3825541145)) (lf 13282128667113555558440) (lf 3482023)) (node (node (lf 106113677861009) (lf 1071972721737187378) (lf 106113677861009) (lf 106113677861009)) (node (lf 57729796874309) (lf 12617908272) (lf 57729796874309) (lf 57729796874309)) (lf 1974385) (lf 138551351337024))) (node (node (node (lf 2617319431) (lf 7084324430306089467934) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 1062937482385784844) (lf 24741897609229) (lf 24741897609229)) (lf 581655) (lf 210015244632126)) (node (node (lf 87420906365063) (lf 954873085050814528) (lf 87420906365063) (lf 87420906365063)) (node (lf 11216124835161333661736) (lf 91270202982438) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1925315) (lf 3244337)) (node (node (lf 10268893331) (lf 1071972719321268238) (lf 10268893331) (lf 10268893331)) (node (lf 516127) (lf 8560081973902582349860) (lf 516127) (lf 516127)) (lf 8855486620552901755048) (lf 774708755769425936)) (node (node (lf 1351717) (lf 134154580099188) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769480) (lf 1071961177536184382) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507192074449) (lf 6346364587667236257808))) (node (node (node (lf 40134926082057) (lf 1135020366398865438) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390243469) (lf 1071960074803331084) (lf 97318390243469) (lf 97318390243469)) (lf 9076798002143725928598) (lf 3211529)) (node (node (lf 44533509398543) (lf 1144037463540351040) (lf 44533509398543) (lf 44533509398543)) (node (lf 97318390276241) (lf 96767761121328) (lf 97318390276241) (lf 97318390276241)) (lf 6778560549) (lf 3424585)) (node (node (lf 88520954929289) (lf 14161510560) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691421873) (lf 96768163708966) (lf 106115691421873) (lf 106115691421873)) (lf 13429734148749317144620) (lf 1144021517937393688)) (node (node (lf 15503532199) (lf 846753704886501384) (lf 15503532199) (lf 15503532199)) (node (lf 129755929673868) (lf 16376103028) (lf 129755929673868) (lf 129755929673868)) (lf 16846315699) (lf 1135001673761390608)))) (node (node (node (node (lf 1204363) (lf 1008893188150378520) (lf 1204363) (lf 1204363)) (node (lf 57728186064937) (lf 90169080578056) (lf 57728186064937) (lf 57728186064937)) (lf 15101206735) (lf 1040503)) (node (node (lf 7379454317793767399558) (lf 123159530766376) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819194023) (lf 738678309751390228) (lf 12819194023) (lf 12819194023)) (lf 1126021966727823514) (lf 3424537)) (node (node (lf 114909770817677) (lf 1144046260975550576) (lf 114909770817677) (lf 114909770817677)) (node (lf 16443023509) (lf 107764757299268) (lf 16443023509) (lf 16443023509)) (lf 15638257831) (lf 3342697)) (node (node (lf 105014166282383) (lf 1062965521677123622) (lf 105014166282383) (lf 105014166282383)) (node (lf 15369674949) (lf 1071960076816597034) (lf 15369674949) (lf 15369674949)) (lf 13503584176538450182222) (lf 123158389948460))) (node (node (node (lf 4630814725) (lf 1135020365996212248) (lf 4630814725) (lf 4630814725)) (node (lf 1044931881915957384) (lf 114358336749576) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 8855446076609906933904) (lf 17114816755)) (node (node (lf 9887652990688889487364) (lf 9371846803936382615596) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450033) (lf 765702107344224292) (lf 1450033) (lf 1450033)) (lf 876611) (lf 3211559)) (node (node (lf 1220629) (lf 1044951121154342920) (lf 1220629) (lf 1220629)) (node (lf 21072691242) (lf 15570567272) (lf 21072691242) (lf 21072691242)) (lf 132506789404841) (lf 3252619)) (node (node (lf 864779649745617040) (lf 116011630624824) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 99135754527527676485877828) (lf 129754184122416) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129856913489) (lf 15034122403))) (node (node (node (lf 10134560903) (lf 1008900885134540830) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416805) (lf 7010501415318493364236) (lf 59926672416805) (lf 59926672416805)) (lf 1827033) (lf 1148555360443547838)) (node (node (lf 113810124972175) (lf 9371846814931498893376) (lf 113810124972175) (lf 113810124972175)) (node (lf 91882494649641645356941328) (lf 1098969579281874982) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1597603) (lf 3350935)) (node (node (lf 10671546503) (lf 950357387842568212) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 11006312484) (lf 12953575583) (lf 12953575583)) (lf 7449960491) (lf 116561319952400)) (node (node (lf 10773348921001831055364) (lf 14966833214) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663115) (lf 1071964476071067716) (lf 1663115) (lf 1663115)) (lf 132507057660081) (lf 9371630615761105649680))) (node (node (node (lf 79791760605869320014209030) (lf 1144030864188882974) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130303739076749) (lf 738678309348737038) (lf 130303739076749) (lf 130303739076749)) (lf 1777877) (lf 3178765)) (node (node (lf 44533509398537) (lf 1135020369217437768) (lf 44533509398537) (lf 44533509398537)) (node (lf 132503030833297) (lf 1044931881311469616) (lf 132503030833297) (lf 132503030833297)) (lf 15638241445) (lf 3457359)) (node (node (lf 972865490711134356) (lf 116009483042852) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 869299194305052832) (lf 11140530214) (lf 869299194305052832) (lf 869299194305052832)) (lf 132507057873069) (lf 878307491057238046)) (node (node (lf 31338833174565) (lf 720657313366704136) (lf 31338833174565) (lf 31338833174565)) (node (lf 1504262754050629702) (lf 130855843250256) (lf 1504262754050629702) (lf 1504262754050629702)) (lf 204517015437412) (lf 954868683783012368))))) (node (node (node (node (node (lf 155655) (lf 1135017066924408848) (lf 155655) (lf 155655)) (node (lf 57727649128487) (lf 792721504474628104) (lf 57727649128487) (lf 57727649128487)) (lf 8191291231262545068174) (lf 139104664576213)) (node (node (lf 84122371432581) (lf 1144052854421438494) (lf 84122371432581) (lf 84122371432581)) (node (lf 8707709976289488437388) (lf 846767998940528654) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1777865) (lf 3244303)) (node (node (lf 97316511015053) (lf 1144037464077221960) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 936846589766008882) (lf 1466419) (lf 1466419)) (lf 16443547813) (lf 3473751)) (node (node (lf 10671579275) (lf 1062965521542905892) (lf 10671579275) (lf 10671579275)) (node (lf 565315) (lf 1071960076548161574) (lf 565315) (lf 565315)) (lf 132507057823917) (lf 138549405138974))) (node (node (node (lf 7158066364012550996100) (lf 7084324427007554584600) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 7010555456314998652936) (lf 128104447402149) (lf 128104447402149)) (lf 123709085573265) (lf 17114783975)) (node (node (lf 9597722763) (lf 7600923344060025405484) (lf 9597722763) (lf 9597722763)) (node (lf 16040419471) (lf 87970862792724) (lf 16040419471) (lf 16040419471)) (lf 123709622460577) (lf 3408159)) (node (node (lf 114910844690577) (lf 1144052859924365424) (lf 114910844690577) (lf 114910844690577)) (node (lf 134153036398740) (lf 134153036365940) (lf 134153036398740) (lf 134153036398740)) (lf 15503777959) (lf 3342701)) (node (node (lf 8191210140077751713934) (lf 116011094638640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893181639) (lf 1044931877552980016) (lf 13893181639) (lf 13893181639)) (lf 17114734831) (lf 900827140743299136))) (node (node (node (lf 10000375941) (lf 1080987066072694808) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 765699906978791436) (lf 15772000427) (lf 15772000427)) (lf 134704738771141) (lf 139105000128748)) (node (node (lf 1171471) (lf 138552693588012) (lf 1171471) (lf 1171471)) (node (lf 62126769446957) (lf 1062939682751217700) (lf 62126769446957) (lf 62126769446957)) (lf 1876163) (lf 3195179)) (node (node (lf 117108257235077) (lf 14161117196) (lf 117108257235077) (lf 117108257235077)) (node (lf 138551351550124) (lf 8560036937906308562980) (lf 138551351550124) (lf 138551351550124)) (lf 15638241481) (lf 3359103)) (node (node (lf 303139) (lf 116011228954686) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 107764756545592) (lf 128107132035269) (lf 128107132035269)) (lf 62129722499121) (lf 131956429316208))) (node (node (node (lf 13356032135) (lf 954868684722536478) (lf 13356032135) (lf 13356032135)) (node (lf 97318390292621) (lf 7010528436916257636364) (lf 97318390292621) (lf 97318390292621)) (lf 2023635) (lf 3187075)) (node (node (lf 13892837519) (lf 9371873836529263165504) (lf 13892837519) (lf 13892837519)) (node (lf 12953460905) (lf 103365502828586) (lf 12953460905) (lf 12953460905)) (lf 7047258181) (lf 3547567)) (node (node (lf 10330428896601853558792) (lf 1044951121959649300) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581121) (lf 1062952877159186468) (lf 1581121) (lf 1581121)) (lf 16846282987) (lf 878307490654584856)) (node (node (lf 15369314469) (lf 15570985064) (lf 15369314469) (lf 15369314469)) (node (lf 15906513093) (lf 13960183888) (lf 15906513093) (lf 15906513093)) (lf 1085498367919390896) (lf 7084306408210998558736)))) (node (node (node (node (lf 1204357) (lf 138552693358608) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 855771899257929736) (lf 31339370061861) (lf 31339370061861)) (lf 1712209) (lf 16980549845)) (node (node (lf 110511187435657) (lf 9371720700947792756776) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040468651) (lf 855787292823371790) (lf 16040468651) (lf 16040468651)) (lf 1826971) (lf 3408145)) (node (node (lf 97317584773263) (lf 1144030867410108494) (lf 97317584773263) (lf 97317584773263)) (node (lf 12685041813) (lf 12617777208) (lf 12685041813) (lf 12685041813)) (lf 7047274535) (lf 3195235)) (node (node (lf 1302559) (lf 950357389050527782) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 846773498377797674) (lf 1613893) (lf 1613893)) (lf 16980484325) (lf 123158389915688))) (node (node (node (lf 2483101701) (lf 1135001674298261528) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 855787292420718600) (lf 97318121808009) (lf 97318121808009)) (lf 14027399313) (lf 16510779608)) (node (node (lf 10403045515) (lf 1135012670756880428) (lf 10403045515) (lf 10403045515)) (node (lf 16040583311) (lf 846766899831537684) (lf 16040583311) (lf 16040583311)) (lf 123709957996704) (lf 3522847)) (node (node (lf 7674638256168252850316) (lf 950349690455752712) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11437512784544570589206) (lf 12751994942) (lf 11437512784544570589206) (lf 11437512784544570589206)) (lf 13282160193960349040712) (lf 3342703)) (node (node (lf 106113677910161) (lf 950363986925699122) (lf 106113677910161) (lf 106113677910161)) (node (lf 13893165191) (lf 1044938479454978096) (lf 13893165191) (lf 13893165191)) (lf 16040911055) (lf 123158188548160))) (node (node (node (lf 13221798021) (lf 1144052854018785304) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 103364831576076) (lf 26941055131685) (lf 26941055131685)) (lf 974937) (lf 139104597409980)) (node (node (lf 9961593097067841052678) (lf 1135039059036340268) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 62125695639569) (lf 765703206855852070) (lf 62125695639569) (lf 62125695639569)) (lf 1892547) (lf 3391789)) (node (node (lf 2080579607) (lf 950357387439915022) (lf 2080579607) (lf 2080579607)) (node (lf 8523358271) (lf 792723698129174564) (lf 8523358271) (lf 8523358271)) (lf 16175145129) (lf 3506559)) (node (node (lf 1368227) (lf 127557510332520) (lf 1368227) (lf 1368227)) (node (lf 7969930299079227113608) (lf 1540152) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507192107241) (lf 138554572824688))) (node (node (node (lf 22541666230281) (lf 954873082769113118) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125925) (lf 936852085981970444) (lf 130303739125925) (lf 130303739125925)) (lf 2023623) (lf 3293443)) (node (node (lf 44531361898509) (lf 1144030866470584384) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174817457) (lf 1098971778305130538) (lf 16174817457) (lf 16174817457)) (lf 7315693605) (lf 3260741)) (node (node (lf 10330573028832560971784) (lf 116009483894820) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 175926223028280) (lf 792724797640802342) (lf 175926223028280) (lf 175926223028280)) (lf 15772246187) (lf 123158389784600)) (node (node (lf 1368103) (lf 15973638254) (lf 1368103) (lf 1368103)) (node (lf 129756332376260) (lf 1071986466303623276) (lf 129756332376260) (lf 129756332376260)) (lf 7852679219) (lf 7379472327789397770256)))) (node (node (node (node (lf 1204359) (lf 9372026932528314974224) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 10738532360) (lf 57728185999397) (lf 57728185999397)) (lf 62127843385361) (lf 2007253)) (node (node (lf 7379382255801213173892) (lf 8855301938875533361192) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819243151) (lf 1062952875682791438) (lf 12819243151) (lf 12819243151)) (lf 2056395) (lf 3277077)) (node (node (lf 97316510998665) (lf 16913268948) (lf 97316510998665) (lf 97316510998665)) (node (lf 12684927125) (lf 134151156957240) (lf 12684927125) (lf 12684927125)) (lf 16040927463) (lf 3211625)) (node (node (lf 105014166282395) (lf 950367284655325222) (lf 105014166282395) (lf 105014166282395)) (node (lf 14295834821) (lf 936852087995236394) (lf 14295834821) (lf 14295834821)) (lf 1957999) (lf 116559776604204))) (node (node (node (lf 4630618117) (lf 8855301930079440338968) (lf 4630618117) (lf 4630618117)) (node (lf 792726454291169416) (lf 1062952875280138248) (lf 792726454291169416) (lf 792726454291169416)) (lf 123709085524113) (lf 17114833147)) (node (node (lf 7453250302387237781643) (lf 1008916279237083180) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176731369614) (lf 1044938477575929876) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 876647) (lf 3309861)) (node (node (lf 10403094675) (lf 116011094310920) (lf 10403094675) (lf 10403094675)) (node (lf 35737953443865) (lf 13959954512) (lf 35737953443865) (lf 35737953443865)) (lf 13282160193960348811304) (lf 3195253)) (node (node (lf 123705863905425) (lf 1098994319501459506) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535120437257) (lf 104465416306736) (lf 44535120437257) (lf 44535120437257)) (lf 62129856946281) (lf 138551552901184))) (node (node (node (lf 2617368583) (lf 7379472335485979164702) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964965) (lf 1098966279404814348) (lf 59926403964965) (lf 59926403964965)) (lf 974871) (lf 1720444884563640382)) (node (node (lf 9731956871) (lf 1008916280579260480) (lf 9731956871) (lf 9731956871)) (node (lf 11216124826914660876304) (lf 103365234393126) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1925283) (lf 3309873)) (node (node (lf 10671562903) (lf 14161133582) (lf 10671562903) (lf 10671562903)) (node (lf 1040447) (lf 96768029491236) (lf 1040447) (lf 1040447)) (lf 1925227) (lf 864780748316999696)) (node (node (lf 55528357437477) (lf 1728700) (lf 55528357437477) (lf 55528357437477)) (node (lf 8560262142083443753096) (lf 12752224318) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507192074417) (lf 954846693550129168))) (node (node (node (lf 79790579942186610048679940) (lf 123159530684446) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304007577765) (lf 12617613324) (lf 130304007577765) (lf 130304007577765)) (lf 5973286937) (lf 3227913)) (node (node (lf 26939175837705) (lf 1135039060378517568) (lf 26939175837705) (lf 26939175837705)) (node (lf 132503030833321) (lf 103365905481776) (lf 132503030833321) (lf 132503030833321)) (lf 15906709733) (lf 3457353)) (node (node (lf 88520954912905) (lf 14966816928) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691421857) (lf 846774597621006374) (lf 106115691421857) (lf 106115691421857)) (lf 1639370194860933164) (lf 774708756708950046)) (node (node (lf 1035920284480454790) (lf 7231754255613330292744) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 129756332327052) (lf 130854635290686) (lf 129756332327052) (lf 129756332327052)) (lf 9224480056519836713138) (lf 9371720687753653223440)))) (node (node (node (node (lf 1335435) (lf 1134993977716752408) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 846767998537875464) (lf 57727649128457) (lf 57727649128457)) (lf 16174948559) (lf 2023667)) (node (node (lf 7379454317793767399556) (lf 1080987067146436648) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11476983951) (lf 747685509006147604) (lf 11476983951) (lf 11476983951)) (lf 1843423) (lf 3473689)) (node (node (lf 114910844559501) (lf 139654889898110) (lf 114910844559501) (lf 114910844559501)) (node (lf 103366039732372) (lf 114361827065936) (lf 103366039732372) (lf 103366039732372)) (lf 16577847527) (lf 3178861)) (node (node (lf 8191075032088930599054) (lf 1071972720931880998) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14295801989) (lf 12617859114) (lf 14295801989) (lf 14295801989)) (lf 140203907735787) (lf 1080958479508570156))) (node (node (node (lf 9463472261) (lf 123159530635288) (lf 9463472261) (lf 9463472261)) (node (lf 1044931881915941000) (lf 846754804666581004) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1745107) (lf 17114816747)) (node (node (lf 9731940491) (lf 8855364991469339918380) (lf 9731940491) (lf 9731940491)) (node (lf 35737416605737) (lf 792723705108496420) (lf 35737416605737) (lf 35737416605737)) (lf 106994141370981130044981282) (lf 3227943)) (node (node (lf 1243006692703223812) (lf 1062965519663857672) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953559213) (lf 15839002732) (lf 12953559213) (lf 12953559213)) (lf 15638257865) (lf 3449251)) (node (node (lf 1008894837821472912) (lf 127557509644344) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99135164195684672269221896) (lf 130853695766576) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129856913457) (lf 15034122435))) (node (node (node (lf 11208302727) (lf 8855211861385427648542) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 7231862344203410636812) (lf 59926672416781) (lf 59926672416781)) (lf 1777863) (lf 1148555359906676926)) (node (node (lf 13892722831) (lf 954876383585747008) (lf 13892722831) (lf 13892722831)) (node (lf 11879686313) (lf 11141382182) (lf 11879686313) (lf 11879686313)) (lf 8929278100447367282850) (lf 3375425)) (node (node (lf 711652314142883974) (lf 116008409301012) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 17114341567) (lf 855787294299766820) (lf 17114341567) (lf 17114341567)) (lf 16040960235) (lf 123158389719056)) (node (node (lf 10773348923200854310916) (lf 1044951125180874820) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893197963) (lf 13154877508) (lf 13893197963) (lf 13893197963)) (lf 132506789224625) (lf 6346391609265000529936))) (node (node (node (lf 79791760605869320014209028) (lf 1080987066475347998) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 6936768500368374268044) (lf 765699907113009166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14564368537) (lf 3195149)) (node (node (lf 10035389090457605750796) (lf 1080980472224153672) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751733905) (lf 1062946279820984368) (lf 106114751733905) (lf 106114751733905)) (lf 16443613413) (lf 3539279)) (node (node (lf 972861642219094152) (lf 116011094540324) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115624304816) (lf 855787294433984550) (lf 106115624304816) (lf 106115624304816)) (lf 16980484331) (lf 116559172583454)) (node (node (lf 22542605918217) (lf 7674512142180183867400) (lf 22542605918217) (lf 22542605918217)) (node (lf 1504246261309030414) (lf 129757942218856) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 24965455972) (lf 1008911879311458320))))))
set_option maxRecDepth 524288 in
private def p20793 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7bc60482bd19b907be42e834f06ca187460481530d4e1aa435687450e7e1c3436d86d90e9e0cf41978659048207bc2cb82b28dc333bc67088c28d431b841b543bf8d420efc37386f88af301d43f744ad8af2137a0b6c49f095901ce4558483182e33ec455849f090601cc31b86210cb61844323862b09ee3132039c821114a01cc458882708ee0cd40a8816d0e8e1a6a67dc8ab191b120c65f45a38c6e128c31085a280e701cc612c6210c22289e245862e80e73234456848b104222ac24f8c25036e1fb418282cf182e229403988b119de21541ac849f184a122c1b28a2702ee113445447478e921d1c329c3570c3a194a67cc54d19ef18443164cf58b12193a646c48b0f221e4c3088c5198a218bc316861f191933ce23f8ce099e303040134cef894a12140d684ac8877127c25684a9087606f2398c3510e6132fe24f88508e6332fc1b646e18d461b822e5c7310b9533b623e844c99d70cc4166837299d307341904ce78c66146c23a4ce58c4218ba37dc7f3180a22c41a48c828cdf0c8437d832280130024385866e99c70cc41b94ce18c32325266fc4f709bd1fce1ad8c048df701340f6468f8d461a3a34fc6f70d3d11463a486fa85970b3416587f282df00fc062416782de11440b3416b82d63324371444d887e1132224c43f08911aee21f86ba9917118c6454c518c4614ec315416d82d605b409e80751152229421f861918a11136307844c99a3055c25281a9033e06040be80d10282336a64ac43f19a1304e1a6814f06de321c64a414b86b2304a0a1c14b0286009a609cc13032533766438372990b32141b84cdb810e02040134cd98e8a1b6a3a6c5ab0c4b189431384de8dcb1b9c37247358e9a1bf639a86fc99af162421a83f299ab01c40b64cd386820e12668c1490899332e28e8554911f01c451e488d94be009a445c6390c91214621884a89043222c4478ccb104222340d98851199f0d6c64fcc9f180932362a28c8d09bd332e613888c998b01c40b44c8d8af218ec32346af8dce1aba444c433095520864448c8d10420ccc6654c8d911a3234444888b111e06b46628850999b0ccc64b4ccb9116223c64b8888991b222458c8c8d06662082646cc8d1651332639f869c998f188c30f84de998b302464fc183193d325e1a98c9719413216642874686db1b7c1b64cc389460d840d0849b0cb9330631f863d09bd32fe3a486a5181132f621f844c88930e5c2244cbb88420f641f84cb989ee165264ec43f0891222e64e8621111618ba65bc15102d5222e23e888a813f128c1b185a70cc1027604e800b013d32d635287490dbe0dc2338c51709ee19c2659c52b0c6532c62d585ad09bd32be302861509bd168e2d3865a8b3f188425186010c1a18dc32d859f0b46137a656c48b02f932ae30d86329937127c64d4ca9830e03440cf4ca7890e15343194ca58e921d1a651c5890c95328630e83530ca5327e30e835b0ca5327630b888a993711f42564c998ca6325e3a387490dbe0dba64ac34d0325324e28b865a992310fc309856909bd323e300860d09bd1a8e3a286a2991b0d1c646814911153236245817d191711cc31743478c220d1a644c35118120dbc643c6a5190b1d2436f4c838946188432e4c33893e30ca640c62118ff185c63ec47d0c5d31ee0c381a083b700f40ed46bb872e112a293c0790d761d0433945258a4e149423a4067839e149c0334c79820e031263bc565015609cc125472785a61c9c3594c7581661272639c55d18e302941214c6f890e154c3184395870e0e52636cc3d0d611bc638586f098d71afc3584c6987520f52633c26704950e4e1c383928e7713e42aa46718b9e1552033c06703ed18d6338873a8c5b18b423086348e331cf438c4c658abe165233fc7430cfd318e364866b18611996332800898c303b41694c5f8d761d0462ec6d105a519a6334800898b7140c2ca4c598a1a315e2df853098ab310c16d4c53870e13c41ca4c5188f611321f1c3e30939313e24b83f2989b145c2aa4c4b870e19b41ca47398dde1cb439c4c498e4e1c82623c5ef0cdb1bbc33687390bf9199e2ad81cb0ccd1b1636287410dd11c9e3a186d28ccf028c2ba871f0cce1b1412147138ce21c9a35fc7410d7519ae33586be8ac712fc33887128ac315842b1849c988b0b54621c6bb0e821b42620c6bd0d8f1d0c363467d987a19f261fc389009e14241d04c3d8e821b1261dc05103ed0f761ee83f28d031c2c34046ed8e7a1bb261cc1cd009e14240f64c378e461ad639e86b48adf13bc01c81de816b15bc05a824a8e2319ac38884be986b15d436287410e3d30ce23c84aa9863072c02b81f0985f1a34616c7490d4930ae22c86a90e7e1c12614c0550a1e07c237bc7350ded309e24f8c25890612b2611c49f083a0f642034c1989423062610c0ab04ce031260fc5690b65303660681a707af061c01343d187ae117c1e845698ad2159c24e4539891205fa29bc539096614da1efc3df08193076311861f0c76137a60dc4a1074e0f6420d840698330e9c2054c17893e10ac2544c1589160602609c65303071ab4386874e82f7060c231817a982302cc1254c0f8a1a15742cd4c0d82b606140d34c0b8afe163c26f4c0986a23012603c5bd0b722fa2602c1530325297e05480ad0939286e0e381da93ef286c01a802f13ed286e52f802b1435) (ReplayFast.packedGroup 6 0x9a6a7ccc10e9b19743a6865e9a9b1c2435c4d3f835e34fa6a5c49707dd3526231847107a51a161c986eb0d0903661d780d9080d15460488550834306140ad81a09a8f1bfc1c94d458cf21c6a6a1c1850939314e0ae8c529a83036c0d14d3f86ba036c0d24cc382da11842318cc29a7b0d8432e4459874a11622a8c55108720f4269bcd371a7e34f45c74d3f849e096c5324d3d84aa29a269bcb511a6e2d2a69dc24f04ba2e6a69cc257176134de1288a5a9a6b162c140416980e205a228dc51b0a3211d22d7c5af081134a627c8d2896670ee459946c78d8e1b4a699c7130ae9027e310809e9a6316241f7457980de15e2697c0e71835216e1ce860d918620a446381b310b6053c3cb87990c1a348c4644d2d801a025a306c4830c1934ae02480c49a5313dc3274d27880610f263dcc7b0a69316e2b28c5a884b10942d485e89a07340c2004cf58682184467a46db80be1b6a692c5db0c59195e1c6849c8b4f169c33041838306195a691c61d0295183631b86210df2196c1bb8ce50c66192c30686010a2e22aa45bc5490c5922c628b8cc0915f19743308ce50c6618fc31e854b8a2e13e426f45438a86152c26f48ad89fe22ae2af84de914f0b9c1bf48a583da215628e800b03ed1fb61088ba88dff1bcc35c44558cb619742cb834908aa10021cec39d116d1bee242816c88ab1bfc3578194832311540c8439d91560e742428cbf115a22ac457839d090a12a40d68855036e1fb4197841d114a229c06483a511560e7424284a9081e22c420086ff0d5e1bea690c1530321347e05380c49a3b0e9c2024d1b9816346625686469a2f162421a85ea9a2b11cc0be4d1389320fca688c54f19ed343e28283a09a1b03240ca4cf98a9e18ca072c3a10a020fca070c0e101ca009a0f7c1ef19f107ce0f980689163165c2cc88b11a1718dc684c6210cb534162a484de99f3122c0bf4ca988e606023a7c1570301115622a83fe8e6b079401345ad86aa30122d5c5ad0b56323a1cec39d116d1c0e1ac80748ca3054430e87030e9e19421fec3fd0e6a19420b4c14f019205a46648ca89153153c31643c1874a03246548347078122263078c9c8f27125c1fa4791808a025a1cec8af19f2222425387910f2622a43078c9d07ce0e7432384ad0c463412683c0c90321341630b862e9a071bf43554d01895a1272237c46f0c6533fe02380c48def0f6c26f445988b21bdc1e04cfd8ab2138c2998cfb8aea1c2c38b4cf991a22222670c041012d337601f83f099531aa40c8488991120712649c015012d3246256864899070e941ff4c7b897e1c5a63bc4ff0c6131ce27f859498e3120c3f74c6781be1022629c15b004d312e1b186f8987714ac3184c298dae0b4a60bc56b0495303631b865a9113222460646fb8df61fcc31b88b0982311f409e86171979303645588d1890612a2466c47d095122de454847d02da22aa444c4331155214623e861719391d1603084748e870e7464e47418c2e112239fc60319211cf62788c4a8e6f073c61d472f894a3032396c2590ccd0b2e15f82ca83b713d40ed472983a2319a390c1c918e11c7627683948e1b0834614456f838e15ba0f8c1c903e1090e0e5824287230e1c1c841df838e077a0eec1c703b907660e381d88e071c3438146958e7a1a5233bc73d0ced12fe3a184be8cd31d0c334470f8e861cda375c7430dd51a4e3a186928d671d0c359470b8e861c82382c73f0e0904d63a281348d9f1d1436746dd8dba1cba384c6dd0e391bce36e86f28d131c2c34446798e1619e234bc72d0d2d19963a086648e0f1d0439446838e821a0a25fc70f097d116638384588e0b1c1422c47038e121162348c70308b104d63488134889311ec224482782ae0682356c4a30d591fbe24f88888f43129463d47498076314a3a3c1cb18e50f7e25083de87430e241d045f7888617da398c1d1182107b60e681ec83ef073c0fb44af893e12ba254c49f0951112e21f844a880f128420344b1893e12c21d8c38b0761092e0e8824a88131284204440589421012205c4a108151036250840c8cc7128c331465b8946196a32fc4a30cbd0c2e0e9830a834b12940d2419f894a067a0d0c4a50341068e25281a28cbb128c32e46618946198221dc48108751be631b8c828deb074463b40b583a202d2373c52b0c59069e25281a68dc30f641f946db807e025236cc12301391ab63138c928d4b11f430b8c948d3b336435344ab894a32a221dc49f085612aa197c487182d07be239863281ab13f42aa40d181a203540134073887601ca03ac14f032501ce0f786371906128c310865b053201cc410832f00ea0b345da407580ea07bc3cf87a10c6e160e25186210cb616ac2d68c8f0c5d07be21d882100e60cc40398583104201d464b88d11062233416681ef06960daa0f7c16d0dbe1b8c3a4873f0d4a1a74604886303621fdc03781ef02cd160e0398821066201cc03a88210b06234446682cd19de1cc44314583992e01ca256c63b0c72137a226c42107dd07be09e81ee80eb01d421dc47d0906230a1a3c73f0de901d62d18074865f0d1c31742b38b0612b203accf900e907be22688c880eb07bc1598073104201d421d84a510a101d61a78331116e20ac03a88c3089a04f40b3869d0e7e1b8c1b741ef80e6208419881ef056732fc46641ef80e61b8465f834f10ba)) (q (ReplayFast.packedGroup 6 0x4fc34b83948e7b17bc39e4e8783fe08445ba4e8594760ee45ef4c038b7e17146014e83839a073c11b4bf98cf60e4a057c48b030205f402d8041015d2ee65fc8bbb0b7a2ee25fcc5c10b7e2fe2740c053005603ac03c4e7f89c6143c1dd85c30a6539c62738e7b0e1935e66bc8e70992b11fc64a456d8ada092a5adc0a101792d3e5a78b5b040e2d0a6bcce7f1af2096c5394e7f84c209745344e7196ce39c46bc4e1b85ca37b42f14451868a38320c8c451185a064206ec0dd1c3539f62d48e5c9cf71af4375839299a30ee41c9474391ae105c478461386a2054c0c944ab99a2061425545478a8e14fc66041f38c2611f43a14085810a07ca70dc1b11c3501fe081807e9cf317a41f385e288a7114c32c4e778c1e11221e9c55307a511be22f846e9ceb14fc1d483cc9ce7165c72e40e3875a038a738c25f14b539be3118632847f341411f4e6d8a7e18ca734ce69176939ae1c6838907e939a612e8b6a9ccf306c14d841a9c530f647144e6588fa32f2731c54d07a135262448d4902fd195e22086569cc31ad46c44e5f87ea0fdc1ec843c9c43074c7104e5d81be108472dc3d908111bbe2c9864c8d2f1a5c3774e59888a110c185439f873e112a72bc3931a3b1bac38b441b87b2106c68e41918192064272ac11d023617aa446c46902b22232654c4611951394e16383709ca3098457f4e4f8dba1b0a726c619079d392e1028db49c931864326406380c607da723c04702993916171839c8253132c2ca4089811204a234ec69d0679039607283f09c8710cc6194e1d886a0fda65ac435025d0b36168837085970b2c70e82cd0fd1064e65a819299b70b440648cda896310742584e41890a12c21e7c47919790e9e24083a708460f3a1b9c6e306e538fe16f839c9c7b093c5b54e3b8e1a01542934e058a4608f2292c52503ed136626c84d5071a381271cc22f1c5d38de2e8865a9ae335c41904e358aca092a719c1cd03a209fa718c2fb070919062f886409c5f141c13a8ddc9c5b053c683445d88ba1272715c35f17ad38a61d7840c9c4f0ea4294457d8afa137a2d3c35f0b4d38961af837e9c470b841bf4e21839a0c7a70fc5070c99052e0a7814a9c3b0b2c1628820859b0b3416388209a2b0d3466d47898716110423a43ab88c234520f9c3ab03e501fe02d803f013101f603e800100fd17ce193831f0be60c2a071c0e307bd1e1e3c38789004d386e21384b108be118c2038499033d360e1038d829c3309446bf4d69808235a26b2c33f1ac936361088d8c9a73093c69c4e118946384270bc3411c191b6e11486da83b7120c67241c7838e076a38ec0370e39385623c844a9abb12146ae4cc38366330a709c5990ca9336e65a8194895706a40ab81810956336a708c4410716122c31084749c1f0d7c37c4e0d8c22193a705c08d0aa9382623c8c9c9c0f0cfc1c24e058c821272701c22f03d935ce6b98b969c030d0c17c83849bff004c01080c5086a34c2686c3591a1934c61c4838d1a6137f61c4838d0b120fd26fdc2310cdd37e61188dde9bef0784179823e8e5302ac3944df583c20c82682c5411a09159e28b856709bd37ce2418df18c4222ba6f7c3a107dd37b62d285a109bd37ae11881ec9bd30a242944de7855608f22b8c57109bd310e02b8c428e1b07243864de598d6077236dc1170db5378e08c80c49bc3074412584d5004d359e0248d669bbf13f46eec04903d9364e6368d929bb70c6c3174dd9863218c26ebc4fd0466375602181ec9b8708b46e14d8784a2361a6e9c5db0609374612280269b9f148c0fb4dcd879602626e5c51d03ed372602f805b056927764ec833f13ba128c2528dc7869621b61ab835510d9277619f89dc9b8b1ad42b7472d89da1cb26e1c51d1b83017c0fb4dbf8ab6090a6dec5590ae9303e1fd8c0e9b771b1c16c4db981d6014c03b4db798d636a24eec9dd094612941b24db580aa36926d9c0a5048536c607882d29b5f15741214dad8b7e36ae28685329b53015c6d24da780ae07c26d2c51103e1368e2ae8d949b43160426f4d9f80ae143c0f84d9d8c6618bc29d8cae9b3719dc36a4d9983e214cc6cbc7090d8536560528d859b0a0b4a6c9c03503b1364663682429b1f122c3194d8d849e362e0178a1a986f30dc2ba4d878146361a6c4c0351435361e2ae82d71b0b1b1c1214d8380ae143c621c2d7188607c26c0c4b3096e15d2379c0790cf71bcc33d4d7f8146090a6a0c35d1a8135f624281b70fdd35060d78d40911311f44444d7b879213ec02283a098ef13dc63b40af826e02bc0134d7994d22d441308bb09aef004400f80c48a0b1404282864e9aeb2ed45b5825b14ed357e6af8b6a9ae72d8c12a8a6e9ae30c9c6b7c1390615356e6b78d5b14ca095c52d4d5b84b2356a6b7ca7316ce09545cd4d6d84b22f8a6b5c00b002e05326b4c1770129359e28181ec9acb0bcc1bf4d6386722e7a5e9cbd306722e626b0c41d0951357e53b8255173d35760dc816c9ab709845a54d598156305a6abca5f19fd1cc619c8af08cbf1cc424e46278cbe19843138cc08e0b14f42d285e88d3f1c1435443c38d3e0f0a382c3a50e0935561ad818383061fca6a9c1f50a511aee21e847b88f61aea068c1a101a11896256864a87af13dc11d40d181a205760d081a5034605741eb40d78c4a1982069c0d301ae009a6a8c0890106) (q (ReplayFast.packedGroup 6 0x14960248489097228241178099013a056465644b9807613b403e4489822e047c5084173807613b4033825315e601f6623839480532ca403382531d9200a455f8319062e2c042ff8aa2805312e459480670ab6072c12680290912012471781ed062e0c34260807d1b8205cc2928b0b06562c5a292c4ed070e17fc5528aa70bde143c1058c7a80fb00a459484b909120c3418b8e2f0a4a01f450a452580522ca425c8489062e38bc2928a0502e5149625c8029091238bc594830d052214945968b0b06522c5a292c02916520c5c186807c8913019c594802904b20c5c18c8a410bfe295a03ec5ff13fa2a942f7807c82e72a7c2ff8adc80533b2425c806704b2290c29a8abb12e225bc2768295159214bc1c98029006200ec5008a9d022e017c36d809902e61224292452f8a1a16dc378852e8a6b3b2429a8a05140114d629a8ec900ce0964521811715860964521803f0a1e09341058aa11862347c53e45358a1e3b240338259148613b412680290062280408b8d1f14fa3b1c1058534897313b403382591d9209340fc84b9005200c453f8a030a1e27e45218a01022e347c29a8a7c93f329fc501850f03f213b412c8253045e14d44fc4a7f83f213b412c8253157e281c1128a7f15a2143c29acebf186112e6594806704a63b2429a84b90a1e2af455f8ad1044a0c64503807d16012af629a850f09722ca47648a03157a088c18c807d15b92af676485350a1e143455e453589da395c0fc84ed0a692af655d82951591280e55e8a030446280255ec229045e2aea550c4ed1cf52a0601f81171a3d29fe1268abf14922a040218ece93f309345008a0713e627e40248c78948f1c6c29a4a05877200c473845ff807617fa297c71b0a5d01f627680310cd9019e573807d15d213b403383b31d922af4523831700762a8203ecec9157a093461c8ae500fa28141128a7f159d01f65728ec9157a013c1268c3903f2019c1d9857315c62b3c111822715fe2b845758eb10b8a2b9c29b83170e362a8433c802d02c601f2571cec9157a29fe1958ae3061a2b9a523c393063229fc57740679d922af4573831700cd1c8675a869980621c82033cec9157a2b9c18c8aef09d6291c5028aa1005a0c345718ae5026617bc0b1813f00ce1a6253fcc47061a2b8a523cec9157a15cc12680431bae2bac2718a4715fe2b8475885c515ce3b0c0fc8225159e143c29887150d7e369c53f8ecf8206347a761c24d06322bbc61c8ae9061a0c5c5718aa1188e1d22523cec9157a09346eb8aeb09c6010c2b98e03045e141c2848aef15d23b3475c8a47061a3b0a766c1171d2203126ccc2010a1e015c6cc4e378a1e015c71b4ccb8456332a765c50f00aa38da63cc0a718f101f603d807d00a603a468f8a7e9d93095c5784ec79586095c5724eb99d72293a762c50f1c6d3b0e5718c470e39380e0218e029d832bc412a8acc9d7f365c29a4ebd8ce63aee35f870c9d732c8c12c8ae69d6f3adc523824f14853ade12d825115793ad668e85369d671c643644aff95fe097c12c8ae095ff2bb41288afe9d63292452a8253148d30560468c149d5f032405d82c501fe06460c8868c9d5b0dbc3718cc9196d1bfe37f81c69d5716ec2e289e2993b06ec613437d85f206bc1be416788ee185c7548c9d027a0e3c0b34ea98c2e3992753c41d07e10f562a983d4877f35ac6704167877e059a65ec14319793a9624284a90c1e2224513862d0c4613ec1f38d188957122c2554ea385da0e0a668c30b064922be1af848b115d0dce664837287371264217839b01820fc21eac48707a91c862738cd088d71afc61e8c31096e1c821e2c46b08be11c4232851b046a0f142aa4e3783e2365c29849f7806227da331c36301ce198c24b849b081a11c40d3414182aa05046564d919a6e09fc1ce465f816a159432f485d868218644668e090ef30f9c32747778ef21ddc606885c8597156c3ae80a31b210b0e165839d0586225c16487e685870b0416188009a7705643a24d39840236da603cc07157d04a62608128980f2b8412a8a48911b05544464b6788fa0e825a8cb51180e2f842db8be296a32f945f585c317dd2d2e5a58d3b1a722e3a5a5cb5116ce094c5a5480f88fa1462406cbcf16d607f45c447fd801e0c2a3aec4ef04c236223adc335179d160e3ad875d0b061ff4406880f181b120c1a08e170c223a6c28c40af815e0692408c1b3184d1f8e17083848faf162c2284583901a1f5c3f18583199e20422c1c80f0c6e1d743ad84830b05167e2cf88d08faf30344088cef199a1f5a606cc4b101d167e31b86211c6e167c32345ab8c4216ac60645198c9218b4317851909593a865f88b6b04ae2e7a74fc0090d953a762c284de9d37185427b862c9d330b5436a866b1b51318e63187209d2f188433045718882110c24884930ae117fe27885fe9d2b13ec1d04db38ab636ca39cc3b7072517fe1c987390bfd19b63368392883316e41fd84188c6b132c2aa45fd8b1a0fda033c6350bf9019603381f700ca11d26dbcdb703b93a4e06280a9033d3a4600a800d01312abe2dd8dbc80732abc01c803d15652abe557803b16c13a3e006824503d93a3627481dc9d1707f40ee4e898d861b340f8800504850dd65948b2f06ea2c0a65bc333196d335621b8481890212a2586c47719a906160c2819e8e632cbc3988b0c8d2f) (ReplayFast.packedGroup 6 0x1e241a58365099e33bc3e387cb0fae37fc6fe44cf8ede32343b843658f120d943b787a30ed50d963cf8cef0f9a194c3a886e519d61e3c1b282cd0ebd0d960d4859e805b0d9c2c3838d0882009401084cf0f06127c1a58c8d0f0a1e1c0c484bf005a18dc3c583650b322fda3c3c01b0042004c01287868f830e243e088890f9d1e263c487c48fab2ccc59e47d38666304a3e2cccd0f870e243e288890fa51eee1c487c28f131e241c487bb0f871f2c44487be8f7718842518161090617ea3c4cc810c421eec3c487c30df2066c61347bb99021efa3d1c3890c2e3822225c47d089510c62188d308f3f055c7084789893e120c3c445878b0e1eea3ccc35d035e3a8a2c3c38910a1093e127825b04aa2e42127ca6b049e299a1e0c14f078115f62c3857c80fb156403e47978ac232e23cac2a306fd1d562ad8e188b3b15742ce46d981da2a6a34dc389111119be674866e8ac7072428885628c572f141958bce85630d740c3c4a501b6350469f82ed056212540c3846308e60194265852304960ada158c0db1a820bb415882b9030e305a306c20f16e9167e0ab8c1487ff0ffc1b685798362309a1b6c16707fe0cbc61381b3035a120c1b687d500e60e7430888a919ca0d2c416883109130b441b9cc850ca50db661381b3073a06b4468833306e60db441086d90af228b21b6c8890712183c1ce848311a232044548d6109121e8c3cf875506da1e521b9cc2703660e7419983731752309c0d9839d066605443f887990f2e22d41688b0d118a1a6c2cf8ca5194223221b9c583057a309c0d9839d0666120c65f8d6118960dcc45c88bd06da22ca1b9c15106e60d4c46444899112183c0f9848907ce150468c44899112183c0f983e70c56307432343ff82ce309c1ff81bb1aba18321ffc489184e0e743ef80e9037a054c1a883ff05a2064a1ffc39d090a12a42078cbf1ac20cbc45c88bf18120e9406486ab0dfa0ffa3efc167184e12243ef81bd184a333c3fb47df8912309c0b387df036e120c3088ce5199e20c23efcc2702c21fd40de45cb88662332244cc2702ce1fd44178489037a12142e58cbf10bd172e0de84850b96358442c45cb8fbe105c3ef839d05a206f46128cf710c60d2c29589f30b32172a417c32f10ad0db6168835313e60db23fac43311a11aee1b2834b165d18360de885d0c190efe0fe8ba682fb12641f7416782ce232a0a1c1430d75052623f814902f9059e613882f073a0efc3fa81b702cd21862418cf8877f0efc430882f073a120c45d88c1019232fc46782d11a2922ee2418d60905f309c0d981bb0372218430687f5105e233446389f908ee05a420e88c0877f20441ce8c27035a059e41783331632059c0d889fc82cf231c558816109061fd41978d61095222ec460840f00e20e940b383bf145927f6609886093f30cbc45d48c7827a231c1e7c617079d27ce6528e12891306cc244886092e3329432c496f8cb23294346469f8d3e14ac655460d8c1a06f2458c47719890f0623b8071078122be0e781cd04711dde4668e0909f60f1c21885548e1f11146a146db84920ad234bc6230a7618ca349cd6f06160c9c0078dea8caf37ec19045ff835e0e0a2fdc01b004a057c3c4437386660dcc58645478c42121c2a386328a6f2dec1098b6e8a6b10bc1f9452f8c423a5c458865c8a4b188445744bf804200940c48656891306cc3bb417389ee173c2ca406780a60ee403c8d450a6d00b624e8637183d00a67648acd0052019c12c8253097e00b457c8a53049a0c646fc862c805b12fc033825904a63b241268c3906320c340168a4915ea2c0457983e915f605cc57e8227091105ce27581f90b8605cc503822509130cac56841738bde0eec29b87170e1e17ea016c24d061a30e412c8223005a05cc1f48a4d14960cac522417396262c1c1958ad8805b093461c822304620c340168b09162a0cac56d402d849a30e411185091c060c340fc83170b8605cc5018a9f15a62b541dd853702c600b409987170d2604fa0b9c1f90912282c0b98a088913122473f44bf8052019c1298573049a3ae458e8af7161e142461c8e0303f208c41118a0d16422b5c02a83e9163e0eec73f871b0cf20cac5828313155212e60b1802d00f50c3e287830e89133aec38a430f8a66365c618407d8b7214441fd80cd0b361b7434540299d922b3403e80291652122418b8b1500622ab40b1830f061a2c22187c4ed061d122603e8031165213b4033825904a60c5c2448a4d1482058c186830f149512261268317006213b46ef8231061a2bd45518af302c60c3e099869680fb00a4594806704b2094c126807d061e281c4f98df914250c3e1268dd706322cec18b830d155a12e4584407d9d922b32014cb2909da0e1c03382590ab6094c764824d00520ecc1dc83b500fa072c18b8abf148628042448047018a347c7488a7d03f2280c02b850f03e21af425f831b159617bc1878ac080fb00a41dc83b31652019c12c82531d9201f454e89fd154e2904551822f0086045c04c830d00be2a941958a9e82e70cac501407d9d92019c03e8029049a096452183b50772094c55f848914020ecc295803f018a005404b83ab1b1d01f601483b907662ca4033825904a6093418c807d1602285452b822f00863b3203ecb29061a00ec01483b507720ecc276806704b205cc292807d1495)))) (q (q (ReplayFast.packedGroup 6 0x80c0c587b9139e24dc0368d7b139102de02880091cb2094405189b5131e25ec6d781fb1b2501460048251014601444b0895d12d6257c1868daf04f62562028c009016e0944051805103d60eac18889ed13860cdc4c543ab84a2028c4e989bb12fe0cde6d7827b98da1c720f5c315061a2752028c009016e073c1208443088207ac028830d139e147411384fd00da15c426f89c90b0230e2028c1eb00660944051827b1b5e1b2435a833700a225f219bc2510e3a263213dc1cf04a2028c2218441138226244f1871d0a3a1ac461e82430aae156c26f84f713d107ae2fc846708b630ea0c5c4e513a626ec6d78eb3031502de12880a3048226d44d68daf0d921ad438c89ab0e3a25ec18c89b703d626cc28684e5016d07ae18c89b7039e147411384fd00da15c44d8827b1871062e28680b7843a315a028c4f303bd00260c5800903aa0c1c12880a312be0c9438e86b1187a36bc4b5832b12b6073c29180511b7e25a2028c443088222b2004c9c500120144195897880a300244ac833913020aac4c4803304a2028c6d786cb0d020ce44c082a90f8d00264e2800903d60ce419b89ef04a2028c12081cb017202dc028805f0556258c49c87cd006604cc10d878b0ce630f425e8664866f00240f58339066e0ab415489da866f0ce44aa82ab12a507ae4e2800906560734233845b133e158c2fc81eb0e6a26720f5c251048210fc27586670b8e17144cc899b00da265c1e38c3e80132714004832b134500262cb800903d60cdc28e883113ad0cde0e682410886110426f85810ae100261d580a304a236bc36586c90aba208461c821d043600246eb893706320cdc4a140098146072c4b389cf13be00cc0998319001227921d5c1f9044e08943ef8319139e24dc2df83aa801317bc1c384f100121c442858736897b12f4121465b8926119c32d47c7929603b405e47358fee18c205bc1cf092a124422084450a460ab40fb80b70e691c7601a820f03b1158e4c989a1063225e219bc5f908ce116c317431781720e3c24883f480db0e3c05c849107ea2694128871d09e20e1c05181cd087e11a422d87f700da07e411381e1066e0c5c09e817f1052058c496833310b50c5e11381f9134a09440518563062e25ac49587b912b5158e11381f9134a094405189d30aba36bc36687c7125624c418985630bde24ca3e3c25101461ee44c94337926a27043dc899080db07343fb89a504a21c74036833713761c740e687f7134a01b412883370f8e208401b88588f8f086c49b4337862e09ec4af892b04362082036c251006e0e1c051843f08d2116c09e817f0f8e0c3413d8829104201b410d833710b624b2036c1cb126a26ac4e0806d02663a7c6d747c7827a116c234817f087e26ec49b87c70436208a38ec9a5039a375c12688570e3a1fdc42f80a30e921ba461e8daf13a5217e38e8dd710ae08cc01b89a510b3028c0e687f7049a13c41c384fd0396110c220896113a60c4c2ae89ad048617bc36486ed0e220e4c28583b30afa155238ec8571bae09344d289d101461c743748c3d1b7d215e6eb838f0172124413d83f490a33474299483188b620be2338dd8905b19e4614481189d2080428785328fef145c221844109ee22aa3f8c05301e201e23efc46708b618c23e7c491087e03923e6c96302c624e23e3c96102c624da22ec45b08b901f6077807c8f8b14446d487c39c9e166a3e0cbb114d209645c747bb84b6097c4c347b98aba36d462082428f6f00ac07c807880fb015c050807c8f3f04e40a6478f9d6e301a07fc2c901fd1dbe01e876e8f1700ac6dc416988ee05a239cc4ed0e710e5627a83948f13094c6d9478784de316a0b9c55f02e501ae03589f68f0b09d46fc478384fa359a1cac03d07291df658c8b0304361df46e18a168efb2c0c58c820315bd1dd601f8d1e8ee300fc0558de28edf13d46a381c68cdb097412f8a428a6f13c433643bf8a6e0efc5a7820304162d5229bc76f0a6e083c10b8b728edf2d0c5a0821d168d0efe0fd8201077d1dae51681ff16b91da62778d8a8ecb29e45fd826116d91d8e0f085548cc7390c21d8dee8cbb16c433145fd8186163421a84bf0bca35ec096435b8b32355207fc0bb01fd060e1ad861d0305169e168861288c311842d3459f887a03922c3c3890c32382226cc25114b1133e5cf8bb504a62fc225fc435018617f2229ce15063a38221e9c07107a6121c3d343d387120e2c035807107a61e9a218c5931c2d0d360648415069910061af8e22849f093c5a98b4d04a229721d5c0f71b0d0d9618d83aa805b00b43dd419385321972016c02d0b0e064c1b284011afa1d62200c40119de1df2200c49f031e032469087b711a212fc20786370f720d3464687b286cb35740c9c02d03260d943d188110f010d963d187ac8327063c0c98483093e110401280210312136431085fa83270e2444488d1032610cc2c141938b0e10c40c987c111a2103c24f814f1a0e03240c784bf0c6e1f0c1a6c6af0ea21aac37e859906b2114c2004193865e10c406488d1081e063c24f87710ed20e9425f86370eea16646818d0c805b133c1b2802d0f12161c2cf81530eca0d346be8c8d03261d8c16887ce8ecb054c24f834d1afa12fc69186370eca10c466d87c08b3f120c24f85fb0c42333c3ba44cf8f121dbc1b2802d199e1f3461287ca86cb) (ReplayFast.packedGroup 6 0x323a312ce01041f0d04107460d98aa367a0aec38d02b9083e181820f1a2d0ace1dc83d6841f083c0e68d290566377c6ff853d095a328a159c303056610a42f7c5711769160611380628ae315c45cf42b38606083c1c281cd1a520d9c1ff885b0bde1e742c040638a3a018a107c4290606189469b83ff06ce03a41c2837f10b61e742f7820f10420acc0858dc306ce09ac2da82dd0da230f454d8b9f0e8e1e242358b8d0b9e2e2a107c66d041e370c3068ba903f62df2306c1fd0c1919b65ae8b570436080c50e8dc316911896214830306ce0e146ff81150c8a216c2f782b31042083c5ae8b5704362872107c625145a083c5144625842a1fb2159cd290a7a08dc0e782b30c49199e06686890dad166e25a859a8c8b2e7c71e8bb4880b0e2c1c684050059181e05586f50ada192a2fcc123047910a62148303086a162405a85e71ab2335a29dc0ab049510a61a1858b0c9e0744181837f054a091c2f385e3085200b429d45f7823a395428b85e68bdf18e4303864882bb0e2c0ae802c8b030c0c65184351a2e16242c045ad8b5200b46f640238022008c0a68e208b03159c2f3457184a229da0c3c7c1030e15c41288a728ae32e6c0c3c25f04a629920aec429080d0386070815c8113061c06d80888adf1afc6da45638ac619b4563825b14a9158e55f8e511491155e01f87751d2502be1ae80ae8a97007400780c48a7714ec64745438d3a16b2290c4fd0c59142e59c8b31076a2cd2043c1b5010e05ea057c1ab02ae02bc41344ff867e1002226c3d9089913e60bf817b02ae070a279c79f06411396682862c897b16dc6de403789da00dc1c944918b6e33f2022c0450f9d1106274821914350f5e1068336877f028c0ff82550f710eae30085f6866f00ac71d4325805229545768255158d0c5e23e8474862313f4118855484f700b46a785b284e3094c07887890d8e0b5a06bc63d0c7e32c406b426b96060ddc5da41df97ae358c5e241d98b1a030c1f9419d851e2e7a0c5c1c1165104fe310848303b613e431940b98a420ec2033cbd3178500ce28183d68013067408881c2800f275c0c58033027e019c05c8009000e2694188826b13de077c138856503b21acc369831713e238d4058895701da13cc6db82d7134616fc0fa827b13cd0c5e3228c7283bf27bc0ec86b90e120c5c0ef89e6862f14f413d426b8012062c019813f00ce02e40ec86b90e2609aa188c18b006604fc03380b903b21ae43898009000e2694410827104d727bc4f584ef155d077e2748c58817300cc4c640678066096c4c640338012001c4d2846508ce02e40ef803300ce09ac18640678066077c05c818b0012001c4d2846508ce09ac033403383be02e40c58009000e2694019882104de019e4e889d3139e3aac2ac850d09c633ec298403388ca119c126830d187225844e989cf0a060c444e480330b7e07b42948043053e24dc4a880f700cd0c3612f89d084d7354c18841df88b620bc05cc0b90922077c19283f483bf001c4d2826f0aca13f40e88443088210fc4eb830d063238d400681ed0a8630fc4b6803313c227c439e89b88317062c0fd820312fa062c10382050406001c4d28935137609ac6eb89be8317268c0fc8009000e26940c581df062e0a7c28e827b0f760cdc10782111b862504494893f014203b42b785bb0d621acc34186d30e6e032c64482d8866f147413d87bb053e10fc4c4894b066e1c944c385bb0ab20eac4c18d7b125e086c4be43ab89da15d213dc1d10886110413d433781da028401981d10886110434086f1066e260c3a480bd13161eec27f856509bd0cde34080ed01420744221844109f6137c2b287bb01790c5e0ef8317041e084c4df4317930a08744be41df83f2077c6e08007134a077c18881f9066e24dc1358c39062e24ea19bc007134a077c18881f9043626ec1358c39062e26f2192c491087e30fc1e383f28623074422184410aca140c26f41df8a3a077c10d821f137d077e28e81df127a087449a41df898207e400389a503a21104222804300be37440f6418b800e26940c581f903be24ac10d895e83bf074405c849108821114021805f004e09147478c390a060fd20c5c43f027e256412d82130422259c495829f1af625244b280a101da13d40c581de84f7159466f41eb840e367a0c5c6b70d0202f2004c9c5000e26941528007134a00240c5832b065a271c18689ae83170a844d14009888a17cc221844519a2001c4d28009054e09c4126856b03a20af4188818b03d60efc13d894b12f2261c4c280ed0b8a360a13dc9a503a215ac0c582a70e3a1ac435f827b064a263c6cf89b2864b0cac19482a5132909ee4a7832b129907ae00382a11349002600389a50ad607440f58e59064a0a840c582bd00121eec22184410c8a13fc6f68c7283d7001c4d2856b03a20af419382a10316002412d897e8317110c220854a801308e41df8820800f00244eb830d000e26344e282510e3a1ac461e875513d504fe01a803312b1001e00489d70622074c003846708b61cd205bc2dd00db1b54028c7190a61002600489b8800f002412880a300a202dc036830d136a25744c789ab0aba36bc019851104061b243dc8c630cd61a54499894f065a36944d7800712e60ddc085819d037a058409f406d801226b405b8051062a09440518241087e264c4e989d51376)) (q (ReplayFast.packedGroup 6 0x40c3ba435180621ce20a3c47f028d0d3e307880e847f3a0c11f434b8866198a199c46d11190cc617e85fc863713a46cc42d18a1a1242166c47b06361122163c3fb0f890b162e28bec857f0d8c04f41d980e2104c080416b80e21a3a073c43507b9035e1c5838d0cd9027e06b874c80e701cc64680e70d4a039c039809f09060d9c1f98c9a81cf01cc0b5809f01ce35f42c181d9057e234420784831ac22434757845111890afe6be85a70b0507666be858310f20b440ec837310f907663bf87810e6d05ae039809f01ce21ec6be85830c260b4448d40e780e6027c1b3848307e605b2039c09f01ce05ac0398cf306ce07041b385a30d7501ce073816b013e0d9c3eb8d1100e621dc44e8351057d05ae04f80e702d607641628cf3058e1f4c22b42c78fa6212a162ccf319da04f4441844f103907661e0816b9902309448a8877107e30241998c2d0dbe0d9c61281c10df20d241b582c711860d145874149886a07620a3c147073d039e48b80e70d4a1f4c42440e79102027e0a4809f01ce05ac6468cef19020cc41a58373058a0b321a5ccef19020cc42c388d106a633bc640858711a20d2c3b9834e86970d2c676813d08a217dc19986a086db02ec347435385a21f441a7433199da04f42c388d106620d3c2278752869f222430781f307ce191c60e8c7e866333b409e87dd102e0d2c199833106d61b8c6648cb708ee39dc4044331858e0b36228836c82d732346258cef0b0623440b5858306a6194c666875110821b94166416b923a2114168834b066605441b586e319922c34215890281cf027c6778149013e039c6468c8102d60cc41a78ccd09122132198c84f124e0b44199815106960dac3718cc9161a1d04485416b9902206466687da81cf052404f85831086323448d82d109060ccc0a8834b06d61b8c6648b0d095210ac480409f8292027c073836f02d60d3c6798c970ca60cc43a8889d0dca34441b882d1122905ae1a984ab19da115c09e816a8957333441f436f8b0633cc66687d881cf027c48b86a501cd050e23e86171979039e6668848813f027c0738cf3104e208a073cc4b1231027e48b8925013e1a940a48367038a0dbc31083630cba00b449087c912220d2c0738415001600340a18b2a86df204c0a4c5790a4a12ac1b7814908af33cc44483890c1e11f43b683530c3a3264329873d0e961d446288cd90dca211c19d8e53060e1bdc415414989560524424444f86a605ae199816a86df3334292416b99320dbc22b844f02d512ae66687bf0f7a12ac41f469d809e0f420a4c15703520522203c407005914962bc869d013e24643528ea90c2e1124292469d8d3a20943fb482788fa183c672482598962464411cced1cee1496425813d120e11dc1a58524903710bc73a47f7924a320448b47f38ac216523f6c02d01a51f7e6638d9c8afb188c30f857c857f302464382be8f9f098452747cd892a069a228c59308a1060614e823681030564040818086b718741ad46f7868a37d21f9c6ff03790e661fb83f307321bda3e3c0a7056917de2fb836c8f830a141fa83f3085630fa1b9c35306e51eee1468b9e8e9f0714594469d891606a40ab8b29195a0c6c3a78a270c5a188c34e84c7099212aa39dc62f0e7618ca3cec4f71995164630e87f302a630aa239c5911b410afe15f8ce286d32f5c1b48bce81cf0d8c07381a1005a0382073c3630cba039c23981a48e7b0cc441247378b56076a39ac5b1005a32c238eccc11a111c4609283f68dff10cc254469f8c22076a292c3331d5911862c685e4810f05140434455892e19221a6c34d1a190ff606483a5082611521b0c3a50b3218741fe413f88c2309c230813f03660d846468ccf10f10d861b08461027e323448e4461827e245467a891687832464667887686c304fc2928cc31aba309c0dd8583065e0d84420887911fe120c45d88d10c4224342078cb307810d862308cbe827f0d9c1b0869f027e309c6ae833f10b504fe34f83610b6a0cbc45d8c27193a3574016837706f61bfc008c4831be6188409f801909a2073c00881cd0c66155404b82368dff0d041bb837b037606cc2c182c9176e21ec1ac891e8d3f0d841a0891686c30d846ae869e8d1f063434781008d3f0d8434f8c2686f32ed41bc8bd68d3f0d9c34f885b06c206ec2c182c9036622ec5da802d06f22f5c1ab83550efe37cc43e45259c1e245a1b0c69f06c21efc3de86ff0a490d8659488c30dfe24641b081af10ee0d5471543618c42160c0df80bb05920d8469e8a77176a3a5c31e854b051e0c2c0ef46ff86ae333c43b86cb86ba2f5a34fc69f1aba1b2a292c52512311b2e21889168d3f1a7c12686ca8d3f10c434f8c27122d1a7e218869f0b0606ec48b469f8dfe211448c815109060cbc45d88d10366240c487840f10fa11dc716869f07811bfe2188917065e22ec0d98ccf0dfe21bc439865188ee16641d286508dff20fc0d9881a8d970d7c1b3840110b60e02363c49707e11a760478e0a8d2b15ec74e466d881a00b2312c0bf19e117de05d818c8b1702ec53b442997d22d941308a70872b0d6470943438dfe0e52181c3e91199086651d8b6b04322fb2107ca7717e209645cf415d82ba0c046a8813081b30f6406c411d860604740da8cd2823b0c0c1078343085234d40e6858b0506193c312811d0bee04142f3815d0b42) (q (ReplayFast.packedGroup 6 0x2e7c27e80a3078a2ca40bb832d06f105de4ec89d7038a05dc0ba86a51b7e2ae43148d7b0d922fd43e88bde8bfb2e2440b8a3b101a2e242fe881917d917f61728dd68133010c06a83cb087a02640868e288957380c6eb85070c590bee23e8487187d064e31081931a110be60e181a782ae069a133c2fb05f212ac1768bf1051e2fcc5c480ab04ce3084695803f051a2dac51d8a9b03fe1db2255c26709560c1217cc739020e047c08b8bf117122e7c54d8be71476209417c85fd16d61e1461c8bed09c608342e18e85061d17f612b85fc904b2e7c0398bf1112a2dac13a8824912b095c722482b80e623c239cc2fb0e720b84415882597122fc43c2804918722fb40f68bdf09c628140ef84c1147620644124739860a09d440685e180e6225214ccd0b05321be20d1c1c503450bee17d8b8905e20a3c5f98bf10156099c69580c516d6012c01f84ef17be28ec0ff873917da177c4208be685f70bec5c482f104ea30e45ef878517da2fc469581df140a178451d842d1d210bee44e82fb10572fc45cf8b6b04ae20aa44ec2e517e22e7c5b5807304ae0e72446c29505223a5a437c4fd18990f5623783d4840321bc1008bcb03fa2d92441c88317b60eec5184883876a0edc51a487790ee2fa243eca19146e095c5114201840221ba431c86317c51cae33b872a8403082c1008b5890f7143c27485311a9a362243cca97147e0984542487796ca095c5cc4873950a095c5444317887e0c5a437cb85168a085c5bc4863972e095c5b14475844a215a0bcc0f3151505d60bc817508e9217e2d8802d03a20a942974851802a003404d46038c0631f2422c8511089216e6ef81ed0c2a18b242ccc53034d215e6f3837e90a303f407b8a6e8e371c6c51980f513f5212e024804f07e9211e0158078800f001c4a2484593ea03ec51e484381e203dc51f409d813202742458d3a9053311472547c384ba2fa23a4c4ef186e1da238dc0fd01e22a4a375c29d06fd1af628887c31b6919a65b581ff0a6d0c5618a8bce83bf077c14a882883bf19a45b5871b14760a545c4850f04ea08bc61c8bdf1c722fd414a8b89051e2e7c5408299153630c435e86eb0e92077c1898ab88e3719a45b5829517121c6c5f38371179d1c6e1f486bb940a2f7a1b8c05506e20eec38d867909720cac55c8313178919a614a8b8904020a545c4850f051e2e7c12b855b18c61aea2bac4e306de1adc35c86f10e261a642ba8bdf0b860e1e1f48be6862b0a5c3fb41cb8a1a28ec1f583ed17ce2f7c74285bd09ce214434c413383960e1c37586690e9204cc18a8bf4908313d401e81ff00aa0edc73d8da4907f370c51d483180a603cc066482f97be0fb453b482b901a2082414c819171120965f88bf317da37045c4882500ae2a0454d48258b6e3b123b6c4ef0ab220945ef876d07d216e45f34825807a36da411c221179d207639c876d87d20a343b68be68e7328ec39c8bde9033082c5e7481784122f3a408c29315361d1c36486b50ed21c5e10a8bce8003143c2e484e7076a14cc38a87170d7e1bac0f880010725203e0588e34901335d437a86448fef0cb45eb47dd82162ca23ecc2a7173d1f5e1a98a9a8e4703b46c1405197e22fb402887d909c62ed42e287231712081c28787cf173e0da613682a506d11c8e02f82251b9d01465f88bed176a2fcc3eb8b890fb2081c28684e30b8a0e7c02887228faf04640218bf1176a017c112809907661f5c3ecc24d0ee2133a3ebc2d10fa708745e7410d80b604323e8c6ed0e9103561e580d48407080c5e747cf8ab634cc74442d78b8e03d462182d7189236023a6cc350f110d0e5b58bf1176a09741168b8903f60d0a390c2a517ad08b602f822d0e9913c607e83ed0f062f7c0fc83b709e22fb42e4872089e300c40fc8227179e2e2402a80790cea1bac1c984f117ea0cac18ac31517891efe7478e348f7b0aac13d47bb80f219cc33a86bf0dd60e4c25981f08f03369c33144eb955e0e7c27684eb17da2f7c5fa804f078e185c68747399d0a1a6468e873886d32ed41b4837f07391c7e10d8bce8b030fa45ef84ed155e1c7c39186bf187a1bb4725869917122fb41138ddf04da2e7c3c4858115351dfe0878b2881ab175406a411182222ca23bac5c90c191dce274850f10221c5438b86bf0d6607c40008a1a800736bc0018a1a8edb0b1c54d475394762f7c742803109ce1fc46a28dac8e9b00fc08c8dcc8e7b143c29987091d111ce62db8daa8def0a545f946e58a0609dc70146e3873e2fca086c10d0131035628b823301a91b7e14f8a9a8d770a6c54d468f8146028434746a182422ca234dc12716511a3e3dd8a9a843309dc10c466d85262e22331c2a7153514563868a3a80b3145402c81f08cbb0a3454d46138406086c5c48dc1147517f60ff88208bef093418245a79d0a2fb22d1c1c716d5161e12a8a768a6f0a545c445258b8a12f62718ec48957046c594425b95ee293c12d8ac489232c8c3e78ac4891300fc64980c488ff08145a4447b96d229d412a8b9c832303240c880fe88db0bf40618cb488af1a6c752444f827a399409f437d86ba0df2220c41106c10fce1a980a71a5608da1e0c4350b1217921d5c2ab047100ee01d853681cf02fc073439f89c612f2165c257059504160828d1e86e716f46074371841a39fa1b7c02f08810dae30f83aa86a7) (ReplayFast.packedGroup 6 0x1a4205ecbb500e62e245f881f9017a2fb42e281df1536099411c82d702060a9c28a8a3a84cb07e45c48bb517da17140ef8a9b049a0d4c11e41df80e618342fe80f101ea093451d877117cd02f60558bb517e207e405e85bb0b8e2fcc5f3856b054e2a6c0868369176a0fa45ef807316d6071c35986d306850436126824a817b2ed413880a38f2a2a6a002c0b7176a01cc5f8800103f22e7c267855b000a29dc0518e190596361461e8b6b01ee1b4451d82d504660b12002c0b7099e2e7c5da8b8917e200040fc800517da143c27185c50f9d001605b800505022e245da84cf001201cc5f8800103f208cc51d837f0aee0f2c54d82af17e5001605b84cf176a01cc5c48bf1000207e40028bed0b8a077c2fe87d71475001605b84cf173e2ed45c48bf1000200142e38be707d22f7c05e8a9b01f704241f940bd899e2e7c0fc857708d628ec35882330b4500162ad807303f20b5436a86d10da619ac61e870b048600146c081f0816f00241738000801301cc5c48bf1000207e40868bed0a1e138c05e8bb50b8a099453b825f0e462a6c5e780b701f62f9c59480090fed09960868bed17e202f45da85c500e62e2400081f904ca099c163826d05ae0d4c074860d15350b1e5f88bb50b8a138c2878b9f099e1f3a133c10d017a08e40004265821a2fb45f880bd176a17142718b89000207e47658a3a83bf2fc45da85c500e6133c13340bd97e204345f68b890a1e01cc00081f903be29dc05e822f16d609843ae839d0d620a1435f82650b6e1e045f9426584c221ea05ec1df14ee2e240868bed00e62fc40008a3b017a099417b82c7173d0bde5f68bf10b6e0a3c5f94265979e28ec03981f905ee2e7c132839d01760dc45f382eb0d3601fa17bc073058f096471f40bd83be29dc0868bed00e62fc400081f916d609843ae839d0d720a1438980bd15360a9c37141df821a01cc5f8800103be045c117803f18422dac5cf82571c7d077e5f684e3171207e41638275009231e454d82f703be143c1878533173e1c5414786bf1b522fca17bca3b1d0a0eec1c342c797da2e245b582c703bf16dc0ef8bf2858f0bdc2988b9f051e2fcc2ac865d03f20b1c3e2831b17ce0fe41d982e9087914c651d82570ab615d217bc4e300e607e417b839d04ae077c5cf8bf30ab22072086c07317e200040fc810d176a15342dd8bf30a6229dc12f839d050e0a0c11982a714762a6c421802b0a930b4c369867f16b514c65f8810d176a15342e38be70b762fcc00085530a9215042a781f90a6208cc51d85eb0aee2a6c0848d268bd70b5c2b5842110be16ca2bbcbb500e62fc45cf84cf0ab617aa2a6c0010a9e20aa298c3e917be2ed40398bf1000207e45b5825d038e0e7435982810da60a9c54d834385a603c41a18a3a84e301cc0fc853116d608cc51d8bcf04e203c45cf82db0daa19ac7258bf3065a1c82298c07304ba0b5436a86d30cd61c2c6c08da6817b1d7435b868104c200bc05e410d80022e2418a823116d608d451d802f17e213bc0fc8a9b021a2e7c1478db717e5043612b810c8a4b2a5c1298a8887933154725437988d6317216bc0ab04da34aa0bcc17917590b465cb8d6d14dd02f605080eb0179080e13a8d2a82ef1a0c339410d88d61ac43b4407f80e62002000c17717e22e245da82d704062fb42e2820706f201fc021800110420f2453b82830a4a1c8c54d82a7021a2fcc1d982d08a4b2ed41038a7717e217145f380fb1b061fa43ee8a9a87932ed45f6820710422fc42e2837900fe138c028826d17ce2e7c3a2855b07661cf2000c1771712080c5f68379176a081c5f8807f049a097c61c8a7717be01440008be680ff2ed41038bf10b8a01cc5b5825d10420a1c3b982d507661b5403f866b03d62a6a1bccbb51476081c02a852517e1080e0bb8b8905ae2ed45f8820306f228ec1e4889f0b8e16ec5f380d517e50f261bc8a3b17e22ed41e2820310422dac14383c917ce0fa41a18bde87930f143a283b307921dbc5ef437985ae2ed41018bf1078a01cc298854d17ce0f2c5f9886f07660f1c5ef857714ee03dc1bc867b006d15de2a68be700e60f1410183cb17e621bc1e38bdf006213b41d9882104da2e7c2ad83930de21c942bb45eb81e236522a6c2030b8e227a298cbf1176a0f14101882100e62dac14087690d621acc35f86d31c962fcc1538db1153514565f983cb8b7620a216bcbb517e216d416b8bed0bd6178c28784e3040e38dc2988a9b0e2a1afc61e85150d420a9c0288b9f0eaa29da16bcbb517e201cc2a683c5040620843158a3b079617545f3876d05060b5c331476d97ce2ed45f8874580fe0b5c54d462b8a9a080c1e285b510522fcc2ea8be701fa0b7436a86b50dda1da41a88b6b17be30fc30b8e65062618aa39cc05d0e891a865da820717e201cc5b5825d10420a041538a9b0bfb31140f543cb97e22ed41e288210b6a01cc2f38bf307963a6454d810d00fe010c14343c5849a097c12e8a771bbe2daa133cc450e19082e12680c482ef05dc10582ed00e6383444c420b82ee099c53b820b078a0b842f043c5904230e405d87930c961faa1bcc055108d082e5c4817704ce29dc5f88b6b04c22084142875d0d621afc146820b00ae2a6a105c28f1b4a2fca0bbc267171217f440b8a3b101a1a845f88a77102e28ec15e8bcf0956082c126826517da))))) (q (q (q (ReplayFast.packedGroup 6 0x8e65da820500aa01cc00082430ce22f9c1d980fd04b220b403cc0010f6e01e453b802f0f062daa0f5ca3b176a08140398001153603c40f58bed09ee08e45f98e4b04ca1afc5f386d105a60fac125c5ef013235d20f5cbb5147603c41028073000207ac3ba86c10d7e2f9c33c86d105a60fac1268a3b14ee35d47408c391d0908e6000855f0ce2145c60d823882a70b9c0a9423b87760154000870d140a1b045ef867907da1edc53b415382a607e451d8b8900e62ed411d8be704ca092c5f9426581fa077a12ccbb500020a9c32284f10ae1092e157837e847700045da815303f22e2451d807304962fb411d805f14ee03dc12c8bf31c9616fc62a4259976a29dc07b8073054e1c342f78c5e84972ed4000824317e6392c35f86d100e62ed40fc800107d629dc07b82d30f2a15c2121c55f0806145c11cce250b65054e1738152845b0f9c35d41df8b820f22018c3b3078e1fc40188bde82a72a6c51d8bb501e207e45c48001046e3a0c11e854103be0ad40a9822883bf1594137824b0042077c3c3422980e62e7c2b88378826b220c09a42219d36331c653421b9512095454242139d361c720e7c523039e16c43de41f78a06000a0efc051191e13920e4c5b1055e09ea0c2c6f30d3105e62a5818882cb3884657415b8abe0734281827a82a70dfc157855f10ae08dc741827d02e601441f580bd1a0904d65f08a3307722f62077c0730f5d03b60ad8184817b0e2c1c6840681470054696409984de1efa036c26f09ee153c3df406588aa0fc2003c007134d017e11e878280b321145128a6901f22eb2028c6011115000e6478c908003000400182a10002000c14486eb00b20004028822717da2fc400182890bc62ed42e286df00e61ecc1138bed17e608940fc8289176a073c3a98509053a189c5eb835711f101460018001053a0004001805905120dfc150805104da29dc126807317e20a245da8bf30b76017c14f8247153603b416c86d30e1601941cf8bec80cb01cc3d989d913ae073c28e84fd0aaa121c663806480a301cc5f88289176a2fcc2dd805f112e0a7c1ce82c315360f1412f8bed14ee087c51d8e5d00a2238c1fd8be680bf2fc41448bb517e616ec03985e30bce0a7c1e28a9b073a09b453b80ed05b21b4c38584ea80b32dac5f880590006000402f8bb504ba13bc1508bf30b7601cc077405f96d6028c5da405980060a24000403784c229da001cbf100022e7c00185b500b200dc5da85c70b8a16ec5f38bed17e60354113886f055a28ec1d983c715362f7c3c484ed00621b243768392806f01640018b9f17e2000437b85b50ab616dc2dc8bed17ce1474149878506222a6c53b83b3078e029412c8bdf04861b1401b405980062e7c0398bf100022dac12b8059176a0a042dd813507390166000805917e208ac5f680030b6e1bda02ccb9f17e22dac12b805900da000437b8059173e2fc45b5805f000101660398b9f17e22dac12b839d050a000437b8b9f17e22dac12b8003000216dc2dc8bed17ce08b44088a3a8007000402c809903f2000c111822514760dfc2bb82a91535000e04c81f900b22fc45cf855b00e600045b5825709de02f45da8003026b040c5f9400385aa1b5436886b5187a000a081c2ab06fd032e36a86b51b1902f60fc82290e9228ea04ccb9f00e62fc400080bd176a133c06582ad15361e2404c8c3d17da1b443e982d4819702f45f88bb5099e01cc5f9809917da138c06580ef85aa1b4c3858aae81971f4c5da4099800202f45da80990a3a227c3098bce813302f42678bb5013201645cf807317e20004065828301de0ab454d8789187a1b4416c80f501e22f9c51d85d500a103be1418bb50bc6179c1168bcf06fe28ec154821b0aee2a6a065cbb517e2156c61c8bdf09da032c156874d1535032e61c8bdf17e2178c6ef80ca817b2fc45cf8059013202f403682e1179e30e45ef80ef17da08842558a3a81df1e14065c72d14ed02f65f88b9f049a096453b80b78092216a04ccbf1173e00045b5825701322ed414088210147084410980b681332e7c5b5805900021bdc5f882570002017c036c2e11041017e5e78257042a0a4414982ed14760e0454d805f1ad21d1c55c8dc50d910166000809903f201641118227044a133c51d857715360ab45f88bed09c62ed40fc807317e6143403682d481332e7c0398bf10002016404c8bb5099e0e7414180a3055a2a6c3c48c3d0da20b6407880f514762f9c06a8050814701cc02c8099099e0e741418bcf00e62ed400080a3112e087410d80b7907e2fb2051cbf3176a2fc400085e30bce08b42c08a3a8133000414a800105262a6c5f98059173e01cc5f880a3016e29dc12c839d1b660b8c36688010e2603ac077839f14762f9c04c8bec816f1e14717862c814700045cf807317e20b94178839d04b229dc6ee8005098207da02ccbf1173e01cc0008b6b04ae0e74140829500e62e7c5f88b6b04ae0e741408bf317e2095c2778bf10ab600041498a9b186a1d1a02bc031005629b2004c71b02f22892002c00b002a0312000c00103f22fc45c48073001202dc5da8005017a29dc12f805717da17142fe80a280af2fc45da8a770146097c0e4807303f2015c07680a118c21b5436886b50cd619dc341875d1b4e01640658b6b0976144c0a9823314762f3c015878b065619940b28163026a) (ReplayFast.packedGroup 6 0x2f9c00181f9176a00c451d8073171209945f98259073a1f6402a807300020b4c0f886d50da212cc25b86b5187a363470c8b6b04fa29da019c003176a00c40398033055a2fcc0268bed0b7e0444400404d800600cc14f8033044e0004018807307d63642019ca3b00022e24019822d17d900ce51d8b8900aa0004019800303f22ed40188073009a2fcc28881f1049a203c12680fb0ae101362af851708060a9c2d982af0392056c3ab81091b21000e5da8031147601cc0008a9b01e2000c5f6804d17ce17241dd880111b204b41f683d0809b000c5f68bb5153607e4000804d040a2fca026c04d14762a6c15085230002157c5da80f100a607e402b850304960fe40e785b2809b000c5f68bb514762a6c07881f900e600045c48775045a2f9a001ca9b03f22ed40188a3b00e6000c5f9804d044e017c5f385c107f6396c471405f80020fac5b5802f176a03c40398a771aea1522026cbb515362fcc0008a3b01e2014c018807313b2275c5c48da903be144436086bf17ce07c434486d1049a0b6c026856519720fac53b80a1019a197c2cc863711e9000e51d8a9b03f2000c5c482270542015e5b58bb501e201cc5cf86451b2a0b4c25a80ca8007145c000855f09ee2ed451d8a9b01e2014c0fc8003017a015c0e8805f09be01440b940578a2e00042af8bb500e62e7c02b824d0c8a05cc0e681f680af07c425b8d9480072ed428b80010abe13dc51d80f100a607e4018807300ae074402f817307d60f9c001802d19761d6202fc07300020934139826f03e20b4c53b8b6b0966398436a4057976a07e4026c00107d608a2018c03105de00c402f82931476000454d806300be00c41448b9f009a28ec02b882317d9015e036803100be28ec00084f700ae1c5c5b5405785c22292026ca3b00be00c40368a9b02062fcc0268bed00a6015c5f383bb06e61cac03c405780da00c451d805f1536040c5f9804d17da00041f58a7700560162026c053000213dc66583b305122e7c052804d17ce0fec03c81771061013605283b3000213dc02983eb078e29dc5ef80571d0219cc33a8c3d0e8e093412a8b6b026607b40268ab8820700c414a805e80db0b9c018406381e603ac0a9405994762a6c029800107ce2f7c74281848063017c51d807300022ed401885b50206018c108821f16d62fb43c185cf0bb229dc5f98be700b201b454d829f173e15c42ae8dbb1afd01b63c185b500e6014c05083fb019a1a0c36882d900da15c2031c10300622ed402f8a3b000208e454d81eb055a2fcc2da80630bd20a7c5da8001173e361c1214239820600c42da8bb5147601cc078823917e60b6c36a86d10cee1a0c1338bed1cf21d4a133c053000217645f383fb00f203341db80a1105d08e607880530b6a01cc00085d10b9e2f9c5f683bb00f219e436b82da83d703dc07e815394ee0fac5f3410380be07ac0fc8031176a017c51d8001153603c40818bed02a62fcc2f4820587ce1d4a0e5c35d037d054e54d8bb501e20814081c1f90002173c0a98bf280632ed402f8a3b00622fb410f82a902060ab45f985bf113d040e1548bb5147600c45f6821f00be000454d80f102062fcc2df87530fd2072c1f3812c82072ed40788053043e01cc29182a105562e7c0528103176a01cc00085030f06056c53b823907f2099a154c05f03d62ed451d803117da087c0398a9b01e20aa45f9850d0b7e1d4c16d86d50da21c6438382c317ce0eec1fd859b1b590b0e1f3800085532ed451d8a9b01e200c4102805e84cf199c630424b976a01cc0008b9f014a033434186d105a60fac2b84205976a2fb410f8073054211d4081c64516d61c9c1b74031976a28ec38f805f176a28ec081803117ce03f410281eb00bd08165da8bf317ce170400084f70a3a2a6c1fd8153113630642aa403180622a6c0f5c2a906fd00c60818bf3000213dc28e8bb500e603c40a98555006219e436b824b05a5054e113837f053a2ed40398b9f0c8a368a02fc15305de054c2da8b89147601cc0008bb5040a07ac5f6805f17e6392c35f86d105b603dc165405f971228ec0a98bb503d62fb428782050b6a015403980010ba22f9c07e860d1536017c0f841eb840a01cc00085cf0bb22fcc1328be682a72e2451d800102a607ac1338bed041a0b0c5f982c515360a345cf82c70597072c53b42c7841a1a3c1df87b916d6093461c86ba858b083402a8da904da1b045f3867901e60eec03c42c3853628ec1068055153609ec5f380f307763af403c427b80020fac53b8a3b01d60834000833707ce3a12133c1eb17120c54133427180021e0c13c8c7916d6012c4208bde84cf07ac0a98b8914762a6c1338bf304e22f9c40b83fb01e601540008db50d8219e43448079019a0edc347882e84e3205c136c00107d629dc075868f00aa36d436086790d123a0406683b307f22ca4093843c84cf00040f581530ce2306c28b855f0b660b84707817283d7054c5c48a3b00e600045da820503d62fcc2888e4b04ca1b0c5f3870904ce2fb42df882904da13842808e851b59099e5da820500aa01cc00084f704ce09b6000824b87d608e6125800083d72e240a981eb14762ed4102805500e6000411c8bed0a1e017c1368be701fa17241dd82dd1b3601e2136c20500aa01cc000826783e203dc121c3eb14ed07c662f81f080bf0a9c322805f0ae1)) (q (ReplayFast.packedGroup 6 0x168436d4103866a0b045d24101849a1e3c71a856280af0e0c1a4805681ff363c1b2862c81f7122c6548ddb02f5033e0ab855719fe05ea057c01100fe00440678849019224941ab80af193e2202057c7cb0f9202ba067c0110192249430e80cf02962202067c011019224941ab833f02ce2484329835d0e96336419e833b04820c1c07d81af06f6033c40940fb86ba1cc2070c07311f5033e1648bb6819b0ac4174835d0bfd032e30a88b6819301cc0648c81027d032600888f280ff01cc479405796320dd43be821d167901360148b3e8033177c3164011802235f46ae84851ac200b4039804d00321d5c39b80111afa357400c8073100500660268073002212146b0802d1aba00643d48737002201cc6ae84851ac2239400cc07f009a01cc00884851ac212a42078cbf0df63574197805703220e7406681db063218841fe863f0c7a124c0168485093e032400c84d107621cec0ba82df047d03260648df30692032c0ca40cd809a004424280731ac200b46ae832f0f4a1cdc039832f0022357446d407f80e600442428cbf1aba1a94475404d80e600442428d61197e33bc6ae8d7d019a013403f87fb06b62012066c073002212146b08cef1aba03344328ccf11cd033619780111aba33bc2428cbf1ac212a420780cd00e6015c0c8839d068a0324039886d032a1aac37e8c8311b5015e0088d5d19de01cc3bd886b08ae015a066c07311f221a446c88e301923434065c6ab0dfa320a008c7f50021029603988e480eb01cc47b403380e621aa008c32f090632346b0816d006606cc1bd834106ee01d43ed802d0022213440f884f069a20f203ac033014a0cbc241816d03660d0440384770952103c6b087e506aa01d409f86a90c2e0d1c3168e090a560e3c1de83a510150296241816d00660ddc646832f1ac200b41bd8011014a01c423b848302da0d040d984a9081e3584646833f019a032c0a7813f0c2e3824227862d071e22c429583c2819721d444383ff0b3218741ab896f01950336442813f0c2e113c0b48912819702ec06540a5890605b41a081b309523584646832f12120cfc2078871029e059c47e80c91a0e30bc07f40598c2e04fa019c48302da06f401980731902120c6b0802d06c61eac6f94033890612a42078d61191a0cbc0198073106620d441b8361107500ce0668611090635841978073019e016401987fb0ca2201202cc07308a20ffc24184a9081e0cbc16480bb014a237402c816a814b0cbc24184a9081e11441ff80bb059201cc6b0861d01c201c4052810111be1a342cc835712e1038630e807311a616641ab86590e961a8c0c68c1111a9033e03984830952103c6b08c8d065e01fc47c88d911c611dc03881510c3a1b9c22c40cd819a01cc41c40cd80e6120c254840f1ac20cbc40188e511b611dc03888ed0c2e31fc316861b0a56054422c40cb85920762052c073068a39341ce813d05920db203cc79119b901b60308c2280c710cc1fb405f9a8e077202cc13d079e23ba02bc07310cd013603987e0806701cc3fc400383420382000c0311476000c019804d051a2e7c02c8bed00ae2fcc00083050526041c5c482c714ed000602b8bf300060004026828d173e28ec13c827714ee2dac1df866c80b3000c000804d051a2e7c019803114760a4c5c4805717e601645f3827114ee0efc5b582770efe374a02cc05717e6000c0268293171200041468b9f006600c451d83eb022629dc18283bf04ee2daa02bc003053601360018031147601cc54d805717ce01345f683bb00be2fcc1fd85bd00b1017e14a8b89041a08ea026ca3b1536013401880730ffe015c5f38a9b00be2fcc1fd8003006201cc72e806317120a444468bd706ae239a031c073006200cc44888171475017e51d800315360134019803100e6000402f827705c619a43f3405f8a2e19c42af81731cce0a642d940579476000c54d804d006600c4039800100ae017c18282190fcd015e51d800300020fac53b802b15360134019803100ae2fcc02f8305049a09a45cf87470cfa2d6a02fc69b0005015e0198003006228ec039800100ae0c143f382770cd1015e2178670806728ec0018033009a2a6c074803100e6000402b8be70e8603e45948a77038a070c0cc8279014e33fc29c4057800200c403983eb14ee02ec71f404d80c60002019c033000600c4039804d17ce017c5f9805716d608c45f685bd0efe200202bc00300660a345cf803100e6015c3ff405f80660a6c001405780e60bd40838587073901360018033022601cc01887fe8067000c0188a3b00e62a6c0198b8904562fb40268bf300ae2f9c2de83bb07f6016646c8c1911c5015e0018033171208ac5f6822316d628ec01781f900b101360018537006707e40198bed1476013411d8be6809b09ec54d403394762a6c02981f9000600c41188b6b005e01345f3803317e60fec6d486c10cf21a2403b80cf02c22ca40c781c080672a6c001819d009a2f9c51d800304622dac017800100a607e4018803314ee0fb45ef83b70f750136001823116d600040fc803114760fac1368a7717e60674019c07304aa38fa001cbb514761c7c00180310bc1000e5da8a3b000207ac001803317ce2ed45f685c9006201cc51d83bb07aa2362001c00303f20134113829f16d62ed401880730c8a36443938001038e0fb45ef404d8066) (q (ReplayFast.packedGroup 6 0x8c6ea80870061034606080d0848704ec0ab423f97c62d8c12e8bac819315ac0d54013802603220c7c013031d000e009800282ef004c0bb42138026084a110c0130441059600981648477004c42c423980261c7211bc0130fbd08b600982be8287004c0a142298026189210fc0130d2908760098cc68433004c272409f8026027a10bc0131aa108460098546841b004c29742058026314a0fec013066507ee0098c0c83ef004c2b341f3802634120f8c0131be507be0098d0081a3004c06841eb802616aa0f1c013095907860098cae83bf004c64741dd80261cfa0e9c013198107260098c0a8357004c26f40278026009a0c6c3f5023e0fba0a3c1170e2104fe5b287c3175d04f60dd828f1af1044646b88e1082223c206bc1471605032e4d289a904a2251a062c4f5007a085c1da8d471d1902f613a82231bb90106020876b0412063204ac0130252165426b855f0e39021e0088648805300a459a406f83a207347198d3702cd00b61408b4b02cd009663b87348043056c0a987fd03d9006e009864f1d36120c28c4013803600b421084dd0026009406580bc8037006c01080868037323401081ab003601cc3b3401b804201bc00d813d071201cc22587ac80df01cc3ac401b8036004c0d580d7012a008403987b30f1a01bc06240d7804206ac01680130036035c04b84870aa60444211808681af008403987b307a603160438021035600b41c48013004a1e8c1d3814d0f4e105c20e89fe8043008c0098021018a059c26381d3027e073c17380d6827f0724011838909aa131c2ca8889027d074e01180130042009400d8de081af07b406b837b0649073e02c8186835705a40e781ad0356021a0e7c1dd03a606e40118167039e0d042c5875e83bb074c0dc87ca83a7074c0e140d782ce06ec06b8d7883a7073c0e941d9891607ba0c3c1870506059a0e9c02d07120e3475341cf891600b40098021018a008c0e981cf035a021a0e9c01300420314011848b005a12c404341cf9ac2070a0e5c30b02810726016841f0b5210120e3c3eb095106ee1428d5b02cd067621c8e6282cf0ffc039839d033a1e6c02c816719ee06ec6bd803083770e24282834e833b06744448166836b01641c241a5838a06920cec13f00e60e720ccc0bf07b9052e5dc8bbf180217245fe414789b22bc2085c123021602f46a8411d8052142a06bc28f051a035a01bcbf1006e2daa07dcacd167e098452c40238046051c08e814b09fe24943cc80fa830b10d4230414b828e008c0dd814a828f10c402c802306fa051a0c0c5970305051e01187e3037606d42008881124a212438186af0ea22494440835912420e5432a8e731221032e06f87ec804710c401140af9116056a02bcccf124501065be8a21042a2d22011c05705e606046b2802310c2153c0cc84250059008e0a3818100ae0bcc0c281b31aca071c241819d00b2008c06580411ad602ba0c0c1c700ae0bcc0c041c78d4a04fa0c0ce0703963592057c0af065e3382057c60509060784008849f05e637dc11b8629053a17ec05740cb8906067406582f30022078408481570612009426f8247015f11cc14040419ad6015c0f082f3008213cc0c080ae8343170c5d7419d8a8239ba088c38b07120f32020c05703c204cc088804119c211243cf41998c3e153c457857d1c36178c0f183aa827304cc09c8110831f063c23883af0e5d063e1ef840d0932216202bc18f00ae22840d988530332333c4514199802210020c7c0590eb6063a0cac61718fe18b43118776831f063c170805703720dfc3ed826b059e3234426418f831e015c0d5875b1091064631184871cd9063e20080fb124906360fe8a1c80af0b8402b818580220e1202bc8a105c2015a0bcc18502f23a1c23f418582f228740fd8a2082f328a47438b56828f277421f847d03e6185c224862d028e322c28d876302b505de513862d1a52331a020c043008204ca0bac1d3039a04420b6c1cd09b618440ad400386ba000a0b5c6450c0e35d20b4c05916510586054817882b701646b8415780b217ca0a9c0590cdd0546243881a8047016401140d981b200120a7c059114d052e0088e30828f187c301414580b239220a0c059064504ce02c832682230164190410980b20c7a081c63906d5040602c89d881ff39ac1cc408986ba0222077c0590cad033e00887c0819b188c67340c986be37c2057c05903d20c9c023827e8103154c1ea4059802201641a0807301de021c30888e903e631fc30f86231a350166008807f0022032449280af067e059c1778081019a0ddc02c81ab11020d642a181830482165c09f82b7192a051c68f8319049d01660668377002202bc19f808102ce204c17780c9124a21241ab81031142016445440cd802202bc19f808105de032449281670f961f240668849019e03ee6678880819f0d740ab80030f42051406780fa819b004419f808102ce204c05d80c9124a03344408703027e1a9c3518c1103190336008833f0102059c40980bb0f961f24064892506ba000c006835714a233fc0b78aab141e058c5884081802202bc3e587c9019a020442440cd8022032449280af067e0334440813f1cfa0b344888905074a11dc2c840fb82f6010c08040d38b1a030c21a8d12810f01cc3d8408185de122c04381b50282020407f80fb1b86151401380d30fbe) (ReplayFast.packedGroup 6 0x9e416f81cd1abd01b6024817c804b09f41fb401f801a07b2009c483003e004c01287f503b6007c64684830326124c24b8095184e185c30a85f7013e08b4145806d1c5e09dc06740958c4218f431f81f30c6500960ed801f004a181430a8734804b00941508c27090605943fa81db003e18843308d0906c601b631f84a303c205c406640258906188431981db0a0e007c15084830952309c01281650fea004430b8605063a01b40d586ad0322125c61f809505ae0fd204ac1db003e141c302801109061fd40b28025184e12a4150831d00da06ac106851706c6128c28d851d030e01240de815902aa1f1c013406d841a132c31f80e70472065c06a806d030e01240de81fd02fd009624181c70022025404e8271004a120c613862102ca1fd400f84a30c6607c415282130a36066c0b8c1bd02aa05c40ab409d804a120c04a862118ee05943fa801f191a0044251863305da18dc31e863f03a608440f9851d032a07a404e825900e622642c182cf144a08245d142ed803e120c31086330d5a076c684855f03c107ae5d58a25175e28145b840258cb6120c00f84430c42009204ac4830c4231dc0ed801f191a07ac04a416585da007e19781d1039a120c008801f00de071c016401f8d3e32342418011003e01cc3da401f89ae07440e6801f09a21324310802319ca025439d816503760bfc16c41fb82da07ea179c56b0bc50bb6241801285ab07b400682ae8573016415c40ef89fa03ba15cc945061a269a156c2270501001e02c8006854301644eb427b80b225d209dc02300621b946af4137827604dc0a0426d8996130413642738b8616f45f7426d88fa081a133c0870f0d095e08684c309a60082127c285093905262348465088a0522034c45f08c601a2122c873152d086e10d8a3e82f715940d7403f807e011c0bd423b815605ba114c3a30815039e31f80e6840f05d41274205840e1dd205bc0b7004501b60e8806c835f043401140ef82ea03ba0b2c05902c906a66bc8272833f26944d3825313a1059e0c382c50059016e1ec805a82bb01cc46d414980d2009a098ca5f0589044617180b5098637ba085c9a513a2095c4bf40c9946e289412e8a1880f3296459f825f160501b628b80c880b7016c03c809680b7016c03640e7894615a468440db8b762ff2069c8e1082a1ffa068c0730221030e0f58ce4817314b42e6409b8ad60432044c50304dd02160008299176901fe02c8bf2800715e4001807f00bb15e402c805d039a1844324864f0c7218ec28182670002086416e408399761e0c22640618b922fb2001c1cd035e008c1ae800305da0344044405d839a129421a80db00ba09ec13a82a101a60b5406182f50a1204b403080e70216020c0488233040a11143708c3f02ce15a405c813080c3036c21a805d04f6030c09682d503520a8428482f5039a12940428851187e026c102806102920f6c098c21d062d021602e8275018609ec02c8187048a036c21a805d04f6030c1508397055a09d402c818705ea034c0e682a50475017606d843500ba16240988085025a3874627827d028a0bca042c05d0262073421a858901b60bd40be815d0a12021431c81e30a7a16b41e0408580ba057421a858901b604c417a817d07ca07340cc820504da05140428c3e82bb10d402e858901b604c417a817d039a0664102815d022a0fbc6a583db025e04c40e681df0a7a0ae41e0417d84fa07b402c8d4b1c3d04c62c48435060209f41fb8d4b1c5e04be02c864c80bb0bc406d8435039a05f40d780ed025e04c402e815c82fb15e403f415d886a036c17a81cd02ba067c13e82e502f9017602e822882bb10d409780bf02b90bde2a785e485eb0124021812c82bb03b40ae42f3812230fa172c50303da09d215cc53d1c0909b6252870f04d307340138229009e0fc2104c20916e10936038824c84a30ae415d82b704d10936039825104da099447b424b849a092a171c24d0a7500861268020830b09346324095849a02520b3c18502cd05260a481668047008c0b3416b849a05aa069c0d302cd0b86126848882530934094416f849a05ba16fc24d1aed0016126800485bb09346ea42db849a37720b0c24d02c102de12680b685b3093467f42d588da059a067c0cf02cd0b4e12687f2859b11440b340d9849a0362044c24d01110b2e1268606858f09346ab42c5849a34aa161c24d06a50afe126854a856f093432f42b1849a32e2082c24d02090abe1268e34855b0cc40b342a9849a1e5a150c4bf02cd05ce12681728533093470140ef849a03ba143c24d0d250a16126856c850709346eb4281849a377a13fc24d1a3d054e126815284fb093461c40b5849a02d213bc27702cd07a60f4816684d309a40b34245848a059a0f6c24d03d909ee17e816684f30b940b342758b1a059a139c28702cd09c613f816684df09342ca426d80e20962135c6ef02cd099e2c9816684cb2334008860f0ef2222212cc07311d5030e061816680e3094464e8071102a1d840fd40719aba008c0b380bb193a004453b832f091228ec12c884d00e2242212cc02302ce004464e80bb14ee35dc0fd42519242015e02b83490df20d5c491405784a221fc48a882700ad094641580590d95093e10e86308497045c0b740878c22021a123ca63140a29ea043c0231c2e140c04386390041021e02c8e170a06)))) (q (q (ReplayFast.packedGroup 6 0xdae02c85a6847f016411f413d80b204f209fc059027d006e02c801a80df0164037406580b201921b4c0590bdd0d9e02c84288073016401c436580b22d420d4c0590351091602c824486c701646b9436180b229821adc05916890d6602c8a7086af01645c2435580b22dfa1a9c05914d90d3e02c8a90869b01645e3434780b22f421a2c05917bd0d0e02c8a30868301645ca433f80b22eaa19ec05917810cee02c8b1c866f01645ed433580b22e02199c05917b10cc602c864e864f0164325432580b22a4a191c05917b90c8602c8be4863f01645d9431b80b228e218cc05917d50c5e02c8a74862b016454c431180b22f52187c05917990c3602c8b24861701645c3430980b22daa183c05916d10c1602c8a5a85ff01645b042fd80b22d7a0ddc05903750be602c8a1885eb01645ac402d80b200b2179c05915650bc602c8aa885df01644e642ed80b22ad2175c05912ed0b6e02c8ba0859f016451742c780b22eba158c05917950a9602c8b26854701645b8429380b22eb2148c05917050a1e02c89f4850701645b1427980b22ada13bc059150d096602c8b768467016456b422580b22de20fac059143d06fe02c8a0c82ef01645e4417380b228920b7c059152905ae02c8a8482ab0164547414b80b228fa09dc059172d04e602c8b92820b016451140f580b227ea077c0591519031602c8a82815f0164515409d80b22e22042c0591535018612e8152806f01645c982531745008631680ef0626008201ac17f004500c601b8035006201640118e6902a500c602c8035004600dc267815505ae0e1408a8030806f00dc01a802300c205fc17380b680c3016401b803500460a3c00c815300622fcc1418bed0b6e093201bc059006a008c75080370156092c018403580c2021401a8059004600c44ec89d70276045c0b786e507da0fac0548b6b17be07cc2b08bcf018a2fb42ed82b0806b016404280610046159437a828f003202241588bed006a2fca042c05900c2008c04280af03a2159437a82af1aea005400685030f0e07b40a782a5053a17a411e842d086a027404b40e380b22ed436c8a76815f016404280230bde19143c1804907d60e140828031176a2a6c5f68be7044a02ba042c05900c2008c0b980e30bde19143c18049070a089c04240e380b2008c37a8d75050600c2057c05906ce03d2030c0590b1e008c057816b010e162412680e307d60182042c1050569018602c8023006202145f3823300c1038e02c8589049a163c01180af02d607340ad808703ea0dfc1c285ef055e0a94071813902ee17e40a5417780b2008c057816b010e08cc018413980b2008c0b5837f0bde02d41ae808703ca0e140df8cf30272024c2cf40af80b20af42c7858900460214057415b80b2078c0ad86090c91056e02c81e30392192a057c0590c2202ba09cc059006104ce02c861104b215fc0ad83ed111204e40ba813302ee391a0adc05902b509d603988e08437016410d415b9abe056a138c4870a7e31a2135c3d90b5d097e02c8b1e84b30164750815a84af01646af415b8c220164135863902b5081602c880904e905260e8824f0546052207acb8901ea0812121c059147508e602c8bb4846f016402482a7005901ee42a81ec80ef36d436086790aba015403d80770826105c35e422d809609fa109c3fb106108461db8bf91d01083e0b08c1e841b32343c3420980b21d3a100c0591ae904d602c813480d3041c08b806883fb01644e541f380b22f9a0f8c0590a4a2a2a0f4c0591641076e02c84ce83b3016475041c78616134c086418780b200da0bfc059041d000602c80008043061c00c8059030e071c0a084fd004205fc1434021838e13f4243862f0c3e00820c3c059038e13f40f6800d04ae061a0e3c231037b01640aa418d87b606320d5c12700990696126819b833630045ff85bb177506860e080030389066e6018bbd0b6e17145df4197843a18ba0cac10d0c8202d463a419385e6061a0c8c483038d0046008803682ab05545da417f898a13342aa417d87b6212a028c57f00a2184410c417182e2171c0d0417197c217145d64165887630fa0aec49b091e125415b415980321792098c2a1026105560aa815780b229da0aac25f02a701645f840d380e6034a085c0190bed04260e681d10059039e052841102b903363ff80590eae200c308801a8087010c34e409589360ada00ccc8d00b209e404a80190986161406687291d41033600c809500b20bbc2c282eb0bc206ec14485450401025600c85070a4100fe5f68bdf1712281451d403594ee357c5b5828d051200d42748a9b1a722e2200cc09505e209e417580190c2e033416d803f057e391c0ab403f819a323413c82eb05b6016413c82ef05e23a84145828d0156308416c803f0212090c17c40cd80b209e4066803681ab070c24840cf838a1242066cc8d00b20bc413c82ef05d609f416e831d07ee177c0ec874e813f0afc0ab401984f20bac0a980190bea008200cc2eb04f2025400c809f0156095a00cc019012a016413c82eb07ee09f401b409f85d609e4080805905e20b6c099810b058d025604a81d1051215942e985db1a4a3a6c237821d0a52078204ac5db08de3a6c69280950ba6016417882ef191a15ec10e8d8f0c6607840e284630a520a4c148888d034a371c58d409d891608da04ac05905e2) (q (ReplayFast.packedGroup 6 0xfa409f4037802e001403082d7033d005603080170092001416282d704fe297c0a98061000e0fa40828005019a07c40788017002a00dc15184fd0212011407281f7056901161898158802b018409f81ea800f0014066815300c200240538007058a09fc0b380c9009608dc07e833f063e0d4414f86e902f215bc1514007800e0ecc0308005019a00240538153052628f4160825305b204ec17682a706420a7c14880551c961b0433c84b902ed001e0308005019a002405380a3000e0b1411f4007800a001c06680610012029c07e82c50191001e066800900c208b403b400582a601840968007002a093402c80c1017e011427d8e9502a6016406d85170212050c30b80d902c200141498253013604ea022c12d002a0114051416183c6191a00ac007065e0002003c12d00c20054022800702c2028a082c17304a604120b0c0d10aa20a02096c43502f901860de836900c205c4096817d00c104b60c4806102c204b415385e882e305c4096418b99aa00020c4c06102e204b42ec817d886600020b8c0b1055d0186066806102e105d6142812e82e302ec143416187ce17640b8413f81d2034409f83eb02a603241298160827f03a40688175000205f405383eb065e054c051825d058a04fa0bec175000203c41a7816f077205ee19780a282eb03440b8c42d06d6028a0b4c3e9007d05963ea81be829b05cc0a682c682c30b5c082415f897a0d620adc16f07720d3a087c10f02d1056619582da81b7036c2e385b9063d036e06d8292827f032409f83b905fd053e07a827703fe05aa0a6c3b9067d021e043836a829330cc0b240cd80e60332040c0730101039e0d68e40800b001407340cd800a0332069c00501a5033e00280ce81ab001406a40e1800a038203ac00500e9029600280a4806700140194141800a070a085c005021503de00281c0810300144324071800a23ca01ac00511d900b60028838802b006401683ed040200b42bd807104fa153c17d8014805b006401a8c8d005a344c0d4842d0a12013c1d0800503521a940d08078805b00d400c8081028203dc016414180320fa42f340f78152026a040c27d07d2006417b85a105c600640ed4071839a074403881cd03a20762038c3ed04ad00d607b8035054204041f1403581ee00d400c8204806b03dc1f38071006a0c04040854f1cf102062468081187e073417d88a90d2e0772040c091010100d607b8035187e07342bd8220806b03dc28083e700e232341cb80a3006a08c414c8d25000a0c7422384f9028100d60e680350c161c1410f4035991a325401a4141838a2cf450b83bb166d03de07b8019037901c600c80708253121c5b3407184fa01c407bc0f707da0fa409481cd0a1209f40a0814903c6074c00c848d09260bdc2b486410a9e081a0a4c5a5025209f429e83e907da05620a0c2fb025303dc1f68019005a02ac14240f785420f94080849c81cb17c42fa814081a304d41e880a28197125c19340b7800a069c0d140b5800a09d200dc61102ea006a051c073000a028c3d280b50c22006a05ac00511b5028e002807311ad027e00281c4812f00142f08005012e001403982651125025e0398898810f17640224077852605cc1db833e80e308140d44061847203dc0ab4045868a090c1db81f2806b00141044031800a062a013c11b02d1008e00280d080430d0403b8334800b00c464e8004801f0cb41948258800f081400b4005801e001401181d9000e02ac002802305b2027a003c00f000d00762618634801f001400e80310042008c12b8c8d0aca003a010c1fb0061007e02283e2803b0644018401784720184184400f9d3609ba003c023030e00160188005000e02dc011800f010e08340108017041a0434261817d03d9005631686330c460782003c0050046001c27e81ed001e00340bd82810379001e0078005002a001c00e82e5001a05ea003c267004618b428381ed001a001c2b581a4803b008c0c9862d000e005e283801e802b0b5c007c00f191a00c2007c031002a001404380230a0607b4007800d025202240b4849f0366120c197873b08ce06242b04015800a02dc01a4007835e073a002c005029e00c40f281e705ce06d40dc849f06be0d74011832f191a05c403884a7016a025c051829d047a001c00a801703120522003c03106be0cbc24f835d039a008c00382b907ea30fc42e8027003a050a013c027049206540cb4007893e07340bd820d003a21740ad814d02be001c28d40a380460b9c0028368812f028c04b80170312039406581cf1b921ce42b0851f0b65039615782b9049d02d61f080b5039d01c6018832f03ca0b9c01188cd01ca02d41b44005829e00c40f281e705ce06d40dc849f06be0d74011816104fe0b1400282bf015a057c1978c8d05c201c41818e470742066c25483ef08b6117416986430c72072a0cdcc8d05ae127c25383eb083a067c0cd82270a36083c15a419b847a0aac0cd43038606114a0b8cd61083a0f6423c80e480b301640b8405180b201420c9c0590325062e02c818a86eb016423d403f80b200fa084c05902110b4602c82d083d701640f5406780b2019a067c059019d035602c80d484b7016412d419f80b2067a1b9c05910f90dc602c887884e70164139400980b20022064c05901910dbe02c887686db0164431416780b2059a165c0590595) (ReplayFast.packedGroup 6 0x9c08581f9045600241a182f9063607d401e84f5051a36dc07a4009800a009c085822b000e000401b828b00120c3c185832d06210026085822b0516002417a835b065a0bf2004c10b03f208ac146800907d6054c277802f001636dc085828b045608941aa810b0456003c15f80ab038d002e017834f04ee13d46f28db48013033405582d9001200e4199828305220c8419284f51b6d0026079816b062a0d3c4208276800f000401b800506120764003831b0646002408d830c801313d4017810b03f20fac0058320800f07641848001006e00240038037068600f427a8005002a042c0fc822b015e07d46db804a802b0004002811b037d00261848037000a00540688009004e00bc08581f90456018c00e8333052213d402a8da518d63a2a00ec02f00c6058c010802f09ea002e1db805e8013076401b801501a2002c0008005003a009c0158047076e00240514047864a0bb405382d88057033407982ef03fa0bb416c80a902660aa2013c001004e001200ec33305e6007408d833a803b011c06680f304fe0d3a00ac1d907d60002003c3eb01a1000601b8243000201ac00e802b02ae014c00a82ff02d6001c02c80d106c613dc0248375076e028410986870dda0e4202cc0150002001c0ab824300a605ac07580cd00b20012003c01d02ae090c0298001002a05ac07580cd000a00ac030824d0ae60af412082630d9e1ccc1748007012d01860ab824300a6000400a816b01d6033401b82ff003a0a0c1db818b014500560308015012d018e0bb834d061e21041124015802a018c02981570486001406680eb05120a2c13b80ef065a0552030c06300a6055c00e8243006e0004035800503f207fc0eb810b05120a3c0a78335061602840be80610521018e0ab82550486018c10a813880c7055c12180530002086c07580cd04aa00dc1a084f500d60014108836300b3049c7604053800200141468256809304cc0c2402b848600dc000806b000a054c0dd802b00b21d941db8053051a026c024405382a606ec02980f906a21bb438083b70832021a02cc001048600140ab8059037603340758053851a0dc2024c37100a60c140dd815305120a3c1b0804903fe149c6da402b86a6098417f401d8002061c005c037003a0012000c037000a0004005801d8bba176c068400b82ae001401b8243001600040158063003a08c40c5810a803b08c4085801d011218440328113024e0312031c037000a034403180670226056a033c0bb0199018e031810b03f2019c19a827706ae139c14d869906161bc42868a4680cf042c0fc805500fa01ec0b782b105360a5c18c8db50d8219e425c8067062609e203ec055021607e43868a050d8202741a7834d0cf20d0414b84b9068e0bcc18983390679018e0748113069e05bc15982768057090c0058037000a03ac066802b01a2049c031823301d60f5c0f44063800a033401b807d01a100ae12180eb019a05f4000824301d60334063812b00c6002c04081f3000a15cc0ea8037057a00ac03f4081800a04040008503046207b415081cd006e061443785171976121c061839b183d00ae07580cd0142031c015859704260fec15d8e5d0d0e1a2c1a486ed0dba021428880b50102301435386af0d9e1d4413186530b3902d60d880b4810b0cd41db839080c70004281800505d20b52003c40f085e02e405140018016090c01b800502a605fc00080d1000e018c06480db00fa021206dc243001600dc000800502a605fc068800700c603241a9807d013903260648353066a0cdc04e80e907ad032604280e9024e091c0f482b304650216085828f051a021418b814b06b20d842db80530191021614680cd00f603ac0424063806e0004068817f0016090c0028063014610dc066828d02ae01ec075834f010b281413b4063800205fc0028243006e018c1a98085013b0334075828d069d021601b80d1000a01f6093816480c700dc000817f048600141dc835900c601ee06680eb051a05ba000c17f02a6002c002823102160a3c00085df02ae027403f81f300fa043c0424001800a08c4085803700c60002005c00504460a24085800b03560014111803701a213f403d4061876e1a14109400b800a088c28181ed001600dc0308005044600640858127012e093421780a30a5a1e740f440619b960342025c0f5052e0cb41674037848600dc0258156806f018406680eb006e00141468084806f00dc025817e819315640fc87c507f210f42a9815e813703cc07c814a8097026c002806107d2012c01b8c21019a0dcc1b680f304fe091204dc005003200041978303187d01860028019006e001412680610096047c08d80010292026c27d83e50695026e0a98365051e0db42e1836e810f0a3c024404f84fa013c2848231025e18ec094820680ef000419785cb187d01860028045049a00dc0a98005027a01242dc876500b3049c07d4049862e0984183404585d209f201bc00707ce2344000401585d20012004c4810001001e00c800580c200141f680090002120c37f80068013001c0028087033a028a003c00500c203340038009014e0b141028001000e005403b817a802b0334164824c800f00141f58060800b00140228061002e040401b8015055a05340518007085a10ac0004045800e0fa4030400580c2005c0808037002a0ab40038005019a))) (q (ReplayFast.packedGroup 5 0x49400040078012001c004828f049a0ba4008836509fa07b400680208023004c004c289001600a43b2800905d2049402080968013002c0148765003e042c008843d0012033a014c0ab04960002013c14104bd009608582350001008e00582d1002606ea00fc4a102da0f64733801f083a1084011828f05120a2c146840d08ca0eb40128c21031e009c014802b1cbd00a60b6858f03c60942013c16d01aa163c0f182b6804b12840068285056e0c9a011c01f002604ca00fc3d9004604cc00f82e904fa020a00fc3d90046001c099400b804e028c00580cd082e007c646824c80470a3c1468408803f009c051800b019a105c00c80568017006400f8023004a0a3c014800b06ce09cc1264029881e007c0cc802502ea009c01683f7031a1ca2012c023081e007c01380a302660094117802902360474013802b805a013a014c133014604d4627802d025d0096099827d028e0342011c40f003e0664010813304621e140124021850a0c9a00fc58f02da0064013840f003e078c010811b020e12bc13580228043007c010840f0d8e006424b8027004600ac3728076803f00a400f84990042002c00c8027081e0fc4016802b004500b630c8c3e805704cc1478c668043008463840298052007e0008019004e103c08b8121003e309c011401f8942007c65d402989320064013840f005204cc1478c6711a2008a014c0290932163c00c8027081e00ac08d80bd026e09a406c80690fde008a015c499081e01141f840298932123c24a840f14be02cc1f880450265009e01382e9005600a41d481510a7e188c13e8133051e37a2015ce77004e0ecc22185ed0c72040c300812f0002022c090808f0f3e1b94097813302ba0bc417582a500760f8c19d4029881e009c0b681c9001603fa013c40f0032399c46880d3049900860908000803b042c117823107a1005608a800080270004092822f0215003e08d80288017045c000400981260002003c10b045e0002002c07300e2002400580331a5e323403a80070009002e0038c8d00ea002c002c0050149002e004800701c2060420d4009814601cc007802d08ee0024052800b01ba00cc213800701c2037c0c185910b2e08a2007c009014a002c21381b71c81002e00380e10016333c019400b80e6323403a80a3019a105c00480a5019a028c20e80e7005a016c4474009991a01d4002800780e6004c038400581c201cc22080a30e8200d2000c005000200dc003878501a2047c0858223007d001e0028007052a00240028007051e175c0ec84f70091002600080370015001e00480050512001a004c001006e0024005c16901a100260038037000a) (q (ReplayFast.packedGroup 4 0x26003836900030004001823b02da04cc02887828007002400a800704020004001800902462342001c0030012017407b40038006140c00580008007001c00681a90012003c09784970f26313c29a8003086630fc67980f6801f032c00381a907ea14d4016400d802a0026000800d000e005c00480c1017e04640368091009a0a140a28110801b002405f82af0012163c05f8001058605b409987830016085c0768c71006100260038079000e040413d800901ad002e04682dc801315940048503000e01bc15b80990c72190c10c400984b6001e00c800702660044005801305de000408b8009001e004c15081cd002200341018131015a02a46a58509187e00b413681ee802300240038022801f002400380230f0a04ca006c007001a042c00782310265003e004800702fe003c006810b0012001c1f48133085608bc198831d1a92027c026400f801a042c004800700160b441b6801d00860b7c10582a1045e142408083e5015209c40f7400d8012001c005800d001e0b42006c009000e06aa004c0090dca0002004c0070016095c1f581f2800f0034004810b000e1594146828b05120a3c0e8801f0016006c008843d0b1e087471381d10aca163c10e81df18dd004601384a5016e025423487cc801b0094004c00100160024090825e8013) (ReplayFast.packedGroup 1 0xa0b34003800100060b2c0ed40038002001c0de40018006033400380010012159408680b101c5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20793 : (runProg 6 (evenMask 217) (s20793,get4 s20793 0) p20793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h29 h30 h46 h64 h78 h87 h90 h91 h92 h93 h102 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u46 (R u45 (R u14 Z2333 14) 45) 46)
  have u42 := (R u46 (R u45 (R u14 Z2336 14) 45) 46)
  have u62 := (R u46 (R u45 (R u14 Z2339 14) 45) 46)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s20793 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z993,(R Z6764 u16 16),Z993,Z993⟩,⟨(R Z2021 u47 47),(R (R Z7847 u64 64) u128 128),(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R u124 Z2973 124)⟩,⟨⟨Z172,(R (R Z5305 u48 48) u62 62),Z172,Z172⟩,⟨Z1143,(R Z7056 u16 16),Z1143,Z1143⟩,(R u107 Z2273 107),Z3378⟩,⟨⟨(R Z379 u16 16),(R (R Z5805 u42 42) u62 62),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1246,(R Z7341 u16 16),Z1246,Z1246⟩,(R u113 Z2554 113),Z3691⟩,⟨⟨(R Z616 u92 92),Z6318,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z7532 u30 30),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R u102 Z2770 102),(R Z4232 u42 42)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4937,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1009,(R (R Z6805 u64 64) u128 128),Z1009,Z1009⟩,(R u102 Z2079 102),(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u1 Z195 1),(R (R Z5410 u48 48) u62 62),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1187 87),(R Z7175 u16 16),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u109 (R u107 Z2419 107) 109),Z3439⟩,⟨⟨Z396,(R (R Z5864 u48 48) u62 62),Z396,Z396⟩,⟨(R (R u90 Z1355 90) u92 92),(R (R Z7365 u16 16) u30 30),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,(R u113 Z2613 113),Z3811⟩,⟨⟨Z773,Z6394,Z773,Z773⟩,⟨Z1781,(R Z7634 u30 30),Z1781,Z1781⟩,(R u87 Z2817 87),Z4356⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5043 u42 42),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,(R Z6901 u16 16),Z1042,Z1042⟩,(R u109 (R u107 Z2139 107) 109),(R Z3153 u93 93)⟩,⟨⟨(R u102 Z286 102),(R Z5492 u62 62),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1213,(R Z7296 u16 16),Z1213,Z1213⟩,(R u113 Z2506 113),Z3505⟩,⟨⟨(R u90 Z488 90),Z6018,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1558 90),Z7399,(R u90 Z1558 90),(R u90 Z1558 90)⟩,(R u124 Z2663 124),Z3866⟩,⟨⟨(R Z826 u78 78),(R Z6558 u92 92),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1862,(R Z7698 u30 30),Z1862,Z1862⟩,Z2850,(R Z4680 u42 42)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5220 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R Z6950 u30 30),Z1114,Z1114⟩,(R u107 Z2229 107),(R Z3262 u128 128)⟩,⟨⟨(R u87 Z340 87),(R Z5769 u48 48),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1229 87),(R Z7320 u16 16),(R u87 Z1229 87),(R u87 Z1229 87)⟩,Z2522,Z3615⟩,⟨⟨Z565,(R Z6198 u30 30),Z565,Z565⟩,⟨Z1608,(R Z7454 u30 30),Z1608,Z1608⟩,(R u113 Z2712 113),Z4034⟩,⟨⟨(R u90 Z920 90),(R (R Z6650 u64 64) u128 128),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u102 Z1972 102),(R Z7782 u30 30),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R Z2887 u128 128),Z4774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z997,(R Z6768 u16 16),Z997,Z997⟩,Z2046,(R u90 Z2979 90)⟩,⟨⟨Z179,Z5317,Z179,Z179⟩,⟨(R u87 Z1175 87),(R Z7098 u30 30),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u107 Z2277 107),Z3388⟩,⟨⟨Z383,(R Z5812 u62 62),Z383,Z383⟩,⟨(R u90 Z1290 90),(R Z7348 u16 16),(R u90 Z1290 90),(R u90 Z1290 90)⟩,(R u113 Z2558 113),Z3722⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z6338,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u102 Z2774 102),(R Z4248 u62 62)⟩⟩,⟨⟨⟨Z35,(R Z4960 u42 42),Z35,Z35⟩,⟨Z1021,(R (R Z6828 u64 64) u128 128),Z1021,Z1021⟩,Z2085,(R u124 Z3080 124)⟩,⟨⟨(R u65 Z225 65),(R Z5467 u42 42),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1191 87),(R (R Z7179 u16 16) u30 30),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R (R Z2482 u110 110) u128 128),Z3463⟩,⟨⟨Z400,Z5958,Z400,Z400⟩,⟨(R u27 Z1361 27),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u27 Z1361 27),(R u27 Z1361 27)⟩,Z2626,Z3818⟩,⟨⟨Z808,(R (R Z6490 u64 64) u128 128),Z808,Z808⟩,⟨(R u107 Z1818 107),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u87 Z2823 87),Z4562⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5049 u48 48) u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1084 87),(R Z6920 u16 16),(R u87 Z1084 87),(R u87 Z1084 87)⟩,(R Z2202 u110 110),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z309,(R Z5498 u42 42),Z309,Z309⟩,⟨Z1217,(R Z7304 u16 16),Z1217,Z1217⟩,(R u113 Z2510 113),Z3521⟩,⟨⟨(R u90 Z501 90),Z6102,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1572,(R (R Z7410 u64 64) u128 128),Z1572,Z1572⟩,(R u124 Z2669 124),Z3881⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6574 u30 30),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1879,(R (R Z7735 u30 30) u92 92),Z1879,Z1879⟩,Z2859,(R (R Z4702 u48 48) u62 62)⟩⟩,⟨⟨⟨Z139,Z5273,Z139,Z139⟩,⟨Z1125,(R Z6973 u30 30),Z1125,Z1125⟩,(R u107 Z2234 107),Z3319⟩,⟨⟨Z353,(R (R Z5774 u42 42) u48 48),Z353,Z353⟩,⟨(R u87 Z1233 87),(R Z7325 u16 16),(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u49 Z2526 49),Z3632⟩,⟨⟨(R Z587 u16 16),Z6218,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1630,(R Z7458 u30 30),Z1630,Z1630⟩,(R u113 Z2719 113),Z4088⟩,⟨⟨(R u90 Z926 90),Z6690,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u102 Z1982 102),(R Z7787 u30 30),(R u102 Z1982 102),(R u102 Z1982 102)⟩,(R Z2891 u128 128),Z4795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4893 u42 42),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1001,(R Z6773 u16 16),Z1001,Z1001⟩,Z2055,(R u124 (R u90 Z2985 90) 124)⟩,⟨⟨Z186,Z5375,Z186,Z186⟩,⟨(R u87 Z1179 87),(R Z7138 u30 30),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u109 Z2322 109),Z3403⟩,⟨⟨Z388,(R (R Z5845 u48 48) u62 62),Z388,Z388⟩,⟨(R u90 Z1340 90),(R (R Z7354 u16 16) u92 92),(R u90 Z1340 90),(R u90 Z1340 90)⟩,(R u49 Z2588 49),Z3769⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z6362 u92 92),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1753 u38 38) u42 42),Z7570,(R (R Z1753 u38 38) u42 42),(R (R Z1753 u38 38) u42 42)⟩,(R u102 Z2779 102),Z4330⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4965,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1028,(R Z6849 u30 30),Z1028,Z1028⟩,(R u102 Z2089 102),(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨(R u65 Z232 65),Z5472,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1195 87),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R Z2486 u128 128),Z3488⟩,⟨⟨Z404,Z5974,Z404,Z404⟩,⟨(R u27 Z1418 27),(R Z7379 u16 16),(R u27 Z1418 27),(R u27 Z1418 27)⟩,(R Z2650 u60 60),Z3826⟩,⟨⟨Z812,Z6506,Z812,Z812⟩,⟨Z1833,(R Z7656 u30 30),Z1833,Z1833⟩,(R u87 Z2833 87),(R Z4572 u48 48)⟩⟩,⟨⟨⟨Z88,Z5193,Z88,Z88⟩,⟨Z1098,(R Z6924 u16 16),Z1098,Z1098⟩,(R u43 Z2214 43),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z328,Z5505,Z328,Z328⟩,⟨Z1221,(R Z7308 u16 16),Z1221,Z1221⟩,(R u113 Z2514 113),Z3545⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z6134 u30 30),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1578 27),(R Z7425 u30 30),(R u27 Z1578 27),(R u27 Z1578 27)⟩,Z2673,Z3886⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6586 u30 30),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1886,(R Z7769 u30 30),Z1886,Z1886⟩,Z2869,Z4718⟩⟩,⟨⟨⟨Z159,(R Z5283 u62 62),Z159,Z159⟩,⟨Z1130,(R Z7004 u30 30),Z1130,Z1130⟩,(R u107 Z2239 107),Z3328⟩,⟨⟨Z359,(R Z5779 u48 48),Z359,Z359⟩,⟨(R u87 Z1237 87),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u87 Z1237 87),(R u87 Z1237 87)⟩,(R u49 Z2530 49),Z3639⟩,⟨⟨Z592,(R Z6236 u16 16),Z592,Z592⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7503 u30 30),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,Z2731,Z4108⟩,⟨⟨(R Z959 u23 23),(R (R Z6710 u64 64) u128 128),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R u102 Z1991 102) u110 110),(R (R (R Z7793 u30 30) u64 64) u128 128),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,(R u113 Z2924 113),(R Z4807 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4903 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,(R Z6784 u30 30),Z1005,Z1005⟩,(R Z2072 u38 38),(R u90 Z2991 90)⟩,⟨⟨Z190,(R Z5380 u62 62),Z190,Z190⟩,⟨(R u87 Z1183 87),(R Z7142 u30 30),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u109 Z2326 109),Z3420⟩,⟨⟨Z392,(R (R Z5856 u42 42) u48 48),Z392,Z392⟩,⟨(R u90 Z1351 90),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R u113 Z2603 113),Z3795⟩,⟨⟨Z755,Z6378,Z755,Z755⟩,⟨(R u102 Z1769 102),(R Z7600 u30 30),(R u102 Z1769 102),(R u102 Z1769 102)⟩,Z2795,(R Z4348 u42 42)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5019 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1037 u92 92),(R Z6853 u30 30),(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z2094,(R u109 Z3137 109)⟩,⟨⟨Z247,Z5477,Z247,Z247⟩,⟨(R u87 Z1199 87),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u49 Z2496 49),Z3496⟩,⟨⟨(R u65 Z440 65),Z5998,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),(R Z7388 u16 16),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R Z2654 u60 60),Z3847⟩,⟨⟨Z822,(R (R Z6530 u64 64) u128 128),Z822,Z822⟩,⟨Z1853,(R (R Z7677 u64 64) u128 128),Z1853,Z1853⟩,Z2843,Z4588⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5215,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1105,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1105,Z1105⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R Z3237 u47 47) u61 61)⟩,⟨⟨Z333,Z5757,Z333,Z333⟩,⟨(R Z1225 u23 23),(R Z7314 u16 16),(R Z1225 u23 23),(R Z1225 u23 23)⟩,(R u113 Z2518 113),Z3575⟩,⟨⟨(R u107 Z547 107),Z6174,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1588 29),(R (R Z7444 u30 30) u92 92),(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u49 Z2682 49),Z4012⟩,⟨⟨(R Z904 u26 26),(R (R (R Z6600 u30 30) u64 64) u128 128),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z7776 u30 30),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,Z2878,(R Z4746 u48 48)⟩⟩,⟨⟨⟨Z164,(R Z5299 u42 42),Z164,Z164⟩,⟨Z1137,(R (R Z7026 u64 64) u128 128),Z1137,Z1137⟩,(R u107 Z2269 107),Z3357⟩,⟨⟨Z366,Z5785,Z366,Z366⟩,⟨Z1241,(R Z7336 u16 16),Z1241,Z1241⟩,(R u113 Z2550 113),Z3660⟩,⟨⟨Z609,Z6294,Z609,Z609⟩,⟨Z1659,(R (R Z7522 u30 30) u92 92),Z1659,Z1659⟩,Z2762,Z4196⟩,⟨⟨Z989,(R Z6732 u16 16),Z989,Z989⟩,⟨Z1996,(R (R Z7836 u64 64) u128 128),Z1996,Z1996⟩,Z2946,Z4859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4866 u62 62),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z994,(R Z6765 u16 16),Z994,Z994⟩,⟨Z2032,(R (R Z7850 u64 64) u128 128),Z2032,Z2032⟩,(R u124 Z2975 124)⟩,⟨⟨Z173,(R Z5306 u48 48),Z173,Z173⟩,⟨Z1145,(R (R Z7059 u16 16) u30 30),Z1145,Z1145⟩,(R u124 (R u107 Z2274 107) 124),Z3382⟩,⟨⟨Z380,(R Z5806 u42 42),Z380,Z380⟩,⟨Z1247,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1247,Z1247⟩,(R u113 Z2555 113),Z3718⟩,⟨⟨(R Z617 u92 92),Z6322,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z7533 u30 30),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,Z2771,(R Z4236 u48 48)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4946 u42 42),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1016,(R Z6809 u30 30),Z1016,Z1016⟩,Z2080,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u1 Z200 1),(R Z5417 u62 62),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1188 87),(R Z7176 u16 16),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u109 (R u107 Z2420 107) 109),Z3452⟩,⟨⟨Z397,(R Z5865 u48 48),Z397,Z397⟩,⟨(R (R u90 Z1356 90) u92 92),(R (R Z7366 u16 16) u30 30),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,(R u113 Z2614 113),Z3813⟩,⟨⟨Z774,(R (R Z6398 u64 64) u128 128),Z774,Z774⟩,⟨Z1784,(R (R Z7643 u30 30) u92 92),Z1784,Z1784⟩,Z2818,Z4366⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5045 u42 42) u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1065 u23 23),(R Z6917 u16 16),(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u109 (R u107 Z2140 107) 109),Z3189⟩,⟨⟨(R u102 Z289 102),(R (R Z5494 u42 42) u48 48),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1214,(R (R Z7297 u16 16) u92 92),Z1214,Z1214⟩,(R u113 Z2507 113),Z3506⟩,⟨⟨(R u90 Z495 90),Z6022,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1560,(R Z7401 u92 92),Z1560,Z1560⟩,Z2664,Z3868⟩,⟨⟨(R Z827 u78 78),(R Z6562 u92 92),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1863,(R Z7700 u30 30),Z1863,Z1863⟩,Z2852,(R (R Z4688 u42 42) u62 62)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5221,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1117 u30 30),(R (R Z6958 u64 64) u128 128),(R Z1117 u30 30),(R Z1117 u30 30)⟩,(R u107 Z2230 107),Z3263⟩,⟨⟨(R u87 Z342 87),Z5770,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1230 87),(R Z7321 u16 16),(R u87 Z1230 87),(R u87 Z1230 87)⟩,(R u49 Z2523 49),Z3616⟩,⟨⟨Z579,Z6202,Z579,Z579⟩,⟨(R u87 Z1618 87),(R Z7455 u30 30),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2713 113),(R Z4044 u62 62)⟩,⟨⟨Z922,Z6678,Z922,Z922⟩,⟨(R u102 Z1975 102),(R Z7783 u30 30),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R Z2888 u128 128),(R Z4778 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4887 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,(R (R Z6769 u16 16) u92 92),Z998,Z998⟩,Z2047,(R u90 Z2982 90)⟩,⟨⟨Z180,(R Z5321 u42 42),Z180,Z180⟩,⟨(R u87 Z1176 87),(R Z7109 u30 30),(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u124 (R u107 Z2278 107) 124),Z3390⟩,⟨⟨Z384,(R Z5816 u62 62),Z384,Z384⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z7351 u16 16),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,Z2575,Z3756⟩,⟨⟨(R u46 (R u14 Z689 14) 46),Z6342,(R u46 (R u14 Z689 14) 46),(R u46 (R u14 Z689 14) 46)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7563 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2775,Z4252⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4961 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1022,(R (R Z6839 u30 30) u92 92),Z1022,Z1022⟩,(R u102 Z2086 102),(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u65 Z226 65),(R Z5468 u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1192 87),(R Z7180 u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R Z2483 u110 110),Z3464⟩,⟨⟨Z401,Z5962,Z401,Z401⟩,⟨(R u27 Z1362 27),(R Z7371 u16 16),(R u27 Z1362 27),(R u27 Z1362 27)⟩,Z2628,Z3821⟩,⟨⟨Z809,(R Z6494 u92 92),Z809,Z809⟩,⟨(R u107 Z1819 107),(R Z7653 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u87 Z2828 87),(R Z4566 u42 42)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5050 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1093 u93 93),(R Z6921 u16 16),(R Z1093 u93 93),(R Z1093 u93 93)⟩,(R Z2203 u110 110),(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R Z321 u23 23),(R (R Z5501 u48 48) u62 62),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1218,(R Z7305 u16 16),Z1218,Z1218⟩,(R u113 Z2511 113),Z3524⟩,⟨⟨(R u90 Z505 90),Z6110,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u29 (R u27 Z1573 27) 29),(R Z7414 u30 30),(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,Z2670,Z3882⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6578 u30 30),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1882,(R (R Z7736 u30 30) u92 92),Z1882,Z1882⟩,(R Z2865 u64 64),(R (R Z4704 u48 48) u62 62)⟩⟩,⟨⟨⟨Z141,(R Z5275 u62 62),Z141,Z141⟩,⟨Z1126,Z6974,Z1126,Z1126⟩,(R u107 Z2235 107),Z3322⟩,⟨⟨Z354,(R Z5775 u42 42),Z354,Z354⟩,⟨(R u87 Z1234 87),(R Z7327 u16 16),(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u49 Z2527 49),Z3633⟩,⟨⟨(R Z588 u16 16),Z6222,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R (R Z7460 u30 30) u64 64) u128 128),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u113 Z2720 113),(R Z4100 u42 42)⟩,⟨⟨(R u90 Z927 90),(R (R Z6698 u64 64) u128 128),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u102 Z1985 102),(R Z7788 u30 30),(R u102 Z1985 102),(R u102 Z1985 102)⟩,(R Z2892 u128 128),(R Z4797 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4896 u48 48) u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,(R Z6774 u16 16),Z1002,Z1002⟩,Z2056,(R u124 Z2986 124)⟩,⟨⟨Z187,(R Z5376 u42 42),Z187,Z187⟩,⟨(R u87 Z1180 87),(R Z7139 u30 30),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u109 Z2323 109),Z3413⟩,⟨⟨Z389,(R Z5848 u62 62),Z389,Z389⟩,⟨(R u90 Z1341 90),(R (R Z7356 u16 16) u92 92),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u49 Z2590 49),Z3774⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z6366 u30 30),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R Z1755 u42 42),(R (R Z7588 u30 30) u92 92),(R Z1755 u42 42),(R Z1755 u42 42)⟩,(R u102 Z2780 102),Z4332⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5012,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,(R Z6850 u30 30),Z1031,Z1031⟩,(R u102 Z2090 102),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩,⟨⟨(R u65 Z237 65),Z5474,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1196 87),(R Z7258 u30 30),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u49 Z2490 49),Z3489⟩,⟨⟨(R u1 Z414 1),Z5986,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1419 27),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u27 Z1419 27),(R u27 Z1419 27)⟩,Z2651,Z3827⟩,⟨⟨Z813,Z6514,Z813,Z813⟩,⟨Z1837,(R Z7657 u30 30),Z1837,Z1837⟩,Z2834,Z4576⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5206 u62 62),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1099,(R Z6925 u16 16),Z1099,Z1099⟩,(R u43 Z2222 43),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u87 Z329 87),Z5754,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1222 u23 23),(R Z7309 u16 16),(R Z1222 u23 23),(R Z1222 u23 23)⟩,(R u113 Z2515 113),Z3546⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z6138,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1579 27),Z7426,(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u124 Z2674 124),Z3974⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6590 u30 30),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1887,(R Z7771 u30 30),Z1887,Z1887⟩,Z2870,(R Z4732 u62 62)⟩⟩,⟨⟨⟨Z160,(R Z5292 u42 42),Z160,Z160⟩,⟨Z1131,(R Z7005 u30 30),Z1131,Z1131⟩,(R u107 Z2240 107),Z3351⟩,⟨⟨Z360,(R (R Z5781 u48 48) u62 62),Z360,Z360⟩,⟨Z1238,(R Z7332 u16 16),Z1238,Z1238⟩,(R u49 Z2531 49),Z3641⟩,⟨⟨Z593,(R Z6250 u16 16),Z593,Z593⟩,⟨(R (R Z1650 u16 16) u64 64),Z7507,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2734,Z4118⟩,⟨⟨(R u87 Z968 87),(R Z6715 u16 16),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R u102 Z1993 102) u110 110),(R (R (R Z7795 u30 30) u64 64) u128 128),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,(R u113 Z2928 113),Z4809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4931 u42 42),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1006,Z6786,Z1006,Z1006⟩,(R u102 Z2076 102),Z2999⟩,⟨⟨Z191,Z5399,Z191,Z191⟩,⟨(R u87 Z1184 87),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u109 Z2327 109),Z3432⟩,⟨⟨Z393,(R (R Z5858 u42 42) u62 62),Z393,Z393⟩,⟨(R u90 Z1352 90),(R (R Z7362 u16 16) u30 30),(R u90 Z1352 90),(R u90 Z1352 90)⟩,(R u113 Z2604 113),Z3799⟩,⟨⟨Z756,Z6382,Z756,Z756⟩,⟨(R u102 Z1770 102),(R Z7601 u30 30),(R u102 Z1770 102),(R u102 Z1770 102)⟩,(R Z2810 u23 23),(R Z4350 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5020,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1038,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1038,Z1038⟩,Z2095,(R u109 Z3139 109)⟩,⟨⟨(R u14 Z261 14),(R Z5479 u62 62),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u87 Z1200 87),(R Z7293 u16 16),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u49 Z2497 49),Z3498⟩,⟨⟨(R u65 Z449 65),Z6002,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R u29 (R Z1489 u13 13) 29) u30 30) u61 61),(R Z7390 u16 16),(R (R (R u29 (R Z1489 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1489 u13 13) 29) u30 30) u61 61)⟩,(R u124 Z2659 124),Z3849⟩,⟨⟨Z823,(R (R Z6534 u30 30) u92 92),Z823,Z823⟩,⟨Z1856,(R (R Z7681 u64 64) u128 128),Z1856,Z1856⟩,Z2844,(R Z4652 u42 42)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5216 u42 42),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1107,(R Z6937 u30 30),Z1107,Z1107⟩,(R u107 Z2226 107),(R Z3258 u128 128)⟩,⟨⟨(R u87 Z334 87),(R Z5759 u62 62),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1226 u23 23),(R Z7315 u16 16),(R Z1226 u23 23),(R Z1226 u23 23)⟩,(R u113 Z2519 113),Z3591⟩,⟨⟨(R u107 Z551 107),Z6178,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1591 27),(R Z7448 u92 92),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u49 Z2688 49),(R Z4026 u42 42)⟩,⟨⟨Z906,Z6618,Z906,Z906⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7777 u30 30),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,Z2879,(R Z4749 u62 62)⟩⟩,⟨⟨⟨Z165,(R (R Z5301 u42 42) u62 62),Z165,Z165⟩,⟨Z1139,(R (R Z7030 u64 64) u128 128),Z1139,Z1139⟩,(R u107 Z2270 107),Z3359⟩,⟨⟨Z369,(R Z5788 u62 62),Z369,Z369⟩,⟨Z1242,(R Z7337 u16 16),Z1242,Z1242⟩,(R u113 Z2551 113),Z3680⟩,⟨⟨(R Z612 u92 92),Z6306,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1665,(R Z7526 u92 92),Z1665,Z1665⟩,(R u102 Z2763 102),Z4214⟩,⟨⟨Z990,(R Z6739 u30 30),Z990,Z990⟩,⟨Z2006,(R (R Z7839 u64 64) u128 128),Z2006,Z2006⟩,(R (R (R Z2968 u26 26) u60 60) u62 62),Z4861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4867,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z995,(R Z6766 u16 16),Z995,Z995⟩,Z2043,(R u124 (R u90 Z2976 90) 124)⟩,⟨⟨Z177,(R Z5308 u62 62),Z177,Z177⟩,⟨Z1146,(R Z7073 u30 30),Z1146,Z1146⟩,(R u107 Z2275 107),Z3384⟩,⟨⟨Z381,(R (R Z5809 u48 48) u62 62),Z381,Z381⟩,⟨Z1253,(R (R Z7344 u16 16) u30 30),Z1253,Z1253⟩,(R u113 Z2556 113),Z3719⟩,⟨⟨(R u109 Z657 109),Z6330,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z7534 u30 30),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,(R u102 Z2772 102),Z4240⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4947 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,(R Z6820 u30 30),Z1018,Z1018⟩,Z2083,(R u107 Z3037 107)⟩,⟨⟨(R u1 Z206 1),Z5464,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1189 87),(R Z7177 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u109 (R u107 Z2421 107) 109),Z3460⟩,⟨⟨Z398,(R (R Z5868 u48 48) u62 62),Z398,Z398⟩,⟨(R (R u90 Z1357 90) u92 92),(R (R Z7367 u16 16) u30 30),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,(R u113 Z2616 113),Z3816⟩,⟨⟨Z775,(R (R Z6446 u64 64) u128 128),Z775,Z775⟩,⟨(R u43 Z1789 43),(R Z7644 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u87 Z2820 87),Z4554⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5046 u42 42),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1071 87),(R Z6918 u16 16),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u109 (R u107 Z2141 107) 109),Z3202⟩,⟨⟨(R Z294 u78 78),(R Z5495 u42 42),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1215,(R (R Z7298 u16 16) u30 30),Z1215,Z1215⟩,(R u113 Z2508 113),Z3517⟩,⟨⟨(R u90 Z499 90),(R Z6066 u30 30),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1563 90),(R Z7402 u30 30),(R u90 Z1563 90),(R u90 Z1563 90)⟩,(R u124 Z2665 124),Z3875⟩,⟨⟨(R Z829 u78 78),(R (R (R Z6566 u64 64) u92 92) u128 128),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1873,(R (R (R Z7704 u30 30) u64 64) u128 128),Z1873,Z1873⟩,Z2853,(R Z4692 u42 42)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5270,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1122,(R Z6962 u30 30),Z1122,Z1122⟩,(R u107 Z2232 107),Z3317⟩,⟨⟨(R u87 Z343 87),(R Z5772 u62 62),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1231 87),(R (R Z7322 u16 16) u92 92),(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u49 Z2524 49),Z3619⟩,⟨⟨Z585,Z6206,Z585,Z585⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z7456 u30 30),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,(R u113 Z2714 113),Z4048⟩,⟨⟨(R u90 Z923 90),Z6682,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u102 Z1976 102),(R Z7784 u30 30),(R u102 Z1976 102),(R u102 Z1976 102)⟩,Z2889,(R Z4782 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4889 u42 42) u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,(R (R Z6770 u16 16) u30 30),Z999,Z999⟩,Z2048,(R u124 Z2983 124)⟩,⟨⟨Z184,(R Z5322 u48 48),Z184,Z184⟩,⟨(R u87 Z1177 87),(R (R Z7128 u30 30) u92 92),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u109 Z2320 109),Z3392⟩,⟨⟨Z386,(R Z5839 u42 42),Z386,Z386⟩,⟨(R u90 Z1338 90),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u49 Z2576 49),Z3763⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R Z6346 u64 64) u128 128),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7565 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u102 Z2776 102),Z4276⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4962,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R (R (R Z6847 u64 64) u92 92) u128 128),Z1025,Z1025⟩,(R u102 Z2087 102),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩,⟨⟨(R u65 Z227 65),Z5469,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1193 87),(R Z7183 u16 16),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R (R Z2484 u110 110) u128 128),Z3465⟩,⟨⟨Z402,(R Z5966 u16 16),Z402,Z402⟩,⟨(R u27 Z1365 27),(R Z7375 u16 16),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2647,Z3823⟩,⟨⟨Z810,(R Z6498 u30 30),Z810,Z810⟩,⟨(R u107 Z1827 107),(R Z7654 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u87 Z2831 87),(R Z4568 u42 42)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5052 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R (R Z6922 u16 16) u92 92),Z1095,Z1095⟩,(R Z2204 u110 110),(R Z3209 u110 110)⟩,⟨⟨(R Z323 u23 23),(R Z5502 u48 48),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1219,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1219,Z1219⟩,(R u113 Z2512 113),Z3525⟩,⟨⟨(R Z507 u78 78),Z6114,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1575 29),Z7415,(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R u124 Z2671 124),Z3884⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6580 u30 30),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1884,(R (R Z7738 u30 30) u92 92),Z1884,Z1884⟩,(R Z2866 u64 64),(R Z4708 u48 48)⟩⟩,⟨⟨⟨Z149,Z5276,Z149,Z149⟩,⟨Z1127,(R Z7002 u30 30),Z1127,Z1127⟩,(R u107 Z2237 107),Z3324⟩,⟨⟨Z356,(R (R Z5777 u42 42) u62 62),Z356,Z356⟩,⟨(R u87 Z1235 87),(R Z7328 u16 16),(R u87 Z1235 87),(R u87 Z1235 87)⟩,(R u49 Z2528 49),Z3635⟩,⟨⟨(R Z590 u16 16),(R (R Z6230 u64 64) u128 128),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z7478 u64 64) u128 128),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u113 Z2725 113),(R Z4102 u48 48)⟩,⟨⟨Z932,Z6702,Z932,Z932⟩,⟨(R u102 Z1988 102),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u102 Z1988 102),(R u102 Z1988 102)⟩,Z2893,Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4899 u62 62),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1003,(R Z6777 u16 16),Z1003,Z1003⟩,Z2059,(R u124 (R u90 Z2987 90) 124)⟩,⟨⟨Z188,(R Z5377 u48 48),Z188,Z188⟩,⟨(R u87 Z1181 87),(R Z7140 u30 30),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u109 Z2324 109),Z3415⟩,⟨⟨Z390,(R (R Z5853 u42 42) u48 48),Z390,Z390⟩,⟨(R u90 Z1342 90),(R (R Z7357 u16 16) u92 92),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u49 Z2591 49),Z3793⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6370,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1756 u38 38) u42 42),(R Z7598 u30 30),(R (R Z1756 u38 38) u42 42),(R (R Z1756 u38 38) u42 42)⟩,Z2782,Z4342⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5014,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1034,(R Z6851 u30 30),Z1034,Z1034⟩,(R u102 Z2091 102),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩,⟨⟨(R u65 Z239 65),(R Z5475 u42 42),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1197 87),(R Z7259 u30 30),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u49 Z2491 49),Z3491⟩,⟨⟨(R (R Z429 u13 13) u41 41),(R Z5990 u92 92),(R (R Z429 u13 13) u41 41),(R (R Z429 u13 13) u41 41)⟩,⟨(R u27 Z1421 27),(R Z7384 u16 16),(R u27 Z1421 27),(R u27 Z1421 27)⟩,(R Z2652 u60 60),Z3830⟩,⟨⟨Z820,Z6522,Z820,Z820⟩,⟨Z1849,(R (R (R Z7659 u30 30) u64 64) u128 128),Z1849,Z1849⟩,Z2840,(R Z4582 u62 62)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5212,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,(R Z6928 u16 16),Z1101,Z1101⟩,(R u43 Z2223 43),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z331,(R Z5755 u42 42),Z331,Z331⟩,⟨(R Z1223 u23 23),(R (R Z7310 u16 16) u92 92),(R Z1223 u23 23),(R Z1223 u23 23)⟩,(R u113 Z2516 113),Z3547⟩,⟨⟨(R u107 Z542 107),Z6158,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 (R u27 Z1584 27) 29),Z7429,(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,Z2677,Z3990⟩,⟨⟨Z883,(R Z6594 u30 30),Z883,Z883⟩,⟨Z1888,(R Z7773 u30 30),Z1888,Z1888⟩,Z2872,Z4736⟩⟩,⟨⟨⟨Z161,(R Z5296 u62 62),Z161,Z161⟩,⟨Z1133,(R Z7006 u30 30),Z1133,Z1133⟩,(R u107 Z2241 107),Z3352⟩,⟨⟨Z363,(R Z5782 u48 48),Z363,Z363⟩,⟨Z1239,(R (R Z7333 u16 16) u92 92),Z1239,Z1239⟩,(R u49 Z2532 49),Z3654⟩,⟨⟨Z596,(R (R Z6258 u16 16) u30 30),Z596,Z596⟩,⟨Z1653,(R (R Z7511 u64 64) u128 128),Z1653,Z1653⟩,(R Z2757 u38 38),Z4120⟩,⟨⟨(R u87 Z969 87),(R Z6722 u30 30),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R u102 Z1994 102) u110 110),(R (R (R Z7796 u30 30) u64 64) u128 128),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,(R u113 Z2937 113),(R Z4811 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4932 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1007,(R (R Z6792 u64 64) u128 128),Z1007,Z1007⟩,(R u102 Z2077 102),(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z192,(R (R Z5403 u42 42) u48 48),Z192,Z192⟩,⟨(R u87 Z1185 87),(R Z7173 u16 16),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R (R u109 Z2328 109) u110 110),Z3434⟩,⟨⟨Z394,(R Z5859 u42 42),Z394,Z394⟩,⟨(R u90 Z1353 90),(R (R Z7363 u16 16) u30 30),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u113 Z2605 113),Z3800⟩,⟨⟨Z758,Z6386,Z758,Z758⟩,⟨(R u102 Z1774 102),(R Z7602 u30 30),(R u102 Z1774 102),(R u102 Z1774 102)⟩,(R Z2813 u23 23),(R Z4352 u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5040 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1040 u92 92),(R (R Z6873 u64 64) u128 128),(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z2100,(R u109 Z3143 109)⟩,⟨⟨(R Z270 u38 38),Z5480,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1201,(R Z7294 u16 16),Z1201,Z1201⟩,(R u49 Z2500 49),Z3500⟩,⟨⟨Z459,Z6010,Z459,Z459⟩,⟨(R (R (R u29 (R Z1490 u13 13) 29) u30 30) u61 61),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R (R u29 (R Z1490 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1490 u13 13) 29) u30 30) u61 61)⟩,Z2661,Z3854⟩,⟨⟨(R Z824 u78 78),(R Z6542 u92 92),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1858,(R (R Z7684 u64 64) u128 128),Z1858,Z1858⟩,Z2846,(R (R Z4674 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5217 u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1108,Z6938,Z1108,Z1108⟩,(R u107 Z2227 107),(R Z3260 u128 128)⟩,⟨⟨Z335,Z5760,Z335,Z335⟩,⟨Z1227,(R Z7318 u16 16),Z1227,Z1227⟩,(R u113 Z2520 113),Z3613⟩,⟨⟨(R u107 Z556 107),Z6190,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1606 87),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u49 Z2694 49),(R Z4028 u42 42)⟩,⟨⟨(R Z907 u26 26),(R (R Z6628 u64 64) u128 128),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z7779 u30 30),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,Z2882,Z4750⟩⟩,⟨⟨⟨Z166,(R Z5302 u42 42),Z166,Z166⟩,⟨Z1140,(R Z7053 u16 16),Z1140,Z1140⟩,(R u124 (R u107 Z2271 107) 124),Z3372⟩,⟨⟨Z372,(R Z5800 u62 62),Z372,Z372⟩,⟨Z1243,(R Z7338 u16 16),Z1243,Z1243⟩,(R u113 Z2552 113),Z3684⟩,⟨⟨(R Z614 u92 92),(R Z6310 u92 92),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1672 u92 92),(R (R (R Z7530 u64 64) u92 92) u128 128),(R Z1672 u92 92),(R Z1672 u92 92)⟩,Z2764,Z4216⟩,⟨⟨Z991,(R Z6748 u16 16),Z991,Z991⟩,⟨(R (R Z2017 u37 37) u47 47),(R (R Z7841 u64 64) u128 128),(R (R Z2017 u37 37) u47 47),(R (R Z2017 u37 37) u47 47)⟩,(R (R (R Z2970 u26 26) u42 42) u60 60),(R Z4862 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4874 u62 62),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z996,(R Z6767 u16 16),Z996,Z996⟩,Z2044,Z2978⟩,⟨⟨Z178,(R Z5312 u62 62),Z178,Z178⟩,⟨Z1147,(R Z7086 u30 30),Z1147,Z1147⟩,(R u124 (R u107 Z2276 107) 124),Z3385⟩,⟨⟨Z382,(R Z5810 u48 48),Z382,Z382⟩,⟨Z1254,(R Z7347 u16 16),Z1254,Z1254⟩,(R u113 Z2557 113),Z3721⟩,⟨⟨(R u109 Z659 109),Z6334,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7536 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2773,(R Z4246 u62 62)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4956,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1019,Z6821,Z1019,Z1019⟩,Z2084,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z221 65),Z5466,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1190 87),(R (R Z7178 u16 16) u92 92),(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2479,Z3462⟩,⟨⟨Z399,(R Z5871 u62 62),Z399,Z399⟩,⟨(R (R u90 Z1359 90) u92 92),(R (R Z7368 u16 16) u30 30),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,(R u113 Z2617 113),Z3817⟩,⟨⟨Z776,(R Z6458 u30 30),Z776,Z776⟩,⟨(R u107 Z1815 107),(R Z7647 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u87 Z2822 87),Z4556⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5047 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1072 87),(R Z6919 u16 16),(R u87 Z1072 87),(R u87 Z1072 87)⟩,Z2195,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z300,(R (R Z5497 u42 42) u62 62),Z300,Z300⟩,⟨Z1216,(R Z7303 u16 16),Z1216,Z1216⟩,(R u113 Z2509 113),Z3519⟩,⟨⟨Z500,(R (R Z6098 u64 64) u128 128),Z500,Z500⟩,⟨(R (R Z1569 u78 78) u93 93),Z7406,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,(R u124 Z2668 124),Z3880⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6570 u30 30),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1875,(R (R Z7734 u30 30) u92 92),Z1875,Z1875⟩,Z2856,(R Z4696 u48 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5271 u42 42),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1124,Z6963,Z1124,Z1124⟩,(R u107 Z2233 107),Z3318⟩,⟨⟨(R u87 Z346 87),Z5773,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1232 87),(R (R Z7323 u16 16) u30 30),(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u49 Z2525 49),Z3620⟩,⟨⟨(R Z586 u16 16),Z6214,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1625,(R Z7457 u30 30),Z1625,Z1625⟩,(R u113 Z2718 113),Z4084⟩,⟨⟨(R u90 Z924 90),(R (R Z6686 u64 64) u128 128),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u102 Z1981 102),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R Z2890 u128 128),Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4892 u42 42) u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,(R Z6771 u16 16),Z1000,Z1000⟩,Z2049,(R u124 Z2984 124)⟩,⟨⟨Z185,Z5326,Z185,Z185⟩,⟨(R u87 Z1178 87),(R Z7137 u30 30),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u109 Z2321 109),Z3393⟩,⟨⟨Z387,(R Z5842 u42 42),Z387,Z387⟩,⟨(R u90 Z1339 90),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u90 Z1339 90),(R u90 Z1339 90)⟩,(R u49 Z2579 49),Z3767⟩,⟨⟨Z724,Z6358,Z724,Z724⟩,⟨Z1731,(R Z7569 u30 30),Z1731,Z1731⟩,(R u102 Z2777 102),(R Z4296 u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4964 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,(R Z6848 u30 30),Z1027,Z1027⟩,(R u102 Z2088 102),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩,⟨⟨(R u65 Z231 65),(R Z5471 u62 62),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1194 87),(R Z7193 u30 30),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R (R Z2485 u110 110) u128 128),Z3467⟩,⟨⟨Z403,Z5970,Z403,Z403⟩,⟨(R u27 Z1385 27),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R Z2649 u60 60),Z3825⟩,⟨⟨Z811,Z6502,Z811,Z811⟩,⟨(R u107 Z1828 107),(R Z7655 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u87 Z2832 87),(R Z4570 u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5056 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1096,(R (R Z6923 u16 16) u30 30),Z1096,Z1096⟩,(R u43 Z2213 43),(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R Z325 u23 23),(R Z5504 u62 62),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1220,(R Z7307 u16 16),Z1220,Z1220⟩,(R u113 Z2513 113),Z3528⟩,⟨⟨(R u43 Z519 43),Z6126,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u29 Z1576 29),(R Z7424 u92 92),(R u29 Z1576 29),(R u29 Z1576 29)⟩,(R u124 Z2672 124),Z3885⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6582 u30 30),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1885,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z1885,Z1885⟩,Z2867,(R Z4716 u62 62)⟩⟩,⟨⟨⟨Z158,(R Z5279 u42 42),Z158,Z158⟩,⟨Z1128,(R Z7003 u30 30),Z1128,Z1128⟩,(R u107 Z2238 107),Z3325⟩,⟨⟨Z357,(R Z5778 u42 42),Z357,Z357⟩,⟨(R u87 Z1236 87),(R Z7330 u16 16),(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u49 Z2529 49),Z3637⟩,⟨⟨(R Z591 u16 16),(R Z6234 u16 16),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7502 u92 92),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2726 113),(R Z4104 u48 48)⟩,⟨⟨Z936,(R (R Z6706 u64 64) u128 128),Z936,Z936⟩,⟨(R (R u102 Z1990 102) u110 110),(R Z7791 u30 30),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,(R u49 Z2902 49),Z4804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4900,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1004,Z1004⟩,Z2068,(R u124 (R u90 Z2988 90) 124)⟩,⟨⟨Z189,Z5378,Z189,Z189⟩,⟨(R u87 Z1182 87),(R Z7141 u30 30),(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u109 Z2325 109),Z3417⟩,⟨⟨Z391,(R (R (R Z5855 u42 42) u48 48) u62 62),Z391,Z391⟩,⟨(R u90 Z1350 90),(R (R Z7360 u16 16) u92 92),(R u90 Z1350 90),(R u90 Z1350 90)⟩,(R u113 Z2602 113),Z3794⟩,⟨⟨Z753,Z6374,Z753,Z753⟩,⟨(R u102 Z1768 102),(R Z7599 u30 30),(R u102 Z1768 102),(R u102 Z1768 102)⟩,Z2787,(R Z4346 u42 42)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5017,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1036 u92 92),(R Z6852 u30 30),(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z2093,(R u109 Z3134 109)⟩,⟨⟨Z244,(R Z5476 u48 48),Z244,Z244⟩,⟨(R u87 Z1198 87),(R Z7260 u30 30),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u49 Z2495 49),Z3495⟩,⟨⟨(R u65 Z437 65),(R Z5994 u30 30),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1430,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1430,Z1430⟩,(R Z2653 u60 60),Z3843⟩,⟨⟨Z821,Z6526,Z821,Z821⟩,⟨Z1850,(R (R Z7666 u64 64) u128 128),Z1850,Z1850⟩,Z2841,(R Z4584 u62 62)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5213,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1102,(R Z6930 u16 16),Z1102,Z1102⟩,(R u43 Z2224 43),(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R u87 Z332 87),(R Z5756 u48 48),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1224 u23 23),(R (R Z7311 u16 16) u30 30),(R Z1224 u23 23),(R Z1224 u23 23)⟩,(R u113 Z2517 113),Z3550⟩,⟨⟨(R u107 Z545 107),(R (R Z6166 u64 64) u128 128),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 (R u27 Z1585 27) 29),(R (R Z7433 u64 64) u128 128),(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,Z2681,Z4010⟩,⟨⟨Z896,(R (R (R Z6598 u30 30) u64 64) u128 128),Z896,Z896⟩,⟨Z1889,(R (R (R Z7775 u30 30) u64 64) u128 128),Z1889,Z1889⟩,Z2873,(R Z4745 u42 42)⟩⟩,⟨⟨⟨Z162,(R (R Z5298 u42 42) u48 48),Z162,Z162⟩,⟨Z1134,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1134,Z1134⟩,(R u43 Z2251 43),Z3353⟩,⟨⟨Z365,(R Z5784 u62 62),Z365,Z365⟩,⟨Z1240,(R (R Z7334 u16 16) u30 30),Z1240,Z1240⟩,(R u113 Z2549 113),Z3656⟩,⟨⟨Z602,(R (R Z6260 u16 16) u30 30),Z602,Z602⟩,⟨Z1654,(R Z7513 u30 30),Z1654,Z1654⟩,(R (R Z2759 u38 38) u62 62),Z4194⟩,⟨⟨(R Z986 u91 91),Z6724,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R (R u102 Z1995 102) u110 110),(R (R Z7816 u64 64) u128 128),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,Z2942,Z4812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4935 u62 62),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1008,(R Z6797 u30 30),Z1008,Z1008⟩,(R u102 Z2078 102),(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z193,(R Z5408 u48 48),Z193,Z193⟩,⟨(R u87 Z1186 87),(R Z7174 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u109 (R u107 Z2409 107) 109),Z3436⟩,⟨⟨Z395,(R (R Z5862 u42 42) u62 62),Z395,Z395⟩,⟨(R (R u90 Z1354 90) u92 92),(R (R Z7364 u16 16) u30 30),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,(R u113 Z2612 113),Z3810⟩,⟨⟨Z772,Z6390,Z772,Z772⟩,⟨(R u102 Z1775 102),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u102 Z1775 102),(R u102 Z1775 102)⟩,Z2815,Z4354⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5042 u42 42) u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1041 u92 92),(R Z6892 u30 30),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u109 (R u107 Z2129 107) 109),(R u109 Z3145 109)⟩,⟨⟨(R u102 Z277 102),Z5490,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1212,(R Z7295 u16 16),Z1212,Z1212⟩,(R u49 Z2505 49),Z3501⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z6014,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 Z1556 90),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u90 Z1556 90),(R u90 Z1556 90)⟩,(R u124 Z2662 124),Z3861⟩,⟨⟨(R Z825 u78 78),(R Z6550 u92 92),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1859,(R (R Z7686 u64 64) u128 128),Z1859,Z1859⟩,Z2847,(R (R Z4676 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5218,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,Z6939,Z1111,Z1111⟩,(R u107 Z2228 107),(R Z3261 u128 128)⟩,⟨⟨(R u87 Z336 87),(R Z5768 u42 42),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1228 87),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u87 Z1228 87),(R u87 Z1228 87)⟩,(R u113 Z2521 113),Z3614⟩,⟨⟨(R Z559 u91 91),(R Z6194 u92 92),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u87 Z1607 87),(R Z7453 u30 30),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2708 113),(R Z4032 u48 48)⟩,⟨⟨(R Z908 u26 26),Z6634,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u109 Z1931 109),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2885,Z4769⟩⟩,⟨⟨⟨Z167,(R Z5303 u48 48),Z167,Z167⟩,⟨Z1142,(R Z7055 u16 16),Z1142,Z1142⟩,(R u107 Z2272 107),Z3373⟩,⟨⟨(R Z377 u16 16),(R Z5803 u42 42),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1244,(R Z7339 u16 16),Z1244,Z1244⟩,(R u113 Z2553 113),Z3688⟩,⟨⟨(R Z615 u92 92),(R Z6314 u30 30),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z7531 u30 30),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,(R u102 Z2768 102),(R Z4230 u42 42)⟩,⟨⟨Z992,Z6758,Z992,Z992⟩,⟨(R (R Z2018 u37 37) u47 47),(R (R Z7845 u64 64) u128 128),(R (R Z2018 u37 37) u47 47),(R (R Z2018 u37 37) u47 47)⟩,(R (R (R (R Z2972 u26 26) u42 42) u60 60) u62 62),(R Z4863 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20793 ok20793)
