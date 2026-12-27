import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s24535 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561319460928) (lf 57349) (lf 57349)) (node (lf 16308936883) (lf 138546787516480) (lf 16308936883) (lf 16308936883)) (node (lf 729173) (lf 1071946882005975076) (lf 729173) (lf 729173)) (lf 141304224522429)) (node (node (lf 7453250302387237781643) (lf 9297969747952281223198) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 138551150198964) (lf 116009618112550) (lf 138551150198964) (lf 138551150198964)) (node (lf 141302345441441) (lf 1044926379994841126) (lf 141302345441441) (lf 141302345441441)) (lf 3227941)) (node (node (lf 954862087049461892) (lf 123151745286184) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99135754527527676485877828) (lf 87970057486344) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 108807456308923179341512744) (lf 3359063)) (node (node (lf 88255274414891845003001860) (lf 9371864822732938641460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8781650092016033906830) (lf 1044938477039058956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1126034063570387122) (lf 954849988058570782))) (node (node (node (lf 7158066364012550996100) (lf 1135019269370642508) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11363716797751741530132) (lf 8265096220299510841420) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1007643) (lf 882803394237464626) (lf 1007643) (lf 1007643)) (lf 141304358887615)) (node (node (lf 13892706443) (lf 86868935311390) (lf 13892706443) (lf 13892706443)) (node (lf 140200551866527) (lf 130856044986478) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925349) (lf 103366038847538) (lf 1925349) (lf 1925349)) (lf 3391789)) (node (node (lf 1261056277933621256) (lf 1135006070465789996) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1663051) (lf 8560036922513145774088) (lf 1663051) (lf 1663051)) (lf 16846282987) (lf 3178857)) (node (node (lf 31338833174565) (lf 927843783054721082) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027448525) (lf 103363622928398) (lf 14027448525) (lf 14027448525)) (lf 16980549845) (lf 10939105320))) (node (node (node (lf 10000375941) (lf 138549404860528) (lf 10000375941) (lf 10000375941)) (node (lf 12819259543) (lf 9372081013107238862932) (lf 12819259543) (lf 12819259543)) (node (lf 9224371956932425629850) (lf 134153036365940) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326211)) (node (node (lf 1712271) (lf 9298167906335885885470) (lf 1712271) (lf 1712271)) (node (lf 1613893) (lf 1098994318964588586) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 936856487249707076) (lf 7047258149) (lf 7047258149)) (lf 3408193)) (node (node (lf 1279072873453092876) (lf 1008916274136809516) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 59928551661581) (lf 140750105935880) (lf 59928551661581) (lf 59928551661581)) (lf 138554371817676) (lf 3195253)) (node (node (lf 12550758539) (lf 9371900854828492554298) (lf 12550758539) (lf 12550758539)) (node (lf 1744981) (lf 1062937482922655764) (lf 1744981) (lf 1744981)) (lf 17181868264) (lf 98966985769012))) (node (node (node (lf 2751537159) (lf 810734797835304990) (lf 2751537159) (lf 2751537159)) (node (lf 94905178124557991190806554) (lf 116011094343692) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353229) (lf 846768000416923684) (lf 16980353229) (lf 16980353229)) (lf 3375385)) (node (node (lf 12013707411) (lf 837768490630152232) (lf 12013707411) (lf 12013707411)) (node (lf 8412634141899923931268) (lf 1044957723055947856) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 8781713142954398154832) (lf 15369543845) (lf 15369543845)) (lf 3375437)) (node (node (lf 8191210140627843072142) (lf 8264979113515059462196) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8117504253868195217548) (lf 103364831576076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114718415) (lf 3408255)) (node (node (lf 1564815) (lf 1008918473160097856) (lf 1564815) (lf 1564815)) (node (lf 974919) (lf 1098981673104474132) (lf 974919) (lf 974919)) (lf 16846250171) (lf 900827140340645946)))) (node (node (node (node (lf 90119) (lf 13087146048) (lf 90119) (lf 90119)) (node (lf 8929061900174174208146) (lf 8265060189303468556360) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101272277) (lf 103365234393126) (lf 15101272277) (lf 15101272277)) (lf 9445872513900345000124)) (node (node (lf 9887797121270128132100) (lf 7527109338470707314718) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16912982196) (lf 14966587448) (lf 16912982196) (lf 16912982196)) (node (lf 9445746397716005191840) (lf 1071960076548161574) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3162407)) (node (node (lf 253975) (lf 1144024264971190312) (lf 253975) (lf 253975)) (node (lf 128106595147973) (lf 1044923083607834632) (lf 128106595147973) (lf 128106595147973)) (lf 15638257865) (lf 3539291)) (node (node (lf 125356406513826) (lf 8265096207105371308084) (lf 125356406513826) (lf 125356406513826)) (node (lf 62127843434573) (lf 140750105968652) (lf 62127843434573) (lf 62127843434573)) (lf 68727329300565) (lf 1008895937332641822))) (node (node (node (lf 2483101701) (lf 1135020368882270286) (lf 2483101701) (lf 2483101701)) (node (lf 99517816152213) (lf 9298167931624653324364) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810635) (lf 104464342564920) (lf 1810635) (lf 1810635)) (lf 1153061708313116862)) (node (node (lf 13892837519) (lf 7822338308443889827870) (lf 13892837519) (lf 13892837519)) (node (lf 17114325151) (lf 122608164306980) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 104466221613112) (lf 1925351) (lf 1925351)) (lf 3227955)) (node (node (lf 221195) (lf 954865381221548076) (lf 221195) (lf 221195)) (node (lf 15772262603) (lf 7674647250169005228040) (lf 15772262603) (lf 15772262603)) (lf 1941613) (lf 3244397)) (node (node (lf 57728185999399) (lf 1135009369000771642) (lf 57728185999399) (lf 57728185999399)) (node (lf 123709085556937) (lf 1098981672701820942) (lf 123709085556937) (lf 123709085556937)) (lf 16443416757) (lf 113262784528424))) (node (node (node (lf 13221666949) (lf 1144052856904466556) (lf 13221666949) (lf 13221666949)) (node (lf 11946737814) (lf 116009215262728) (lf 11946737814) (lf 11946737814)) (node (lf 794717) (lf 1044942876427747396) (lf 794717) (lf 794717)) (lf 3227913)) (node (node (lf 14027071629) (lf 9372080983420424912926) (lf 14027071629) (lf 14027071629)) (node (lf 97926681079912863791333380) (lf 14161510456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 1062963873886077008) (lf 7852564549) (lf 7852564549)) (lf 3522881)) (node (node (lf 156136825323532) (lf 1144026463994478636) (lf 156136825323532) (lf 156136825323532)) (node (lf 100344827939107644646129676) (lf 8707800026287440527368) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129856929871) (lf 3449251)) (node (node (lf 59926403964965) (lf 1135009369001164858) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704470204565) (lf 846766899831537684) (lf 134704470204565) (lf 134704470204565)) (lf 2056315) (lf 954862082686738484))) (node (node (node (lf 13490004101) (lf 927828389891768350) (lf 13490004101) (lf 13490004101)) (node (lf 103916399583387) (lf 1062965519932293132) (lf 103916399583387) (lf 103916399583387)) (node (lf 778271) (lf 103365099323428) (lf 778271) (lf 778271)) (lf 3490073)) (node (node (lf 172051) (lf 954862082686615592) (lf 172051) (lf 172051)) (node (lf 5302198343) (lf 140753327775852) (lf 5302198343) (lf 5302198343)) (lf 7047274535) (lf 3359055)) (node (node (lf 303139) (lf 900818886352961588) (lf 303139) (lf 303139)) (node (lf 8707854109071898083468) (lf 1062937482385784844) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856913489) (lf 107212987195422)) (node (node (lf 16040419495) (lf 954876376337989696) (lf 16040419495) (lf 16040419495)) (node (lf 1777875) (lf 8781587009179482718228) (lf 1777875) (lf 1777875)) (lf 14020088513050675347548) (lf 1008913531397734458)))) (node (node (node (node (lf 1204357) (lf 139651063988288) (lf 1204357) (lf 1204357)) (node (lf 64325255864371) (lf 8265096218100487585864) (lf 64325255864371) (lf 64325255864371)) (node (lf 1843417) (lf 93469226237994) (lf 1843417) (lf 1843417)) (lf 2089087)) (node (node (lf 1171471) (lf 837756399626174494) (lf 1171471) (lf 1171471)) (node (lf 69823350956063) (lf 14966816928) (lf 69823350956063) (lf 69823350956063)) (node (lf 827459) (lf 1062942977796014122) (lf 827459) (lf 827459)) (lf 3309863)) (node (node (lf 10671546503) (lf 1008922871206674472) (lf 10671546503) (lf 10671546503)) (node (lf 128106595131529) (lf 738665109437841416) (lf 128106595131529) (lf 128106595131529)) (lf 7449976939) (lf 3440993)) (node (node (lf 1368103) (lf 1008905280094470196) (lf 1368103) (lf 1368103)) (node (lf 53331750395977) (lf 738678309348737038) (lf 53331750395977) (lf 53331750395977)) (lf 13724904574675183108148) (lf 107212987826206))) (node (node (node (lf 4630618117) (lf 116561319690324) (lf 4630618117) (lf 4630618117)) (node (lf 134702859460773) (lf 1008919573745631310) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056415) (lf 134151156957240) (lf 2056415) (lf 2056415)) (lf 17249050849)) (node (node (lf 13892706439) (lf 8265069173412979130398) (lf 13892706439) (lf 13892706439)) (node (lf 175926223028280) (lf 116011094556710) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925283) (lf 130854501072952) (lf 1925283) (lf 1925283)) (lf 3391797)) (node (node (lf 3959676955) (lf 112155286831148) (lf 3959676955) (lf 3959676955)) (node (lf 8634004080183119200394) (lf 1062924286098341896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68726792233005) (lf 3342703)) (node (node (lf 57727112224777) (lf 900822187572265018) (lf 57727112224777) (lf 57727112224777)) (node (lf 1008921229322191048) (lf 765699907515662356) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 9298262528114529304756) (lf 10939269164))) (node (node (node (lf 2617319431) (lf 86865713889310) (lf 2617319431) (lf 2617319431)) (node (lf 4362543157) (lf 122608164077576) (lf 4362543157) (lf 4362543157)) (node (lf 8389369933) (lf 1071971071261786192) (lf 8389369933) (lf 8389369933)) (lf 3195149)) (node (node (lf 1712265) (lf 109955994976296) (lf 1712265) (lf 1712265)) (node (lf 125907840344261) (lf 134154580099188) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 1062977068025610344) (lf 16443580645) (lf 16443580645)) (lf 3227973)) (node (node (lf 10551960982613777399830) (lf 1135023662652096556) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 112713566560397) (lf 1153051256106614792) (lf 112713566560397) (lf 112713566560397)) (lf 69826438324303) (lf 3391869)) (node (node (lf 1351139264859242508) (lf 927851479636181056) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 9002984002601856041108) (lf 103364025581588) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114833147) (lf 107214464221236))) (node (node (node (lf 2885787659) (lf 1134993975837818910) (lf 2885787659) (lf 2885787659)) (node (lf 7010609527555859234970) (lf 950352989393338382) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826975) (lf 936852087592583204) (lf 1826975) (lf 1826975)) (lf 3473693)) (node (node (lf 696341) (lf 954865381221548072) (lf 696341) (lf 696341)) (node (lf 15503843527) (lf 7674476113383164837896) (lf 15503843527) (lf 15503843527)) (lf 15638257831) (lf 3539279)) (node (node (lf 1351843) (lf 1008905279020466228) (lf 1351843) (lf 1351843)) (node (lf 100949364644900102929465414) (lf 7231862344203410636812) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1657386792662171728) (lf 837756396002107422)) (node (node (lf 1071961176328683662) (lf 1144027563506122816) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1728711) (lf 765702107344224292) (lf 1728711) (lf 1728711)) (lf 1711436585663037532) (lf 1144021520219095098)))) (node (node (node (node (lf 1204363) (lf 954875282128011340) (lf 1204363) (lf 1204363)) (node (lf 31339638464533) (lf 1144024264971518024) (lf 31339638464533) (lf 31339638464533)) (node (lf 761883) (lf 1062942981286101034) (lf 761883) (lf 761883)) (lf 14093884496544365527102)) (node (node (lf 1216014781350232070) (lf 918821190502973470) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 12819325087) (lf 122609506451536) (lf 12819325087) (lf 12819325087)) (node (lf 876611) (lf 1062952877561839658) (lf 876611) (lf 876611)) (lf 3195179)) (node (node (lf 1261038683465875464) (lf 1144037459110920232) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8560226109437932765320) (lf 8560027915313891016712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040960235) (lf 3539297)) (node (node (lf 10847144904496058220550) (lf 1144013269855240244) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12396644407632502292552) (lf 140748226936846) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 16443662549) (lf 1135014319085289502))) (node (node (node (lf 9463472261) (lf 1135030262339436640) (lf 9463472261) (lf 9463472261)) (node (lf 1098981675319574676) (lf 9298167936022699835476) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728667) (lf 114361827065936) (lf 1728667) (lf 1728667)) (lf 3227907)) (node (node (lf 14026924173) (lf 954849989938020382) (lf 14026924173) (lf 14026924173)) (node (lf 614467) (lf 116011094589482) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1071986461069115448) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506491)) (node (node (lf 12550627475) (lf 7516717100) (lf 12550627475) (lf 12550627475)) (node (lf 59928551710733) (lf 1044938476770623496) (lf 59928551710733) (lf 59928551710733)) (lf 139104127590605) (lf 3457393)) (node (node (lf 10994736881380184383522) (lf 927843785336537146) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1745107) (lf 855771900063236116) (lf 1745107) (lf 1745107)) (lf 17248985305) (lf 13087146028))) (node (node (node (lf 13355786375) (lf 1008893184392364062) (lf 13355786375) (lf 13355786375)) (node (lf 34638576115755) (lf 950340894631034892) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305037) (lf 1099008062188847212) (lf 15101305037) (lf 15101305037)) (lf 3211535)) (node (node (lf 1543675923) (lf 123151745122344) (lf 1543675923) (lf 1543675923)) (node (lf 125908377247941) (lf 950373883738456132) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1099008064067895404) (lf 15906676933) (lf 15906676933)) (lf 3408201)) (node (node (lf 88521357582479) (lf 1144052852273938476) (lf 88521357582479) (lf 88521357582479)) (node (lf 130306960629957) (lf 738678309214519308) (lf 130306960629957) (lf 130306960629957)) (lf 17114718443) (lf 3506557)) (node (node (lf 1958059) (lf 1135017065582231616) (lf 1958059) (lf 1958059)) (node (lf 729111) (lf 936852086518841364) (lf 729111) (lf 729111)) (lf 17114816755) (lf 102258876825635))) (node (node (node (lf 11476770955) (lf 7527082316872943042590) (lf 11476770955) (lf 11476770955)) (node (lf 9224218816401005428890) (lf 116011094409236) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457348696) (lf 1098981674178215972) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408159)) (node (node (lf 117110136283269) (lf 109955995140136) (lf 117110136283269) (lf 117110136283269)) (node (lf 57729796874309) (lf 846758102933078024) (lf 57729796874309) (lf 57729796874309)) (lf 1908841) (lf 3391829)) (node (node (lf 1351717) (lf 900818889037381684) (lf 1351717) (lf 1351717)) (node (lf 8781650092566125297862) (lf 1153014972490792972) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7852679219) (lf 89620801388574)) (node (node (lf 11289920812058490978322) (lf 1144030862041055296) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 999917878626533526) (lf 882795697656070180) (lf 999917878626533526) (lf 999917878626533526)) (lf 141304224719085) (lf 113260637044800))))) (node (node (node (node (node (lf 90117) (lf 123156241842240) (lf 90117) (lf 90117)) (node (lf 133603213615283) (lf 139646433361984) (lf 133603213615283) (lf 133603213615283)) (node (lf 6510288969) (lf 1098968479770247204) (lf 6510288969) (lf 6510288969)) (lf 139104664527037)) (node (node (lf 1155085) (lf 9371756724247253647390) (lf 1155085) (lf 1155085)) (node (lf 138551150198964) (lf 122606687879206) (lf 138551150198964) (lf 138551150198964)) (node (lf 141302345375905) (lf 882808892198256678) (lf 141302345375905) (lf 141302345375905)) (lf 3260709)) (node (node (lf 116560313360516) (lf 7516717096) (lf 116560313360516) (lf 116560313360516)) (node (lf 99135164195684672269221896) (lf 103364831543304) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13282128667113555558440) (lf 3424599)) (node (node (lf 88255274414894044026257412) (lf 7822347327737772490804) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1712209) (lf 1062952875548573708) (lf 1712209) (lf 1712209)) (lf 2007157) (lf 954849988058832926))) (node (node (node (lf 1089541) (lf 1144026468625399884) (lf 1089541) (lf 1089541)) (node (lf 103915996995749) (lf 9298113888429124780108) (lf 103915996995749) (lf 103915996995749)) (node (lf 104576584825608356753915930) (lf 1062947379332612146) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204578824383)) (node (node (lf 1171591) (lf 1134993975837982750) (lf 1171591) (lf 1171591)) (node (lf 1564831) (lf 17181696160) (lf 1564831) (lf 1564831)) (node (lf 1990885) (lf 855787295239290930) (lf 1990885) (lf 1990885)) (lf 3457325)) (node (node (lf 1269787) (lf 1144013269854748716) (lf 1269787) (lf 1269787)) (node (lf 5302231115) (lf 846770197561163784) (lf 5302231115) (lf 5302231115)) (lf 16040943819) (lf 3211625)) (node (node (lf 22542605918217) (lf 954865381221597242) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085573321) (lf 882808890587643918) (lf 123709085573321) (lf 123709085573321)) (lf 16980549813) (lf 13086588968))) (node (node (node (lf 11074117765) (lf 138551552344176) (lf 11074117765) (lf 11074117765)) (node (lf 12819161239) (lf 1144037459111051360) (lf 12819161239) (lf 12819161239)) (node (lf 6510321749) (lf 17181409440) (lf 6510321749) (lf 6510321749)) (lf 3350935)) (node (node (lf 10805682313) (lf 9371954882630858309662) (lf 10805682313) (lf 10805682313)) (node (lf 46734412161093) (lf 140751649718314) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 1044942878306795588) (lf 7852630117) (lf 7852630117)) (lf 3440961)) (node (node (lf 156136825372692) (lf 109958679560236) (lf 156136825372692) (lf 156136825372692)) (node (lf 100344827939109294114947140) (lf 7674701293364533772296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 138554371768524) (lf 3277173)) (node (node (lf 15772115115) (lf 1008908578629353530) (lf 15772115115) (lf 15772115115)) (node (lf 64327135043605) (lf 1071944682177413140) (lf 64327135043605) (lf 64327135043605)) (lf 17181868248) (lf 107214463828020))) (node (node (node (lf 4899282953) (lf 837756396002181150) (lf 4899282953) (lf 4899282953)) (node (lf 105016045559987) (lf 122608164110348) (lf 105016045559987) (lf 105016045559987)) (node (lf 794719) (lf 8560036937906308562980) (lf 794719) (lf 794719)) (lf 3408153)) (node (node (lf 12013723795) (lf 98960341893160) (lf 12013723795) (lf 12013723795)) (node (lf 8412670170696942895236) (lf 1062965524495695952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 1153051260938453072) (lf 7449944167) (lf 7449944167)) (lf 3391821)) (node (node (lf 8191210140077751713934) (lf 837768494254080052) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8707800064226900869260) (lf 882793497290637324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1144045712696983758) (lf 3473791)) (node (node (lf 1958079) (lf 112157702848576) (lf 1958079) (lf 1958079)) (node (lf 581655) (lf 140750106034196) (lf 581655) (lf 581655)) (lf 9372081034555501134010) (lf 918841538850160698)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138549404860480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 918844282663174216) (lf 1482805) (lf 1482805)) (node (lf 14564368585) (lf 1044926383753330726) (lf 14564368585) (lf 14564368585)) (lf 9445872513899808129212)) (node (node (lf 13758472331) (lf 7600896314765679738910) (lf 13758472331) (lf 13758472331)) (node (lf 1564735) (lf 12617777235) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005126304) (lf 1098981674312433702) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211559)) (node (node (lf 188423) (lf 954875276826345512) (lf 188423) (lf 188423)) (node (lf 128107132035271) (lf 1062937482117349384) (lf 128107132035271) (lf 128107132035271)) (lf 15638241481) (lf 3318163)) (node (node (lf 125355399856260) (lf 954862084565925940) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750412361) (lf 1153051256375050252) (lf 53331750412361) (lf 53331750412361)) (lf 68727329300533) (lf 1008893184392585246))) (node (node (node (lf 4630585349) (lf 1144027568137027662) (lf 4630585349) (lf 4630585349)) (node (lf 134702322573477) (lf 9371954907919625748556) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056413) (lf 107762877497400) (lf 2056413) (lf 2056413)) (lf 1148555359906676926)) (node (node (lf 1695887) (lf 8265060166213724373022) (lf 1695887) (lf 1695887)) (node (lf 175926223028280) (lf 1004407181514620964) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892547) (lf 107764756545592) (lf 1892547) (lf 1892547)) (lf 3277107)) (node (node (lf 483355) (lf 1008908577555300396) (lf 483355) (lf 483355)) (node (lf 13758980235) (lf 103363220275208) (lf 13758980235) (lf 13758980235)) (lf 68727060930637) (lf 3342701)) (node (node (lf 57727112241161) (lf 1144016568389730362) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027432137) (lf 140750105985038) (lf 14027432137) (lf 14027432137)) (lf 139104664461525) (lf 116561319460904))) (node (node (node (lf 13221798021) (lf 86864371712030) (lf 13221798021) (lf 13221798021)) (node (lf 12752044182) (lf 122606285029384) (lf 12752044182) (lf 12752044182)) (node (lf 6241820749) (lf 1062957274937262148) (lf 6241820749) (lf 6241820749)) (lf 3293449)) (node (node (lf 1712269) (lf 98959536521256) (lf 1712269) (lf 1712269)) (node (lf 97926681115941660810297348) (lf 129756532932664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 1071971073140834384) (lf 7852564517) (lf 7852564517)) (lf 3547567)) (node (node (lf 1302559) (lf 954876376337989676) (lf 1302559) (lf 1302559)) (node (lf 100344827939109294114897932) (lf 8781587002582412951560) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 69826572574823) (lf 3187075)) (node (node (lf 59926403964941) (lf 1144016568390123578) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002018649834406084) (lf 846767999343181844) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523849851) (lf 954870335466537012))) (node (node (node (lf 109960357789828) (lf 954849988058644510) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015911276715) (lf 1098994316951322636) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843423) (lf 1044925280483213348) (lf 1843423) (lf 1843423)) (lf 3375389)) (node (node (lf 5704425491) (lf 1135006070465789992) (lf 5704425491) (lf 5704425491)) (node (lf 13893181639) (lf 720652915320127496) (lf 13893181639) (lf 13893181639)) (lf 7449927719) (lf 3408207)) (node (node (lf 319523) (lf 918833285130879028) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 1071944681640542220) (lf 1695823) (lf 1695823)) (lf 62129722695761) (lf 107214866432035)) (node (node (lf 16040419471) (lf 1008919572671742016) (lf 16040419471) (lf 16040419471)) (node (lf 1827033) (lf 1153035863748902932) (lf 1827033) (lf 1827033)) (lf 1711436586065756268) (lf 107214866874426)))) (node (node (node (node (lf 1335429) (lf 954873085252239432) (lf 1335429) (lf 1335429)) (node (lf 29140480991253) (lf 1008916275210747976) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777865) (lf 103365502828586) (lf 1777865) (lf 1777865)) (lf 69827243728959)) (node (node (lf 43432789794827) (lf 9297996769550045495326) (lf 43432789794827) (lf 43432789794827)) (node (lf 69823216705567) (lf 122608298491966) (lf 69823216705567) (lf 69823216705567)) (node (lf 876647) (lf 882808892466692138) (lf 876647) (lf 876647)) (lf 3326247)) (node (node (lf 1302679) (lf 1144030862041055272) (lf 1302679) (lf 1302679)) (node (lf 128107668971721) (lf 846766899026231304) (lf 128107668971721) (lf 128107668971721)) (lf 7315742763) (lf 3473761)) (node (node (lf 1324080283297005574) (lf 9298167918430513791028) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 62127843418185) (lf 765699907113009166) (lf 62127843418185) (lf 62127843418185)) (lf 112434676543674628493180980) (lf 1134993975837745182))) (node (node (node (lf 2483200005) (lf 1135023667417153620) (lf 2483200005) (lf 2483200005)) (node (lf 134702859460757) (lf 1135020364117442638) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826971) (lf 17181179960) (lf 1826971) (lf 1826971)) (lf 141304291885280)) (node (node (lf 13892837519) (lf 927828392173748254) (lf 13892837519) (lf 13892837519)) (node (lf 21475369016) (lf 122608164323366) (lf 21475369016) (lf 21475369016)) (node (lf 1990851) (lf 134153036005432) (lf 1990851) (lf 1990851)) (lf 3424565)) (node (node (lf 10671579283) (lf 113254932676652) (lf 10671579283) (lf 10671579283)) (node (lf 1679437) (lf 855787292420718600) (lf 1679437) (lf 1679437)) (lf 110016824881924623630630988) (lf 3375473)) (node (node (lf 57728185999369) (lf 7822338323837052616762) (lf 57728185999369) (lf 57728185999369)) (node (lf 696403) (lf 801728704534691860) (lf 696403) (lf 696403)) (lf 8523800691) (lf 13086752812))) (node (node (node (lf 2617368583) (lf 918821190502776862) (lf 2617368583) (lf 2617368583)) (node (lf 3825639465) (lf 1004407179635572744) (lf 3825639465) (lf 3825639465)) (node (lf 761933) (lf 140751448309840) (lf 761933) (lf 761933)) (lf 3244301)) (node (node (lf 1712289) (lf 112155286667304) (lf 1712289) (lf 1712289)) (node (lf 112713432342661) (lf 134155385405556) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 1071984267280367720) (lf 15638241477) (lf 15638241477)) (lf 3260741)) (node (node (lf 10551960982613777367054) (lf 1144030862041055276) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 130305886871693) (lf 846754804666581004) (lf 130305886871693) (lf 130305886871693)) (lf 69826438291535) (lf 3416479)) (node (node (lf 1400999) (lf 954873077803057216) (lf 1400999) (lf 1400999)) (node (lf 9003002017000365523092) (lf 140747420925972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980599027) (lf 1144013269854748707))) (node (node (node (lf 1812062219) (lf 1144001175226777630) (lf 1812062219) (lf 1812062219)) (node (lf 9224227824150620029098) (lf 122606285127700) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 1044938478649671716) (lf 1843297) (lf 1843297)) (lf 3490077)) (node (node (lf 5704687637) (lf 1008908577555300392) (lf 5704687637) (lf 5704687637)) (node (lf 13893165191) (lf 846754804398145544) (lf 13893165191) (lf 13893165191)) (lf 16040911015) (lf 3244369)) (node (node (lf 1368227) (lf 98963563216948) (lf 1368227) (lf 1368227)) (node (lf 100948774286038799349235726) (lf 1153011673955860492) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1657386792662138960) (lf 837759151492251678)) (node (node (lf 1466419) (lf 1008922871206674496) (lf 1466419) (lf 1466419)) (node (lf 1728663) (lf 801730904363253796) (lf 1728663) (lf 1728663)) (lf 141304224768245) (lf 109964249595968)))) (node (node (node (node (lf 1597579) (lf 954875284275494988) (lf 1597579) (lf 1597579)) (node (lf 64325255864357) (lf 9372081006510169096264) (lf 64325255864357) (lf 64325255864357)) (node (lf 1007699) (lf 1098971778305130538) (lf 1007699) (lf 1007699)) (lf 14093884494345342271550)) (node (node (lf 1216014782356905994) (lf 927828389891932190) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 17114325179) (lf 127557510103144) (lf 17114325179) (lf 17114325179)) (node (lf 942147) (lf 1071960076816597034) (lf 942147) (lf 942147)) (lf 3244331)) (node (node (lf 1261056275651919880) (lf 139646433361960) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8560262138234951729288) (lf 747672308692598792) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846266603) (lf 3162467)) (node (node (lf 1324114368157466630) (lf 9372080995515052818484) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12396716465226540220488) (lf 846766899428884494) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 16443662517) (lf 1144001175226703902))) (node (node (node (lf 10000343173) (lf 1135030264486920288) (lf 10000343173) (lf 10000343173)) (node (lf 1098977826827436180) (lf 9371954912317672259668) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056395) (lf 127555966599272) (lf 2056395) (lf 2056395)) (lf 3252619)) (node (node (lf 10805698697) (lf 9298113863140357341214) (lf 10805698697) (lf 10805698697)) (node (lf 1614019) (lf 122608164356138) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 140753326932024) (lf 1876069) (lf 1876069)) (lf 3244351)) (node (node (lf 12550627467) (lf 138546787123244) (lf 12550627467) (lf 12550627467)) (node (lf 59928820162629) (lf 1062952875280138248) (lf 59928820162629) (lf 59928820162629)) (lf 1135037413930598604) (lf 3482023)) (node (node (lf 10994736873683535806474) (lf 9298086856935755857978) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1728707) (lf 882793497827508244) (lf 1728707) (lf 1728707)) (lf 16443580633) (lf 139651063988268))) (node (node (node (lf 11208417415) (lf 86868935114782) (lf 11208417415) (lf 11208417415)) (node (lf 11585104751532957909018) (lf 116009215295500) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980386013) (lf 140753327358060) (lf 16980386013) (lf 16980386013)) (lf 3244303)) (node (node (lf 3422724115) (lf 7516553256) (lf 3422724115) (lf 3422724115)) (node (lf 117111747289221) (lf 1062965523690389572) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 140753327587436) (lf 15906676901) (lf 15906676901)) (lf 3424585)) (node (node (lf 8191075032088930599054) (lf 837768491032854580) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 130305886822541) (lf 747685508469276684) (lf 130305886822541) (lf 130305886822541)) (lf 140203773452495) (lf 3539325)) (node (node (lf 1564839) (lf 1144024264971190336) (lf 1564839) (lf 1564839)) (node (lf 680007) (lf 1044938477575929876) (lf 680007) (lf 680007)) (lf 17114816747) (lf 102265520652346))) (node (node (node (lf 13624254603) (lf 7822230222052832739358) (lf 13624254603) (lf 13624254603)) (node (lf 9224227823600260169882) (lf 1062965520469164052) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457348688) (lf 140750106165284) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490079)) (node (node (lf 98966046916740) (lf 112155286831144) (lf 98966046916740) (lf 98966046916740)) (node (lf 44535120437257) (lf 7674512142180183867400) (lf 44535120437257) (lf 44535120437257)) (lf 62129453998121) (lf 3424597)) (node (node (lf 29140078370853) (lf 7822338320538517733428) (lf 29140078370853) (lf 29140078370853)) (node (lf 8191291231262545068174) (lf 103363488710668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7986896947) (lf 107212987432990)) (node (node (lf 92487031319405306755432466) (lf 123152819290176) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777753) (lf 936838893184614436) (lf 1777753) (lf 1777753)) (lf 141304224719037) (lf 113254932701248))))) (node (node (node (node (node (lf 155653) (lf 123158389325888) (lf 155653) (lf 155653)) (node (lf 16308986035) (lf 1144052852273938496) (lf 16308986035) (lf 16308986035)) (node (lf 794713) (lf 140748495519780) (lf 794713) (lf 794713)) (lf 9445872513900345131228)) (node (node (lf 3020005381) (lf 837756396404949022) (lf 3020005381) (lf 3020005381)) (node (lf 16912982202) (lf 116009886548010) (lf 16912982202) (lf 16912982202)) (node (lf 9445746397716005191888) (lf 936852087726800934) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3309861)) (node (node (lf 1237015) (lf 138546787123240) (lf 1237015) (lf 1237015)) (node (lf 99135754527527676485877768) (lf 882793497022201864) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13282160193960348811304) (lf 3359067)) (node (node (lf 125906229436549) (lf 927840486801653812) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535523156041) (lf 1071960074803331084) (lf 44535523156041) (lf 44535523156041)) (lf 68727329415221) (lf 954870333990141982))) (node (node (node (lf 872488965) (lf 954876383787122766) (lf 872488965) (lf 872488965)) (node (lf 103915996995733) (lf 9371900864724097204300) (lf 103915996995733) (lf 103915996995733)) (node (lf 1827037) (lf 1098976176351641650) (lf 1827037) (lf 1827037)) (lf 1153061709118554334)) (node (node (lf 13892706439) (lf 1144001175226941470) (lf 13892706439) (lf 13892706439)) (node (lf 2089151) (lf 950352990869733412) (lf 2089151) (lf 2089151)) (node (lf 1876163) (lf 1098981675117740082) (lf 1876163) (lf 1876163)) (lf 3162419)) (node (node (lf 253979) (lf 102258876825644) (lf 253979) (lf 253979)) (node (lf 7181295691) (lf 7674611221371986198536) (lf 7181295691) (lf 7181295691)) (lf 16846250155) (lf 3309929)) (node (node (lf 57727112241189) (lf 1008908577555349562) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448521) (lf 1044938477173276686) (lf 14027448521) (lf 14027448521)) (lf 16443547861) (lf 98960543219752))) (node (node (node (lf 13221601413) (lf 139648916504688) (lf 13221601413) (lf 13221601413)) (node (lf 12752142502) (lf 9372081019704308629600) (lf 12752142502) (lf 12752142502)) (node (lf 6510321741) (lf 1071961175657136190) (lf 6510321741) (lf 6510321741)) (lf 3178761)) (node (node (lf 1155209) (lf 1134993975838375966) (lf 1155209) (lf 1155209)) (node (lf 46734412128261) (lf 122608164421682) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 1062957276816310340) (lf 7315693637) (lf 7315693637)) (lf 3473729)) (node (node (lf 156136825372684) (lf 1144024264971190316) (lf 156136825372684) (lf 156136825372684)) (node (lf 100344827885064449117683724) (lf 7674728314962298044424) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1957999) (lf 3342709)) (node (node (lf 1053944578863022218) (lf 9298167921729048674362) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102762089264516544363790356) (lf 1098966279941685268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16376463576) (lf 927848737702264884))) (node (node (node (lf 9740205152082650513412) (lf 86865713922078) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105016045559979) (lf 950367282910494732) (lf 105016045559979) (lf 105016045559979)) (node (lf 778319) (lf 846770199440212004) (lf 778319) (lf 778319)) (lf 3424537)) (node (node (lf 12013756563) (lf 918833285130780712) (lf 12013756563) (lf 12013756563)) (node (lf 8412670172895966150788) (lf 1099008065611399276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7986815079) (lf 3457357)) (node (node (lf 15100813471) (lf 9297996781644673400884) (lf 15100813471) (lf 15100813471)) (node (lf 8707854109071898132620) (lf 936836692819181580) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856946281) (lf 3506559)) (node (node (lf 1958031) (lf 1135019264605519936) (lf 1958031) (lf 1958031)) (node (lf 974871) (lf 1153029266679037972) (lf 974871) (lf 974871)) (lf 2072701) (lf 927848738104918074)))) (node (node (node (node (lf 1106053) (lf 138551552344128) (lf 1106053) (lf 1106053)) (node (lf 31339638579237) (lf 8265069196502723313736) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777877) (lf 1098969579281874982) (lf 1777877) (lf 1777877)) (lf 9335178535360133824700)) (node (node (lf 13758472325) (lf 7822257243650597011486) (lf 13758472325) (lf 13758472325)) (node (lf 35738356244511) (lf 14161510560) (lf 35738356244511) (lf 35738356244511)) (node (lf 9445746397715736690848) (lf 140750106181670) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3227943)) (node (node (lf 10671546515) (lf 1008918473160097832) (lf 10671546515) (lf 10671546515)) (node (lf 128107132035269) (lf 1098966279136378888) (lf 128107132035269) (lf 128107132035269)) (lf 128108541542600) (lf 3375457)) (node (node (lf 1026919682161262724) (lf 9298113875234985246772) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 62127843434569) (lf 720657313769357326) (lf 62127843434569) (lf 62127843434569)) (lf 68727329169461) (lf 1008913529518686238))) (node (node (node (lf 1409392645) (lf 1008922875703066708) (lf 1409392645) (lf 1409392645)) (node (lf 134702322573461) (lf 1144026463994773580) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810587) (lf 127554087092280) (lf 1810587) (lf 1810587)) (lf 17249067261)) (node (node (lf 10671480971) (lf 918821192918990878) (lf 10671480971) (lf 10671480971)) (node (lf 175926223028280) (lf 1071972720797663268) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990891) (lf 114361826410552) (lf 1990891) (lf 1990891)) (lf 3309875)) (node (node (lf 2080595987) (lf 1135009369000722476) (lf 2080595987) (lf 2080595987)) (node (lf 13893197963) (lf 936823494652919816) (lf 13893197963) (lf 13893197963)) (lf 68727060930605) (lf 3162479)) (node (node (lf 31338833158153) (lf 7600959380553625829434) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101206733) (lf 738678309751390228) (lf 15101206733) (lf 15101206733)) (lf 139104664461493) (lf 123158389325864))) (node (node (node (lf 7231862348606289805445) (lf 810734797835272222) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 104465551376534) (lf 950352988990685192) (lf 104465551376534) (lf 104465551376534)) (node (lf 8389369941) (lf 1098986071956291652) (lf 8389369941) (lf 8389369941)) (lf 3326217)) (node (node (lf 1319049) (lf 102258474057768) (lf 1319049) (lf 1319049)) (node (lf 97926681115943859833552900) (lf 116011631607876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 1098992670905106512) (lf 6778560549) (lf 6778560549)) (lf 3178821)) (node (node (lf 34636696870927) (lf 1008922871206674476) (lf 34636696870927) (lf 34636696870927)) (node (lf 114912724082885) (lf 9002947931467330224136) (lf 114912724082885) (lf 114912724082885)) (lf 62129856897103) (lf 3219847)) (node (node (lf 59926403915789) (lf 9372080998813587701818) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117540287063797563540) (lf 846770198366470164) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8389615675) (lf 1008913530995081268))) (node (node (node (lf 1138699) (lf 1008893184392396830) (lf 1138699) (lf 1138699)) (node (lf 105015911276699) (lf 140751649472524) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827023) (lf 855787294299766820) (lf 1827023) (lf 1827023)) (lf 3391773)) (node (node (lf 172037) (lf 1144013269854748712) (lf 172037) (lf 172037)) (node (lf 15503794375) (lf 846753704886501384) (lf 15503794375) (lf 15503794375)) (lf 16040927463) (lf 3440975)) (node (node (lf 352291) (lf 927840484519837748) (lf 352291) (lf 352291)) (node (lf 61028331806735) (lf 1098966279404814348) (lf 61028331806735) (lf 61028331806735)) (lf 13577312605488510992464) (lf 107212987269150)) (node (node (lf 16040386703) (lf 113257214492736) (lf 16040386703) (lf 16040386703)) (node (lf 1777863) (lf 1153052356423565332) (lf 1777863) (lf 1777863)) (lf 1711436586065756252) (lf 1135014320964337722)))) (node (node (node (node (lf 1597573) (lf 1008916280780783688) (lf 1597573) (lf 1597573)) (node (lf 64324987412517) (lf 9371954905720602493000) (lf 64324987412517) (lf 64324987412517)) (node (lf 761931) (lf 882798996190953514) (lf 761931) (lf 761931)) (lf 14093884496544902529118)) (node (node (lf 43432789794823) (lf 9371783745845017919518) (lf 43432789794823) (lf 43432789794823)) (node (lf 1432213954964701214) (lf 116011631378500) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 942183) (lf 936852087995236394) (lf 942183) (lf 942183)) (lf 3424553)) (node (node (lf 1237127) (lf 123152819290152) (lf 1237127) (lf 1237127)) (node (lf 8560262142083443769540) (lf 7231862342004387381256) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449960491) (lf 3490145)) (node (node (lf 1324114368224616482) (lf 9371954894725486215220) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 62128917192781) (lf 103364831592462) (lf 62128917192781) (lf 62128917192781)) (lf 13724936101521842143284) (lf 1134996726899245086))) (node (node (node (lf 4630683653) (lf 1144030866671910996) (lf 4630683653) (lf 4630683653)) (node (lf 134702322458773) (lf 1144027563506401358) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 104466222415934) (lf 1728715) (lf 1728715)) (lf 3187075)) (node (node (lf 9597722761) (lf 9298086841542593069086) (lf 9597722761) (lf 9597722761)) (node (lf 1597507) (lf 950357389318963242) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 17181409336) (lf 1990819) (lf 1990819)) (lf 3359035)) (node (node (lf 10671579275) (lf 116553870213164) (lf 10671579275) (lf 10671579275)) (node (lf 59928551710789) (lf 882808890184990728) (lf 59928551710789) (lf 59928551710789)) (lf 110016824868412175078228012) (lf 3408241)) (node (node (lf 10920940896786378440740) (lf 9371864826031473524794) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 942163) (lf 87970862792724) (lf 942163) (lf 942163)) (lf 8523800679) (lf 112163272884268))) (node (node (node (lf 10134560903) (lf 927828389891735582) (lf 10134560903) (lf 10134560903)) (node (lf 4362543145) (lf 1004417075240370184) (lf 4362543145) (lf 4362543145)) (node (lf 1024093) (lf 1062977066146562152) (lf 1024093) (lf 1024093)) (lf 3326221)) (node (node (lf 936836692953890952) (lf 113254932512808) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 125908377215173) (lf 17181597884) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 140753059151976) (lf 15638241445) (lf 15638241445)) (lf 3293509)) (node (node (lf 88521357615255) (lf 1135030259721961516) (lf 88521357615255) (lf 88521357615255)) (node (lf 130306155323589) (lf 720657313635139596) (lf 130306155323589) (lf 130306155323589)) (lf 13503521126143666995278) (lf 3441021)) (node (node (lf 1564843) (lf 1008916274136809536) (lf 1564843) (lf 1564843)) (node (lf 729159) (lf 855787293226024980) (lf 729159) (lf 729159)) (lf 16980599019) (lf 1144013269854871604))) (node (node (node (lf 2885804043) (lf 6862999530218191224862) (lf 2885804043) (lf 2885804043)) (node (lf 9224227824150620029082) (lf 950349691261059092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738600517712) (lf 1062952877159186468) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522845)) (node (node (lf 5704687637) (lf 1135009369000722472) (lf 5704687637) (lf 5704687637)) (node (lf 8486430125394151096454) (lf 7674485120582419595272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15503777959) (lf 3342673)) (node (node (lf 1400995) (lf 1135006070465888308) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465358) (lf 846767998806310924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1657386792527921232) (lf 837756396606275614)) (node (node (lf 11289668610479358230546) (lf 116555749425216) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1826967) (lf 90170691354660) (lf 1826967) (lf 1826967)) (lf 141304224768237) (lf 112163272884288)))) (node (node (node (node (lf 1335443) (lf 1008918479804039244) (lf 1335443) (lf 1335443)) (node (lf 64325255864341) (lf 8265069198701746569292) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007691) (lf 97867272749106) (lf 1007691) (lf 1007691)) (lf 141304358985967)) (node (node (lf 1216014782356905990) (lf 954849988058808350) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12819325087) (lf 129756533358700) (lf 12819325087) (lf 12819325087)) (node (lf 106994141370981130044981282) (lf 1098981674580869162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260715)) (node (node (lf 1261056277933637652) (lf 1144052852273938472) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8560262142083443769480) (lf 846767998537875464) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726091) (lf 3195235)) (node (node (lf 1368199) (lf 900822184887844922) (lf 1368199) (lf 1368199)) (node (lf 114912858317001) (lf 846767998940528654) (lf 114912858317001) (lf 114912858317001)) (lf 139104664576181) (lf 1144001175226966046))) (node (node (node (lf 11074084997) (lf 1144037461594194016) (lf 11074084997) (lf 11074084997)) (node (lf 1098981675319459988) (lf 1135023662652325972) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1663131) (lf 129754989854828) (lf 1663131) (lf 1663131)) (lf 3285391)) (node (node (lf 1171593) (lf 9371900839435329765406) (lf 1171593) (lf 1171593)) (node (lf 1630403) (lf 1044951123436044330) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1098982775300456510) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 837756402512576650) (lf 139646432968748) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 44535388872717) (lf 1071960074534895624) (lf 44535388872717) (lf 44535388872717)) (lf 138554371817700) (lf 3506545)) (node (node (lf 90068884532266470469812234) (lf 9371873833230728282170) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1990867) (lf 936836693356052500) (lf 1990867) (lf 1990867)) (lf 17248887001) (lf 837768497676632116))) (node (node (node (lf 7305658333200028598407) (lf 1134993975837786142) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11585104751532957843482) (lf 122606285062156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832804045) (lf 1099009161700474990) (lf 14832804045) (lf 14832804045)) (lf 3293455)) (node (node (lf 10134659219) (lf 138546786959400) (lf 10134659219) (lf 10134659219)) (node (lf 8412670172896167502018) (lf 1099000917779185732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 140753461805166) (lf 16443547845) (lf 16443547845)) (lf 3457353)) (node (node (lf 8191210140627843104918) (lf 7527109350565335220276) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 130306960629901) (lf 765699906978791436) (lf 130306960629901) (lf 130306960629901)) (lf 17114718439) (lf 3359103)) (node (node (lf 1368207) (lf 927853678659469376) (lf 1368207) (lf 1368207)) (node (lf 974931) (lf 1062952876085444628) (lf 974931) (lf 974931)) (lf 17114816699) (lf 102259078201402))) (node (node (node (lf 11476885643) (lf 8264952079822667284510) (lf 11476885643) (lf 11476885643)) (node (lf 139100906021045) (lf 116009483894820) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401457315920) (lf 846770199574429734) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522847)) (node (node (lf 116558232961156) (lf 113254932676648) (lf 116558232961156) (lf 116558232961156)) (node (lf 57729259970569) (lf 738678308946083848) (lf 57729259970569) (lf 57729259970569)) (lf 13282160193960349040712) (lf 3473749)) (node (node (lf 88253503491431971867082756) (lf 8265060178308352278580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8781650092566125297806) (lf 882808890453426188) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16443662515) (lf 918841536971112478)) (node (node (lf 12550840499) (lf 1135030259721961536) (lf 12550840499) (lf 12550840499)) (node (lf 6510288981) (lf 1044925284241702948) (lf 6510288981) (lf 6510288981)) (lf 141304224653533) (lf 113262784528448))))) (node (node (node (node (node (lf 548869) (lf 10939662400) (lf 548869) (lf 548869)) (node (lf 16308920467) (lf 7600977402648716738632) (lf 16308920467) (lf 16308920467)) (node (lf 729161) (lf 91270202982438) (lf 729161) (lf 729161)) (lf 9445872513900345131196)) (node (node (lf 5167751181) (lf 7379535385880762466334) (lf 5167751181) (lf 5167751181)) (node (lf 138551150198964) (lf 122606956314666) (lf 138551150198964) (lf 138551150198964)) (node (lf 8302034753247350751392) (lf 1062952877293404198) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3326245)) (node (node (lf 188435) (lf 139646432968744) (lf 188435) (lf 188435)) (node (lf 99135754527527676485861384) (lf 936836692550746120) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 13282160193960214593576) (lf 3391835)) (node (node (lf 98967120789636) (lf 9371873829932193398836) (lf 98967120789636) (lf 98967120789636)) (node (lf 53331750412365) (lf 1098981672567603212) (lf 53331750412365) (lf 53331750412365)) (lf 64329148440629) (lf 1008893184392323102))) (node (node (node (lf 1409359877) (lf 1008919579315667022) (lf 1409359877) (lf 1409359877)) (node (lf 134702859460787) (lf 1008918474234003532) (lf 134702859460787) (lf 134702859460787)) (node (lf 1810643) (lf 12617777208) (lf 1810643) (lf 1810643)) (lf 1153061709118423230)) (node (node (lf 1302671) (lf 9298059819944828796958) (lf 1302671) (lf 1302671)) (node (lf 17114325151) (lf 116011094540324) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 140750106279986) (lf 1876131) (lf 1876131)) (lf 3195187)) (node (node (lf 221203) (lf 900822184887795756) (lf 221203) (lf 221203)) (node (lf 13893214411) (lf 846774595607740424) (lf 13893214411) (lf 13893214411)) (lf 15772246187) (lf 3342697)) (node (node (lf 31338833174537) (lf 102262098100282) (lf 31338833174537) (lf 31338833174537)) (node (lf 15101206735) (lf 1062952875682791438) (lf 15101206735) (lf 15101206735)) (lf 16443547829) (lf 10939269160))) (node (node (node (lf 11074183301) (lf 139651063988336) (lf 11074183301) (lf 11074183301)) (node (lf 12752142486) (lf 1144052852273938544) (lf 12752142486) (lf 12752142486)) (node (lf 8389402717) (lf 936856485370658884) (lf 8389402717) (lf 8389402717)) (lf 3211529)) (node (node (lf 1319053) (lf 1144001175227334686) (lf 1319053) (lf 1319053)) (node (lf 97926090784102505085681668) (lf 1062965522482430002) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693605) (lf 1044949475376562256) (lf 7315693605) (lf 7315693605)) (lf 3506497)) (node (node (lf 1279072873453092876) (lf 1008918473160097836) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 100344827939109294114947084) (lf 8560226073697495678984) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826572574827) (lf 3252619)) (node (node (lf 24741897609229) (lf 9371954898024021098554) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632852) (lf 140748226986004) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17181769944) (lf 954862082686615587))) (node (node (node (lf 13490004103) (lf 900806791724892190) (lf 13490004103) (lf 13490004103)) (node (lf 103916399648939) (lf 950373879980359692) (lf 103916399648939) (lf 103916399648939)) (node (lf 1040479) (lf 846774597486788644) (lf 1040479) (lf 1040479)) (lf 3473689)) (node (node (lf 1220629) (lf 927840484519739432) (lf 1220629) (lf 1220629)) (node (lf 1630279) (lf 1099008066416705644) (lf 1630279) (lf 1630279)) (lf 7047274567) (lf 3490125)) (node (node (lf 15033704606) (lf 9371783757939645825076) (lf 15033704606) (lf 15033704606)) (node (lf 8707854107422429315212) (lf 1044923083876270092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856946257) (lf 3539327)) (node (node (lf 11476983951) (lf 1144026463994478656) (lf 11476983951) (lf 11476983951)) (node (lf 103367511432038938879508502) (lf 8707800032884510294036) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 68727732084845) (lf 954870335869190202)))) (node (node (node (node (lf 1138821) (lf 139648916504640) (lf 1138821) (lf 1138821)) (node (lf 31339638579221) (lf 927851481917931592) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272265) (lf 801734202898137130) (lf 15101272265) (lf 15101272265)) (lf 9445872510601273245884)) (node (node (lf 112159649513604) (lf 8264979101420431556638) (lf 112159649513604) (lf 112159649513604)) (node (lf 69823350956091) (lf 12617777247) (lf 69823350956091) (lf 69823350956091)) (node (lf 843877) (lf 103365501976618) (lf 843877) (lf 843877)) (lf 3260711)) (node (node (lf 1237139) (lf 1144026463994478632) (lf 1237139) (lf 1237139)) (node (lf 128107668906181) (lf 6125057697579801018376) (lf 128107668906181) (lf 128107668906181)) (lf 1925227) (lf 3408225)) (node (node (lf 1026919682161262724) (lf 9371900851529957670964) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 62128917192783) (lf 846758103335731214) (lf 62128917192783) (lf 62128917192783)) (lf 13724936101522781798452) (lf 89620801781790))) (node (node (node (lf 2483134469) (lf 1008922877850550356) (lf 2483134469) (lf 2483134469)) (node (lf 103915996881045) (lf 8265096221399022469198) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827027) (lf 129753110380600) (lf 1827027) (lf 1827027)) (lf 17249067233)) (node (node (lf 10671480967) (lf 9298077834343338311710) (lf 10671480967) (lf 10671480967)) (node (lf 21475369022) (lf 950352991003951142) (lf 21475369022) (lf 21475369022)) (node (lf 1925315) (lf 129754989428792) (lf 1925315) (lf 1925315)) (lf 3326259)) (node (node (lf 2080595979) (lf 109955995140140) (lf 2080595979) (lf 2080595979)) (node (lf 15772246155) (lf 1044909887320424456) (lf 15772246155) (lf 15772246155)) (lf 62129722466349) (lf 3285391)) (node (node (lf 57728185999397) (lf 8265042167208377647162) (lf 57728185999397) (lf 57728185999397)) (node (lf 15101206729) (lf 747685509006147604) (lf 15101206729) (lf 15101206729)) (lf 139104664330421) (lf 13087146024))) (node (node (node (lf 1006706695) (lf 837756396002148382) (lf 1006706695) (lf 1006706695)) (node (lf 35737953542185) (lf 116011094310920) (lf 35737953542185) (lf 35737953542185)) (node (lf 761941) (lf 1062963872007028816) (lf 761941) (lf 761941)) (lf 3178765)) (node (node (lf 14027071625) (lf 4295327784) (lf 14027071625) (lf 14027071625)) (node (lf 117111747322053) (lf 129756533588076) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 140751448539216) (lf 15906709733) (lf 15906709733)) (lf 3195205)) (node (node (lf 10551960965571011592206) (lf 116555749425196) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 130305886871749) (lf 1153035862943596552) (lf 130305886871749) (lf 130305886871749)) (lf 69826572574799) (lf 3375485)) (node (node (lf 1351139264859291684) (lf 918844280247222336) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 9003002018649834406036) (lf 846774596413046804) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523833403) (lf 98966986162228))) (node (node (node (lf 1006739467) (lf 86868935147550) (lf 1006739467) (lf 1006739467)) (node (lf 102816351084699) (lf 122606285078542) (lf 102816351084699) (lf 102816351084699)) (node (lf 2089183) (lf 882808892064038948) (lf 2089183) (lf 2089183)) (lf 3440925)) (node (node (lf 434197) (lf 102258876825640) (lf 434197) (lf 434197)) (node (lf 13490512007) (lf 7231754255613330292744) (lf 13490512007) (lf 13490512007)) (lf 15638257863) (lf 3457359)) (node (node (lf 417827) (lf 954862082686713908) (lf 417827) (lf 417827)) (node (lf 61028197556239) (lf 846766899294666764) (lf 61028197556239) (lf 61028197556239)) (lf 1657386792662171752) (lf 878300893987373086)) (node (node (lf 16040583311) (lf 1135020364117164096) (lf 16040583311) (lf 16040583311)) (node (lf 1777815) (lf 747687708834709540) (lf 1777815) (lf 1777815)) (lf 1711436586065690716) (lf 1144016570873266234)))) (node (node (node (node (lf 1597575) (lf 1144024269602144328) (lf 1597575) (lf 1597575)) (node (lf 64324987412501) (lf 1135017065582559304) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007709) (lf 936842191719497770) (lf 1007709) (lf 1007709)) (lf 14093884496544902398014)) (node (node (lf 1215988393071165446) (lf 900806791725056030) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1564859) (lf 116012436684880) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 1044938479052324906) (lf 942187) (lf 942187)) (lf 3162411)) (node (node (lf 3825377289) (lf 1135030259721961512) (lf 3825377289) (lf 3825377289)) (node (lf 7969930299079227113608) (lf 7674584199774221926408) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7181262891) (lf 3514795)) (node (node (lf 10847144904496058220550) (lf 1135006070466281524) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 62128917192777) (lf 1098966279539032078) (lf 62128917192777) (lf 62128917192777)) (lf 16980549875) (lf 1134993975838007326))) (node (node (node (lf 4630814725) (lf 123158389456992) (lf 4630814725) (lf 4630814725)) (node (lf 1098981675319574692) (lf 1008922872280514644) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056403) (lf 107764757299268) (lf 2056403) (lf 2056403)) (lf 3195139)) (node (node (lf 1171597) (lf 8265096195010743402526) (lf 1171597) (lf 1171597)) (node (lf 565315) (lf 116009885696042) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 1062963868517138488) (lf 1597603) (lf 1597603)) (lf 3391803)) (node (node (lf 12550660251) (lf 123151745286188) (lf 12550660251) (lf 12550660251)) (node (lf 42336231399437) (lf 936852085713534984) (lf 42336231399437) (lf 42336231399437)) (lf 139104127639757) (lf 3441009)) (node (node (lf 1400875) (lf 8265069188806141919290) (lf 1400875) (lf 1400875)) (node (lf 679955) (lf 103364831641620) (lf 679955) (lf 679955)) (lf 17248985321) (lf 113262784528428))) (node (node (node (lf 11208302727) (lf 954849988058611742) (lf 11208302727) (lf 11208302727)) (node (lf 1531963) (lf 1071972718918615048) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 1071986464424575084) (lf 15101305045) (lf 15101305045)) (lf 3162383)) (node (node (lf 1204243) (lf 116553870049320) (lf 1204243) (lf 1204243)) (node (lf 117111478853765) (lf 17181696188) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 1071986466303623276) (lf 16443613413) (lf 16443613413)) (lf 3342661)) (node (node (lf 105014166282395) (lf 1144037459110920236) (lf 105014166282395) (lf 105014166282395)) (node (lf 130306155323533) (lf 846758103201513484) (lf 130306155323533) (lf 130306155323533)) (lf 140203773485263) (lf 3473789)) (node (node (lf 1400975) (lf 109958679560256) (lf 1400975) (lf 1400975)) (node (lf 974937) (lf 882808890990297108) (lf 974937) (lf 974937)) (lf 16980598971) (lf 1144021519816441908))) (node (node (node (lf 10403029131) (lf 810734798640676894) (lf 10403029131) (lf 10403029131)) (node (lf 9224227824150619963546) (lf 950352989795991572) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738600517712) (lf 1071960076413943844) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359007)) (node (node (lf 117110136283283) (lf 1144016568389681192) (lf 117110136283283) (lf 117110136283283)) (node (lf 1646665) (lf 720657313366704136) (lf 1646665) (lf 1646665)) (lf 1071984270166769830) (lf 3375445)) (node (node (lf 1466531) (lf 1144013269854847028) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929432590) (lf 846770197829599244) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1990771) (lf 878304192522305566)) (node (node (lf 11289920815357093109794) (lf 1135023662652096576) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1630359) (lf 103365100175396) (lf 1630359) (lf 1630359)) (lf 141304224768189) (lf 113254932676643)))) (node (node (node (node (lf 1597587) (lf 112163273179212) (lf 1597587) (lf 1597587)) (node (lf 64324987297813) (lf 927853680941187148) (lf 64324987297813) (lf 64324987297813)) (node (lf 614427) (lf 103366039699506) (lf 614427) (lf 614427)) (lf 141304358985919)) (node (node (lf 1171595) (lf 1008893184392560670) (lf 1171595) (lf 1171595)) (node (lf 17114325179) (lf 129757338665068) (lf 17114325179) (lf 17114325179)) (node (lf 1892581) (lf 140750106214442) (lf 1892581) (lf 1892581)) (lf 3309867)) (node (node (lf 1261056277933637640) (lf 98960341893164) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8560262142083443753096) (lf 7674593206973476683784) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726059) (lf 3309923)) (node (node (lf 1892519) (lf 918836583665762362) (lf 1892519) (lf 1892519)) (node (lf 123709085573325) (lf 846770197963816974) (lf 123709085573325) (lf 123709085573325)) (lf 16980549861) (lf 1144021518340046878))) (node (node (node (lf 13221568645) (lf 1144037463741677664) (lf 13221568645) (lf 13221568645)) (node (lf 12819259559) (lf 1144030862041284692) (lf 12819259559) (lf 12819259559)) (node (lf 2056347) (lf 130854501482606) (lf 2056347) (lf 2056347)) (lf 3293443)) (node (node (lf 1319055) (lf 1008893185466564638) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 1071972721200316458) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 140750240579646) (lf 7047258181) (lf 7047258181)) (lf 3375425)) (node (node (lf 156132396138508) (lf 954873077803057196) (lf 156132396138508) (lf 156132396138508)) (node (lf 59928820162573) (lf 1098981672299167752) (lf 59928820162573) (lf 59928820162573)) (lf 130307833233612) (lf 3178869)) (node (node (lf 10994736881380117200906) (lf 8265096210403906191418) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728659) (lf 1044923084413141012) (lf 1728659) (lf 1728659)) (lf 140753864818904) (lf 878304193998700596))) (node (node (node (lf 1122313) (lf 1144001175226744862) (lf 1122313) (lf 1122313)) (node (lf 11585104749883086422042) (lf 950357387305697292) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16980353237) (lf 747687701855387684) (lf 16980353237) (lf 16980353237)) (lf 3326223)) (node (node (lf 10403094675) (lf 139646432804904) (lf 10403094675) (lf 10403094675)) (node (lf 7822338331541218279556) (lf 140751649931332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 8707908152260916215888) (lf 16443547813) (lf 16443547813)) (lf 3490121)) (node (node (lf 8191210140627843104910) (lf 7822257255745224917044) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8707854109071898132676) (lf 87970325921804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040911055) (lf 3383707)) (node (node (lf 1958055) (lf 954875276826345536) (lf 1958055) (lf 1958055)) (node (lf 778263) (lf 1071960075340202004) (lf 778263) (lf 778263)) (lf 16846315707) (lf 107214866481210))) (node (node (node (lf 13624500363) (lf 810734801861902366) (lf 13624500363) (lf 13624500363)) (node (lf 12685099188) (lf 122606553661476) (lf 12685099188) (lf 12685099188)) (node (lf 141302345474209) (lf 103365233541158) (lf 141302345474209) (lf 141302345474209)) (lf 3178789)) (node (node (lf 116560313360530) (lf 116553870213160) (lf 116560313360530) (lf 116560313360530)) (node (lf 57729796874249) (lf 765699906710355976) (lf 57729796874249) (lf 57729796874249)) (lf 13282160193960349040680) (lf 3490133)) (node (node (lf 88255274378863047984037892) (lf 918833287546896436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781650092566125265038) (lf 936852085981970444) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846315699) (lf 927848736225869854)) (node (node (lf 12148170899) (lf 1144037459110920256) (lf 12148170899) (lf 12148170899)) (node (lf 5973385289) (lf 1062939682751217700) (lf 5973385289) (lf 5973385289)) (lf 141304224653501) (lf 116559171977280))))))
set_option maxRecDepth 524288 in
private def p24535 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x64a000c1690d021a340bf80010325001e59b81d5164a061458b8169000e095c0f081e315ea2d2c03a851509d635a40df400783aa2c940be8b29030a2c5c0b481e103c62bd45a5851509d6065c344868b0e961d3433f871d03d609ac5a684cb0af20604003849c84d7180c14241eb82fa2ca40c28b17041608541408603169906e6301828082fb07ac0be8a551b1105f60c28b171a5a2bc401788e703d605a4143825704d6348459281b902f90a1e59b8d8d030a2c5c6968af102d22bec5a78d8f16920734692867f0e961a2434b828680fb01f42204a5584c62cda473c1eb0aff2cb40c28b17034215460ed8b1e83d707ac2bf8d210aa11e9620983f88aff07ac59681fd0afe247c12a88ca8aff07ac0fe8b2d166e2d3c0c28b1704362d342fd8288850f061458b81691b1635ac592422d81c203ea0f5c1eb166e2cb40c28b1703422c7c0d78b4709e2352c5a484cf0a1a104c11682271b1e170a116c22d050e180c2e1422d8bfe0a020f5cb43030a2c5c0f58b25166e08b40e385519a5a2bc2116c8cd119e0a3c5a788df0c5a0a120f5cb2d03d605dc59b8d231b12061458b86890d161d2c3a6867f0e3a364469780e1045a08245a685770afe132c3d28185162e05a452a81d303ae076458f8b4b06fa13ac473862b093a15444764d2f830a2c5c0b48afb0066060414084c71a5d36460c28b1702d2089c1128b4d15f6132c01981809b1f17fc1424d4b830a2c5c6c48b2d02d2068458f81dd15ea352c0e98b250a2601d40dd869b0e8e1a046928afb1b1b089413f4d4b830a2c5c0e48d4a9b1707ac5964d89965a061458b821904362bec5a6822d82ee0384116857c9b0f115c1e741eb830a2c5c0e98b1f034207aa6c2c4930335360e15b834105993606220807706a2023a36ac70b0da934860c28b17038e34826bfcd4f0cfd06e633f874b0d2e061458b816903c6359c0dc4d7d811e35ee1a9835d088135e630182889aef038402080fa8a6b144c29a4b4585de0082165c2b707860b2a172c4d7030a2c5c0118037006600bc5a28afb15e20aec1e482e49aeb06845964d7380920f240804d71841a2cb23a2c1af1659190e32187449adf146429e4d6d827604e40104d6b80e2144c0dd46518e9a19426b4c69b1a82065a6b3c515169535960b581f69ac718dc0054d6189b614f20f5c16b032a064c2758053169607ac57a4d5f8e821d343914d5d85760b961ad82e49ab70adc26483c30599063e0b88047045e063a6acc40b079d1a961ac834f0881183e3a586a48c0f181c215860e9aaf0aec1724d5589da14326a9c2b7059a164c6a8c6d30e871cbc3a1463581b615e40b786cd0c6a1a940fc463b80e206ec34d863b0d5207e20c3c1710086061a697cd2f16911cae321872a9a9f1d2c3444d4d82e2012c270818c8e531ca45a34d418c761a32690cd21164934de28981b88a37146c28e84409a5f17fc5a747298b6e2d3a0c2c7290416061268fc68b0e9a1a62394cd1f1a5e347c6a081851a6e1ca26a0c16d1a9534de0c28d4b04b234da0c2cd29168a05c40c48185030d34de69b8b288e531ca46948b451a8234dc57d8b4d0786132459485791a921a9431a873f0b21352e0e98b249a93036c0fa4d4780e206fc287851316923516301853c9a87147c29e463d8c7a1aaa68fcd1f169a350626f8171166e08c40c44d3f9a6a193a69ec2bb009613841704d3b8576012c27082e29a3f347c58f4d33881a0f4268fc72915f62cb46948b45056e132401a83c31a662d1c27481a91a3e16542f28d3b0d1218d43668721059a13fc199852b0a822d2269dcb2d035213a469cc16b0329347e0d484e902d6347c39f4d339a662ca40b884d5031234de1118b369a6b1d2c34b4d3382d61ca457d80db0af207e435286350e7e34a45a284c907861642698c68b0e9a1a9a697c1db168534b60638b068e531ca41178b368e53011c1b4c171030d0d8e1b4842906c51b463a386d08afb15f41044185808e2bec0218af100460adc25d84d509b6137c0c28b4716922d341a083c3059a1b3436886350c761a2434b87291a5a2c940b6851300e2072c0de853504ae17941438b369a5b07640eb81d316962bd458f84e300a634ae0b5819a9a5305c402584e10315349e3a386809a4b131c01981829a47149c03f81c49a43099c59b4d1f8c6a1a240ca454388ae102424345418a8212842a1419782da014c0cb4d1d8ebe19da68dc4d90c09346620f8370863f014418f46dd8e761b7268bc46b081e0ebc2434d1588d60ee420483f89a2711ac1cf832706f533fe2368cfe9a230c3c18483f88a4314842b145e18bc2177c25c4d0f99d6058c291c13500410c7e274819886330c7c1f683188a43148c29084409a1b1c3c283c7530df11416283848f0a09342e09a80809a13113c1e281411a0f1bec3a4866e9a0b19b4681c7530e1d0f7e1f283df0c2d0e7623682eb064e0e741bd4d0188d60e8c67fc2eb06fd33f6175846b07460dea67dc46b075211642424cf98bae183267bc5dd0afe082267ac6770ebe1982679c61719e319ec38b876499df04ac12d42738a4e1102138c273087e09c2676c4e30a2a1552675c10d0266058a674c5370a7212e2673c13702b933962b4856719a12dc623183fd088611e203dc40508e901de03b807b08812c560b4817e95df2c54017802915dd2c565b880251629) (q (ReplayFast.packedGroup 6 0x16642d285518ab2157425c439f8aa21a9c46f872911b218bc1cf88d7119e16a4465825119690e7e200839f11ba11341d985830d1e0e7c46e86f90dfe1d4c38b86c10eb234da1cfc6a711be1ca446c862f0822233c23785510b0616842d1859f0ba2116c46b88cb0c16189c31284850a3214fc145839f11aa119438e82a710951ca66a28443088e1ca26a2c40508c6160c23c870f0e2a1d4c38b86f90ea21b1c69b88dd0b42168c46b88cb076603cc1e34d378d4e237c23785831a6e3494466829f0c56160c35388df119e3494466829f0aa2351415945a78b36169c25c4d4584a2232c0fe824503d209c269bc5c90bd934c62b088d49a5f03c4334c3b30cd134b60fe82709a4b17342f64d2183fa09d2681c6c1055d2d362338b4c8d2f119c34b4b4d88f21c343af86978cee1d7434b46a7969a1a9c4674b4d889e1154394c8d70b422372353c6a7119a04ac2c1872911ba16842d188d711960ecc07a84010cd11ca635388cd051e04ac2c182e50ea21d643a987170d8219cc156814304a203c446585a911ad1a6622a86988e3b09445a646b388020ecc38e46a78e52212c46786b30d4e235a5a7c2ad0e2a1c5c3634b4d8766100408480f3023a1984331875f0ea619dc37c815108320f1a5a5c75f0eb91ca63d086b311ae0ecc2c18401089e03c41e386ff0e2e1d64172872911b92d2614c8113168f07f412347a1853211c43d04b438e1a2dc2359c5a111ba160c3598123026e212c22a8699119d1e8e0e184b88d67168446e85a9119616942a885830d66233a3d0c11319cd1ace22a82e50eaa1d2435987590e2e19cc3a887530d821e8234cc2910d311e863d087a301de09440a18221055a04940f9828b109609d408985e10d13067c12645518d12235c2d085509653101423c4b258c2e1d743af86bf05592c7e2358680962f0a8c1234afb8ea61d4257ac469051a04c40a84af18eaa1a341e34a558dfe1c5c3ac85ec91cf0c1c3a2c6f90ea61b62346c7490df51a2634688df119e1a9c42584710d1a237c46786a710961a2414c811319ce1d141448227048d1d1634688df0d4e212c2c187298b461ca446546a785221a9a394c0f5089e1ca4397c16511b11ca61d987288d131a24142472987fa0f1c6868b708e3b0f1c08e86ab8df21d4c33146a788ce113c1d98583024a1a6446e85a3119603d40a1866d0cde1d4c3a486790df605441ec83c68d33119c2e582e50ea21d4c33c87610d2f05441f286168d1b11bc34685dd0d2e2364317829b0c4d1a5e1fe844f0766160c5b8870f0ea61be4347c0f1078d1a3633d88dd0d13168c13f46818822126233dc5e5050919a61e386378df61d2433781428b7717b423c857f9a061d422a8c5a90511150e2cb859f0971143e38b867a89ff34140a144f58ea619b224cc45b0c62122224bc2ad092719dc3af86be85cb172c2f64287828619dc140c75f0cd509ae197844083d711ac2a141b98b5210342e1419b88ba0b3c1e6419580ca1a243a58644830b13d41fc417d8bba189a036c7170cd1001e2f282828007133c29f400180022d0c0be8b29030a2c5c0b48003169a08542658579000e096459281d703a6076457a8b1f1696014c275819b0d121a2c3a5874d0cfe1a9c0fc80051aea0602003c17d1652000c5a68579030a2c5c10a816900da2c940038b1f03ba07ac57a8075037e1a6c3a386a903ed001e0368b2502fa2ca40018b4d0af2061458b821502d207dc355872f0d1e1a740ca8af503ca2d2c28a84eb000d065603a80531b0a06fa036c17d1652000c5a68579030a2c5c10a816903ae074c0ec8af5163e2d2c02984eb03ee34c40cd4003830a2c5c001819509821ca2001c50f092601b45a580031692135c6a28b3680db05f459481eb163e124c24c850f030a2c5c0b485150a222c945a4817503ae0b9457a805303361a2c3a6863704d6095c0e28b3700da002c06d8afb046606e2135c185162e05a40f58b1f092605f45948515164a075c57a805303361a2c3a686a70a222d2424b81f7041635e459b41eb83a6077c6b38b24832b06540008b4302fa2ca40c28b1702d207ac5a581d903be07945928b1f15ea09640298075037e1a6c3a3868d1aea064a0f5c49500022d0c0be8b29030a2c5c0b484eb163e074c0ee8b2515ea096403a81bf0d361d1c3548d7103ed06560ca8b49000607ac5a5400380022d0c0be8b29030a2c5c0b481d903be07945928b1f15ea0a04029800283d707ac3a686a7169e09ac12b8b370bf60a12135c17d1652061458b8169166e17ec1358d4915f608cc144428182d209640e48d3683d72d3c0f585b7168d07ae3918195169215940c28b170e8a13fa0cac001168605f45948185162e05a417284d703d62d1c59b86031a862c9412c8195163e077457a8075037e1a6c3a386810e8a061458b8169030209ae1058288832b00045a1817d1652135c0f58b47166e180c6a18b2504b2061458b8169034a0654345874d0d32351c0df8af100ea02dc57a41eb966e135c1728001168605f45948185162e05a4301853d0a3e2c9412c81eb15e2071c6a3869b0e8e1a046b8818283d7135c301853d09521504000817d06b616ec286831702ff0fdc1234007833600240df40038d361d1c346819a800315fc2a88185162e05a40ea8b25000e2d242638513039200043a3869b0376000c004817f1afe) (ReplayFast.packedGroup 6 0x3564129891f04fa168c69081fd027204ec1238237047204546d88de3808e03f26f0c0f50285377e1ca8397071e24c4497839d12651b7611b86dd0471377607a86688c7f002c385863e9bb711240928da588d23692434c24f0559219e084811c879f117c0a180e7079d05f6237817c8dbb011c0c54667810605020f3c07b03ce11ac22d812110ca18c42088dcb090a21841278383074e0ebc437886910ce03bc1748063080e13ec08c83050dba199a6ecc0ab19f91bfe38b86fe8dd31d7c3744dcb8bae09f42d186089a43175c13e8d20824311ac0b28680823304841ec811883cf01ec0f3827d0d4e2194436886108c611241278dca9baf108420b81429bab04746e9cd190d85212e1dc884a9b2f0ee46cb419b8772066a39cc73b0e7137461f785c28c0b118430241e783ce373e2eb829b1b8711bc31686269ab3047408f80e701de03c4031891f126a24bc1dc845f0b5e35620f3cdc303ce21ca6e1c07b08ce370c0f3886d1b9b112412a8dcb9b7e2ca26e4c1230285371e2d185c2909716844254d9d88e236726e2c4011a19370e43281e7826e175c14e82771b5e044c0f3824a9b83153c2b94dbf8e2a1c5c36382b29b7b02cc4994dbb81e2050a24bc469092d124e1468109055a124c57a4db995f61b026dbc4551b6b03bc46b8d75023936ce1498cf388ce33ca592c467164936c607c80f7004136be2388113026e058a6d6c12b11ad36ae19384409b53074c1224da78ce61c5c3ac4cf399e605426cdc42b085a09d20bec29b02f9365607381428d6f1d4c35b47018ebe1c041f346c98d961b226a3c7630ddf1cec3774d0d81e204723d1c5e10f45237e10e811a88eb100c1cb84748f470a5c13a8277040a1e8a46dc4f10a19235e0778142919f0c14466c3e302351a5e26a8188850304942e5829302860a0434b484b88be0f3a23dc0ab073901ee467847b11be235c46685cf051e04ac03d884b0e5f351c34b407b919e235c466812b08f6237c03d846711b61cbc46ec4491651236e089847b11be0a3c2e78d9491b307cc12348d7919e11ec46f84670d4e212c14881250212352c0a846a788e2044c686439f8d7e1b1c3af87170cee1c54353815080f7233c23d88df08ce0e7c03d88dd0b96115446d884b0522049434b875f0cd61c340a180e7165203c446c88d71b0f10441dc8d8691b7233c03d847b11be11c408988db119a0a1414782a3186901ee03d88cf08f6237c233863111b211246cd884b052204946d2cb2902121c640a8867d8d9619f26d1c1fd1b430a5c1234d9b80f618c446c8449119e11ec46f846708e2044c46d88cd0b9e0a3c0958b291b2b1c343af86b504b636360f98b1691a311641d6848680f70e7c468807b08f6237c23384730892059c594870f0ea619b4238839f0226170c20688d701e235fc4668d0d826e0a646ce407b873e01ec468c8d9119710442e1407b954611ec46f839f089201ec46e85cb18860a24142840503fa170c1f788db048e212c1458125169901ee22488cf186611ec46f8467073e09442028b2911961c3c3a985c30cda103420988d711a203c403d8d7f119a175c6864d3388921014594811d1a631c4468cc7490cc9343613e860899cf1afc363875f0e2e19dc38a8151083211e224bc49702a1236e14e8ce688f711ec46748d38bb6176425c4751808203ec00c808e8c430ef42ec858088f70e7c686862d0c5e237446d88d908c6111c31088d30a560e5423d870f0ea619b437187510bde17c4210841d02860d0c07382c10786235c46ac3b91a65188623786211b2a0e7c686862f11b218b446e84470c42346446a884b024a23342e6828d1a8a1d7c33b86b515ea096c08281f3054a091a46ac46316521c3c3a9866d1b3611bc46a4d199a1a18b446e8d8d0c5e2364223846308de0fec206847902ce235c38780f10ea619b40a1812b119a23562ee82a10c551886686862d11ba363431788d9088e118c23785451a6211ec386870f0ebe1d4c374866d0c420fb468c816711aa0e841938d9f81520dea310cd0d0c5e2364231862d11ba111c698847b0e1e1d4c336839f0c42366e466812b0286039c6cc80f111ad36661dc8d9a8c433434310846f1b32212c09b81131b3b029c0b14d9b88ba0f3a6cccd0d0c5e36340a581669a63343431788d911b60e3c6984d9387720f3a6c6cd0d0c5a237431788d9088e118c46d839f1b1a364c5b8847b08f2235c1ca839707f60ee446988d108ba365e16783ca9b2711bc6c988cd1b2b177414f862a9b271c5438b86c70e1e1d4c3a888dd04ae173414285ef187e159c1578c3905160a34060884b022605826c8c3a1064e0d826c7c4cf0a79363668685450c5e236446d862d11ba34c42238463073e0e3c23d870d0e1e1c543af87530e2e1ba4336873d1a32171427c85729a33103420988d711a203c41748d190285362e1dc83ca9b131c5c38a4d0d873e34342e14d858a32000a6bfc12b02853436206841111ae343446c4d79828635d627a86629ae30494084828702a135ae67a811c9a1b110c5b8870f0ea619b46864d6982122bd2686c46f01e2050c092812b109623342ee82a10c4d01ee23184430766118446980f107220b0c1e28d0d00f5359e23782a90c4d352e33b8d478ebe351635f82ae9a6f13b4267850c8e5318b42e1471d854a32fa353c3d908f11a3e2ac84b88b3f))) (q (ReplayFast.packedGroup 6 0x62a245c46b091512262358488890f11ac243448588d612121e9c3b907a50f361dc83cc87a30ee41e84331857e0cc216fc2bb05bd0b8615d82e086f711b41bd42f5857a0bd20e2c17503890df6236837c86f311b41bc437f88da0dfa1c0c46d070118ae237862a8c4b11bc312420982ee08220b0c47102c1056e238815a82bb11c40ae415f88e2057a313c46f0c4d18a6237862885330a646d7494b8ba2370a4a4c1751a4525162078cfa926b11c4675492389f206c418c8d2917f5237601f806a919f044c151816388e2058a3aec9310a8214ac5a846fb8a56338a36dc2eb074a0c72347c931126614ac19183428cdb0c9c1b2466988da0bac1fc4665843a087c63445738d6e19e21e5c457081a0ee42db83cb1a2a134c6da43c583ce24ec22a8935076615cc2098665080203c4334862f127a119c2e586f9123e1b6c241868f10ca04940848281124a07f46b88143051619b4337817f0ea61d2433186fb02360f1402f82c1062d1a3e33281650db519a649a81e70ae61994209893b0d1e059443288dd0802049407884550cd11be62c689228db7079c2b986651272104c49d86db126215042958d17075e10a43ae8c4e8db711ac22c83a9090d1a3e2b98665091b11ac20983af091919962b98413126a0ecc0f3893b08aa1ec43d9893708c60ff407886650a12142c594870f0ea619b437c8697078e24942c1858d0bc2247c0fe85c30c6611bc14d86210d1e18aa332c0f107fa118c20983b308aa2ca438787530df20f1c2c185c48ae724d41d981e71276115403d892f07fe15cc1f78411126e03c4031846316521c3c38887530e9219b437c8665078e046c2c68109123e219434b892505322d1a34bc4551afd15ce49a892f07fe0ecc0f3893b08aa01ec46780f100c615cc36d87530cda1be438383c505820b0c4988459128618bc241893d08ce172c4a281250d2d251621181410642020c1b0494388b211ac1d684848db7198c08d81090d2f0594432457380f624bc49c84fb08d624d449d87b30ae62344498463b8b1a18ea2b9c3330a560b0c2a08c550d2e312a1e7c573079e1b6a373c7590e2e1b9a491c3b308aa248a49fc6ff0eb1233e49783ff03ce24ec22a807b126e03c4031893909f611e41cb88ce925704940a149298b9611542f6492789f217122ddc4630b75248e2f680f515e123762c185c28e8b1d14180484b88c623723aecdd9071224ca34bc4d305b918ee22a8ddc88f3118c23c457b88d204240a84499889e03c46bf42ab82e21a5a0f3cdc11b3e079c03d82ab081a1044209857b12510aae03d8d9f04aa367c03d81e7124e373431d895709321d74155828d02ca21ca3aec45b08d618c424289230d821d4c3368dad08a60eb44a4463b88ce173c147892b08d6116c31884850c760aac59286bf0d860f941eb875f0e921d7433286190a9e343408f811d00c6039c425893f0746252a31dc45b08d618c4242849902ca0ebc437863b128524ae1558b250d860f941eb87490cca37b2493cdcd12560954235845b0c62121415986c30e9219944a2811900c60ebc4934dbf88c636fa6e6c4631b9936fe6df88dc9c03039c6c9449988d612622eac5d50ba612e267ac42d087e18324a6c7490db525061d980f11afe341c1e24929928224ac4a6871580c6095438a457b84aa118c2bd89271252018c07888dd10d334c408c457b90d20a3c2bd494581ce03c442589289247371c491457b8b9e15ec1eb8b248d971c646bf86758d9619d2434c94512a6018c38ac44f01e204646ba8d7e8c77101c0318109023e33d457a457b8256112423185cf051e11e4386870f0e2a1d7c3a987170d6a1d7433686c704b6097430b86191afe0514434816f01b615ec28a863a8d531d1c3544d9f9b3e24dc235845b0c62104424283af1c013816129891e9c0301ec4978d9f126e1044318845b08d612140f389251c02114c1d689309c03018c20886311b8e247c6d6825301de19bc68c8118919f1c443a486db0cca233a6cfc07b03ce249449c8d9f127a37062e882a51b85367e202846311ba1c443a486db0cca367c2068413126a24bc0788063072e13ec4674d9f88c62374386875f0eba112438787530cda36b448f85a31bfe219408987110e92199436d87150e2e1cf438284710b9e04ac2e284f91c0624bc7008d9f1b7b377c1c78dbc9b3f0a2c08984f908e2029c0b1843d1b3e37044994e03880a018c1cb830505ce0f8c1fc811b077203c449a4e0188e2119c30b861907ba15142a7842312660c8405982eb070137fe2248dfd8b9e04ac1498b4d969a0f64679c3d719e5367e23882eb074a367a6fcc4711bf137ee2e88d669bf30aa40ae4df7811a00826fac3b30789079e0f3868188d6116c31886810822034c2424df381de37c66ea82b29bdf0fe46dac4ef0a1935660a1894789ea1b0239bc44f1b7519de1748304879f1d2439b41e783ce049403d8d591b6a09540848def0cee1d7c330866b1bda0fec2038401128225341dc85a108be365c4a38453079d37be092846902a20a446e789569bdb343408e894d01ce37ae206884a9b6b01ec0f38d591b6a11a46e78de9124609f42d181fd04aa042411c80e71a6537a61488dda9b6b10141278449024a04246da4de782e208da6f2c4ef07f135660f3846900f61ecc49b87b1089204242028b291bb61c4414587490cca) (q (ReplayFast.packedGroup 6 0x253418148cd860e0c141e188cc9bbb1134079858d078d37662d08d8a9b9b044c15382469b8710ec1b34dbd8816169416a8d8a9b6b020c1b34db38bba189a6d7c5cb0c29367e27c831a9b2f00fc01c83629b070b4c18b4d71865212e26b1c2010b01356e210861690cb10244324d53803203ea6a4c56106f934ce2c18e009a5f0bac1bd4d2385d20dca68ac4d70b89343e26b853c9a1b0ca42204cfb88b633ea3afc1150ebd342620888d099f71044318848499ef02ac1be4ce7821204940a74cdf889211e4092870d1a3a053a62ac5070e1e11e237ec2c31bea0d0c37286fc8e8b112c16187451be9313e0868020977b172c30b4ae19bae17b254cc2a912951d563aa85ec86ef024417483768e0b18fc382493b89a60b8249cc56506e124de22a8d249267095c14246ab8d56046a498c5d10c4d18962e88624925f0c8c1b8492589ea1c7a48fc44919c523760fe82448ebb362c6c980f905c10c062e282c109f20c023a6c343083a17ba36dc04905c11a3e20685c483d707ac04443cb8c5e05f21e2c371083e050a173c54f06e107ae31c865280b301646cf807b078a24ec22a82e7125e018c0f58407127213ec34782c10db61504498852b18aa2c2c54f83b9081a316c3d985b700d600ec1e841eb80b20f140f5893705ce24bc1e5839712710f2e02c83c500f60b9c49780630772103454c8b070f6601ac01d803f07962ef202cc059019e0b9c497840700f6018c6cf893b08aa0f1449c84fb0e9a1a3c160875d0db70e0c22e83ad0db624dc68c871119c51a3e1c183070db22534371871108ee24dc1d683a70d1d1d3603d893909f60e0c6cf893b08aa0f142068483126e059c67184710e22253468c81131c051b6e2068d8b0e9a0f321e5c0ef07a216a448f40bb8a8a0dfa02cc07b05ce24bc03183c512721b6c05d80c307960e341c98397126624c449b8d1308ba0c9c02c88dd06c10f2e173807b125e018c49c84fb080e367c49d8455078a10341e58865126e338c388894d1a320c141838ccf07c60b04144811b0b521bea1e5c2e700f624bc03186db078a10346cf89250b6e0f2c49ec06b007600fc1e843cb8772103402a805907960fe42378632924b01ec173892f127213ec6cf893b078a249422e89310a8214ac66f492580f60b9c497893909f6018c36d8ae1078a0ee420687b300d6248e01d803f07991ece08a805907f11b6e4978939078a367c000838d072624cc36d89308ea70b646c546db88ba0c9c06380bf06ca0d841be82d91add0b9e6cf893b08aa0b9c36d838307560ebc49c89310a8224dc2958ce30e261ce4068875309f215d23a9cb0b00f631540d98c2e8db70b9c36d474d81ce16a470281188db70f140f589371b3e24ec22a893910961c3c38986e30e721d343a98939072a377c49880b50db51d4e49c893b0ea624c42a0852b189d1d4e06286da8e9b07ac49b840d0ea61d346294753872a0e3c4988933059e0bac18b474d881a01ec583874d12461d4a173cd9f127611541e2840d05ce0e0c1d283ab075e24e44998931126e0c8c2958ce30e1e13d43718afb06860b042f785f11bae160c37dc0e707a10b9e1e2840d05ce21940b389371b3e24ec49c87b31b7a030c36d89310a821bea432c45709091ece49c8d9f127611541e2840d126e059c6de884b0e1e1c4c37187390e9a13e42ba852b018e1b6c49847b18a5217ba173c0cd05cd1d7e08780208db711741678b5106c60d8426b832f865214f2173c9390ebe367c49d8455078a0ee420687b10f6611ac22b862f02ca24f443282e70a1614242db8d931b16039c16b8d1105020454087892501f600842f081fd02761604220832f09710b9e18e83190db60b9c16082cf126624c4191854f11af0e24295834306e21ba4370475f9272367c49d8455078a103449b81671b7a212c38787130dc61ce43a684f90ea716dc5a889310a5615d23a6c3190db60b04167868e8e9709446f9428188aa0a023a4c4631a651d1e2318ce68e8311a46b8473b889e34ba1cfc463073d1cc62648d528c6b084431a472d88e2343a393c3b31a111c7e22a88d68e2f13146c1447d82de352218fc1ab063d064e0b58192859b118c23e41f982de07e20fbc16f03ed07ee0b781fa83eb05bc0fa41bb82da06ea0dec16d037906fe0b681be85930adc16442c7856e0b1a0c1c2b7059905a60b4818286e711941b943c787660f1a30bc4670c2d053e234814e82a711a40a9461988ce186230ac4670c290dde232837686e311941b8437588ca0dd20c0c169030119ce38b86728dbf1c5c36f46398e8e18e2324c7470c911c6e3a68d628e171d343a046cf8e9a1b3a372c73b0dc91a8e39d86a287cf1d241f346958e921a52320c7530c811b8e3a986e28d631d4c35846a18ea61a82381c75f0e051ad63af86b48d7b1af439847098d7a1c9a37ac6bd0de91b5e35e86d68cbb1c2c32e464b8e16192a24ec74b09391c1e3a5872c8caf1d2c32b449d8e361272382c71f0939108e38484228e071c1421146418e0e108a1f3c70307cd002e320800a8c7318e40054ceb8b9e04c46d9419982d6066223ac46308e90546234815099c7101423bc46308ed2d46205845d1b2d186e233861a91a311ac4684b29806a356a2bec1770af92bc60bb8cf6831b05c40c642dd85760b72171c2bb05c516061de8580831305c40c4418b82e2) (ReplayFast.packedGroup 6 0x37e26eec4011bb91c5e01887168e77102439d4e33846a396a5a6c2030c412a4e07a8e328d73172c1488b4c8a1f096c35c86b70a1e1d84549447588ea0e5c38987390ae9235e191845111ad3a8e31d84210df1378e09b84710bae1184220437386460dca6efccaf16f60d046554d5d880a10044174a558b1a2952632c40908ae362a573c2bf057a0e9c055837a95bb0aec15f8459075a0d7a3dbc7b70f76153c3dc4ab38bc61102555cc6519292a4e0988a898526185c541c3e502a129ce15d8dd90f9529be09585f094bb10341e64a53923e34146d64745810e04fa37ec113049501e603c81c4865b0284196837a8def0ba42298407058603c46fa87450dee1ba437e4a4b889a377c1e3473b88ae0f322f8c4010e7517ae208862f1c3a18a46f1862689ef17ac20b85f0897714b42b844258ece18621faceb715210c7e0e984f6816b02d41fa8da282d705ac18f43eb94a22aa40d18ab2816b02d454880c714b908fe0218e8e816b3a8c52e820b084a0fac5298a890446089c1128d931d6e2a4c11f8a7314fe2a0c01984bb030219fc6a7819300a2014c52580b514dd12ee25d84cd0996131c56e8ae7008a3572544cea308d611c40b38ea91525294e751846b08e22aac117822502ce2a247548a52955729742358471050a059c55583eb0b46171411d8ecd89aa3aee021818a95573a8c1118ecc94a72aac0d68ebb14a53b365498a7f1512068411f8a829d4711ac2388ea304aa059c5444ecb8af207ea52eceb714b93b26098857a9d8f1354762c03d03153aa61fa8ea8954701943258684953f1434254853e950f08941234a5d94ba2a8c7628a9f150e2a4254fca9f15213b165448eb984aa01ea543c3f51d72074c54381c714fe088c1234a9f9d8617fc54f81cb03aa2a1a761c46f08d618ca760c3230b961d9275fcd411a553af628981ba9d7703345494eb987ea092a676c36d19d93ade235847102cd3ad626785c49d6319fc30781f69d4711bc2388ea308de11c475888511d670a4c4834eb188de11c4146828f10bd3abe14582469d5b0e7c1574eab80a20662754c1db04913a9e28a81ba9d4b014c0cc4ea391de213c750c29111ed066627581989d3f049422481409c5b0ff47164e9d8a021a4e38486929d37086463c4b15805e2c5274cc0651d2f1b5c3264a1f81de094c3a4437385d20e2c1b943918722282c1c58a1e940f0e545034a0f87120e345044a07871e0e5c5034391870e0e4450740558a3214ea01dc05500753766206845f1bb1380e18884d3007e0b8a6b2c403071611da640c40305991d961c7854f0eca18541eb83e108ee380c1b847658ec61d943778d8906e20f5423b4c6388922d3c23c4b2f8af23592170c03f09a60c441704b218186033c1b04b19964231ac63181a716312c8659781a1035a2c82597cb2f0346320274ac45f08c2355a01dc03b00d53a367468c7a98cb31c40e38b7e96ef3a546328b7703922dba632c1cb18c93a565c18c75038e3262749c1cb19913a4605b80cb06f53a3e26d818a9d1b2e240e38c9e9a37137c0c44c65839a31922d5c45f0b56346c6c54e8b83922f02744ce371b593a1e26d81889d0b114c04381468293115c2048488827f04fc20c81489d07111423b4e81808e012c1e64e7f8516376a73ec7390ae13946728870e9cf3362c73c8d929cf7364c6c580e11cf3012407d42f3926a04440b1872d087a0bcc1bd411187ee04441bd832d0041066e205819a8a47010402283cc82bb05740b0815f0222148a73bc09f0146008273ac40508f138be71785009ce710ec1af4c5585921b3c32c40a585e602941bd45738ae6096a0aec133021a0572221c44318a939c60848e469cdf04243a44e6d8e1e212a1bac32306e91ace07986b2989f175c13a49398222313a173c39306460ba417346fd87260c8c49c86fc9ccb11647324e6b881e0ebc18e4e6981e22f1a733c1250af539961d6848a9cc714ac2e685ee8d6711343594a5594aa0f1a730c5db0c55397e69386529cbb14c42f74e5b808e396626f818c9ad704246b5857a9caf01246ab4e55882e11e2729c55f06f93946371834695a72b4c6204e4f89b60632726c2c31be924fe49f82e495a7307c10a8bf6958b2b4c55482151589392e095845502893926224892a9c8f03bc3a44e459a323712721cd790235040e33986b881ff040c00880fe9c831d64339871e9c7f1c0c335400b8dae002a71ec51f1ac138ee078844f09fd38e634b8e379a0a212a71ac0f11c67113c425870f09ea24aa27fc4ff109538c615f84409c5f1c240054e2d888611da715c4ed11a5378e2e385db0bb213b426884b89a4307f46908239046e037c6f14e2980860632713c519097137b636882c88ab704c46f645578ab6155c25c4e2589b20b82711c12502a1388617a83f89c3f0b041b340b185e602c468944dd89ba0b7270ec62f0b85386e4958e199a0a11e270bc04f001538562ee862a86f30bac1bc4e138e1e2b8627a8afb15c1384620e83469c1f1d646c48ce29c1b0c8c3814e0b85d224ba704c0a50041315662a83c6815f0b8c26c8364815b02b405780209c0f175c13e860c8c4b18b43124205840a1602702c4e11aad380e37787129c030e1c49745438aba15642a14df38a3214fa473c2c30896239c6fa4ded852615ea6efc93f0bd1351e1b88d470c291aae35583c68607)))) (q (q (ReplayFast.packedGroup 6 0x100c17483029f8f044c6ce4595899216527e2cf870c553f0e19d82fb0591354618682dc8b2b0f0c1658d510b293f061e182cb1aa216421cdc56706da0e6a652c4a90a1906f628981bc8427084c5e48c79042e319a109c213179e08545f04213843e084c65241f98af207e27dfc4cb043e00cc0c0469f8132197434f4fbd834206027ddc1130c563ee621f81629f6f0a443a04fb582ca12327d9c3af1f63103c2424faf8266056a726c3a71c9914d60e485349f5b037c09e4a2988a611545144fab88923a7c7d4c4f50e1e338a728c323070e14ac7288ce29f4f059468b4fa5892a07e274bce9705913e8e6828696985330a460882591839063601e84d503193e8602786cf804a019225fc4bf02d61a2e16486cf0d153e7e6d88d86860b0f641f183048a4b14940e24f9d994a31e41068cb291b31c3435a88d904b51cbe2e58291024a1cba7cdc44d1f111ace12886b29c43115427a8afb0d2e38846924f398cd61d3c34b89371c43039c79c45b194ba16c2035c05700d51cf60c28e20882b03bc3a043d58e661cf43748d8919c60b3420a83d506e1383623284451c193e6606f80fa9f2f0ee41de85b09f2b212c38c86c91f270a3c1574e4d815239340b28429085a0dec1fb815a9f2303d45ab4f8f824a0542244c4110c5e12227c6c29104a20ab27c5c44908f13e2607887409ddb04141fb8eec9f0f142c28488d2937b26f4149828d13e126f64d0829113793e162238ce29f071c3c57d8f81888e3d8a3a9c5a5081a1d4a75bc251092539360b28eb687ff0ffc72648cd880e233235cc4470d71044608681108d57100435546f787121bda7bfc5a116a13d962238f64951304c45a58d1d0b9e2a227bec2910a9e186a7bdc24f05653de62848e5585da0c522afc55f07011d1e2a28f128c3734745a586190c36108454143df85221afc36387471696362472a83de88eb13ec23a4d319a62046a7bbc2bf05760d9a7bac5cb0bdd237e46f811e9e9b15847b5449d893a163a0e0c5cb0c3102060e0808093a327447a689d693a30e5c4e84f6f8a5a3dba7b9c40d1b31054e08481529ee30a947a18f1e8b3b3d1c2ce84b90b5a3d1a7b7c38f0ae138c61dd8e309edb06747724f6b81563da61d0832706f93d9e2e684471e363d962bf85ee9ec717347b0c52d0bdd36ae2368daa9acb0b6c1e6430387160c0c6b24f4d872e3d327afc2a50146092a7aec4491c323a7a4e8c38f13a13d6e32980889eb30bc41fc4e1b8892386a549c973152627d2777c3951ddd1a2614b86889eaf03c41e34f5581e239227a9c0f112dd3486009801d01f5188673d86208ddb09f4690441b866e112a1f3c39305ce153c19182e90dda351c20d83e69ea334644334f4f872e0e544e74f4d871627b27a5c4d91aad3d260e48c129e833d041564ea1851a3a82640c2e919021c343748e009e8f358c674860c9e8b1b041594d959b2a364a7a1c17702e609327a0c6c11e7f13d46eb4f3d83ca3c4279dc125092d3ce62c18d869e6f113c6e280f11af13bfe08a8efe80bb019c08a805c9e6b10ac3134f3381ce1a5a798c4d909ae362a797cb691e5b010407e4f2b9aea219a794c36106ca136429e49b988aa14c42b98da70bdd26c6254853c935b26b41cb838b137126b64d6838f136112c6258853c9e4f0b6c1b04f2587560b3c1b04da5888e3692791c5450add3c860148180815f02bc1b04947928e0aba39fc9470ae5127624e873e8ae7114c043814481b3036406d85729e170c9c1d083649a970d0c78585e882a3352c0a84e118ce219d4372875b1c21382e1c28e0a8ae715cc57a4f1f8aa23c4223ec60f08f9024e04987049e3b0b3c205865100ce0c5a16cc2d918c90c0e18187109e37111c23c4f19867205123a6c4510e993c5e4a382b29e2b0a341528c3492c70a344b14efb85363bea789c29b1c29397626c82dc8a4f114472e43318a4e0cc21a4c6e706912d1678583488747103c17583a3062d194615e8b448c8f19443234f11854a18aa787c6410cf13c361d380a49e170b042c18c649e130a943144f0782d601440ca4f05874a33fa781cf03134a0a444e34f03851a0a4c4ff4e0598d232841098bd0956712cc25782bf156509860258e0482df05b40b782609c9f011c7274f0181c208221a5c4a7096214fa1a2c345082a0d2a49dc30d12753bfe0ce824c9dfb03841234efb8ac238521f7c3ef048d3be677a8c2e9def137c75d4ef59782045c5854335866a1c0a779c2450496043c1044ef18b9a172c4e54e0984820fe2050c0a11c113bbe1c389ec9ddb053c04883809caf136472b4e61865a1d7a02ac0551cc214ea775c4451ce933ae0848cea9dd336e41594ee78522125c2108b249c2338442f74cb7996e30ba708c4171c2132ee29584f6996f32ec2418cb69dcb0a5c46e4ee3857a0eec1fc4ee18a5e15c2051c1df03b618aa02ec0a3033a017276fc1d503a6092a76ec17702e6092276dc3bd0412092202ec2ef00b93b6618e831709a6355a225c3b30896190276bc7950f32008276ac54f11153b4e0558d2f874a34ba0b0c11305460582768c54f1d9f0e242b84eb7874e121c1f683ef06f610f40ad4e4d88963932359c58d0d65398e2288e6291cf0ffc4734ea98a3e14fa1c8ca070721283e1c78a0e965f08445974e9b843a3a6a34cc1250d31396e01e83689c3b104470e4df98226) (q (ReplayFast.packedGroup 6 0x6fa0fdc6a90c72126c0fd41f9801613840e5847d1a522d8c0fc80cb188d07e60e58b6309fa072c5b18ecd189215ac0219009189a30ac2618bbb043a061c1118c2103f2031458241f9836615e417f85050e421c8c307870b03f2163c12b867a88fb002c6948c36831f077c5f7416b89d206ac2808693032d035e2b384eb06da02642aa86bd0cbd002e23e81f702d640440058041822e2eb2005c1f702d613840e58b5908fa1a0c06b82250466300c10581cb16b2002c5f985790081060e2fb8c048083010401584c501962fec7e186d30e86164407e40d7898a060a005c02b098a0adc0b680d7016e032c5c88bfb00ea013c0058fc28307010401582b702da03fc3a880fb07820ccc06b81830dae02dc5c880751c2d05ae23e816b0d0613840e5818f16ce125427ec22f030d12566168117177d063e23e868309c2072c26a818f1d9a2d7c08b8b5488fb05ac27081cb08fa12545758ecd1611125676380c516cd11f60fb8c0f15f905ae0b582f905fa13840e5847d15d603445b2447d818a032c583416b82d603145ae868302d6061c111822f04163bdc23e8b010c6a2c3223ecb5d0d0605ac0c3822f04163bdc23e8aff172d11f65ae816b1dee1a0c0c3820b045e088c23e8bc50c6a2ed223ecb5d02d63bdc3418187041608bc0ee8b8d009e138403a81df03b600ac11184c5056e05b423e8c251862317406d81b30aca138c717447d96ba1a0c0b58187044608bc10584c50c6a0b2c6148c1d08fa1b320b5c4e10d062d7426281cb0a52125480683691cb62db40238aeb16aa0b2c36686d51a9e1c940b58b5b03be2dac2b284e309f91256105822f04622d5424a8b6c8c6b125457b8bb30af218d25cbcbaf092a30325c6cb97092a2e325aec4e1039607dc5ac8c1117de2fc40ef8c0116ba0cec0658bfa96bb131416484e30aca1b545ae4c1183ee303c57e8aff83562bfa607c1f709c2072c0628b5897e300ac0628afc97631c242814b9383be300257fc4e905fa00ac26284bf02d614bc74e46838a5207dc5fb900b00860da47668ef718762bfc5db8c4104161a0c24ac035098a0b2c2ca8fc10daa14b424a8b5d8e4a13f257fcef71882010c7668c3b06d2082c1148c27183e2bfc341c2fd0d052bfe2bc86350d0703145814635898a00ac0d98635059214c4297858f1abe141231ac6d30daa1d0c392858f0a5a1412165c035059513860fb8bf109c2011c1b4822f182513862708bb1202a2bfa270c1f717e214a472d8ec509be138460d8c15018a402c5ae8223045e18d20fbc1c9039a2d740fb80c515fd07de0e481cd16ba131c2948179005207dc6259011035a032c60b82fb016e032c5c98c17009e3a647e141f78a5207240fb90151d1507e606d8eca83ef14a438b81c9039a2d7480980450052131c60881810cfe1a0c3a181f7183608cc80b41f78c1e3d241128c0f03ee0f0407e80d703f107de2bc85930bca24cc0fb4f4981f6035c07081f9181d304610590171e92086c6085017879203fa809c1ad1821312e6258bf8a0232fd40e48c10a01b38cc26f8e591c5200f480990111df2072c8065015822e3042809cb5515d6045c5af500ba0162d827a4cc1b03923162625cc4b03923052745ce8b17611c5e7a48c3c8b230f042c846359762303c60883c30c6a1c5a808cb0b03962bfa807cc13038e2fda806cc11022e2ec2805cc3d0396304a804c2311cb11cf60ce873ca00f059480040ad815a1cb2723c2511c8d3ab62248eaca00b34a41e8500382ca1e8230dc2910c35236609588d898c70a3c631411f87ae047a800c0a702c13ffe22780f11ffb0a343a04ffb92720fe26a2c291151235127fcc12502a20abc1f286bf0d822d2c27a8dd70c2d37d60788df49fef38dc6bf407380de01cc0a04db3809e042c08d4b458c5e36ca373c6e70bdd107633886750dca1d6c2f784f7083a2d127fac5730842149a7f9c0e71fdd3fc62278f568eab1a3421087549ba70acc6e981189fdf16a47b94141889e03c40a04fed88ce113c1d9812b0932173c71f46cb81e2112420286cb08ed3fae6d389289fd319ac27a8b4b0e1e185c1eb84788a87150c3124fe784aa0aca792c4d30b7d3c767f2843d085a0eac0cd8f2501be3e640458f1d1b613f9621e842d07560b4c04683609e6b3cd42444fe382ee05cc1224aef80562bba7f0c2a112953f7e267853a81670aa4059862b087610fc1c083f702c521a6434847880fb252428f807d03893f761298cb49fb705dc0ba827a84130ef410449b1893e26c2790c4cb1e413f6614881250b962c941f2849699cb37946888cd3881a0b8a3d2c7a50a19332e6658ce5198e15946644ccb9996334c2b58cd69faf04d40ad4bd1835a069c63046658cca2f42650cca10422086c6334ca198d2085465046658cca32ca6f0c44f1bc1080e25c85e10b36080c2c04fd584ce082258ac4c7039a2c527e9c6e9169624bc7e8c3e10c29253e298852b129d3a0e22a8f608aff15fc741450f8b9e04c4149850e9c7303bc71c4fcf88aa10527e6c0ef09fd33be2e68cee9b1b044c6c646b9824a1ae27e5c58312511abe12a849281b3173414681310d320a0422a850f1512036410b81f90af21d3c3578f750c86130c2c84fc98a9e3f22686cd0d0971356e07f825101de2f4a1efc2a50bd50e7e35f83df073e2d2c1eb8d5a9f930a4430d8d448607) (ReplayFast.packedGroup 6 0x154c2d983fa893b063c15d82b5002a007c00d80170ed21e7c76b812b0b9e0a3c6ec87850802113c2f884991fda19ac33784f5064a1ad45a5868d0d82096c30c82ad0af2154c1fdc2510939063e0c783fb0f5a1e14387872310961e321fdc5cd08e2209c089872111ce0fec41788351e360a3c15188d8831f17343d4844d076612cc12b84af0bca178c232812b093219ac27a87030d821c3c191884b031e209c7c9883e8edf153c5e1418f8ede1df43c680b508b2063a1bbc25706ee1ff409588250f321eb4387884b0f1a1c8c3d587848f5b0aec27a8afb09321a5c49b87ad0f09209623782bb002a007c2e88dd90c5a063c3c280fd08b603c4409c167178d1ff615d828d1d6e1ff44098fff1bb6205641d8dd9105d204e208862f0e463ffc4198dc714e51ff66b4867915f61f143f2ce1d0b0624da3e2c131051a36946b4867915f613d415d84990d2e24dc41787ad81ce160c46a437781ea0ddc41387ad093213d438782a716e2252c41d47ad904e03d41bb8401093213d438787211e36104c40a87150f591eae2f8877f8b0638721bbc8270efe21c41bb8dfb10650dde4178d5d1e361c3408987211ace0a9c3748413087e18a440981630a8a0e2c1bb477f90e218b43178833105e357478d87190d923f9c3d547238576005400f873b18ca0a862d480fa81eb0a84208872301ea20ac150862f02fa1f943fe8eb71ffe1f140dc88248e8704946bc886681eb235c3bf82a10e8620a422d87fd05763764318882512421f946e587c501ea113c7db492185421d0c414863108221ff446b877f1d6e371c3e248d78542209e20887208e871d0c15087fd08223f6439147a988021be23a1c7fd04aa1ea2150c827080a1d0c4148f1b0e1e13d446b87c512422094150877f169212643f242a1854220ac3fe8de9104d2486150882b0ffa209c4908de90efd24863fe88d70f8a02d408988e7881a3b8a46bc2a110561d0c41487fd104e101478d87190d921c3c2838ddd1f1a20943bf8871881a1c823a1c2a110561ff4413884b1bd21c3c3bf84f50e861a9c3f24743857612643a142a1904e0a843bf8871105239fc4a548718efe101478d870f09ea0aec0928e490e3e039c07887c5104a183e20685a907a10a86413860f0fca04dc1508fc68c1f1014307877f10e220a478d870f09ea1c842068499104921c63078a990efd183e30787fc8e873764412472588d6104477147178e2e2fda391c77f0e4311c40898ee28d7718e435d471b8892294a385c45b0909035e28880d68e0f146c6c74369808e08bc1b446dd84363c8236bc4110c5e16fa36ac2e90586235a369c3b308a20c8c23280f10dee225c4ce81251c7e1a5a35ec84b01de384a354cf1b07ae2ef234fcde70db91a4e2308daa8d07153c7e9465981de374a2c7c6310822371a24ecff11bea132424e45138a26163c4aa4643887a0d7a300c0ef1c91144e30088711bb60424425870d1a3a016457a892d1d72144a300c601022611c4425870f09ea112412b8dad12420a1424c8d7f12a2039c1dc85a9081a0f447f7823d07f217141848d3c8c6b186c5a1460f82620a3475643d988f20f6457a46018d4e24b22c7c0591d72163a2fbc28d02a1163e2fb887109260424496858f1e7517de0b287a10b270a1461345918b52361a2c7c28b168a256402c82910d4e21c2289c5330f4221c473889210a2625642b2cf130aab077c77245138f42144c43845338d4e11cc0b3451385220162282c3890a56172c7ba854f1fa61d3a280cdf902c210fc79e44fd81e20ffa079c25101e6219a270ce811cb1130e09285f084e709cc13d44bd981606bc5f742318462346a24acd75023512460e1827a891f09445da447d852610521b5cd751b890d462098f870b8d07ee5e88b1c83f318a4715862683ef24ec2df418f8036007c09e8e308307018c07888e682d73a1c68d8606811f113c7c44045824a04246db4041824a35aa005c453082900160fb81f917ee0014144800503ee13840e581f916b2002c5fc901117ee011453f8a7d0a2602dc13f8b91018a032c12b85d715fa2fec027849b1802063c02080770c02301203bc0451b0101065c88257009e01d409c81bf0d363504324819317de11f4032802701f62eb2002c1f709c2072c0fc8b5900162fe48088bf701962fec06280b715fa2e440028bfd097a0bfc2b5816b17de13f4390870719da2e4a002c0cb17f6031457e80b7172201140028257050a29fc53e84d31d2a0104047818300ed010602284d31d2a031457e80b71722013c12b807514fe29f41998351011607ec32f8099012e0dac1b6814b180213b402041fb8bca095c03a804f14fe29f428981fb180213b424786590132025c1b5814b008312447d68040892311042e88520891f17943218075009e29fc53e816d091e30142fb85fb0882300c1058117175a089406f8bf30af2164c1e080fc891f12442618c03044e08cc5f98bad01b6009c38d41fb8d7a1cac2b3836d0aaa123c299400580ea013c28981fb1806125424d8c01031e00143228d35037d063e0d3818e800b0014032811708fa2eb45f78225165e2fca002c20b000a009c5d682251d962fca27ec56b05fe06cc282449b80ea0db434f81be892b01d4289863d0d3a06fa23ec2f705fe2ff426988da83f701d4027820b02da089c1198bf3175a036c01381fb0d36))) (q (ReplayFast.packedGroup 6 0x388c1458627085612147d98be5075a1f8416187e2864b100422786790a0e1dfc7ab417d8016005c07a817d068612bc252832510460eb456e8cfb0a790c961c48325075e1c8c3d6432586660054257801f094a33ec424853b0e4603f4295832517cd05f62f1817d108d002e00b841105220edc1ea884319f618c46e383ad0fa2002c40f43d5876e005c14887231f3620c21dbcfc901e90dce590831686870f2c00bc01701b21fa41a1883f053e005c06c8343107e20140498015003e0dcc3e6816701f60ed6077848e86e71fa42ee80a311b90d0e00b8805002e03d41a1854f106d0d0e1a1801701261e3414880d90fd20a5c30884af0956158c62243438126059a158c2b10565053631782a91e69024e00b80d901ea024c0a6837306862c7c3d087eb0fda0dde228850486e705941a1c01701b21a9c3f4414d857e0eec0a681650fd2207415087c51bc63574417883b01e2172c52a8b490f99053641387a10fd1024e00b8093029a20fc41182b588221b4a0a6c01701b21a9c0a642b19c8a1b0a0a6c7e90fc611640b284888127005c06c80f501261a9c3f4862f02ca1c8c3f5848d0fce1bdc3f04093802e036441f90030fe1005e29980170126053435380d901ea1fc415887cb0fc10ac62028387088a11dc38686e906e632020a6c0f50a66005c04980d9029a0ac42a787ea85630e1c390841319021f820a6c6a7002d024e06c86a70fc5005e29980f5002e024c40f814d10461fd42a7838f05763df431a870d10363e146ec8820829b03d440f838f01b21f8c6e78f13104215141ea84bb0f69024e299801701b203d4158814d0f5e024c6e087ec812714ac1c384450646338c728870f0dc60d0c01885710a8a15242a68125070e0c8c2228ce30e1e1b8c1a18afb0e1a34743b582b51e22172408483770bd2053c1da83b70992025404947af8a66053415880f51b9e3c4c2a287af0ae314ac2b847af9e2615141c383d51dc2144a0a6c2b101ea005c06c87eb070e1114671870f09ea1c343748d1d1e2615141ba8e0107c6388c0a685730f710ac600b87b7108e20242228291073e0ac43d747b7895e12ac2b180f5002e1edc46a8387088a338c1ea870d10563df477087ba90570e1c64082bb057a1fcc209882b0a5e016246ac5290ae30e1c2b847b781ea0e1c2228ce30e1e1b8c19187b7106b14bc0438346905733841ea8c570ada033c6cf476d81fa03c45f64017895e12ac3c880f50efa0e1c06c8777002e15142b18dcf106a15c61ea8570802f0e1c789879f1056153c00b8e2d0e261ce4770876c856309541584871824a1c7a41ac77d0a561e62419c63318a520ae2228ec08f97104c39045338a66036420284730fbe1f1415087e701e211e4387871909ea1b2415788171c920a2c0918fc70eed1dbe1458e228a671a9c2398167002a1f2c00f82a101fa11cc29987c501ea12bc255876f0706338c2b1870d0e1e13d4092882b1066205c41848338a9e3df45e180f1100120ae092881710691dbe3e585330542212c387871109ea34643b788351bd220023b7c3fd024a04240a080f119be046c041809100be0352299c6a70f96005400f853305421e1407e80f10f3e03d425784ab0ac61dbc3c8467789f619da3e5c6a702fa18b43e5879908e61f1407a8791071e338c38987391e26151425d876c8f9705f431684730f8a177414f8f13054220ac4258d050f9520ae71a883285430aec00a801f081a11746c582a10fad1f2e09282bb095e1294724814501ce020c3eb87cb03fa237429e81e91eee10b413d47cb81e21c7c3e547d788ba2972192c0ef064a1f5a414c45906c12096492870e902f11246dd481597da2f0c2418be88ef7059473243738a8a1dec1b947fd8e7638cc632477b81221b2e1538fba893b0a9c6b381131f710c9615d80e701e2183c41a40d9864a036440880d9093a201412b80f50f8a1b2c3f9841310961c3c27a8afb0ef620344a5828b1bb60aa4412477b85761a5c49b80e701e2160c1e888008d970aec1c586cb123e294c6ec840d0e1e1f0c40684f50b521ff2192c49d01b203d4192877b08e22014089872111ce104c3f9838b0d971b2c400432581b2127419288048ffb3ccc1e84325852604c46d2857b1a3a19f4386876701ea063c5b88324803732847ce40178576005400f801b002e1e146ec8ed68f8b112422a844f0aa5127606c849d08221c843bd46d382ca234224ec0d901ea0aec24e86d31bb2116c31888011f661fcc37b88088dab153c36a47ad906a211c37b88168da720342328131064617343d686790296095c2ad857b10220a2c3178627085620243918fb30da620023d6c5cd08961eae3918800893b03643d587f50296104423582570776007c00d845909391eae06c8cfb075a1fd224ec3ad027a127424247698b9a115472586970bde00b403880891a7e3af22f1c62f108d12763178ab286ef0e1c706870d1f090c9615d88311bb2210a06cc37701b203d20c7c5cf0a9e186206cc18f051a35a433e87671ffe376c06c85b30aa6173c30c87230a9e20c206ccfff0f8a03643918834831f12740c783250b66209c7ca85528b670aec41a8dd91091154e15d8814864b0ad424c84f50e1e212c2a985cf0649154e413883e864b119424c866b089e0ecc0958703064a13d4360866f0d1a2d2c35a8401051e18640b78617055a) (q (ReplayFast.packedGroup 6 0x38cc2d8414f9f020d0a071c0e30c5e1212071c0e3029e17442ee828306a203fc4b780f109a22eda1a8c14f01c625c41a885c702561c6a0a7c71d06a2171c095845501c61c7c0a7866f0cea1a343ad8ddd1c7217244f9847713c217bc29589fa829f038c2e383510ba21774141871d01de1d4c215812b0c761da4268812b0e3e19ac68e85d90bb612e407784550bba10fc21d85c915162a3c5db8df90e063c0444f8fcf0212053c1458551033e30fc126836f1dda27aa3b4c3511c72171a31dc8050f0a101431d88008ea705dc0ba8d21179a2edc5e7825902ce0a9c5ea471d86a2171c095871f0cea1d6c3f2471b881a188e2f68e6c8c3f003c6a94185830a093230ec40d0c3d16362c684c28b8f038c2ee895b01c60d442e381250bba3f3c38f828b0cde13d4346870f1bba268c30e862f1096269230ec40d0bba1f7c3ed85d9085618a430f85508b8f171c07185dd110a2694154861c8c3f12242d285be8c3b038c2ee87df0fb617aa2e3c0e30bba22143a9847309a310fc0b382a71f8d122626984d11b150d4624480e30ba217741a884491d1226a21a8c35101c617444fe862f1e110d461a885d10b8e038c4fe45c78ba2188c071880b101a17aa1a8c0e30912171c1a8438b88923a221a8c561080a03bc30e86230ba2177430f8351137627241c7891f0e22346408e825311e90d4600585d10e361c74519884107160d4450b461f8ba2177421f81050212058c46288930e3a1c6a2e3c5d10bba187c2e3871d0ba2280238ec405089217442ee838f0e3a26ea30fc405089217442ee861f0e3b38646d6461f8122101405488930212337a2e3c71b1351122607185d112e9038e2ee85d10506038c3b484890b73059c621448981c6121621584850911038e2dc862f01c617442ee82830f42059c61385c7051a095442645c784aa23822dcc5dd0ba20a0c38e85d10bba0a0c30f8c350c5e187c21f8fc702cd038e2e885dd05061df43d685d90bb610dc23785c702ee2bc4780801f01c616e465f82a702ce1db43db84111bca12e22dcc5d90bb6177421b846f0c3e1dac7798bd5043a086465e8c6d0b72137c3d745c78ba21774141877d0b8e187c3b58ca3041e08345ea8c6d008e03ec06e82468b8f1eb42e38dcd0f6d171e3dc85d10bba0a0c3be87b501fe348420685c7054a07e23dcc5d10bba0a0c3be801f002a03ec3da47b782ce1db42688e1c8f6b329c3b5820f17c51ebe0c284b882071a5c0818cee8efb1df43d6c5d10bba0a0c3d5c251184d1df607787a10efa059c14580ff1a4218bc70e87230b3e18a23bec1670ba21774141877c8f430a2c21f8fc68f3f04ac72089368f0b007c00a82bb01f629723bec62f17c517b622a85c9085613d457d81431a6617b22d8cd4d09be16c2242c41101a612123b6c5c70822059a3b5cca90c3e32d23b4c2a7087e044c0b185dd0bb207747794753887e37e2104c3bf04111c961448da3050918d65418bbc8887110c31a8ae28dbb0fcc123467f86822b32313c4d31aa117a653d8ae507862b6a265c02f005a29d218ec3b907e20fa47a58e5d007e0c72221c33d0bd10b7e1f982488067110c5268033154a0b7c7198a77022e2ada16fc2df00662a9402383e9031613542e242df956e110c16f8a4c8777137c2e241ef89da07ba019cab700662ae20f7c3bd0776133c7134033888629340f78033155e0fcc08b8a77044a076c1234443819a2a120f7ca8503de033452641ef83de0b7e08b8a7684c70fa42e241ef877203fa0c9c6030c4d00ce0c886dd0066082c10684431572098c55a4033806619fc6a786dd034234e40c984eb00a62afc0f78a70815f10d41dc8427015e0b7a019c4cb00651b760c883f30495132e26584c115822af42db8ac280673ef4011803314ee03f61dc83bf01f91b4e53c8117149d19961b680991d7e196a32ec05306da3a94348865d013118d61a08ad88c4f135c7cb45e9867e2b6a2f1c6651d362f2410d8be08bbf276416189f6837714547558d1f0375035e029806f01ad167631985b70c19137607080fc859b3d9416642dd85ba1374792439f85220e7a2cac0350b29005e1fe80168ae311547ba454d880237d2262c4c51f8514d6263853488870efc2214549835a1b72299c5191b1d12ae02f8aee891f10047f842cb89920b2a035c03d00d512362248a2886632b9c005407f80fe0cc223bc45d0ea5112e230859c888b11847a343e788ce0f9a221c3f31db50f860cf824a840b177c10243d587aa397c58a43d5805e0cfc04443cd98d606ac62f43b788ba35921b9c4c91f810d0e731876881671584059432580de02540f5417d8b9626e207ac0e90c7103666c582350799024e114822b07a5005e07884428017024c06c800b0eee005c07a84af09560d0c2b1879f0f22153c25784a502fa18c43cc84550a0a1df429e8adc82fb005400f87230eda1e12005c00b02fa0c941a18810864b005c1928459001603d43fa8373071220221b9c00b002e0c9422b8801024a03d4232845b101a172c22c87f50646112c3b086eb1012153c49783e11b5d0c96308800b002e03d425784ab1012158c208832505760afc15e838307120e3424387f506e61fca192c54f0f560f0400a801f01e203f440a417d801603643ef400b802e0364005817d0fe218bc392810508220aec00a801f0e4603f43f380f1064a) (ReplayFast.packedGroup 6 0x1d1c227854d058603c41c383fd06ea38046d983e3089e15340788dc5058a046c12a80650c8a195c03980968bb70ff47c5870f09ea176c1ca8f551df622ca2edc3fd1f161c3c27a8f130ac238d445985db1169162e1fe8f8b0e1e13d42c5838709320ff47c5870f09ea38d444888930bb703c42958dd70599162e1fe8f8b0e1e13d424c83fd1f161c3c27a847302ce162c7aa888a8b170f04055856106663c4421d85db01c60df41c083ed07ee0af41788edd0b4e17147ef86270e4a30f461b80cb06822d82248c73f056511160898fc7014e01747f2872c87b30e344f4439f8bc2124425c417d824a05f213ac94f0a5e28f212fc43b087a09d2100cafb09ea3fd20a7c12b0ae504ee215843b06c1041e33584f51a3a1c3c1ec4095820e0a9404a80ed9f8e10fc0898f5e812b041c04a82a510961c3c57d870d1a3a252c0768d69117222ec2e68e8310d503b6425870f054a252c57d89f513ee1734076410790961c643648095025a0e7c2c582a31f8e10b421e843f10961c3438c86c9073e162c08982a30e1e2bec27a86b5025611247a1813b048e092c0f9819f020e27d44fc85cf040227dc0a7825e8403168c10041078e321b242888106840308040f9812b100227e467484450b9e088c12f814500b206dc041871b01a60d922c5c8bd1f262272288c5cf051e236209dc38b080a04ec4b788e904aa318a1cfc84b0e1a34746ff8d6913f104ee1c5898e813f0a441cf82ae8103022c195813b013e02021ddc4d5077513ce1c0800a852b1c6408ec6c90c35025604a884b0e321b244d180f59fce23c204ac6a70b161124239812d02ce02540fe80f510961c3c27a811d052a1774789829b11ba0fbc7f184f30ab215840f4800b03d6169c2168123087a2d342e281451e3e133c2698db4852b18cc61982551225047642587130e7227dc4fc89f51e2615142b080591ede27a2083cfe7122503d623986110c6630cc07a8de904aa215a07ac84b0e1e2bec4fb89f50b9603b67418058812b11cc0b3858b080a112407f85110efa3c4c14d854510961c3c38984f50e721eb408387c9131a1f1c43d898b0212049466f85611c920514037898301da02547b780f51eb5041e42587111a321c3c27a8405089203bc1288bb9027e0474434886702860a54012810702161e0c3c081290d751eb64fb896f10e222723bec9f9117a263c52082510089144642587190d9214446f4887b0c370944159458b825a1a9c230858b03fa09f42d18e070a721a7a2c5c47302ce373c07f858b13f20ed44c7458b8a2237a42c2c3b510f514464b7851104a623fa288c96f1ce2227207ac0ed01e90c7652088bd10e2263a0a9c08b1bed04b609689de825f2bec692412d825a28843be8dbe825b277c096812f144904b60a9812d1445054e318858f1ab625ea097c81b10320f7a096c12d063a2882096d00711521df47ec402782120a442e58f8d0b0a162c12886bf0d821b0c59284971a3a186c57d8d1907ae16d4096812f02a63dd446f88670a22013c0138704863b0c7435c88a8863b0c7435389b2863b0a3c6a288a9063a401c510477d84aa242a39eccd118e607345c041a5834a2c6a121c2430e791b862a785cb08a214ac1918fd30dc21d3c6a546778526063a134c40700c619da03fc26900fe11023b6c4591b551cae5ab8bdd03962f3213cc5d704f1160617e87848937145424d436b824a04241b58140896b08746014207896a008410385808d9f341c74246c781fe39a21e9c45f07a513862708d8a81cb039409e46a9802203946be46558212287a324c55d1e2512f632484bd180d19263248c2d03422ff2324c1a503522fd2323c90f123614ac48e4535887a04e46b98366899707f477f44c788ba10346c543d58822121a19fc4471cc60e5470741eb8bba09ea030c13f028604640128129024e01840f5431d855e1afc3638b4b1b121aa20f7c1cd07a906f622a8ae08377319436d8d8682d300fc057400787f21db43be83f9000e05a402480fc82d334a40ee80bf017a292426580bf084e02dc060843506ca075c0198071066605a40f780af05ee2a0402880bf14fa06f40d181ba83df132c0eb803300e20ccc00981ef1502014454b8a7d037a2a6c0d182ff0377022432386ce82d30ccc0de84cb00e202243278d351d4e2a82003c77d017e0fe406080b7017a0ee413081690026001c2638a49152e29f419f8a9d03ae0c7401981dd03de01c45408aa1034606ea263c3b904c206f2003c0bf07f21df41dc8261000e06f653e81c703ae00ca003c1d7000d05a61dc8ed9015d001e05e80bf0772098401980c1151a19240388a4914fa2a7401284c70112194c32786551a4e34d43958169037a14d41058257000d192603883b904c23d2c72e831d0026008c17b81dd03de0224329864f0c9234d45408ea714ae2ab402881a300c91e860e38aa68efb02fc06083f90efa2a5a3c2c1ab0ea51df61fc876d016e030421a842706c202f418b80bf090e292454a82fb067a282c50480ab140d1db605b80bf14b51dae2cb85808ed311841b24753804a3c1a38ec4d31a22334c1fc471b800a2da460c81c717fd19b622e866c8dcf1354286463b88c20d822ecc413062d0d1e20f84210dce0d1a2e3ce7901fd09665998b2304b22c9a2d8c5e31e02006a2bfc4091cf113462c185f0890b0e542bf8e6286a3))))) (q (q (q (ReplayFast.packedGroup 6 0xd0a1ffc8c31ffe271a1fdc1e701e201cc22784d10246050c27a86c10e1e2dc47f389191f2623ca1f1c4611b21079e03d86810d4e059c1e080f1052e079c16880ff176e2f1c2ff8bc1000a0cd61338da885a3168c37642b986c60d941688d7082df0a447fc410b84aa194a081c44f0be21d542474089844a2c5a03dc07b0112042c08183350256126414785cf1fda17c4335866f09ea0ae435a8b4b0d1a1b0412e825b02de145c2bc8401089e185c15683438b6a0fea19ac0f100f602240858103089e401c7db88928207040c22780f11f6e0cd48038890866b113c0788fb70822401c19a852b0a0a3dd4445875901561bfc1f183ff0a8a34044434335889e10442e580f11f6e401c4448459075a0d0c33a875b06690d0e22780f11f6e222409f808306861d6437f854d05820d8c1b0852907c60c9c76a43e381e2172c22783e2868703c42278fb70b960cd674188628217022403d8073021627347ff90071191042e044841100f601cc22783b30216272c778812b1ffe126420088c70cd619d44a08e4d02ca1d6c51a88d10bde119419a8a2c821701ec0448073089e042c7ff84990cea1d6c7b1900710e5042e20080f1089e401c44a81251f36050c3378d1910ce0954750408980e618cc03d810b01120d0a1e3c2a30a210d0e1a18b711c6a1c3c27a8499112604a440b4343938a040e24c828f128d022604481030d722dc438784f51f2a205c448812982461342081c9c301e2140c1478d8d020502262e5844f01e2100437c8fb7078e0d0c5b8870f09ea141c57d8817027e15342b88e830246107c09480310a561d94044864f0cae026c2688167111602ac5cc44d185463f1a1e3c44f05890d0e447896102260a8c12388f304aa32d41128bd2858b0a3c1a1410b80e601ec319810b02ce0a14621410b85463f1c091810b0826048c319812789a2170a085ce3b138e285438a891880f701ec2f5900300e60b140858291011d042e03985eb200601ec16288c520060a5c32680f10f2e1e4c22782b30d7e1b043618b4b09ea141c68c8dd7028604fc2a6848f1b8a04a40938031099204141f2810b168e185444085470a96161c38242c5889e23240788401024a2474384814281e7049420080f2817718dc1ff407b8bd61acc03d872f2006100405d82c4856324fc1e340bb852e2d1c35d885a80f71cbc2e5900308021be403d884d04aa194c430407b81e20a5c2e590030822113c0fe8b4702fe0414158825500f61b1c29683a7015602ec1f146c78b9601ec42a852d0a9e0f8a359c0730d6617aa030c52b00c11ace80184110d8e049438088d10d660a5c5a38105021e150422783c101e210040a1866f1a32371408d825500be01ec323890f1dea021c7974701a0061b1c38086b3824a113c078840102121acc0a188ed0e1319bc12a8f508e03400c363829703fa2d1c0bf82450996041438081250822113c07884010986050c2c1866f0b86346434684831b8a046c2a6825500be0b04487831707fe2422380c10f020a0a5c7f1833108220eb40a98125089e03c420084c30286160c33785c51a321a3408d854d00be0b041b183170dfb133c46d46c7852e10047518883168e217c35dc10504aa0ac2329cee91d0517ae03985ea8c9b095442e46458d4e03fc40946098b86160c26145eb8d4e18cc0b38c430bd6059c3198297168e37441198e68853b04dc14e8d9c8c0b118413f86088b5b16b429c860481e703cc6ba8de08c4f0a9c37e461b976e30dc1e18c408bd70f0436345db8ac2002c2a841b589f206d22c5c0d106c5162614683438b9a04ac15786bf0d821ad427a8afb04ba3d8c1a1456f88263f142e24503917e3ffc4e144e7935a270c4d689af135a0e344db414d82ca0532039c0ed00e513960548f6887c710042f78a4b0eae160c39c89270add07e61c6826881db0a9c07640739b8201cc0fc83cb8c5e025a0fcc16701e20f040fc80ff07950b164628ea310fd07e60fc80f1089e0b1445f884b0e1e13d424c81431122048c1efc29b1e2607f446e81e903d50b160fc80f10802113c2b282c510961c3438787110dd213d42838afb1a3212642a6888911261dc43ba82c11e9a375c4458143027e17bc741838f083e049c0948083006214a41b180890756194c44386391b66348a162c565089e230416284990cea1d6c7b1886c83f338d40fc877f098507e60b381f9078203fc07883cb85122eda0fccfff02120494078844f0aca050c3378d191b8a09544794097854a18a42b0800b1fc617aa039cdc1012e01cc0fc83df079623021efc0f107be04fc04383cb10d90f7e3388739079622fc2958f130ac2151476788b083f3025c03981f8870f160c65d41f9824a113c07881f9028603c4200866b0cde347468c8e6710ce0a2c12a8b45122d07e608480f108020494234844f07663e6c261814305161624335866f0ce22d1470a8d1d1a321a3439c854519ce219c08d854d07fe36cc12a802b00ca193438481f9122a0dd6295856e83f3140c27284e70e01025e039809701e20dd433786750d1a1d6c24783ff0b060e1c46088a70f2a1e6431786d7054a142c0fc4387858a398c3c7879107be22fa1bac499058b223c3bb877307bd025e092844f080203c47ff81430be219bc2c18d1910ce095470e88f280e7162c1fe8f8b0e223464387850709ea1c3437485db1c6a) (q (ReplayFast.packedGroup 6 0x11bc0b38449081a0ee4202884b0e1e13d43718afb08ca145c14a845d1ee62d442638dab0882039c1a68d7f09ce30e214ac889071621e212dc0e31e221584005840d08ba188412d4245848a0a5443f42459e260a6c2b0800b05ba3c4c2b0800b0c920a6c071846f040a09120f5c16703d60b841418f150f562582170c1eb05c2154c4c980ef10720494789859f040a245c12d8fe7091a3562170c1eb024a0b844c8858784a23c5c38f42e185360b842cc85a506eb3f8c1da404584a2101c02242e1840a3c4c09285610016096c78982050a8a0a6c22a840d0b8a3f8c27c83b509a60f4407381430ce213d439c86c106ea25f47bd890c84b7038c23b8f731a423c7a0f5c16710fa22fc12881eb0506309a0f5c78d0f123c4c2cf82051e2615144608789076a158442c847711623f9c45583890d8a14ac73e41e981ea161c0aa81eb01ea096c0f482e11096376c38c828d0d923f9c47a42e181ea05540f5840d0b52171412d8167024a112420281091096376c3118cdf0e1e0a2c6b1862b012213d47f18e49028a039c0418d9907a20aec26982e10aae035418683b084b707a412d858590961c6436484939fce217212dc84b0e1e13d420685a90b8a11241528fe304b622443c8812b1afe188c0738d6307a2134c78f425b90961c64364870f15f61b8c27a8405089216a420685171fce214c4278ff31afd0916224840d080a212c387871909ea1b8c57d86c908ca145c7f38fdb0afa214a0f5c0f502aa096c0b3858703d207ac4e2849304aa245a0f5c1e903d6245435789c283d711542d4840d0b260954479828d1ad21d0433c80e715f63664731890c83d316a420685c503fa0a6c78982451fc616140f48489085a07aa2c2cb4d076b176c789425b82aa03d40b3825b04aa216212dc8c108aa22fc2d480b5081a0ee42e2886d0a0614b415988ab185e1b0422e825b0e0d0cfe6f485eb131d0b3607f858481eb01cc07a8155076a0254166833f0212376c723828d12bd0b3604a8449059a18141ca8ce30e1e162427a86011319162630286b90b1218cc4c780ef0c8918164c585eb8212391a2c4cf130a8a025422483950a56338c73e8712859b025445d88b910f60e542958405109603bc1668f3f0e1d0ed6039815501ea26240b380ff076903d603981550bd6162404a80f5067f0cfc45d40f590961c64364870d1a3a35a407a458980e617ac0aa88b7147226fc51b84550b1117c60848f8e8bd701cc0aa85eb012a159431983330a82059c62d827584ea253c28945eb916e28e42b2872f14750cfe45c833f11190a862d08477054116fe159825111d916d61478e211a0516ce0f9817e875310444a283a9059e2d442cc85b71caa15f2150c2a10c090a5614a884a8afb0ee423b845d0bc234322b8cdab1eb2178216bc2d707a1055680381548a970a3c22485cf1fd235fa12dc4f508c9055603981550d4e096a24cc4d108cb10b40918d9484b7096c2b8825b0932096c3088586878f3d041eb42ad89a203bc6e4425b84b6212c38c86c90d4e044c23282ad04aa0f1c4784465851e03d21ebcb25055a0f941eb8dd484b71a9c4df812b051e173c08982a3048e24440f9825504b61adc2a543438b521d7424485c482ab401c03980ed02aa11941a185719bb2168420683b908e2044c2e28de51a22134c28643438686212c38784f50d4e27040a7895288cb17942d98a3b1bd6376402484648933044c20680a70546134449a842d1cf215f4123415582aa123407680730ae210342da85bf0d4e212c38784f515f6029c15184d1126a10b40918e790286160c24c45bf891a290c522899514561a9c4e38e631b4e36b22dac07301da055424685710b0f18cc0dc457194820d0c51d8a3f072a338c387820112a50e1e1c385168a971b04156454786f6002a28bc3950a560b343a68dd70a230b0437d450384023d120aac2b502a90a866f585a1081a0ee473c8d2101ba17546f285be82ab01cc150815487ff10342d0872885430a842f2833315320d0c2d98deb1bb20b6c07384650892212c387871909ea1b246bf87ef07fe0482232c83d09a23e641ffc11301e50a86230833308e23f8409b85d706860ee42d08deb1bb210343528e071cf2037414e426987563de20aac07306661a9c134834308ba0a842068633050a310c2688123026605541ff8e790b061194224884b0e1e13d457d8143093303bc247c967126e266a232c9c7148a1e7c4ca43ff80e60ccc1a18fef01ce03e41ff844909fd0ffe41e80f285bb3f8c2cf4269814e0aa449a8f4d00160b747a6800b05520ccc0398095146e20b45178445122228447f3838d0d86253413442dd881a11dc22e84d102261b2c7a1843f1ee20b742cf8d6301f6364a1fdc51b0a790d0e04a8a3a85bb0b6c2cf84c68177113c05d41e78582079a12ec5cb0f5107fe0058e7683cf0c841af4127839a2d82090c8f71ef6259a079c2a3048e092c0ff819d015901ee4418f7b10bd01ce03d825d03ce01cc078845b082218c41e081211f66250c2c782dd01fe2f94079812b024d03ce078844f01e63edc44382c3111103ce44a80f312cd09760f383fb00f6179412e8b711c6a1c3c38c84f50d9212647f3884e84bb10040788073089e0ffc7db888f0f161e1c09584991fda0a3c2e785f10cd619bc27a86b516961a34360825b04ba185c15685790a2e) (ReplayFast.packedGroup 6 0x1c7c27a86c10241011634c85e5024a15ec7e7867915f6123a016c2971fc616a41e5805d0b061a6422a8723024a0ee420880e3023a0ccc0cd83b7008a1afc3608d1d09ea2bec0de85ed028a13dc058852d005a03bc0748ce70fa61f541928986808b3f9c47680451211047608e81b50d8213d457d8cbb02a106d67f380ef11d9054638f8980823b11542f28143037a19d4360875b09ee32ec0a840e38b52179422b859906a20f2c02e85830d32115409280e7028606f433a86c10eb613dc65d852902a216a430f82970e46038c22b84110a46047403041518c8e3dec4c0411d8b6e16a41e485990e46115c23583630a6a120c2be819f097a16fa05ac073013e055402e8d8701ce093c05a4105840a0ee42e28489020a14342f084b91a220454135875e820b379427881050ede237205ac05d024a11546c380e7028613d4360872f18ca012470e872308ae104405a857f1cf603746d08120816b049422a80e7028613d4360872f0b8a122403d8fe711ed01ee14b8fe30505017602e845700f623143188cfb012f37ac6ec8fb30c3a0eb436d407b88aa01741e588c700f6160c2d482e510fe04743ad407b80ba0f2c46387910f1e115c208846b1b0e3194073804900f621fc2bf8e7b1f32094406e83c705160a3c1268891033e08142be88ad0a0621ba03dcd8718ca012402e87910f1e115c20880b50b8a231c24482830b6a224202ec05d00f6115c0da85a1110203bc0f488651f66025c1c183a7075a229c46488b5115e153c174845302a2124a0f4c1b50b4201ec44080ef04a2160c31785b711920f1c145885d1ef61964360805f00c61ac445382210b6639aa0dac4111b0e319402481071b0e01ec22b857f01be037469080e7082239ec39183b908d618bc31888c91102193442e83c705160a3c32c824d1126018c0cf8205114e36f40b9c5e104e612e203dc5a91b0e03e4073841108ae1714244858f0f2a02d446487230506224c147864d078d017602e80618292034c432405d8c5e0174030807b0b0624a43ad86c903d20aca071c75f1dfa03ea03dc05d08ae10446c3857f1cf603746d085cb052a0914329886280c318bc02e888301de09443cd879d08aa217c03d86c10d8613d457d8d191bae17bc7b0806080bb01740b98fe305160abc77286c11c421dca02ec41108ae16a46c38c650e4606d414a85a90b8a122407c84550506038c1a1893b1112017418485051b620cb444540e3852a0b3c071429588aa0b12071c5a901f20a0c073888701c6213a0dac41108ae16a42e284890e4606d2135cd6d04d506d66c380f9036a2254141c205052e3b94265819f1ada0a0a0dace210d823f9c42f40b1816235b43b641518d7e1b0437484f50789042e78e83a8820f21944a1893b0b81038e12a80631ba502d62d48d8701f23194208862f0dae21944a1893a80e7027c340807302aa027c05a812508220f2c071810902a1038e092828d052227045208a3f01c6263c18e82511e2d038e22a81fd1dca254c0c889130a5a09547f386c10d8613d457d8695028613dc0738583047617140bc81b4816b22e445d83cb117a172c435810b10ad027e071815500e6027c05a8107052a37ac6908dd90576012430f875f0b42117c2068e7b1d5e376a14acdeb1a42376415d80490c3e1d7c2d0845f081a39ec1ff80e7052a36841a682511d5e0f1a14ac84b0e321b247f3884c820f027c05a810707fe37ac073829502de04944ab810904a21d2c248840714563dfc50a429582de2652083cdeb07fe230c6ec85a1081a039c43e878900920aec22f861f1cf63e643af8251078e0a2c147824d111e175c0e9827a816b041c05a809f1b820cfa083c09f02ce0b3205ac09f1312370451d8295116d027e05a85a305ba11246e082d10772103422f8deb1bb2171424480e705c20dd4083809f0691041e22481071afd0d261a488f686eb11241a6854b109e095420288690e92018c0828d11110d0d362248ff711290b862d1827d03fa1a7a168c2dd1b820b846f48ddb05160a3416889c085c3370445e885705c20a2c14782d111190d2612a8e6e85c3212c12a8b4e85bb370416e8deb01ce059c17081251bd6039c0b789190212095424b8c2704fa3c0a170c1671186216412a8c27078e09f4147888e85bb370445b8a3b024a0a440a88d45020a368c4df429b81ce05ba14ac291082a0944077841707ad0a0e0fe8ee5052e05cc1cf424f88aa3ff2122c84f049e21d20f5c10904a2125a0f4c25504a22132097c3b90f6624f207ac531010e26e4293841f0691038e0f4815502ce038c31982891885038e0aa81e901ea01cc0f5812f048a038c0848ddb1c8e0a344b240e383d2055407a807303d604bc12280e30212376c723896284b70a941418f1081c703d40f4807302aa07ac097824501c6103420281091096376c723870f05160a343df87bd09ea1b8c57d862b0b3e096c1c3895c848b0914084884b1c8e1c643648fe711d5091612280e3081a04244258ddb1c8e1c34387828b0fa21f3c37484f50c5639242a2859f04b61584073820512fe26141e885511c160b544bc42839fc6176a122c40d080a04244258ddb1c8e1c3c38c828b09ea1b8c57d86c91c920e1c7f380e711ca11dc7b9859906e904be0f58585048a0a0c0978891071621fa097c2950b06112442586bd0e1e04bc43a429581c6))) (q (ReplayFast.packedGroup 6 0xcde1068219179d0bc61788cc8865b2e9c5a981cd17350c9663981c9192d0c766648c71039a2dfa178cc95039231c213ac27502590b962388ffa85c3045c59d42dd95a22b341e18a7883330af42794037899a00dc0d1805105f61a2c0cc42d5809e0262168c0bf18850b360d38cb4858b136c76242b38536333a150c0cd18850a6e0698c42804f009c1728db91f190a565078a0d07262872146c4511ee909ee44c852b1145093612689e7051a26d2135c293052226a2126c2910526267a098c1311e1d091625184ad0a79079e016845308aa27920ddc02d13ca05bc4f1417d805a27dc096817d113906d6078844f09ea199c0da419b9c9a0ad44f789e50646153c1c48084828f0ecc0a881e70845037607883b302561154731874f0eb21c0c33986ff028e0cdc0a8408588ce190437587611fa20dc2030c02d010a03740cd80ff00c225c20cdc0dd010a03a403f8be301e237ac016896e82f7031c62140dd80fe02140778be301fe0184016819a810b0214074802d0c6225c2042c0e900fe07dc06e8084820f001461e40dd81fe117c1dc861f1bb216842068d4d009239ec7cc8ac501ba05ec2fa84d9020d05ee67c860d0a4a2dda06ec0c715a5021601681f700fe03a407786311bd627cc0428e87179205ec480408581de02140638bb6810b3e4406e872b010a021c6a682ab1cb6074c5eb8bdb15f22f2c17e84be830b2dec63481c7191d049e61e812717ed041e35281ba81d3041c074807f005a25c403080ff030a25ba083c1f700fe03a40778be3020e03fc56a8ad7005a27f44ff84550b9627ec2968e8319b61d6472785410ce631ec22e84770a7a0fec28f8123193e071c0a3419b9fba2402083c06101fd03a60fb807f0c6603a4016897712ea11542e5810701fe25bc0788973048a3a0c6d3819a820f00b4074897712ea172c22a89730a5a3a0c3ac8673020e066c4b58541048a1d440438b82833700b415a892b10ed041e01689750b9625cc74187590dbe19cc22a80e70e760b0408380f512d5041e22a802d0f821f0c15a819b10ee25a409281bd028a256c041807311c607e44b640e981d203fc077846b005a1044122845911a20eb4063824514f2041c6a6827309b60d8a083cb57179203740e38bcd0a3e343c2f140e981d203bc0168107049e15041228751170631d4043817b11f5041e803872301d2102422b83b908d611dc46883ad020e093413583c9018e09ce1b18361087a0fea135c3ad0812234423b80e908ae0ee4235857f1cf6037c1fd80c716ee0d944a481d504bd093620488d108ee115c1dc80ef08d600b46c38bc90b0605ec48280ef049a048c1fd80c701b9041e016880f140a280c45284550a5a04947e7871f051619d43ad8f6309ee26ac2c18106848b093c12240dd97922f740e68b5680ff07dc01680dd051225c413f845b0c6201fc07f896f0802113c078900310ee3ecc092810912d2050c05d866f12d6346434683ad0236054417d8bea80ff09fc2eb845b08d600b41dc814910ca102407485ab1f6603244a183a712d6021c03f424d9fd61c7a06ec0ef005a09fc12886a7113e049406e89f3080237843378d1910ce094c48040dd84fe0a242eb840d1bd6168422f8e791cf6037406f829704f6074c12642518d020a22127c24f0a5a14bc4f2424f940214c44f142458a822f72110cc77170a071c64d41bb8a3614fa03fc07f0375081622e83b908da0e8419380a50cda35b41fd41f7805a01620f7ce7b03de39e2020c109024a1d04020841719e507be087824683d337ac4b7407388ee0eb422b83b9082211ac0398327087e17841b0857105e20b6c73041bd95123ce20dac44f0766141c32081510642387a0c2c0f117c505ce1c486e0826704340998d9c82df172c741407f8bae2e245b986031716072403f8b78806b00d41b9415580de07ba0a8c44f0a9900ae01584c48273127c672412188a2384208ec19b04662d4204fc531013d041e22b840908d60ee473d857f040a0b6409c810f030a05ca074cd4d0ff9038e07c83b6816333c433b409f88aa021c20e857280e70eb422b83b9064e1db4786813902a63c9c6b6405d817e0a62022c3951f5215ca016c155013e01cc02e802d008a160c2d485a101620494148869901c502c61e580450b4216a402e8125148e161c4cc404580ba387405886311b0e039c0b7804481c707ac4cb40b58b8a122414140459b0e319402480e70e46049422b83b9082211ac523884508aa050c3a0866b0cde0a3468e8d19139604142bf8e7b13323e6406e8251016a219c16a8407143100b60aa809f00e600b4022805d01c60a442f840e38b520f2c2d0899b04a203bc02e81090b06115c0718297123a3dec6f886590d82101c02f86b1143608847d981f30b6e05fc73540b19b0e31940248411020d011604f80731b0e039c0aa8e1d005a0174022816f1b0e115c2bf80dd18ca01247cc8d21082239ec3918125077211ac05880b501d2266c4e6828d03d503a66c38c6500921c8c22b841108d618c467d82a103ed038e4cd8eb7139902d610282970d1205ca058c4570c3a0b543188a1b1336101c084874a808b027c039802d02aa0174022829b1b0d011620884570b8a12246c3858f18ca012470e872300ba049403d81090bee2732016c155013e01cc05a85a9079601742c18699024a00b4022828d12ce) (q (ReplayFast.packedGroup 6 0xb444b402f8c6200ba039c15306c500be317822f02ca11fc2408483005e00b42398061050a0164039824f0176228c5008a0513ca049404385730cd619c468e86a30e72339c7338091051607f40bf89051da207444f781af01eb3c8c1bf40bb805a093c0f3847300c202ec45088a51132172c102808701ea0d1c16083930712225c1d1889a817700b4127847300c2049413d820513ce021c04f857313f2048420080f101761c9c1c489db05820e8c4f8420583ce3dd43ac86730286023e07380f10b2205f2039c33108e6018403988a31016023c4fb85a90465023e0848125089e1004078808f02860a2c33781fd02fe3464346811b02a2241416080630bb22762039c47300c20164198845500e622843bc88a502de1d6433986df0dfe042c44e85910b5201b416c80e301ce225c09f8083040a226c0fc8850821711ac0788151028604fc160812301060d841b18435021501ce22a847300c20164198846b024a0424039880f022a27e42c8806d01ce276c0a184070cde346408d8063120d0456407812501e2023c0a1828b0cde1a340a882c103fa2d1c36e810f022a054c1b08363087a042a039c4690b96051c0398807049a27d4119c2d901c60a0a039c12508aa05bc3a787591a3a19cc6738e670286024414580e7022e16443ff81fd168e0204000817f0ebe344c6c18072845f00bc01684730c5e18c4208806111a209ac12b80590a82093c77a822f044a08cc20888d100b2093c2a0847300c2082c6118bff161631642bc8eb10a9109ae3188284849b160c2d4810313e906ee1138b16833713ec1e781f8832f0494442411990a23acc4774105820a2812085c7071a2a0fea082c26b114501b6235810a805f0944016802f0c5e18c45028a010082228c15a8e4d13ca27bc2a783230712400c4d485cf00da0f6c1ee8d4680db0ad40f3812b0b9e066a020c80d082201b44fb85910b52319407380f90082171413584d300f501b608481251e6d00be082802f005a18bc15a83ad08b201b422a88a5024a04644fc8fef023a039c4ed8143080e3caa08cc10908d2051c0788dc51aea375a036c3ad0662115422c84670b96065c036805902de1d643ab86730e72046409281470286039c2c889e900e6153c25d4119856a225c44d838d037501ce1ec89d280db0cc40cb83ad064e19ec0fe805902de1d3c3ac8d1d00da339c7338091051605fc1bd406d864e3c3415a8779112e06ec036889d0b523e7c045807280db1bfc03680f102a20bec08c41bb856a0eb4596806310a1065e2e5846708220ad41d68459023a19ec0fe805902de1d3c3ac8d1d169601b423d81bb028e399c3ff828b0102065a0ddc89b113a153c6e283e51b5d02c6058855a832f2d1c0bf8d830ebd04160168455005e1164235862f082220244038a0308ce172c0cb88a1024a0eb40a389f51fde16a40de80e318ca039c4d382870209065e15a802e81bb065c6dd402f81ba0a34016862f0bca0a6c4f3824d04ae3b9402c85410a5a06ec5988cb70e9e34740ef81d319ce32e40178c90849b279c126899f011e06f4096429b824a016404389b9013e0dac2e589f8851b037413dc02d0c5e278c0e4ca030b9604944dc805881bb0a342f2802d0c5e401c452889904f607243ab873901ba22142a08b311dca21440318ed1112e077c0ee8f051135037644c81c90eb219cc2e5846701ba22747998590851b00b40f5d0071141009e1488026839314ac1464027804e10640f541ab814e03520a3c0f108aa04940a1866f0cea1a343ad87b1028d065e33786750d1a051a08fc45501e901960848291055e1b0c68c811f1dcd00be027849a80530b445a0802d17560a6c667802f19aa0bfc0148cdd06da15a4032402983be07646468c9f035600a2017c29b199e2eac0cb8cdd06da00bc09c8b41009e00b40e489ed0ff227ac1ca89d113ba0b3464681d303b60d4464f89f1093637fc222889a859b00b447e82cd1681065e01784ed1a6e14642998d8508f637042b1406593ae33fc4f6402985fe13a4027802f032e1d4c3488b89047e192c63d802900c90f5e084840519bd0be617c83d687932e7c0e38b9a87230f24576415782ae059a1c2c3911426289c1c28a3087ff324c5e683c319390f5e6638b3705fa330214aca0705290f2659181c716250af60168802821b04347d74139857a0afc2a340af805a27aa01dc311007e1434057803b02710f1e5ab8b7d07862e1a1e2c0330f4229821dbcc731702071c64b42b3a01e2d820e4c4cf1ed63c1454f402f8392074c01741c98392327c0168cdb05662e240e5805885673b3477b85c08393327c63d802d0392336a150cc951d262dfa0bdc0bf187905ae0698c3c82ab031c61e40d781ae2e8205ec42d0c8500be0bd8c8d17120a8466d802f18f600b4481805902d614b4482402f805a00bc58a86850c96240c48082b3168202f40688bab02aa333a159c05100ca0e5c15942a1991a0b341508b4087532dd45bd81a715d90e7e2158dc2870f02fc805416b8c0e168c0b541c9839201621bac02d12050dce01689fa86a3077c0ed8628869b13546aa434996462cec0e58aec83f71b4c564419989660afc2ed8198834306840fd8c7e834306840d18bd118d1068658981a116550cfe063871685f30be466182ff16690be617c82fb16710c961928cd0866f0cdc633820f1791) (ReplayFast.packedGroup 6 0x11411e418f808a08da0c3c0450511053e022827e8293174c3b54145808a064a097c045030d047602283f481ef3ddc15c401980321aa2079c045089503761518444811310341a1404d8966081a022c1491b8200bc0a4804506e600b413e89a500b227fc02689e1029e19ac3388d1d0e72156c44f808913aa104c017804506e6016429784d1022610e43348ed113d502260a4802d00b209f4022802f134a053c33886e50a5e021c095812f072627cc1a285af058202241e9404d829209f4022802f005a26944ff85cf08ce04ac23080f302ce013408e83ab13e6113c06e85ff01ed013601780f302ce00b402289ff13aa00bc0228373009a03de0a485a308e2134408982a31b8e10e421f83e107da17042d687a4809b11c40a4827d008a00bc01689a5050617fc07b89f30226013207bc4610b9e119c095802d089e06d406e86d9074227ac0fc890081e705240168045005e27fc1b9827d134a400444f81c90ab619f43b385cf0c32063c2a28200808b00b4022408982260222026c14908be0ee46ec840d009a08ec6888342809b05242308edd077237ac20681b9023a089407b8a870bfe09241468242808b0134224814900b209f40798885134e04940a28045133d0516199804d029209f4442844904d503ce0a4805910963414095844901e50136224804d080611e438784f5028a052413e85a308921344091881704f6268a0a2c449009a100c23c870f09ea052402c812b01e7053c0a180e71bd608ca026c14900b209f40e8804d10961c3c27a80f3134604a439b40f39bd63dfc0738745133d013620981490b4611c4224812b09a2044c15187211dba171421c8a87048e03cc688822300d201340418e37028907460a485a3089209f44ce884b0e1e13d40e8827b13a50a3619383a11e1602940a94283805a20120e4cf03051e227a0b7c02d1355058e1fe8282829300bc0e4814902c600bc0e4816f005a27fa0b7c1c9005e05bc1b942019ed627aa0b7c1c904020a3401781630c6607dc017802d02de04943ac86730e6e06e44f9428d805e0a16016889e840300bc0e4802d12661a9c4d241c982c608041438285040203d46f480f510961c3c27a81c90a250a1e0168a04850b0a14100802d0d4e26a2142c201005e058c319802d10961c3c27a81d1037227da100c201005e058c319828503fa10142e5822f0b0637446d0428381e20932139c02d140508060168163040109ae0928e750e1e13d439b826b1c9108062238a0300b214b4425870f09ea2bec10085ef13ce10846eb873704d7039c7f78094849b3e8c78d4163805a00bc0b1856512662692117c4470b75089e20985c503db0a947f1827282c724cc0b181ed0aca09320f6c84b0e1e112420685a909ea119411d83df110a049472480e707a2134c4d485ed045d058e15381130c4e2d246e68fe311de1f7c4d3822710961124387871109ea253468c827b13461cdc00b812304d6058c4ce81ed0add09ee206849884e7142c7c3822e84d7018c1cb84fb1199096e160860e84a31014425870f09ea0744119848513e909364d18e35110908ee2d4868e8467074404a422f84b608162cd8d6283a304ac40b41c9824a392440b857301ce27dc7f789e48377103418084c682fb0c1c288811a829300b44fe412187661134320410381f2102c16b409f9f06212a017c3cb005d023e2e6812b0e0500be017858f04a100be0168121005e023c4f38a05013e25dc0818149005a276c08188a5024a25dc08484071b6e094c4834149805a22947d984570b1a27e2081c02d020627e40b28148820700b47268fb513e2276c37b8a02813f00b4047802f020627e404f802d114a1044304409f805a023c081809f13f1040e2d4810302f9027e208802f013d023e239808f00fd05f62d48411024200bc22b875d09121702081c02f10ca319418685c0811f023c208802f0b86160c09081e7020600b420084c301e20ac44514103805e06e4016812102fa016204fc5c30b06040c04f413f95be2ba41a08a6c825f0b0c07886cf02a1048601784111285045601689ee821700b450040f5805a228a04fc02d1692170c4d4858314dd023e208802f022606ec2e14041824a042408a402f805a01040178631140100be80384730c5e018401780410c5e017c23588a1024a0724084841113c6045412685c5075a23444fa8d8718ca0b64061803a808300b4020406d875a0d8a020c06d0082401c31888a280db11cc03f8041005e19ec31783310bca016422a8b49114a05bc3ac86730dfe01b444c8087011e04fa036cb490ef210442358459075a042c44e85a900da04ba040c40101e2046a020c02d0c620484142862f024a0164017805f0102093c04f89e5140a010404385730cd619c468e86a30e7215ec673828b012207f40bf89051da207444f781af074e03d204fc125040a279c084809f022a27e2102c24f024a052c102408186620494017805f08b20204084822f13ee04562008114845f202c20889230b5202d208ac73701e21252040c411075a11641988125005e017c23584550102203c084811513f201b42c889db01ce051e2038e428103115420888d101860eb422c812500b211a423585cb02de1d3c3ac8d1d169619cc31a81430516039c2c881470ffe02040fe8b470ebe1b7401e803f1b2e08ec26b8272824311cc31780608177)))) (q (q (ReplayFast.packedGroup 6 0x2964535821714bd06361f883e9031a0aac18d42d781a62a320c6c3f107d20634068831485a30eac1f883e9062e3b1c18a42cd979a071c5e442bf857e146c1fd853f0bea35ea15fc5fd06ba150215dc56b0ad2335a15accaf03962dea157c1b3195d0a761e48b5284e717d41fd426b89b6011c0c54267856601f4093425f824a0abc733407b9fc601ea121c6311195089610585b0840b011410240d981b209aa091c123002505f6182817c816b16a405a4019877e0062102c205129103a610580e8843308a4727420583fa097a03ac51500ea06fa0f9cac7041e29ea0c4c24303120b4416b403b89a600ea0dcc12508923f3400a4095805a02544f9415d805a05720d5c02f033700b448041898b322d420aeceef071e27720adc02d02510326133814e81730aec39440a989f615d200ac0a9005e011400a40a980b202a40928449030e02e46f580e709fd02e6016804512de016471a80a9808a00b443b407f805a256a025c02d1349010e1d684590085007e00f877b00b201fc02580b9074202a40b88029007a078c11240b9805a007c3bd805900fe05c40538029007a044c151802902ba086406780670252333a025c01f0ef603e4016805913fe012c03f8cdc809715142a784e513d5010e1b1836109b60cba00fc01f008600f40258165075a06aa025c01f019202e4025804307c603e40168059025227fc4ea89eb0a9e066c48040c98172007c025803d002200340b883ab037201cc18c84db0a1208341028188803f02e4694801e81730ad4319401f88c205c474780b91cb2007c195808b06cd007e00f82cd03e5007e230801e8173118402285a3003f183467a801f073e02e4064808b059a056a0f9c29d029d07a6016805913f906e621d842b0086012c1b0419f82121aaa0ccc40d0b5207a207cc0f9033203a401680f912e606645008059114204940b14199805a067c02c81991cfe22820ccc02d01f201644508a9308be16840cc40f9805a09cc0f988a1037203e46ff818f134d06e601681f31142049407c84730c6606e471d89f483e7016407c418f8b46002e0fe81b5031e011c00540978c62025a0f5c2811512143c073874f03e5067e1b9858f00c1025e4328457012d04c60cf8288823f00b44fa410f8b9e04c207cc02d06e6280c03080f90b1e280207cc5cb021e27d42d48c65058203e44f1811f03ed03e608789f50b2203e42d48457051a104415a88a1037a02d44d3410f8bca0a34208802f01e207ac0b288a105020afc4d389e303fa11641d682971eda074412f8b470386043c0a98f2883d723444f181eb057f172c092824b937207da010cfd700410606551818080f70afc125400b801601ea14dc00b053507b600581ec844f002c11342d980160b9205ac00b016902b600580ac85af002c2be40dd801603720a9c00b02a5028600580a085a3002c78e42cd801624e2161c00b1f89080e005820281e7002c07942bf80161d7a15ec00b1ad90576005815c8577002c2a142b98016155a158c00b0ba90a2600585a68507002c469421980161cb2106c00b19d10086005802083ff129c258417786ce032c1af4159818a162a039c00b00e5050e0ec82ac825327444ea89eb071a27ea07dc00b07f20b940ac8d0a803b007407d8219096903ee618821f17e900760948bc4802700b43e0814308e605c400e801302ee101407d80ef00b211243bc816717662eb41068742828705c40bb82bd005e050c1448d211c09050e14482bd005e34840b88177066d04e60168972803f10ac7394015805a25c2005c00b02860e8425b8015003e04e20a1c02d0576050c6ec83310506002c15f88090fea20041ca8e2d0e1e141c76984fd0fe504e60ff8138828700b419881430c661294257853b050620243fa880d0a5601640b38c5a855f091c33c42ad96ee07da153c29703a101ee0fe818f052e01ec1f783ba85370a5c1f087a2852b0dcc297828e815f0a3c1c480ae851f00b44f0428d805a201a144c02d0f8109fe01687a684fb022c195876884f700b4428412982522ed206ccd2901b109ae6a684e084d31174798425183b20aca124c52d08e9091e28384f50282106c0a84237871208dc2a787330ad9060e1c984fb0305090e167820083ff02ac0ff423d8b7a37ba0a1c4b7028504c623481311d9108e60c980e1031d07ce0f98936845f0164030421b88e601820f4c19303d206d20f7c405021234c473a4143801602ac0a141e9845240120ccc40d03dd058e412884a828712940cc412984362eb2091c17702e2063a02cc6a7024601640168a9910960e2c38789a909ea04a202cc6a700b2050c016897312b6212c3878afb09ea25d449b86971cc609442c180e71ee625aa091c113053a212c38784f508920ab409180590287212c38784f5005a256c095844903d2050a091c84b0e1e13d40168123071626a4094c1290e3d048e02c812310961c3c27a8405089200b44ba895b0b9608bc0b1858304f625ba0f4c02d01ce03c40f44123805a25dc1c589aa80b308e4016805909a2048c2248e3b10961c3c27a81430ae6039c6f5809484730114239811309a2400421f80cd1ebe18cc01441f38b0607cc0da408f88aa023a11bc3890d05044609c8110844b04e41794223808a1a7a103c295070901fe022807e8403104c13441d1808a34b20e4c0451fa906d602282388327) (q (ReplayFast.packedGroup 6 0x2caa00dc5b70019004e00985a30052006c1ad8dd9047203fa00dc005009a004c2d182390c6207dc0a9808d000a054c0fb801b000a07dc0a980a107c6004c2d181230c622aac06e815a8143004c2d18193009200a42fa8355024614dc0d580a1003203ca0d5c00503ee054c01483551556004c2d18537024618c42fa815b0826171428480f282a7004c014835b1bb2168c07fcf2d032503860028cc6814b01644ea408d82ce07ca045c0050539013674681f6805307dc002821080330c9c72940139b8203e43408005005207dc00980191556006e06982b2803300140148013055a17d42fc81f7042606ac2f1801907c61a4c0248f98803300140d58013055a17e42f1801b01c2118407f815a802700140d580130bae174c2f982248027001400981f701960bc46e084610b3a06d419240138bf20d4c1ab85f50a7206ac00980c5018e013423680a51d22054c1f88019057d01361ab8013009a056c10b404d86b60d5c2fa85f9011602341008413062e0834177804c805300140fb8e8d018e39940144217800a30e2109c005078906ae0168005042625c40fb81ab10ee087406387170106086c2fc835b098e101410b8f5c843b001410981ab03ee059c159421b83ee00a4109cdc104350066002801901be084a014c005005203147464215800a3a32108c33f055907ce00282b2839300b447741c5800a309a0dcc005151906d62b58100835700b402c897082f700145ba81cb18f905ae1b682d482ab0bec19e8e971f41040600281ab000a05ec5d3815502020ab40e98c8703b2335c63a8b8300de068c32e816a820300140b58005070604040aa8b831a5233141b1833d005a23ea080c005020206ae0d58b3a820300140808c9903a6321c0d38cae820300140da8cd1036e001426a815503ee062c02381010b6e336a0dac005055d05ae0b58cc882ab00140aa41af853e03e20bdc00502f506ae0668c3c834b00140b881750565066600282f8830f00146674177800a30ea083c005020d049e0028126829f00146214101800a0ab415582a7001903b6002802880e70014805400d800a13540c5800f001a1b9c25481c5055606d4277834d11b63b1c03984110b7a00a2039c005055604740038e09070e07c2006c0050556066426a818b002200346948ec702e203b403981011dbe0fdc2ec80d30c350406002810103f61cac1e381f319b104060028cf5048613440b3900a81db0014008800d00e604b40768cf50486047c29782e51df101ce1d5807281db001413a812d0826089c2e18633075e377c170806a813b0ca40bb4015802a2c6404e81a5162102760d883cc813701641b9401f803e059a022c51f008a363c2e2404589ae350a017c02f08b60722002c02f000a02fc0b38299029d00160768005186608bc02240098136002404e409388ba024a064c43f086610e4216826f00f901762ee8524808b06ac0dc827a800b00140c34015963206bc080400583ee00140a7805d000a00bc0b34005829e00141328334800b001410885ff0bf6005462c8bff043e08545e08c2301921c6c0228d76842317fc2fd8c2f18b2011400a821d04222f0461180470459065e1d68864825704ac0cb422f84a6005207fc5c7081603fa076c04501da08ba118c1d90c5508a62e5852b046d085e01680ef1ea5082664e81c7170d081e1ab854083f700b4127411982323a8413d41f387860ffc0e58cc48393182c0d9c5d70a49035e6568b7b196232bc06b8c7e8353313c0ea8278828b0ad4647413f9a520d8a097c059120104060d481b3161d03f6016880a80d72f5c5ec833d16ad00ce2a28424800f001c063800700d60ee40c68d3b086a0fc421383e900660d7c2438e91040e2a5a019c0cb000f01ac01983b9031a34ec21a842706ce04b4080800701fa047c097813f09063be4295863105e504fe1dc8435084e0d9c09f812c825f109c1dc818d1a7600cc035843506ce04b4068810081fb011c07e40078772063469d803300d610d42138367025a040421783f107e60fa41d8800707020d341f983e907e210bc0c683b91a7601ac0198435084e0d9c0968101000e034c06883b1070205c41de812f0776171415c86330b4603fc77c8a950682296a097c18d077234ec09f410188862994534833b14cd01ae1358101058a07ea019c06b0066040602283e9055605142e2406b820201ac11a4101806601ac1dc818d1a7610d421382d706c20b7456a85f90a8101ae135803387720efc035810100d60ee40c68d3b006604bc11582dc825f01ac10480330772063469d817108720fcc16e84df053500ce0f9806b0772063469d83bd077e01140fb812f039200cc0e58a6514b2346c1e18a6a83e701ac1dc818d1a7607cc2f48231159d07ce1dc83bf0203011c114810080d701ac5658ac7042e00540f982111c662b9210bcacf00d70b4416f806b1c66063413184f10dcd01ae0e98033042e07ec0c6806a842f00540fb83690462072c10b42d19d9a0fa41688e330b890b4609782358772063469d8ef705b9063669483e9031a0b4411a82290b8a0c0626a822285a3063416883e907e20c5c02282d685a30b4426f8ec485a30b441f883e91d9a031418d42d1831a01141f483f105a20b5c18b42f3805a27da168c2c5031a0b4402283b905e604b4567867f14c10bce0c6804505b90b962688166842f) (ReplayFast.packedGroup 6 0x43408080cb042e159c18d81d9020e07da086c23f05ca06b40e240f9860a0abc0d1836681c303c40cf4021821a008206cc2eb0009026e016889a80ab03e402a862d01f2015406c893080ab03e402a80e1029a015404d80e081b30a9407c4055805a042c07c812500aa04e41e5816306e50156094811f008a0484092846902960364085845101f20f2c2d4805506e6059c0808e75056609bc2f38118824306bc0904055881a16a475a80548253049407c83cb1c760dca090c10b008a036407c89a7079617340928469029611441b981671dd610147b382b302331c34387870309ea3c62070c02d1141011607c83cb06660dcc016809b114204940228e3b01290116070804501f211bc146818881c300b44d3802d013622840928373080a0e2c71d8e1b02723fcc08f4045805a038400280f9008a22842b0812901f215844f682a50aba15641b984031f161c3c27a8125051a252c085811905d20dcc2018f8b0e22253438784f506660a242aa81bb0466269a08cc71f0271038607c80e1008a059c18d40e186e6001420180f9008a00b445083d706e63e2c387812501f2151478989a715f60dcc2318f111e9a17242e889ed02160dbc12689370242039c2c18f73023d036601689e28177353405d811d0d4902ee1dc818d1a7502d614485c48167066418c8004814b00b44d0408f88b20f52022c62703ba02cc154811307c2189c0ce82f50136001404084fb0a02056c237849d119e10e41fc85bd00c609ec06780e0800b00b400283cb08e60184002858f000a01148038896808b27640028473079610444ed80e912d207dc0f589d7008a2672002c0a501760014047899d016a376c6ff828b1296276a047c0b5080a029405d8005031e25a40778e1a800b02940b3808f13b2029405d8125016a212c0b1870f12d22bec00289db1f96002a002c0b5014a02ec4ec8ddb051638544eb85610ab2056c0fb852d0202085c6b082070009023e4ec80a5017604940b380b5080a118c4ce82b31c363d9c71d884b02c6039c4e9870d0e1e25a404784f51c960ce47f789ce816b00b44ea4081805a02d40cd884b0e1e2bec09788511bb60a2c06c88fb010204644a589051df6072473183748233212c38784f50e1a34744288ddb0516049408c813711c6074410281bc826f03bc74281f681b3020405a812f10a204940cd8449064e0dd44258ddb07ae1c3414580911a3a0e7447c8397026e252c08c81bd11c603bc7d580d903dd06f65a385551dd904de0408375016a066c097885107ae02441ce88f9072e0c9c0b383a11a9220ca040c0b5033623f4040838f1205020647e813711f202d409788510336247c3888d190e1e13d4092810906ea06f447d808101b23a7c0a080e701de23fc7f788e281b3017c05a812f10a2066c48f870d1a3a339c048870f09ea059c092808301aa07dc06c881711fd03660b3840d08ba0364046812706aa37641e74081880a1124181808102360b0447f80e70fad06f648f870f0dc611240de88fc826f02d40cd891f0e1e1b8c2248375026e0eac47d81bd864620d40fb4137816a04bc071c167042d02d60168903005a038c47d80b508b618c467d80971f660e9c47f88f90dee23f2071c0b5075a33ea05ac1370c2200b4239827f120a092c22c83ad07aa03a40b288e310a20a0447f840901c606f405a88ee850304dc308802d120a0dd423980e911c603c414088ef082207dc022c2a70a5a0114080424b805a241409b88fb06ea0ddc47e8e4d10a2049409b802d120a172c1254137805a0f2c483407d885a04dc03e43d1805a3d3a1e7cf311a8509462508ca482d305a43524005800a09421e6c0050b71035e00280d6869300141a44145800a0512110c00504410b3600282cc830b00140c242a1800a0a82104c005041101ae002806a835300140d443b7800a0eda133c00504cd0cb6002832c8577001415d4391800a0e421d4c005075109660028258828700140a1431d800a0c720d0c00503410f26002861a878f001439e43c5800a1caa1dfc0050b390eee002900e87470014665439f800a0faa1c3c00515550e160028d9a870300145ba437f800a31821b5c00515510da60028a6286cf0014558435f800a2e021aec00519150d6e0028ccc86af00145be4353800a2e8a1a8c00519550d1e0028b34868b00146494343800a30da1a0c00519850cfe0028c82866f00146604335800a1832198c0050c150cbe0028b3c865700145c24329800a32c2192c00517bd0c6e0028c3e862f00146444305800a2a9a17cc00518ed0bce0028b6e85e3001463742ef800a31b2156c00505590b960028bf685c300145ab42df800a2f8216ec00517ad0b5e0028bb685ab001455d42d1800a2e3a15fc00515f10ae60028b26856b00145ec42b3800a2a2a157c005149d0a760028a90853700145284277800a09da14cc005166509ee0028b3884f3001459f4275800a32ca138c00518f109be0028c4084cb00146424263800a2dfa129c00515d9093e0028b60848700146384239800a2e7211bc005181108d60028b1c845f00145e5422d800a2c0a112c005195908760028ba8843700145d24211800a2e6a0f9c00504e106d60028b9e8357001463e4193800a325a0a9c0051939048e0028c8e81ff001459140f3800a2bca06ec005174102860028b94809b00145bd4029800a))) (q (ReplayFast.packedGroup 6 0x7b407c401f80020024006801100460124014826b05561424040802f041600940b885e50c4a33ec106804f003e15dc1a183c90e6100a626d8d3704a22a7c6b08f6b005233ec040815b006100a606080d30141008e02480b301820d4c10d85810471004600080090092008c05980d3002208dc3c281768047008c048800d0012001c0148080800f136c155811d000e014c69b8251153e07c46b083ad0b4603b411e82410445014e155811d000e0ebc189830b02420eac07685190a8217e40f88e09060100a600682ab023a008c0488009000e03540148d85000615040f8812f19f6055c28d404f86ba069c13a4047866e0ad42ca835a805300340008009005e00a4018c265034e0892014c26b009200a418b81a7065100be155811d001a136c0c5800702e201246b7834d09da04bc1f1841301723f942904029866601bc02780250a8a05ac1b68f6b0cb63504368802d0ff61fdc31c802909d634aa014c33f045e0bec07582c68047003426d852902f201240db8e3d1d52073c350873503aa3a1c0408055001e081431d400f87060eac0548004801b00040048049001a0404059800f00460d5c19f87850681008e069802302ee160411b402386be2bfc1c0401b875e0012008c0490166003e0698118801b13540c5800f00220404024800d00da006c01781fa803718c40fd400d8022075c0ea84d50316011c00781d9055600240b88001009203b402e862b0b6e03e41df800d0852070c101808100aa1424277801b023e157c1d8401b82020d8c06b829506fa069c0ae82648023000400884d50316011c1e28117028900460248101002200240bd800115fe006a008c35703960d12004c1d30012004406981068037064c0e5835e8023002408081d3009202cc26a82ab0316011c46d8137054e006a004c1d30002012426d826b1d0e062c0ef81dd00460044115800905c20b7416f82d1064a00a42648031056a01ac17d8c5502d500c606982d6801300440008009022e0132008c4db03b6012400880b311b605fc2ec401183a6076c0f984db031600440078e87023a077400380d30062150429f812f00a6146a018c0d3010201541d580310009002626d818b0022003c743826b000e0124115800901a601c41998093075a0f2404a4071823a07742a0853f025e146c0fe805382c204f2018c4fb0dfa05da004ce870456074c0ee802909b6077c00080490166236c17b8009022e09d2004c0310cb6002408b82248013002408b832880631b44165811706a100a60378071036900260b5811701b90006024825301460d241c880ff02e2136c0388029046a09ac74382bf0416077c197851503b6077414c80f3006208ac13c80530cb61a6c03a8257045a034c059800111b60db41618cff137a0022029c2bf00920d1c3688b29067a037a018c0ff0572036c12c81bf0d3a18f40fa4029814603fc1a4839104a600a4018826b057d00c604380988053039415c8253014603fc038816d072201241a382b7006238cc15f802901b6083c07d805301e602fc11640fb8c7e1a443568fa51a55039605183910092039411582ab01f5039605183910692086415f819109b603fc024834704a60a6c157809906660cf46f9800101a603042a0853f025e146c0f8818b04da003c0b080e4813301241a38279078601c426d8b290d9a195c11680d3017e02cc00080f30556014c04c805503160e341b68005065e040c6f98d6f012a18c44a240a383ae03cc0e9823500a6076419784eb04a601bc0518665000103ee05180b281bf0004051c0d304590126086804880b7076402d409781da25140cb8d3a809334a402a80490202050c02d8567063a01f6069812680b70cac0e682f8809303ec02d807d009237aa03ec4d9029a14fc02d83b901f604bc08680a31a5201f428d834b1c4a102c09485f91b26037c04b840b0772023409a865105b1053607d80a300b6136416d818b002503ee051805b021a13642a0853d06aa0b3c16d80fb03160e4207dc0051a5209441c382ff076d03e631980ec8147074c69480f880b7043426c805b1a760b8c02480a303a603e60d080808177018c04040a38722061408b82cd05c1026e0d581c70701016e08684d900b60d541868f4b1cae0984011809b01a60b9204dc541025e3aa41c883b71be60bdc26081b101360b840608129011617e40278209043e060204dc221076e138c1c8854105ee0b340e3809b02a617e410a409b836213047df8bb10d0d01f61b482d5038e0daa02dc10d09b2058c1ac814d031a016c05d808100fa074c1cf80f90d4901f605d818900263b0a02dc18f086610e426c816306b205340c6810d0332035402d801300fa33ec0b3405b821a13640b18359029a063c0cc80d5073a01540c682d3069e07fc6a18d6f070e022c110836d0ad20edc184830f021a0e44219843901021c7407d81850342026c0d681db0146016c17782bd137906660c681d7017e004c68b8d6f0c660784315418f89b2058c169818a831b10dc218843f04e5062605d82130d49058e08684d91be6150429f8ea904c214741c3837900aa33ec057414d9f6203b2057c15d015d04e64a1870b0a8104de0768945081e1c2c0fd405d80ba06cc319412f88b617f407641299f6603b2090c4cf075614fa08fc46103660cd208cc22d02ee0bf41a1410d80aa031c062822d0102) (q (ReplayFast.packedGroup 6 0xfc002825500ca401c00740058006006c22683cb02de172c02a800b009a0594053808f004200441fb8111000a029427c8228809b03c420083b3009e0f2c0b78467001e04ac084811b0cc2198c38184f5048e0c840a08011010620a201fc043003e005c028804d078210440058e03007e355c24f84a1016900fe02183c11c060144001801b089a1044027808f02ca003c2e2858301c1007e02180510006006c1e080530022116404781650186016c1b08365007e136400f405b801e000c22683b3079605bc2e5805506420c9c052854f05d20e341b880850dde04ac3b182910381014e021805100060154199852b009207da00dc055079605bc00d83ad074e004436a80a4809b0f2c0b7804d00fd014658f80cf19f5013e02f8042809b0974001404980520402023c02d134501161d383ad014a05cc0084043800207da01bc447049100d606c837a80670754118403188a620d2017c00703f500ae2f280e88053001c2a04025800e26c2011c0070489007e17b82e2800b0c54002401d8756001200cc3a50009005e0348004802b0c44002401380ce0012008c02d133d003e0168884801b00b43ec400b805a1f6a004c02d0fb9001e0008007001a033410b4007800e00441c1805519f6003a003c007002a004c0ec800900160f1c15d804480130e0c003827d0026047c0088009003e137c1b1809d017a38a403c822b0351004e00a8383000e004c6948159016500561c1800704fa00540098ecd027d0056004811f036616dc19840078a72005400883830012005c0c682b1000e031c05b848b0032056a003c017000e0e0c09d80090a72063421d801102b600741628096800f005c0048539031a001a00fcd3b0b5e353200ec01303b233da003c0071cc9005e00b800100220e0c06280cd003a2c7c0ad401d88da05a41f14017887a00441c180170026076467b8cfb02b5005e29c8ebb087a0e0c694863a8023004400e801705da08042848d290026076418f401d80223dfc17b8009077a15dc2e981490b2e0cd40008069019a13741628009066a004c064801d05ae0a7413780350d4a0d0a00bc38300220054004820d001603da00ac17102ea004a008c0110012001c68b40118012001c02a80af070600446978cff087a07640f1815f002a031404682c500e50056697843d087610d4175846d01aa01dc2ec401180aa02ac05740098852118422d800900aa02bc769800f800a0f441c9828e80130024006c0d100010026006800901060a8418e80011d8e01540ec83a2801b17f40c3400b818a0002004c009018e032c10b4009849e034c1314003805a00244fe844901fa004414381e901ea37f44d48003002a25d2004c01102160024005800d002e079467e84290642079c0088287005a3e9c07a800f1352041467583dd021d005e00580ab1a0100260048114801b002c00b847b0229002e008802d002e045400f89a9001a11cc0058f6a801b00b400f89a908e60044006802301120182011c005005a279408589f70306020200fc017022a393407a8011050e007c01689e503ce0a4c2e7846704be11f44fb897508ae022200fc017022a393407a8011050e0a4c2e783a7064e156c33e803319ed005e085800900230f2c01689fd002225d40f480f5002b19540404011805a00441e589fd005a07b4113823b0b06005c4fb4011805a0014008810b079627f4224840308f21c444a68f4d022a07e40404011805a27941e58011000a020408584fb005a27f41cb8449080611e43888d19129a018c20685a902f9004601683cb13fa0014224840308f21c3c28389f70bbe0542004c287005a00240b280f5016226a4007c47301fa0184001cee500060a9a006c297070a07f40304009850e153c239802d200203d468481e713ca0e2405889a9001200141d78c5100171554030400982120e2419181250a9e0b9c20386f107ce19f41ee8e230c260212003c0cd0001000e00581c30261000608680490002001c25580090022003401282f10422000c00780b3070e133c00f8221067a0bec037836d02d6196c32f86d10dea0b2416383990992005a007c0070006008c0084003800e0094004802900aa14a40db81cf0d421cd428f81d30102005400780028053002428f8011000200340038025042201bc02482f1095602cc1218d8f05f60cf4097800503b204a417c85f902d609c432d84c91bd900960408025000e074c0d040258022071c0008025035a048a012c01100020034003808b038e01241a284cd095605541c3802381a60eea006c0c1000e075c0f2822103ba0044000804909560e1c01182f106fe0bec0d080510019008e0e3809b068a0cf401b401f9be6004c6b740118002001c1798081035a0132004c0010092001c0808009003e0c7408082ad002200ac36886f305f60cec1cd805a803f001c03e401183ae0cb2006c1951d5500261ab81cd05e1001e004800707520202003c00d0012000400880230052007c06081210a3e001a00fc0010012003400880230052007c20985b7027203b200fc049000200240068011004600a417b82ab041609ac00f83330a8217940238025067a02fc1a1401f801a136c00080090022008c0c5804900520aac08182f7041609ac00f8541025a179401280bf079100961a982d10b2a087200fc049000200240068011004600a4155801f0086) (ReplayFast.packedGroup 4 0x2180cd000200141d68002800b0014001c00303ed00160478000800700bc0244001801201640b3808110961c3c57d805503ee001c00183cd0002027c74180370c66031400285c9002e004c14f81a500660af413b400980860024142847103ee0a8c35384d1026610b421c843f026a002c01c803d019a099a005c113005a0a8c40180ad00ae01ea004c04300be052c0b3802d100601044f981f7000e000c0dc814f053a0154319852d081a04040148023004a0b14134845d076a0a0c0628266800b0154006800b001200140258059001e0f5c0488395071e0044052832700690036004800500960164071400b80120014025805902ce01541cb821680130024006800b00a90036002804b00b2003c22480bb03dd002e1c180050096212c388894d080a039c07780f100fe011c040806309f6096c183400980aa0014025838310961c3c371801d003200440528323006207da002c411009e01541e5816f08e6010c0288003000a011c22b8045090e05940078109001204ac015845500fe16a42c8823b18ca039c0a38014801310441e5816f00aa010c0288003000a011c0228457090e059400780c308d60024006802700fe16a42c88c65007608ea002c3cb02de010c0288411009e007c00b80130102))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24535 : (runProg 6 (evenMask 217) (s24535,get4 s24535 0) p24535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h30 h64 h72 h76 h78 h87 h88 h91 h92 h96 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u88 (R u87 (R u72 Z1230 72) 87) 88)
  have u84 := (R u88 (R u87 (R u72 Z1233 72) 87) 88)
  have u120 := (R u88 (R u87 (R u72 Z1237 72) 87) 88)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24535 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4568 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1284 91),(R (R Z5784 u96 96) u120 120),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7304 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z3200⟩,⟨⟨Z244,Z5245,Z244,Z244⟩,⟨(R (R Z1567 u86 86) u96 96),(R Z6238 u16 16),(R (R Z1567 u86 86) u96 96),(R (R Z1567 u86 86) u96 96)⟩,⟨Z2480,(R Z7526 u92 92),Z2480,Z2480⟩,Z3491⟩,⟨⟨(R Z510 u78 78),(R (R Z5377 u84 84) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1858,(R (R Z6769 u16 16) u92 92),Z1858,Z1858⟩,Z2651,Z3716⟩,⟨⟨Z907,Z5631,Z907,Z907⟩,⟨Z2048,(R Z7004 u30 30),Z2048,Z2048⟩,(R Z2942 u123 123),Z4229⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1330 u30 30),Z5823,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2311 45),(R Z7346 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3246⟩,⟨⟨(R u72 Z330 72),(R (R Z5273 u96 96) u120 120),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1614,(R Z6282 u16 16),Z1614,Z1614⟩,⟨(R u113 Z2507 113),(R (R Z7688 u30 30) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3528⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5441 u86 86),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1890,Z6801,Z1890,Z1890⟩,(R u113 Z2718 113),Z3793⟩,⟨⟨Z991,(R Z5710 u96 96),Z991,Z991⟩,⟨(R u72 Z2079 72),(R (R Z7128 u30 30) u92 92),(R u72 Z2079 72),(R u72 Z2079 72)⟩,(R u124 Z2984 124),(R (R Z4254 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4714 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1398 91),Z5862,(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u109 Z2328 109),(R (R Z7368 u16 16) u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3327⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z5305,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1731,Z6442,Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R Z7776 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3615⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z5476 u86 86),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1962,(R (R Z6855 u30 30) u64 64),Z1962,Z1962⟩,(R (R Z2784 u86 86) u120 120),Z3843⟩,⟨⟨(R u87 Z1082 87),Z5742,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2155,(R Z7184 u16 16),Z2155,Z2155⟩,(R u124 (R (R Z3100 u92 92) u123 123) 124),(R Z4430 u96 96)⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z5209 u86 86),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1492,(R Z6066 u30 30),Z1492,Z1492⟩,⟨(R u109 Z2363 109),(R Z7402 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3432⟩,⟨⟨(R u65 Z440 65),(R Z5341 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1780,Z6656,Z1780,Z1780⟩,⟨(R u113 Z2558 113),Z7837,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3671⟩,⟨⟨Z775,Z5603,Z775,Z775⟩,⟨Z1991,(R (R Z6923 u16 16) u30 30),Z1991,Z1991⟩,(R u87 Z2833 87),Z3882⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),(R Z5763 u96 96),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u43 Z2222 43),(R Z7263 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3151 109),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4576 u96 96) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1305,Z5791,Z1305,Z1305⟩,⟨(R u107 Z2269 107),(R (R Z7311 u16 16) u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3207⟩,⟨⟨(R Z270 u8 8),Z5260,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R Z6256 u16 16) u92 92),(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,⟨Z2484,(R Z7536 u30 30),Z2484,Z2484⟩,Z3498⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z5389 u84 84),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1866,(R Z6774 u16 16),Z1866,Z1866⟩,(R u124 Z2662 124),Z3741⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z5638,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z2052,(R (R Z7008 u30 30) u64 64),Z2052,Z2052⟩,Z2963,Z4234⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4668,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1341,Z5830,Z1341,Z1341⟩,⟨(R u109 Z2315 109),(R (R Z7354 u16 16) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3262 u123 123)⟩,⟨⟨(R u72 Z335 72),Z5286,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u87 Z1618 87),(R Z6316 u30 30),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2511 113),(R (R Z7733 u30 30) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3557⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z5458 u86 86),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u109 Z1924 109),Z6833,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2734,Z3813⟩,⟨⟨Z998,(R Z5715 u96 96),Z998,Z998⟩,⟨Z2086,(R Z7143 u30 30),Z2086,Z2086⟩,(R u124 Z2988 124),(R Z4288 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4732,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),(R Z5966 u16 16),(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7378 u16 16),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3353⟩,⟨⟨(R u72 Z394 72),Z5312,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1754,(R (R Z6534 u30 30) u92 92),Z1754,Z1754⟩,⟨(R u49 Z2530 49),(R Z7783 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3619⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z5487 u86 86),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1968,Z6870,Z1968,Z1968⟩,Z2790,Z3861⟩,⟨⟨Z1102,(R Z5748 u120 120),Z1102,Z1102⟩,⟨Z2201,(R Z7193 u30 30),Z2201,Z2201⟩,Z3105,Z4447⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5215 u86 86),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1500,Z6086,Z1500,Z1500⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7444 u30 30) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3437⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z5346 u84 84),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u43 Z1789 43),(R Z6698 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2579 49),Z3680⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5608 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1995,(R Z6928 u16 16),Z1995,Z1995⟩,Z2846,Z3906⟩,⟨⟨(R u87 Z1187 87),(R Z5768 u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2226 107),Z7280,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3179 u64 64),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4588 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1311,Z5802,Z1311,Z1311⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7322 u16 16) u92 92),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3211⟩,⟨⟨Z300,(R Z5264 u120 120),Z300,Z300⟩,⟨Z1582,(R (R Z6260 u16 16) u30 30),Z1582,Z1582⟩,⟨(R u49 Z2493 49),(R Z7593 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3505⟩,⟨⟨(R u107 Z556 107),(R Z5403 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1879,(R Z6783 u92 92),Z1879,Z1879⟩,(R u49 Z2682 49),Z3760⟩,⟨⟨Z936,(R Z5643 u120 120),Z936,Z936⟩,⟨Z2060,(R Z7053 u16 16),Z2060,Z2060⟩,(R Z2970 u60 60),(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4680 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1351,(R Z5843 u120 120),Z1351,Z1351⟩,⟨(R u109 Z2320 109),(R (R Z7360 u16 16) u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u87 Z345 87),Z5293,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z6366 u30 30),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z7738 u30 30) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3564⟩,⟨⟨(R u45 Z634 45),(R (R Z5465 u86 86) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1939,(R Z6844 u92 92),Z1939,Z1939⟩,Z2754,Z3825⟩,⟨⟨Z1005,(R Z5721 u120 120),Z1005,Z1005⟩,⟨(R Z2096 u120 120),(R Z7175 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z2997,(R (R Z4330 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5198 u84 84) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u12 Z1425 12),(R Z5996 u30 30),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2337 45),(R Z7385 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3373⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5318 u84 84) u86 86),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1769,(R Z6594 u30 30),Z1769,Z1769⟩,⟨(R u113 Z2550 113),(R Z7787 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3635⟩,⟨⟨(R Z747 u16 16),(R Z5497 u86 86),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1976,(R Z6880 u64 64),Z1976,Z1976⟩,Z2801,Z3874⟩,⟨⟨(R (R Z1121 u24 24) u30 30),(R Z5754 u96 96),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2205,(R (R Z7248 u30 30) u92 92),Z2205,Z2205⟩,(R u109 Z3134 109),(R Z4456 u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5220 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1513,Z6118,Z1513,Z1513⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7455 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3455⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z5367 u84 84),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u107 Z1827 107),Z6725,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2605 113),Z3688⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5612 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2017,Z6939,Z2017,Z2017⟩,(R (R Z2864 u24 24) u64 64),Z4209⟩,⟨⟨(R u87 Z1200 87),(R Z5773 u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2232 107),(R Z7294 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3184 u30 30) u64 64),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4626,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1321,(R Z5813 u120 120),Z1321,Z1321⟩,⟨(R u45 Z2301 45),(R Z7328 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z5269 u96 96),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u91 Z1610 91),(R Z6272 u16 16),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u49 Z2500 49),(R Z7601 u30 30),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3519⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z5411 u84 84),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1886,Z6788,Z1886,Z1886⟩,(R u113 Z2708 113),Z3764⟩,⟨⟨(R Z960 u27 27),(R Z5649 u120 120),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z2071 u8 8),(R (R Z7067 u16 16) u64 64),(R Z2071 u8 8),(R Z2071 u8 8)⟩,(R u124 Z2975 124),Z4248⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4702,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1356 u92 92),Z5855,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2324 109),(R (R Z7364 u16 16) u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3321⟩,⟨⟨(R u72 Z383 72),(R Z5299 u120 120),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6414 u30 30),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2521 113),(R Z7763 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3595⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5469 u86 86) u96 96) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1953,(R Z6851 u30 30),Z1953,Z1953⟩,Z2777,Z3829⟩,⟨⟨(R Z1064 u23 23),(R Z5734 u120 120),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7180 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u124 Z3090 124),(R (R Z4356 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5203 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1477,Z6034,Z1477,Z1477⟩,⟨(R u109 Z2357 109),(R Z7393 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3384⟩,⟨⟨(R u1 Z408 1),(R (R Z5322 u84 84) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1774,Z6630,Z1774,Z1774⟩,⟨(R u113 Z2554 113),(R Z7792 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3653⟩,⟨⟨Z755,(R Z5508 u86 86),Z755,Z755⟩,⟨Z1986,(R Z6917 u16 16),Z1986,Z1986⟩,(R u87 Z2828 87),Z3878⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),(R Z5759 u96 96),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u43 Z2214 43),(R Z7259 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3143 109),(R Z4513 u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5239,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1517,(R Z6198 u30 30),Z1517,Z1517⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7459 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3462⟩,⟨⟨Z505,(R (R Z5373 u84 84) u96 96),Z505,Z505⟩,⟨Z1849,(R Z6755 u30 30),Z1849,Z1849⟩,Z2628,Z3708⟩,⟨⟨Z883,(R Z5621 u120 120),Z883,Z883⟩,⟨Z2043,(R Z6970 u64 64),Z2043,Z2043⟩,(R u49 Z2902 49),(R Z4214 u96 96)⟩,⟨⟨(R Z1278 u27 27),(R Z5778 u96 96),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7300 u16 16),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3195,(R Z4562 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4570 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1287,(R (R Z5785 u96 96) u120 120),Z1287,Z1287⟩,⟨(R u43 Z2247 43),(R Z7305 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3202⟩,⟨⟨Z247,Z5246,Z247,Z247⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z6240 u16 16),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨Z2481,(R Z7532 u30 30),Z2481,Z2481⟩,Z3493⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R (R Z5378 u84 84) u96 96) u120 120),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1859,(R (R Z6770 u16 16) u30 30),Z1859,Z1859⟩,(R Z2652 u60 60),Z3719⟩,⟨⟨Z908,Z5632,Z908,Z908⟩,⟨Z2049,(R Z7005 u30 30),Z2049,Z2049⟩,Z2946,Z4231⟩⟩,⟨⟨⟨Z35,Z4648,Z35,Z35⟩,⟨Z1338,Z5826,Z1338,Z1338⟩,⟨(R u45 Z2312 45),(R Z7349 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3252⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R Z5275 u96 96),(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R Z6292 u16 16) u64 64),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u113 Z2508 113),(R Z7697 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3531⟩,⟨⟨Z618,(R Z5442 u86 86),Z618,Z618⟩,⟨(R u45 Z1892 45),(R Z6809 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2719 113),Z3794⟩,⟨⟨Z992,(R Z5711 u96 96),Z992,Z992⟩,⟨Z2080,(R Z7138 u30 30),Z2080,Z2080⟩,(R u124 Z2985 124),(R (R Z4256 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4716 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1403 91),(R Z5865 u120 120),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u45 Z2330 45),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3328⟩,⟨⟨(R u72 Z390 72),Z5306,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1742,(R Z6446 u64 64),Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R Z7777 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3616⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z5477 u86 86) u120 120),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1964,Z6857,Z1964,Z1964⟩,(R (R Z2786 u86 86) u120 120),Z3847⟩,⟨⟨(R u87 Z1083 87),(R Z5743 u120 120),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2175,(R Z7185 u16 16),Z2175,Z2175⟩,(R u124 (R (R Z3101 u92 92) u123 123) 124),(R Z4432 u96 96)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5211 u86 86),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1493,(R Z6068 u30 30),Z1493,Z1493⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7406,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3433⟩,⟨⟨(R u65 Z446 65),(R (R Z5342 u84 84) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1781,Z6658,Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R Z7839 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3672⟩,⟨⟨Z776,(R Z5604 u120 120),Z776,Z776⟩,⟨Z1992,(R Z6925 u16 16),Z1992,Z1992⟩,(R Z2834 u120 120),Z3884⟩,⟨⟨(R u88 (R u87 Z1183 87) 88),(R (R Z5764 u96 96) u120 120),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u43 Z2223 43),(R (R Z7264 u30 30) u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3153,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4582 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1307,(R Z5792 u120 120),Z1307,Z1307⟩,⟨(R u107 Z2270 107),(R Z7315 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3208⟩,⟨⟨(R u72 Z277 72),Z5261,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1572,(R (R Z6257 u16 16) u30 30),Z1572,Z1572⟩,⟨Z2485,(R Z7537 u30 30),Z2485,Z2485⟩,Z3500⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z5391 u84 84),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1869,(R Z6775 u16 16),Z1869,Z1869⟩,(R u124 Z2668 124),Z3756⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5639 u120 120),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z2054,(R Z7033 u64 64),Z2054,Z2054⟩,Z2964,Z4235⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4672,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1342,Z5831,Z1342,Z1342⟩,⟨(R u109 Z2316 109),(R (R Z7355 u16 16) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z5287,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z6320,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2513 113),(R (R Z7734 u30 30) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3559⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z5459 u86 86),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u109 Z1925 109),(R (R Z6839 u30 30) u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2748,Z3817⟩,⟨⟨Z999,(R Z5716 u96 96),Z999,Z999⟩,⟨(R u72 Z2088 72),(R (R Z7144 u30 30) u64 64),(R u72 Z2088 72),(R u72 Z2088 72)⟩,Z2989,(R Z4292 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5193 u84 84) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),(R Z5968 u16 16),(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u45 Z2334 45),(R Z7379 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3357⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z5314 u84 84) u86 86),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1755,(R Z6554 u92 92),Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R Z7784 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3620⟩,⟨⟨Z724,(R Z5488 u86 86),Z724,Z724⟩,⟨Z1969,Z6871,Z1969,Z1969⟩,Z2792,Z3866⟩,⟨⟨Z1105,(R Z5749 u120 120),Z1105,Z1105⟩,⟨Z2202,(R Z7206 u30 30),Z2202,Z2202⟩,(R u45 Z3108 45),Z4448⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5216 u86 86),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1503,Z6094,Z1503,Z1503⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7448 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3451⟩,⟨⟨(R u14 Z466 14),(R Z5350 u84 84),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u107 Z1815 107),(R Z6715 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2588 49),Z3682⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5609 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1996,(R Z6929 u16 16),Z1996,Z1996⟩,Z2852,Z3930⟩,⟨⟨(R u87 Z1190 87),(R Z5769 u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2227 107),(R Z7282 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z3180 u30 30) u64 64),(R Z4540 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4600,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1315,(R Z5807 u120 120),Z1315,Z1315⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z7323 u16 16) u30 30),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3224⟩,⟨⟨Z315,Z5266,Z315,Z315⟩,⟨Z1588,(R Z6264 u16 16),Z1588,Z1588⟩,⟨(R u49 Z2495 49),(R Z7598 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3506⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z5407 u84 84),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1880,(R Z6784 u30 30),Z1880,Z1880⟩,(R u49 Z2688 49),Z3761⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z5645,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z2061,(R Z7055 u16 16),Z2061,Z2061⟩,Z2971,Z4245⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4688,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1352,(R Z5848 u120 120),Z1352,Z1352⟩,⟨(R u109 Z2321 109),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R u87 Z346 87),(R Z5294 u120 120),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z6368 u30 30),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7739 u30 30) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3566⟩,⟨⟨(R u109 Z657 109),(R (R Z5466 u86 86) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1943,(R Z6848 u30 30),Z1943,Z1943⟩,Z2755,Z3826⟩,⟨⟨Z1009,Z5726,Z1009,Z1009⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7177 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u43 Z3011 43),(R (R Z4332 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5200 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u12 Z1427 12),Z6000,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7387 u16 16) u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3375⟩,⟨⟨(R u88 (R u72 Z399 72) 88),(R (R Z5319 u84 84) u86 86),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1770,(R Z6596 u30 30),Z1770,Z1770⟩,⟨(R u113 Z2551 113),(R Z7788 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3637⟩,⟨⟨(R Z749 u16 16),(R Z5498 u86 86),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1979,(R Z6892 u30 30),Z1979,Z1979⟩,Z2804,Z3875⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),(R Z5755 u96 96),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2206,(R (R Z7256 u64 64) u92 92),Z2206,Z2206⟩,(R u109 Z3137 109),Z4465⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z5221 u86 86),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1514,(R Z6172 u16 16),Z1514,Z1514⟩,⟨Z2435,(R Z7456 u30 30),Z2435,Z2435⟩,Z3456⟩,⟨⟨(R u12 Z475 12),(R Z5368 u84 84),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u107 Z1828 107),(R Z6739 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2614 113),Z3691⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5613 u96 96) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2018,(R Z6945 u64 64),Z2018,Z2018⟩,(R (R Z2865 u24 24) u64 64),Z4210⟩,⟨⟨Z1254,(R Z5774 u96 96),Z1254,Z1254⟩,⟨(R u107 Z2234 107),(R Z7296 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3185,(R Z4556 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4628,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1322,Z5816,Z1322,Z1322⟩,⟨(R u45 Z2307 45),(R Z7330 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R Z324 u8 8) u23 23),(R Z5270 u96 96),(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R u91 Z1611 91),(R Z6274 u16 16),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u49 Z2502 49),(R Z7602 u30 30),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3521⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5414 u84 84) u120 120),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1887,(R Z6796 u92 92),Z1887,Z1887⟩,(R u113 Z2712 113),Z3765⟩,⟨⟨(R (R Z962 u23 23) u27 27),Z5652,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R Z2072 u8 8),(R Z7073 u30 30),(R Z2072 u8 8),(R Z2072 u8 8)⟩,(R u124 Z2976 124),Z4249⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4704,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1357 u92 92),Z5856,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2325 109),(R (R Z7365 u16 16) u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3322⟩,⟨⟨(R u72 Z384 72),Z5301,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6416 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,(R (R Z7765 u64 64) u92 92),Z2522,Z2522⟩,Z3609⟩,⟨⟨(R u109 Z664 109),(R (R Z5471 u86 86) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1955,(R Z6852 u30 30),Z1955,Z1955⟩,(R Z2781 u120 120),Z3830⟩,⟨⟨(R Z1065 u23 23),Z5736,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7181 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u124 Z3092 124),(R Z4368 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5204 u84 84) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1489 u30 30),(R Z6038 u16 16),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2358 109),(R (R Z7394 u16 16) u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3385⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5323 u84 84) u86 86) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1775,Z6638,Z1775,Z1775⟩,⟨(R u113 Z2555 113),(R (R Z7793 u30 30) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3654⟩,⟨⟨Z772,(R Z5598 u96 96),Z772,Z772⟩,⟨Z1988,(R Z6918 u16 16),Z1988,Z1988⟩,Z2830,Z3879⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),(R Z5760 u96 96),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u43 Z2216 43),(R Z7260 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u109 Z3145 109),(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5241,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1518,Z6218,Z1518,Z1518⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7460 u30 30) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3465⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5374 u84 84) u96 96),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1850,Z6758,Z1850,Z1850⟩,Z2647,Z3710⟩,⟨⟨Z894,Z5626,Z894,Z894⟩,⟨Z2044,(R (R Z6992 u30 30) u92 92),Z2044,Z2044⟩,(R u49 Z2908 49),(R Z4216 u96 96)⟩,⟨⟨Z1279,(R (R Z5779 u96 96) u120 120),Z1279,Z1279⟩,⟨Z2242,(R Z7301 u16 16),Z2242,Z2242⟩,Z3197,(R Z4563 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4572 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1293 91),(R Z5788 u96 96),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z7306 u16 16) u64 64),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3205⟩,⟨⟨(R u14 Z264 14),(R Z5258 u96 96),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),(R Z6242 u16 16),(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,⟨Z2482,(R Z7533 u30 30),Z2482,Z2482⟩,Z3495⟩,⟨⟨Z512,(R (R Z5380 u84 84) u96 96),Z512,Z512⟩,⟨Z1862,(R Z6772 u16 16),Z1862,Z1862⟩,(R Z2653 u60 60),Z3733⟩,⟨⟨Z929,(R Z5634 u120 120),Z929,Z929⟩,⟨Z2050,(R Z7006 u30 30),Z2050,Z2050⟩,Z2953,Z4232⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4652,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1339,Z5827,Z1339,Z1339⟩,⟨(R u109 Z2313 109),(R Z7351 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3258 u123 123)⟩,⟨⟨(R u72 Z333 72),(R Z5276 u96 96),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z6298,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u113 Z2509 113),(R Z7703 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3553⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z5454 u86 86) u96 96),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u45 Z1904 45),Z6812,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2725 113),Z3799⟩,⟨⟨Z993,(R Z5712 u96 96),Z993,Z993⟩,⟨(R u72 Z2082 72),(R Z7140 u30 30),(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R u124 Z2986 124),(R Z4263 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4718 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z5868,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u45 Z2331 45),(R Z7374 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3351⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z5308 u120 120),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1749,(R Z6500 u30 30),Z1749,Z1749⟩,⟨(R u49 Z2528 49),(R Z7778 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3617⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R Z5480 u86 86),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1966,Z6863,Z1966,Z1966⟩,Z2787,Z3849⟩,⟨⟨(R Z1093 u86 86),Z5745,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2177,(R Z7186 u16 16),Z2177,Z2177⟩,(R u124 (R (R Z3102 u92 92) u123 123) 124),Z4444⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5212 u86 86) u96 96),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1494,Z6074,Z1494,Z1494⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7414 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3434⟩,⟨⟨(R u65 Z449 65),(R Z5344 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1782,Z6694,Z1782,Z1782⟩,(R u49 Z2577 49),Z3675⟩,⟨⟨(R u72 Z812 72),Z5606,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1993,(R Z6926 u16 16),Z1993,Z1993⟩,Z2841,Z3885⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),(R Z5766 u96 96),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u43 Z2224 43),(R Z7277 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3158,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4584 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1309,Z5797,Z1309,Z1309⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7318 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3209⟩,⟨⟨(R u72 Z286 72),Z5262,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1575,(R (R Z6258 u16 16) u30 30),Z1575,Z1575⟩,⟨Z2486,(R (R Z7538 u30 30) u64 64),Z2486,Z2486⟩,Z3501⟩,⟨⟨(R u107 Z551 107),(R Z5392 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1875,(R Z6777 u16 16),Z1875,Z1875⟩,(R (R Z2677 u84 84) u120 120),Z3758⟩,⟨⟨(R Z933 u84 84),Z5641,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2055,(R Z7037 u16 16),Z2055,Z2055⟩,Z2965,Z4236⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4674,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1343,(R Z5834 u120 120),Z1343,Z1343⟩,⟨(R u109 Z2317 109),(R (R Z7357 u16 16) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u87 Z340 87),(R Z5288 u120 120),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6338,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7735 u30 30) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3560⟩,⟨⟨(R u45 Z631 45),(R Z5462 u86 86),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u109 Z1931 109),(R Z6842 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2749,Z3818⟩,⟨⟨Z1003,Z5718,Z1003,Z1003⟩,⟨(R u72 Z2090 72),(R Z7173 u16 16),(R u72 Z2090 72),(R u72 Z2090 72)⟩,Z2990,(R Z4296 u84 84)⟩⟩,⟨⟨⟨Z87,(R Z5195 u84 84),Z87,Z87⟩,⟨(R (R u91 Z1412 91) u123 123),Z5978,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u45 Z2335 45),(R Z7381 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3359⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R (R Z5316 u84 84) u86 86),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1756,(R Z6574 u30 30),Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R Z7785 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3632⟩,⟨⟨Z738,(R Z5494 u86 86),Z738,Z738⟩,⟨Z1970,Z6872,Z1970,Z1970⟩,Z2793,Z3868⟩,⟨⟨Z1114,Z5752,Z1114,Z1114⟩,⟨Z2203,(R Z7218 u30 30),Z2203,Z2203⟩,(R u45 Z3115 45),Z4452⟩⟩,⟨⟨⟨Z194,(R Z5217 u86 86),Z194,Z194⟩,⟨Z1504,(R Z6098 u64 64),Z1504,Z1504⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7453 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3452⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z5351 u84 84),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u107 Z1818 107),(R Z6722 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2602 113),Z3683⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5610 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2006,(R Z6930 u16 16),Z2006,Z2006⟩,(R Z2861 u64 64),(R Z4196 u86 86)⟩,⟨⟨(R u87 Z1193 87),(R (R Z5770 u96 96) u120 120),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2228 107),(R Z7291 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3181 u30 30) u64 64),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4604,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1316,Z5810,Z1316,Z1316⟩,⟨(R u45 Z2299 45),(R Z7325 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z318,Z5267,Z318,Z318⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z6266 u16 16),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u49 Z2496 49),(R Z7599 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3510⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z5408 u84 84) u120 120),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1884,Z6786,Z1884,Z1884⟩,(R u49 Z2694 49),Z3762⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z5646,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z2063,(R (R Z7059 u16 16) u30 30),Z2063,Z2063⟩,(R Z2972 u60 60),Z4246⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4692,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1353,(R Z5849 u120 120),Z1353,Z1353⟩,⟨(R u109 Z2322 109),(R (R Z7362 u16 16) u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3318⟩,⟨⟨(R u72 Z380 72),Z5296,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1678,Z6406,Z1678,Z1678⟩,⟨(R u113 Z2519 113),(R (R (R Z7740 u30 30) u64 64) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3589⟩,⟨⟨(R u109 Z659 109),(R (R Z5467 u86 86) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1949,(R Z6849 u30 30),Z1949,Z1949⟩,Z2759,Z3827⟩,⟨⟨(R Z1011 u24 24),Z5731,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7178 u16 16) u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u43 Z3016 43),(R Z4340 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5201 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u12 Z1430 12),Z6008,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7388 u16 16),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3380⟩,⟨⟨(R u72 Z401 72),(R (R Z5320 u84 84) u86 86),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1771,(R (R Z6598 u30 30) u64 64),Z1771,Z1771⟩,⟨(R u113 Z2552 113),(R (R Z7790 u30 30) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩,⟨⟨Z751,(R Z5501 u86 86),Z751,Z751⟩,⟨Z1981,(R Z6901 u16 16),Z1981,Z1981⟩,(R Z2810 u23 23),Z3876⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),(R Z5756 u96 96),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u43 Z2212 43),(R Z7257 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3139 109),Z4467⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5236,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1515,Z6174,Z1515,Z1515⟩,⟨(R Z2456 u64 64),(R Z7457 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3458⟩,⟨⟨(R u14 Z478 14),(R Z5371 u84 84),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1833,Z6742,Z1833,Z1833⟩,(R u113 Z2617 113),Z3696⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5615 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2020,(R Z6950 u30 30),Z2020,Z2020⟩,(R (R Z2866 u24 24) u64 64),Z4211⟩,⟨⟨(R Z1275 u27 27),(R (R Z5775 u96 96) u120 120),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u107 Z2237 107),(R (R Z7297 u16 16) u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3186,(R Z4560 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1323,Z5818,Z1323,Z1323⟩,⟨(R u45 Z2309 45),(R (R Z7343 u16 16) u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3239⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R Z5271 u96 96),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R u87 Z1612 87),(R Z6278 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2505 49),(R Z7603 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3522⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5417 u84 84),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1888,(R Z6797 u30 30),Z1888,Z1888⟩,(R u113 Z2713 113),Z3767⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R Z5708 u96 96),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z2076,(R Z7086 u30 30),Z2076,Z2076⟩,Z2979,Z4251⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4706,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1359 u92 92),(R Z5858 u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2326 109),(R (R Z7366 u16 16) u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3324⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z5302,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6430,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R Z7774 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3613⟩,⟨⟨(R Z665 u78 78),(R (R Z5472 u86 86) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1956,(R Z6853 u30 30),Z1956,Z1956⟩,(R (R Z2782 u86 86) u120 120),Z3831⟩,⟨⟨Z1067,Z5737,Z1067,Z1067⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7182 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u124 Z3095 124),Z4426⟩⟩,⟨⟨⟨Z139,(R Z5206 u84 84),Z139,Z139⟩,⟨(R Z1490 u30 30),(R Z6040 u16 16),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2360 109),(R Z7395 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3388⟩,⟨⟨(R u65 Z434 65),(R (R Z5325 u84 84) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1778,Z6648,Z1778,Z1778⟩,⟨(R u113 Z2556 113),(R (R Z7795 u30 30) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3656⟩,⟨⟨Z773,Z5600,Z773,Z773⟩,⟨Z1989,(R Z6919 u16 16),Z1989,Z1989⟩,(R u87 Z2831 87),Z3880⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),(R Z5761 u96 96),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u43 Z2217 43),(R Z7261 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u109 Z3147 109),(R Z4515 u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5242,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1552,(R Z6234 u16 16),Z1552,Z1552⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7492 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3467⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5375 u84 84) u96 96),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1853,(R Z6764 u16 16),Z1853,Z1853⟩,(R Z2649 u60 60),Z3712⟩,⟨⟨Z904,Z5627,Z904,Z904⟩,⟨Z2046,(R Z7002 u30 30),Z2046,Z2046⟩,(R u113 Z2928 113),Z4224⟩,⟨⟨(R u91 Z1281 91),(R Z5781 u96 96),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u43 Z2243 43),(R Z7302 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3198,(R Z4564 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4574 u96 96) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1296 91),Z5789,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z7310 u16 16) u92 92),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3206⟩,⟨⟨(R u14 Z267 14),Z5259,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R Z1570 u78 78) u86 86),(R Z6244 u16 16),(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨Z2483,(R Z7535 u30 30),Z2483,Z2483⟩,Z3496⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R (R Z5381 u84 84) u96 96),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1863,(R Z6773 u16 16),Z1863,Z1863⟩,(R Z2654 u60 60),Z3735⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z5637,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z2051,(R Z7007 u30 30),Z2051,Z2051⟩,Z2956,Z4233⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1340,(R Z5828 u120 120),Z1340,Z1340⟩,⟨(R u109 Z2314 109),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3260 u123 123)⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z5283,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R u91 Z1617 91),(R Z6314 u30 30),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u113 Z2510 113),(R (R Z7704 u30 30) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3555⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R Z5455 u86 86),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u109 Z1918 109),(R Z6830 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2726 113),Z3800⟩,⟨⟨Z997,(R (R Z5713 u96 96) u120 120),Z997,Z997⟩,⟨(R u72 Z2084 72),(R Z7141 u30 30),(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R u124 Z2987 124),(R (R Z4274 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4720 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),(R Z5871 u120 120),(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u45 Z2332 45),(R Z7377 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3352⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R Z5309 u120 120),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1753,Z6518,Z1753,Z1753⟩,⟨(R u49 Z2529 49),(R Z7782 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3618⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R Z5483 u86 86),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1967,Z6869,Z1967,Z1967⟩,Z2789,Z3854⟩,⟨⟨Z1101,Z5746,Z1101,Z1101⟩,⟨Z2178,(R (R Z7187 u16 16) u64 64),Z2178,Z2178⟩,(R u124 (R (R Z3103 u92 92) u123 123) 124),Z4445⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5213 u86 86),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1497,Z6078,Z1497,Z1497⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7435 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3436⟩,⟨⟨Z459,(R Z5345 u84 84),Z459,Z459⟩,⟨Z1784,Z6696,Z1784,Z1784⟩,(R u49 Z2578 49),Z3677⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),Z5607,(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨Z1994,(R Z6927 u16 16),Z1994,Z1994⟩,Z2843,Z3886⟩,⟨⟨(R u87 Z1186 87),(R Z5767 u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2225 43),Z7279,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3163,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4586 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1310,(R Z5798 u120 120),Z1310,Z1310⟩,⟨(R u107 Z2273 107),(R Z7321 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3210⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z5263,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1576,(R (R Z6259 u16 16) u30 30),Z1576,Z1576⟩,⟨(R u49 Z2490 49),(R (R Z7588 u30 30) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3503⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z5396 u84 84),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1877,Z6779,Z1877,Z1877⟩,Z2681,Z3759⟩,⟨⟨(R Z934 u86 86),Z5642,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2057,(R Z7044 u30 30),Z2057,Z2057⟩,(R Z2968 u60 60),(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4676,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1350,Z5838,Z1350,Z1350⟩,⟨(R u109 Z2318 109),(R (R Z7358 u16 16) u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u87 Z343 87),Z5290,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z6350,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z7737 u30 30) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3561⟩,⟨⟨(R u45 Z633 45),(R (R Z5464 u86 86) u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u109 Z1936 109),(R Z6843 u92 92),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2750,Z3823⟩,⟨⟨Z1004,Z5720,Z1004,Z1004⟩,⟨(R u72 Z2093 72),(R Z7174 u16 16),(R u72 Z2093 72),(R u72 Z2093 72)⟩,Z2991,(R (R Z4300 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5197 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1424,(R Z5994 u30 30),Z1424,Z1424⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7384 u16 16),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3372⟩,⟨⟨(R u72 Z397 72),(R (R (R Z5317 u84 84) u86 86) u96 96),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1768,(R Z6586 u30 30),Z1768,Z1768⟩,⟨(R u113 Z2549 113),(R (R Z7786 u30 30) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3633⟩,⟨⟨(R Z746 u16 16),(R (R Z5495 u86 86) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1975,(R Z6873 u64 64),Z1975,Z1975⟩,Z2795,Z3873⟩,⟨⟨(R (R Z1117 u24 24) u30 30),(R Z5753 u96 96),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2204,(R Z7239 u30 30),Z2204,Z2204⟩,(R u45 Z3121 45),(R Z4454 u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5218 u86 86) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1509,(R Z6108 u16 16),Z1509,Z1509⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7454 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3454⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z5363 u84 84) u96 96),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u107 Z1819 107),Z6724,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2604 113),Z3684⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5611 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2012,(R Z6937 u30 30),Z2012,Z2012⟩,(R (R Z2862 u24 24) u64 64),Z4204⟩,⟨⟨(R u87 Z1194 87),(R Z5772 u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2230 107),(R Z7293 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3182 u30 30) u64 64),Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1317,(R Z5812 u120 120),Z1317,Z1317⟩,⟨(R u45 Z2300 45),(R Z7326 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z5268 u96 96),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z6270 u16 16),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u49 Z2499 49),(R Z7600 u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3517⟩,⟨⟨(R u12 Z579 12),(R Z5410 u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1885,Z6787,Z1885,Z1885⟩,(R u49 Z2700 49),Z3763⟩,⟨⟨(R Z959 u23 23),(R Z5648 u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2066,(R Z7066 u16 16),Z2066,Z2066⟩,(R u124 Z2973 124),Z4247⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4696 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1355 u92 92),(R Z5853 u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2323 109),(R (R Z7363 u16 16) u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3319⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z5298,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6410 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),(R Z7755 u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3591⟩,⟨⟨(R u109 Z660 109),(R (R Z5468 u86 86) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1950,(R Z6850 u30 30),Z1950,Z1950⟩,Z2768,Z3828⟩,⟨⟨Z1042,Z5733,Z1042,Z1042⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7179 u16 16) u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u124 Z3089 124),(R Z4344 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5202 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1466,Z6018,Z1466,Z1466⟩,⟨(R u109 Z2356 109),(R Z7392 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3382⟩,⟨⟨Z406,(R (R Z5321 u84 84) u86 86),Z406,Z406⟩,⟨Z1772,(R (R Z6600 u30 30) u64 64),Z1772,Z1772⟩,⟨(R u113 Z2553 113),(R Z7791 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3641⟩,⟨⟨Z753,(R Z5502 u86 86),Z753,Z753⟩,⟨Z1985,(R Z6908 u30 30),Z1985,Z1985⟩,Z2827,Z3877⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),(R (R Z5757 u96 96) u120 120),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u43 Z2213 43),(R Z7258 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3141 109),Z4468⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5237 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1516,Z6182,Z1516,Z1516⟩,⟨(R Z2457 u16 16),(R Z7458 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3460⟩,⟨⟨Z495,(R Z5372 u84 84),Z495,Z495⟩,⟨Z1837,(R Z6748 u16 16),Z1837,Z1837⟩,(R Z2626 u123 123),Z3707⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5616 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2021,(R Z6962 u30 30),Z2021,Z2021⟩,Z2893,Z4212⟩,⟨⟨(R Z1276 u27 27),(R Z5777 u96 96),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u107 Z2239 107),(R (R Z7298 u16 16) u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3188,(R Z4561 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4636 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1327,(R Z5819 u120 120),Z1327,Z1327⟩,⟨(R u45 Z2310 45),(R (R Z7344 u16 16) u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3241⟩,⟨⟨(R u87 (R u72 Z329 72) 87),(R Z5272 u96 96),(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R u87 Z1613 87),(R Z6280 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2506 113),(R (R Z7604 u30 30) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3524⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z5433 u86 86) u96 96),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1889,Z6800,Z1889,Z1889⟩,(R u113 Z2714 113),Z3773⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R Z5709 u96 96),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z2077,(R Z7098 u30 30),Z2077,Z2077⟩,(R u124 Z2983 124),Z4252⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1397 91),(R Z5859 u120 120),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u109 Z2327 109),(R (R Z7367 u16 16) u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3325⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R Z5303 u120 120),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6438,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z7775 u30 30) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3614⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R Z5475 u86 86),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1959,(R Z6854 u30 30),Z1959,Z1959⟩,(R (R Z2783 u86 86) u120 120),Z3842⟩,⟨⟨(R Z1068 u23 23),Z5738,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7183 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u124 (R Z3099 u123 123) 124),Z4428⟩⟩,⟨⟨⟨Z141,(R Z5207 u84 84),Z141,Z141⟩,⟨(R Z1491 u30 30),Z6058,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2361 109),(R Z7401 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3390⟩,⟨⟨(R u65 Z437 65),(R (R Z5326 u84 84) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1779,(R Z6650 u64 64),Z1779,Z1779⟩,⟨(R u113 Z2557 113),Z7833,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3658⟩,⟨⟨Z774,Z5602,Z774,Z774⟩,⟨Z1990,(R (R Z6922 u16 16) u92 92),Z1990,Z1990⟩,(R u87 Z2832 87),Z3881⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),(R Z5762 u96 96),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u43 Z2221 43),(R Z7262 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u109 Z3150 109),(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5243 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u96 96),(R Z6236 u16 16),(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96)⟩,⟨Z2477,(R (R Z7522 u30 30) u92 92),Z2477,Z2477⟩,Z3488⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z5376 u84 84) u96 96),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1856,(R Z6766 u16 16),Z1856,Z1856⟩,(R Z2650 u60 60),Z3713⟩,⟨⟨Z906,(R Z5628 u120 120),Z906,Z906⟩,⟨Z2047,(R Z7003 u30 30),Z2047,Z2047⟩,(R u113 Z2937 113),Z4228⟩,⟨⟨(R u91 Z1283 91),(R Z5782 u96 96),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u43 Z2244 43),(R Z7303 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3199,(R Z4566 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24535 ok24535)
