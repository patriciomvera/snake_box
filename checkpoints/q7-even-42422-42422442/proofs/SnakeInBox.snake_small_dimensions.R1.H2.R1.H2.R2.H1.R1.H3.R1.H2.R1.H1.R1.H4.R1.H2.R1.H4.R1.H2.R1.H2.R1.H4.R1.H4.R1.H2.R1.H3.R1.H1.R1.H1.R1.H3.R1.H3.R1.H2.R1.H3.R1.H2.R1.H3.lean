import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s23984 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112163072114764) (lf 57349) (lf 57349)) (node (lf 516139) (lf 950362884998135822) (lf 516139) (lf 516139)) (node (lf 102762089264516544363790356) (lf 134153170223166) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523833459)) (node (node (lf 110512261177481) (lf 139650862661660) (lf 110512261177481) (lf 110512261177481)) (node (lf 16845889725) (lf 103363220307976) (lf 16845889725) (lf 16845889725)) (lf 6241820749) (lf 3309861)) (node (node (lf 12013707411) (lf 123156846411872) (lf 12013707411) (lf 12013707411)) (node (lf 8412634141899923931268) (lf 8781587009179482718228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040927463) (lf 107212988088350)) (node (node (lf 123708011454623) (lf 136352328237176) (lf 123708011454623) (lf 123708011454623)) (node (lf 130306155323533) (lf 134151425392676) (lf 130306155323533) (lf 130306155323533)) (lf 7449976937) (lf 113262785462350))) (node (node (node (lf 7158066364012550996100) (lf 1135023663994601556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825623077) (lf 1099000915631702052) (lf 3825623077) (lf 3825623077)) (node (lf 679959) (lf 130857453863016) (lf 679959) (lf 679959)) (lf 14020088513050675216444)) (node (node (lf 42333143932939) (lf 1144037459110920220) (lf 42333143932939) (lf 42333143932939)) (node (lf 1548349) (lf 90169349013516) (lf 1548349) (lf 1548349)) (lf 778271) (lf 3457359)) (node (node (lf 12282159251) (lf 116561118822484) (lf 12282159251) (lf 12282159251)) (node (lf 57729796874309) (lf 11141382182) (lf 57729796874309) (lf 57729796874309)) (lf 136904835899561) (lf 13087801372)) (node (node (lf 1026915284316102818) (lf 1135043457754038392) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 100949364644899552838074382) (lf 9002866885365735079978) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 66528306159701) (lf 1135020368882270286))) (node (node (node (lf 11074183301) (lf 112161460944924) (lf 11074183301) (lf 11074183301)) (node (lf 7852236837) (lf 1071960072789844028) (lf 7852236837) (lf 7852236837)) (lf 5973385289) (lf 14093884496544365527102)) (node (node (lf 918828891648401540) (lf 1008900885134966814) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 17114325175) (lf 8781388847497343172622) (lf 17114325175) (lf 17114325175)) (lf 1892581) (lf 3490145)) (node (node (lf 101165808402568) (lf 12886393004) (lf 101165808402568) (lf 101165808402568)) (node (lf 1044945627757707400) (lf 1071971071261786192) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15772246187) (lf 1116999920575774750)) (node (node (lf 128105521160359) (lf 1117005970171428942) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750412365) (lf 8781496956978144444472) (lf 53331750412365) (lf 53331750412365)) (lf 1135043461982863572) (lf 112159850332188))) (node (node (node (lf 1122313) (lf 12886392860) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651826838) (lf 16375513171) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810587) (lf 3244301)) (node (node (lf 927828394254614662) (lf 1135012669817847838) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 46734412161093) (lf 10738630676) (lf 46734412161093) (lf 46734412161093)) (lf 7047258149) (lf 3506553)) (node (node (lf 10551960965571011592206) (lf 1144024268058640456) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 59928820162573) (lf 97867541135396) (lf 59928820162573) (lf 59928820162573)) (lf 9298226494919463764140) (lf 139651064365182)) (node (node (lf 95119232770189) (lf 8265069196502723313736) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724066449) (lf 8560226102284798001212) (lf 114912724066449) (lf 114912724066449)) (lf 2039929) (lf 138549740568700)))) (node (node (node (node (lf 1106053) (lf 136352327925880) (lf 1106053) (lf 1106053)) (node (lf 319503) (lf 950367283447365652) (lf 319503) (lf 319503)) (node (lf 121510330671253) (lf 129755526299716) (lf 121510330671253) (lf 121510330671253)) (lf 16980599019)) (node (node (lf 2885787659) (lf 1135017065582231580) (lf 2885787659) (lf 2885787659)) (node (lf 12684976283) (lf 8707908112678497615880) (lf 12684976283) (lf 12684976283)) (lf 6241755165) (lf 3547567)) (node (node (lf 46731190509587) (lf 12886393000) (lf 46731190509587) (lf 46731190509587)) (node (lf 5302198343) (lf 130851816718356) (lf 5302198343) (lf 5302198343)) (lf 16577847527) (lf 12886081603)) (node (node (lf 123708011454609) (lf 954875283403079756) (lf 123708011454609) (lf 123708011454609)) (node (lf 8707854109071898132676) (lf 8560136018197622521894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7315726417) (lf 123158390112352))) (node (node (node (lf 4630585349) (lf 92369580179484) (lf 4630585349) (lf 4630585349)) (node (lf 4094058517) (lf 1004417077253636134) (lf 4094058517) (lf 4094058517)) (node (lf 103367511432038938879508502) (lf 134156257230956) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139104664527069)) (node (node (lf 1207006483456303114) (lf 94569275572254) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 16980091053) (lf 103363488743436) (lf 16980091053) (lf 16980091053)) (lf 1826975) (lf 3424597)) (node (node (lf 10805764245) (lf 139650863005822) (lf 10805764245) (lf 10805764245)) (node (lf 99135754527527676485877828) (lf 936846589766008882) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1117020816129425576) (lf 139651063988252)) (node (node (lf 1324114368157466630) (lf 1008916280579457096) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 131405666967695) (lf 130853293113386) (lf 131405666967695) (lf 131405666967695)) (lf 8121131093) (lf 1135023667417153620))) (node (node (node (lf 1105927) (lf 138549740404764) (lf 1105927) (lf 1105927)) (node (lf 101717107957927) (lf 14161576004) (lf 101717107957927) (lf 101717107957927)) (lf 8120901705) (lf 1148555360443678942)) (node (node (lf 2080497671) (lf 918834390145531934) (lf 2080497671) (lf 2080497671)) (node (lf 106115691389089) (lf 8560136005003482988558) (lf 106115691389089) (lf 106115691389089)) (lf 1876131) (lf 3244397)) (node (node (lf 10671579283) (lf 138550680322172) (lf 10671579283) (lf 10671579283)) (node (lf 5302231115) (lf 15570567272) (lf 5302231115) (lf 5302231115)) (lf 13429788191944845590604) (lf 12886278307)) (node (node (lf 128104447385737) (lf 1117009268706312276) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223439) (lf 8707800052675719594040) (lf 6510223439) (lf 6510223439)) (lf 2023543) (lf 138548129792028))) (node (node (node (lf 145140366778372) (lf 116560447045660) (lf 145140366778372) (lf 145140366778372)) (node (lf 12953526455) (lf 76974940848136) (lf 12953526455) (lf 12953526455)) (lf 1728715) (lf 3440925)) (node (node (lf 114908697059465) (lf 9150503881753393463326) (lf 114908697059465) (lf 114908697059465)) (node (lf 97926681115943859833552900) (lf 9002749779680795328532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 6778560549) (lf 3391869)) (node (node (lf 86441664369572064459407374) (lf 1008922876307046484) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 100344827939109294114947084) (lf 8781496945983028166692) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1040495) (lf 112163273752652)) (node (node (lf 130303739125901) (lf 8265096220299510841420) (lf 130303739125901) (lf 130303739125901)) (node (lf 941365585509941392) (lf 8781695117560772362300) (lf 941365585509941392) (lf 941365585509941392)) (lf 13872496543863466033208) (lf 113261241565262)))) (node (node (node (node (lf 1597573) (lf 927851484065415240) (lf 1597573) (lf 1597573)) (node (lf 909327) (lf 122608164274236) (lf 909327) (lf 909327)) (node (lf 990909030104334484) (lf 8781695128555888640080) (lf 990909030104334484) (lf 990909030104334484)) (lf 2089211)) (node (node (lf 13624254603) (lf 1117004865827602460) (lf 13624254603) (lf 13624254603)) (node (lf 12013887643) (lf 6051171644292049518604) (lf 12013887643) (lf 12013887643)) (lf 16980386013) (lf 3424585)) (node (node (lf 116558232961156) (lf 116560447733844) (lf 116558232961156) (lf 116558232961156)) (node (lf 15503794375) (lf 828752502127525924) (lf 15503794375) (lf 15503794375)) (lf 15503777959) (lf 136352529252472)) (node (node (lf 1351843) (lf 1117005969500340302) (lf 1351843) (lf 1351843)) (node (lf 8707854107422429315212) (lf 129753513033766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1657385143260479568) (lf 138551552901244))) (node (node (node (lf 4630814725) (lf 900806791724777500) (lf 4630814725) (lf 4630814725)) (node (lf 7852154901) (lf 14966669354) (lf 7852154901) (lf 7852154901)) (lf 1827015) (lf 1139548161054703804)) (node (node (lf 112711552835723) (lf 954855490583167006) (lf 112711552835723) (lf 112711552835723)) (node (lf 8523341855) (lf 114358605185036) (lf 8523341855) (lf 8523341855)) (lf 1585320401457348696) (lf 3424599)) (node (node (lf 12416376969) (lf 1117005968560816206) (lf 12416376969) (lf 12416376969)) (node (lf 128106595147973) (lf 12349341752) (lf 128106595147973) (lf 128106595147973)) (lf 7315742763) (lf 107214598815774)) (node (node (lf 1035927981128999074) (lf 927853686309896268) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 131405532684431) (lf 8781496953679609561138) (lf 131405532684431) (lf 131405532684431)) (lf 136905641320661) (lf 1144037463741677664))) (node (node (node (lf 11208302727) (lf 109962706092060) (lf 11208302727) (lf 11208302727)) (node (lf 135802102669479) (lf 15570985064) (lf 135802102669479) (lf 135802102669479)) (lf 1007691) (lf 9408965512754617893054)) (node (node (lf 87420906365063) (lf 1116992773750194206) (lf 87420906365063) (lf 87420906365063)) (node (lf 106115624304800) (lf 107761669537806) (lf 106115624304800) (lf 106115624304800)) (lf 1892515) (lf 3482023)) (node (node (lf 1269899) (lf 113262583971918) (lf 1269899) (lf 1269899)) (node (lf 13758980235) (lf 15973220462) (lf 13758980235) (lf 13758980235)) (lf 139104127590605) (lf 12886310947)) (node (node (lf 1044928033423917192) (lf 1135030264285593696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6510223433) (lf 8781713129760258621496) (lf 6510223433) (lf 6510223433)) (lf 16712130791) (lf 105563720646686))) (node (node (node (lf 13490004103) (lf 139650191573020) (lf 13490004103) (lf 13490004103)) (node (lf 16711622839) (lf 6125057697579801018376) (lf 16711622839) (lf 16711622839)) (lf 1663131) (lf 3359007)) (node (node (lf 114909770817673) (lf 9371900839435329765406) (lf 114909770817673) (lf 114909770817673)) (node (lf 117111478853765) (lf 6936777493816350752788) (lf 117111478853765) (lf 117111478853765)) (lf 15638241445) (lf 3539325)) (node (node (lf 8191210140627843104910) (lf 1144037462198173792) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912724082829) (lf 8560172045895129923620) (lf 114912724082829) (lf 114912724082829)) (lf 140203773485263) (lf 136352529563768)) (node (node (lf 130304812884109) (lf 9372062998708729348180) (lf 130304812884109) (lf 130304812884109)) (node (lf 696403) (lf 134153036005436) (lf 696403) (lf 696403)) (lf 136905641238713) (lf 139649520631934)))) (node (node (node (node (lf 1204363) (lf 1008918476381487180) (lf 1204363) (lf 1204363)) (node (lf 16308953267) (lf 1728672) (lf 16308953267) (lf 16308953267)) (node (lf 729159) (lf 130855843250256) (lf 729159) (lf 729159)) (lf 68727329366077)) (node (node (lf 11476885643) (lf 1135020364117164060) (lf 11476885643) (lf 11476885643)) (node (lf 1126004373065187482) (lf 6125057699778824273932) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 1135030266232471756) (lf 3457357)) (node (node (lf 1302679) (lf 139650191917182) (lf 1302679) (lf 1302679)) (node (lf 15503777927) (lf 1098968479770247204) (lf 15503777927) (lf 15503777927)) (lf 136904835915977) (lf 11275624476)) (node (node (lf 1315106069256880132) (lf 1144030865799495764) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100949364644900102929465414) (lf 97867943788586) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16577880243) (lf 1008918479804039244))) (node (node (node (lf 13221568645) (lf 11544100892) (lf 13221568645) (lf 13221568645)) (node (lf 3825508373) (lf 14161428530) (lf 3825508373) (lf 3825508373)) (lf 1630359) (lf 1139544861982818492)) (node (node (lf 774698310208405636) (lf 105564660285470) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106115691372703) (lf 81373390077966) (lf 106115691372703) (lf 106115691372703)) (lf 1013431976714698912) (lf 3375457)) (node (node (lf 12416458889) (lf 1144030864859971668) (lf 12416458889) (lf 12416458889)) (node (lf 114912455598217) (lf 1071961175657136190) (lf 114912455598217) (lf 114912455598217)) (lf 15906726059) (lf 918841536971112478)) (node (node (lf 101716168335525) (lf 1135019269169315916) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092566125265038) (lf 114361155321906) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 136905641205973) (lf 11543904284))) (node (node (node (lf 13355835527) (lf 123156845821980) (lf 13355835527) (lf 13355835527)) (node (lf 7010591510958326464662) (lf 15839420524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1827037) (lf 3178761)) (node (node (lf 113810124955783) (lf 927847086958428190) (lf 113810124955783) (lf 113810124955783)) (node (lf 1614019) (lf 129751902421006) (lf 1614019) (lf 1614019)) (lf 1990851) (lf 3408249)) (node (node (lf 10478164998020038606868) (lf 138551351410812) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1679437) (lf 6936777502612443775012) (lf 1679437) (lf 1679437)) (lf 1135037413930598604) (lf 112163273670732)) (node (node (lf 11611234443) (lf 1144052856703139964) (lf 11611234443) (lf 11611234443)) (node (lf 123709085573321) (lf 104466221613116) (lf 123709085573321) (lf 123709085573321)) (lf 17114783975) (lf 11544101008))) (node (node (node (lf 11342520453) (lf 116561118134300) (lf 11342520453) (lf 11342520453)) (node (lf 1116998273120780456) (lf 101164197019656) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 6510321749) (lf 3522847)) (node (node (lf 936836693155233928) (lf 109962706878536) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 125907840311429) (lf 8560136008302017871892) (lf 125907840311429) (lf 125907840311429)) (lf 16443547845) (lf 3441023)) (node (node (lf 12953329823) (lf 112163072426060) (lf 12953329823) (lf 12953329823)) (node (lf 130306155323589) (lf 8781587017975575740452) (lf 130306155323589) (lf 130306155323589)) (lf 131407344877774) (lf 109964250579016)) (node (node (lf 1062952877763674252) (lf 1098994316951322636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728659) (lf 114361960628286) (lf 1728659) (lf 1728659)) (lf 136905708339384) (lf 136351656837240))))) (node (node (node (node (node (lf 90117) (lf 113262583742542) (lf 90117) (lf 90117)) (node (lf 352271) (lf 1071979316391034894) (lf 352271) (lf 352271)) (node (lf 102762974726248130400632852) (lf 114362363281476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523833451)) (node (node (lf 13490266249) (lf 918844280247222300) (lf 13490266249) (lf 13490266249)) (node (lf 12685041835) (lf 104462731952136) (lf 12685041835) (lf 12685041835)) (lf 8389369941) (lf 3326245)) (node (node (lf 12013723795) (lf 136350985945208) (lf 12013723795) (lf 12013723795)) (node (lf 8412670170696942895236) (lf 114359142055956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577798375) (lf 13087719568)) (node (node (lf 12953329809) (lf 138551351492732) (lf 12953329809) (lf 12953329809)) (node (lf 130306960629957) (lf 9002776811174164250662) (lf 130306960629957) (lf 130306960629957)) (lf 909421) (lf 116561118781524))) (node (node (node (lf 872488965) (lf 1144030863249358932) (lf 872488965) (lf 872488965)) (node (lf 3825623061) (lf 14161313828) (lf 3825623061) (lf 3825623061)) (node (lf 974919) (lf 134155988795496) (lf 974919) (lf 974919)) (lf 14020088513050138345532)) (node (node (lf 1206980094170578948) (lf 1135043453861691420) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8389107741) (lf 91268860657676) (lf 8389107741) (lf 8389107741)) (lf 1843423) (lf 3490127)) (node (node (lf 10671546503) (lf 123158188589152) (lf 10671546503) (lf 10671546503)) (node (lf 44535120437257) (lf 11409817642) (lf 44535120437257) (lf 44535120437257)) (lf 128108474212521) (lf 113262784528412)) (node (node (lf 8412490009117514285188) (lf 918844288031883336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 131405666967755) (lf 104465013653546) (lf 131405666967755) (lf 131405666967755)) (lf 68727597867093) (lf 1144027568137027662))) (node (node (node (lf 13221666949) (lf 113260972589084) (lf 13221666949) (lf 13221666949)) (node (lf 7852236821) (lf 14161510460) (lf 7852236821) (lf 7852236821)) (lf 8120901717) (lf 14093884494345342271550)) (node (node (lf 1171471) (lf 1135001674701570078) (lf 1171471) (lf 1171471)) (node (lf 17114325151) (lf 90169483231246) (lf 17114325151) (lf 17114325151)) (lf 1925349) (lf 3514795)) (node (node (lf 101165808386184) (lf 112162401255500) (lf 101165808386184) (lf 101165808386184)) (node (lf 1044949476249747592) (lf 13959954512) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1941613) (lf 1135014319085289502)) (node (node (lf 128104447402121) (lf 1135020368680943694) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465229) (lf 103366441533496) (lf 5436465229) (lf 5436465229)) (lf 1117027414004498644) (lf 116557896908828))) (node (node (node (lf 145136138895364) (lf 109963377180700) (lf 145136138895364) (lf 145136138895364)) (node (lf 9076653868811560468630) (lf 16376291444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1827019) (lf 3293453)) (node (node (lf 88520417992845) (lf 1144019869072605214) (lf 88520417992845) (lf 88520417992845)) (node (lf 46734143692805) (lf 6567779561946705330196) (lf 46734143692805) (lf 46734143692805)) (lf 7315693637) (lf 3187075)) (node (node (lf 10551960982613777399830) (lf 1008918478260535372) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 59928551661581) (lf 8781478931584518651940) (lf 59928551661581) (lf 59928551661581)) (lf 1135037413527748780) (lf 12886392995)) (node (node (lf 130303739125925) (lf 9371900862525073948744) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556881) (lf 8781587031169715273788) (lf 123709085556881) (lf 123709085556881)) (lf 66528306077753) (lf 12886311056)))) (node (node (node (node (lf 1138821) (lf 138551351181436) (lf 1138821) (lf 1138821)) (node (lf 909351) (lf 1062965520469164052) (lf 909351) (lf 909351)) (node (lf 134705007206549) (lf 130855037943876) (lf 134705007206549) (lf 134705007206549)) (lf 2072827)) (node (node (lf 9597722763) (lf 1144024264971190300) (lf 9597722763) (lf 9597722763)) (node (lf 12819259563) (lf 129751499767816) (lf 12819259563) (lf 12819259563)) (lf 8389369885) (lf 3227973)) (node (node (lf 5704491029) (lf 109963377967176) (lf 5704491029) (lf 5704491029)) (node (lf 6912811079) (lf 134150351650836) (lf 6912811079) (lf 6912811079)) (lf 16040911047) (lf 13087801488)) (node (node (lf 1008911880453079184) (lf 1008918478931624012) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8117504253868195217548) (lf 103365233573926) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 893033) (lf 136352328081528))) (node (node (node (lf 2483134469) (lf 94568603435036) (lf 2483134469) (lf 2483134469)) (node (lf 7852236851) (lf 14966636582) (lf 7852236851) (lf 7852236851)) (node (lf 1728711) (lf 134156391448686) (lf 1728711) (lf 1728711)) (lf 139104664527037)) (node (node (lf 1207006483456303108) (lf 100066833711134) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 139101174472877) (lf 104463000387596) (lf 139101174472877) (lf 139101174472877)) (lf 1843297) (lf 3473749)) (node (node (lf 10134659209) (lf 954873083440300104) (lf 10134659209) (lf 10134659209)) (node (lf 99135754527527676485877768) (lf 1098976176351641650) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1049465172316979368) (lf 92369916772382)) (node (node (lf 100616656707719) (lf 1117002671636545608) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532717255) (lf 134151828045866) (lf 131405532717255) (lf 131405532717255)) (lf 8389566549) (lf 1144030866671910996))) (node (node (node (lf 1006706695) (lf 139649252048924) (lf 1006706695) (lf 1006706695)) (node (lf 101717107957911) (lf 14966882372) (lf 101717107957911) (lf 101717107957911)) (lf 761931) (lf 1148555360443547838)) (node (node (lf 5301854223) (lf 927841589400289310) (lf 5301854223) (lf 5301854223)) (node (lf 869299194305118368) (lf 103363622961166) (lf 869299194305118368) (lf 869299194305118368)) (lf 1925351) (lf 3375473)) (node (node (lf 10671579275) (lf 139650191949950) (lf 10671579275) (lf 10671579275)) (node (lf 5167996939) (lf 1071986464424575084) (lf 5167996939) (lf 5167996939)) (lf 139104127639757) (lf 13087801512)) (node (node (lf 128105521160329) (lf 1135023667215827028) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750395977) (lf 8781587028970692018232) (lf 53331750395977) (lf 53331750395977)) (lf 8523817079) (lf 139647641436188))) (node (node (node (lf 9731907719) (lf 123157516910620) (lf 9731907719) (lf 9731907719)) (node (lf 136902151184567) (lf 6051171642093026263048) (lf 136902151184567) (lf 136902151184567)) (lf 2056403) (lf 3473693)) (node (node (lf 114909770817679) (lf 9150512888952648220702) (lf 114909770817679) (lf 114909770817679)) (node (lf 117111747322053) (lf 90169885884436) (lf 117111747322053) (lf 117111747322053)) (lf 15906709733) (lf 3416479)) (node (node (lf 105014166282383) (lf 1117009267364134996) (lf 105014166282383) (lf 105014166282383)) (node (lf 100344827939107644646129676) (lf 9002857874867945439268) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 909391) (lf 113262785380430)) (node (node (lf 103915460010125) (lf 9150539935839179931724) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322190992) (lf 127555966140476) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 13872496543862660726840) (lf 116559776448596)))) (node (node (node (node (lf 1138823) (lf 1008916277358231624) (lf 1138823) (lf 1138823)) (node (lf 4228210727) (lf 116011631378500) (lf 4228210727) (lf 4228210727)) (node (lf 1098999269653364884) (lf 127557308317776) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2056435)) (node (node (lf 10403045515) (lf 1135019264605519900) (lf 10403045515) (lf 10403045515)) (node (lf 16845791403) (lf 6124958620587021942796) (lf 16845791403) (lf 16845791403)) (lf 14832804045) (lf 3457353)) (node (node (lf 1237015) (lf 123157517500512) (lf 1237015) (lf 1237015)) (node (lf 13490512007) (lf 846766900637040676) (lf 13490512007) (lf 13490512007)) (lf 9076870068535266164902) (lf 138551552508028)) (node (node (lf 1368227) (lf 1008922876978135124) (lf 1368227) (lf 1368227)) (node (lf 8707854109071898083468) (lf 9003083055948826001446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577896691) (lf 139650862964862))) (node (node (node (lf 9463472261) (lf 918821190502694940) (lf 9463472261) (lf 9463472261)) (node (lf 4094107685) (lf 950367285460631602) (lf 4094107685) (lf 4094107685)) (lf 2023647) (lf 1139548161054572732)) (node (node (lf 95117487743109) (lf 1008898686111711262) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953575607) (lf 129751768203276) (lf 12953575607) (lf 12953575607)) (lf 1585320401457348688) (lf 3359067)) (node (node (lf 10805747849) (lf 1144027566325088334) (lf 10805747849) (lf 10805747849)) (node (lf 128107132035271) (lf 1044938478381236284) (lf 128107132035271) (lf 128107132035271)) (lf 16040960235) (lf 105564056305694)) (node (node (lf 1035920284480454790) (lf 954875284074168396) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8781650092566125297862) (lf 9002857882564526833714) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104664576213) (lf 1135043458626453624))) (node (node (node (lf 13355786375) (lf 112161729380380) (lf 13355786375) (lf 13355786375)) (node (lf 105015642841255) (lf 15571083368) (lf 105015642841255) (lf 105015642841255)) (lf 614427) (lf 3162371)) (node (node (lf 113809185431687) (lf 1135007172259708958) (lf 113809185431687) (lf 113809185431687)) (node (lf 106115624272032) (lf 114358739402766) (lf 106115624272032) (lf 106115624272032)) (lf 1990891) (lf 3506545)) (node (node (lf 33537051025421) (lf 116561118855252) (lf 33537051025421) (lf 33537051025421)) (node (lf 13893197963) (lf 16375873652) (lf 13893197963) (lf 13893197963)) (lf 139104127590573) (lf 12886311075)) (node (node (lf 8560118005452542083208) (lf 1144037463540351072) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912858317001) (lf 129754720993336) (lf 114912858317001) (lf 114912858317001)) (lf 16712130743) (lf 954849992085504030))) (node (node (node (lf 9731907717) (lf 109964048269340) (lf 9731907717) (lf 9731907717)) (node (lf 12953526441) (lf 7231862342004387381256) (lf 12953526441) (lf 12953526441)) (lf 2056347) (lf 3408159)) (node (node (lf 720655664502898824) (lf 9298275992726942973982) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 125907571875973) (lf 9002812830075578630164) (lf 125907571875973) (lf 125907571875973)) (lf 16443613413) (lf 3359103)) (node (node (lf 8191210140627843072142) (lf 1135043457082949752) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 130305886871749) (lf 8781532974780047196196) (lf 130305886871749) (lf 130305886871749)) (lf 140203773452495) (lf 138551552819324)) (node (node (lf 846771849111306380) (lf 14966390792) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1745107) (lf 107764890763326) (lf 1745107) (lf 1745107)) (lf 136905708437736) (lf 12886392976)))) (node (node (node (node (lf 1597579) (lf 1008919575893114958) (lf 1597579) (lf 1597579)) (node (lf 16308920467) (lf 1826976) (lf 16308920467) (lf 16308920467)) (node (lf 974937) (lf 134154378182736) (lf 974937) (lf 974937)) (lf 68726792364093)) (node (node (lf 13624500363) (lf 1144027563506122780) (lf 13624500363) (lf 13624500363)) (node (lf 1126004373065121946) (lf 7231862344203410636812) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 794719) (lf 3359055)) (node (node (lf 1237127) (lf 109964049055816) (lf 1237127) (lf 1237127)) (node (lf 8486430125394151096454) (lf 11007164452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835915945) (lf 12215148572)) (node (node (lf 95119098552453) (lf 1117015865104990304) (lf 95119098552453) (lf 95119098552453)) (node (lf 100948774286038799349235726) (lf 101166478721066) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16846315699) (lf 1144026468625399884))) (node (node (node (lf 10000375941) (lf 12215189532) (lf 10000375941) (lf 10000375941)) (node (lf 7852204069) (lf 14966734898) (lf 7852204069) (lf 7852204069)) (lf 2023575) (lf 2089087)) (node (node (lf 918813498284261508) (lf 900814494077878302) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 140200686117047) (lf 855771899660582926) (lf 140200686117047) (lf 140200686117047)) (lf 123709958095008) (lf 3408225)) (node (node (lf 87970997764232) (lf 1117015864165466208) (lf 87970997764232) (lf 87970997764232)) (node (lf 128107132035209) (lf 12751994942) (lf 128107132035209) (lf 128107132035209)) (lf 16846282987) (lf 927848736225869854)) (node (node (lf 92919941079177) (lf 1144026468424073292) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092016033906830) (lf 127555295051826) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104664461525) (lf 12214992924))) (node (node (node (lf 11208417415) (lf 136350985551900) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925158) (lf 15839518828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810643) (lf 3211529)) (node (node (lf 711647915559436422) (lf 954868684722700318) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1630403) (lf 130851414065166) (lf 1630403) (lf 1630403)) (lf 1990819) (lf 3424633)) (node (node (lf 10478164998020038606860) (lf 139650863038590) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 42336231399437) (lf 8560090981101837107236) (lf 42336231399437) (lf 42336231399437)) (lf 1135037413930598572) (lf 123158389948512)) (node (node (lf 15772000427) (lf 7600977402648716738632) (lf 15772000427) (lf 15772000427)) (node (lf 114912858284177) (lf 7674728343549600366652) (lf 114912858284177) (lf 114912858284177)) (lf 17114783927) (lf 12215189648))) (node (node (node (lf 110512261111941) (lf 123158187999260) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819341491) (lf 7231970428395444469768) (lf 12819341491) (lf 12819341491)) (lf 6510321741) (lf 3178789)) (node (node (lf 936836693155217544) (lf 112161730134092) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 125908377182341) (lf 9002857866071852417044) (lf 125908377182341) (lf 125908377182341)) (lf 16443547813) (lf 3473791)) (node (node (lf 15100813471) (lf 113262584053838) (lf 15100813471) (lf 15100813471)) (node (lf 114912724033677) (lf 114360215797796) (lf 114912724033677) (lf 114912724033677)) (lf 139654017663182) (lf 112163072270412)) (node (node (lf 8707709974640019669132) (lf 14966423564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 129755123646526) (lf 1744981) (lf 1744981)) (lf 136905574121656) (lf 138550680092796))))) (node (node (node (node (node (lf 90119) (lf 116561118625876) (lf 90119) (lf 90119)) (node (lf 909355) (lf 1098994317085540366) (lf 909355) (lf 909355)) (node (lf 102762974726246480931749908) (lf 8707908145663846449220) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17114833147)) (node (node (lf 7379454313395251101828) (lf 927851479636181020) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12685041819) (lf 8781587002582412951560) (lf 12685041819) (lf 12685041819)) (lf 6241820701) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 138550009200764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8412670172895966150788) (lf 127553281785876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257863) (lf 12886081571)) (node (node (lf 15100813457) (lf 139650863120510) (lf 15100813457) (lf 15100813457)) (node (lf 121509793800333) (lf 93469628776486) (lf 121509793800333) (lf 121509793800333)) (lf 909417) (lf 116561320345684))) (node (node (node (lf 1409359877) (lf 1135043455203901560) (lf 1409359877) (lf 1409359877)) (node (lf 7852204083) (lf 14966620196) (lf 7852204083) (lf 7852204083)) (node (lf 581655) (lf 9003083094431732973676) (lf 581655) (lf 581655)) (lf 14020088509751603462204)) (node (node (lf 9887797112474035109892) (lf 1144050653250650140) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12953559213) (lf 97865930522636) (lf 12953559213) (lf 12953559213)) (lf 1827023) (lf 3375445)) (node (node (lf 12282224791) (lf 136352328122488) (lf 12282224791) (lf 12282224791)) (node (lf 57729259970569) (lf 828760198708920370) (lf 57729259970569) (lf 57729259970569)) (lf 136904835670185) (lf 123158389325852)) (node (node (lf 1026913085091496068) (lf 927851487286640712) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912858300559) (lf 114360618450986) (lf 114912858300559) (lf 114912858300559)) (lf 8389599349) (lf 1008922877850550356))) (node (node (node (lf 13221798021) (lf 123156577386524) (lf 13221798021) (lf 13221798021)) (node (lf 7852040213) (lf 14966816828) (lf 7852040213) (lf 7852040213)) (lf 6510288969) (lf 115457101795695841518534718)) (node (node (lf 2080497675) (lf 1144008873956327454) (lf 2080497675) (lf 2080497675)) (node (lf 1144019871287656606) (lf 93468018163726) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1990885) (lf 3162467)) (node (node (lf 1269787) (lf 123157517533280) (lf 1269787) (lf 1269787)) (node (lf 1044949476249731208) (lf 1062977066146562152) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7315742797) (lf 1144021518340046878)) (node (node (lf 101716168319113) (lf 1144027567935701070) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412361) (lf 104465953177656) (lf 53331750412361) (lf 53331750412361)) (lf 1135041812513980628) (lf 123154966773788))) (node (node (node (lf 1188989884648439812) (lf 112162400469020) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1515577) (lf 16376389748) (lf 1515577) (lf 1515577)) (lf 2056415) (lf 3375389)) (node (node (lf 114908697059469) (lf 9298059819944828796958) (lf 114908697059469) (lf 114908697059469)) (node (lf 97926681079912863791333380) (lf 6936714443421567451156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315693605) (lf 3219847)) (node (node (lf 10551960982613777399822) (lf 1117004869317623884) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100344827939109294114947140) (lf 101166076067876) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1957999) (lf 13087801526)) (node (node (lf 103915460059277) (lf 7822347340931912024140) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085524113) (lf 114361826410556) (lf 123709085524113) (lf 123709085524113)) (lf 13872496543863466164312) (lf 109962706681928)))) (node (node (node (node (lf 1204357) (lf 139650862809214) (lf 1204357) (lf 1204357)) (node (lf 516111) (lf 1071972719723921428) (lf 516111) (lf 516111)) (node (lf 134704470204565) (lf 134153572876356) (lf 134704470204565) (lf 134704470204565)) (lf 17114816755)) (node (node (lf 10403029131) (lf 927853678659469340) (lf 10403029131) (lf 10403029131)) (node (lf 12819194011) (lf 130851011411976) (lf 12819194011) (lf 12819194011)) (lf 15101305045) (lf 3342661)) (node (node (lf 14295408787) (lf 112162401222732) (lf 14295408787) (lf 14295408787)) (node (lf 4899528711) (lf 747687708834709540) (lf 4899528711) (lf 4899528711)) (lf 16040911015) (lf 112163273441356)) (node (node (lf 303139) (lf 1117004869988712524) (lf 303139) (lf 303139)) (node (lf 8707800064226900869260) (lf 104464745218086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 893009) (lf 136352529645688))) (node (node (node (lf 4630618117) (lf 100066161573916) (lf 4630618117) (lf 4630618117)) (node (lf 3422855189) (lf 1071979318270083114) (lf 3422855189) (lf 3422855189)) (lf 2023635) (lf 139104664395965)) (node (node (lf 95117487743115) (lf 105564391850014) (lf 95117487743115) (lf 95117487743115)) (node (lf 138551351550124) (lf 107761535320076) (lf 138551351550124) (lf 138551351550124)) (lf 12986944728738600517712) (lf 3490133)) (node (node (lf 12416376981) (lf 954875282463555660) (lf 12416376981) (lf 12416376981)) (node (lf 99135754527527676485861384) (lf 11946688562) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1117020816129196200) (lf 107213659291678)) (node (node (lf 127005875314855) (lf 1135017070146060360) (lf 127005875314855) (lf 127005875314855)) (node (lf 113813078204559) (lf 8781478939281100046386) (lf 113813078204559) (lf 113813078204559)) (lf 7852564565) (lf 1117015865977405536))) (node (node (node (lf 2617319431) (lf 12215222300) (lf 2617319431) (lf 2617319431)) (node (lf 105015777091751) (lf 1071979320820219984) (lf 105015777091751) (lf 105015777091751)) (lf 1007709) (lf 1148555359906676926)) (node (node (lf 87420906365067) (lf 954863187164561438) (lf 87420906365067) (lf 87420906365067)) (node (lf 106115624304824) (lf 104463134605326) (lf 106115624304824) (lf 106115624304824)) (lf 1990887) (lf 3408241)) (node (node (lf 1302683) (lf 109964049088584) (lf 1302683) (lf 1302683)) (node (lf 13893214411) (lf 15839002732) (lf 13893214411) (lf 13893214411)) (lf 139104127639725) (lf 123156577935456)) (node (node (lf 828755251310133384) (lf 1144030866470584404) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436448841) (lf 114361557975096) (lf 5436448841) (lf 5436448841)) (lf 16712130803) (lf 94568604368926))) (node (node (node (lf 92918464454791) (lf 136351656640540) (lf 92918464454791) (lf 92918464454791)) (node (lf 12416639145) (lf 8781289765007005958152) (lf 12416639145) (lf 12416639145)) (lf 1728667) (lf 3490077)) (node (node (lf 114908697043081) (lf 9150539910550412492830) (lf 114908697043081) (lf 114908697043081)) (node (lf 112713432342661) (lf 91269397528596) (lf 112713432342661) (lf 112713432342661)) (lf 16443580645) (lf 3441021)) (node (node (lf 8191075032088930599054) (lf 1135023665873649748) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 100344827939109294114897932) (lf 103365099356196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8523735143) (lf 116561320263764)) (node (node (lf 130304812884133) (lf 9371900864724097204300) (lf 130304812884133) (lf 130304812884133)) (node (lf 1008921229322158224) (lf 129754989428796) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 13872496542763149099064) (lf 123156846215264)))) (node (node (node (node (lf 1204359) (lf 927853683088670796) (lf 1204359) (lf 1204359)) (node (lf 7449403407) (lf 134151156957267) (lf 7449403407) (lf 7449403407)) (node (lf 1098995421161226388) (lf 8781713142954398154832) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2056427)) (node (node (lf 11476787339) (lf 1144026463994478620) (lf 11476787339) (lf 11476787339)) (node (lf 855787295240175770) (lf 8781289767206029213708) (lf 855787295240175770) (lf 855787295240175770)) (lf 16980353237) (lf 3375437)) (node (node (lf 2080563219) (lf 136351657033848) (lf 2080563219) (lf 2080563219)) (node (lf 15503843527) (lf 936838893184614436) (lf 15503843527) (lf 15503843527)) (lf 1908841) (lf 139651064135806)) (node (node (lf 1400995) (lf 1117009268035223636) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 130853024677926) (lf 1695823) (lf 1695823)) (lf 16846332147) (lf 139651064529022))) (node (node (node (lf 10000343173) (lf 954849988058529820) (lf 10000343173) (lf 10000343173)) (node (lf 4094107669) (lf 1062965522482430002) (lf 4094107669) (lf 4094107669)) (lf 1826967) (lf 1139548160517701820)) (node (node (lf 112711552868493) (lf 1116985077168799774) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953575583) (lf 130851279847436) (lf 12953575583) (lf 12953575583)) (lf 1585320401457315920) (lf 3391835)) (node (node (lf 12416458901) (lf 1008922876038611028) (lf 12416458901) (lf 12416458901)) (node (lf 128106595147913) (lf 1098981673909780540) (lf 128106595147913) (lf 128106595147913)) (lf 16846266603) (lf 107215269904414)) (node (node (lf 8486322021408760414342) (lf 1008918479602712652) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8191291231262545068174) (lf 103366038880306) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104933028069) (lf 1144052856904466556))) (node (node (node (lf 10134610055) (lf 113261241024540) (lf 10134610055) (lf 10134610055)) (node (lf 135801968418983) (lf 1099008065611399276) (lf 135801968418983) (lf 135801968418983)) (lf 1007643) (lf 3293443)) (node (node (lf 113810124972175) (lf 900825489194156062) (lf 113810124972175) (lf 113810124972175)) (node (lf 106115490054304) (lf 8781695092272004923406) (lf 106115490054304) (lf 106115490054304)) (lf 1925315) (lf 3252619)) (node (node (lf 33537050976269) (lf 123158188621920) (lf 33537050976269) (lf 33537050976269)) (node (lf 15772246155) (lf 91270471270436) (lf 15772246155) (lf 15772246155)) (lf 130307497500845) (lf 12886310979)) (node (node (lf 1044936279962468488) (lf 1135043458425127032) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 123709085573325) (lf 130854232637496) (lf 123709085573325) (lf 123709085573325)) (lf 17114783987) (lf 1008893187614048286))) (node (node (node (lf 92918464454789) (lf 112163071557660) (lf 92918464454789) (lf 92918464454789)) (node (lf 16711688377) (lf 8781388844198808289288) (lf 16711688377) (lf 16711688377)) (lf 9224371956932425629850) (lf 3473695)) (node (node (lf 7674566190327676371080) (lf 12215222440) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 125908377247941) (lf 97866467393556) (lf 125908377247941) (lf 125908377247941)) (lf 15906676933) (lf 3383707)) (node (node (lf 8191210140077751713934) (lf 1144050656337707128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713566560397) (lf 107763145932836) (lf 112713566560397) (lf 112713566560397)) (lf 1144045712696983758) (lf 139651064447102)) (node (node (lf 1062952877763674276) (lf 950340894631034892) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728707) (lf 8707800055974254477374) (lf 1728707) (lf 1728707)) (lf 136905708437688) (lf 116560447537236)))) (node (node (node (node (lf 1335443) (lf 1008922874427998292) (lf 1335443) (lf 1335443)) (node (lf 1089971177395601554) (lf 1004400584444756004) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729111) (lf 8781713156148537688168) (lf 729111) (lf 729111)) (lf 14020088513050675347548)) (node (node (lf 7453250302387237781643) (lf 1008922871206674460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1126003272882405530) (lf 8560027917512914272268) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 778319) (lf 3408207)) (node (node (lf 1499287) (lf 112163072311372) (lf 1499287) (lf 1499287)) (node (lf 1646665) (lf 801732003874881574) (lf 1646665) (lf 1646665)) (lf 128108608430249) (lf 13087719452)) (node (node (lf 125905692598437) (lf 1135030263614505056) (lf 125905692598437) (lf 125905692598437)) (node (lf 100949364644900102929465358) (lf 8560136020396645777450) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9224480056519836713138) (lf 1008919579315667022))) (node (node (node (lf 11074117765) (lf 12886278172) (lf 11074117765) (lf 11074117765)) (node (lf 7852204053) (lf 14161477688) (lf 7852204053) (lf 7852204053)) (lf 1108007568218308758) (lf 14093884496544902529118)) (node (node (lf 7527046280383705464964) (lf 918828892587393054) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 140200686117023) (lf 1071944681774759950) (lf 140200686117023) (lf 140200686117023)) (lf 123709957996704) (lf 3440993)) (node (node (lf 101165808402580) (lf 1135043456814514296) (lf 101165808402580) (lf 101165808402580)) (node (lf 1044949476249747652) (lf 1062957274937262148) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16040943819) (lf 954870333990141982)) (node (node (lf 128104447402149) (lf 954876383585796174) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712209) (lf 130853829984306) (lf 1712209) (lf 1712209)) (lf 9298276040563618513108) (lf 12886081564))) (node (node (node (lf 13356032135) (lf 138550008840220) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925142) (lf 15973638254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810635) (lf 3293449)) (node (node (lf 7600770206283894702214) (lf 1008911880251244574) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1663171) (lf 134149948997646) (lf 1663171) (lf 1663171)) (lf 8929278100447367282850) (lf 3449251)) (node (node (lf 85837127663780156267462668) (lf 918844286689706056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 59928820162629) (lf 8781451909986754379812) (lf 59928820162629) (lf 59928820162629)) (lf 1067481769849749676) (lf 138551552737404)) (node (node (lf 1053936882281627786) (lf 7822338331533634011208) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123709085573265) (lf 8560172059089269456956) (lf 123709085573265) (lf 123709085573265)) (lf 16577781943) (lf 12886278288))) (node (node (node (lf 11342585993) (lf 136352327729180) (lf 11342585993) (lf 11342585993)) (node (lf 12819341483) (lf 7674692286165279014920) (lf 12819341483) (lf 12819341483)) (lf 8389402717) (lf 3195173)) (node (node (lf 10134659219) (lf 113261241761870) (lf 10134659219) (lf 10134659219)) (node (lf 8412670172896167502018) (lf 103364025614356) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15369543845) (lf 3506559)) (node (node (lf 106113677910161) (lf 116561118937172) (lf 106113677910161) (lf 106113677910161)) (node (lf 130306960662733) (lf 127554355527716) (lf 130306960662733) (lf 130306960662733)) (lf 139654017630414) (lf 112163273834572)) (node (node (lf 1062952877763625100) (lf 950340894765252622) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 9003083069142965534782) (lf 64327135043605) (lf 64327135043605)) (lf 2056315) (lf 139650191720574))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123158188392544) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 516135) (lf 116009215361044) (lf 516135) (lf 516135)) (node (lf 134705007206597) (lf 8781713136357328388164) (lf 134705007206597) (lf 134705007206597)) (lf 16980599027)) (node (node (lf 1006739467) (lf 1008916274136809500) (lf 1006739467) (lf 1006739467)) (node (lf 16845873331) (lf 114358336749576) (lf 16845873331) (lf 16845873331)) (lf 8389369933) (lf 3350935)) (node (node (lf 1220629) (lf 139649520828542) (lf 1220629) (lf 1220629)) (node (lf 1630279) (lf 129752305074196) (lf 1630279) (lf 1630279)) (lf 15638257831) (lf 12886237328)) (node (node (lf 15101075617) (lf 1117002670965456968) (lf 15101075617) (lf 15101075617)) (node (lf 130305886822541) (lf 97867675353126) (lf 130305886822541) (lf 130305886822541)) (lf 909393) (lf 123158188548192))) (node (node (node (lf 2483101701) (lf 1144050654458658936) (lf 2483101701) (lf 2483101701)) (node (lf 4094058533) (lf 1004396186532397094) (lf 4094058533) (lf 4094058533)) (node (lf 974871) (lf 130857722298476) (lf 974871) (lf 974871)) (lf 139105067245805)) (node (node (lf 1207006482449645572) (lf 1144052852273938460) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16980123837) (lf 8560136003903971360780) (lf 16980123837) (lf 16980123837)) (lf 2089183) (lf 3391829)) (node (node (lf 12282159239) (lf 138551351378044) (lf 12282159239) (lf 12282159239)) (node (lf 57729796874249) (lf 846774597218435122) (lf 57729796874249) (lf 57729796874249)) (lf 1117020816129425608) (lf 138551552344092)) (node (node (lf 1026915284114751620) (lf 954873085050912840) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 131405666967751) (lf 9003083058147849257002) (lf 131405666967751) (lf 131405666967751)) (lf 66528306045013) (lf 1117009268907638868))) (node (node (node (lf 7231862348606289805445) (lf 136350717116444) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015777091763) (lf 1098994320709419076) (lf 105015777091763) (lf 105015777091763)) (lf 8120967257) (lf 140204310388927)) (node (node (lf 43432789794827) (lf 105565331374110) (lf 43432789794827) (lf 43432789794827)) (node (lf 106115691421881) (lf 97866064740366) (lf 106115691421881) (lf 106115691421881)) (lf 1876163) (lf 3309923)) (node (node (lf 2080612379) (lf 136351657066616) (lf 2080612379) (lf 2080612379)) (node (lf 1663051) (lf 1071984265401319528) (lf 1663051) (lf 1663051)) (lf 8389501005) (lf 12215189667)) (node (node (lf 128105521160357) (lf 1008922877649223764) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436465225) (lf 107764488110136) (lf 5436465225) (lf 5436465225)) (lf 1135043461982748884) (lf 136349106503708))) (node (node (node (lf 145140366778374) (lf 113261912113180) (lf 145140366778374) (lf 145140366778374)) (node (lf 106115288719529) (lf 7231754255613330292744) (lf 106115288719529) (lf 106115288719529)) (lf 1826971) (lf 3391773)) (node (node (lf 88520417992841) (lf 7822338308443889827870) (lf 88520417992841) (lf 88520417992841)) (node (lf 97926681115941660810297348) (lf 8560027921910960783380) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852564549) (lf 3375485)) (node (node (lf 10551960982613777367054) (lf 1135019267827138636) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 100344237589254090412032012) (lf 8560136017098110894116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8523735119) (lf 109964250497096)) (node (node (lf 130304812884139) (lf 8265069198701746569292) (lf 130304812884139) (lf 130304812884139)) (node (lf 1008921229322191048) (lf 8707908141265799938108) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 13872496543863466164280) (lf 112161729937484)))) (node (node (node (node (lf 1335429) (lf 918844284810657864) (lf 1335429) (lf 1335429)) (node (lf 909375) (lf 14966489108) (lf 909375) (lf 909375)) (node (lf 1098999269653364932) (lf 8707908152260916215888) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17114816747)) (node (node (lf 11476770955) (lf 954875276826345500) (lf 11476770955) (lf 11476770955)) (node (lf 16845889707) (lf 134149546344456) (lf 16845889707) (lf 16845889707)) (lf 15101305037) (lf 3408201)) (node (node (lf 14295408773) (lf 113261912850510) (lf 14295408773) (lf 14295408773)) (node (lf 13893181639) (lf 801730904363253796) (lf 13893181639) (lf 13893181639)) (lf 16577781927) (lf 123158389719136)) (node (node (lf 319523) (lf 1008919578443251790) (lf 319523) (lf 319523)) (node (lf 8707854109071898132620) (lf 114360350015526) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 860241) (lf 138551351337084))) (node (node (node (lf 2483200005) (lf 105563719712796) (lf 2483200005) (lf 2483200005)) (node (lf 7852154917) (lf 14161362986) (lf 7852154917) (lf 7852154917)) (lf 1728663) (lf 1139548161054703836)) (node (node (lf 112709673787531) (lf 918826693564137502) (lf 112709673787531) (lf 112709673787531)) (node (lf 1564735) (lf 8781587004781436207116) (lf 1564735) (lf 1564735)) (lf 12986944728738600517712) (lf 3539285)) (node (node (lf 12416458903) (lf 1117004869049188428) (lf 12416458903) (lf 12416458903)) (node (lf 114912455614661) (lf 936849888300892216) (lf 114912455614661) (lf 114912455614661)) (lf 1117020815994978472) (lf 100066498166814)) (node (node (lf 819747502366670982) (lf 1144024269400817736) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 131405532717199) (lf 101167015591986) (lf 131405532717199) (lf 131405532717199)) (lf 139104933028083) (lf 1135030264486920288))) (node (node (node (lf 9597689991) (lf 12886310940) (lf 9597689991) (lf 9597689991)) (node (lf 101717107859607) (lf 14966980688) (lf 101717107859607) (lf 101717107859607)) (lf 1007699) (lf 1148553160883421374)) (node (node (lf 113809185431691) (lf 1008906382693105694) (lf 113809185431691) (lf 113809185431691)) (node (lf 869299194305118368) (lf 8781532962685419290638) (lf 869299194305118368) (lf 869299194305118368)) (lf 1892547) (lf 3457393)) (node (node (lf 1269907) (lf 112163072344140) (lf 1269907) (lf 1269907)) (node (lf 15772262603) (lf 1099009161700474990) (lf 15772262603) (lf 15772262603)) (lf 130307900154029) (lf 136350717468792)) (node (node (lf 1044936279962468516) (lf 1117015865776078944) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6510223437) (lf 127555697705016) (lf 6510223437) (lf 6510223437)) (lf 17114800375) (lf 100066162507806))) (node (node (node (lf 11342520455) (lf 138550679928860) (lf 11342520455) (lf 11342520455)) (node (lf 136901614297257) (lf 78074452492296) (lf 136901614297257) (lf 136901614297257)) (lf 2056395) (lf 3522845)) (node (node (lf 114909770817677) (lf 9298113863140357341214) (lf 114909770817677) (lf 114909770817677)) (node (lf 125908377215173) (lf 93468420816916) (lf 125908377215173) (lf 125908377215173)) (lf 15638241477) (lf 3506557)) (node (node (lf 8191210140627843104918) (lf 1135030262943416416) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 130306155323595) (lf 104464611000356) (lf 130306155323595) (lf 130306155323595)) (lf 8523735119) (lf 123158390030432)) (node (node (lf 130303739076749) (lf 9371900865823608832078) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229187940496) (lf 130854501072956) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 136905775554793) (lf 138550009004156)))) (node (node (node (node (lf 1597575) (lf 954875280852942924) (lf 1597575) (lf 1597575)) (node (lf 12282388627) (lf 134154579869812) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 129756331606096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2072701)) (node (node (lf 13624270987) (lf 1117005965339246620) (lf 13624270987) (lf 13624270987)) (node (lf 1126004373065187498) (lf 10738565132) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 16980353229) (lf 3391821)) (node (node (lf 1237139) (lf 138550680289404) (lf 1237139) (lf 1237139)) (node (lf 13893165191) (lf 1071946882005975076) (lf 13893165191) (lf 13893165191)) (lf 8121032777) (lf 107212987154460)) (node (node (lf 1466531) (lf 1135023666544738388) (lf 1466531) (lf 1466531)) (node (lf 61028331806735) (lf 134151559610406) (lf 61028331806735) (lf 61028331806735)) (lf 16443662515) (lf 1144024269602144328))) (node (node (node (lf 11074084997) (lf 1008893184392282140) (lf 11074084997) (lf 11074084997)) (node (lf 7852236857) (lf 1099000916571226162) (lf 7852236857) (lf 7852236857)) (lf 2023623) (lf 9335178535360133824700)) (node (node (lf 112711552835717) (lf 100067102146590) (lf 112711552835717) (lf 112711552835717)) (node (lf 17114341567) (lf 134149814779916) (lf 17114341567) (lf 17114341567)) (lf 123709958095056) (lf 3318163)) (node (node (lf 12416360585) (lf 1117009267095699540) (lf 12416360585) (lf 12416360585)) (node (lf 128107132035269) (lf 12617777212) (lf 128107132035269) (lf 128107132035269)) (lf 15906726091) (lf 900827138461597726)) (node (node (lf 1035927981061849222) (lf 1117004870659801164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092566125297806) (lf 104465550524466) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104933028053) (lf 11275468828))) (node (node (node (lf 11208351879) (lf 116559775957020) (lf 11208351879) (lf 11208351879)) (node (lf 105015642742935) (lf 15838576723) (lf 105015642742935) (lf 105015642742935)) (lf 104576584825608356753915930) (lf 3514795)) (node (node (lf 113810124955787) (lf 918839887703670814) (lf 113810124955787) (lf 113810124955787)) (node (lf 565315) (lf 127552879132686) (lf 565315) (lf 565315)) (lf 1925283) (lf 3375481)) (node (node (lf 10478164980977407000588) (lf 136352328155256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8634004080183119200394) (lf 93469494558756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104127393965) (lf 13087801516)) (node (node (lf 1044936279962452104) (lf 1144050657679884408) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912858316945) (lf 134152767569976) (lf 114912858316945) (lf 114912858316945)) (lf 16577880247) (lf 1116979578671136798))) (node (node (node (lf 110510650499205) (lf 113262583201820) (lf 110510650499205) (lf 110510650499205)) (node (lf 16711622825) (lf 90169080578056) (lf 16711622825) (lf 16711622825)) (lf 1810525) (lf 3490079)) (node (node (lf 936828446616682632) (lf 12886311080) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 117111747289221) (lf 101165002326036) (lf 117111747289221) (lf 117111747289221)) (lf 15906676901) (lf 3408255)) (node (node (lf 10805829777) (lf 109964049170504) (lf 10805829777) (lf 10805829777)) (node (lf 121510062301381) (lf 8560226089090658467876) (lf 121510062301381) (lf 121510062301381)) (lf 139654017663206) (lf 109964049014856)) (node (node (lf 1062944631225090188) (lf 950357387305697292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1990867) (lf 8781587032269226901566) (lf 1990867) (lf 1990867)) (lf 1121531563521933496) (lf 123157517303904)))) (node (node (node (node (lf 1597587) (lf 1117009265485086804) (lf 1597587) (lf 1597587)) (node (lf 4094107699) (lf 950360687451242532) (lf 4094107699) (lf 4094107699)) (node (lf 974931) (lf 129757942218856) (lf 974931) (lf 974931)) (lf 14020088513050675347516)) (node (node (lf 1155085) (lf 1135030259721961500) (lf 1155085) (lf 1155085)) (node (lf 1126004372394033306) (lf 8781388846397831544844) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 1040479) (lf 3440975)) (node (node (lf 10671546515) (lf 113262583939150) (lf 10671546515) (lf 10671546515)) (node (lf 40136939708425) (lf 828753601639153702) (lf 40136939708425) (lf 40136939708425)) (lf 136904835899593) (lf 12886237212)) (node (node (lf 774711505958748292) (lf 1144037462869262432) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 100949364644900102929432590) (lf 103365502009386) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2007157) (lf 1117005970372755534))) (node (node (node (lf 13221601413) (lf 109962437656604) (lf 13221601413) (lf 13221601413)) (node (lf 4093943829) (lf 14966784056) (lf 4093943829) (lf 4093943829)) (lf 6510288981) (lf 14093884496544902398014)) (node (node (lf 918828891648401546) (lf 954857689606422558) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819292319) (lf 10738581518) (lf 12819292319) (lf 12819292319)) (lf 106994141370981130044981282) (lf 3473761)) (node (node (lf 101165137297544) (lf 1144052855092527228) (lf 101165137297544) (lf 101165137297544)) (node (lf 936859236700815496) (lf 13154648132) (lf 936859236700815496) (lf 936859236700815496)) (lf 16040943787) (lf 1008913529518686238)) (node (node (lf 101716168335497) (lf 1008919579114340430) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523156041) (lf 134152364916786) (lf 44535523156041) (lf 44535523156041)) (lf 1135043461982863588) (lf 109960827043868))) (node (node (node (lf 7305658333200028598407) (lf 139649520484380) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076626847213796245654) (lf 15973736558) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2056413) (lf 3195149)) (node (node (lf 927820697673220230) (lf 1116998271308333086) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1613893) (lf 828750302298963988) (lf 1613893) (lf 1613893)) (lf 7315726437) (lf 3473785)) (node (node (lf 1302559) (lf 1135017068803883080) (lf 1302559) (lf 1302559)) (node (lf 44535388872717) (lf 9002812838871671652388) (lf 44535388872717) (lf 44535388872717)) (lf 1135037413930401964) (lf 139649520787582)) (node (node (lf 103915460059301) (lf 8265060189303468556360) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085556937) (lf 107764756545596) (lf 123709085556937) (lf 123709085556937)) (lf 9372063017957968363702) (lf 123156577779808))) (node (node (node (lf 13490069641) (lf 138551351017500) (lf 13490069641) (lf 13490069641)) (node (lf 12819341467) (lf 8560136001704948105224) (lf 12819341467) (lf 12819341467)) (lf 6510321693) (lf 3227941)) (node (node (lf 10403094675) (lf 116559776645204) (lf 10403094675) (lf 10403094675)) (node (lf 7822338331541218279556) (lf 104463537258516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1892455) (lf 3539327)) (node (node (lf 123705863954577) (lf 123158188703840) (lf 123705863954577) (lf 123705863954577)) (node (lf 121510062301325) (lf 130852890460196) (lf 121510062301325) (lf 121510062301325)) (lf 1144045712696983758) (lf 113262583898190)) (node (node (lf 352295) (lf 1004396184921784334) (lf 352295) (lf 352295)) (node (lf 102762974726248130400632900) (lf 130854635290686) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523849851) (lf 109964048859208))))))
set_option maxRecDepth 524288 in
private def p23984 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17542ec84dc9a67167c2f44d318df61a8636886a09a5f18143254d2d856e0a9c1684d2b888e11fc2584d298a8e145c60f4d2789520b0c61c4d258892145c2f54cfd893e0ac467e44ad888a0f442564d2387ee11d2690cc2f0041347e211832a99df0a9c6774d1d8546056268dc4a9056a30e2209c495082532ce1f98cb28cf31a2433c4d19891e0f8c25c4ce7857e30e21cbcce7072e17d42e988f49a2f09045b04d158ba2173426e4cef8c1618ca338ccef0ce1344e1d485788c1f183c30684dc9a230fdc306859c882b0fcc20a4d0f894e184416186509a1b0fcc24984129a170fcc2094d0985d6103a683c3d7069a0e2a682c5470c49340e1f9840e8d831b0c3604d01892218ca67fc50109d614aa673c27111e90e5e1cb8ce7120d33861f88ce091ff127c47f4cef8dea1ae2674c4a9057204940b748ff89621ae437a86710de633a247ec4a319fd1a9e37786738d8619b40ac414b829603340b6439791ee20e433988a9072e23fc2cf8cef11fa24042518cd10d4e0a8c48248fd872e23fc08588fc99eb1ae4679c6f50de523f61cb88fd11fd33be1cb88ff0b3e061c47c890091fb12141f8859f19dd19ce3398cf3072e23fc2cf88fc942305342548c390532047c092821c91fb20e447cc10b19e919ce33984a91872049447a4673857e23d21cbcd010b6e241447e890108fa17fc47c859f10720a8c31086e90dd619cc35d86f714220e5a680c7d911ed23f647b88fb8946061c67f48f991f223ec47f85b7055a1f660c187d891f3286c47d88ff0b6e2414150859f10720ab42458ce5120e17fc67f89010c421ba437586730d761bdc1cbc49f096612c41de841d0836111431f863d11f20abc2b28cc71152051c0b080c3072e0ee447e4cff891a12ea67ec5690c8133ee2518cd099f3313c3104cf78dd61ba266fc6ed0d52100a47dc2a10b3e23dc67b8cf912021a9c45481810976118408c82b502dd1a9e41c86a7090a0fc40a38cdf0806110447c8187097a0f943ec46a7890a0fc40838275030e12ec09e8143097a123c21d8061077a23ec2fc8515067623e422082e107fe0cb4347c6a70dd61a3a67cc839090a0fc42cf843f19f2042c2014cf9887e339c4838839090a1a9c37586bb093e12c267bc839090a0fc4150859f0952128c4548901028e10fc67b8ce08d531b743544cf7821620e267ac48519e133ce0bd890099e30fc4677c43f0806315c6184ced893e17fc665863f19d71ba437586f699d3058c213863e99cf18442e784a70c960b0447a4ce58c22173c671c4a7056e192a670c40319bf1aa436e866902b13376280864899b718842588c4f989e1ba266cc11d0279335e2d785b509b919de361867699ab174c2fa4cd38dd6199a668c4910975333e21d85f48dc31b0436186e0999b129c2e7864a999717fc3104cc98ce21bd43324cc7823230e21aac35508e9158e2518562833300c40cc4cc589260bac20845118a22143c21e4cad8a7e15da64fc6110bb6192a64ec1930a22327a128c193193a094421e8511195932760c981b104f2174464e4cc389f210342e34cc189d614a265fc4ed0a5132662838c98818314342bb40bf817e002c06043938a1a14fc1c981b6997b10ec09f4cbb89f216fa65cc53303f532de02a843c996b14042bb4cb3891a104a658c5d3195f14942fb4cad80ba06ca655c09503b932a600480da8d0b065c2cb821c8cf71a1433d4ca786220d0a1c2c38508e9329618980209947021c0514ca1808610340884c9f80ba06d264ec511087914f6021853c993705440a780209933015c0db465f8dca197a64bc4d30aed194e32980068dab015c0ee84cb036d1b2636a86c8860b0b641c383048c730e0c1b984748c6318c422f8638992b0b641824c9380ba10f2648c5010a55323e2808528991b015c0d94c8b802a0442342c6e30d0932260c8804509fa0692643c2db00b20ec4285831a990b1564641c5350a6e11d2640c5330aed31fe2cb85be98fb14e40ee4c7b85b2011427e830098f30b6402284fd06050e4e00981dc871b0e4c22e838c8cc71adc3314c778cc21b543454c758322011427e81a28cff1b5433f4c738a7e07722b1c48d0971157e2af84c30ac531c637a867098df13bc2934af989ea18ba408c811079a2be2408caf907862042412c81f0b5620925b3c3cd0a2e303a57cc815078e203a573caf915ce090c5b34af98482091457c4c6d83aa0734278852698d7026c23a4c69812e11d2349c6d10d2514be25183e5097114b629784c10a59319e2518c6587e610f2631c4a309750ee625283b886630cc421e4c618a7e15e262fc29d18bb185430984dc98b7052c0104c5986220c4c0db453d85b2103427c83048a7714f429d847498af1aec62ac6eb0d4d314e23f8157095e31463338c4f8dd61aea626c54713391a8e0c8819303a5195e32b86a298971294187834d07a60ed21dcc30f07713126308864c988f128c1ef848f096d31163058636916b09d42bec273116915ee2be84cb0af5310e138814088e718fc14bc6770d861bf214ac29708e60a52620c11f029205d261fc4ed0a4d30f62a5855109b930ee2a6855309b930e60a6816e986f10dc0418340986b04ec09e8c3380fa09e2618c49b087e11e42584c2f811a024423a4a9b82020872539c18d0331299e539802b004e299a539ca9b004629ca616c03b0175) (q (ReplayFast.packedGroup 6 0x376e1cf8d310c8137662008c551baf1aec12546578732164432b86d29bab047c0104dd38b9617fc31f4dd1829a05b26e7cce10c41369e2928da70681373627c83009a7f34fc1ff4dcb869a0eca2e3c56b073d17062e384c50b81372623c85a31b8f092c62b84029b8b047c08244af8a1a06da003c007095d364620a832f1b21370e33b86fd1b8315a43214dbf8bb6192a6dec4ef060136ee35d8c5519b536ce6d985e49b73123425b4db78a8e16426d6c6971b5a36c416f859f082d36d602284fd034d36ce21183289b63145c2f64daf8d7a0b926d6c6890d2e145c19484230bd536ae30286489b530d241cc4da7886e17da6d2c5250bf5341623f859f0b6e25641518d049b4710dc2fc4da180860c026cfc5690c7934ae1a683b499e3150c1c74c5386de11d237ac48f096d1bae2b383988dcb33cc67e46e38bfe33f236ec1071a191b6e01a80390821014e029843c8dab0bd468146d1861e0cfa363c10708291b1602084148243048401046c38786151c35bc36507321a6c34a46b58936314a359c47919e1066627481988d63126c69544b5832a1b521c9c19507250596250816485cb126c25a42d785ae0b92173c2d705cd0ba616b82e8873712741cd440387e2100a1ffc3f107fd10161f884048967126c259463f893e18fa0b4c4a102d10586250816082cf12840b34641893e190231ec49f0c79191624f8644874312741d0439f893a0e7a1ccc49d07310e7624e839c8cdb1b0c336467d8dca19f234cc6d10d3106a636e81a88d2f1b7436d44298dd610a2346c6eb0d2d115e37a84568d0f1a1c346465d8d6e197225fc6e3097d194e3718652897f1b1425f44af8d8e12fa22bc6b308ad10a635a845683531ac4214418f831e06a2256c49b0959058e25081628497126c25741038b2e040c125821c998b124c6624d9d823205ba321c49f0c85103e24a840e99bb129c66e4d19894634626cdc27119b1331e2548cc699a3129c6684c9983263262655c195195532c61378cb0991b064c6464c59832631626ccc50d18c131262538c48834f06440d341a58322069217ec2d905f90c0e16c83028b3b0fdc2ce410587f204120d0c1910341068e0c881a2833f06440cf41b5832606d20dbc193036d12e625184b8896f128c25b41b3832606ca0d8c193036106be0c981ae882f0fcc20b441187e610421abc2dd06ad0bfe16c82fe86030b6418043b5894a0ed225ec4a309790c6e16d831a83bb06540ee43b7894a0eda1d9c4a507650eee25283ba8ca3129c3284649894e1922326c4a70c9908760cb821c9537065c54d4c43823a310a0b9c4a902e505b6254816c987312a461c416f895205ba0b8c4a902e1192e253864a8c9f129c32748f7857e23da666c6051999347615d8d1c9a2317546884c41895231026cbc117027505d625481749b2b0c4421e4d93879e151c60b4d919b1e25441a1834107c20b7c6c5894e9b1f0c3c1ed83429b1b157c2a38b4c9b17151c1a483649b130d341c74d878296008269bcd370bd1103e1f985bb081d33762ec8cdc9b0b1294187843c9b0704f40a0810d1a79052e254814a866b0cd421e4d81857e049412e4d7f830a1f8a66fc5ab19bd35e6251848f07be12e2364c3f11af2100a345c6c90d1535f61f885ab0805350e2d58d4299bf0fc424582a319bd35ee35686ee9af316ac4ac4d77823a04fa66fc6210216337a066c0cd01a200826bac345067e13b428285289a87122c1518d429ae7046469344b1893612c26b8c48f07aa0e226b7c17b19cd35b6251817b198d1a462e585ff09160a8c2d2825b0c411826304860709b91a2636e86908cdf1a2433748ff823205dc03f813a8de71bd424f86f30c7d11ce47f841d083611ca6b5c5d304e217e2200c3f1080135a62998d349acf0c241954d65830a14ba6b1c5f90a0a10f26b0c5cf0be9357e08581589a8b125c24a894f05c2254a32ac4a71a8a2512003c0070d6e1952639c19518e5104e1f984129abb041c0ac495b8b96256c2538d451281356e6ab81409ab3172421e8d57823a25026a9c1430276047413c4d51887204ea356c6c30d591a6e37a869a98fb065463e4d4b892212ee251817b0975342667986ca99c3115422681588dd30fcc3744cdb87e2110c08585a9090a100a662c3f31a11327e1f98cc48d9f1b44367440f85de103a374c5b70825096e2f4825b0dd111ce24f8472920f34fc2f449058576129c64f49038bfe1f6247bc4a9024a05340ba47d98546169466d439791ee1f641cb48f5869a11d2454c4a71a8920e60868020872f0e5c41c4667821612142d48ce0872f199c47b88f5072e240c67388a9028e352c482848b1aa20a842d28d531aaa241c2ff86210dde1b0c3368159020e33626aac2b30946327a6a9c8f704d223d212dc6eb0db1096612c843b04b5354647a8d4911ed34be33686c30ddd347e68f85e488e711cc0b14d1d8bb62402333c667107124062538d2e8ccf24041cb8903088e126c23f84b10d761bac3338d4b1a3a24126a7c45f08c20a6268ec8f519ce22a40a388f7023a09a409e81071a3935361f885a30805352e47b82a711ea35261598d4784d20b3a6a2c2c1193d339e08e84a919cd350e0858ce09a8301fc0a04d3f98aa1b6269ec07300d6008269dc5a90bd133b62e58cec99b7126c223847d19b534e61f882e107fd34de67986d69a6b) (ReplayFast.packedGroup 6 0x1aec68182f50fc60e5c0418d5b1c860e5a3f1c94f079e0b7c3468cd308fe1f8c0bb88b91ab20a8430586370a8613d41b283010aba0d1c1a4853312a20f6c3abc30f07650bd6012831f092a340c16f8a57109e255423f875312ae111c25886bd0d120e5c08783f3198a0bd44a681a707a2145c721832d0652018418383091282254408e84a5087a177429381d68ea725540128a57109e11fc18f8397021e041c24a87530eae09dc2db8d0317a6253425686bb19a6355c1808e2109ea17dc21d860b0c6e0a846ac88b90fc605dc6bbc14b1b05355e012831f092a16dc681839704ee1d4c3ab82f50bea17342e88c3d1a0b18243174bd3804a0c7c52b839704ee043c20785250106069c0eb4a57804a0c7c24a89550dd21044685895705be167c2238a57129a0f4428b8d7d1b5d2c1e037811b0275295e1cb80831282126e1368d76863f00944aa895908fa0c7c083810f109e0ab41cb82a314ae255c13b849b129a12b435d8cd319ee2c1c2cf8dce960f2f0c2fd8bf10a4208ec0d38b6c94af0a8c23e84470b4a12c435d854599a633dc6e7449b84ee14946d285f9081a30da18fc95512b211f4012849b072e2f4c4ab844709621aec35e86bf0d1a1a5c34486cf160e25341e885171c8634144a7855f0a8e295c60b8a5b0b220f9c1f7856500fa050c0508a8b0a8a03ac18f8e2b077534162498d0d0822167c16f8db2960f213c4aa895908fa2f4c4ab844709621aec67b868d072e009464f8083129e157c1e78547160e305c682859f0c4a18740aa845106d1341620a83371b221f8a5e9c84f072e25544ac847d004a355c13b894d095a1aec67b8da7129e157c2a38d0518522c1c11e8bd29b4f213c4ac84931a1a10442dc82f7055a069c1518afd178608e45b64d7d8d2e1a246d94d59828e05626abc39704ee25544ac847d004a327c6d2894f079e341437786c109653516037811b1c8d347e1a484569a0f10ec09d4cf1887604f23aac471071d1d4627c83028d930c246d4465988f210fc1e582e11bb1194e06980208b4f015c0db4545814204fc089842f1ab206a2185c43f1a8500966d3894d12aa254c21f83d10616255c2d3895512a6369c4a6830b12ae151423c84ad0d7a1a2434b8517004a0f4421f814300c20cb419584230bca0ff457045a7820e377a2a2c479095a1af434b843f04ca16a46d844bf8ce2092a1a5c07d02850c2e2a2802512aa369c4a684bf0fc6041c1a58953087e11e425686bb18aa1004170894f0806167c6a28cd3109e0e5c13b830a8b4318142a5c5cf0c91151601289551b4e25341e8895308f210fc4ac84ad0d7a1a5c2a289570a2e168c6e48d1f0bda041c0308265028515164aa8da7129a00944ac895308f212b435d8c55087e12fc0838d7c897f366c4a0434b91720e5c186c119021309dc063c07d028100964aa8da7129a254c4278025020e04244ab8e4d0fc610fc1e8847904961aec62a84011a8a0b844a782df02ee22e40a380c70d6a254404f8d068213254c6d3894d12aa10fc1e8847904961aec62a8025020e1004170894f0806167c09a884f072e334c0848d45061622e40bb87e286171d4c3ab814702b2250415085d30c1618dc2fb854b0aa2146c26e82e384321672084c95312aa11e46d3894d07a210fc12586bb18aa009408386c8804b0e5c727895512a6369c4a6884f072e392c1e8843f08f2092c35e86890d76315434687550ea2355c4ab8e43004a253c17180a1887204fa012c51705c20cb420083ff0652009408485a70b420c3418580630cb2194c25f80a1069615141b442e38a2e1f8c0bb88b907a210fc23c824b0d7e1b3c1ac8497018e25441eb834d07660ed42b280e319e21642063c517028e0f4421f847904961af434486b90d361d543a8830906520cac2e382e30096031c03186590cb6194c32f8109014e1ad2725c3971c96393e03e87e29c97392c726c95512b2369c4a683d112a610fc23c824b0d7a1a5c4ab85170b46256e4ad85e49c970e5c6abcd571c8d392629084dc9a3f1a2434b8d1e9c8f09dc09f45c78612171a722c4fd1929390e13689409c8310ec0a04e3f8d421afa71ec119028137be212839a9b4f25544a98479087e213c1cb8da712ae36ec2584da7810611e421f82770a4a12c435d8c551bde041c20184010b3e0b7c6d34e3b886a10e46ac83410a2a179271cc30f07d538de157864a9c6b33cc34d85ff0ace18f4211839e9bdf37bc09f4e3385be167c6814e31891e318a717c5010af1241e48384029c5b0e64698863c9c570d1c1b24e29887605ba713c36908a218726f7c43908760d046f785f69c4b11bc1c84e238d3219aa710c5250a420c0270fc3791c3b182c3174e118bfe172c7084e1b8586385a70cc5ff19bd385e308864a9c2b1a8433a4e138bfe18f2708c5670c79383e24884b69c1b336c2d489069c1730f41a783889c130e64703c4510c7901ee03d8e0585e20cfa701c5ff1c03172c31e4293852611d26ffc61108e937f634783fe9bf7172c31f4df98ade190a6fbc53b075e0d5a6fac30f076937be2cf8dee9be70d441c54df180720bfa68fc5a30a2e347a6f7c2df07fd049e1a784748243049c0904ded8cee059a6f5c14d02e9315e62b83fe9bd311fc25881471bcf1ae463881609bcb33240b04de385c210041b28de18d321aaa6efc4790b52371a6eec3a308e9))) (q (ReplayFast.packedGroup 6 0xf444ed4ed58a661562769c3b3077603a41f74ed195c22c6c11c8b309d9f2c0c5bd823917993b2e24a85b71a050db6220836c9d9313ac27985f29d8711141e2824a9cdf03fc04980209b23111474f4d7d888a0b926b4c4490a2e35f25a5c3c90ace2d1c31e841b0846092c71f8398968f1bec37e86a10d820e6420c824a961f01cc087813a920314842fb455d8a7213dc0f1855c8c9b2d2c2c58b46834724042ea8ccd054e19343188b0f0346131c3028635092a170a326c2a71d9a2c3c0d182d9120210dc66686050c9a17646608d91092e1354153801700360b74248843b08c23b2c2bc82d1059a060c09c8d689b232c3c0d182d9054e33346c88ec9082135a606d834107de0ed26a7c6cf0d7d347624a8497192932a618e8526961f065415381970529154627a84f90c61068e30282a71d9e130c666864d120217542ec82cd1ad209cc58781a30aa218cc3188c3b1a39154630282a70aa2130c16682d11202176421b843b0c9a333427984f90c6a39bc761845d08c23b2c09c83410af20fbc1da8d1d03ea07f40478ca90175347615389010baa181468e8d4e834717642ea8ed10c6214cc61d81a29da313ec2e14d69892a35a22a8c4970aa218d2767c2a7120218143268d350a6614fc74886349d6f111c1e78e56834713dc75b81a29b8f10fc6e34ecd84e60b32765c17902dd3b2615382d1026a0b32763c3d5096d3b160c38cfa834313ec0d04b0f961e14a2761c18305a135a615389010c0a19346668d910c6a35a457cc4950b762be46814dd799a6375a760c22f16153afe1108b1a964f2c9c2f54ebd8032044275dcc2f1d1202e2333c4430ccd3ae601d81109d6f003c0088d348b4f14342d34eb5888e12c2759c39d0896092a758c64d0c9e17643074eaf88f6092a756c47b079e092a755c0d901ae0082754c08f01753a9e0c9819103a13a96020804508213a8e26784d50af13a8626185789a2f345c35d4e9f88fa092a74ec197032a0a5274dc45107313a662cb8e9789e616fa74acc3b0c693a4e2df84f908213a4622f846105353a3e30482f49d1b14440db4e8b8a6e0d5a699cd3308293a2601d803f0821316e28b8c20819b047c066417189d60742066c0cd0247047c0b981710246316a59ac03d1669338e3088ce29d0f05340b84e8588720d02741c3e106893a0618b80d30769047e0a4811f02dd39fe2d586b29cfb1a0c16b4dc58292371273dc2b502e139e608f8d1a9a9f11846a7829b043a00640ee4e77892e155c31a4e75806602ea739c3c11ce30d241ce4e0d88863832737c4911b23240430285d50c66364431a4dd582463752375c3cd06920c243754e6d87ba12e2735c56b13dd0af615e8c629c530f941a142bd88c2117c15e8e29057a192a734c3e50979399e28b8b489bc3032c6f0816886db1204170836c8cff17045a946618cfe1982732c0411cc713ec0d34e618086325272fc44d096139563218cf599ea092a199c3330879382628285030879345e3468368961f13b47044a37946e2c3c68b8bb4961f08ac1178b6c946f2e0472a8bf09443288458749078b52241a379c6f304952886510822b146d2cd627b81ef034d2cae06a816c920f11e44834b0f966a2c3c5954e5d888616a424089069cb70b842004d7b9af6332a69bc5a50c7f17fc69b863e9cb3172c4cc4e578bd22c9e370824a9633166454d4b138b2e2a6a587c227163128de1208b0e94432c9c1178b12943b288451b8241143928861158227144131f60f48c7c9cab089c5df4e5383b61372728c4470d69314623f86b118a23562727c08304da2542726c2a71c411bce37986b89c970a9c1358e209c8738fc1cf4e3b8a0e06da71ac26b19a9378e2208de29b7736ec6184e2b812a008225ac0950969388615982cc9c1313ac3184def8bfe0ac42394de19c2a0e7a6ecc2dd08e9373e15782cc9b931b046184db188f2092a6d7c5010c1d369e28084ed09b936962e585e89b3f147429184dc9b2313cc2e14d7f8a6613726adc6110531355e67986e2986f14942fc4a578bfe367a343c54710a51a0e343868292b315cc2b884dc909f13d41804025804a295c47e884e889f145c22485cb093e0d24184856707321a7c35081a90df6113c31e49578d360e6a4a9c5670bfe33cc71a864101860abc0b9494f828e058a4a6c31b0879213e52b802512a6318c67d848f12b2213c4a783971aae0ab42d582a317e2170429e895717be0b844a68525186e17e26abc02514ae213c67d895912a60ab4151810b15f90db61ff8de106d91f8e34f86f91c1106a634b8689035217ac195811304ca1f8a5e9c5ab02160a8c57d4a579afe00924adcdef02c1255e13b839692ab13b461f8941899a16fa45cc4f905f91d4e2208d42865b356418fcc5109610bd62ca85be804b25540128a57109e11fc1cb875312ae111c25886bd0d2e1a2417a859f081a0c7c721832d129a0f4428b85e508462504195811d0fc701840a0432d9c860fcc0418e3b02810c7e52b813502660094087831f05ea16ec0d3859f109e255423f875312ae111c25886bd0d2e0e5c4ad851503ad0bd60128a57109e255423f875312ae111c25886bd0d121aec18f8397021e041c24a8d0305be0bd44a783cf0fc622e44a685171c860cb40308d5a92a304740a048b992aa0c7c012849514ae041c087884f08fe1d4c4ab84470962) (q (ReplayFast.packedGroup 6 0x32ee2088cbb1a1517b628b84490d2e17b42118d249b670f346d94fdd8b4a2d4a7edc44f13793f6628b892a9faf0b847eb4db389020b8428b8db29faf110c24083fe9fab046c7ca4d958bba365205ec1e101793f4e36d813e9fa3176c160864e9f9f13d417e4db3889236ca79ec30f07b63cf27e6c11d010609b409f4bb7976e2bfc1168b6e9f970f6425b4fc598f63f141804db387fe1aac62a86930db236ca7e4c29b0a8315041ab4fc78a8e1fba652c2db19490dae30e845106d53f1627a81f49c4f1a3467b8e269f6f18247db4e338cbe196a2f6c6970d1217b471983289f870b7c2cf8f1e9f830f742b14fbf89d6149a7dec5a30c413eee1588dd29f7316ec2a9863687730f6c1dc4e158786032c73841698786032c0b48e151ce13ede31a86330b6630ea26dc4db0b7d3ed601e8f66928313044a04fb3898e13642df44cb8982132a7d8c4cf09b2177c7a24faf899213442934fad898e133c2934fab9c12149a7d4c1cd1932075a1ddc4cf05b6135416e83ba9f4f046c0db4fa5823a09827d1ca25141e08b451d4fa184e60b52722c0451c8915462a882fc9f3f01040d24f9d8116036a7cdc1af0362016c2884f998c160a7463e86349f2f0ac479c4bcb8b062f2a7cac31318c919863308a5e80db01b40d581cc9f2706440ca81f29f23145c6094f8f83ae07342838c3e9f1b3e2427a84750c2a15626dec3371b793e2e2218d4c97932f442c38bc89f1313d429b85589f0f13dc0d24f858a7215627c1c4ed128214a2265c4cb0ab13e0630c8c1e9eff130c26985be9efb3dc474b4dbf857636fa7bdc1ef0abd3de62e589189eef073c7ab81d69eeb2d442c28b48979f2f542c28bce9ee7165c7ac4f71898a134c2ac4f6f86920f042b78b470c853db627b81a69ed7034c07c40bd811e02f2329c0cf0ca53da60ec829a9a6f0ac469b4f6789f6069269bc5cb1a6d3d961648b369ec7181431a4f61894a0c3c6324f5f856e312262bc44708f616a462b4f5d847e2c6a7adc2b7059d38e61a08e3906890d4e187835298af0f2c1708c5704953d6627d85be98d7129c3088c6b05353d5e02881b69eab14541a14f538db604ea7a8c517035139c62b58e709e9f002400580da9e9b177418a8c669e9716942a3861e9e93172c4c24f478b4a16a44e54f4585b60fd421e4f43815a02cc0104d97821a365a69fc4431a7d3d0621d85db1869041608b810480bf046c02f4f3f832e064c12f4f258626017a789c07f1e4a3c4a79ec343067e3cee2778c949bfb04ec09e808304f134ee2218d3a90370f3c1e1881a8e370fc4240842880d31c7438d802080cf37f4194400180ce000403445e78bce106c2f64f398b963cde2b386431a6239c269fcd3f0bd91cc608e807d04da0502397c72f0e62008279ac11b00e204ea6fac3db1be93c9e2ed85d50439195e2a38517079a0d2418486569cb7120472d4df788ba37da6efc4471bbd277e1e489de9b8f11e46e34d5988fe3562763c4a71e4d392627c8e488ca314046604257891e3b1a0ccc05b04ad06360c681988b37166426984cd0af2166c3284d1b8232346a15ec18105793b5e134811d1dad3cce2218d429e63159c74d86409e53042c7944d1b82f2346a797c3c506120e62796c4751bef025c6fb425b8b96096c66546b786921ada361c349090e1b0a6a1cd4308aa337a795c177023205040a58d3c9e5311e421f832c9e4f0fd416d85cf08793c6616c82db099e131c78c475d8eb21d72792c4cf098e14a23d4c5a90b4a1ea2791cd4102823c8603e852a8eb3151c3ac4d7185b20b746b84f1f891a340a78ac2dd09aa0b6c26783dd1e293c7616c82dd091e0f8c1c44f1b85b20b6c26784c707ca3c6619e833f010214a25d6c3e117593c5e16c84d9098e16fc6814c1181063c4a607cc0f0b06304278ac57707650eee2bb83ba9d6f11ec75b4f1385b20b6c1a04f11884e058a5e0c2ab05a90a3614684749763129c1fa82db16c7176c5b14bad85b20b6c03f833e96d30fd416d85d316c7047421e4b5d848e0872119c23316ba2d8c1138bc096bb088410f8b6884672d745d6823317611e5e3cd879705c21eaa1a9c0cf06a60ed2787ced50ab214d43244f0d891a1042724c40d0605189628d8e488c3f187c22686249e17051c23947e9894a128c3f687e9078a1f92775c1471dd519c6259867102c937e633c86ff1bf10c1601f84f506093c264eb856f1381280e065856f140531f60478c7c9e0f167426e4f058a0e06c2781c507049a06c2031c6810cba018a780c65d0d012d2e1a485ff16953bfe28381b49dfb14340d84efb80a206ca513c051035d27fe4ff8a269df3014477bc5070365198625284a70ad6198277ac04b00c53bce48c82b111553bc618e83e69ddf36640e84933888a269a330c5691265028e33080a29ddb128c254818a9dd717fc2394a2d8a1a06ca0c7c04d031d289e5168203140527fe25284a9040a082c1088a2713fe015c04580e09dd3153c26e4ee7828e11fc0ab4db1887e36c2772c4a5094e15ea771c50d191931de25284a917fb025402b80e0974331dc5fe8205174131de100820f174d029601682d718ee0292770c02714e5344e299850d1a253b7e0158a729dbb061468c4edb8ade190276cc309078a0e6a76bc1870279095e21d86490c96143412b81b693b70f3c4ed49df87860f1c4ef49db8792) (ReplayFast.packedGroup 6 0x44c80d444f869609941e8844f08fe2182227c449049636b435e43f18e620d467fb8080863f11fc18f8ee681030d441cd844f07c20fc42f084db010200921a8c44f07363b741a8844f1c9e0fc441e8dbb12411f8e1e489a489b701fc13c8d531a8210e408b833f05da0442227c39b1dba26a41f889a71b7621ca1f8c39b01ea17841f8844f00fe2eb41f08cc505d635d43b18e0a889f25dc1f8c39b0bc21cc47f68e36873703d425084db089e0e6c2248c6b136a26cc2488cd109720fc44dd83bd07ba172c4d883090ace3d443f14c6b8736113c07a8c6b0922334425c83bd07ba1a8c7ed89cc98d70e6c22784db138e1a8e2d48db2873703d41cd84910a5e40622f4c42f02363482227c5e912f21a8c2f480f518d6158c1ee8563077a33444c2844f12f531ae26d85e912fd1a8e2f480f5092a0e6c29789768bd31cc448e84db0e6217a4491856307ba0ef4351844f123d1a8e35187311251288618a843c8d4703d439884db19a2248a2f4c73101ea12541cd852f1235136e2f484db136636ec43a44db89560e6c2f48447079611ec62b824b0d761af4669869710f2051c26d89cd0b96288226dcc5709b517a62f489790bd212ac1cd8447079611ec12586bb0d7a334c34b86a31e9221840a38a218a2e0562351c44708f612ac1cd83cb049603d424a85e9121201f46cb86bd0d2e1aec66986b918e20fcc18e85e110c2051c28b85ed02b20994213834b02821a8c3b28163020e043c08d82af1ab2008464d82a118d5241e1508a208bd312ac1cd87311fed0e6e1cd897f07360d444d4439b873640644838979120e17a4223847b1a7612c435d8c5519b625f269dc47b0bd2241c7a4807f088e0f3c12586bd0d2e34ec1328143020e37f27a0c043067d241e2f4807f088e04746a0813b04ca041c7a089bb1366172c4834f419c9e17a403f844708f6405c25886bb18aa336c49045e9a03a25e480e8f4900fe365c22380f508f62184258860b0d761af466986971e82167c34285e9165a088c10f8d589e8312546858633020e3d0280ece4f123a01fc08e813b020e350413280f5081e12540238e4f034a111c23d883d09622c6c35d86bd19a61a5c6ac82410bd2172c4944f6f88f63dba80cce3712ed3d061508d589c6f1cc448d439b9ffa0e6c03e807f12350e6e1cd88a912f137f66ef897c9a7734ec43c439ba0321cc423d844712ee37f40838861028e12c435c86bb18e21a6c6698ee7013e03ec07983db01860584212897b06920e6a6fec0f508f6111c30285e11bfa3d040898861028e12c435c8c711c6e058a80dc161018603ca80cc5e1115209e40a1810708f6111c0a0811310c2051c25886b90d7631c466981611dce030c04f80f2a02f0f3c2f08d53020e377c43c4fff9ffe1ae280ace3f0495404e28a8590a023159c43b41598bd6179411b823d02b1403e45489769fef0c747fb408181022a5a705c49707c2020466282eb0b660d1428e8e0b1b3d3ebe1a68e8093470f441e789a28d473ebc351500d89ea3252805c101200b01040884ffb9e8603ca724c0431c9136b61e88449092a36b27f5c3d11fd53fd61e882e49fd71ae46be4fe5882237346854e83892e02d42ab8e82833f01040cf4f5581e603ec1ed80e0808f043c0234d5d9aba342a1cdc0f301f6030c1de839a9ccf16cc1714a9787c23faa07ac0f513061cc4493468f8af62d421a8ce4f124503d62f080f50b460fec33f432b82aa2a5a07ac32b1dba0d444e38879088e051c7f186b90d7a31c467986971ff603d44d383d116860f5c4de8e11139a136e454897c81eb3b744e3844707c201fc5a180f50792030c4de81611b1e044c21385151a8209942f54351865617841a884db12ee17842d28b5312aa399a26dc5e106560d44398900a86a30f8464f810f198a1a3c1a884ed09b535467408c9a86a3124c1f98c9f05d601fc7f2810d067e10c46528c2f06a23fd26a6c2b102c934fe7f186918d76334c802432b8d22403c69f89b31cd2268c4bc8517023a12f41de83dd065626c269fc6912022404c2d18d3f1b66405269fc5a3090e0f9403f88611a9a35447aa8d3e9a9b110c0838d4d0d521bb48064d3f9aa2050c19f82651a7d40568088976a0274044807897ca023404c7f89010a0271a443988e69123540463988921201f23f4348500391522182800cd9700411a462f090030d2240044da4691888e3f8c35d8cf70d22403680489788d23047439888a90d2209946a0900b9fee246a804c2a31e95401e27a84f31a0540161518d588d231a4449450038bc221d4800c547169a3df47ee4fff8d3638527fec8a912fd34ae1eb8d2a9ff702d40124ff9856226ba7fbc5e10a5a399a7fac3e105d60e2a65bc059196d3fce02780209fe3168c6d94fc388be0a7a7c5c07d0282075c0e6811b1c753a0e1a683d7071d34fe16f8d3e9c473a2405d4d6786ca3f0c30e404785e21b6c7448ea5008d1b261df86c88dbf0d2471183668d27111c7f1468f85d601fc741432b8b46120c18484490d26179c132813d0282041c0308f8b0d1e0caa349c48308921b6436f8c550d263e2c6b3810700c204ea7f7c0b507193fb666282eb00fe0f846ba4feb816a03ea7f4c3e50ac53f9e04580fa9fcb11bc22f8cc505d60bd427983889fc711f42584fe188fa395e2238e569fbf1a5c2f34d258b52265a599c5171665)))) (q (q (ReplayFast.packedGroup 6 0x44400a801909920aac163811f030601fc54b80ad1a8204ec73081070a520d141de857d0b3b027c7aa457d84d220ec255859c8993060c2648f1305e201fc09d80ad022203fc0808c5e8993060c03f8a97027602b4730811100320fe407f810109923cf40f4809f030601fc54b813b015a39840838d4104d23c4c25582f10a520d141a083bd01ca10dc0b6857d1076167636f847f1262051c728457d8c1215f42e186308afb09a42ce859f107615f46e389368afb111c18f88aa899306940c1807f152e02b479e8f1305e207f480c85290a720d041ab84dd0ab210dc21886070b3a18a423a42f1815a060c03f8a9709921344007801d0afa3254178811102750bc603f85291d0902b603f80ad0afa060c7f482f10e9915f60c8819304e60732178cd1b015a060c03f8a9705e209cc134874685e306440c984d10992065c0a08143039a10e408385291d0a0d0c29e83bd0e561d3c38c89071bad02b60c180ad1e2609cc48741579e020632056c18300fe365c1f98a9705e202cc0568f43194a3cd408d8d4104e609a40ab82ab081e1254822853d188a07a433480570af919a624a818302363504134827300fe365c1f98f2501ca0d0c66084cd1c1208742338f988afb3e6c77e89fe82af01fc0c18d9705e23d0c49d811b1a8209a41328f35020e027c7f48a970afa22cc33486b510d6060c03f8a9705e2027c6cb8f431e6a041c08d8d4104ca09a42be88b3127619a435a8183023635041348fe900fe2a5c4c5814700fe060c49d811b1a8209a479a8107013e3fa424481570cd61a644c78349189a0da235ac447121a051c35a490d90ca11ec223886f10ce032c1a485a504963f8435c842312ad232e2238b268cd322cc2be807f0306365c1788f4312763cd405980ad194a046c6a0826904ca041c04f8fe9152e0ef41a18669088e0c7c43383c110c923260a38de51dcd19a64ce851510d6051c24582a30b4a05747ef8668916715f403f81831b2e0bc47a1893b016602b4652811b1a8209cc134809f1fd20fcc54b890d1166233c46583c1119122ce03f88b312770f6c7b548b3916624c423d847f08fa224a498c8c911a624c41a488ca9263111c75786bb0d1a151c1b4457d80fe060c6cb82f11e8602cc0568ca5152e15f2497c47f1dce334c35d84b28dbf24f449789311276121c68b457d8306046c6a0826904e63cd4083809f07e601fc486857d202a3bf402b8f9b03620ee422c84a312821b7c681501582363cd4083809f00fe3c9407280d3067e158c36fc2df127a24bc49888471276121c1e082a30dbe3562486c4a901a23e6c02f457d8306046c2be8d4085e3060c03f8d97152e03cc4868f9704e60bc41529019012a329480a81fd0a72156417784cb19820d0280acc89034a13c41a042f180fe0bc4587810f082a3e0c7424f978306243a6ebc44708fe375c6ac4919888e37a248ad0151ce119c60a38670921f0a9416a490d80fe060c07d83db077a03cc54b82ab05aa030c13982691a3634b448a890d121e22ac7cb8918a08b01fc19f834101ca14a4283805e9a2f0d241e085471a2e12ca297c17f0a5d1b862238517095a1b842f2504384ea050409e804f006a39ba820c037207f13c40d2503d87f20fcc088503b8b0e16146094f53821e3d4a81cc04b0046019281bc00b01bd28e67598a38873b1a6c679839c9d27124c7498d0c8a6b14e429a829a9a0310442e2494d8a222532302c6051a010e6608c817902810b9636586d30d361b0425982e5089610641cc4d1f893a11ec68f462f892a1814317503596162f5c11c8b809c0f0fcc70350339b0a3d84703c3f70b890e7e0bd81191ba10e761cf839d0846381a736c0d51cda05fc22e8461076a10e40b6464584d23502229c6431a620e820b3c16702ca1094213845308aa0e846988644a0631844324502f892a16dc6774cab8a7232aa816c1830e6140ae23f84b0a0531d8c79fc11d0ba609c479f50278a3e1464307432d8cea0cb43508419073d409623e84b28dab16e436a4e71878639c2736c17f1cd937de2388df698d7053c63548f5887e23d2171c5d705c53e261b98f889cb7110472d41a9889206a275dc3f31d75284674e8a10a04716dc66250218b2e171280ec2b10ad2407280fc50d1959407635c8f1198e233cc320864308aa3c4280dc4fb0b8940660fc8f8703e5405e35c84b29fef18940eb4fed8a3217e27edc4f30b893d4610b825c8c3b187411b86229e9317fc3114ded856237b2759c3f907ee08726f6c5ff1db637b437e841d0d823f8a6f6cedb0dfa032c6f64e37862a0ed23f1c3d10fc5382e1588eda9bb3020c6ec4dfd8a12177a1a9c3db06a502f601e80bc9bb33a1409f4dad87ea37626bac13303a9354e1e887fe9a77145c2c84d2587220e341a683ec9a470f144014d2180de126a668c47d199531ae10b8104975b01c409f43b7869a0eda4d2c5570c6d256e2d28d2491eb11e41ff4619894a23d22f6c69b18e21154228895a89b70bdc208444f856237021f8cbe50c32305a1cdc34d07a61d5a1a8c4dd18ba348a196c67518e21a8435c8eb281eb11fc1964081810201f41a8408187363b7404080f50e6225fa07ac08107363b74491408181020fc44308dbb12f902061f888610736020422480f507e20d44227810707a2125c0a3847f063e092c04f86b90d7a31c42f682650282) (q (ReplayFast.packedGroup 6 0x4ea73ccce71291257606188f68fcf25740128d791cd23b143f34e038786151c2ff8f491b1b159c3fa86e692bb33ec4af8c63091e36344ae4b4d8ad2380a3f3c55f0fce3f1c5a64e6d9bfe37c40a14e63891e1d1a72ec3dd176525367528e62877f324c4a6406788820b841df830900cd1f963f383cb0fc933260a38d591992058a19dc33b07dd39460e18ef89c5b0a9c3f540c78306031a70ac07d031536be2e788671b5e192a6ffc04305fd37ee0978cfb129137ce67885f89bdf00e44274de789a617125a4cb531692178c5984de5830a020263acc75082937860bf8ce685cf13a417386838d0606326edc05701bd34c66988e5a9baf375421e4dc78ade376a6afc56f116b22d46d846f384ee0502226c447078a1bcc76c869b0d421ae437d824b089a37ea379c4470b96114422586f28c7f110c2d185cb0c7d34c6352869b0d9134b62e78e169a3f062447e429385220a4a68bc48f07aa0e2a682c525068532be0c084bc994b125423a4ae3892212dc2db8ecb0dd2043c57185f50bf617446de84ef06f2341264fc56f16a131360c28cfa9887053408c817702dd30de08c81771ba12f7e24b855711612ece0c284bc96d701e409f4295852a0a6c0a7868496c713b4704852a96bf045c09e4b59875215ea593c4fb1f3d2bee0cb819304b120a642582b11052339c41d4af3829a1844161829a95ab2b54567832514d92bc65468c21064a302a533c3c5183100a60148a6695d313ac2ac4ae589260bac1c44ae391fa04d46594a978ba609c46b585f509da408250ec1f300491ea61f58cc507d9023604680ba8f4f1ea43d34097812e037a479ca1d11e616ac4764a1d8b4a16a447749ff894e2d8a029c11b00a5209641289918b521f0a3d9cf4713aa16ac4e447a78f4e16ac3d945e9822e17a24c7c1850e61262e29485d30879255e7c08c2292772fc42f18bea83470adc0d148cb8042326c7b44823890a357a410c1771ae5207e13b8c368cf704bc21e418f804e063c33d8a72849f093c7cd4805830239ea3fac69b19e636a4211863c8fa709ac2e9825c8f87232c30e881f100a1fd415082a710421f0c2ff85a5091618843738d1b19e63eec3e947f58c3a207c41188050fea24c61348e4c904720842e085a517e20a8c3e1481d879e12ca30ec805126233944118d1b0fa6187440e87c308fe051c6f78820926f366c6218035022124c63fa8e4b100924be2608507121f17142fb47eb85660b3a30ec805030e243c402861d04d61fd230ec80519f6208467288230c3a0a943f548178b9a2a6a30ecc63091e205c3e182a30bfe11dc2a386e3178633ac30e4915861237820b9d04302e5243e3e98ce70fe9232e4658822921b05ec6b94907824e1372475c05d036523a62e78e1a919722a43fa48c984ee32ba45ac39d0d7122ce2b48f109163182c1548634915f1b6c7f2488f89d617ea058c0b1016e0082433c5cf0c9d1d3e2838c8c84a30cdc17e424f849e09420dacc9d036a016c21e474d90ce1d343a78241044e2bca433c867111e2dac1188b58911f08a41218b5e90cf2b8c572822b15d11d3e3a68af1045e2bea3a6c245047e08b45d946eb8052055c032442982fe39a220fc18518c50da66988eda82a7151c1a4848b0ace17fc24f83090dd638b434e841f0d1a33dc214836902a6188a3a3c18718c51cae1ee8e6c81a3046c0bb80d102d902be03f849305d6327c1f08047067e043465280af1be51c661e18f368dbf1b7c11c822d175d1b7e57b822115e91ad6570822d165919ae33586b515d608a45b046b5847e089c57a466b96da2bf41168bb48cd32a041928bde8bdb13b42f785be8b3b005400c80de884316142c58c26823f002c21040ad830639a4056827304d2047c489439987863ce2178c4cb198102b60c1807f0282045c178811b0bda3c4c7a18399028602b42ce45ed830601fc0a18141023a045c05686691f15047e056818300fe047c13981410286045c2f680b3022117b608f818300fe02b42f64669833604422f6c2730282046c08b8399028616767aa800b0221047e17880ad030601fc54b8f13023e044c08c8117023604747a180f301f6030c1de83db0afa167443685ed11d223ac476843f122917b607d83bd01e6030c264459d888e060c03f8a97015a0bc4789811f0236045c7a1857d01f60f6c1de80f30186047408c811304961ae435d869b18aa167466d882d10ce3854432459d919a2464434457d88f211ec23f888e8993051c6f384b2823f047c00480b30016060c03f8d1b1ea9108604a9018823f047c0c18d4104d220ea08fc07f03062a5c056811f1e7a130c09d811100320d5c73c8421094e03fc1fc84ab1a5a12646ff442183063504134807f027602b4088801500322a5c08382650842111c264859d063d13267bc88b11cba22ba210c1831a8201fc09d80ad152e041c21080c301f203cc1de809f125e22d2210c47f00fe3cf40c1813b020e350413488b50992051c04f80fb077a12cc35c8c71132217b40b084211a3e2632264c31f083a232208fc1831a8209a4132807f027602b454b8e61034a047c26683110b860d0419f8515077a15f43348e09094e211c264847908f624b2334c3f9022115f628a8269099a2a6c132847f02220fe470484a9094e132449b88b5143a3ca2264cf791195047e0c18d4100fe2a5c09d80ad1e7a) (ReplayFast.packedGroup 6 0x15fc06e871782fa1c8c26a84cf0f121be43ca85750ace178438887791f5a316a388cf1b0e1515fe2bf80dd0f2a1be645487648aff037c2bf87228c3b111c0a3902b0d7231c43b040dd8306037406f81a30c3a1c8a06ec4d5099e068c2ba80dd1d8a1ec206ecec50e46159c16c8c0b01be057c00d80171e2e037407180eb156a30641af879917be1d6a30ec7150aff0f243a042bd8d3e1be44b340df857a037c0be84a90bc2006c00b81190ed63ec206fc2c3029a006c00b81191042037a15ec723057a1cfc1e4817d088e18742bf87450ace1c443a1847d19ea3842388c5cb088e1c5c23f824b0d7a1afc34b86cf0bca16442cf85430e6a0a9c318461d8a2e187439b40c784e6031a30ec51518221cb215ec2bd0e6915fe008801f0036005c454872e857b0af42bf873d02fa178430b8ef88aff1c8c76287430c3a15fc2b387448c3b0fec26c817d0bc2131c30b85bd0b461354267857f0aea061c5a7457f8022007c00d80171aaa1cba15ecec50e8505f60be857f0e22187415e47019e3a3c4c7a2461d8022006c251801f002e2da4397457f8afe1c0430e87948e030af4762871119ca15fc15e87470f6a0b6426a84c7091a123c3cd85590a8e1c540c48e690f2e2cf22bfc7010afe061c15e457f80361c6c00b817d01ba18ec391856f0e4615fc39cc0cb157915fe26a84cf0afd1c6e15e87010c761c8c26a84cf031215d464f470d831239a2380c2bd0e02123c391877d07860af4380848d0f0a1c840a38723093a12443c885ff091e1df41a4871b0dee1a742b38da90846384a380c7010e220af4251870396d21d92380c747057918767868710873b15e48184165828e059215ec39d057a1ec430e82c10edd18761ce8711057a34b43d842bd873a05f439f863b0e221c8c26a801b099e005c3b78b6901c215fc501417d82fa1c0c388417d873a1c4415e8789029a05f4674876e857b05fc68c861d0e021c340bf8cfb098e135468c85590e460b6426782bd0aea1ed47348e650ad6151c60347018f360af43be461d9d3605fc68c872309aa133c31d85750ed20f0c2b7817f19f6131c26a8d190ab23a6c30e83e5195e30542a387908c3b1dcc38e81530ecd0e76388873909520e745b48774873b1874380873916961c8c1e0847b0ade3e047b782af1f16030c1ce90169f1723dc743817d0ec93e061e0847b0836108c1258e3f1b513dae0618c3696972d2c3be4f6981860e725a5c17d19ce1da239cc61d0e221ce45a5872307921d04751879b1fa21da25a5c7110c3a2d2a7aac07f027d2d2e39183c108f61ce47ff84b28e73007c008801700361ce43974b4780fe0d0239cc7390e6a1c8c13582b319ca1d143898743054e0b323cec47b06922d1c3fa863d0d72106c12547018e221874380470d91d21e52380c70b1a361c3438587230782339438a87010e83032c2b782b1065a059a389c47b16951876388874105b21e743898ecb0c3a3d54380872301961c2c672896f0e291e7600b874100363d5406e870109561c8c0658ded0e2a1e7455f4f558e821c0e2548b690e051e76672818a8eeb1e743ba47418e823c345b484cf09aa15fc391856b14bd1d860658d4c8e83004400f801b002e01a4786872309aa133c3a087610aea3d523b0c7b517be1d827aac2d90022007c3b985671d961db40888f548e831d0478687231bda1dd23a0c7410022007c00d80170e5d3d560858b089e73124c2084f0d8c22135426785790a951d0639184d5099e05dc474857f19ce327c3ba47118e223c343a081771e713d1616c82dd07c6123c1c54f399e723c363888f0d03061e32786c7110e463d1426a801b099e005c0af80e10af23c327a2c0c3019630dc3a04f398e82339c3b84805829a201279bc5a3030e2d4a78bc0cb15b53c4e05a855a9e1b15ac55e4f0186921e62763c17702323502732c17f1a3223f43cb4dad82fe34623d1c4931e2d1e862d187848f3f3c347328f1e81bf037c0ba44bf897e253a186c17706191e7608c8ec68f03124439dc60b0e751dae67388f702ee037a391c7230f011cee254814d1b591c8e39187a112621daa391cf130d7633dc3918f010f3a11f439d879f07ea0b6c2d282a319961dac4ff87a29e271c8c39d879f1e021ac43ce4f018c2e1cec77c876b1daf004400f81111dad3be62468f168e771dac725873a9dd709ac7164ed98392410239dc76b0e76131c26c85c51c693a6e2e98ed88e771dac2e98ed90e760b6476587a111f63a6a76cc4a9024a3d12757c1071b353a6e3ce847d19ca1e8c3918e8585623baa73dc46b08ca10f273cc56b138939b624a8d029c770a9c152855e8d870c2417086c29c0313ec81041c5838a3d9a6fdc111001240da6f8c6c1204937260e68e3b03ad357e5a88efd16412d0676183091c852146256885092df0f246af496d9b921bf2364c6fb0d421b224b3c309078e159c74d8e0092bf1fbc7628024874f0e9c2bd49498af62d0242ec5d7043209723f7c85d0fdd230e49b82170fa52176012894912da0acc134896712de37c44af84451bf6230c66c885d020e40ac6ffc6bb19a6356415082ca9be300944b6807f129225ce134895092db060c01249678fde06143f78edd12ce37c44b987e70d4623f44b64dfb82ee39e26f8cdf1030a1fba6f8c7ef1a32259c3f3831d11fa25b41708b3f1bfe37c47368d9b1bf6))) (q (q (ReplayFast.packedGroup 6 0x1ae4815841d0836370c0b147d39ace2662227c7d3089e24444ad8d1b11de23b43ec85ff11e124463e9844f13da256c3e1818312220a943f788a90b823f744f849ed85661f0c15881831675256e3e182a7122309a41598d5a8fa7113c134811d05661f4c7268a96889f27b422789ed13320d2e4ca86b10d76068c4cb899512b60a8c2a2810712220d2c3e1444f9a36233431d89951cb21ac435c8cf3089d27b667289991a3627b44664df19be21bba4f6c9ed1acf11fc0a382b108e617fc4cb49ed854e1f0c4f5c27513d3060c16a49e58d7640aa478c8a911e1277623f8e84925b370c4a748e786f607f22bec57d13d624b44f484471d46399c35c8cf311ce3a6c4f6857d13d626ce2e5844e8afb26cc3e18ea30afa239e6b388e68afb24b44f4857d1d463af425684b313ba0ef41e4807f04ea27940a18f3d061e3d0275ece9b203a27b2459c2b111653a8e4d9898983061f0a496c7c31366061c4c487311259363e03f8d8e9d3722a44c44dc79ea224da6b3cce713111db604d828c8d2b0c2415880cb1b8d1a0e2b385ff090e151c1a487f50d2a1b9c6b343ad9d4a1db47b38d0a812f15ac32b405980b210ac23a83ad012d0ba634182e88e9b08743a64e7d81aa23da736c1b304c135f601e903e87970f2c6be4e678afa12c2732c27b044537460bb811901aa3742674c5930bbd2ace6748baf16c208ec5df434b830609cc1a5421f9cca087c5594e65976a08d457a4e3596a609145704ce999d22d941178bd69c27182c14e4dfb88c20a725c2cf0507670ecc5c6820117090ece0ff820717450b6e16d82dd076601a23adc4810eb5181e24a86070b6618ca6fbcb2304062afa652c3f3194937b613482d29bcf005400481109bc7111c1254ddb87220f9a4a6c4951b6a25347364417892a105a65ac94d1a051b7e2998cb484471b7c1118aea9b6f167c71a4da7a06a369c11d823d15d5369e57b824516c9361e15b82d08c9f339415b8529191e17643274d7f891e12e264bc14d05352cbe2668c969653182c4d2c49713492c5658a8b2f04422ca2113c22716592eb608d8bac9ae3124c681417382f204640b98d9c993f118422f824d193d356e0c182ca8b3b16746fd4d55879e36da172c2e50b2134e60bf8cfa9a1304fc0a18119031533d67098d090b211a2e308829e8a930efc12f42d789c60b5c345854899d308841128b80968f10dc5a34cdf93be26fa65ccf2d02e932be2d486b28a7710b429d8d148a8b122c2a2473f85861cfa16bc4e3005a0b5a64fc249053d31d62708a7298b706541458f069823124c30c4c0b89263622408c8111685301e565820917152ec605a838e969f1fdc08980c684472d941118b60969706b41304b4581a2361a131c3110cf5093e1278262967b13bc2768d028c8b060c08e8644957b173c6b084ed0bf12ace1118afc942b04640bd816e9203015c74645b98b722402501c041207d05c627b8170849f09b412749fd830a0d2a4b5c237046a1aca4b3c16b01d6062a128c4ef04a11ed62f189648f6311a41f9845b1c8a31e419b838e87eb0fdc1fa8da68f5f073c1cb47ab840627f22e1c3f707e610b427d81c50bf2170a3d2c1c7207d1e6e1f983f920091dd628087748f330fdc1f984ed0be2170a3cbc5ab0b4a25aa3bac3f707ea13ac6bf47738a6615e2025c04b00c91dbe01d903c8ed718ac3b5403380660fd41fc808b1fe51db663d8b271a051dae2798e068ed31304261857681b7005c00d80da8ecf30ec458475b888234e2323c2770bf10d8621b864707650d761ae8aad18060d8460443ad894a10ac1d6847486bb0d7460b835f15650d761ae836315611d162bb8cad19711d0e0058ebc8e830c74427428f8ba6173c162428d851e0a3239fc14d1ab51cf62d18fd68e73022c07283a91bb5047e045811e899311fc264470180621c0239bc0231de9019e240806685cf00c417342e989d20ba2030c5cf0be500a603080288e5f070478145ed8b2617b238dc6130e350eee1dd80688e5b3c54034454188d237da0e2c0370389026e04d85408dab124c36a47299ae201a2393c4811bc51c8e2228ff48e37175c73342e980620ba238bc1cf0272074238ac5d10a3617e225fc47f097d0b8e30982e28e1f071c7b341a1834231d2380c4e91cfa0632363c22d04622e0226dc49309b519c61f48e3107d919362618de68c3b3b045754123832a002c00d8095024513962728ee08aff19342c1858516890c6e18e831a893b11fc338417d9a4e10ec68740e180fa391a06fc43f19bd020608880210236360a034c08100d21e4403487650e46037c03480e1115237b43ca40e18e2e01a606f8069010205f439180e10afe18740c18147093a1ac435c8c710d8e1d843da46c7828e060c24e85e11f661ac435d8cd305b236ec3ec82a30bfe338436387aa893b17847d9849d0f5e1ec424582a30bfe3ccc2d287a5199628543d186e71e02115a30ec17d0afe038403480df0e461c3c30e87148aff3a8c7af40e189b20204263817d0bc2038477c85bc81c30b6478f8ed70eda0b6478f80811dae1dcc79b817c81bb1354263870080d31c840be808100d21c942f08ef91dae1c72034c0810e46037c3938011003e006c00b8069176237b4394408181c2068c06e80df02fa020438540e181ba1354267857501be057c391801b002e03842b5873881bb) (ReplayFast.packedGroup 6 0x152468d88c08a93031c3f78025030e23ec3f38d1b118a152445f469d91f600921cfc11d1976342c2eb859704b90ae62e58e0c81cb122c66540c781ca031c1cf417384d20ae457d84a902e50e7e1cf82b304d20a941658d1b0bc3060c3ea439f91ba0da64788806818f0da41598269054a031a1b4cd6f023a2384471836911be09c43e881851a8223f446a854911b5051613885d30bfe122c08e84a307e60e7c15786410dee334c67b8ccb0b3e0b8c0a289070bed0e7e2e9811d18ce0fcc13884a304ba098410c851100ba35721b4cd6f11c2122c2d28ccb0dce33cc5a640e586d2039468d88ce86d303944bf417b8b4a122c67640e58cfe178446387f3130605ec68c872b073e030c6b682af01ca17fc4bd897906d239c2072c17b1a321cac1cf80c313ae03944e289bb139a39c44fe869c8bc3178433fc2a5030e2cda2f0c5e1118e05ec47e8f470cfd2d2e2ee8b4a9d3704847b04cb9895232e274cc58516fd3a1608e860715f23a12695c26d1a563362748ce9904453a1651084dc9ce701a406a83ba986730cc587cb0f200102fe05f84931d7539ae42781fc9aeb04d46ba4d738886168c6204d219f9a0efa61ec17f1ae519fe0bd867e87ab04741f98a210e36182c24684a309b60f5430c834d187a326c1c4838f1a4239244778eba9c07394c14d479d87821e720d0c4871c05067e0cf81a086ff18441bf4c75804e31d272cc4e11dbd15062318540925f13344974c6398c63fda2f4c4350bd1388e6178e229c7f0824565439d8baa0e7271dcb3d1f55385659e852698d704346354a21894a1774510424f8432093a364c56f0d91371e1018b9e849f0474127825c986b04640bb8c349abb128c3af84db193531160c28fc08dbb12542db85d304e217dc59e8f3f1d960b64374871b055223bc6228da10a3230ea317c6530771168676586e90b6e0fcc25385cf0b4218bc6b085f304ee04b41988cfe8c43334c67b86211ab2167c36e4cc99912105226dc10f09b527966ac8cc919a610744f24149829a12a42e98148920f38243af476d8a221d7e1f986d50926317448341278ba2345462e81268d930f046e38e72828b11840a28d5c875b15bc3648eda81cb12a469c848d029a24440bf85631fd20fcc395806902320c346b6839f01a2052c58783ad0eda039407481f71b2e1d7c010491187e6401c6424357823205dc0a584a9029a182c6e880d108ea24441ab4ded9e7e2da41388d829b8f38fc2594dab821a0412362cdb50d890bbe17784149acf10f402e81cc9ab7159c6984d43820e2caa695ce15093533e60ed81f498e709f4141825c965701f424d47d391d609822a4c4411c3105263e988f6822b09c408c84a902ee3cac2a481491655001e08a80069653174c08e8b2880eb01d46e4406b823601ac0a048eb887a1444475463d99c218f24fec10b13f9152608c85d304e2366c49b8ec707f204042a44c6d87c63fba631c1930322073262cc271023a174c6e34c419af6100a612c9890d6528565818587161127f62d5854493c7155477445c7878e171a4dec3d51b112666620821c932f36ac2a68d3486ff0b0c0a6829e86e30dc41bf8474932b33e47f1433386660efa4c9c4cd12d1183e307854a9313167c4f648d3919a234a4b4c4d30af124d606a8d2a92571264796490d8ad63cba466c43f1a8512ee62c81d087330e6404b89c88733025c466892b11b604640bd890d139a12ec230848f142a05b42be82af01860e644de872b0f85243646680971256243446d492b919a025c6f287c2919b025c43cc44f138d215e04b897c8fa7016421e4097812e215a063c187059d025e3e18d1b012e1f4c46640978f86025c6ad80c703460a9c2be87d313d612241e784b30d7233cc4cc89b313291f4e0c18d67018d1a2e03f8f3c818f1f0c68d834b119a0d2c04b80c70fa50d2e0c18d56818f33941a54097812e3b144b44097818e265c04b80c71cd6264c6ad857d0a8e356c3e184bd04ea33941ee89e30af6309c71d82d4818f025c159898910f1025e6f6868b1cd6025c139893504e61f0c6ad8e69132e15f44ca8e591255025e6f6868b1cd6264c3e189971cd2356c2be89951cb2025c265892b00fa031c7d38c6c812f356c2be85471cd2170404b89fd12573f6449549fd80fa27f406380fb022e3ae25e8c0831b9124e675481f49257151c49c892b0ad20f3467a45e38236050207ccfe701f1025e1de83dd13c615ec04b8c2517a2178c67a468b9bda39ac3458273126a318c30882b70c963d7c2ec87c3097a0f746398c611d2131ce152874384e60e5a345cded1cd6184415b899318c63d6c23082a50c963d7c2ea8cf10e862a6c639868a9cd7061c4c94ded9312355e1598dec82e72da40b949f18a8e188c4f7cd570dcd278e2b48e6a82a70f0c0a9409793e227bc04b89e29ccf173c7648f0e9ca317ec2e685c49ab7356c4c48e309b8714042fc4d6784d238b26adc44f12d326244c989691a930a946a44d3b84be39446b54cd5878e34ea594c2710bee04fc728826093db09c466a495b8b3e1b82237c45f08de0e2a488c4d70041230e03f8f20889f113c4344879823a230a434c87910af21a43e182690566215c1528d5a91e305dc67345c78196171a476c2bb1a59113e22788ed12fa236c67381770f8523be1548b2891db113c4be88a9028e273415885691e22)) (q (ReplayFast.packedGroup 6 0x27f45f7805103fa083c1088bd9159629ec7d0405193fa2b8c0248bef041e08445ec8acb056612d2024cb6d17da2b8c4fe8b4d119e0124028806315012d3601281fd13fa2fbc107821117b22b2c59eca7b166d2b9657189fd137a2fb42c18bee95c72fb45228a4313fa2b8c2c58beb154f06f45534ae397da27f40fa858d0b16160c0128be517d62fbc1cb81c1059a371c5658c9905762d6253dc0e314f52a9e2788a7f80b63c122c9c5931eb129ee02b816b1f39298645485a69483379c6a2405b8a0e3bdc02e805a937b14344de8cac93fb2fb44118b8b17da160c2c68bef17ca14041048acb0ea622fa4f8cbd912ce2cda4f3c2eb18dd13960439039014e0c741ac83ee80c7009c03184e493c3082c5f74335806e3d9a042c5ef066a0212082c1051a79277e33d8b36931718d43aac45f1c490e16230875486eb0dd41c2405b80b6262a4dec8a91df926e62788c90864f368c682432186422f741938a7a86430c841918a7e933f14fc717499b8b6217d24b9c4931679066625381cd1b920664649497189e2323a1c9c4a91bad05d66ea8174824322a41c940ab839e14347bb40a98242097a001c0a9000602aa4b1ce45066e36e2042c0530109241e18e8300826304c421e48cf8a1a14fc0db88a90aed23065ec828b097122fe0ff8b9e912f163c5f24849804e028c63a48358b0a2fba418c0eb166d208e2c58bea901f163c5f547f5800a01923f6c35f01491fae1e783d1101d1f561088bee8ecf3fe446a476599d63ef23a9c3a918c11bde4da89c705c226a2372d011110119fe2b4867e8d5f277c4f083cd13cd1a9e1e688188c7f211c31f88488d0f20cc41882e1106919fe2b5889a8ce72254170888a8cdb18dc4e8466790fa168c43441a18342225a332c4871e9118f6343895e8b6f16dc3f746378a8e26d22dbc54712c51226244848b137115261e187f4897308845da44578816320a229cb1315f90af66da8cb482c70f5c1a68d510c3105761588df90ec1051615880cb08a503960808eb8818f031c0a282bd02c605744b884570566127c6cd8c59020e40bc3f784b91b6e039225cc48b028e1a9a24fc1830fd9115e0a2894502bb0af40a280c702ba0af40b1814504ea3e5c3fb4163857a05140b189450fda103e816839687ab103c5e14163857a031c0a2816302bb0acc0ae83d482c70f540a381631335103e7b28bd882c7172c15889131b821bf433b8b4f02c50d6e134818306b50f564cf839f856609a415282cc857b05140638025073e0af44e989c7028e208c4598664857b0af436e897e873f05140638147139e18f40638145004a25fc08e82bd092a0fcc3c487870c160aa438d8bdf0c6a29142a68c3b1d0a365466f83e717c90af64e882bd139e274c4bf85ff13da167c07286e50dcd0af635789d2828b031c0a28ec50c2e257c24884a308ae0af42e9811d205209c44f68b690b5e0aa44588a431ac630ea15ec61712be115c1cf861712be04742488147057a0e64085840f07aa12e424f8809136e35941ee89ab1ab6270224fc5cb1bca38342d4880104ca36cc0a087dd01061ffa1eac18507a9103e76e83d58cce202215ec2bd07aa103c404898f1249103e08e84911ea612e438d82a90c16128c6f287070e162004250840f0ffe0fa428b8f4d1876385431b8aa717ce37341b18bdc881f1c6c1f982a9023a103c7278d9509ba069461d81db03f50f560c2870b0e0e202438d83f30552047424884a3093e1ffc6ca8766857b1c6c154811d09223b742ab872911de2024383859f0b76172c62387ff0892145c2f28697057a0f5440144a187e6388a1eac9bd1e9a0f547da8cf909b9115e3b68cfb0922128c30582a90c6616dc3b187650a9225f2202c685043d0e7e626880c86b70a943f5415d854a0ac45ec4145818e05740a2424f84ea04742e98973152e34ea0aec8fb012e061c0a3867f0fde1d4c3f341458faa22fc0ae81451016263c4934145828e051412785ff09161bdc2be87c30a8e061431186731b35093e0a38edd0dee1f0a0a2c14502f617fc24589f1100105ee0c288fc828b128c5b48f3f0ad205120aec7d5117e05744ea8de5101505762ff848b028e12840bd87b30b820e640728a610216386437386ef08ae35cc220866d0d5a26ac0ae8405188e093a0bdc147091a23f420f817b1011093e1ad89b682f70fcc251848d02f60e7c1578135197632cc2c9824e84bb09fc142825c873f122c0bd85a5055e03941cf86738dde041c33948bf901a263c49447d5930a260c3f98edd030a39a472e897912ee054c4bd476d930237943f946f78b56208c69780e48d5f0ac40bd4683869a2b922f0cc5d1c0501d6004819b00e9175e13081a906d30fcc3b642cb87861a0a0d4c5d704323602063c0c703520da468d88c1119e09a415582b30bc20b2a1b4c0c703520da446e463d8cce271a1b4c36912fd06a630b84a312be12440d48cfb1d8a352c39a873315c6236c2a4c10b0c160aa4458863314862bf42a9854d026a04a468a8d6319ad127e1f984a3063a145c71d8bea8353185c4af8d4b1d8a238c46f85cb0ad206a446d810b19b61a943578cf30cde18f20d4cec50552237c248854909720ef40d488d907ba1f420d4c8e30ad20e542bd8a41035223547f487d08353172c24f8517057a0c240d445499d8a06143e844538ade114a063c0c7004a) (ReplayFast.packedGroup 6 0x982354c3db0da11a8e63d8e6a8d330f3c6f846959ce61c2a343c93b1785081e02d8a271716081c5ec467386461fb2333c96318f50bee2dd82fa8ca3025c46d464f8b9a265a311c5cd133518160908604829304940a443578e760d5a093c42d024d168e29f8c5a8a7711ec36444e5823a37b208acf3f022912be219853a888717446b144298ba224ba02cc43100b10b5e1b182d6882f1c544a043278a4a0c9a17dc2fb082d107e80e86b087ff10fc49942d388fa265215dc3f311d5096e4548980849f08045d2412182420a941274121849e061c09082b70e860b4a127c24f04b6048430886e5054222a422184290a96159420f8e5d057612344bc897d02160ffa214cc3d083e0aec5d9848d077a0e642148de5136e27544d5810b0c45110e37681208853193c47043ff92f634c44bb42c79152260a12dc25b07fe062467d825b07fe347c0c481210c221b9421485cf1a5a152c25e82c707ba2af46b085f90b8a33744b444299a3e025c38686111b7e3974432886310da16a47f8851700ce22621ffd0030241096e09088a90f75093e30b865083432c8c0c0c1ff1641048635481210302096c3728895114e121c21484bd11fa0ef404b85ab049e222c339875b0d561a643e583dd1b16226a090c6a902410606153825a8243110c1ff812104b61b941508429097a23f467d8097095e13940c08cfb0f92068443744e5877a1efc44483dd0bfe0ea46c68884895f12f41de8cfb110620cc44987c10bfe0f7434a888c88871aa4127c25b0e1a048447d8ec5030e093c3dd4429830e096a1ffcd1b04b50ebe47b899885770f945d9425b8d521ef4626825b10e204840d087bc84b71ef4150887f075e1b9425741a1883e116c0c28e69094635ac4f6811d131e2d8a0c0c4870341048635482a10dca04843e38c4d030222420d0c2e1088216ac6bd83fe8303228c0d088a48243096c153825b11f6048412d86e50542025c214870d08861c3404b82bb0d46224a090c25b0dca060447e809708521c340908443912a229c7f8888a8243096c0c088fd012e10a4395870d0dca0a8409086a30e9510a63e581210f91096e12d84e50f79096e37282a10f7a3784438842902fe23f469c887f0956199c12d41a19cba068215dc8690b46110c15d8ccb0dce1bbc67986ad07fe3eec34341218b461d1c23b81870542048466582650dce33cc6e982af05a51d2e2be8893111a17fc15d87651c21120609988ae84b7031c43a887f10d212046bd825a8d471a8c4444333823a0ccc12f473d9152231a393cbdf00491b96372848f1cc6107c376c8a90fe51b963548e63091e107c3de46a9895619a615080c68907374c4c042bb89060aea311c5470c45199608e826d02790ebe4178dad075d1946154895e8c9f193c46b4623890e396c39386a908a21bb4311464f91aa237c7f888da8c1b15a473c454993222022257c4af10e913966f2882e89730d4c74d44af93de0ea21d7c82f10ea220439585470cca17fc43b86e50a921b9a1d4c5470cc90d866f089808577121c2be42678906310212dc8750e7a21ca107ce111005048624185a30886096a024c3cf1001008e011812100922e2c7718bef041e16145f5420f8242008c024874f17150126090802300b61f740248beb0b1e20c45f2404980b6008c3a489230e96048402484eb041e2f9410583cf07922fbc48e891f0a661404328834d09ba29ec68a81ff0dbe0e0c3068b9e841f20c43ee412180462b2c603812117d616145f789bd1b8d0486011804909d6301c5218a4514fd008e0908be5101e0484011804909d6083c0c98507037a07045b68bc304ce14e464c88a901820b6c26e82190971099e02d8b9f143a080459e8bd8841f0124090802300b629145218b8b04162fbc280802503fe2e7c0f18c61039a0ec41d786df040e2f641b089de8243008c02481211a262fbc02d820f13e104860118049171604840e88ae3117d04865c5804915ca008e1338beb112e2b2c3ea8c0704ce2fac5408acb148601246e3901f1b3231f409083a31552078c0118b6d03ae083472c8bd90d0209344fe86630cba12bc1be84e5207200241ed884f0cd1099e5658e3f171606f40e08bc316da371c10688c080b70ea402d8beb04ce193c771883484cf016c5f583a90092193c41a85a704ce0aec166464f95961f5456583a9009214cc286820d169a15da02dc3a90a0e016c3278c8d075206f40e089da8c9f2fbc1088aca80b72914521804900b6070416682b70dbd016e275805b14f90ea65c589e117160ea471f864f17d6225c1038b4d16b1193e02484eb0c9e1b7a1d4cb8b07522f941058bef101e012436f8207169b0adc5ec43a9809205c46038b8b169a3a9c0ea826513c2012429983a900d22d6469a86110c960abc1ea4b4d80922b964f08533075238ba3a6c00d00761d324edce211f510aee299850d0aee0aec2d343218642276a571c1e31955030629980c094fb3bfc00b8507198213ac0c985330eea3b9468a81b48c1b0fdc30689fd0c9529ee299850119fe15e41d8833e93fb129c14649db97c229f41928bda8d5f276c35749978b6217ca467c539032a34d4818488f874a026a411c32305cd154e217813e896b13cc44740638aa6265a024c9fd17da012457281bd10450146530901e80932b8c4fe8ae5009201442868cad056e3b32028c04915ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3a0f7c2a5003a373a0d8c2a5035e007416a82a300462f0c099821f15fa08e411e8b6d1ee62fc20d7c39f0f7505062e88fec823f379c09f40ad88720502035cba503fe2e3a02dc47108c20e2c0f78388803b01ac2cf81af003a068c13982a504ca09d41348ec5030602b47da8f67164e00dc5ef805b065606c2056c275035e00747628273030602b413482a517be047c30382ba8363211442388411ef23ada035c1af044e33bc24a8491054a0acc30589a5003a09cc03580ad023f025c08f81b0844f00740c183568367010c35141b1908a211c4208c57107d05563dd801f0fed0076134801c823f007c489401d854a09cc00e811f035e068c1328d1b1e9e3bcc1ea8bdf017640640d981e302aa0b241458227163505561688aab026a1edc0aa8afe803b06bc0d182730362201441d801d0fbd06c60d78273054a182c0d181b105922afc10882091abd06c677983a503623bf464e80150a1e0a6423684670cf62aec1088b38874b3bcc5668209171906ce3188f6703f906be0d98273054a06bc0c48d8704ea347c04b818904ca0e9468f809704ca0f0449e82691ef238321d2c82907490f062558206835f06cc0c381ae861b0c343fe42b786f2239a0d7c27303660d5c15b84ab035d0e9631f884a86b734d470b41af8f6e081c3f04015836206bc266801504390c3615887ce8367346c0d9826906b60c34435435b84ca0a9413981b304ea09a41ad8ef311560f541d289dd122d0e96151893e86b720b4438886f10da111c69b42078546031a0d9c8a906b6339415b8273054a24f442382a3040d004e00d8013001600640d9435b915209cc3ed827319ca0a940c180ad0a5a20ec48b890b05462cca1abc2a505a10c3606382a313390aee59b82bb16362a6c11342bb966e3d7457040db81b60eea15cc5d30d5506ce74e88ca829327744a541278d261aec67b900880f70f6c187807b0971037e1e78d551a9e4092054c6990751007e04b801f0152037c09381a3186236ec35c88b3104d049e06c8dbb0fad037e054801f012e209447c40a98152025c0858f290d6625ac2cf822b04ea30942fa8af7102e2eba054c09701b2007c0858c250f9d01ae13a806a803f007c04b80a901be042c6dd8f290d660a842cf81270c16251c4d280ad131a083c4c34127812e23346dd89a081bf025c085826903060acc04b801f1bfe30c2054c01f012e042c79486b312d60904115818304ea2c94588900b15bd007e04b801f0152036408586b30b522342054c18304d238b4322835b003e025c21f80d908fe23cc085840318aa1aec0548e1911522312054c4ad11c9007e00f82a713d5007e04b801f01b2234a035c1831781007e13a818300d640b479f89370ba6366c00c800d003e040405484290365036600e80499a362084376401d9a360c3400e83f3024e053408c8d1b095211fc25580df0c161254652804701b20d640a482b9101201242b484470b9616741578deb197230641d283ea8573125402383f302ee01fc6cb835682930d6424a860b07e6052437440d98c761a5406c872710021dec22140df803a049c31d8d1b01be1e3c26884d70e0e15dc6e886e50c1a30643bf83e10e261dea06cc495008e0fcc3749023021a0d5c400401d824e18ec68d80d9001e0074383811111fd083e0858658824f053431d8d1b095212ac0938dd10e0e354c2b480df01b2182c3f986ad194a23dc1f785411831049e31d8d1b08fe1f8c093877f0eee1c1c7618c370c1a3da435c412785720aec24a860b07e6346c3f184ab041e3b2c374812700860526086835702921fca107c60b07e601a408c84a908862be43ff83ed10123eac7c841278572136c15d8069029a346c3748127021a083c3f942bb9a361f8c31d811908fe037c3bf87770e0e1e3c761817712a61ae215cc63b1a3603643bf87830e0e3dac4b740d981b20aec6e882b88577346c3e1854911f10ae61e08d1b11e23b1c15d8265057226021e0cd1b078220243e186e70d910f0668d8c37188623c406182af130225ec226897681b3037c68d83c11ba21f0c085848301b21fca2cec0490ad2395206cc11911ee09c42e982bf04c20364359859f11923bdc2fb44838216374468d87ff0cb2374468d880102161acc2cf88ef00490f0606f84831a36200c3e1856f0b3a20041e088b512ba1fca2cecd1b100615bc3e1810b092e1fcc30588f7029216742bd8a0c8907346c08a8c3701860aec4b7897a841f04640bb8b4481bf037c68d820f09061e54221880c8907346c34a820f01be110c40489031015110e0a6811902ee052c4788d8301a230ca107cd1b01be083c186c80d11e22612107c20f1ba20c343e1420f9a360aec107880b11e2260a107cd1b12da083a15dcd1b0f8623c44be420f8576083c40442bb988623c4157848281af046425488f704e2174c15f8c6b01b2035c13080210576043c5b5430d9a3610fc6e88e191015049e254814d09261b54093811904e20afc2eb40df9a361a54186880b101a17fc151856901be1f0c3f983f30bfe053408c84a904e227b46b581a90886167c28a875f05a62004024841b0a8e33d2186c30d022a346c48446e79a461ffa372c3cf07921dfc05789b089cb24e40fe4115823205dc0a584a909ca2da408a46c98216377a040cebf16590026004801501010cae1958ae08d5b0fcc60846ab8576) (q (ReplayFast.packedGroup 6 0x62412887ef040e094414b869d0fde061c2e0879716a50a5e0c4865484a300940d181890c2e257c4a28097004a062415986691a8e062430b895f093e00920c4c097004a036405f88b70312025c01280bf04a21fbc481894b19c6025c01280bf031209443f789031296111c81586bb19a60a8c3ec8ce1020e007c2ea8e93024e250a128c025088e40ac35c8cf3034626cc4a54189804a02fc4a34097804a0a5c1b48189004a1ee468f87e719f638c425e80970e1a214c2af863d07ba0b846048855117209441cb806110bd0da60c487b910b60f5442c895f0fce0da47f88d1910a5062601287b903120a5a1cbc95f0596159c361809680e701cc7024297872e21620b3ce0b052e059a1eac025072f02fc42643698d3a025a0c3c1870049025e04b8024836706cc0f443198dca26d41e189be859b12547dc418f81b21c7a07cc1951ca5011e1f9811d1442177426884cf0982003c24a82cd031e3654704843d0a160c6402384131a0604d408681371b4200841b48e1f01f10da6338835da07630842c78c18808f04741f985dd031e10f428580471c1218ac1a5c421183e160c610418f892a0b3413682d1008e13fc1ae862b0696063c2808a2b0416297a0c7ca5b144a28ac52984df031e27cc09c8a1a86bb0b34209813514350b3608e83f3059a14441a5c50d035a198217dca3f05a7299411d8a24859b011c134c11d04bf1774047c26104f6097a023c11d07e6011c4a6808f04d20b3470487ae859b04741f982691442128c1cb87af039a140428e807d0fd20fb4526820b145109a60d68396811f09a4023c047092a023c2328634811f003c1f9811d0bba10f418c804709a2133c16681fd03ea023c6358020859b0fcc08e85dd087a0c642888e0909a2133c24a82d104da075403e82cd05a60434058860b09410b4e08e83f30bba10f418c8d9509a2133c00784951fca31ac05842cd823a0fcc288826d0bba097c5a58047051607e20f4cc0f0b0e163460e41b38b0a163c60a404787e60474510800f092a155c02382d10aba09b40d681b31b2a38247f281d51aea01f41f48810836728c40ff8a2a808f155c007811d092a0fcc02381e90366340c1668fc48367011c2ab85dd09a2133c007811d092a0fcc31381b3185e365421e8fe5063204347a18c2c836707a45188ee5034f081452f40478aae003c24a81f30366189c0238ee5092a003c2ab81f30366189c02384a307e6047451083fb034e0fac1f3807f063a28944fd89f300020b9c32d8a4b0cfa36f472c8a528367155c08e849507e6104c68181b3059b36542328632834f003c24a8627008e026652f8587149d011e1f9811d1442026c2ee84d1099e365421e84751fca0c6404c8838801f047424a83f3021e136c02386db1d4a069c169800f1442383c01186af16f608fc581400f801e043c17d84130b6600441668495034e0b52169c2cd034e043c20985b305f61254008800f05aa0fcc08e84951ea6011c26d8a2107ce06141f442cd892a0474214826984d200920d3c2a9115204840d3866910b10af606c80c6854b2204158882e834f009405fc931017e005c3f740bf8696005c05f801f0f71067e2ff879c82e7111c2d282a4817f005c2078905017e047413481730c2e005c25582b310ba0b3415e8db51eb21b140d384f1033e124c0418e38859b02fc169808304d2047430b82b310ba005c0b982cd03ae0a8429185bf198a0f542d289750152259205fc1730c2e0474134801706d20acc42e84ab057a36d47ac86c51eda069c278845908be124c05f87e507de2f34609835d0f6a306a1b4c1730c2e12ac16980171aae09a408e82b316962174166836907aa369c09981d70a4e25cc3f283ef16f608ec5e643d598022acc14183a984022eaa1b4c4ab1f1e04cc74987e507de3b3a109cc01172e084c5d542d3802e0e5a0c1c23b16a505ce0b9818284d712a40a68368830723b416983a9056611f40c1859f1652041c4ee869107a9060e135847d002e27741ea82a30d7615140838cd903061fc21d4c8ed05a623b42e9826b08fa005c462844305461ae435d86bd19e633dc3448a570752334420d8423117a167c6b88cc50bee0b7c45d851507a20ca2221c017095a1f3432288ba8853043c7e943d5802e12b43f8864512c10b4e00b882b08fa005c42f86e30dfa1ee4360864510a10a962ff82d282a304646bb401d82a207647094017854a0072004c01700110f4e2d882e2877722cc7f543a591661a921cfc47f1e150aee1dd80211e86326c15d42db8c5e01a41ed82da82ab0f6c78c401d82aa00744f443578fd61a9c409432b8ba2370a155c4951f6d06be23584651c1218220bcc1170d0905560d78ec5055605e40d7902f02a90b563048e9485a332247528f671a050aae0d7801d1c9905e60d7801d1c9a0aac0bc82d10f9d0b3e1e98682855706bc155801d059e0b546a482b50f9d0b560d782d519f60cac77587f6865706bc16a902f003e06bc77587ba85ab3524168c1af1d8a0b443fc87bb0fee107c3fe42d1834606ba164c25511d50aee0ec809c835f0e7c0d787fa8533133428d85d1121d09ce2e685f4846b39442fc4227846a2c2a0d8cc5d1936008414c821b0bc106be00e81b1035d07be03785e2836304840c382d4835f0e7c0f781b119ca081c0d741ef836206bc0f78ce501b2122c3fe85ff1e16) (ReplayFast.packedGroup 6 0x2acc1428287153609a42868d711f1207d40fd414f83120ab42a781ed03e21334309814f073a062415681f103da153c309814f099a124c02981e70aea0acc15a8597081a069c1c5847103f640ec0cb822117790ad60c482ad0a9e07b42aa849301ba2acc14282b51f1235c215ac0110c2613341a881f5147d0ace2668189055a153c0f881ed0c26053c2ba849303ce0dbc1bc8d710c260fcc2cb81a708ea09ce13f82b2829f124c090834d0d5a0a140a7814d156632841c583d70253062c1408b3080a7004402985010a6604a406e84eb165e1372094c01100a6140406e84eb0a66137462e8ed50baa04a4325899304fe09ec35685c11a2104a600880530a020374275853309ba17542fa801100a6140406e84eb0a6613742ea818918ba3b9476a8775055a07b409085971152192c4c9827f0c3218e41be81290256230c0999033162a099e6a9880682530664368852a80a704a42f6903100a6062426684eb0542099c15e87bd023205dc791426783120ab40f680531ee204a409085970b3e0d64266810701ba0ad41338c3f1986170418e8273015e0a02133c1210542188c29282bb018e227c450889d110e110413342bb857621a41ff888104ce21fa15dc44f1e520ffc4708e1911c50ad60c484cd0542330441e862304a2031a159c2b3178a08045cd42b383a608845de820517310a060c580808253014c7b884cd03120ab40f682e302522acc2cc85f51f7e33146f38bd084e72d943808bc683a72d5c1028b7e825313341398cc080a7062415681ed02522a6c02981d3156509462278f291159074e0088189055a03744f1850303ce1dac74b8fdb0816105c8188141170a0a0413f86ad03a5085e4f288ac83a7048415082c509520af423a8845108620fc1b7867f14cd014e0088129153613ac0c482ad03da079c06e84cb18ba074c14f846715663a5c7ed85ef021e014c64d8fd50a55014e008846708da043c64d811b00a6359a0e9c1291536062415681ed04fe074a10ac76b08ae3f6a0e9cab31fb6102c48881a7947e28941108a3a825300440c482ad01ba074c0d389e30a0e04a412f41a7802206240e9812109d60ab40f680dd0996156462e8537034e12647ed8ab3050a07d451e8a3f190907d6169847514c608ec51141a7802213ac2ac8537031203742658c5d02423f4415681ed03ce07c41f981a71566085c0fa818b13da043c1788fbf00da0b6c15d80eb03f60c645bd823b183507ee5cd820517a907d65598133050a0fcc1fd82a109520af447b847508121ef407581fb03ea2f1c5e6882314f107ee5ab8b8115422dd45bd8a770112139c33941f58476303455b8a8f18362eac27480890ce5069e090818f1efa17bc0c484eb055a079c094825d190a069c51841d383120ab40f681d3030607d47ed41839662060c58d41f58242063c0c482ad03da286c5988b1b122208841428b2c83a7004406e89e30a0e09a20d1c8a1056220da0cbca2316fa11d42c7836f16f5061e25283eb030e293a0c7c40b0931061e40d8187079220620c3c81b102903760c480dd20521e2a06ec18901ba063c0c4873303ea1e3c06e8191032e1c7c6dd86b10f061aec66981d30b3e068c0c341d38826041c6ac82a1146d061e0c4873301ba12ac3c987630b961c7c35886bd0d2e1ae463884470322064c0cb8da50bca099428a8afb0e920abc69581d302ca3c440998215030d07d60c480dd0e3e068c481879283bb2c6c596822f16a5037606e8189034722a43b140dd831203740908195032e1c7c0d18733057a0a8c3c7814d1c25068e0c481a30f1603746f2870683470624814415f83121e4a0aac6c70c3903760c4878681b73e4c01240b983ea0092034c8ef0049007e2608ea0803700440ca8e2a8023062400f801b092a004439d873480231be4390815f01b600443ca85cb003e006c24a82d900d21cb43bc87891a0611fc4ad401b8036062400882dd09aa133c263855903f601a429387790f2234a43be406985ba0554034401b85ba1e8c00f401185ba004406e87ac80230ad400b81a3003e0b6400884d50036131c0908d1f0f3e02e412882b283470b7406e87ad1d8a0ad206ec2dd056a02fc3b8401f81ba007c3c8801703ba1354263855b0e521d740d140dd8312037416e87a10f19037606e836909b20b74263801f0b7a13543be8559072d03760ee801f01ba07ea1b4c35903ba0b741ea871106d10f56263801f09aa156426c82dd0b7a0e5e00b875918510da616e878d0f0a3fc43bc41dd83ba062415a87211b761e1215ac2dd0f1907760c487888347136416e84c7003e16f43d38c28803f0b7415a836903461eb400f878c83470da415a81dd034606243c48735083e1e521b4c2b50e4a1c8405f871c856b068c39680db03bb0ad400b801b09aa0a9c30581dc856b0ad43c08788856b036439041a383461be20eec1dd056a325a16ec18905b90ace2b082b285bb01a425287028567135400d81dd02910a5e65e85f883f307e4012425180d20b6416e8d1683f71c2c0c4c0170049061e58f8b1d04422c320a4c1fb0049025e35a8b1a804b025c1288187004a0a5c8178188812f025c01280d9029202fc45b4149812e00940c3801f205e1fbc67280bf029106267258189012e009400f8944852f1fbc103809684a3009467281868313061c0128ce5012e0f044af4187812e))) (q (ReplayFast.packedGroup 6 0x289a00ac12d05d2079c00a818102e22bbc100820503fe080c57f8b0915da055c55c418183da04b417481e716ae080410281ff04062edc5bf8b5502ae2b0a0b8c1ed025a0ba40f3822d1732080410281ff04062edc5de8b87158e055e12685a6802b0ba40f381570c5613cc00a8c7e82af0ba40f38157002b09c413b801504f60eca0abc1ed025a0624143837d05d2079c06e815702e209b411782a904f613541d487b31a1a342c20a82ef1ee2132c76a83930bbe116433d8331097505c613c824702e1055e174812d03ce055c6868d0b082a104c22c846109ea0c0413d800d097205c612483b282af0624090828706fa062c09681ed03020aa40b881570f662c2a0b8c7b31701055e0f682e904da08bc1228a65151e055c24f89010e2e05c47d5415783e22adc174803101d63f3c56e8c0d02ae1cda1bec12d03da1342143c12d05d207b4097828702061342143c12d09b9065e09082668303065c41e412d825a041c17481e705420624136813519ce12d441e88ad13ca0804591412d85d204d409681e7050e1dac0c08df6861b18ac17480311ef906065918a1b12020602143c2e9026a04dc0f681f1055208bc1be827b050a0a1c58c8a9b198e385c7b88a1b09be03ec1868b3a86fb07b40ee422f9472288c1178a6285d30aa401a418d8b9e129c09084990c2234b413f8ddd2061029e0c483fd10f100c61bc83eb06b2079c0f681f103120ba42e087b3181a2eac5c08ab7031a022401886810cc6029a174c37d06f210441fd837906b207b409a8b1b05d22cfa272ca2505d2292a26fc37d18a513760f68096886b10d409d44d983ea0a7a263c13503b905560aa8b61098e2efa26acc0116de091457f44d19c6a2c6a267cb7b160608b45dc44c7848a2bd225ccf71122208747e144b58242248a257c8070792200a250c12100a5127e0f880f6823f09c42e9811d094e0b047e882610a1a0ae477d811f14590436086802083d305dc71e41b38366162c0f4448381b227420a0c07d01ed00960a08024803b007401242cd859a0092238cbb1004901d603a802485570aac01240f981f200920d8c1b10049119e636802480b7016c01240b18162009222bc4e500490ade15b80248027004c012435786ae009219dc33b0049113636e802486570cac012406380c60092221ce7700491106741802488531d14012442191620092139c273004906d60da8024881f153c01243ff8a9a00920f6c1ed0049066e0cd802483e307c401241eb83d60092154c2a9004907860f0802483cb079401240b7816e00920f3c1e70049078e0f1802483bf077c01241db83b600920fec1fd004907de0fb802487db1554012419d833a00920f9c1f3004902ce059802483b3076401243eb8aae009216acbdf004905061388d6b13da050427685af05a90fa616a8024816b02d401241af8a7e061a008c011035d09ae008826a8557004415542d580220b5207cc01101f105460088150836300440d840d78022035a058c01101610f560088eaa86b700441ad407b802201ea1cec01109710e5e00888ce8727004475841638022058a1b7c011072505d6008817486d300443074357802217821a8c011161d0cee0088ffa865700444f1431980221d7a031c01100c50bc60088d1485bb004425742db8022168a16cc0111b5d0b4e0088652859300446ea42bb802217a215ac011204d0ace0088c62855b00441a8427380223d0a134c0110c49097e0088e6e84a3004464d423b80223a3a066c011019908560088d9e842700444ac41fb802234d20fac01118b9074e0088c5e836b004461d418780221372010c0110041041600881370209053e4c1854712f1005e2db80170cd9021618e852a80ab004421a842f00aa326c634802080a71f8c4d483c7137d00d6029814f006a062415681ed1d21014e008814f09e6014c06e85b1010a14cc19584dc810b00d40c482ad03da3994433805307e600d40c482ad03da088c1428287010a3ce431c8a3f144a08e4507408582420624029814f0b6213cc01a82ad03da132c2ac8537030e340422c81b5010a062c7684085824207b40e983f305420af408c813f010a3f3415c4085824207b40e982230d0a00340428dd91075074e1f783571d9d021619d80851d9e14941ab41b5844604840da85f9052e368c6788b4701e23b4c3578ece836b230c09f8117023a1a120c3c4cb0312048401a82ad03da088c142814f09e6014c1f984071f1a10d42198187027e230c2fc414f806a062415681ed1b4d014e01a8189055a07b46d3822309e6408201ac14f00a6062415681ed03ce00d40da84b5046906d62e08ab304f6166454d82550f66084a0cbc12105420944491403583120ab40f68053029e065c2fc85c115660a141438035099a2a6c08e825f0a1a14445e7845b08d207d201ac189055a07b40a780530bf217045598101022200d40eb827b032e079c0e983f705c606d41d941d383da17e42e08ab30202044401a81d71bce2a6c08e8e6c832f10cc2fc85c105f5053e008814f00a6062415681ed03ce03742fd864f096a17e421985d31a2a2a6c29982730429053e0298189055a07b40f3814f1ee23df45598a9b1152065c3b48ed4832f2f3c17d8ab307e604740cb81d7026601f45a48808832f09ec0e9823b0592084a0a7c01103120ab40f681e701ba124c0a789e31d2e) (q (ReplayFast.packedGroup 6 0x37415a82d906d20b6c2928605188e399c0908089817207e47da8d7d00c100f635c822c806f00dc01e8089013a0a9c3fd409d806e00f43f98089817e0aa4405403d806e00f406c8071023e02a2038c1890fe500f601b87bd017e1eea01bc1210c7619a43e2402589220484012403383121c2200bc017006607ac00a87b1007900ce0198037007b29442c58a58806f10ac019801707e639141bc83430106322400b4033802e0cdc1f98e45032211a41fb845b191206240198215007a103c37a847103162862019c1e103c61ec200bc1910066005c01b842b1db20cf404481df0b8604840c4879b08da11ac23483f707f210b42178083034a13040388021013a029c09c8967053e0874646808e814f048405340a5838a17e2044c017006e02240418f86811300cc00b803703220fe40fc80710101005e0c4879b085e005c09f403d88da11ac1fb83f905360a7415f821c802f005c2158341016211ac22d8799007a078c3198ae908da11ac1fb83f90a6a2d7414e403d88560d0400b803303f20fdc27881c701f214641278278802f10ac1a0879b006602c418e83f3024200540ef8a2f048e154c3cc82a9049e3acc01e80bd0462138c1b18531002e02242be82d7119a0292127c27112e229742c18a58848f10bc0e3813e846327d44fc823113ed02f65058a55046228d201eca47141208c451940338ede00f4215803306821e942a94033810610ac76c833d01da02c405e8a2f032200cc0f58fb5048e093c12187aa849f080c500424784062812058c79b08d2116c058839107d60fcc1fb8fdb049e091c1ef80a787e6284c50b80a7140d093e3cd824707c206241ef818b08d2116c058839107ee00541f583f31fb61ef406c89d117a6271a058c19107f210ac217803d016201c41a0876f0f4a04fa123c46908b60e2459a838a8347048433481a2824730e409182c88477026c74580b8846b0b0c743422f8d961b4c34d86c1121a112c256422d88f62072103c03d0e9905460bb8150840306246f2419381ba08ea0c6c1930319058e0ca8162803b0aa400e41f19d3a0d5a0e1c1891869059e065856f02cd06be0fa8355030d065e22f8dfa816f02dc0cb41998f7a081c4054197833607f20c7c0d9107906360458057004105e6128829c82e721f406c89ce82c714040d7413d823a09c42e987d2824f25fc06c88608153005406e8189015218444548861130204f409388cd073225e41f984db0926058c3f940a988fa0a840b980d9119a0e640bc89d711be17fc05489b7031a1aec25984ad079226ac16789c0831b11f4310417981b2048415089030d2616944c286bb0a8a041c695892882e70a8443e8173110104f60c4886112f6062406c88c7054204f44c084470d621f642d289190d721aec35e8451084a109c34d8cf70d2e0e842f285810c3d04f60c480d90196231a08fc9ed021301540c4811f0552079a03acb27066a04fa035c01501ba09cc0fb405580d6015413b80751ad603f63428b1316bd02060ec802080eb0154035801500ea13ec0cd81ef1be615fc06e82a904a217e411a840b05b901d6035808080ab01ac02a85f10bde01d4589811d12a2070c04740758be204f4332817880ab17c4035805502863b64111405581ba146c29081f50a4a17c40358e4900aa102c03a808181022cc203ac19b1db2044407e86f280ab0054090818900aa065c5988b4305020fbc0f58d2480ab07bc06e810900fa1cc408b833b00ea0152035c1210312062c13b806b0ba60474595818d031e1dbc0f8418f831204840c5806b165606342928e490a36148408e85d304ee005406e819908620804154825d011e07d40f883bf016a063c23a83ab0417082c2c3858d184d082e60b8583183108060c48121031601ac2e9818d023a09dc07781f1802a31cc04781bd03ed0666090811d031610f422c8463094a128452780ef1bb5063603585d30c8d050613b8a4103e101ae0c48121031609dc03a807d00d6050410081df05060acc1118dc90b62322a0a0c06b0552062409082770e2a062c03a807d002a03742538d2d0c22173c2a5827f0bf2207c2bc826907ea16c40cc875103d605041eb818c828305041c6892a80d70aa40c4812104ee1c540c5807d01ba130c269861503b6381c2e28201094e34b41b485cf04fe15c42fc881f03320c642508aa707ce01aa100c1890242062c03e8277002a0b1410582a50cd2080407583270ece0f441274201841a0804562420b97f62e8c2c68bf901d6080c56641f1853206da0f6c2770bed079e41e84b5124e22b44ee892883432e0c1058ba6833f1f0c3ff82e1100106060fd903082e309e409b81d0825b220443f887510f6067c43b410380ba3a32017c2bd10790056017801502420624081817701471ef406c8806805f005409681e703da0a840c4817106fe0af43de815509e600bc26785870302028c5bf41818a6615dc2bd8ed5062a24d2051ca15045a2ef2017c1ed025a055427982a1057a05c417481e703e20c342f880a3030200bc58285851611060674c8b7c81470e9c2bd89351da900be017822d17322a945dd8089014639620b8c62b02a905be5be8b05048a308a0abc0a314e5040e00a812d05d207b4268803182060a1413d816e802b04b417481e703da04840c480150272025c0ab827700fa020c0cb8b4300620fba0abc1a10492) (ReplayFast.packedGroup 6 0x5c448080d680bf313c756405984ca0164018826500b224240338079023a01d411180a3082218b402f40a3823a04fc66c812101ba13e42038c7f0c56028c45482bd03163d540788481069e11c203cc05900ce029c6648da680cf01e403340a780b2048408389251246111c05280f51159019e0908067124632bc490405f921222a433480a9124d01665e180591212047402f807517e208f457e8a030d0e249202fc05917862db411c805e80b32f0c02c80a717e217d4112823d0b9a2ed454d8afc814f029c5b68f67164e003420240a7844208e42298bb480b32f0c4f6811d00ea2db411c805880bf017c063808f9152242202fc0d9124a314445640598ba622a415e80c71486291408e87d3055e085a02ac0410f4900ee5eb824315ed00d66c284691be900c602f80310212029a018c0311a3600ea018c2a900620464254803500be03742e98d6b04e22a5c27683f31c1207d402c808e806300d402f811502ee00c407e4035806a09d4138805480f3042c4904035806a01e404e40a7806a02760c4890880f301e402f8115021101e60c4805f006a048403c8d09164e04a471e8121014d01e60c4805f006a0cd409080a50251017e0c4805e80df131c559405f93da015601a890880770484093403584ee00d401d85fb199e04fc0e48da68077062401d807d00aa23a401b403b806a391c08c8054806b0aa401d85cd0ba62a6c219842d004a09dc06e8035026601e4037825100be17bc7bb901b09f6102c0d7810080bf09dc2fd81c9156500d601d85cd0ba62a6c2e7802504ee03740908e4101a217ec01a8521031203e45598041037a02740c5805f01d6082c2bd82c501a6039202fc18904ee17ec29085cd004a03e406e843700be0a3c072409d83120272068c2770076173c0c4809d00a900ee13b85f50076062402a8e1b013b07a401b403b807609dc15480350bea0374099807900de027412881f704fa367402a403b84ee03742fa803b01a204cc037812b04a2043c045816d00a9043e068813304ee17d409582a90bf2037401d806f04a2148401281f5006a381c40f816700aa12a40b6836f06e2321c10540d184ee17e429080dd004a0aa42fa80d1030e16c40f58055039a06a40a040d1807609dc2fc852101ba009415481f50bea381c269864d08160aec0f58055039a12a4068826b185e30b2082c5b30b76061a080c1ef0219039612884d881af03cc3f940d1829a046406e817701a2052c621815106a209ec082405991ee0afc2e98271029a046425483f318ca0ae402c80d70816348203dc57b183101ae0bd801500f62acc141806b01ca07da035c1210312060403d8ab305060bec0bd8015054201ac54d8101031e0af443041018b3213141f9810101ba07dc139811b1f2a3eaa035c18100f62acc0bd806b04aa043c4788183031204cc0e681e6821f0b8c559827b0202062406e81210542063c1d782bd021e0f542bd87a90cfe12bc60c406b85c62acc13d828302f6040400a8189024201ac0c783af024a0984087818d03ed063e0c5818280d72acc13d828302f6040417d83f3023a3e9421e805d00d50436087810c80f706042768c7f02f617041fd85ed1efe25047038cc312aa32fc18e818f034e00540c480dd024215dc0cc8d81050201ec199820a8333069c0418fd51b91063e5b282e7178d06060bd80dd094e184466e818f156613b466185c11efe17b44aa85bf08160d6c0c0899304fe3d8418782ad02560e8c19f418f820209ec793864a82f7369c2768015044631fc316842082cf01f473a4139834208140ff8b92823f047c644406790fa019c4e44103820610f208fc52518f10326090887b015221fa062c121139e02a44ea406782420a840b9806711bd028e2dd85b3008e061a033cf29139d00ce0798036804b09dc38a4005800a1baa008cfc908e9001e00387c30022201c40680370e0e1ef4051818b08fe1f4401288091d6a111c35d86bd0fe6334c34b8c6b1206202c24a860b001e011c38d86330b3e36941328cd90fba041c0f78ee70042027c0ec81b503f100963f98011100e1ef440680a30fa2001c3e1844d13ba202a003c011100e30c435d8c55087e11e4406870500661ef4051810b0fa20c7c3598401005a16b40a38c310d7231c423c82b11a9a11cc788894f0192031430186010ada001a008c4ab0332004408f87c280231c1c0b380110ffe00943f9401182ce04e440180370e0e1fcc4f68d6b023a167c2da85150022019c221880082cf203440480a30fa21ef41d28cda8273047c24884a3006e1c1c7e582570aa2067c52487f313da35ac08e85af0b6a38241f4411f823e00dc30582cd0e0e0aac02387f2823f12ac0cc40bf8562059a051c0a31ade1fca05ec1fb0c91029e0c580a5831e248a01bc0371019027676c80a480c301844548ce50fe501860bd8e5d0c223134030854b1326007c2e240898d420e82030c5cf2062048406e80611ac202743028edd1cce029c0448061013a14fc2808e5d0af1029e2e781c70a3614843088d2d01720b6c1b4409d9ac2018406e8121013a071c28d852106d2029c058c53f0a6602e2053c0dd00c2027428d852106d20b646b081c70c0a048413485791a22095c1458e670171027604e8d6100c2048413886110a9633746488cff1372130c26281fd0af2095c1038456813b173c030851f0a32)))) (q (q (ReplayFast.packedGroup 6 0x7d60c488dc83e7062446341f183120b120f7c18913a5038e07180ba82032fcc1918bf881af062406b810104320b120f5c1d1011d05260a48c1a83d30fcc00b8c78824f062409341e580fe014a0f0c34500a5077e041805282e7190c320841b1cbd02fe1e28b40811302fc22a808880e70624404807311be0d840b941d3828e11fc1968161083a1094721824a80e7062403981eb1e12275c0f2887d028e022606580bf0ec20574228867508460222039c189101239740c481ef11be074c03981df1b621ae445981e880e706240e981ef11be202443e878b073207c402981f303be11fc25989810d7201cc0f041f3831220240f8805307b636e41cc407387b60c3c03985db073907c60c48399130222a40c48809188a077c22281d310fa11fc12586b903de237c0f0c8b313ad074e0e983bd03122ecc40441d383a6014c1e881de83a706241de880910fa1e2c18781f103be11fc1e781d30736078403f8d8f015e1aec19f85010732315416f84ef087e10042948d43130107c60c483bd101236e40f88fcb091e1a2a0f8c189077a20246b2830f00ee0cfc022803f05da0bcc22e84910eae3b540a541ef83122024395817283d7062412d41e984b6275a0f3cc4700a507960c489c083c306243c5822d18621c8c40481d3073202bc02941df8312273a0e9c189136d069e1a681458eae014a054c189200502961e383090a2e11242e3856b0d3e1a6c34486cb0652335416f854308cd02760ad812b09ee1562033cd1300cd014e0c487ff00a6027462689ac813b062404e88730782014a04ec189201d014e0c48977031222a44d780a911aa0274439876700a617f41cf40538312027405488d510e611fc3bb88b30d7212cc61883bd00a6099c0d389a7069a1ab426d8e8104a102760c489a8811f02744548189107a023c05288ad124624a40e9890903120ac41cf845108fe04742e988b30d7230c425889210832106c222814512363d8448f41d38312023c05288ad124620f4494841f1249023e0c487dd189a3b740c48927123a2ecc0c4808f03a60f941ee891b02a6247a047c1891252062404741d3831220f2084c189090621fa054c1890151031606281088387070c03740c5848a03120dfc189037d072e5dd8229160900ee01d8237044d070e120823f161501be5c0806f04862baa0dfc18b015506f60c489828363047408b821c835f062443a80d9136906a60538c81076d069e0c489a2834b06244bf41a3813e052a004c00906410686004898a8023002400840b1801202c205bc009016d067e004823a832f00240cb4179801205e206dc00901b5066600482aa831f00240d8418d80120ada0c1c0090529004e004801283030024343417b801207c20bac0090c0d05c6004821e82db00247b14167801210a20adc00903f1055e004873e82a30024335414b801207f20a4c00907e105060048e9c82670024119412b801207ca094c009142104960048ae6824300240e9411b80122e2208cc0090c6504560048634821f00245f1410d80122fa205cc009017104260048afc8203002414d40fd80122f82072c0091591035e004829c81a300245ce40c980122faa062c00917e102ae0048b36815326a406c8872814f0d3471b40a3801207cc1c080b880470024011407980122bca037c00916d901b6161817480d707ec68740678012143439c87530291017e18e8e4880b300245f64037801218c2019ce890575005631c900c8013005401988f10011005600a80318312218200ac00905420af4004882100650026018818900120aa406440098312048400482a11ffa031a004c1890152002415488e08013005435886bb18aa336c35e86970152111c004818902420a8407a81070552272c163898313b234ac2e58c8900b234ca00ac189002900260c48009002b0aa40624009802a0624019800902420a840fb809f016a0aa401b88e111ba235c223805f1e9500de0c4848902420a840a3815b19a619bc35d86f10d62274431b85a50c3d00ce0c486ed006d00be2c68c2880130aa40c4806f04fa00c42e081d90506037401988a9005e0434033800904da079a004c06b050609f4019802f01ba062403780310b820764086806703be0484004812880d70a0c13e8033005e03740c4806f006217040ec810d00ce22a40ef8121026a062c03681e680cf23dc6738057026a0962017c03311520a0c0ef81890542088c136802f03120a0c01981df044609b445481e68067029c0c4803100de17044a0806719d201ac13c80a300f2072c14482831b560fcc1fd81d903be00540f280dd026a32840868033196e296c4fd84e506c6292a053c27d031200c4033828303be0a845db80a7057a070c3de40a78312068c054898281470624018806f0b8225040338ce900d609e41f9828303be07940df81b70236015c02e8033087a04d47d14079831200c4035827903be05c438b80a280d7062403780311282077c0358f771211019e0c4806f04fa077c70b8c490bda019c055890880cf0624037827d1c2e17b421d80310b820fcc0ef81e500ce01e4051c28303be025a03cc1db04fa31240c4806f006225042bc85c11c2e17540ef81e507e610ec2f68067197611dc22e827904ca172421b84a70b3e048438b80c512020ed41de8e5712fd01d6015815680df077c141806f02a9019e2538135026e) (q (ReplayFast.packedGroup 6 0x1a6c679820d1e61012600988a9009102be2928052815722a40f74049811607bc02488f10025012602481f4814b088411180d913ba1942049c1af04c1024602983e5000d022e0478007131e004a044cc4718320f1c029407d9ade004a03cc8a9002501de03e8006809315bc04440138116090c00981a5024e01e40f98239007b22cc01e4013811601240098491000e01dc29781f281170124009808b09223594003408b8092004c0d2812708fe07cc0418227061e01e411c822d079e1aec35f868d0d9e001c1ed807f1b1e0cfc28a82df0032022c06183b91bea15941a3859106ce150c0d1408b8026049c0f981a500f208e4003822d0d7a1a5c35d8cd3079e127426482af083a109c666808b00e501e60d2812703e6020c11380130882001a024c0070026313403c804903e6051c0298013034a020c2228723044e1ae435d86bd088231c4669869704720244039808b084e253c106816081231684107885680f301240f980530486001c03b83bb034901de12182b1028e01dc1f183dd0472089c0b480cb084e1c6203bce0f002501260098d4b024d004e0848013024e001c0bf872b044e01dc0248d19047101de0098127000e1cac113856b02fe08f46bc83e504720f0c4a4872b02fe0b0c0ab80791a4e05f4066859b0872007c0b180771c510126029804902a6090a01ac3df00a5004e0038013012602440f98109014a06140d2808313ba089c12185cf01561ae46388165129e030c0898034815708f4618822d10ae02bc11c40a582120a8c055401383e6004c12381a48027024c03981f30212020c2238227000e004c18783db00fe030c19f83b518963e246c98238812702440f981090916014c04981a5088a0f4425f8427014a01cc2d286e0814b07cc0848093034a024402983d1088a12fc0898007011e03840838d3e8127014c003809103e6051c0848093044e15ac2e383c7122a0294350842700e61bec52b80610485024e0298007012207cc1ee8edd04720f34049814f03e2090c5fa8569099632045fb40a58ad6195c0528238812302440f982b10486024e0308246812307cc1588243055e06946248007012614540038083044e363c02984450121024e2b28109047a069406f82390126111421f8053015e215a049c1a501230834009c47f09621ae46388007021227741218083044e08f46f4816502260abc624857300260ef41e883cf00a608e403f830f06a6363c7d7833f05da13bc0c740138ae61594308847f09621afc367823d011e004c04880df0b2208e42a180b5069a0f5c05b814b1d02070a048c07d094a14546c780530a2e01cc2e78e470de609dc6ba81d70f36040a045c083044e022c046c5150a2e363c029408b88fe051c0ac4083879215ac06581d2803b03dc0034019806e01147228c7b09fa34740418d0b0b66064400c813f175a045c0d8801c803300dc02281e91c8a31ec27e8d1d0106024c00c84650229006601b8191008a13f40f48e4518f6347416880831a16024c08c801902da056c2d9849b0dd2023429f8dfd0115023601b804509fa07a47228c7b1a3a020c68580930e1e0d2a045c2630209006600c808b01c5006609782d10372342c38780930dd20644792808d0032066465380ef017502360108273011a024412e8ca503260c4473d85090695046601b80451c8a31ec27e8d1d01060b4424d8d0b03223cd46cb8685003b0074010401b82b6006c07940939a1616cc168819107fe2cd431381b5042a0c4408c84351e6a365c683814301e600840dc80931e5a144a08ccd0b0b6606440da82d10622189c0f18119025e08640bb81828433129c2ec843c82ef05dc00341838c4e126c0f88182823304fc5d681b102f1020e02284fd1a3a14f408c4037807200dc0418dcc806f00dc6f780838106023a08cc60b0231081660983251805080660f8a8b064a30220dec2330792085a0c4c4ab021207f4047807d0546008a0aec1071656023a084c18904ce0a6410f810904aa05741dd805282bb081414c821f021209540c4826702ba4074815415d840a0a6410f810904aa062413381bd023a08042e98147083610fc0ae82570431039e07380068533001c047898f0379080600381890532087c03982670ad2080412a817f0e561a3a14cc18904ce01cc10280d908fe095480e8eb484af3d8412b429587b2014a147c185000d070e0ce818e818b2a441048a9880df01bc0e180c4828305040c7410182022a0a144c1d7011d073e0e7808e850f2a241918c0485030a0402c428594de2b441928ad685070d0402942818b06162c086427f829613cc13a427d85a6001a079c0f3000d09ee2c68583021d00261a2800900a509e61a1805284eb052c7c2812a80e30c3c029400780e2001a135c27700e501c64548070809f013c01c818e8313062416340078312001a134c1890e79099e0c489d8825b062409642618312235a0a7c189029d09760c48eec84b7062415242598312238a12bc189138509560c488e0849f0624306424b83121bda123c1890ed9062e0c4818a848b062439942438312261211ec1890ec508ee0c489ba847306244bc4233831221da118c189138908a60c488d8844f06244bd4225831226fa111c189139908860c489c6843f06244e842198312272a10bc18910f5081e0c48874840b062443f41fd831222020fcc189105d) (ReplayFast.packedGroup 6 0x17ec28d811f02b6005631180f8800700041de80690036006408482df00e616940a784471d3e1aec35e8c551ad223d4045810e80030064084800300e616940008015005e306a001c0151912000c0ef80af02b210dc13c4003991209dc00d800100b213f402280c70926000c2698032800713f4311804680030054034801b06b213f400c8c8903222cd42078001000609dc17885f48007042403985a518360f440a740018212077c01080730b4a2a3c55b80011c66000a010c2f102b1005627e8045003232240f4819100422cd401285c1018e047c520901b04ee077c13c8595003a10c4050825f0029009600d8021081e13f464480950b6200940234095881a006c0458069003201cc7b9894113ce145c0be81cb0045008600c80ff0b82164c7b9801b02fa124c02281e90042025465b80b50039025623180b5071d008605a8191070a025401040ff8036011427e80ff018e124c2d88033816a00ca07fcc8904ee006c02c8045003207a404581df015e406c08582790b2a10c4050811101fe0dd40d98c6102b500ce02c8033071d01a6089801a80670d3c023401b808a13f47228907024212340b4801b1a1604d4091401b991205a413b8e450242123427e8045120e077c00c81910a7a0bd4034813b00663df400d406983d213f402289070242128c644816904ee00642c98e45091a19ec03484b682d304843338c8909fa0114483817b0a7a05a42fd807282d3006408485a5191213f40228e45120e04840bd853d03d236e40c08bd7052a01a4018816913fe15ea0bdc1df093600c2090cc8909fa011448381df024201cc05782770bf614f414b4121803204242d28c8909fa011448381df0322053c09f803104da126c29e82e30242075404983cf183504860d581ad04a203e4090825302f5006616a801882fb01dc64440a9812236e2010cdab004102560ad80950039004e00980a882e7004c0de4075802601d2096c013025905b6009884882cb004c65140038026000a0b0c013046500c60098030821f004c43440fd802607f206ec01303f102de07e8585021d016600982d50212133426080590b8a25042e881650a36381c06e81b3016e159428580b5071a056c605808b03b208cc1b7857b03f20184065821708fa02fa02cc059029302d40a54059829214042828dcb02ca071c02c816102d3004c01882371fa219fc615414983660b5408485090be601cc2d28149184616246144165816a0e34644814a82c32f242c68bca80372c1c09d8117003504a6145812880b309ec02c415f87860d241b286b70d1a0c1c366901304f105761a68d8907da0e2c01c80c682b302bc0f6415786f2241a0a9c5010109053e009821680a713d4029414781720e1c095413f8026081a09ec01304b504be0388079014900d601a84b681f70d3407d41238122158a08cc0f71b79045607a827d0039044e1478e30821701c413c410784f23cec05240fb80e20ed2003c0fb000d01f603e800680f301e4003410383ca001a05ac0b5000d03de1f1800681eb0f5c00340f187ba001a075c0eb000d03be077800681d303a400340ed81e2001a071c0ed000d03860bf800681a7034c00340d581aa001a059c0b3000d033e067800681bf121c713406b832a01aa06bc61301ad01b60a6806c81b3065409140cd863a0bf2063c31d060502ee18e82fe81570c742964053867a014a052c33f00a5024e19b8052811b0ce4029408b85d6014a03fc2ed00a501f61f0805280f30f6c0294069865e014a024c31300a5011e06e8186802f08145434013802601a400b807d00fe0f4c2e9804702120a8c1f9804904521294122808b03ea04741388d8500a6111404682c100f216e409e408d82123f8c35d8cf704b22624668407f802e01f40238109011607d400980731152240c12c404780d2005c03e8245008e004a034c01700fa1944034801700fa1944085808b03ea39fc084406980fe005c03e810b011607d4359859f00d101fe00b807d0216022c0fa80130126083c35980530b3e16a40398cb1011d01e61098fd0802f022c00980790156005c20d841d056224b200bc013011a09c42e9863b00f2047405d808b018e0a8c084844d074a08840858485018e0a8c08484030802167c03f824100d2092c6c28017143d0236158863b00f202ec03985cb1166370436b86fd000e19dc046894f083a17942f5807f846e031a03cc07900fe107c039407f80f2004c08e80bb0ba60eec45980530d723d84618844e80f301e400980cd0ba601fc084811d0176051c045807d05460c2c0528f6100a60364222818b1d5e03d2066c07f0212022c03e80cd054606fa066c07f00e6033408440d980fe0622066c44700260a8c0ae80f480ff004c03c815f00fe09c40398dbb01b101fe03f80cd00e5036611180478c16011a066c6b10d76315403c815f0026182c66d8223008f011c57c819880ff001c03c80bb00261104226823b0026047405d8223041e014c7aa807f0d16010c35440bb8092022c112847f00f208c415880bb129e107480e84b0817731c433c86b90dfe093c0b9407d80fa001c02480d9044a39f40094083849e1a3a024c0070176012404180d904d102ee02480d901060f242b583950af6096405d8053019a098429d8f81041a3dba066c3e1183102ee024808301b209641e4847f0ad60c2476180bf0d72))) (q (q (ReplayFast.packedGroup 6 0xc0834045800609fa020c00304e900ee001809c8073000c096403780062ba201ac003099500ce0018f708063000c7be402f80063dea012c0031da9008e001813e80430abc6b6813c803f000c3a0401191ee00c2007c0490505001e1928a688007001c00183eb092e02d400581a08007000c00380f50106001c07b807d01ea04240018161029e003c23e80bf0186032c11a80dc80070084003807d0006023c0ce851700e603bc06d801101da002c00f840f05e2191a00fc58b0401000e010800701de036c075801101ee03d403e83bd004600940f182d50212007c0ec85830c3605840a78003011e02fc0cd80cb00da0372012c00700fa03d407b80ef02b6150c1de8161029e003c117859080470394011820301a1008e0f182811b32082408d4021800e01f400880ed01d6002c05180f503d63664142821115e1007e007816105ca053a00ac00d011d004600380f50022150c28a80f7077a01f41f58109029e364435f86cf001e1642008c00701ea02d40ad899f02960044005875501ee01f416a80151e72023c0a58ed902b6267c0e3854b004600ec1278e0102e22f5200ac10909e201cc0558ca90b4a33740e380148023001c00580b50eaa03d403e82d502120524278804100aa056c4cf903f002201cc65485a519ba005620b824f1855004600380f5008240fc28d879b133e015427881910a9600541278de70222297c0ed81170065001e37a801f000e02d406d80350042082c008809900720d741c18373076e00bc6e580cf000210e4215831502560a340278ca9010a05040218e468043001c00f80b501b600d42bd8b2f1dca009400081a907620cac1c180c10dbe073c0f5850902ba0fcc098401f800e02d401a838d081e00dc00f857b0aee029c06a808f027a01dc080401f800e007c01b8045027a008200fc037000e02d4247801f071604f41a6857b049e2ffa01bc0b500ae001c01b812b008e128c247828d069a15ec127808902c1011e05a803702560e341f68057000e00d402381f10516016c1ae80391b960c54654808504ee0164099405b823a15ec5108166808f001c05a80450af6059c06a80a6808b001c01a803901aa0eda01cc24f0072306201bc0b5071a0fb42078057000e00d40f1805b022601a436f8099006e3b64031403783e2035c08e8e09008d007e0708d7e800f02d401286f5006e078c003835d003e01dc047401f803a29840f54007816a009401b81e301b60fb420781fb006a011403b8397003e1dd4003404582a640c2003c4a7003a001c1d88a610cf6073201bc0b5004a0fb420780db006a04ac000846f017a01a40a98501003e00dc0cd832b069a00bc022811480d30004047814f07a22e9400b81ff03762e3a022c21b02f100d605a802500d20e0c01a806b0c2201ac05a8025008a0fb420780db017901ae02281a7049e05cc60c4069808a069c05a802507da103c06d846f03ce02f4127817300f5018e00e816b000d011605a802507da036c02280fb069a01c406980cf0206017c13c8001028e01fc1c185010eea1b7c4fe8140808b02d400f808f03be07840008eef028d007e00f89930a02058c3b980450719017e08180a480af116c234838a804b00941c64045800207da01cc3c707a2089201bc50103920212019c2f10a3602bc18d843c805f0c5c06983b4804b00040a5402197fe161c5fc401189ea13bc0d9400f8ad60582006c26f0061002e047800d00f2024c046800103a2002c05c8d990695002e00884f9001a01f4000808d00f2003c04981d10016325475380211daa14cc28681048043003400780931ee9002e27c800b007e067c095814b01e609fc6cc8bfd0a7231dc313862900d605341278a5d08e90046006808d0002024c0eb81d1001e01e403e801109a2008401780b8804307741828249153605d47b840118256052c079809b09ea31dc5fe805704ea339c305814d036e32942668e6102520552007c00101de003403e802101d601e4049808d0296036c09581eb1b32018c1278c21151a2dfc56d803315690036000801101de052c01b8043031a13d40668021001a05d40a8800f0439004602f8073008a000428b80110102241c6de84f902dd0046000818d007e00040a580111de2129401c803f00d2011400084f5019a009407983f3092a223c149815080d30004034808a80bf000402f806f011700dc05c406f80be0004034c03f0255017e022800100be01a417c82f700de0b54810815080d3017c01f80450002052c27a80250dd2033202fc001008a017c0a88d9b0d0a134202fc05f012e0a2c696806880bf03641458dc4808b01140218377081202ea022c043010236f402f80371c3a004400081090296038c144808f04ee01cc0228022810300040c64069827a2cea022c51712ad00de27a81568067021c0b64011800201140c680370022052c05c80f101660464077803280230114000818d0922128c27a8907019a002c01f804307e604ac659862702a20a4414580f1002101662b480fc808b00040c6802509ea13bc0a580b901e20084071803383d600be6cc857e804b241c01f8274804303bc0a584f504e9006e07e813f0596058200cc0b70b1e161c08640038af60d2a000cc89008a064400d800106f20dec001801900fa01dc02f815b1a8a391c08b8080803332240018277003600041bd837909fa) (ReplayFast.packedGroup 5 0x53c6c88e9f00f210646d48160801331f400280090482008c54e8b7706be2dc2004c0090249000e09580030212003c2d580150066001c011810f029e0f3c00584151a0604dc0f58197193e2a6a004c1370011002e00584f5004a00641208b788007042400785a500e616ac0038061021e000c78f803f0016007c00d4015801e00d4084803709d6135c29c8533002a005e2d28072802b0da402c8ba9011e07fc0e08b94801f003c047801509d6071c0204015811e003c0038015000a00ec0958533037204e200ac0071845003e04781090046121c00780150d7600741de83cd02e6077c00d801703c100760a78de304d5003e0118007001e0f3460d809f0a860f341b6800b1e3e043a007c01718fa00d4003800f0ee60094038829500a5003e09c8ba1049a3d5c0db805d004e003a00bc0150db2099428a85e700e602bc0474015805e31f404f8cf70d1a150c08480070046037c00a83bd079a0b7c08181e1006e02c409c872f17410056243836a800f001c00a84ed002e25046544017800e005c0e38045013e167c1328515002a01cc2f386d90b8202a40848023029e151c1e780de802f00547c18007811e00540848073000e00c400b80e300160074014834a803b042400e8078805300547bf89410af1005e0d985650046151c2438b6703be078416f827902be01c40b04007802a023c0188045000206e40e28f7f0076250408480230a8e0d2c5c880070ea6005a013c00b04f1007610085470045001e00381e10b1e1634143401784122b62003c01703c1001663e858f0b0a00a42708005003a2ac455a800b155a08241068aa31556366480f850d058201e47ab8006803b021c03a4005800a007407680e9157d001600e800b0a2a00ac1428c7d0b0a00a400e800b0056001403c8d9914de138463a80270d0219740248065009a2a4a002c51514da2b3c56a8a95000a05b2015c58503c6145402580eb16a1007601484e10b0a31f42c78515005a00740288e5900561a0432e80550092013c54240558b1e145400b80290b0a31f400e858f0a2a007c021804f003208fc580405198fa163c28a804f155d00b62c7802d15a500a60f1858f00522dea016c0e7168500a601480ed03c62c6a014c1e3005200b40058a77064a2dd2025cd1303d500b62c28c7d03c6163c28a802c8053161463e81e30b1e1454014802d803a013c5bc40298b0a31f40f18515001601e4028802d1b3200a4535820914e100a60148ac30096196c32f8165018900b62c28b7314ea2b0454f802d009638cc0b2405183c603ac0f58067162d013e0f1805103d501263fa8074803713d47c480250289000e001801a808f)) (q (ReplayFast.packedGroup 3 0x6002863b00b2042400085ff000e0084147800b020602440918143015a017c02180468017008c14783ad02c203c425e4007804604242ff863b029e00e400383cb0d7233cc67e80dd01aa0042003c103000d00266738126800f008c03c812f0036364a002c28f19f5000e00980fc8003000408480070046151c047800d00e616946144001801e04240028003000213dc0078109000e10547cf85a504d5000e00180150192023c0078015000600cc084801704de0494120822b15362d6a002c5ab021d000e2c28015001e0424003800318fa010427a85430b5600241de80050b221b2c369869b0d820ef4011810f1e3e) (ReplayFast.packedGroup 0 0x3004600040a78005007a0372002c1770012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23984 : (runProg 6 (evenMask 217) (s23984,get4 s23984 0) p23984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h26 h27 h56 h64 h76 h78 h87 h90 h93 h108 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u88 := (R u24 Z1201 24)
  have u22 := (R u56 (R u24 (R u23 Z1205 23) 24) 56)
  have u20 := (R u56 (R u24 (R u23 Z1208 23) 24) 56)
  have u32 := (R u56 (R u24 (R u23 Z1210 23) 24) 56)
  have u8 := (R u56 (R u24 (R u23 Z1211 23) 24) 56)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23984 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4860 u8 8) u32 32),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R u23 Z1150 23) 24),Z6134,(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨Z2177,(R (R Z7817 u64 64) u128 128),Z2177,Z2177⟩,(R u45 Z3117 45)⟩,⟨⟨Z186,(R (R Z5156 u32 32) u78 78),Z186,Z186⟩,⟨(R u93 Z1496 93),(R (R Z6855 u64 64) u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2334 45),Z3495⟩,⟨⟨(R u65 Z440 65),(R (R Z5322 u20 20) u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1780,Z7280,Z1780,Z1780⟩,(R u113 Z2602 113),(R Z3984 u8 8)⟩,⟨⟨Z813,(R (R Z5669 u27 27) u32 32),Z813,Z813⟩,⟨Z1985,(R (R Z7488 u64 64) u128 128),Z1985,Z1985⟩,(R u56 Z2841 56),(R Z4564 u32 32)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4892 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1309 26),Z6344,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2218 43),(R (R Z7847 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z3181 u64 64)⟩,⟨⟨Z256,(R Z5186 u78 78),Z256,Z256⟩,⟨Z1519,(R (R Z6945 u64 64) u128 128),Z1519,Z1519⟩,(R u45 (R u43 Z2395 43) 45),Z3684⟩,⟨⟨(R u107 Z554 107),(R (R Z5376 u20 20) u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1849,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1849,Z1849⟩,Z2669,(R (R Z4152 u32 32) u78 78)⟩,⟨⟨(R Z931 u90 90),(R Z5705 u27 27),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z2022,Z7610,Z2022,Z2022⟩,Z2949,Z4668⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5080 u20 20) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z1325 26),Z6589,(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R u43 Z2244 43),(R Z3235 u64 64)⟩,⟨⟨(R Z299 u78 78),(R Z5217 u22 22),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1611 93),Z7079,(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R u113 Z2506 113),Z3762⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R (R Z5444 u22 22) u27 27) u32 32),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1887 u108 108),(R Z7385 u16 16),(R Z1887 u108 108),(R Z1887 u108 108)⟩,(R u113 Z2726 113),Z4244⟩,⟨⟨Z1024,(R Z5771 u32 32),Z1024,Z1024⟩,⟨Z2051,Z7738,Z2051,Z2051⟩,(R Z2995 u90 90),(R (R Z4760 u8 8) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5128 u27 27) u32 32) u78 78),Z141,Z141⟩,⟨Z1411,(R (R Z6709 u64 64) u128 128),Z1411,Z1411⟩,(R u109 Z2317 109),Z3375⟩,⟨⟨(R Z352 u87 87),(R Z5275 u32 32),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1742,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1742,Z1742⟩,(R u49 Z2526 49),Z3863⟩,⟨⟨(R Z746 u16 16),(R Z5480 u22 22),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1959,(R (R Z7443 u64 64) u128 128),Z1959,Z1959⟩,Z2785,(R Z4368 u22 22)⟩,⟨⟨Z1127,Z5797,Z1127,Z1127⟩,⟨Z2088,Z7782,Z2088,Z2088⟩,Z3052,(R (R Z4797 u8 8) u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4865 u8 8) u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u23 Z1154 23) 24),Z6206,(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨Z2199,(R (R Z7829 u64 64) u128 128),Z2199,Z2199⟩,(R u109 Z3139 109)⟩,⟨⟨(R u1 Z200 1),(R Z5163 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1500 93),Z6874,(R u93 Z1500 93),(R u93 Z1500 93)⟩,(R u45 Z2338 45),Z3620⟩,⟨⟨Z466,(R (R (R Z5353 u20 20) u27 27) u32 32),Z466,Z466⟩,⟨(R u43 Z1789 43),(R (R Z7291 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2612 113),(R (R Z4011 u8 8) u32 32)⟩,⟨⟨Z823,(R Z5681 u27 27),Z823,Z823⟩,⟨Z1990,Z7534,Z1990,Z1990⟩,(R u56 Z2852 56),(R Z4572 u32 32)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5057 u20 20) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1313 26),Z6380,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2225 43),(R (R Z7851 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3201⟩,⟨⟨(R (R Z271 u8 8) u22 22),(R (R Z5193 u20 20) u22 22),(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨(R u93 Z1554 93),(R (R Z7008 u64 64) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R u109 (R u107 Z2421 107) 109),Z3710⟩,⟨⟨(R u76 Z592 76),(R (R Z5381 u20 20) u32 32),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1858,(R Z7347 u16 16),Z1858,Z1858⟩,(R Z2676 u120 120),(R Z4188 u78 78)⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z5756 u32 32),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z2032,(R (R Z7631 u64 64) u128 128),Z2032,Z2032⟩,(R u26 Z2962 26),Z4688⟩⟩,⟨⟨⟨Z88,(R (R Z5086 u20 20) u78 78),Z88,Z88⟩,⟨Z1388,(R (R Z6650 u64 64) u128 128),Z1388,Z1388⟩,(R u43 Z2250 43),(R Z3258 u128 128)⟩,⟨⟨(R u23 Z317 23),(R Z5250 u27 27),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1657,Z7140,Z1657,Z1657⟩,(R u113 Z2510 113),Z3813⟩,⟨⟨(R u109 Z657 109),(R (R Z5452 u22 22) u27 27),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u45 Z1892 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2759 u22 22),(R (R Z4274 u20 20) u32 32)⟩,⟨⟨Z1031,(R Z5776 u32 32),Z1031,Z1031⟩,⟨(R u56 Z2057 56),Z7755,(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z2999,(R (R Z4766 u8 8) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R Z5132 u27 27) u78 78),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u76 Z1445 76),(R (R Z6730 u64 64) u128 128),(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u109 Z2322 109),Z3454⟩,⟨⟨Z386,Z5289,Z386,Z386⟩,⟨Z1756,Z7200,Z1756,Z1756⟩,(R u49 Z2532 49),Z3874⟩,⟨⟨Z750,(R Z5494 u22 22),Z750,Z750⟩,⟨Z1967,Z7458,Z1967,Z1967⟩,(R u56 (R u23 Z2796 23) 56),(R Z4484 u27 27)⟩,⟨⟨Z1131,Z5823,Z1131,Z1131⟩,⟨(R Z2098 u120 120),Z7788,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R Z3075 u64 64),(R (R Z4806 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4869 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u23 Z1158 23) 24),(R Z6260 u16 16),(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨(R Z2203 u108 108),Z7834,(R Z2203 u108 108),(R Z2203 u108 108)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z227 65),(R Z5169 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1509 93),Z6886,(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R u109 Z2358 109),Z3654⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5357 u20 20) u27 27),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u107 Z1818 107),(R Z7297 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2617 113),(R Z4040 u8 8)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5690 u27 27),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1994,(R (R Z7563 u64 64) u128 128),Z1994,Z1994⟩,(R (R u56 Z2861 56) u64 64),(R Z4584 u32 32)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5064 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1317 26),(R (R Z6448 u64 64) u128 128),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u107 Z2235 107),(R Z3206 u128 128)⟩,⟨⟨Z283,(R Z5202 u20 20),Z283,Z283⟩,⟨(R u23 Z1592 23),(R (R Z7026 u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R (R Z2458 u16 16) u64 64),Z3719⟩,⟨⟨(R u76 Z599 76),(R Z5400 u20 20),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1866,(R (R (R Z7361 u16 16) u64 64) u128 128),Z1866,Z1866⟩,(R u49 Z2688 49),(R Z4208 u27 27)⟩,⟨⟨(R Z984 u87 87),(R Z5761 u32 32),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2041,Z7702,Z2041,Z2041⟩,Z2975,Z4708⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5093 u22 22) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1395,(R (R Z6686 u64 64) u128 128),Z1395,Z1395⟩,(R u45 Z2309 45),Z3263⟩,⟨⟨Z331,(R Z5255 u27 27),Z331,Z331⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R Z7157 u64 64) u128 128),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,(R u113 Z2514 113),Z3830⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5466 u22 22) u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u109 Z1925 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2777,(R (R Z4329 u22 22) u32 32)⟩,⟨⟨(R Z1038 u88 88),(R Z5781 u32 32),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u56 Z2066 56),Z7763,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u107 Z3033 107),(R (R Z4774 u8 8) u32 32)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5137 u27 27) u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u76 Z1449 76),Z6779,(R u76 Z1449 76),(R u76 Z1449 76)⟩,(R u109 Z2326 109),Z3460⟩,⟨⟨Z397,Z5302,Z397,Z397⟩,⟨Z1772,Z7239,Z1772,Z1772⟩,(R u113 Z2552 113),Z3879⟩,⟨⟨Z774,(R Z5502 u22 22),Z774,Z774⟩,⟨Z1973,Z7469,Z1973,Z1973⟩,Z2827,(R Z4504 u27 27)⟩,⟨⟨Z1141,Z5861,Z1141,Z1141⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7796 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3093,(R (R Z4812 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4878 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2212 43),(R (R Z7841 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3176⟩,⟨⟨(R u65 Z237 65),(R Z5176 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u93 Z1515 93),Z6932,(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R Z2381 u78 78),Z3675⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z5362 u20 20) u27 27),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u107 Z1830 107),(R Z7305 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2662,(R (R Z4126 u20 20) u78 78)⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5697 u27 27),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z2017,(R (R Z7587 u64 64) u128 128),Z2017,Z2017⟩,(R u113 Z2934 113),Z4632⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5073 u20 20) u22 22) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1321 26),(R (R Z6530 u64 64) u128 128),(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u107 Z2239 107),(R Z3210 u128 128)⟩,⟨⟨(R Z294 u78 78),(R (R Z5212 u22 22) u32 32),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1604,(R (R Z7052 u64 64) u128 128),Z1604,Z1604⟩,(R Z2483 u108 108),Z3758⟩,⟨⟨(R u76 Z608 76),(R Z5407 u20 20),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1876,(R Z7374 u16 16),Z1876,Z1876⟩,(R u113 Z2714 113),Z4224⟩,⟨⟨Z1017,(R Z5766 u32 32),Z1017,Z1017⟩,⟨Z2047,(R (R Z7722 u64 64) u128 128),Z2047,Z2047⟩,Z2986,(R (R (R Z4753 u8 8) u22 22) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5097 u22 22) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1407,(R (R Z6698 u64 64) u128 128),Z1407,Z1407⟩,(R u109 Z2313 109),Z3351⟩,⟨⟨Z344,(R Z5270 u32 32),Z344,Z344⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7169 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2518 113),Z3859⟩,⟨⟨(R Z694 u16 16),(R (R Z5471 u22 22) u32 32),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1943,Z7435,Z1943,Z1943⟩,(R Z2781 u120 120),(R Z4340 u22 22)⟩,⟨⟨(R u93 Z1076 93),(R Z5788 u32 32),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2080,(R (R Z7775 u64 64) u128 128),Z2080,Z2080⟩,(R u107 Z3042 107),(R (R (R Z4784 u8 8) u20 20) u22 22)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5151 u32 32) u78 78),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1461 u90 90),(R (R Z6847 u64 64) u128 128),(R Z1461 u90 90),(R Z1461 u90 90)⟩,(R u45 Z2330 45),Z3467⟩,⟨⟨(R Z404 u88 88),(R (R Z5318 u20 20) u22 22),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1776,Z7260,Z1776,Z1776⟩,(R u113 Z2556 113),Z3883⟩,⟨⟨(R u76 Z809 76),(R (R Z5664 u27 27) u32 32),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1981,Z7476,Z1981,Z1981⟩,(R (R Z2836 u87 87) u120 120),(R Z4556 u32 32)⟩,⟨⟨(R Z1145 u88 88),Z6094,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7807 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z3103 u108 108) u128 128),(R (R Z4846 u8 8) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4861 u8 8) u32 32),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 (R u23 Z1151 23) 24),Z6160,(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨Z2178,(R (R Z7822 u64 64) u128 128),Z2178,Z2178⟩,(R u45 Z3119 45)⟩,⟨⟨(R u76 Z187 76),(R Z5157 u78 78),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u93 Z1497 93),(R (R Z6862 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 Z2335 45),Z3496⟩,⟨⟨(R u65 Z446 65),(R (R Z5324 u20 20) u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1781,(R (R Z7282 u64 64) u128 128),Z1781,Z1781⟩,(R u113 Z2603 113),(R (R Z4004 u8 8) u27 27)⟩,⟨⟨(R u76 Z820 76),(R (R Z5670 u27 27) u32 32),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1986,Z7499,Z1986,Z1986⟩,(R u56 (R u24 Z2844 24) 56),(R Z4566 u32 32)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4893 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1310 26),(R (R Z6346 u64 64) u128 128),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2222 43),(R (R Z7848 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z5190 u78 78),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u26 Z1538 26),(R (R Z6958 u64 64) u128 128),(R u26 Z1538 26),(R u26 Z1538 26)⟩,(R u109 (R u107 Z2409 107) 109),Z3686⟩,⟨⟨(R u107 Z556 107),(R (R Z5377 u20 20) u32 32),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1850,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1850,Z1850⟩,Z2670,(R Z4164 u78 78)⟩,⟨⟨Z932,(R Z5753 u32 32),Z932,Z932⟩,⟨Z2025,(R (R Z7611 u64 64) u128 128),Z2025,Z2025⟩,Z2958,Z4672⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5081 u20 20) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1326 26),(R (R Z6598 u64 64) u128 128),(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R u43 Z2245 43),(R Z3236 u64 64)⟩,⟨⟨Z300,(R Z5220 u22 22),Z300,Z300⟩,⟨(R u93 Z1614 93),(R (R Z7081 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2507 113),Z3763⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z5446 u22 22) u27 27),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R Z1888 u108 108),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z1888 u108 108),(R Z1888 u108 108)⟩,Z2734,Z4248⟩,⟨⟨Z1025,(R Z5772 u32 32),Z1025,Z1025⟩,⟨(R u56 Z2052 56),(R (R Z7740 u64 64) u128 128),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R Z2996 u90 90),(R (R Z4762 u8 8) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z5129 u27 27) u78 78),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1412,(R (R Z6710 u64 64) u128 128),Z1412,Z1412⟩,(R u109 Z2319 109),Z3378⟩,⟨⟨Z381,(R Z5276 u32 32),Z381,Z381⟩,⟨Z1746,Z7191,Z1746,Z1746⟩,(R u49 Z2528 49),Z3866⟩,⟨⟨(R Z747 u16 16),(R Z5483 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1962,Z7450,Z1962,Z1962⟩,(R Z2786 u120 120),(R (R Z4474 u27 27) u32 32)⟩,⟨⟨Z1128,Z5806,Z1128,Z1128⟩,⟨Z2090,Z7784,Z2090,Z2090⟩,Z3067,(R (R (R Z4803 u8 8) u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4866 u8 8) u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u23 Z1155 23) 24),Z6218,(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨Z2200,(R (R Z7831 u64 64) u128 128),Z2200,Z2200⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z221 65),(R Z5164 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1503 93),(R (R Z6880 u64 64) u128 128),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u45 Z2339 45),Z3635⟩,⟨⟨(R u26 Z478 26),(R (R Z5354 u20 20) u27 27),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u43 Z1792 43),(R (R Z7292 u64 64) u128 128),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2613 113),(R (R Z4012 u8 8) u32 32)⟩,⟨⟨(R Z827 u78 78),(R Z5682 u27 27),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1991,(R (R Z7538 u64 64) u128 128),Z1991,Z1991⟩,(R u56 (R u24 Z2853 24) 56),(R Z4578 u32 32)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5058 u22 22) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1314 26),(R (R Z6400 u64 64) u128 128),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2232 107),(R (R Z7852 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3202⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R (R Z5196 u20 20) u27 27),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨Z1560,(R (R Z7015 u64 64) u128 128),Z1560,Z1560⟩,Z2435,Z3712⟩,⟨⟨(R u76 Z593 76),(R Z5384 u20 20),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1862,(R Z7351 u16 16),Z1862,Z1862⟩,(R Z2677 u120 120),(R Z4190 u20 20)⟩,⟨⟨Z970,(R Z5758 u32 32),Z970,Z970⟩,⟨Z2034,(R (R Z7632 u64 64) u128 128),Z2034,Z2034⟩,(R u26 Z2965 26),Z4692⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5087 u20 20) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1389,(R (R Z6652 u64 64) u128 128),Z1389,Z1389⟩,(R u45 Z2299 45),(R Z3260 u128 128)⟩,⟨⟨(R u23 Z320 23),(R Z5251 u27 27),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1672 u88 88),(R (R Z7144 u64 64) u128 128),(R Z1672 u88 88),(R Z1672 u88 88)⟩,(R u113 Z2511 113),Z3826⟩,⟨⟨(R u109 Z659 109),(R (R Z5453 u22 22) u27 27),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u45 Z1899 45),(R Z7392 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2768,(R (R Z4276 u20 20) u32 32)⟩,⟨⟨Z1035,(R Z5777 u32 32),Z1035,Z1035⟩,⟨Z2060,Z7756,Z2060,Z2060⟩,(R u43 Z3005 43),(R (R Z4767 u8 8) u78 78)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5133 u27 27) u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1446,Z6733,Z1446,Z1446⟩,(R u109 Z2323 109),Z3455⟩,⟨⟨Z388,Z5295,Z388,Z388⟩,⟨Z1768,(R (R Z7201 u64 64) u128 128),Z1768,Z1768⟩,(R u113 Z2549 113),Z3875⟩,⟨⟨Z758,(R Z5496 u22 22),Z758,Z758⟩,⟨Z1968,Z7459,Z1968,Z1968⟩,(R u56 (R u23 Z2797 23) 56),(R Z4488 u27 27)⟩,⟨⟨Z1138,Z5825,Z1138,Z1138⟩,⟨(R Z2099 u120 120),(R (R Z7790 u64 64) u128 128),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R Z3077 u64 64),(R (R Z4807 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4871 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1159 23),(R Z6266 u16 16),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R Z2204 u108 108),(R (R Z7836 u64 64) u128 128),(R Z2204 u108 108),(R Z2204 u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z231 65),(R Z5170 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u93 Z1510 93),Z6887,(R u93 Z1510 93),(R u93 Z1510 93)⟩,(R u109 Z2360 109),Z3656⟩,⟨⟨Z512,(R (R Z5358 u20 20) u27 27),Z512,Z512⟩,⟨(R u107 Z1819 107),(R Z7298 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2626,(R Z4044 u8 8)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5693 u27 27),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1995,Z7564,Z1995,Z1995⟩,(R u113 Z2921 113),(R Z4586 u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5065 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z1318 26),Z6506,(R u26 Z1318 26),(R u26 Z1318 26)⟩,(R u107 Z2236 107),(R Z3207 u128 128)⟩,⟨⟨Z285,(R Z5203 u20 20),Z285,Z285⟩,⟨(R u93 Z1599 93),(R (R Z7033 u64 64) u128 128),(R u93 Z1599 93),(R u93 Z1599 93)⟩,(R (R Z2459 u16 16) u64 64),Z3733⟩,⟨⟨(R u76 Z602 76),(R Z5402 u20 20),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1869,(R Z7365 u16 16),Z1869,Z1869⟩,(R u113 Z2708 113),(R Z4214 u32 32)⟩,⟨⟨(R Z985 u87 87),(R Z5762 u32 32),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2043,Z7703,Z2043,Z2043⟩,Z2978,Z4724⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5094 u22 22) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1397,(R (R Z6688 u64 64) u128 128),Z1397,Z1397⟩,(R u45 Z2310 45),Z3317⟩,⟨⟨Z333,(R Z5256 u27 27),Z333,Z333⟩,⟨(R (R Z1676 u88 88) u128 128),(R (R Z7162 u64 64) u128 128),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,(R u113 Z2515 113),Z3831⟩,⟨⟨Z679,(R (R Z5467 u22 22) u32 32),Z679,Z679⟩,⟨(R u109 Z1931 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2778,(R (R Z4330 u22 22) u32 32)⟩,⟨⟨Z1039,(R Z5782 u32 32),Z1039,Z1039⟩,⟨Z2076,(R (R Z7765 u64 64) u128 128),Z2076,Z2076⟩,(R u107 Z3035 107),(R Z4778 u8 8)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5148 u32 32) u78 78),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u76 Z1456 76),Z6786,(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u109 Z2327 109),Z3462⟩,⟨⟨(R Z400 u88 88),Z5310,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1773,Z7246,Z1773,Z1773⟩,(R u113 Z2553 113),Z3880⟩,⟨⟨Z775,(R Z5506 u22 22),Z775,Z775⟩,⟨Z1975,Z7471,Z1975,Z1975⟩,Z2830,(R Z4508 u27 27)⟩,⟨⟨(R Z1142 u88 88),(R (R Z6028 u64 64) u128 128),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7802 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z3099 u108 108) u128 128),(R (R (R Z4839 u8 8) u27 27) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4884 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1299 93),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2213 43),(R (R Z7842 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3178⟩,⟨⟨(R u65 Z239 65),(R Z5177 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1516 93),Z6939,(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u45 (R u43 Z2383 43) 45),Z3680⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z5373 u20 20) u32 32),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1833,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1833,Z1833⟩,Z2663,(R (R Z4142 u27 27) u78 78)⟩,⟨⟨Z921,(R Z5699 u27 27),Z921,Z921⟩,⟨Z2018,(R (R Z7596 u64 64) u128 128),Z2018,Z2018⟩,(R u113 Z2937 113),Z4648⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5076 u20 20) u27 27) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1322 26),(R (R Z6532 u64 64) u128 128),(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u107 Z2240 107),Z3211⟩,⟨⟨(R Z295 u78 78),(R Z5213 u22 22),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1605,(R Z7060 u16 16),Z1605,Z1605⟩,(R (R Z2484 u108 108) u128 128),Z3759⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z5409 u20 20),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1882,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1882,Z1882⟩,(R u113 Z2718 113),Z4228⟩,⟨⟨Z1018,(R Z5767 u32 32),Z1018,Z1018⟩,⟨Z2048,(R (R Z7726 u64 64) u128 128),Z2048,Z2048⟩,Z2989,(R (R (R Z4756 u8 8) u27 27) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5099 u22 22) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1408,(R (R Z6700 u64 64) u128 128),Z1408,Z1408⟩,(R u109 Z2314 109),Z3352⟩,⟨⟨(R Z347 u87 87),(R Z5271 u32 32),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7171 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2519 113),Z3860⟩,⟨⟨(R Z695 u16 16),(R (R Z5472 u22 22) u32 32),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1950,Z7439,Z1950,Z1950⟩,(R Z2782 u120 120),(R Z4352 u22 22)⟩,⟨⟨(R u93 Z1077 93),Z5789,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2082,Z7776,Z2082,Z2082⟩,(R u107 Z3044 107),(R (R (R Z4787 u8 8) u20 20) u27 27)⟩⟩,⟨⟨⟨Z183,(R (R Z5152 u32 32) u78 78),Z183,Z183⟩,⟨(R u93 Z1493 93),Z6849,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2331 45),Z3488⟩,⟨⟨(R Z405 u88 88),(R (R Z5319 u20 20) u22 22),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1777,Z7263,Z1777,Z1777⟩,(R u113 Z2557 113),Z3884⟩,⟨⟨(R u76 Z810 76),(R (R Z5665 u27 27) u32 32),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1982,(R (R Z7478 u64 64) u128 128),Z1982,Z1982⟩,(R (R Z2837 u87 87) u120 120),(R Z4558 u32 32)⟩,⟨⟨Z1146,(R (R Z6100 u64 64) u128 128),Z1146,Z1146⟩,⟨Z2155,(R (R Z7814 u64 64) u128 128),Z2155,Z2155⟩,(R (R Z3104 u108 108) u128 128),(R (R Z4847 u8 8) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4862 u8 8) u32 32),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 (R u23 Z1152 23) 24),Z6162,(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨Z2180,Z7823,Z2180,Z2180⟩,(R u109 Z3134 109)⟩,⟨⟨Z190,(R Z5158 u78 78),Z190,Z190⟩,⟨(R u93 Z1498 93),Z6871,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2336 45),Z3498⟩,⟨⟨Z455,(R (R Z5325 u20 20) u22 22),Z455,Z455⟩,⟨Z1782,(R (R Z7286 u64 64) u128 128),Z1782,Z1782⟩,(R u113 Z2604 113),(R (R Z4009 u8 8) u32 32)⟩,⟨⟨(R u76 Z821 76),(R (R Z5671 u27 27) u32 32),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1987,(R (R Z7500 u64 64) u128 128),Z1987,Z1987⟩,(R u56 (R u24 Z2847 24) 56),(R Z4568 u32 32)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4901 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z1311 26),(R (R Z6348 u64 64) u128 128),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2223 43),Z7849,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z269 u8 8),(R Z5191 u78 78),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1547 93),(R (R Z6991 u64 64) u128 128),(R u93 Z1547 93),(R u93 Z1547 93)⟩,(R u109 (R u107 Z2419 107) 109),Z3707⟩,⟨⟨(R u107 Z557 107),(R (R Z5379 u20 20) u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1853,(R Z7343 u16 16),Z1853,Z1853⟩,Z2674,(R Z4172 u78 78)⟩,⟨⟨(R Z933 u90 90),(R Z5754 u32 32),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2026,(R (R Z7622 u64 64) u128 128),Z2026,Z2026⟩,(R u26 Z2959 26),Z4676⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5083 u20 20) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1327 26),(R (R Z6600 u64 64) u128 128),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u43 Z2247 43),Z3237⟩,⟨⟨(R u23 Z314 23),(R Z5221 u22 22),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R Z1623 u87 87),(R (R Z7106 u64 64) u128 128),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2508 113),Z3765⟩,⟨⟨Z618,(R (R Z5449 u22 22) u27 27),Z618,Z618⟩,⟨(R Z1889 u108 108),(R Z7388 u16 16),(R Z1889 u108 108),(R Z1889 u108 108)⟩,(R u56 Z2737 56),Z4252⟩,⟨⟨Z1029,(R Z5773 u32 32),Z1029,Z1029⟩,⟨Z2054,(R (R Z7747 u64 64) u128 128),Z2054,Z2054⟩,(R Z2997 u90 90),(R (R Z4763 u8 8) u78 78)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z5130 u27 27) u78 78),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1413,(R (R Z6712 u64 64) u128 128),Z1413,Z1413⟩,(R u109 Z2320 109),Z3451⟩,⟨⟨Z383,Z5283,Z383,Z383⟩,⟨Z1754,Z7193,Z1754,Z1754⟩,(R u49 Z2529 49),Z3868⟩,⟨⟨(R Z748 u16 16),(R Z5485 u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1964,(R (R Z7452 u64 64) u128 128),Z1964,Z1964⟩,Z2787,(R (R Z4476 u27 27) u32 32)⟩,⟨⟨Z1129,Z5817,Z1129,Z1129⟩,⟨Z2093,(R (R Z7786 u64 64) u128 128),Z2093,Z2093⟩,(R Z3073 u64 64),(R (R Z4804 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4867 u8 8) u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u23 Z1156 23) 24),Z6222,(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨Z2201,(R (R Z7832 u64 64) u128 128),Z2201,Z2201⟩,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z225 65),(R Z5165 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u93 Z1506 93),(R (R Z6882 u64 64) u128 128),(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u109 Z2356 109),Z3641⟩,⟨⟨(R u76 Z489 76),(R (R Z5355 u20 20) u27 27),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u43 Z1793 43),(R Z7293 u16 16),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2614 113),(R Z4020 u8 8)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5684 u27 27),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1992,(R (R Z7545 u64 64) u128 128),Z1992,Z1992⟩,(R u56 (R u24 Z2856 24) 56),(R Z4580 u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5061 u27 27) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1315 26),Z6440,(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u107 Z2233 107),Z3203⟩,⟨⟨Z276,(R (R Z5198 u20 20) u32 32),Z276,Z276⟩,⟨(R (R Z1571 u78 78) u90 90),(R (R Z7021 u64 64) u128 128),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,(R Z2456 u64 64),Z3713⟩,⟨⟨(R u76 Z594 76),(R Z5391 u20 20),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1863,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1863,Z1863⟩,(R Z2679 u120 120),(R Z4192 u20 20)⟩,⟨⟨Z971,(R Z5759 u32 32),Z971,Z971⟩,⟨Z2035,Z7694,Z2035,Z2035⟩,(R u26 Z2966 26),Z4700⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5090 u22 22) u27 27) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1391,Z6664,Z1391,Z1391⟩,(R u45 Z2300 45),(R Z3261 u128 128)⟩,⟨⟨Z328,(R Z5252 u27 27),Z328,Z328⟩,⟨(R (R Z1673 u88 88) u128 128),(R (R Z7151 u64 64) u128 128),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,(R u113 Z2512 113),Z3827⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5464 u22 22) u32 32),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u109 Z1918 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2769,(R Z4294 u20 20)⟩,⟨⟨(R Z1036 u88 88),(R Z5778 u32 32),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u56 Z2061 56),(R (R Z7758 u64 64) u128 128),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u107 Z3028 107),(R (R Z4769 u8 8) u22 22)⟩⟩,⟨⟨⟨Z173,(R (R Z5135 u27 27) u78 78),Z173,Z173⟩,⟨(R u76 Z1447 76),Z6745,(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u109 Z2324 109),Z3456⟩,⟨⟨Z392,Z5300,Z392,Z392⟩,⟨Z1770,(R (R Z7214 u64 64) u128 128),Z1770,Z1770⟩,(R u113 Z2550 113),Z3876⟩,⟨⟨Z772,(R Z5497 u22 22),Z772,Z772⟩,⟨Z1969,(R (R Z7460 u64 64) u128 128),Z1969,Z1969⟩,(R u23 Z2805 23),(R Z4492 u27 27)⟩,⟨⟨Z1139,Z5827,Z1139,Z1139⟩,⟨(R Z2100 u120 120),(R (R Z7793 u64 64) u128 128),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R Z3078 u64 64),(R (R Z4808 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4876 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1167 23),(R Z6285 u16 16),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2205 u108 108),Z7837,(R Z2205 u108 108),(R Z2205 u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z232 65),(R Z5171 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1513 93),Z6898,(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u109 Z2361 109),Z3671⟩,⟨⟨(R u43 Z525 43),(R (R Z5360 u20 20) u27 27),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u107 Z1827 107),(R Z7301 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2628,(R Z4048 u8 8)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5695 u27 27),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1996,(R (R Z7565 u64 64) u128 128),Z1996,Z1996⟩,(R u113 Z2924 113),(R Z4588 u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5067 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1319 26),Z6518,(R u26 Z1319 26),(R u26 Z1319 26)⟩,(R u107 Z2237 107),(R Z3208 u128 128)⟩,⟨⟨Z289,(R Z5205 u20 20),Z289,Z289⟩,⟨(R u93 Z1601 93),(R (R Z7035 u64 64) u128 128),(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R (R Z2460 u16 16) u64 64),Z3735⟩,⟨⟨(R u76 Z603 76),(R Z5403 u20 20),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1873,(R Z7368 u16 16),Z1873,Z1873⟩,(R u113 Z2712 113),(R Z4216 u32 32)⟩,⟨⟨Z986,(R Z5763 u32 32),Z986,Z986⟩,⟨Z2044,(R (R Z7704 u64 64) u128 128),Z2044,Z2044⟩,Z2983,Z4732⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5095 u22 22) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1401,Z6694,Z1401,Z1401⟩,(R u45 Z2311 45),Z3325⟩,⟨⟨Z335,(R Z5268 u32 32),Z335,Z335⟩,⟨(R (R Z1677 u88 88) u128 128),Z7164,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,(R u113 Z2516 113),Z3854⟩,⟨⟨Z688,(R (R Z5468 u22 22) u32 32),Z688,Z688⟩,⟨(R u109 Z1936 109),(R (R Z7410 u64 64) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2779,(R (R Z4331 u22 22) u32 32)⟩,⟨⟨(R Z1040 u88 88),(R Z5786 u32 32),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2077,(R (R Z7767 u64 64) u128 128),Z2077,Z2077⟩,(R u107 Z3037 107),(R Z4779 u8 8)⟩⟩,⟨⟨⟨Z179,(R (R Z5149 u32 32) u78 78),Z179,Z179⟩,⟨(R u76 Z1458 76),Z6790,(R u76 Z1458 76),(R u76 Z1458 76)⟩,(R u109 Z2328 109),Z3464⟩,⟨⟨Z401,(R (R (R Z5315 u20 20) u22 22) u27 27),Z401,Z401⟩,⟨Z1774,(R (R Z7247 u64 64) u128 128),Z1774,Z1774⟩,(R u113 Z2554 113),Z3881⟩,⟨⟨Z776,(R Z5507 u22 22),Z776,Z776⟩,⟨Z1976,(R (R Z7473 u64 64) u128 128),Z1976,Z1976⟩,(R Z2834 u120 120),(R Z4512 u27 27)⟩,⟨⟨(R Z1143 u88 88),Z6034,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7804,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z3101 u108 108) u128 128),(R (R Z4843 u8 8) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4889 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1304 u90 90),Z6308,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2214 43),Z7843,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3179 u64 64)⟩,⟨⟨Z244,(R Z5178 u78 78),Z244,Z244⟩,⟨(R u93 Z1517 93),Z6941,(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u45 (R u43 Z2393 43) 45),Z3682⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z5374 u20 20) u32 32),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1837,(R Z7309 u16 16),Z1837,Z1837⟩,Z2664,(R (R Z4144 u27 27) u78 78)⟩,⟨⟨Z922,(R Z5700 u27 27),Z922,Z922⟩,⟨Z2020,Z7600,Z2020,Z2020⟩,Z2942,Z4656⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5078 u20 20) u32 32) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u26 Z1323 26),(R (R Z6566 u64 64) u128 128),(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R (R u107 Z2241 107) u108 108),(R Z3232 u64 64)⟩,⟨⟨Z296,(R Z5214 u22 22),Z296,Z296⟩,⟨Z1608,(R Z7065 u16 16),Z1608,Z1608⟩,(R (R Z2486 u108 108) u128 128),Z3760⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z5415 u20 20),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R Z1884 u108 108),(R Z7379 u16 16),(R Z1884 u108 108),(R Z1884 u108 108)⟩,(R u113 Z2719 113),Z4232⟩,⟨⟨Z1019,(R Z5768 u32 32),Z1019,Z1019⟩,⟨Z2049,(R (R Z7731 u64 64) u128 128),Z2049,Z2049⟩,Z2993,(R (R (R Z4758 u8 8) u32 32) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5100 u22 22) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1409,(R (R Z6706 u64 64) u128 128),Z1409,Z1409⟩,(R u109 Z2315 109),Z3357⟩,⟨⟨Z348,(R Z5272 u32 32),Z348,Z348⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7172 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2521 113),Z3861⟩,⟨⟨Z696,(R Z5473 u22 22),Z696,Z696⟩,⟨Z1955,Z7441,Z1955,Z1955⟩,(R Z2783 u120 120),(R Z4364 u22 22)⟩,⟨⟨(R Z1091 u87 87),Z5790,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2084,Z7777,Z2084,Z2084⟩,(R u107 Z3045 107),(R (R (R Z4789 u8 8) u20 20) u32 32)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5154 u32 32) u78 78),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u93 Z1494 93),Z6850,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2332 45),Z3489⟩,⟨⟨(R u65 Z434 65),(R (R Z5320 u20 20) u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1778,(R (R Z7264 u64 64) u128 128),Z1778,Z1778⟩,(R u113 Z2558 113),Z3885⟩,⟨⟨Z811,(R (R Z5666 u27 27) u32 32),Z811,Z811⟩,⟨Z1983,(R (R Z7482 u64 64) u128 128),Z1983,Z1983⟩,(R (R Z2838 u87 87) u120 120),(R Z4560 u32 32)⟩,⟨⟨(R Z1147 u88 88),Z6102,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2175,Z7815,Z2175,Z2175⟩,Z3105,(R (R Z4848 u8 8) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4863 u8 8) u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u23 Z1153 23) 24),(R Z6170 u16 16),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨Z2198,Z7827,Z2198,Z2198⟩,(R u109 Z3137 109)⟩,⟨⟨(R u1 Z195 1),(R Z5160 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1499 93),(R (R Z6873 u64 64) u128 128),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 Z2337 45),Z3613⟩,⟨⟨Z459,(R (R Z5326 u20 20) u22 22),Z459,Z459⟩,⟨Z1784,(R (R Z7289 u64 64) u128 128),Z1784,Z1784⟩,(R u113 Z2605 113),(R (R Z4010 u8 8) u32 32)⟩,⟨⟨(R u76 Z822 76),(R Z5677 u27 27),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1988,(R (R Z7521 u64 64) u128 128),Z1988,Z1988⟩,(R u56 (R u24 Z2850 24) 56),(R Z4570 u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4902 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1312 26),Z6352,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2224 43),(R (R Z7850 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3189⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z5192 u78 78),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u93 Z1549 93),Z7004,(R u93 Z1549 93),(R u93 Z1549 93)⟩,(R u109 (R u107 Z2420 107) 109),Z3708⟩,⟨⟨(R u107 Z558 107),(R (R Z5380 u20 20) u32 32),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1856,(R Z7344 u16 16),Z1856,Z1856⟩,(R Z2675 u120 120),(R Z4184 u78 78)⟩,⟨⟨(R Z934 u90 90),(R Z5755 u32 32),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z2028,Z7630,Z2028,Z2028⟩,Z2960,Z4684⟩⟩,⟨⟨⟨Z87,(R (R Z5085 u20 20) u78 78),Z87,Z87⟩,⟨Z1387,Z6646,Z1387,Z1387⟩,(R u43 Z2248 43),Z3255⟩,⟨⟨Z315,(R (R Z5248 u27 27) u32 32),Z315,Z315⟩,⟨Z1652,(R (R Z7127 u64 64) u128 128),Z1652,Z1652⟩,(R u113 Z2509 113),Z3773⟩,⟨⟨(R u45 Z622 45),(R (R Z5451 u22 22) u27 27),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1890,(R Z7389 u16 16),Z1890,Z1890⟩,(R u56 Z2748 56),(R (R Z4266 u20 20) u27 27)⟩,⟨⟨Z1030,(R Z5774 u32 32),Z1030,Z1030⟩,⟨(R u56 Z2055 56),(R (R Z7753 u64 64) u128 128),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R Z2998 u90 90),(R (R Z4765 u8 8) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z5131 u27 27) u78 78),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1444,Z6724,Z1444,Z1444⟩,(R u109 Z2321 109),Z3452⟩,⟨⟨Z384,Z5286,Z384,Z384⟩,⟨Z1755,Z7197,Z1755,Z1755⟩,(R u49 Z2530 49),Z3873⟩,⟨⟨(R Z749 u16 16),(R Z5486 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1965,Z7456,Z1965,Z1965⟩,(R u56 Z2795 56),(R Z4480 u27 27)⟩,⟨⟨Z1130,Z5818,Z1130,Z1130⟩,⟨(R Z2096 u120 120),Z7787,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R Z3074 u64 64),(R (R Z4805 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4868 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u23 Z1157 23) 24),(R (R Z6232 u64 64) u128 128),(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨(R Z2202 u108 108),Z7833,(R Z2202 u108 108),(R Z2202 u108 108)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u65 Z226 65),(R Z5166 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1507 93),(R (R Z6883 u64 64) u128 128),(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u109 Z2357 109),Z3653⟩,⟨⟨(R u76 Z500 76),(R (R Z5356 u20 20) u27 27),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u107 Z1815 107),(R Z7296 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2616 113),(R Z4032 u8 8)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5688 u27 27),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1993,(R (R Z7556 u64 64) u128 128),Z1993,Z1993⟩,(R u56 (R u24 Z2859 24) 56),(R Z4582 u32 32)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5063 u32 32) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1316 26),(R (R Z6446 u64 64) u128 128),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u107 Z2234 107),(R Z3205 u128 128)⟩,⟨⟨Z277,(R Z5200 u20 20),Z277,Z277⟩,⟨Z1572,Z7024,Z1572,Z1572⟩,(R Z2457 u16 16),Z3715⟩,⟨⟨(R u76 Z597 76),(R Z5394 u20 20),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1864,(R Z7356 u16 16),Z1864,Z1864⟩,(R Z2680 u120 120),(R Z4206 u27 27)⟩,⟨⟨(R Z983 u87 87),(R Z5760 u32 32),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2038,(R (R Z7696 u64 64) u128 128),Z2038,Z2038⟩,Z2973,Z4704⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5092 u22 22) u32 32) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1394,(R (R Z6672 u64 64) u128 128),Z1394,Z1394⟩,(R u45 Z2307 45),(R Z3262 u128 128)⟩,⟨⟨Z330,(R Z5253 u27 27),Z330,Z330⟩,⟨(R Z1674 u128 128),Z7155,(R Z1674 u128 128),(R Z1674 u128 128)⟩,(R u113 Z2513 113),Z3829⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5465 u22 22) u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u109 Z1924 109),(R Z7395 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2770,(R Z4302 u20 20)⟩,⟨⟨(R Z1037 u88 88),(R Z5780 u32 32),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u56 Z2063 56),(R (R Z7762 u64 64) u128 128),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u107 Z3031 107),(R (R Z4772 u8 8) u27 27)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z5136 u27 27) u78 78),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1448,(R (R Z6747 u64 64) u128 128),Z1448,Z1448⟩,(R u109 Z2325 109),Z3458⟩,⟨⟨Z394,Z5301,Z394,Z394⟩,⟨Z1771,(R (R Z7226 u64 64) u128 128),Z1771,Z1771⟩,(R u113 Z2551 113),Z3878⟩,⟨⟨Z773,(R Z5501 u22 22),Z773,Z773⟩,⟨Z1972,(R (R Z7467 u64 64) u128 128),Z1972,Z1972⟩,(R u23 Z2807 23),(R Z4496 u27 27)⟩,⟨⟨Z1140,Z5842,Z1140,Z1140⟩,⟨(R Z2101 u120 120),(R (R Z7795 u64 64) u128 128),(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3080,(R (R Z4811 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4877 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1292 93),(R Z6286 u16 16),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2206,(R (R Z7839 u64 64) u128 128),Z2206,Z2206⟩,Z3158⟩,⟨⟨(R u65 Z233 65),(R Z5175 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1514 93),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u109 Z2363 109),Z3672⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z5361 u20 20) u27 27),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u107 Z1828 107),(R Z7304 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 Z2645 56),(R Z4124 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5696 u27 27),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2006,(R (R Z7566 u64 64) u128 128),Z2006,Z2006⟩,(R u113 Z2928 113),Z4620⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5068 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z1320 26),Z6528,(R u26 Z1320 26),(R u26 Z1320 26)⟩,(R u107 Z2238 107),Z3209⟩,⟨⟨Z292,(R (R Z5210 u22 22) u27 27),Z292,Z292⟩,⟨(R u93 Z1602 93),(R (R Z7036 u64 64) u128 128),(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R (R Z2482 u108 108) u128 128),Z3756⟩,⟨⟨(R u76 Z605 76),(R Z5405 u20 20),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1875,(R (R (R Z7369 u16 16) u64 64) u128 128),Z1875,Z1875⟩,(R u113 Z2713 113),Z4220⟩,⟨⟨(R Z988 u87 87),(R Z5765 u32 32),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2046,(R (R Z7711 u64 64) u128 128),Z2046,Z2046⟩,Z2984,(R (R (R Z4752 u8 8) u20 20) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5096 u22 22) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1403,(R (R Z6697 u64 64) u128 128),Z1403,Z1403⟩,(R u45 Z2312 45),Z3337⟩,⟨⟨Z341,(R Z5269 u32 32),Z341,Z341⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7166 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2517 113),Z3858⟩,⟨⟨(R Z693 u16 16),(R (R Z5470 u22 22) u32 32),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1939,(R (R Z7422 u64 64) u128 128),Z1939,Z1939⟩,Z2780,(R (R Z4332 u22 22) u32 32)⟩,⟨⟨(R Z1041 u88 88),(R Z5787 u32 32),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2079,(R (R Z7768 u64 64) u128 128),Z2079,Z2079⟩,(R u107 Z3041 107),(R Z4781 u8 8)⟩⟩,⟨⟨⟨Z180,(R (R Z5150 u32 32) u78 78),Z180,Z180⟩,⟨(R u76 Z1459 76),(R (R Z6792 u64 64) u128 128),(R u76 Z1459 76),(R u76 Z1459 76)⟩,Z2329,Z3465⟩,⟨⟨(R Z402 u88 88),(R (R (R Z5317 u20 20) u22 22) u32 32),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1775,(R (R Z7256 u64 64) u128 128),Z1775,Z1775⟩,(R u113 Z2555 113),Z3882⟩,⟨⟨(R u76 Z808 76),(R (R Z5663 u27 27) u32 32),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1980,Z7474,Z1980,Z1980⟩,(R (R Z2835 u87 87) u120 120),(R Z4554 u32 32)⟩,⟨⟨(R Z1144 u88 88),Z6058,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7805,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3102 u108 108),(R (R Z4844 u8 8) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4891 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1308 26),Z6310,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2217 43),(R (R Z7845 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z3180 u64 64)⟩,⟨⟨Z247,(R Z5185 u78 78),Z247,Z247⟩,⟨(R u93 Z1518 93),Z6943,(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u45 (R u43 Z2394 43) 45),Z3683⟩,⟨⟨(R u107 Z551 107),(R (R Z5375 u20 20) u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1841,(R Z7310 u16 16),Z1841,Z1841⟩,Z2668,(R (R Z4150 u32 32) u78 78)⟩,⟨⟨(R Z930 u90 90),(R Z5701 u27 27),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z2021,(R (R Z7604 u64 64) u128 128),Z2021,Z2021⟩,Z2946,Z4664⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5079 u20 20) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1324 26),(R (R Z6568 u64 64) u128 128),(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u43 Z2243 43),(R Z3234 u64 64)⟩,⟨⟨(R Z297 u78 78),(R Z5216 u22 22),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1610 93),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R u49 Z2505 49),Z3761⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5417 u20 20),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1885 u108 108),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z1885 u108 108),(R Z1885 u108 108)⟩,(R u113 Z2720 113),Z4236⟩,⟨⟨Z1023,(R Z5769 u32 32),Z1023,Z1023⟩,⟨Z2050,(R (R Z7732 u64 64) u128 128),Z2050,Z2050⟩,(R Z2994 u90 90),(R (R Z4759 u8 8) u78 78)⟩⟩,⟨⟨⟨Z139,(R (R Z5101 u22 22) u78 78),Z139,Z139⟩,⟨Z1410,(R (R Z6708 u64 64) u128 128),Z1410,Z1410⟩,(R u109 Z2316 109),Z3373⟩,⟨⟨(R Z349 u87 87),(R Z5274 u32 32),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1731,(R Z7178 u16 16),Z1731,Z1731⟩,(R u49 Z2523 49),Z3862⟩,⟨⟨Z724,(R Z5479 u22 22),Z724,Z724⟩,⟨Z1956,Z7442,Z1956,Z1956⟩,(R Z2784 u120 120),(R Z4366 u22 22)⟩,⟨⟨Z1126,Z5791,Z1126,Z1126⟩,⟨Z2086,(R (R Z7781 u64 64) u128 128),Z2086,Z2086⟩,Z3047,(R (R Z4794 u8 8) u20 20)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5155 u32 32) u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 Z1495 93),Z6851,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 Z2333 45),Z3491⟩,⟨⟨(R u65 Z437 65),(R (R Z5321 u20 20) u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1779,(R (R Z7271 u64 64) u128 128),Z1779,Z1779⟩,Z2575,Z3886⟩,⟨⟨Z812,(R (R Z5667 u27 27) u32 32),Z812,Z812⟩,⟨Z1984,(R (R Z7487 u64 64) u128 128),Z1984,Z1984⟩,(R Z2839 u87 87),(R Z4562 u32 32)⟩,⟨⟨(R u24 (R u23 Z1149 23) 24),Z6120,(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨Z2176,(R (R Z7816 u64 64) u128 128),Z2176,Z2176⟩,(R u45 Z3108 45),(R (R Z4859 u8 8) u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23984 ok23984)
