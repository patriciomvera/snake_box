import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s24864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927853686511222860) (lf 57349) (lf 57349)) (node (lf 59926403964941) (lf 116010826072120) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302198289) (lf 129755123646526) (lf 5302198289) (lf 5302198289)) (lf 16846315699)) (node (node (lf 7379382255801213173892) (lf 7379472332187444281368) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 134702591025331) (lf 104462731952136) (lf 134702591025331) (lf 134702591025331)) (lf 16711885013) (lf 16980599027)) (node (node (lf 46732801155093) (lf 123158187999296) (lf 46732801155093) (lf 46732801155093)) (node (lf 532533) (lf 134149948997646) (lf 532533) (lf 532533)) (lf 1990887) (lf 3522871)) (node (node (lf 106113677910169) (lf 8265069185507607035956) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412634141899923931268) (lf 9002812838871671652388) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040943787) (lf 878301992559493136))) (node (node (node (lf 7158066364012550996100) (lf 105562780467216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228210727) (lf 14966669354) (lf 4228210727) (lf 4228210727)) (lf 1745107) (lf 139104933028053)) (node (node (lf 112711552835723) (lf 94568603549726) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855654) (lf 828750301762093068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1810643) (lf 14093884496544902529118)) (node (node (lf 2080579607) (lf 131955086458956) (lf 2080579607) (lf 2080579607)) (node (lf 35738356211743) (lf 9002839851673342902292) (lf 35738356211743) (lf 35738356211743)) (lf 16443580645) (lf 3375445)) (node (node (lf 319523) (lf 8855337980866691924032) (lf 319523) (lf 319523)) (node (lf 7047028745) (lf 8781713118765142343716) (lf 7047028745) (lf 7047028745)) (lf 139104396091621) (lf 13087522846))) (node (node (node (lf 11074183301) (lf 8265006115321614434320) (lf 11074183301) (lf 11074183301)) (node (lf 16174653585) (lf 1062965523690389572) (lf 16174653585) (lf 16174653585)) (lf 974937) (lf 8523817079)) (node (node (lf 87420906365067) (lf 109962706092076) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737953542169) (lf 8707628891700623392780) (lf 35737953542169) (lf 35737953542169)) (lf 8389402717) (lf 3547567)) (node (node (lf 84628054252196339615170568) (lf 136354475212896) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 140200686117047) (lf 855777398426681386) (lf 140200686117047) (lf 140200686117047)) (lf 16040911015) (lf 3309929)) (node (node (lf 1368103) (lf 950336496316022792) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 8707718980185845383210) (lf 1679437) (lf 1679437)) (lf 8523751535) (lf 15033720928))) (node (node (node (lf 9740205143287027277830) (lf 9298239956233342550032) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1482805) (lf 9002650693891923230728) (lf 1482805) (lf 1482805)) (lf 2023623) (lf 13872496543863466033208)) (node (node (lf 88520417992845) (lf 131953475846196) (lf 88520417992845) (lf 88520417992845)) (node (lf 12953526453) (lf 134149814779916) (lf 12953526453) (lf 12953526453)) (lf 1826975) (lf 3440927)) (node (node (lf 86871821664394) (lf 9150512888952648220702) (lf 86871821664394) (lf 86871821664394)) (node (lf 1630403) (lf 1062977066146562152) (lf 1630403) (lf 1630403)) (lf 136904835899593) (lf 3506553)) (node (node (lf 1908921) (lf 1098994316951322636) (lf 1908921) (lf 1908921)) (node (lf 8707854107422429315212) (lf 8560145031993947045938) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1974385) (lf 918828892922937388)))) (node (node (node (node (lf 1204357) (lf 1144030866671910996) (lf 1204357) (lf 1204357)) (node (lf 7315234829) (lf 129756533358700) (lf 7315234829) (lf 7315234829)) (node (lf 6510190665) (lf 129755526299716) (lf 6510190665) (lf 6510190665)) (lf 68727597867061)) (node (node (lf 10403029131) (lf 9150395792063801491480) (lf 10403029131) (lf 10403029131)) (node (lf 134702591025317) (lf 127552476479496) (lf 134702591025317) (lf 134702591025317)) (lf 15101272217) (lf 1144052860663513322)) (node (node (lf 117108257235091) (lf 139650862661696) (lf 117108257235091) (lf 117108257235091)) (node (lf 1024053) (lf 1062937482922655764) (lf 1024053) (lf 1024053)) (lf 1925315) (lf 3375425)) (node (node (lf 123708011454623) (lf 9371873829932193398836) (lf 123708011454623) (lf 123708011454623)) (node (lf 5302198343) (lf 8781478931584518651940) (lf 5302198343) (lf 5302198343)) (lf 68727060930637) (lf 1144021517400522768))) (node (node (node (lf 2483101701) (lf 116557896908816) (lf 2483101701) (lf 2483101701)) (node (lf 7449600043) (lf 14161428530) (lf 7449600043) (lf 7449600043)) (lf 1744981) (lf 136905641074869)) (node (node (lf 112711552835717) (lf 109961766567966) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010591510958326464662) (lf 10738565132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2056415) (lf 115457101795695841518534718)) (node (node (lf 10671562903) (lf 116562057658446) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956063) (lf 9003056024455457079316) (lf 69823350956063) (lf 69823350956063)) (lf 15906676933) (lf 3408215)) (node (node (lf 1368227) (lf 9371954901322555981888) (lf 1368227) (lf 1368227)) (node (lf 972888033719779464) (lf 93469628776486) (lf 972888033719779464) (lf 972888033719779464)) (lf 132507057627309) (lf 13087703092))) (node (node (node (lf 1105927) (lf 7600959357463881646096) (lf 1105927) (lf 1105927)) (node (lf 16174817425) (lf 15570985064) (lf 16174817425) (lf 16174817425)) (lf 581655) (lf 17114800375)) (node (node (lf 113810124972175) (lf 123156845821996) (lf 113810124972175) (lf 113810124972175)) (node (lf 11511056563710617616408) (lf 97865930522636) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 15101305037) (lf 3326217)) (node (node (lf 88520954912905) (lf 138554572243056) (lf 88520954912905) (lf 88520954912905)) (node (lf 139650863194294) (lf 1098971778305130538) (lf 139650863194294) (lf 139650863194294)) (lf 1908841) (lf 3285391)) (node (node (lf 15503515783) (lf 950363984107126792) (lf 15503515783) (lf 15503515783)) (node (lf 59928551661581) (lf 107763548586026) (lf 59928551661581) (lf 59928551661581)) (lf 132507192090831) (lf 16644333688))) (node (node (node (lf 10268778631) (lf 98966247473176) (lf 10268778631) (lf 10268778631)) (node (lf 3557187621) (lf 1062937482117349384) (lf 3557187621) (lf 3557187621)) (lf 6510288981) (lf 136905641238713)) (node (node (lf 10805715087) (lf 105565330604086) (lf 10805715087) (lf 10805715087)) (node (lf 16711622837) (lf 10738581518) (lf 16711622837) (lf 16711622837)) (lf 1013431976714764448) (lf 3227941)) (node (node (lf 10551960982613777367054) (lf 9297969755648862617644) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681079912863791333380) (lf 16375873652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16712081641) (lf 3391869)) (node (node (lf 368683) (lf 1004393985898496014) (lf 368683) (lf 368683)) (node (lf 100949364644899552838074382) (lf 129754318340146) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7584194665) (lf 1080971124496269356)))) (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 950363985986175012) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510190609) (lf 134155988795496) (lf 6510190609) (lf 6510190609)) (lf 112434676543674628493180980)) (node (node (lf 11476787339) (lf 9297978751853001097240) (lf 11476787339) (lf 11476787339)) (node (lf 1098979476296319140) (lf 6124958620587021942796) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1007709) (lf 139105067245805)) (node (node (lf 117110136316053) (lf 123158724870216) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389140525) (lf 6789140490831622602772) (lf 8389140525) (lf 8389140525)) (lf 7315726437) (lf 3547567)) (node (node (lf 123708011454609) (lf 7822284278442500816950) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503843527) (lf 8707718976887310499876) (lf 15503843527) (lf 15503843527)) (lf 110016824881924623630434348) (lf 878301993096364056))) (node (node (node (lf 4630814725) (lf 138548129792016) (lf 4630814725) (lf 4630814725)) (node (lf 7449403407) (lf 1098994319904112696) (lf 7449403407) (lf 7449403407)) (lf 102762974726248130400632852) (lf 134705544077493)) (node (node (lf 918828891648401546) (lf 123155906297886) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653869361651826838) (lf 7010501415318493364236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1728667) (lf 1148555360443678942)) (node (node (lf 12282159251) (lf 138552290541646) (lf 12282159251) (lf 12282159251)) (node (lf 516127) (lf 765702107344224292) (lf 516127) (lf 516127)) (lf 15369543845) (lf 3318163)) (node (node (lf 10773132750418740527108) (lf 8855355999663247949896) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1044953874296242312) (lf 6789203553321033809962) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 139104127393965) (lf 13087801408))) (node (node (node (lf 11208351879) (lf 8265060158517142978576) (lf 11208351879) (lf 11208351879)) (node (lf 92487031301390908245950482) (lf 15839518828) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1827033) (lf 16577880247)) (node (node (lf 7600770206283894702214) (lf 139649520484396) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101717107974297) (lf 8707718963693170966540) (lf 101717107974297) (lf 101717107974297)) (lf 16980353229) (lf 3293461)) (node (node (lf 7969714099905612644488) (lf 139654889193596) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362592313) (lf 11946688562) (lf 4362592313) (lf 4362592313)) (lf 136905372803303) (lf 3178869)) (node (node (lf 1515687) (lf 1004380791624548364) (lf 1515687) (lf 1515687)) (node (lf 130306960629957) (lf 129753781469226) (lf 130306960629957) (lf 130306960629957)) (lf 140203773485263) (lf 17047249022))) (node (node (node (lf 110510650499205) (lf 112160387203096) (lf 110510650499205) (lf 110510650499205)) (node (lf 64324987412501) (lf 8707601867903835865096) (lf 64324987412501) (lf 64324987412501)) (lf 6510288969) (lf 9187586568371679461560)) (node (node (lf 10805715081) (lf 131953610063926) (lf 10805715081) (lf 10805715081)) (node (lf 136902151184537) (lf 6789203537927871021070) (lf 136902151184537) (lf 136902151184537)) (lf 876645) (lf 3211559)) (node (node (lf 105014166282391) (lf 7822284277342989189172) (lf 105014166282391) (lf 105014166282391)) (node (lf 112713432342661) (lf 7231889378995314442276) (lf 112713432342661) (lf 112713432342661)) (lf 7449976939) (lf 3408255)) (node (node (lf 1053936882281627786) (lf 116009215361044) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1071978770998018190) (lf 8707908139066776682552) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16175194345) (lf 1144021519950659638)))) (node (node (node (node (lf 1335435) (lf 86871082516496) (lf 1335435) (lf 1335435)) (node (lf 15906218149) (lf 1071979318001647654) (lf 15906218149) (lf 15906218149)) (lf 7583899665) (lf 136905641320629)) (node (node (lf 42334217707533) (lf 9150485864056349065240) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 81373255860236) (lf 1499191) (lf 1499191)) (lf 614427) (lf 139105000063196)) (node (node (lf 954862087250813074) (lf 139651399532616) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 532543) (lf 93468420816916) (lf 532543) (lf 532543)) (lf 7315693637) (lf 3293509)) (node (node (lf 1008911880453079184) (lf 9150539923744552026166) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1646665) (lf 107763145932836) (lf 1646665) (lf 1646665)) (lf 132507057873101) (lf 1080971123154092056))) (node (node (node (lf 13221568645) (lf 9150395787665754980368) (lf 13221568645) (lf 13221568645)) (node (lf 1581229) (lf 1062972120357503038) (lf 1581229) (lf 1581229)) (lf 8117540287063797563540) (lf 9150688575524852891828)) (node (node (lf 2080514063) (lf 139648580960286) (lf 2080514063) (lf 2080514063)) (node (lf 66524279136309) (lf 91268860657676) (lf 66524279136309) (lf 66524279136309)) (lf 9224371956932425629850) (lf 9408965512754617893054)) (node (node (lf 1253401) (lf 136353669906516) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 1062940782262845478) (lf 8523341879) (lf 8523341879)) (lf 16577798375) (lf 3490145)) (node (node (lf 12148056197) (lf 9298276015816687157320) (lf 12148056197) (lf 12148056197)) (node (lf 15772262603) (lf 7010591503803715354666) (lf 15772262603) (lf 15772262603)) (lf 9298240007368015970476) (lf 13691805772))) (node (node (node (lf 1122313) (lf 9298086833846011674640) (lf 1122313) (lf 1122313)) (node (lf 1089971177462849698) (lf 7231754255613330292744) (lf 1089971177462849698) (lf 1089971177462849698)) (lf 1728711) (lf 9372063017957968363702)) (node (node (lf 1187857) (lf 112162266251316) (lf 1187857) (lf 1187857)) (node (lf 136902151184567) (lf 127552744914956) (lf 136902151184567) (lf 136902151184567)) (lf 778271) (lf 3490073)) (node (node (lf 7969822190145161560200) (lf 7084369466302363254814) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953526433) (lf 882809991307231294) (lf 12953526433) (lf 12953526433)) (lf 16712016103) (lf 3375481)) (node (node (lf 1351817) (lf 950357387305697292) (lf 1351817) (lf 1351817)) (node (lf 1062970472097464516) (lf 8781478939281100046386) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1080995317913796814) (lf 1135014319085289502))) (node (node (node (lf 10268844169) (lf 136349643374616) (lf 10268844169) (lf 10268844169)) (node (lf 31339638464533) (lf 93467615510536) (lf 31339638464533) (lf 31339638464533)) (lf 5973286937) (lf 8523849851)) (node (node (lf 10403094675) (lf 109964048269376) (lf 10403094675) (lf 10403094675)) (node (lf 516139) (lf 104463134605326) (lf 516139) (lf 516139)) (lf 1990885) (lf 3162419)) (node (node (lf 8191210140627843104910) (lf 9150485879449511854132) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377247941) (lf 6789203550022498926628) (lf 125908377247941) (lf 125908377247941)) (lf 15906726091) (lf 3539327)) (node (node (lf 24741897609229) (lf 1098994317488193556) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583948877) (lf 134152767569976) (lf 7583948877) (lf 7583948877)) (lf 16577896691) (lf 1144021520621748288))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080976073842098252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020201997) (lf 116011228725310) (lf 3020201997) (lf 3020201997)) (node (lf 7584096335) (lf 130854635290686) (lf 7584096335) (lf 7584096335)) (lf 9224480056519836713138)) (node (node (lf 2885787659) (lf 6715425574329711493144) (lf 2885787659) (lf 2885787659)) (node (lf 99517816152213) (lf 8707745983091911983112) (lf 99517816152213) (lf 99517816152213)) (lf 14564368537) (lf 16980599019)) (node (node (lf 83418980840614172431630340) (lf 131954281152576) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 532525) (lf 765699907515662356) (lf 532525) (lf 532525)) (lf 1892547) (lf 3277113)) (node (node (lf 123705863954585) (lf 8855364995867386429492) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670170696942895236) (lf 97867541135396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16846250155) (lf 900827137522073616))) (node (node (node (lf 1089541) (lf 109960827043856) (lf 1089541) (lf 1089541)) (node (lf 2886000655) (lf 950367285460631602) (lf 2886000655) (lf 2886000655)) (lf 1728707) (lf 139104933028021)) (node (node (lf 95117487743109) (lf 98966650126366) (lf 95117487743109) (lf 95117487743109)) (node (lf 93696104730989123407855638) (lf 882793497290637324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1810635) (lf 14093884496544902398014)) (node (node (lf 3691192343) (lf 136353133035596) (lf 3691192343) (lf 3691192343)) (node (lf 69823350956087) (lf 101165002326036) (lf 69823350956087) (lf 69823350956087)) (lf 15638241477) (lf 3391829)) (node (node (lf 352291) (lf 8265060184905422045248) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 129753378816036) (lf 128106595147973) (lf 128106595147973)) (lf 132507057823949) (lf 11544059948))) (node (node (node (lf 13221666949) (lf 8855301925681393827856) (lf 13221666949) (lf 13221666949)) (node (lf 1581201) (lf 14161576004) (lf 1581201) (lf 1581201)) (lf 729111) (lf 8121147447)) (node (node (lf 113809185431691) (lf 112161729380396) (lf 113809185431691) (lf 113809185431691)) (node (lf 66524816023605) (lf 93467883945996) (lf 66524816023605) (lf 66524816023605)) (lf 6241820749) (lf 3178761)) (node (node (lf 10330573028832560988168) (lf 138553498501216) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 140200686117023) (lf 882798996190953514) (lf 140200686117023) (lf 140200686117023)) (lf 16577781927) (lf 3342697)) (node (node (lf 10847144912192639614982) (lf 1004379691844468744) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7315497029) (lf 104465013653546) (lf 7315497029) (lf 7315497029)) (lf 7584211023) (lf 15033983072))) (node (node (node (lf 9740205143287027277828) (lf 9298275985030361579536) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3825639475) (lf 81372987424776) (lf 3825639475) (lf 3825639475)) (lf 1630359) (lf 113643491687329514818043960)) (node (node (lf 9731956877) (lf 136351522422836) (lf 9731956877) (lf 9731956877)) (node (lf 106115288703129) (lf 8707529813608332689422) (lf 106115288703129) (lf 106115288703129)) (lf 1843297) (lf 3473695)) (node (node (lf 1302559) (lf 9298086841542593069086) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 1071986464424575084) (lf 1663171) (lf 1663171)) (lf 16712016101) (lf 3539321)) (node (node (lf 1908873) (lf 14161117196) (lf 1908873) (lf 1908873)) (node (lf 1062970472097415308) (lf 8707718984583891894322) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 62129856946281) (lf 918841537910636588)))) (node (node (node (node (lf 1335429) (lf 1144037463741677664) (lf 1335429) (lf 1335429)) (node (lf 11611234469) (lf 1310803) (lf 11611234469) (lf 11611234469)) (node (lf 7583932489) (lf 130855037943876) (lf 7583932489) (lf 7583932489)) (lf 66528305913909)) (node (node (lf 11476770955) (lf 9297969744653746339864) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025301) (lf 129751499767816) (lf 134702591025301) (lf 134702591025301)) (lf 16711885001) (lf 2072701)) (node (node (lf 117110136283283) (lf 112163608428616) (lf 117110136283283) (lf 117110136283283)) (node (lf 1024045) (lf 1071944682177413140) (lf 1024045) (lf 1024045)) (lf 1925283) (lf 3440961)) (node (node (lf 106113677861009) (lf 9372026952319524274228) (lf 106113677861009) (lf 106113677861009)) (node (lf 13893181639) (lf 9002839860469435924516) (lf 13893181639) (lf 13893181639)) (lf 68727060930605) (lf 13087473688))) (node (node (node (lf 4630585349) (lf 123154966773776) (lf 4630585349) (lf 4630585349)) (node (lf 7449436175) (lf 950367285863284792) (lf 7449436175) (lf 7449436175)) (lf 64327135043605) (lf 139104664461525)) (node (node (lf 774698310208405636) (lf 112160789856286) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9076653869361651925158) (lf 6272631652368769122316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1826971) (lf 140204578889919)) (node (node (lf 10268893319) (lf 123159127523406) (lf 10268893319) (lf 10268893319)) (node (lf 516151) (lf 127553281785876) (lf 516151) (lf 516151)) (lf 15906676901) (lf 3424599)) (node (node (lf 1400995) (lf 9372062987713613070400) (lf 1400995) (lf 1400995)) (node (lf 1044945627757707400) (lf 6789203551122010554406) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104127590605) (lf 12215148598))) (node (node (node (lf 2617319431) (lf 8265042144118633463824) (lf 2617319431) (lf 2617319431)) (node (lf 131954281644176) (lf 15570108511) (lf 131954281644176) (lf 131954281644176)) (lf 974871) (lf 16712130791)) (node (node (lf 113810124955787) (lf 131952938975276) (lf 113810124955787) (lf 113810124955787)) (node (lf 11511308769138242404404) (lf 8560117989505461846028) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 16980386013) (lf 3244301)) (node (node (lf 101715631349909) (lf 139654083887216) (lf 101715631349909) (lf 101715631349909)) (node (lf 1144019871287656606) (lf 11409817642) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 66528037642313) (lf 3375473)) (node (node (lf 127005875298439) (lf 950367282642059272) (lf 127005875298439) (lf 127005875298439)) (node (lf 130305886871749) (lf 8707908131370195288106) (lf 130305886871749) (lf 130305886871749)) (lf 140203907735783) (lf 16644595832))) (node (node (node (lf 110511187370119) (lf 100065759117336) (lf 110511187370119) (lf 110511187370119)) (node (lf 3557187605) (lf 6272631650169745866760) (lf 3557187605) (lf 3557187605)) (lf 5973385289) (lf 1121531563521933528)) (node (node (lf 88520417976457) (lf 109963377180726) (lf 88520417976457) (lf 88520417976457)) (node (lf 136901614280857) (lf 8560027918612425900046) (lf 136901614280857) (lf 136901614280857)) (lf 1013431976714764448) (lf 3309861)) (node (node (lf 86441664369572064459407374) (lf 8264961099116549947444) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115941660810297348) (lf 91270471270436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175145161) (lf 3416479)) (node (node (lf 94569476931722) (lf 1004396184921784334) (lf 94569476931722) (lf 94569476931722)) (node (lf 1071978770998051014) (lf 104465953177656) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1657386792662171752) (lf 1116987276527599660)))) (node (node (node (node (lf 1335431) (lf 6641512492847125954576) (lf 1335431) (lf 1335431)) (node (lf 130303739125925) (lf 1071979317867429924) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583932433) (lf 130857722298476) (lf 7583932433) (lf 7583932433)) (lf 112434676557187076642734132)) (node (node (lf 11476885643) (lf 9371765728147973521432) (lf 11476885643) (lf 11476885643)) (node (lf 1098979476296319124) (lf 6272532573176966791180) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 761883) (lf 1139548161054703836)) (node (node (lf 117110136283269) (lf 131954818023496) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389042221) (lf 9002749779680795328532) (lf 8389042221) (lf 8389042221)) (lf 7852597349) (lf 3178821)) (node (node (lf 864779649745617040) (lf 9371810780636921724982) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13893165191) (lf 104464611000356) (lf 13893165191) (lf 13893165191)) (lf 110016824868412175078228012) (lf 878307490654584856))) (node (node (node (lf 9463472261) (lf 139647641436176) (lf 9463472261) (lf 9463472261)) (node (lf 7449600015) (lf 14161477688) (lf 7449600015) (lf 7449600015)) (lf 134704738771141) (lf 9298276040563618513108)) (node (node (lf 918828891447050372) (lf 131951999451166) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515577) (lf 8560027917512914272268) (lf 1515577) (lf 1515577)) (lf 2056395) (lf 1148555360443547838)) (node (node (lf 10671546503) (lf 139651802185806) (lf 10671546503) (lf 10671546503)) (node (lf 1040447) (lf 1062939682751217700) (lf 1040447) (lf 1040447)) (lf 9003074085041038983332) (lf 3375457)) (node (node (lf 10773348923200854310916) (lf 8855365006862502707272) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 8560090984400371990570) (lf 1663051) (lf 1663051)) (lf 9298240007368016167116) (lf 13423108168))) (node (node (node (lf 13355835527) (lf 8855355968876922372112) (lf 13355835527) (lf 13355835527)) (node (lf 100617462112403) (lf 15973736558) (lf 100617462112403) (lf 100617462112403)) (lf 1777863) (lf 17114783975)) (node (node (lf 927820697673220230) (lf 100067638165556) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 136901614297269) (lf 104463000387596) (lf 136901614297269) (lf 136901614297269)) (lf 794719) (lf 3375385)) (node (node (lf 7969822190145161576596) (lf 7379472335485979164702) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 175926223028280) (lf 855785095008075832) (lf 175926223028280) (lf 175926223028280)) (lf 132506789404873) (lf 3195253)) (node (node (lf 1368201) (lf 950340894631034892) (lf 1368201) (lf 1368201)) (node (lf 121509793800333) (lf 130853293113386) (lf 121509793800333) (lf 121509793800333)) (lf 140203773452495) (lf 878300893987373086))) (node (node (node (lf 10268778629) (lf 116558433779736) (lf 10268778629) (lf 10268778629)) (node (lf 3825639461) (lf 7231889363602151653384) (lf 3825639461) (lf 3825639461)) (lf 8120967257) (lf 1121531562716496056)) (node (node (lf 720655664502898824) (lf 136351656640566) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711622809) (lf 8707691943194918322190) (lf 16711622809) (lf 16711622809)) (lf 942183) (lf 3260711)) (node (node (lf 105014166282383) (lf 9298023803242437673012) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377215173) (lf 8560054952304818077732) (lf 125908377215173) (lf 125908377215173)) (lf 7315742763) (lf 3441023)) (node (node (lf 128654337392778) (lf 950360686377500692) (lf 128654337392778) (lf 128654337392778)) (node (lf 8781650092016033906830) (lf 127555697705016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175177961) (lf 954870336271843392)))) (node (node (node (node (lf 1597579) (lf 94567664025616) (lf 1597579) (lf 1597579)) (node (lf 15906218125) (lf 14161330214) (lf 15906218125) (lf 15906218125)) (lf 7584096273) (lf 139104664576213)) (node (node (lf 81000834017446539126980612) (lf 8265096191712208519192) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772796967) (lf 738678309214519308) (lf 31339772796967) (lf 31339772796967)) (lf 1007643) (lf 1139548161054703836)) (node (node (lf 954862087049461892) (lf 113263388508236) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592287) (lf 6789203541226405904404) (lf 4362592287) (lf 4362592287)) (lf 7315693605) (lf 3342661)) (node (node (lf 1008911880453030032) (lf 9371900852629469298742) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 7047028805) (lf 8707908128071660404772) (lf 7047028805) (lf 7047028805)) (lf 139104127639757) (lf 1135014318682636312))) (node (node (node (lf 10000375941) (lf 9297969740255699828752) (lf 10000375941) (lf 10000375941)) (node (lf 1417361) (lf 1071972722542493758) (lf 1417361) (lf 1417361)) (lf 9003002018649834406036) (lf 9298262528114529304756)) (node (node (lf 43432789811215) (lf 98967589650476) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737953558553) (lf 6567806579146423091212) (lf 35737953558553) (lf 35737953558553)) (lf 1810525) (lf 3162371)) (node (node (lf 31337759285257) (lf 138552693194836) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216672799) (lf 11141382182) (lf 69823216672799) (lf 69823216672799)) (lf 15638257863) (lf 3514795)) (node (node (lf 15369412773) (lf 8855365009061525962828) (lf 15369412773) (lf 15369412773)) (node (lf 13758980235) (lf 8707691958588081111082) (lf 13758980235) (lf 13758980235)) (lf 9298240007367613317292) (lf 13826023502))) (node (node (node (lf 40133852274697) (lf 9150539902853831098384) (lf 40133852274697) (lf 40133852274697)) (node (lf 8929043885775664726162) (lf 76974940848136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 2023635) (lf 2039929)) (node (node (lf 1140973581) (lf 113261777895476) (lf 1140973581) (lf 1140973581)) (node (lf 12416639129) (lf 8781713105571002810380) (lf 12416639129) (lf 12416639129)) (lf 1843423) (lf 3522841)) (node (node (lf 253979) (lf 8264961087021922041886) (lf 253979) (lf 253979)) (node (lf 106115624272032) (lf 12751994942) (lf 106115624272032) (lf 106115624272032)) (lf 15638257865) (lf 3408249)) (node (node (lf 1908901) (lf 950360685840629772) (lf 1908901) (lf 1908901)) (node (lf 990904631520952460) (lf 9002839868166017318962) (lf 990904631520952460) (lf 990904631520952460)) (lf 1144046262788374734) (lf 1144021518340046878))) (node (node (node (lf 110511187435657) (lf 138548666662936) (lf 110511187435657) (lf 110511187435657)) (node (lf 3557072917) (lf 101164197019656) (lf 3557072917) (lf 3557072917)) (lf 8120901657) (lf 1024123)) (node (node (lf 12013707411) (lf 112163071557696) (lf 12013707411) (lf 12013707411)) (node (lf 417835) (lf 127552879132686) (lf 417835) (lf 417835)) (lf 1876163) (lf 3359031)) (node (node (lf 8191210140627843072142) (lf 9298059832039456702516) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747289221) (lf 7010564478907416199204) (lf 117111747289221) (lf 117111747289221)) (lf 15906726059) (lf 878285499884830736)) (node (node (lf 59926403964965) (lf 14161182740) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302231057) (lf 8560172060188781084734) (lf 5302231057) (lf 5302231057)) (lf 16846332147) (lf 918844288233209928))))) (node (node (node (node (node (lf 1106053) (lf 1080980469741125716) (lf 1106053) (lf 1106053)) (node (lf 7315234853) (lf 116011631378500) (lf 7315234853) (lf 7315234853)) (node (lf 6510206993) (lf 8707908145663846449220) (lf 6510206993) (lf 6510206993)) (lf 2007157)) (node (node (lf 2885804043) (lf 7822230218754297856024) (lf 2885804043) (lf 2885804043)) (node (lf 134702322573477) (lf 107761266884616) (lf 134702322573477) (lf 134702322573477)) (lf 15101272265) (lf 17114816755)) (node (node (lf 10182981059645083369476) (lf 136352327729216) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1024065) (lf 882793497827508244) (lf 1024065) (lf 1024065)) (lf 1892515) (lf 3391803)) (node (node (lf 106113677910161) (lf 9150512901047276126260) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670172895966150788) (lf 7010591500505180471332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15772246187) (lf 918841536031588368))) (node (node (node (lf 872488965) (lf 112159850332176) (lf 872488965) (lf 872488965)) (node (lf 7449436199) (lf 1062965522482430002) (lf 7449436199) (lf 7449436199)) (lf 1990867) (lf 136905641205973)) (node (node (lf 112709673787525) (lf 100066161770526) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015777091751) (lf 1044923083876270092) (lf 105015777091751) (lf 105015777091751)) (lf 2056413) (lf 14093884496544365527102)) (node (node (lf 3691241495) (lf 138552156323916) (lf 3691241495) (lf 3691241495)) (node (lf 4362592287) (lf 104463537258516) (lf 4362592287) (lf 4362592287)) (lf 15638241445) (lf 3539285)) (node (node (lf 417827) (lf 9298113881832055013440) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 130852890460196) (lf 128106595131529) (lf 128106595131529)) (lf 139104396091597) (lf 13087637548))) (node (node (node (lf 13221798021) (lf 9298023783451228373008) (lf 13221798021) (lf 13221798021)) (node (lf 1974465) (lf 1062977069569114216) (lf 1974465) (lf 1974465)) (lf 778263) (lf 8523800631)) (node (node (lf 87420906365063) (lf 113261241024556) (lf 87420906365063) (lf 87420906365063)) (node (lf 66524279119897) (lf 7010564465713276665868) (lf 66524279119897) (lf 66524279119897)) (lf 8389369941) (lf 3211529)) (node (node (lf 10330573028832560971784) (lf 139653010145376) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140200551833759) (lf 1044928582776586282) (lf 140200551833759) (lf 140200551833759)) (lf 15503777959) (lf 3244397)) (node (node (lf 12282290311) (lf 116009215262728) (lf 12282290311) (lf 12282290311)) (node (lf 5167947789) (lf 8560172049193664806954) (lf 5167947789) (lf 5167947789)) (lf 8523735119) (lf 16107462768))) (node (node (node (lf 84122371432583) (lf 86871619387416) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339638579237) (lf 765699906710355976) (lf 31339638579237) (lf 31339638579237)) (lf 2023575) (lf 13872496543862660726840)) (node (node (lf 88520417992841) (lf 138550545711156) (lf 88520417992841) (lf 88520417992841)) (node (lf 136902151184565) (lf 81373390077966) (lf 136902151184565) (lf 136902151184565)) (lf 1585320401457348696) (lf 3490079)) (node (node (lf 10551960982613777399830) (lf 9372080983420424912926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 15839002732) (lf 1613893) (lf 1613893)) (lf 15638241481) (lf 3187075)) (node (node (lf 1044936279761125512) (lf 116009215311886) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1695823) (lf 104465550524466) (lf 1695823) (lf 1695823)) (lf 7584211053) (lf 1008900885470511148)))) (node (node (node (node (lf 1597573) (lf 1135039060579942512) (lf 1597573) (lf 1597573)) (node (lf 11611234445) (lf 1728672) (lf 11611234445) (lf 11611234445)) (node (lf 5167980561) (lf 129757942218856) (lf 5167980561) (lf 5167980561)) (lf 68727329169461)) (node (node (lf 13624254603) (lf 9371756720948718764056) (lf 13624254603) (lf 13624254603)) (node (lf 134702322458773) (lf 134149546344456) (lf 134702322458773) (lf 134702322458773)) (lf 14564270233) (lf 8389566573)) (node (node (lf 99516071190661) (lf 113263120072776) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362510381) (lf 1098966279941685268) (lf 4362510381) (lf 4362510381)) (lf 1990819) (lf 3506497)) (node (node (lf 123705863905425) (lf 9298276004821570879540) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503794375) (lf 101166076067876) (lf 15503794375) (lf 15503794375)) (lf 62129722466349) (lf 774708756306296856))) (node (node (node (lf 4630618117) (lf 131951059927056) (lf 4630618117) (lf 4630618117)) (node (lf 4228177935) (lf 1044951124375568440) (lf 4228177935) (lf 4228177935)) (lf 102762974726248130400632900) (lf 139104664461493)) (node (node (lf 918813498284261508) (lf 113260301500446) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653869361651925142) (lf 6567779557548658819084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1728715) (lf 140204578824383)) (node (node (lf 12282175639) (lf 131955220676686) (lf 12282175639) (lf 12282175639)) (node (lf 4228309023) (lf 129752305074196) (lf 4228309023) (lf 4228309023)) (lf 16443547845) (lf 3490135)) (node (node (lf 1466531) (lf 7600977402648716738632) (lf 1466531) (lf 1466531)) (node (lf 8560262138234951729288) (lf 127554489745446) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104127590573) (lf 13087719478))) (node (node (node (lf 9597689991) (lf 8855337954478412857360) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 1099008065611399276) (lf 1466419) (lf 1466419)) (lf 103367511432038938879508502) (lf 16712130743)) (node (node (lf 113810124955783) (lf 136350985551916) (lf 113810124955783) (lf 113810124955783)) (node (lf 106115288719541) (lf 8707691942095406694412) (lf 106115288719541) (lf 106115288719541)) (lf 14832804045) (lf 3326221)) (node (node (lf 119307817394325) (lf 138555109113976) (lf 119307817394325) (lf 119307817394325)) (node (lf 139650863194270) (lf 855781796473192498) (lf 139650863194270) (lf 139650863194270)) (lf 13282160193960349040712) (lf 3457393)) (node (node (lf 1035927981061849222) (lf 1062965519663857672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 127554758180906) (lf 112713566560397) (lf 112713566560397)) (lf 132507192058063) (lf 16912769148))) (node (node (node (lf 84122371432581) (lf 105563317338136) (lf 84122371432581) (lf 84122371432581)) (node (lf 7852171315) (lf 7231862342004387381256) (lf 7852171315) (lf 7852171315)) (lf 8120901717) (lf 1121531563521933496)) (node (node (lf 9731940489) (lf 116560447045686) (lf 9731940489) (lf 9731940489)) (node (lf 12953526425) (lf 8707601871202370748430) (lf 12953526425) (lf 12953526425)) (lf 123709958095008) (lf 3326245)) (node (node (lf 88521357615247) (lf 9371765743541136310324) (lf 88521357615247) (lf 88521357615247)) (node (lf 117111747322053) (lf 6567806592340562624548) (lf 117111747322053) (lf 117111747322053)) (lf 16712016073) (lf 3359103)) (node (node (lf 128654404575394) (lf 1071979316391034894) (lf 128654404575394) (lf 128654404575394)) (node (lf 999912930287337614) (lf 8560172056890246201400) (lf 999912930287337614) (lf 999912930287337614)) (lf 132507192107241) (lf 954870335600754742)))) (node (node (node (node (lf 1597575) (lf 7084234350616960499728) (lf 1597575) (lf 1597575)) (node (lf 130303739125901) (lf 14161313828) (lf 130303739125901) (lf 130303739125901)) (node (lf 7584096329) (lf 134156257230956) (lf 7584096329) (lf 7584096329)) (lf 139104933028083)) (node (node (lf 13624500363) (lf 9371810764144247308312) (lf 13624500363) (lf 13624500363)) (node (lf 1098977826827436180) (lf 8707502790911056789516) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 679963) (lf 139105000128748)) (node (node (lf 810731505810817156) (lf 136352864600136) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564735) (lf 90169885884436) (lf 1564735) (lf 1564735)) (lf 7047258181) (lf 3195205)) (node (node (lf 1008894837821472912) (lf 9298059833138968330294) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503777927) (lf 8560172045895129923620) (lf 15503777927) (lf 15503777927)) (lf 110016824881924623227781164) (lf 900827138058944536))) (node (node (node (lf 10000343173) (lf 9150296708473952649232) (lf 10000343173) (lf 10000343173)) (node (lf 1360147564766511118) (lf 1044951124778221630) (lf 1360147564766511118) (lf 1360147564766511118)) (lf 134704470204565) (lf 9298276040563618513076)) (node (node (lf 918828891648401540) (lf 136350046027806) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737953558581) (lf 8707601870102859120652) (lf 35737953558581) (lf 35737953558581)) (lf 1663131) (lf 1148555359906676926)) (node (node (lf 12282224791) (lf 123159530176596) (lf 12282224791) (lf 12282224791)) (node (lf 8523341855) (lf 11007164452) (lf 8523341855) (lf 8523341855)) (lf 7047274535) (lf 3408225)) (node (node (lf 88255274414894044026257412) (lf 9298113886230101524552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302231115) (lf 8707664936990316838954) (lf 5302231115) (lf 5302231115)) (lf 9298240007368016167084) (lf 13423370312))) (node (node (node (lf 13356032135) (lf 8855364976076177129488) (lf 13356032135) (lf 13356032135)) (node (lf 133602945179827) (lf 16376291444) (lf 133602945179827) (lf 133602945179827)) (lf 2023641) (lf 17114783927)) (node (node (lf 927828394321764490) (lf 105565196386356) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12953526455) (lf 107761535320076) (lf 12953526455) (lf 12953526455)) (lf 778319) (lf 3408153)) (node (node (lf 7969822186296669536392) (lf 9371720695450234617886) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691389089) (lf 1062950677867495480) (lf 106115691389089) (lf 106115691389089)) (lf 16175145191) (lf 3309941)) (node (node (lf 1908903) (lf 950350790235832332) (lf 1908903) (lf 1908903)) (node (lf 130305886822541) (lf 134151828045866) (lf 130305886822541) (lf 130305886822541)) (lf 9372026984762366017742) (lf 954870333990141982))) (node (node (node (lf 110511187370117) (lf 123155503644696) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825639445) (lf 8560054936911655288840) (lf 3825639445) (lf 3825639445)) (lf 6510288921) (lf 1121530463204868280)) (node (node (lf 3422724115) (lf 138550679928886) (lf 3422724115) (lf 3422724115)) (node (lf 9150449853405433594008) (lf 8781505941087655018510) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1892581) (lf 3326247)) (node (node (lf 8191075032088930599054) (lf 7600959377255090946100) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111478853765) (lf 8707628904894762926116) (lf 117111478853765) (lf 117111478853765)) (lf 16040960235) (lf 3473791)) (node (node (lf 1417261) (lf 950367283447365652) (lf 1417261) (lf 1417261)) (node (lf 5302231113) (lf 129754720993336) (lf 5302231113) (lf 5302231113)) (lf 132507124990184) (lf 1135012670153392192)))) (node (node (node (node (lf 1335443) (lf 98965710602256) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 1071979318270083114) (lf 130303739076749) (lf 130303739076749)) (lf 12396716463577138528272) (lf 139104664576181)) (node (node (lf 9887797121270128132100) (lf 9298113859841822457880) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638441930791) (lf 747685508469276684) (lf 34638441930791) (lf 34638441930791)) (lf 104576584825608356753915930) (lf 139104597410012)) (node (node (lf 954862087250813060) (lf 116561923440716) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8523358271) (lf 7010564470111323176980) (lf 8523358271) (lf 8523358271)) (lf 6778560549) (lf 3457359)) (node (node (lf 1335331) (lf 7527172407557188288576) (lf 1335331) (lf 1335331)) (node (lf 4899512329) (lf 8781695104366632828964) (lf 4899512329) (lf 4899512329)) (lf 139104127639725) (lf 1144021517937393688))) (node (node (node (lf 11074117765) (lf 9371756716550672252944) (lf 11074117765) (lf 11074117765)) (node (lf 1974445) (lf 14161526846) (lf 1974445) (lf 1974445)) (lf 9002984002601856041108) (lf 9298276040562678857908)) (node (node (lf 5301739535) (lf 100067101294636) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023607) (lf 7010528436916257636364) (lf 66524816023607) (lf 66524816023607)) (lf 6510321749) (lf 3318163)) (node (node (lf 10330428896601853558792) (lf 139652204838996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8523341855) (lf 801734202898137130) (lf 8523341855) (lf 8523341855)) (lf 16577847527) (lf 3539297)) (node (node (lf 125906229502117) (lf 8855446073854818779212) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772278987) (lf 101166478721066) (lf 15772278987) (lf 15772278987)) (lf 1957999) (lf 14228414548))) (node (node (node (lf 9740205138888510980100) (lf 9298113855443775946768) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1089970077883973778) (lf 5460875831733246869512) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1728663) (lf 66528306077753)) (node (node (lf 1140973577) (lf 116560312827956) (lf 1140973577) (lf 1140973577)) (node (lf 16711622839) (lf 129751768203276) (lf 16711622839) (lf 16711622839)) (lf 1827023) (lf 3359007)) (node (node (lf 10671579283) (lf 9371765731446508404766) (lf 10671579283) (lf 10671579283)) (node (lf 565315) (lf 1062957274937262148) (lf 565315) (lf 565315)) (lf 136905372803301) (lf 3424633)) (node (node (lf 15637717129) (lf 1004407179904008204) (lf 15637717129) (lf 15637717129)) (node (lf 1062962225558880396) (lf 101167015591986) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1144046262788341966) (lf 819749701120606252))) (node (node (node (lf 13490069641) (lf 139648178307096) (lf 13490069641) (lf 13490069641)) (node (lf 7852171301) (lf 7231979435594699227144) (lf 7852171301) (lf 7852171301)) (lf 15101272277) (lf 1040507)) (node (node (lf 7748434236364146507923) (lf 113262583201856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228276267) (lf 129751902421006) (lf 4228276267) (lf 4228276267)) (lf 1876131) (lf 3424567)) (node (node (lf 8191210140077751713934) (lf 9150503893848021368884) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172896167502018) (lf 8707664933691781955620) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16846282987) (lf 10939924496)) (node (node (lf 3020251149) (lf 116009483894820) (lf 3020251149) (lf 3020251149)) (node (lf 6510207049) (lf 107764890763326) (lf 6510207049) (lf 6510207049)) (lf 16443662515) (lf 927851487487967304))))) (node (node (node (node (node (lf 1138821) (lf 1080980471888609364) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 127557510103144) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583948817) (lf 127556503011396) (lf 7583948817) (lf 7583948817)) (lf 68727597867093)) (node (node (lf 9597722763) (lf 8264952076524132401176) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 8707908112678497615880) (lf 134702322573461) (lf 134702322573461)) (lf 16711950553) (lf 17114816747)) (node (node (lf 99516071190675) (lf 138551351017536) (lf 99516071190675) (lf 99516071190675)) (node (lf 434221) (lf 1044923084413141012) (lf 434221) (lf 434221)) (lf 1990891) (lf 3350935)) (node (node (lf 123705863954577) (lf 9298086853637220974644) (lf 123705863954577) (lf 123705863954577)) (node (lf 1630279) (lf 8707691955289546227748) (lf 1630279) (lf 1630279)) (lf 1941613) (lf 1008913528579162128))) (node (node (node (lf 1409359877) (lf 113259361976336) (lf 1409359877) (lf 1409359877)) (node (lf 4228210703) (lf 1098994319501459506) (lf 4228210703) (lf 4228210703)) (lf 1728659) (lf 136905641205941)) (node (node (lf 112711552868493) (lf 105563719991326) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015642841255) (lf 1062937482385784844) (lf 105015642841255) (lf 105015642841255)) (lf 1810587) (lf 14093884494345342271550)) (node (node (lf 10268893331) (lf 139651667968076) (lf 10268893331) (lf 10268893331)) (node (lf 8523358271) (lf 9002893894868871446548) (lf 8523358271) (lf 8523358271)) (lf 16443613413) (lf 3359063)) (node (node (lf 1351843) (lf 8855446067257749012544) (lf 1351843) (lf 1351843)) (node (lf 1044953874296258756) (lf 7010528451209908797478) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 139104396091565) (lf 12080930868))) (node (node (node (lf 7231862348606289805445) (lf 7527172381168909221904) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1974417) (lf 15570108499) (lf 1974417) (lf 1974417)) (lf 974919) (lf 16712130803)) (node (node (lf 113809185431687) (lf 116559775957036) (lf 113809185431687) (lf 113809185431687)) (node (lf 66524816023577) (lf 8707664920497642422284) (lf 66524816023577) (lf 66524816023577)) (lf 15101305045) (lf 3293449)) (node (node (lf 88520954929301) (lf 136355548954736) (lf 88520954929301) (lf 88520954929301)) (node (lf 105565935550622) (lf 1062942981286101034) (lf 105565935550622) (lf 105565935550622)) (lf 9076870068535266164902) (lf 3342701)) (node (node (lf 15503646887) (lf 950360685572194312) (lf 15503646887) (lf 15503646887)) (node (lf 7315496973) (lf 8707746001783609655338) (lf 7315496973) (lf 7315496973)) (lf 140203907735787) (lf 16107724912))) (node (node (node (lf 9731907719) (lf 94568200896536) (lf 9731907719) (lf 9731907719)) (node (lf 31339638579221) (lf 855771899257929736) (lf 31339638579221) (lf 31339638579221)) (lf 9076798002143725928598) (lf 13872496542763149099064)) (node (node (lf 9731956873) (lf 139650057355316) (lf 9731956873) (lf 9731956873)) (node (lf 12416622745) (lf 1062937482520002574) (lf 12416622745) (lf 12416622745)) (lf 123709958095064) (lf 3522847)) (node (node (lf 10551960982613777399822) (lf 7527082324569524437036) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 15973220462) (lf 46734412161093) (lf 46734412161093)) (lf 136905372803273) (lf 3219847)) (node (node (lf 1400875) (lf 1004392886386851854) (lf 1400875) (lf 1400875)) (node (lf 7449731087) (lf 127555295051826) (lf 7449731087) (lf 7449731087)) (lf 7584211049) (lf 1080958479508570156)))) (node (node (node (node (lf 1138823) (lf 1144052856904466556) (lf 1138823) (lf 1138823)) (node (lf 15906218155) (lf 1826976) (lf 15906218155) (lf 15906218155)) (node (lf 7584096333) (lf 130857453863016) (lf 7584096333) (lf 7584096333)) (lf 112434676557187077582389300)) (node (node (lf 10403045515) (lf 8264961083723387158552) (lf 10403045515) (lf 10403045515)) (node (lf 828761849185206420) (lf 6051171644292049518604) (lf 828761849185206420) (lf 828761849185206420)) (lf 16711884953) (lf 14020088513050675347548)) (node (node (lf 117108257235077) (lf 116561655005256) (lf 117108257235077) (lf 117108257235077)) (node (lf 8389140533) (lf 10738630676) (lf 8389140533) (lf 8389140533)) (lf 8929278100447367282850) (lf 3522881)) (node (node (lf 123708011454617) (lf 7527136373262611120182) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490512007) (lf 8560145024297365651492) (lf 13490512007) (lf 13490512007)) (lf 68726792233005) (lf 878300893584719896))) (node (node (node (lf 2483200005) (lf 136349106503696) (lf 2483200005) (lf 2483200005)) (node (lf 7449600039) (lf 1062965522885083192) (lf 7449600039) (lf 7449600039)) (lf 102762089264516544363790356) (lf 139104664330421)) (node (node (lf 7527046280383705464964) (lf 116558836432926) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076626847213796245654) (lf 6789140486433576091660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2056403) (lf 140204310388927)) (node (node (lf 10671546515) (lf 136353267253326) (lf 10671546515) (lf 10671546515)) (node (lf 8523341879) (lf 130851816718356) (lf 8523341879) (lf 8523341879)) (lf 16443547813) (lf 3391835)) (node (node (lf 1351717) (lf 8265060189303468556360) (lf 1351717) (lf 1351717)) (node (lf 1044953874296258696) (lf 129753513033766) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 130307497500845) (lf 12886237248))) (node (node (node (lf 11208302727) (lf 7600977371862391160848) (lf 11208302727) (lf 11208302727)) (node (lf 3691421747) (lf 15839420524) (lf 3691421747) (lf 3691421747)) (lf 1777875) (lf 17114783987)) (node (node (lf 711647915559436422) (lf 138550008840236) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12416639157) (lf 101164465455116) (lf 12416639157) (lf 12416639157)) (lf 16980353237) (lf 3178773)) (node (node (lf 6789122479188201341064) (lf 139654620758136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581121) (lf 1062947379332612146) (lf 1581121) (lf 1581121)) (lf 13282196222757368004680) (lf 3482023)) (node (node (lf 1368229) (lf 14161084424) (lf 1368229) (lf 1368229)) (node (lf 130305886871693) (lf 9003074050948594499626) (lf 130305886871693) (lf 130305886871693)) (lf 140203907735759) (lf 16913031292))) (node (node (node (lf 9731907717) (lf 109961363914776) (lf 9731907717) (lf 9731907717)) (node (lf 29140480991253) (lf 8560027915313891016712) (lf 29140480991253) (lf 29140480991253)) (lf 5973385241) (lf 1121531563521802424)) (node (node (lf 10805715085) (lf 123157516910646) (lf 10805715085) (lf 10805715085)) (node (lf 16711688377) (lf 93468018163726) (lf 16711688377) (lf 16711688377)) (lf 123709958062240) (lf 3162407)) (node (node (lf 105014166282395) (lf 7527136372163099492404) (lf 105014166282395) (lf 105014166282395)) (node (lf 125907840344261) (lf 7010528450110397169700) (lf 125907840344261) (lf 125907840344261)) (lf 9150666052579048063176) (lf 3383707)) (node (node (lf 1053936882281627786) (lf 14966439950) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1071978770998050958) (lf 107764488110136) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16175194349) (lf 1135014320695902262)))) (node (node (node (node (lf 1204363) (lf 9297843639466133225488) (lf 1204363) (lf 1204363)) (node (lf 11611185293) (lf 14966620196) (lf 11611185293) (lf 11611185293)) (node (lf 6510157841) (lf 134156391448686) (lf 6510157841) (lf 6510157841)) (lf 136905641320661)) (node (node (lf 7453250302387237781643) (lf 7822320290746845429784) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098979476296204436) (lf 720657313635139596) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1007691) (lf 139105000128732)) (node (node (lf 954846693886673028) (lf 138551887888456) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362592311) (lf 91269397528596) (lf 4362592311) (lf 4362592311)) (lf 7852630117) (lf 3227973)) (node (node (lf 1008911880453079192) (lf 9298077847537477845046) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8486430125394151096454) (lf 8707745998485074772004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104396091627) (lf 954870333587488792))) (node (node (node (lf 11074084997) (lf 9297870661063897497616) (lf 11074084997) (lf 11074084997)) (node (lf 1360147564766478350) (lf 1062965523287736382) (lf 1360147564766478350) (lf 1360147564766478350)) (lf 9003002018649834406084) (lf 9298276040563618382004)) (node (node (lf 1171471) (lf 138549069316126) (lf 1171471) (lf 1171471)) (node (lf 31339772813337) (lf 90169349013516) (lf 31339772813337) (lf 31339772813337)) (lf 2056347) (lf 1148553160883421374)) (node (node (lf 12282159239) (lf 131955623329876) (lf 12282159239) (lf 12282159239)) (node (lf 4228309023) (lf 765703206855852070) (lf 4228309023) (lf 4228309023)) (lf 16040927463) (lf 3440993)) (node (node (lf 12148121765) (lf 8855446071655795523656) (lf 12148121765) (lf 12148121765)) (node (lf 13893214411) (lf 97867943788586) (lf 13893214411) (lf 13893214411)) (lf 8855504637150434525356) (lf 13691543628))) (node (node (node (lf 7305658333200028598407) (lf 9150512881256066826256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 819754100241744018) (lf 720652915320127496) (lf 819754100241744018) (lf 819754100241744018)) (lf 1777815) (lf 16577781943)) (node (node (lf 927828394321764486) (lf 109963242962996) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 106115288719513) (lf 8707908114877520871436) (lf 106115288719513) (lf 106115288719513)) (lf 1040479) (lf 3424537)) (node (node (lf 7969822190145161576584) (lf 6715425577628246376478) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953575585) (lf 12349341752) (lf 12953575585) (lf 12953575585)) (lf 136904835915977) (lf 3252619)) (node (node (lf 1515685) (lf 1004393985764278284) (lf 1515685) (lf 1515685)) (node (lf 130306960629901) (lf 7010591508201761865778) (lf 130306960629901) (lf 130306960629901)) (lf 1144046262788374758) (lf 1080971123556745246))) (node (node (node (lf 13490004101) (lf 131951596797976) (lf 13490004101) (lf 13490004101)) (node (lf 7852204085) (lf 8707628889501600137224) (lf 7852204085) (lf 7852204085)) (lf 8120901705) (lf 2056315)) (node (node (lf 10134659219) (lf 139650191573046) (lf 10134659219) (lf 10134659219)) (node (lf 516147) (lf 9002866869972572291086) (lf 516147) (lf 516147)) (lf 1925349) (lf 3457327)) (node (node (lf 8191210140627843104918) (lf 8265042163909842763828) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571875973) (lf 93469494558756) (lf 125907571875973) (lf 125907571875973)) (lf 16846266603) (lf 3506559)) (node (node (lf 3020251173) (lf 1062965520469164052) (lf 3020251173) (lf 3020251173)) (node (lf 6510207053) (lf 130854232637496) (lf 6510207053) (lf 6510207053)) (lf 7852679219) (lf 1135014321366990912)))) (node (node (node (node (lf 1597587) (lf 100065222246416) (lf 1597587) (lf 1597587)) (node (lf 1062944631225090188) (lf 14161362986) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 696403) (lf 139104933028069)) (node (node (lf 112709673787531) (lf 9298275989428408090648) (lf 112709673787531) (lf 112709673787531)) (node (lf 93694038668630720082395158) (lf 765699906978791436) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1827037) (lf 2089087)) (node (node (lf 1237015) (lf 123158993305676) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 97866467393556) (lf 4362592311) (lf 4362592311)) (lf 15906709733) (lf 3244369)) (node (node (lf 303139) (lf 8265042170506912530496) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 127554355527716) (lf 57729259970569) (lf 57729259970569)) (lf 130307900154029) (lf 10940039198))) (node (node (node (lf 13221601413) (lf 7379562399781945344016) (lf 13221601413) (lf 13221601413)) (node (lf 12953428113) (lf 14966833214) (lf 12953428113) (lf 12953428113)) (lf 9003002017000365523092) (lf 2023543)) (node (node (lf 5301854223) (lf 105564659515436) (lf 5301854223) (lf 5301854223)) (node (lf 66524279136281) (lf 8560054939110678544396) (lf 66524279136281) (lf 66524279136281)) (lf 6510321741) (lf 3350935)) (node (node (lf 10330573028832560988180) (lf 131956428636256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115691372703) (lf 828755800662409258) (lf 106115691372703) (lf 106115691372703)) (lf 16040911047) (lf 3211625)) (node (node (lf 8412526040113556504708) (lf 9372081009808703979598) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893197963) (lf 8560145027595900534826) (lf 13893197963) (lf 13893197963)) (lf 69826572574799) (lf 14228676692))) (node (node (node (lf 9740205143286557491204) (lf 8855446040869469945872) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1089971177395601554) (lf 7231763262812585050120) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1826967) (lf 13872496543863466164312)) (node (node (lf 79724190736521) (lf 123157382692916) (lf 79724190736521) (lf 79724190736521)) (node (lf 136901614297241) (lf 130851279847436) (lf 136901614297241) (lf 136901614297241)) (lf 2089183) (lf 3408159)) (node (node (lf 10671579275) (lf 9371810767442782191646) (lf 10671579275) (lf 10671579275)) (node (lf 1614019) (lf 13154648132) (lf 1614019) (lf 1614019)) (lf 132506789388489) (lf 3449251)) (node (node (lf 1515657) (lf 950367282910494732) (lf 1515657) (lf 1515657)) (node (lf 1062970472097464460) (lf 7231979458684443410482) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1144045712696983758) (lf 900814494413422636))) (node (node (node (lf 13490135177) (lf 7600770210677578252312) (lf 13490135177) (lf 13490135177)) (node (lf 7852171285) (lf 8560145008904202862600) (lf 7852171285) (lf 7852171285)) (lf 14564368585) (lf 17114833147)) (node (node (lf 1220629) (lf 116561118134336) (lf 1220629) (lf 1220629)) (node (lf 11585104751532353863706) (lf 130851414065166) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 1925351) (lf 3506487)) (node (node (lf 88521357598865) (lf 9298077846437966217268) (lf 88521357598865) (lf 88521357598865)) (node (lf 7822338331541218279556) (lf 8781451909986754379812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040943819) (lf 13087408144)) (node (node (lf 7315234859) (lf 116009618112550) (lf 7315234859) (lf 7315234859)) (node (lf 7583948873) (lf 127556100358206) (lf 7583948873) (lf 7583948873)) (lf 16577880243) (lf 1135017070347386952))))))
set_option maxRecDepth 524288 in
private def p24864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32ee65d83529a03136c275c48909d5127e253849f1a01357e03d8c589abb136c276406d98aa1d6a032c06d00ca0082382c76b0e09356e20f836708591bee3b786fa99c7107c25e8c1d0c16338a3aac7550df5356667a87588e4f0e243b787270899355e32786530a1d355667e83529aa7126c676471189b61214273470f8e221c3a6a8c7750e3b1d3c38e4d4f8cfe1aca6a6c05b0285352e3178d49899e1a5a614c643057230a26a3c4d30c8619f41978d458d4633dc2724d4386562d6a21dc1110875350623b854b0cc934fe26b833d19d134f60648c4c9a771a0434b4d3789ae191469b4cb189c20cfc658804d02f532c6270833f1a0632c40ae80209a1f133c21d47398e121c343b7873b0dba1ce468781649937108464d4ceb99d6048439e81650dcf1c443734d39899213a269bc3390d451bf63af86fc9a6b1cdc36bc75f0dad34ce32586470a1d34c6384870d0ede1cec36e873902ca124c2724cb999721db2697c4df068605dc25b86b29a5b048c1968d2c9a0b341436e4d2d88ea134c0ad8c3f02c934ae34386850a1d34a600b80b29a4f03241f64d258842133421d4d23884210ea690c36d086d347e1db83da9a3b108421b4d1b8e761ce268cc4d1194b15d42f68ca484af03ec12b4d178cfe1a5a61fcc3f027d34560908ce09a27132c34b4ccd8aba3332688c4d9017205a2687c44309c9343630c86270a1d342e26c833102c934262e385cb0a1d341e15b82a299ab135c66a4d058ede1cca681c4e1067e340609a817699ab1394399876f0dba1db466a4cff82be03040ba472385821c8a66cc46f083e3362380c7110e0133f639c873b0e191c8e20f846f0242040409f86d30daa1dbc3b586dd0e460594249843099f7122c2b3867299b7336c3914cf98cf230746768cf78e6633d63b7876c99e713442d2869899e3135c32283230d4533be3998c1c99db135c322833b0d4533ae23a84e499d317043524cd389b6334a673c38b075d33963b5876899c7315c2184ce189b20c6c0ad816499a3123c1788cd099bf107c234843119bb315c60e4cdb8ed61dc266cc431027e335e391876b0da933560b2844b0d45334e2438cc299a306040948152999f14dc3584ccd8c92137c2a8850f0d0e171c3584ccb825a054a664c4210c4a31742874cc78c2a187c28746e58e761b92662c64d0cdd330e26584ea998311943374cbf8cc232f639c873b0ec132ee36e8cb98ede1c2265bc12d0caa0ab265ac4df0c921aca2ddc4db0b7532ce240866e9963057c0bb41b3806206ca657c4cd06da10e2656c2c708f6050a377c08b18dd151602e86ef0eca1b0a2a1c5450a86119a655c5810bad32a632a86b2994f1d8436cc73b0db1329628f85b6842b038c05541f18af6022c10a81f0816b024c25c40b18162001c05a4ca38af607b2650c46502a932760d68c9c993f14b431a4c6b88a611546354c9d81f60a1c63a4c9b898e10ea64cc09103dd325e25c808d079a02ca38cc7310e3132561e783d70971324e1c683ae992300ec08a4c8f8a6a153a646c20d011607aa2b9c5730b25322e10681f0871f0e3c0104c8988fe119a33ac043086a046a336c66d08aa19d2643c5750b69321626886968eab1dbc3ac46bb8a0e175a001c6bb00051be629585b4870b0d7c1ea83848db711fc21d43cb87a20f2c25c46c18eca1be235ec6c10db5184625983de820b184408286bd0ea91a5634a84a50d3931ce1af838480ab01542334747834e31ca35fc6bf0e8d320e3b286ee990315dc2bc84b898ff15d42eb4c7d8a1e00840e5850f0042195c63dc1370561096e0d3852f0bfa06fc004825a98f315ec0f7475786be011429883808da30d7c022853107051af635e86d087c7115c15843dd87c6128c1ee47458d961c5e3ab87168dd31d140dac7570dd100be28d802f036931de2c2809503e131d62fe825c98e714bc2fe825d001206fa637c58103dd16ee263847d09d116e62dc84f70b7526ee3b786dc935b14dc61948638a6e15ba42ac5290d25035e22686e10ebe1caa06ac0d5001e035a427c5fd050a18e2424c8491376213c20583f510a92126431884f109a0fe4424486390c626c41fd89b290c7104c20389ac90b720e442d860d10c526ee20c840d080226ea608cc6f182131c641c888900b625e2427c84f10a60ffc4234c6f982a178c60b4c6d86a61d743af870a98d7136c35884b307d531a626d848509d1319e26d842108fa119a632c4db090e13aa625c4db1895312626e8c4898c7022c10680aa98c316042ec4c5f8b0607ba1d8c15f00410eae1d88453075521fe05c887e98bb15fc2be84b898b712340aa487f817a21fa62cc48d02ad315e39a8c558ed61c8a629c15f012d314624284db188e128c2734c4f85ce04440aa4445889611143514c4d89ba0e2c625c3b707d931261c583f0988f0e2c26d83ec988b136c26484e698870edc1ec4c418c0209722eec58103e5176e2ee84ff0bb530fe36e876f0da530f616f848f02ad30ee26c815b0cfa059c61cc6a302b31b9439d8776829f056422b814e986f04bc0ae817c986b17440694c338a4215ba618c59b185f16ac2874c2d86062322615c59d0b5a143a614c24f0545309e0918101028130962308455184701fc1d64c2188f60afc3304c1f8642306a60ec4d308d212f42724c1b824a0592046c089011a12e260cc03b0159) (q (ReplayFast.packedGroup 6 0x5a40ac86a299db33b46ac8c208e53107c1d783ab070e0d943948c55085938de35e877884a704c41294e35812231ba653ce27194e3082711c33b1c4633b2719c033015e003c0404e318cfa38be32086a29c5b17143534da9857e36a2715c38b07d9362e6c58dc10d2d315e1b38c569c530eec1ed4e2782460afc0a14e258c8235123b5c1370ed5388e3bb8e218dca05a270fc48709cd315e25e8607183a315c2164e1b80fa386a70eccf709c9386e245856d19cd386609780209c2f190470ac6790d452c161b38b049b4f122c2b68da70759384e04b802084a7094c07e4e118a5a0e02707c06d085938361db83ea8c7b132c6ae46378c7a13e431b4e0b890e13ba704c67d065a30e2703c12f01f938163ab82969c0717043534c7b838a31ea700c4c708fa139a6ffc0450a6206fa6fec5cf1bc719fc3584dd39bc61ac26d5c5490ccd369e23086709a8f34746918113070134c623086729a17010c1c04cdf876e0fb2664c5c106721a9a658c1211a15328e291837c99170e2c1d34c278902309a627c035007210e261dc3791a39309e26384e68ed704c401047678c2e33223b2c48f1ba51d7e6d38daa8ebb04d465844d389a634c239cc4d30e711d4e25e8cde8e471364391474988e6351a3a1c46f184d1cee19a8c3a836714740d947318356328a0cfc1ab191500be0cf802e84a3120c627416789b2059a0d2c1a504a10da61ae836886d70d741b54431883e10c2216c41f08591a8e26b86a282d713640b5416989b205a2352c4d70d491a8626b86a08d53135c35443e989aa0fa20d8c19f03611cb639d872c8e5f1d9c3a947158ece1c52226c75f08991cae3af875c893b1dac24e47078e0e1d0a38dc7070e351b1e39886c68e071d2438140038eca000a24ec72f09391136395844c8e5b1cb422647298e5211326bfc67d02b635fa0e1c535034306840e14dfb824a059626c81649bf307b428381eb002e0972657c47f099a32ba353c4d70d4d30863218c20983f136460f4437899e10da667c4df199d36b62478dac9bef06446ae4257835a095a661c4df198532660d58c988ddf06ac377484f8a5e213a63ac1ad18e91d1e142874684b70a1412d4c5f8356317a620c1ad188117760d585dc837f069c0df437d86be0df21c1c35f0705180e212860281fb109c07e41cd835207320f5c1ab03d513a626d84e8887f108421f4439884210e221ec42108790dfe1af837e87030d7c1c043ed89ba0fb2277c4db09dd0e5e1b0839683e706ac0f941ed835607b20f7c1ab03dd0fbe26e83ee87d713741f543f189ba0fc21f9c4dd07e51ae626f86b88d63137c35846b589be1ad212ec1ad04b9097e0d6825e84b306b412c4c3d825a30f20bdc4e102f505d6270817482ef13840bb417989c205e2359c4df0d651ade26f86b69beb121469c4df38cfe32d26f8c3411ad507c60d581f098ef06ac63b4def890a311261bc4e1186d333634386850b963334686866c82fb13840be4ded871a119a6f5c3b707bd37a62458de78ace19aa6f2cd590cc110de210862b086d333e3298cce9bc718ac30d8d089bc319fc6544ddf8b2e355a34ec5a10c5a1a726eec4dd0716119a6edc3391a8933fe2708cfe9bb30d941d44dd78a920e9a69cc4db1a71375626d848b09dd374e32482eb0c3319bc33986191999374606080c50041373e047816089cb134c2724dcd876e372e26483d89b930b440888d689b8f136409081649b8b188c3374dc399720d4a36ec0ff02a5110e22186dc9b831a0c340850e9b7716846dd4dbf8cfe33ca6dec4cb09d936ee2cb850e9b730c7c1a94db789961c423b7c6650eb21db63b784d70eda1a8a6dac4db198536ce3b7876d1a6d36c6399876f0eda33a633e8ce89b5f193431182d30cdd33a619984d719d134de33e8d3699ab335422184411871365e6cb866a9b5b193416f867289db136c0c384ec9b57137c2e786b10d6a19541a34d2789c20e2c6934da98c86199221dc483087532a627083451951369e27085cf01921ac423083f09af319f426b8d789b4b0294010442f883e10ba273c4db09cd358626c8d608dbb13641a987090e161dbc3af86dd0eba059422586649b4716f46244da18aea355a6cfc367180d343e2408d0e9a33346434a4d9d8bda16da6cdc1a705213666324866e9a9318846a44ceb89b233aa21dc62f087531be0d58c6e9b2f17b434a4c1b89b20cec60d4d95883e03fc2184d9387523646231815098f300cc0554145835631e209ec145088604f26c7c4cb09d7136c0c184ea9b1b1bec3844d218dae1c2a687c4211a1d32be2108d208e9f1084657474d8e9e1d32660c4571981362e32585510cd510de1b984368db71084267862f0db5362617586230d2a36243374d0f8c42343a21dc421099e10ea6c2c12909c205fc0ba815702a603046c24d898b42165c6994d8789a21a626c2c10700c9360e3ba86f78e9e1bda3b4c42108750aae15587689b0319f46bfc3351873135c61c4d6d88f635b26bec06d0cc135ee089810b004135e619986a29aef118c23082ac9aeb133c34d4d738c0a1a526b8c3b7097135be330827f027d32fe2398c1d0c1632fa6a2c4d3098219e46a24d6d827e329c33042ab8ed61d6a154c2a908ca0aaa61ccc3902c935ae32a8d4e9ad304b46b3c48302a5353e26f8d4e9acb0b341ad4d63883e181c2184d6182ca) (ReplayFast.packedGroup 6 0xbbc176887905aa23cc25e84690566048c69a47638cc60bbc3b1894099b30574703495b84b218042fe86968ec7198c17688750cc60bbc17682e105aa1d8c49a810111360acc4ad8cd9027e1b4c37d88ef1e2e251266cc12311dd256e3058ec302020acc66c83150686256c0918f1518513b0e184894299b3040415988ef0246336425d8b268ec7198c17682d5126a0acc47781010242182c44d813f0d7a1d8c3218f28985f15d46174e5f89a238de2d88698963b0cac58e4e1982ba12e261fc5a70d310cde19b8c3e9a2f3cfc7a18e708cc70d643314ced89962c9e6a7867f0c9e1a5c7618698961b24e408088788e8704cc70c466385aa0b8417682ef1e82198c43c82b31272238c47987430c1a18f44a647439272238c080846f1e9e39b449189151c6e1c9435e87431aba132c31b836707422c9a3aac46d08ee225a331c6631e9a0bb416a82b310e621ac236860b0c8639b47a7886f10e2130c7a346639e9a0b54159847b19da2c3447689370246198c30286091276132c634890f0a961d5468b893c8eab190c78b87550cc9198e16a8b0d11da048c3218ced126e0b841778f4d08f60acc72f84e918d21154487854b0cc61d6437d8f3d1ea2353c18a8c289cbf132c79e4b29965213a422a84571a5d1cb63968664994712141d74b29894e12941a18e5f06861aca593cb2719462ca2676cf4d05aa2c344768d5d0946132c49d86091cda243c7a7891d1ea620a4277845319da0fd44944ced87da0fac06485cf115e33b449e4f539cda243c7a7840d12393d4678b893c961b3d34080860b1e820bbc170863d0c6e2c326b9c5a71ae51c9e26a87269afb181c6be4f4f899235727a6cf4905de0b8431e863711ca181c5b44f4b8b4e1a527a4c2e111b93d1e1b38d7d9afa10b279fc1251e7d3bd60808ef49e8b141c2db4f438dca1bfa7a0c2ed05c2046279fc32d18513cf631b8b68987f049461f8dfa9e7707a45e14f398a0218e279bc0411e6b14bc0df4c038b82300a799c4bd0e91226e239889a9e631a0434c4f2f808631ca796c49109c9226e236847b113538de26184308a7714ec29c8466828338dc0a04f2b897a10c2794c661184211b444d4ef78a423bda10ec52b043a06fa793c4bd1cc93c96091813e9a6b04fc69a84e49e47182c2618e649e430d9c2174f1f8c1620ea57bc0b915ed379633c8de50d45266e320864313353bd62628ef49e3b124c2488c388e031c043bc4f1b88da181c2628e649e3334dc3b986d7027d35b60918d6c9e2f0cbc6144f158dfe1b6409f489d8c16182444e4f13984235666ac8d369e23190c6f28d369e1f01fc16d812d18b13bae77583a69e1b18b434a4e4b9b6e132c2d28e4b19e53c2e2d28c429e1304946884f078eda1cca08ec4d10b4a0f6208cc11d00120462782c6070cc135e63998cf51af13c0e2458567074d3bd6091860d1de9333632486b3199a1ada780c64101721cea662c2d9198936063228d809db7132c2438eda9dff36c460e4efd807a02aa77dc09100413be6311866c9def147c34a46f98af61be2676c67919d93bd615b8cd89de7128c2734ef1811607ba777cc1d1837306c3994eed8be619b2775c03918e53ba61b184b89d633ac4773c8bf1dcb09144654ee38a5e18ca65eccbd18393b862e783ea9a0b341460e4edf8996387a76dc67f0c9237cc35883551b3219cc34c861f0c2a14dc7604eb1917e3ac40c88eda9dbb12942734edb90363b6c20c88c09db7206c6f7841311853b662b1866c9bb719146ed4ed7937639c276ac41511813b4e16c8ed18d661adc6cc86730d0e1a1429b85210a1d344619b8d109d9f34ac3584ecd983a0cb40ad8733137637ea758c8c9117e219c4638c1d0e6626ec658841b1d613b2e19881669d93056c19a867d19a93b1e01e81be9d8b190433045658ab615942874ec38a4e18e2760c5750a1d3afe2b2836f074d3af60ac8e629d7715b43394eb9983a3ade3998eb5937632c60ad8cb09d670d0469586b29cc7056c7314eb1903606144504eaf8ba617442874ead82be032c0ba4eab872e119a704c1251c1101b6216806d0cbd1cb639687609d5314b41be4ea78ec23a9668d84e49d4717ec31a4ea18b4a16841c04e9f810e02aa74ec2b90cc13a6e23083ae9d3319fc34d4e9787160faa74acc311b821a4a6efc5a11bbd0dfe01f837e9d2700fc29683829d2302ec0b34e8f891e15a417986729d1b031c0104e8b870614a41ef4e8980a20732743c6490ce5186632486189d0b01e40a74e838cfe3a0632486b09cff01e40ab4e7d88a6118c0aa4e7b8c8a385273cc5630a1d39de1db83f29ceb14c46394cbf8c8632fa739c12902ad39c6196815b1bf539be2ba85b69cdb12142774e6b89923192722c47f099e16943a7836d1c8939a61a281769ccf02ec39d4e659afa10c2731c3351b8d319e01f8380872b0e546334e61810e02ba72fc46502ed39762b482e90cd9396e1678b569cb312cc1f04e57838e195c2a34e558caa0d1435c4e0982b63822729c08100220452728c10119b1393e6e084b89b2b18146ca4e4d858a04fc22586609c9712cc1ef8e4987b200fc1c14e478996139a722c3d907ba0eec66bc03b015504f666b813c9c870ee42874e41986238fe1dc83d884ab194412a86029aa7126c3514c1b937633d46a98c1a9c7b143c71dc3bd0b920faa71cc0b9067a))) (q (q (ReplayFast.packedGroup 6 0x97c00b8c3502fa06540aa807f10912e9e1a78ac7051e3ac40c0810701aa384a0e6c34f0022097c5638eb1030201a406a8056809f353c23084550cfe1ad46f88ba70b8e17442ba8699039a1344027824303aa2ffe1d78848974f353c6ab867f1a9e115442a86b51be23a2432781cd0d7a090c0e9800500222e9c12f8f54974f0d6c6a7846508aa37cc6d08ced0236129c0aa817d03292e3e07183ec964f19fc35a8bff0aea2e3c11c8d4f1be22c9c7a48f47039a2e9a593cbff164e0984126862d0a560cdc1484f1d800e005c08b4bff964e08e433f8d4b17fe1a642688df11a9e1ad45c78695049a18b41218f470c9e0d3c5d381a9039e07541708245051e07341ad8f2f002a3ac46128eaf10912ffe11c867f0d3213446a786b5164e1a54316824301623d1c17b8ad0974f0bec5d34b8f85ee2e3a5dfcbcd03ee2e7a5c7cf33177e3c7433f86b50aea08e45938d4f0ca6116c6f984df0bde3cfc5c78f490b6e1344170824306b617641db84b917fe15bc626816d1ea12e3e77b852b171d3c7633f86b504723cfc7948ef71e393ca66a7867f0d6a15d47a48239164e194c22d8df309be0d3c2f785b709a21a5c3178f290ade0b84121835b0bb23ac41db8c4d030212e47a8c08f019d2efe7a88d4f0cfe1ad411c8699164e1a543168f4709a22b4412180b0971f2efc0fb8b8e9e8f06ac2c08f4703dd3d4611c867f164e098435a8df11e7e3d42799c239164e19fc35a8df11e661a642688f3f048602c456882611ea322f414d82fb066e2ee2568cf51178207f45684f5183fe082455e4f338486353c329867f0d6a17bc2ba85d90472093459382e11eaa3ccc3278f531ea23aba7aac1bb0c5a0a427a9c1a717253d4627d801b06c600341af85b701563d3626883da9e93004c00a8d569e6706bc33f86b50aea15240e08b27049a353c170828f05220d6c0f2862d0c5e052401a8f33022d2e9e17b8ba69e8f006c6ab4b27964e37c411c88bb049e22f2794c2f71e3b0bec5df4dcf830205da593cd4f0ca6118422d84550cfe1ad46f984df03ea3d1c593869910aa15d47998f1d0bde16dc2ec83b709720fb47948dce9e3b353c33f86b503ea3d1c34c8f1d1e8607d417b82fb1e92080c79f8abc9e9307d479f8b6e953f063c6da4a9b953e07dc54d4f4789a207d433f86b51e7e090c7a1830705ee0bec40e88d901322af26d0cd4f08aa19fc35a8df3164e1a6442a8da09e87353c22d84550cfe37cc26f80b109a22eac5934f1d8aea14ac78e81be99af023466b4855899e18ac42a8d1c9e832aa45b2820116950bf617e8b4a9e7f16040f64b7d80e601a40104ac79e7e2df40fd81f9158d2df65be820115593cfe5da8b6d040e2aea5ebc01702352bc65788bd69757023444280aa95e308841138bab1d122bc279ec575192a02ac0b08f2902f53cce00e801f1aad3ca606485d89e3b002c0068d569d1315047444f1788e6139219bc2e105da0cdc4344f1592d21392331c67f099e198a76bc6b50d6e194c695488b8ad6339a19bc337111610c417782e105aa0acc121881d11c6234c20b88d70e9e104446c4ecd819a032c0104ec3807e36ce04380ac9adb18146574d118082011421c4c1b8a0614242ec46b989ee17620e6c1cd0ca6150435c497f824a190c239833b12d23c7427249699b661cca4b3cc1b09c9198e34c86630d2d1d3e23f8caf0e9e181407f8d6c9027204c2c5858912cd204e4bf858d12d10cde17782e111c637ec0c482e1114610c419b82ed05c20b5443484c708fa03fc69188d30c0a30844698ed70eb10cde6fd82ed05c20b5446981891146056c0c882b31a22204c23d83369a23049468886e10dae21a4726c47b027d37ee2dd84309adb190c6b64dd388fa131c65fcd1d197e348a6e8cc2b0d31341612c86010bfe1aca65fc043022932f66e08ea2981f0efc0104b0d88fe1d3a445c2e111bd221601d803f08711c962a58c0e8763381c1d846638cfe377c6e943b19ba204ce703817b02f204cc1d8406f80de019c010421d807a0872218c4310cc60b8439288de9107021c069472588620b8439282ef11c51c96442888b110610c417082d50c0e1c94469489b88ea1392445c4311e91221635e843105c22392441c2e105de1af4218866305da0b541598889110e2214441888b1136190c3038cbd0cc11af621882ed05c221a4218866305c21af446f47638122177235ec43105de0b8435e88e28eb734146fd46bd85c21af421888dc8d7b10c417082d511a61af4302843105c21d6c3b1499b8726031c1f647639e66239a3adc75b06863b34451475b8f521e9c33f8d4f0d6a194c32786951bbe30bc470840f11b11af635e8725997a308235ec43105c20b544694431961a1d8c17686631136266c65f860b097a04042188c550eb61c9435e8e4c997f1d8c4cd8b0d05da0b541598cbf10d530a6283863893370bb458682d5133623b44398123062a345c61488af0dfa0d0c3b98d371279266e16a8b0d05da23b44398123133624f46b7cd370e023c5a4cdcec305aa0b8417682ef0cc61d8c58688ed10e6048c4cd889b05662c9c25d8d6e933718fc6a7899a9d870bb43318b0d11361d8c16a82b31276182426084e50e6e1cac330864311d935be27287370e561b5c6b74b0d85de2c3449c4d358c8a3512586c76305de0bb45868d349c0f057409781769a6b) (ReplayFast.packedGroup 6 0x10da797c67d063a38ba76dcedb19a5303e1f883ef0726303a644c42119113ca614b828f0bfa18ca032c17f0252055c67f80649007108c1b0848f0c92119a3f4c6230d291f8e3f185890b1e1fa23f1c8030b161f8a672c77119ca1a3a781c47d098e3472768c3630a120d842818e4e9b970d7c1b18dca9d230d7c1b0848500fa0ea2744c2f10c920a8273cc2f1091e3662727c5d707d538b62eb83f298471a8c0b2c44b02c906be0d7820515692e26246835f06c215ac61148018caa2e223fec3351d211fee6618e130ff60fdc20487fc8ff720041fe87fa9c270d7c1b1811c9b530d7c1b0807b091a0ea26acc36306c23b82661c35f06c23c0a5f2c48f1b5d2ece247842306c219345c4c12d08cd2c6e08087be94a3040458d4a3f826a0ac251cc20f0b6d2886311848f05d6366250eca1d04c609a45c44a1d96fe09cc5ec419f8116067a50cc2c71c99284e0db82908b67030c1df83ec8aef1f7c2d985770d61283e2638438886b10d41c149ed8ab239e24f5c5370afa143a4f4c4870c923b424f3c4891985277637387791c59275e248849b19d5274637387790d49268e23d8d591b5125561c183d8870b00fc29483848ddf21044d1840d133d08ce0fb8a20844f137426f8233141e287437782450bb6089a119c9eb0e6229444e88a0f12aa27ac1048205046527464ee86ef89ba138412180d4846708cc4f389d1039e1bbc4f4822f13d908ce119822d14261bbc4eb4a139426073c50c4a0f9c2628fa4aac9eb09be1384198833312a927764ee8a0e88bf117c2288be493bb27ac5ef88bf1c262ecc0778a1d03da27742bd82091471384e26f84e1141e38261ab834c92c702e405e89629b670d4c65c86a69b43134c1a94bdf869e137c270834d17bd36760d581ef0a12008266ac08b03d5314e07480d4984b056c6e346eb8d8e1baa593c4ff0b6d257e196895e943b137c2708b2693d708e46124227844e27ac1198a1c844f08a411389ec986b0b946e24c2f8c8a3822612c23b1766283a5f2c2e71cfd2f8616782ac8c1f17dc3074bdf863228fa5d9c4db09c206625d8c4bd1d912dee60e8733137602fc0b34b75863619f42608cd496db0d341564b2786320cc4199895e958f012c0d049d7958e275a4f7ca21045627ba578c2d102ad167e2cf850e9593021c0684ac789ba137c2c08ac6839b0b4c31481cc958f15042ef4ac58e0e1bd2150c48f0ce50a7e150844b053d2ab62bd820f19311fae38d86c88fcf12240c68d388fcb171435247e18066037c6d947df8aea16ca3eec481099e188468e478d8b9a0e441f54719899a0edc2d1837907b1194e0658c528aff134472741cd891e044469281cd0879158e28f85270cd50e9607c808f00410e062b18670839b1934096867102aa067601c8523074a0e02027c7c70a961ed2018c2451a9e193c0ce8031009e19fc34c84cf09a20034284801f00362c9c6f8834f047210c4059835b03de097c0e68031009e353c33f819d0d32142400d86530d6a176412184a706c6005423084651b9e06ce06783ec833b067426881b28a3b097c14a419d833a06ce018804f0a1213ec12282390b6d0676018804f0a12006c2d881ef0b6219fc26f8031009e0d8c6a7845b09721a5c1af800d003e006c27d819d037e0a241ad81b307b506762d8867f19e6137c018804f06c6353c22d84b9001a007c00d865308ca1ad40ce8f3d036702ac0c28160833b00c40278d4f003e2c9c3278df1033a097c556419d80621e940274031964e19fc0d681a7035600c411c81b3033a2ab43ef423f899e1344639419d80160064057819d07aa1a62018c031047e06ce3ef8249035606b428581a7003a002c00c84fd164e353c329845b08ca19fc35a84df155a067434c85b701de3cf20cec00b0032134405940318f1a06ac0d6850b034e067427e8b271a9e194c33f86b51be608e45608aad0fba2dec5ef8ac5006214740d986eb0e321f943f083c91b3a15fa3f2c3c119e60da41cc856e8fbf06b45938be50fbb37c419587dc8f1b06ac0d68b27048a08e43c68be105f22eca3c6c1ab034e002c00c81ad164e1e340578aad0f451e360d581a7035a2c9c6a7846108aa19fc6f98df109a21a5c3028ac1155a1fac3ee87e70a961f7c6f783ad184a1f9402c878d08e6329a560c00b003202aa35ec5290a5a1a52027c239009e2b0433f8d4f08aa21543278df1158e2db4564867f1a9e115442a8b270d6a37cc6f886bd1176233445e82b915e22ec25b6c04f1a9e193c6f882590cfe353c22a88550c9e37c4564c62d0d2a14ac61a4ac78cfe2b22560c04f09ee353c329864f08c219fc35a81f5158e30bc6ef85270d2e128c5ba8ac101612ab655681f704062aea556cb6d03fa2ab25bacac70a562dd4682cced16ee080c5614ced83fa07dc55b4c358d7a3d545ffc297174f03ec12f4b758cfe07d4564cf3f0d692b1e0fa84f7164e19fc35a8df10d321a54251862d0a5e2b2479f8d05158d2b266a7865308c219fc35a8f4304922b065c785d8956b2ad40fe820316e92ad656081f7156915fe5f182f9176907367588ac9041207f45da404f9a9e193c6f9867f0d6a355c2ba8699099e1a5431c84d10996129c6848eaf009e2c9c230846508aa37c411c82430d7a07340ec81db17fd07361ad80b10b0215d42bf834f039a30d4563828f174e04347584c35850e)) (q (ReplayFast.packedGroup 6 0x149c68e4f1b9ac20164436806180c23c1618488d49d1700ec08b4e5b8a5216d26b0cd611e9e016447d80591ac2091c4818e6d081623e270bc47b057e190c3964d619ac235f26e4c4a51f6d364e23084550ad63e62658c6df196135f602c890085fb0bf45a84d6180b2241c23d8eb71f99315e47f8c5711f133ae27f85b499b7123426084731e3635f407f83651b25197e3b9872b0cbd224e70b8cdb112532ee2608cea8e9b1d342f54b5388da3c12448c93b122e0d9c492485d9e5a38ba02cc059060a3f1c42e889105ce0c6c1a78163068e2d4a42ec05906360c147e28cbb10b9307e74583da80b301647ed8c1e999710644184c1f983e0b1c612c30510f5307e72d8fc680e701cc086814e936b0c840928d6080b30c144a18059060a22444da812517c526d618288f491230af447a485d8636056c6e38c1f112101661a7816300b2217418d834d16b521767e382d1025a19547ab8dc908e60c140ad831b10ba03fc08681070f9e24ec25e8c1d1e1e1ccc39a8917137631547908167124a02dc05f80b9126220c40338079013e03ca42ecfc7060a0c6c0ad8dc9199612347a9885d183a1ccc4dd8167017220c242ec9b5082e217202cc3051fba0c14181887b1f8e0b3c18d8b53060a048461286e10e561b5c02c81b7119d3f76163887a9b4311cc15e8321024a36827edc48909dd199e1b2866699970b446654fd985ce2d5a3fec15b0ff90dd644280ac808f0dd462788851a22011a7ebcc6b0b9e128c25283eb08c21ac24d2c4730652190409089a513ae3f3e3998fcf1871224e26288929fab0db41d54f4989923d247064fd186f23c0a37fc643024a0a8c37f8d1b0dca3f427e9cfa30eb21d844dd8d1b1fa3307c7e7c49309c93a8e31b84b3094a3a8c1bc852707b13f3626084e49f970c144724c9f8872327c6914fc9864a059a7e3c305060223927e2c2bd058e22427e1c36708da130c216488b80fe222a7e0c6571bd93dc61088f709f7f313c0aa4fbd8a520df27ddc12d05b605527dcc67f1f6f0d1c3594e0f8716383a62dc12d00fe0b6c62d4e8585b63a127dac60518d93ece316861d0a1d360e6c182348887152c221456f999e15ba24ec64109b2056c19a867d0e7638bc05b8771188e0ece1d9849c80db11b40364fb182b60c6c65d816698db31b43304f5d857a04947ae4faf8652385a672c60719c9326e23e8c9a9f5b12141c583a89f570b1c0908f5c871f0d841c74c7b859e31ea7cdcdc11f353bae1c584851dd63d7a7d4c70b06a53e3e163847b0c820ca47c74c6b8b9e31ac2734d099a121ac27d3c6550d613e960e382ae9f47190c15e86609f43147c2b74f9f81fe28627cec2970a4e3ca2033c067004125c64dd8cf512e13086321847b0e121c2c37d872b0dae0a8c6108271027d031e33f8c3e80cf1dac0e28067018e0e4c02b4f9b8d321a5c30d8c2a9f3301f41d74f9784f62e2a7cac4fd0a0a15ba716c4fb0a0615ba5f8c53b0add2fb628183610a120d8c7164acb97e22b2c1e48bec9f270ac4154865104b939d60228e749f231af41be4a398a4e28e27c7c6610eb226ec67a8d531b8d3e360208f729f1706dc14b4bff97fe0a427c4c087019d3e1e07d825c9f0b13f428585b69c73048471c4f8388fa326c7088a0e9f0302540f94f4589f23d126b1c26b17b925b622a8457055d224e2368d62911b224c44682bf12d9224e16282b911253dfe22a845705593dae22b8455055e3d5c7b54ce58cf233927bdcf7b16a93df627b85070c653dee584813b14d13de615482b102620972639c52d007e31ca7bbc6550d6d33966728e1688a3114425c46358bfa18d27bac5270a5210fa7b9c52b037d3dc604580ae8187030c7464f0993763c227b7c67f0d313db63208d7e991313741c58c889e470b147914f6b838a00821f1c45507c52eee5dd8bca9ed30cd47184f678b9e19fc3588ddf0d313d961c585b29d3b190c74e46358a5e18d2614c4f718513d8e0d3828e909b10244264f61897e226a6d9cc4f02a135fe0908d7e9b5719042e083271b6532b60028007019d0166163847b195a04fc02c80ff051e0a5c15386051b5607927afc48519cd3d7605c8325197605a2221c15b0636110c5f14d8d86a636341514bcf824219045e789a5937633d44d24be382b60c6c6b04bcf858e11ec3ac86d30cc209fc50c476d8c820ca41a98d610e12126c3b649a5865225c6717849b1b8d1a3e18e8dc31e5d0aae155868e8c132694304860712e126964b9860b13492ed65da8bc105f62f8a5dac2f905ee2ed25ddcbbb0cba2f3a7adc3610846119a7accf5907ee24327acc3f5081224aa333c46d0ccd3d5e0d681a9055d36462298d9092bb0c6c4ae4e0f875e0ea42918c728f7b107c261849c8f571ef43df802080c71eb43d5802080c304447a9400180c200040314af1825a2bc2333ce0f0ccd3d56096807905b6055a7a9c2e71d093d4614b828f0bfa097a791c47b02023c8a7a4c45309d13d1e274845308ae0fb425a81749e87130c790495d862e0c744ae4ca788f6329a62bc47118ad388e0928e22947315ec51c4cc98c8a3322713c47b1c4d200e26f8802886b14b421a4dcf8252373a329c3bf0ca51d5623d87549e7b02440f54f37890e3662734c1351cd132360d58c8c841f083c3984a0f88fa283a54fc489153d2ca60c48b289e670a3479b443788fe) (ReplayFast.packedGroup 6 0x4016247866e9d57150c75550038cfe344a2c1c58303d93a662678e98a0031084212863a9fff0c9c7014f4786923ffa6a8c07f1ebd12661a78060889703247a381870946129c1f6844988c605d20b4c16902ce1124225849909360fa46a886a89fff04a40c1817a9ffb009428883c9134f0e7c1b4499f81b220fc4cf8419134d2c46590827d16213fee17882a09b0b0bac032cd8502ba019264cc57b1931210e42182928ebb060409682d718b201d43ae4ff99cf23a2435986b70bfa14844f54fc982b63f22222c329088915862b085571a55111667a89bb08893fde0098019019d30ee312848118753e0621882f49e8f061c7a34f2b88d23caa216c46908593d0e2358f428b0b16147c04bab88422eaa3a7c2bf0e9d3c9e2368f269d67195475949b38836105c4d94e5b9cb60f6a7fac621195d3fc62408ff09fe70a142fe863a9fe318846624d3188a634c27f7c3290b7e05927f6c2b306a511160b38169093611127f5c5571fd30e341d34f2d8ad219ca0b2c9bb19ea1a94353849b02c9134e19487090e1a134c67a8d1b1e5a11127f3c64b0ce538863f28777017e38827f2c39107d93f8e19e85c113ae1a943bb889b9a361b9444d84931b8d30e623a8121067619144b389d7092630e27f0c4811a493f7e2b383aa9fb314b41ec4fd3867a1f927e7c01500360d840d94f718aba19b27b1c12102d13d8623a8fcc846b02e411a4f539376054242ec47310b925c64eb812108e619044b88fce9dd3118c1584ecb97de0e7c5f9455f8abe3b2a771c03d1ee13b2e2a9850e812f0eec04b4ebf88463ba24d0c5a907bd210e771828e907f210c41f841b13413ae629f85d896db04b416d8b6c9087105c20a88429d6f06b47b14e9d8b621a6a746c60b1d3928660908a18885b12f4216425f884e109412f4e65876e0fba6b8c4dd1ae10dee1bd84389c832fd40ff8bbc90b302fc42c4d6d961a32746574ce38e2a1cfa4f3c1c71ef105460ad81508e530edc74b466782ce08d437b86e28ab719541a086b688bf0edc770415181723b2a047c39107e10186033844313ce1f9c480824700c2019c20a890280c3023c03089e719c6110c03d8d6d0fce019c333408f88863c3c67140618886338c03d848d02a201844f38da900ce1ebc7a9810d05ce117c6af845d08c604ac1d78ebf0042156c1dd809f0afe023c0794667891a136446a88e911fe240430582b9024a190c23684bd1cca1ca407f85490ccd01ce17380729adb110c4f3806700c2338c6d487af0e59279e2218d6d13cd36461c8846682d705640b54ce380ce23e20a8c127020e05424f3c067048e240c47d840f120126d6005801d0229251633f875e8887110c7a780671202091c221886d128a3ae447f494580c2019c48187b10f5e2da4396c4d100fa32bc1b6861b0756156c72085648887110c03388fb10da240475b8f608d270edc4cd45b3969607fc5b244438c7a018221acccf1f4230cc3494067936a01841238443086a16cc396806705861bfc4a28641065235043ac8cf51c05019e03084430dfe26d40308247088610d439688df13ce0b9c0398f53020e0af403388ee93cf3f64221472d927e1bfe2658d008b67279c49f8d910a96279c3e087c308ee136421d82e71ea601cc0838935083e019c47781250c860af4396840b070e0e2448f892b076e16cc74683ec80cf3d5422987c10f860ffc033892a886b26d420a8443086a0b0c15e8247136a018447088f108763d5449b8453183a1024399892113760c940ad8167016e02fc66f892c886b110c12389b508ee10d437f841511e23d54742848301fe338c49b4435936a105422182471fb22382021c043086907160e280569f8b0c0447047238c161c8a221c247136a08ec2214ea7857a0b1c435444388860b1c181886688872f8c22188769d4b114c1f6485d8eb221743b04e11887238446914dd99d4a1c323b7c6410ede19942488ea68edf19043b74db589a2029c2d88dea9afb088c5a549b59afa26d46b6c4891b6a0182578c47315e12dee15e82c311a5011e246810f008d2bc6384870d10bb33d468d885c936b35f45bd8d6d15e2056c47782bd13692bc6246807b15e236426b6cb7b1afa01846ec8fc5060211cc7ef84bd097e237446988d91ada3f4a7efc4e50e6626ec73888d29f8b10ec7e282b3057a357c08f8ce113761ccc60e88ec9f8b056c4da8fc49fbb30744634fc58636056c4768f1b897a1ce41a94dd99e1e35f25bdccdb1bb2244418d815b00c235f421d82bd05661ed43d988eb16f63d4c0398f55020e114c033c5b300cd2dee4878b7b121937667ec8d7c9b230c0446f4d7d9aea35f237fc2c308e60c847e9826d0dfd35f6181823b10cd35d61638be382422f8a6b0c62f1ae9336e18088d68c130c941a9406d983a1ccc4dd8d1480c3016448386091ac21f9c03080591afa091c481806d16d3105447c406d88da181c26284d900f6123478788e9024a190c66d8729056615246af806d08c63762030cd6116d201640304c57867a059a333cd91029e0ea4159866696d3016447f46098c123f6c6b046099afa016447d860900b2103c48146099e3601646b0860911f6130423984d911fe315c474860700f6123409286430ad61ca2304cd611e36016447d80590cb63f1431b860916d13f1602c812d05a2357c62b4d619ac201644364f218a52)))) (q (q (ReplayFast.packedGroup 6 0x1b3e0c68e0a827b040409e436b86d622ea364c7dd0c42133c35e8d8a8c27006c00f81611d7d183e0c488a08bef061473445df917e22ec18a872311a20d144504517894a3a021b5c101118d08562ba85ef0b6d040e1f685de81eb00fc64b40238a46319a001c1e900462cc400181d7167d000e07a8b4302060e640118b310b0e07d40ec81cf14ca2cdc015804b042a000c799828504c21cba10ac0231662076c5a281cf166e14d407a8b4303b2299408182b30b0e2d246d3827706d61a3432e8695131903d60118b3101ea076453240f58a2e2cfc0118b31008a07d429881bf04c2040c1cc821516923ccc1428b03167a009c09d80f5039e2cdc025860e8a2f008c0eb8b30842b008c5988215039e2cda10ac51700462cc408183990096085458180270276017c364870703b62d1432e8c8e82a703d40a942158a2e008c59881f5008a14c40df810307320a0c59e829b03b62d1432e8535158a070a081c023166207d410a8a6503b6073c0eb8b45166e2cfc28885350bee2d0c2988045070606fc214826102062d2432e86cf05062cf4346829b0c262b1c64187508d9f01140fa8531037e040c5a4865d07061d5c266876916063f8409d83a11131040e13080450a620e0c2148043050a2c0c59e8027027603d408181530d9d17de0118b3103b62d140e78b370a6a0854532804b03ae2cfc0fa802b073e17dc130836b16923ccc142872f96062cf409d80f50c1f017c0a986c286d709841cf85110cba1a341b5854f16061cfc141872f0c1e2cf22fbc58700462cc410a81d703b62d14532839f167e000c5a482770cba19b44bc435d8096070a10ac02303b22cc20fdc0810347003c0554037810e0852011c1fb1695000e0fa8f330a5e3cd47638023008a00dc52b8a6903b6073c0eb8a9d168e2c245ae85f716c23dec59c81a301060d7429a804b00be1b0c6418003158e03d414c825b169d2a761008b0316862d1459f8b37073e3ff409d804b0e371c6c364805e94af2a5c5538aa314ae076c0e781d70a322a9454e8aa1073e14d4025813b0d8b017c36286c90e2a1c1c1b4858d0a992cce59881ff1665419e10281f7168d29a6534820114c94196230866aa0c707f41018b30a0c3141c31d4ac5958a153a82fc1fd1695417641780991245416e0eb866c8bef2d841cf8b5c84e307d4058410581ea17dc13881049843048c61041658652059269fd03102b234fa82cc4851de63a5a82bc1d50cd94156163868ea0a71d0c233505185ae1954158504b891e412a827c5c5209b19f4352504b85e6055a824c2bd15e32bc41a94de588da181c3208de484ab1a0412a4443832e110a6bccd791e2d411e33f8d4aa08b131c23e86291e0640ac6a35043890218a41728d98a08318a47f0503f801e02b281ec4c907b540ee2b69022a073133c25c5037831a334a81ac48f05d605526c2c48f1b0940ce0c68fdaa06302e462b4b798c422de2817c4a702f940b625084668edb0484163876c9f531b5c7d44cbb82b632ea815c5230cd540a627a85370c7619aa813c48b1bb940961db8c4d07160f6c06f83a8a047122c1d742a9835a06a415449a78a2a269a70ec6410d4d18262e08e1d0c113166266836d07b101fe03f8c589e3f188c72e40d38026006406947458e8a0272400c4df100133ae27a8cea90b7216c78f88289d73119c62e8eb89ff704b409483469e3f181c78f4f978b063cfc3584f6981de038c0ba4b798902133c80b465f8c82197c7b44b11962209fc7cb427d84fa2de2136c26d170131061a08655196e31043594f0d8b423c322e4c5c91d2d39e67fd85211cf140862568ddc99c7060c7ed4c5382e6314a1b5c0270a260e7c215836b19c6153a34ec67f0996400c34c869d0c3a377c684501f85b219341564d41857e350280ac48705ca132c3f48623202a405a80ecddf0bde378a6c4c48f1b11406e2d387e89c4b11cc7124e1d82ca1c226d5c2bd1b71354e1638daa8e7311cc70e8f2e89a71c24269873919ea11046a950198b82059280bc6970cda19bc29c8dc09fb304ac0358c589c97169426586990d2a392c2598fd88b47168c2874f83898e313c7c150158c4e404e28f866ca023028405480209eeb192435b4d239eea10fc69183d508fe319a2f2c3c3073a0da220ec1f50b6d0f9e2f283e708392b9e0fa81ea805f0814017423184622b9a761c08902e92ad602c882e95572ad410481ff1555040e07a810282a70a6c0a947e19d861f841d4500f896e05f2792c2bb1e4940360c38e6c9e8706346804d4d88f23532714c48d071e008403583a89a5f0d0c0184bdd82ba05d23f5c18f1a0104f609e8f42808f01ec24684cd06da2c3402383a902120e3c04f8e2885fb0bf45ad426f83f615ca132c26504f209bc5ee42659646099458f426b8fd62c541358b828fd709ec1348b1e8d830e341d644f38022005c06943a581f205820d2c4bd097e24720a9cc830d822b1c27981a4800314541cf80010fd60da2026c15308aa0604094834302ee1e9c3d4804c82a706040948d2e809b0cdc0ab8153009a00d41d24db38906043c6d9500b8bfa09625edc09103e51da624187689717063c7584b8197162e041398bda9717098c1348b8a936710144d9466188f60b1c3304d65867e3592769c3410caa12047694f718c96191c2878cc71ee140262e78e82a00f0fac1f78393019d) (q (ReplayFast.packedGroup 6 0x120c40047978b5231623cac1870b751e4e5078f331e051e4626f84cb0cfe363c309478f86be00341b1801b099231146f7847d183e0f642d480aa8f130d146548135201d1e0624582ef1d751dee11c87a48eb718a465740d18efe105c3da40bb817603443dd87c30cf710143bf41af835e2aaa13ecb8104fa09dc5c0466f8f86047e26087fe817702ec12187b081a302ec3d880d1031e3f6a068c0d101761ec470581890f41034605d87bb01a2047c3d88cd309960d7c3ee868b02c6136c0c886130cee19fc3378e2f076a056c26a87bd07f61b7c73187888cdf0ed40ad84d50f2e1dec3ce87bd0dbe1ff208fc11f06360dae1fd877e86370644705411f8fee13540ad83b50f2632c433d87bd1ace1fca068c8090f7102ee1b5811f090e0c143ad80bb0f361e446d783010f1d02ee3ad8305023e136c33787a106360d3c3dd801b002a2ecc3f784cb206e184c06887810cfe02ea3adc305023e19bc3d087cf024a136c0ad84cb0c26360433f87d0823f047c3e1466f823e0dac3c587c30306382a08fc7bb0f321e54182835f023e1f643ee87d5183a1ccc67a866f0fae1d6c3ed8a2106021f4a3adc31d0eb519be1a7866f0fb619f418e86a30c7e3a3a337c48f08460d8432488011f71047e3ca83050fda19bc401811f19c226ec3998c1d1c5d1fb63dd83051d92100c3fd84bd100d19be0ad831b09c60d7c40787dd17be19ba3cac36b0f760ff43ca479986d61fb4405878a8f2b1e542018cc30f311fb6182836b0fda1fc43cd47ff897a38ba3f8c7bb07fa1ffc20284030ff636a443047ed86d61fb43dd84030ff61e623f6c48f09c204a47ad863f17660d7c3ee880d0fe21fb433e831d1e0e3072406c35f0fba003400f801b002a1eac60e873319ea34dc3e8480b8252200a3fdc7bb07fa1fec66187fe900f0d7c40387dd10190dae60d836b0f7520262438c448eb719f42df86a48cdf202c404875b0fe102ee05d834b15f10dae1b58301001a007c00d80150fa21ea46bf8c2f0c7e018c169830506021ea43e78e2f0c46362c243866e86d7003400f801b002a0c143d087cf1c5e1f4418e904f0eee369c2438cd318d6061c031877f06d6101c18187a91af21f1a717c35f001a007c00d80150f561f743e74d8b9a2a26ec3998d8a9c33056c3ad4e15868a37ca6d3cd1b1b1730743e14c1b860a1f3c7418c1b06020c0c3d48d79a0361e926b5c3050f9d359e1af800d003e283c7818629022934a62658cee9a4325a460e4b438c522d0a5efcbdf176533de5948cef8cfe184a647c6411af12d0e2418b429667419c5994c6b8c9a2eb627081351eb52bee2678d1c954b121c3354a8997ea098c5f44a698a5e3fca4a9c1111619220617181111acd1b6e33e8e2f19ee3c5a364c6c906be1f72220cfcd08823852364c4810d911b2e2688d708137234404d860f848622fa04dc3270136019c46788c90c1e04d467487771a361b2c43386db0e030c0445d46db85a2357c76a46cb881e30746a984151186231c4668ff51181183e45e8d370ee61ddc36b8d1b0c1e219c23a836b183a3c9420a88bb118e03fc36d88c08c1f0d3c094834902f6032420188c48bbf0aec6dc4479865e0dae32287011a6d06d618088be8137091c46540678136019c0c38ac708963d3c46183f51189019e467809b00ce058c26581b5117e183c6ae41b5836a206a152c123054906d66c781b5119a219c15e812308f2232c6db8a6911822344191836a88f317841a7824a836b36dc669818310ce048c6698189117e206c46082a5062a0c8c6f988d080cf019c45e409b919e06d404d8191153e132c552409b836a233c04d80d9010b02140c9409b836a026c433818d1035026e46784cb09ce121c466809b191e234204dc8cf0996019c04d436b86a634846a642a580b611e415d8fa90285026e04d84e6836b18f4467409b88aa3ee2033c8cf09963574467836b11a2021433f8ca91be2019c0c94085899633ba033c8cf06d623446f88c6b00ce19fc65484cb1e86380426d86131ad61e8c43388c70d3a177a033c8cb1be219fc65488a1117e0214033824a810b37c445f84cb0cfe32a46b588810a96196c1cc84350caa3e5c5e689530326036407480ef01e2102c57d8ad9151202141118025175a026c15281cf0d962fcc5cf81b5058606c221ac67f0869220645f8ac712a61c444404953831a092a440c9531aea2202688cde111a1341e2438dae954b35747008aa4827b016c09e42558c3a09521b5c8cf09960dac677c48909cd0dae1b58866992f05648184c8582a222821b5c8cf06d63214647cf6d1141321663588ce86d704e464288bf03120cfc2dd8d6506d604641998b24990b4154635cedf1199319e243864d0ad22d3e16e86729693132c0c48d5c943303fc50c4b47800e06fa2b0c3410caa0b642b086b28e031c045a2c123049e341a5a1c11108792cfe305864305723c9a59ec16519dd2cde08890409663121c7964b0382520d240bb4ac79cda2302562c03b1a52045a553c1871c15125624a844c827b0b0409e4aa583260d3c7584aa3868a3dda550c4c90fd52a766888f3494d3132c63588c51b6e2304200881a80ab01547554a65884e386252bc4d11e15269e64e82ae92f3192c2a8867291331a046428f448ed300d472947518056269a397c18b1cfd1c8e03c81988ac3192424585610ce5) (ReplayFast.packedGroup 6 0x24ec48b89430a823acc2fb86051db117de33f84b70cee22dc2fb8417106119de0808f2b1d6a1c821a0c29f0cfe062c43d8dcb120e375c342825911ea093c1a08677023224ec0808b1c8cef3dd4324867f0f9a1f3c26f82ef1c2d0d0633f8dd703161a1412c88f5049e1aac4a683411286345c45b829f1b96241c33b88310da611fc20b89168da719fc342825911ea375c127818b10f6253435586430246129464f80ff1c121b4c37d832b16891aae43d88f5056e04647c08a51127519de0c2832b16990d0633f88f51b96241c6eb8b291a2e22da14fc67f1b96241c6eb8341068623d445b829f1a2e253214fc67f0cee375c0c5887b062a1ab43428dcb120e0d0412c88f5068622dc14f89430d561f343e78687094a3194243835513da19ca14fc15b049e0adc6968dc70dbe1b8438286fd05fe0a7c13d822516fe075c5ec418b8cfe1f343e78dcb120e375c3428687096e19ec45b818b068223d468b894d13da3a220c5cdcb0cfe241c3e787cd0dd612dc33d88b71bae1be40c58bde8df3253468b88f48dd71a147ba8e890df227aa0c5c67f1b96241c0c584a5096e19ec3e687cf1bae1a1432a82d717da362c65b8ff9129a360431b893b0c1620c445b86eb06622bda291c5230a42347270bc4b7094a120465986730a6e1d9a5efc2d717be2fb465b80fb03a6053a704c2c51c99375e33f88e49b9719fc7e34da98c92121c79b85210ce5369e23e8c9e9b3f14fc1cb41dd8ce207740d84d8b825a3e1c0a582ac9b03120c64f4d798252060c0bb4d758a56149c0d841059cb616e2013c0270209356e1db8e491bd5356613b82750ea52f8622d845d17c10e0617483809a9b22fc694c305119d29364fb8a4d0856290267bc1ab084a108c2bd852b0a1d33be0fa8f3e99c31c0c3794cb18276273a635c53718d531f6250844f01de13a2635c4250846147c76044518bde15d42ec43e78842109c74543c3889e114206ec0dd07860f9a0dec1bd0521314e27a84f70bad26c620b841b136131060de821e935f005400d80ce88d711ac6ad48019002104c207884a9003211c20d89ae8d5f118435783ea810f2004043817301d20d5c629819303323f5c2448c451aa23104635841908162092635c8230826242a620c82d122630fe2068920878f128c1f543c5878a2b541e38c08878b0f0c1e28adc96270d4c65c86a4900305cc704408782e603a46298357010e06647eb834c8dd7004400b80ce84fb2c6453c813b177909b6136827c83632c4413a827304ee2c4a014c02903621bac02f471f8d7e164a043c35701d205cc0c981990912076c0f081e3049607546298347069a3fec7dd8655055e327479b80870e2f128427340878caa13744008ddd0a76014c7d080cf010e024410f45e58992132c3ef43e78bca0e7438b871f07cd30ee07d811690b302e442c460986521822610c37d1d5240aa60dceaf1d05302e3038fc289a70ca42694bed85ae3102000c02b00011dbe239876e97bf04b48284bad88fa3e0a552c6551f2d179628c85e48df3192473c426f8a3609ba109c2130df117263248aa4805f09ec01743bd877a1722406c36310190166345805897132fb40274b819da2013a57ac4cd18752aae6ac804e941f0aa463e495585723082430c4e31eb1203e2368e8c901b3f3c0274807899630fa3a2c0830e890dee266837a900713dc83041799e7a05e40af81ea8fff16ec2648df512a91ff6178848f030239ca397c2d7025a120c39747fb867a38823eac50909f61f52042c4cb010a35723fbc48903251fb660b87ed18151b7615986dc8fe70c9c71247ef8b8a0c9c35347ed88562cba3edca9f0f791f566e587ed0ef51eee05f8c568ef70d7c1b1903c8b7f171419c8af4817706447a7404f81761f2c3dd85bf0fb6013a26ac7cf06161dea1b5c4df0fa9013e3e185bf0f8e13543dd800d003e006c00a804f0f5616ec3f7819106d61ee2027c5bf0176013c3dd47f18996136c67b404f8fde1ee40278e9106d5013e1af8e2d0f6a013c6cf47ef9bde0ffc3da47ed814e16d23eacd2f19dd1efe23f84cf06be003400f87d5087119ee1a18dce8b7f091426ac5bf09aa1ec43dd87ed0cf61fbc006801f0036005403187f10f7e2e243c5874f07ee1ee23f8c4e308522e24006801f003600543c587ab00c60c146d386430f9e1d84330860506063d2c3d2467b8cf61fbc3f8847f09c6003400f801b002a1e2c3d584bd1b161ce43d087d11bc235aa3f8c78b058e1fc432a8bad1aea1e823f8c47306be0d843e8831d1bae1dba33dcda90cf61fbe3e18db71ad51fb63dd87db09aa1fb474887c28fdb1eec3e384070efd1f6e20187c68fb3123440047d7862e38623eac7911a391e3e21d83010f511c963e38613882a1ed226ac7b50f1e135420a87c689ab13543e145bf81761f2a26ac0bb0f1e1ec43dd85bf0e4a35ac3e584db1c5a1354006801f00360054265867f0c2632a43da804f0f16018c1c48a470fa7048c70b47bd86be003400f8a0f1e061e4631781148e4b0c143c887ce8b7f1e3c3e380bb0f9614243c785030baa02ec71687bb0fa216fc39287b48f370aec6a6478f8f6202ec3dd879b0f6a1ef43c783f50f711ef63e98d6b09b61ef23e9c7cb0fa23cbc3bb86e5060a1f3c6de87a12066398c3c547bd9b7a34a23cec1871e9d1e6e3da87bb07fa1f0a3ccc42306c2))) (q (q (ReplayFast.packedGroup 6 0x2c341b681091c5130ae555901c936b30ac6b0455d8c92157431486170c92045468445e58c92121c2b185e492d7030c6244625858225aa12bc7dd06be343c31084cf09021924741867f1d32366414f866b0aea333c12b86030a1e0bcc4da455d890218942ae866a833b0bac314819c9983159c742437b821e0dea0ceccc1033939766868e5c99e30c8c6784c3789e630da6dcc39118952a061938a80833b18a40888b4305d62cdc81a819d0cd933f667e85de9a8f18a46a385231d1932e615d8cc9197236e2746c64d05a619c26a4c67f1a91320664085b49d13115c0ba49a189922682173c2e700f239ca6cacd95052106f631681bc9117123444547238e463eea742c07b204539fe2b38c8a9cf3159c2458c8a9c87134474a4d1f89a2347a1b7c59f07ba0f7c1b78e429ab713246ad4d959b2a0a3a2d7c1151951167e2d7859e9cd313246f54a3f83c20754447c655068a28fa2f6cde30b3a355a2b0c561043d145e2f685171c3d221e44382b5111d398e2658f6e8a0f14042834e5b9a563a02374ceaf01a909be374826e9ca7129c0ba45078a0e176266fc0c919bd392631182e91e6d35e627584a71af1033675680cd004138de26484ea9bcf05fc7aa84531d0a0b6c03c812d19fe01cc08383b11ed6008415380c5818a015a4d1c33d13453766246807b1c1d04ae0958156927b376471b8249105224f448e8de71b6e10344874e37926e38dc6f38dd9099637da71bc829127a104c48e4e2d800a40fa2bbc6490ac615da70bcadd03fe2b0a704c4a31c0712cc34b4de7927a247449a8de7049210444144de7926a24f448e840f126d375e33686470c7505ae0ad867d066a05aa6a0ca570d7a30ea64bc5370ce5268e64b8e02927b375c26487eb1bae3d3c6eb8189127a2024704493d927a268c6eb8def1e9e0644414890f126e3f5c20089289347375c26487eb1bae21cc70b8e6b1bea24e44878de711da268c3218d41127a1d6459489bb1ce222ba6f3cdd71c2e21cc11c88c71cd60c2c183893b11ba37c46b28de71279385e6eb8191105237bc70b4e219e7e160c74049a3927223b4487854b1345385e20c890e9c1321cc6f3c8af1eda24e26ebcdd7126934fe0ad8d3e9bb324ec1858239118d375e6ec89371bce23fc20d8dd69bcf090c6ec8937083620a26ecc24511fe0c0c11e88c69baf0c0c414823b118d36966d28e689b970b7c32690049b4f13447b747e989a216c47b745a38b4a1fa22ccc5990b45369625b8ca89a07027c6d242d986460aec23a8da682bb0b6409a833f0c9a0ac480f8d0302ba359463a90569b8b0cf480c4da799e20d4c2488dd89b1b3a5c24590208d53159c03d86a899e333c415d8dc280cb0b8c0324ab39b1a08141048ab29b1b2b5c1018b9a80ab01542a18658937f17042e189be9b171f3418287ae9b033f2c46a408f8b9a023a098c13110d92c7e6638694801f266c1db800e889303241f783f1096a1122131c26304ea2c7a059cf731e6a1a52007c005001e02ca6bbc45308aa151a632c36318c934b61b0836307d6013a685cd0b07d5345e22990649a1738d463b83ec998b0b9477c446b898611aa65fc333065623da65bc7310b061a6264fc4cf0d02186c34b4c6586c20fb402742c5858a21f2627c00b003a045c75b4c3b89661e346e04bed884240e24bcc48f12f2331c7b8900496ab000c5aa4bdf89062a725ebc0c907dd2d060f48b40968f07ac79e809302e92d061998b40953b133c6ff8a9d15f52c560f681eb09ee2d1a4b8c97110d10eb604c88d884cb09941d68b1496c3005c00480aa96bb001c5eb45518aa2331a585c52f1d8d17fe2ff848f19892c265b0839b16b92c1e5848b0b0bc62c1a5ecc5bb02352d460ad8b50971b12dc2538e368d77140435d4b8389a23a725a8c67d1a7d09a61348b5096ff192408a86b28d531234673416b87d60fb42de80b702d61aa22ffc259201617fc8024039896a129c05280c907b600e40794b7d85da2df40a74b4d82aa053c0948198968b0c7c6c64b278602238a590c11918760a4258ec31906560cc44ac4b11891619246f34af785de27b43364acb9e06342c64d4a51891e0bac6e243698a3200b41b449578be20eba442c4f5164d1be623380e91419180e30a86028dd713441ef46e181c6220a369c66b0ce60ba480046ab899631a233bc48108cd17de24583a88ac31a6426880ac8ab70cac1988956887f06c47c3826c875b2e341338b828683071c158429f8902148c312866a8317088459d4131820223fa08ac1151b963c140988115061608e445d4131861204566e5867f120e0d0416a83410caa0a7c3428f790cfe1f343e78dcb120e12cc252855b0a823acc21f852d0a4e0f6433f8561087e18dc25286850966372c483818b053e0d0432a8dd710f6253416287cd0f9e3de42ad85411d6614b42908527022a3e1c64f847f122e369c4a18409124904564a682ad1aee115c0988c9f022a221462783e1075a249448b8acb0a9609144a4443f8cfe15844a683410caa0a7c0c5887b1bae129421f82ad08ae04c465f81190bee24ea21fc67f0f9a0d043e78dcb120e195414f86851ef2156c2a08eb31bae062c43d8561129a0b142528f870bee24ec21f8531162117de16281010c162c822b0c3410caa0a7c33f818b10f61f343e78dcb120e375c3428f7505b23b4c2b089e91ef2) (ReplayFast.packedGroup 6 0x25c447341c5838a211c425885110bd325e3258c969e7f02e405e88ac9c9738047254f3b899e3e6a79cc4af095214ec6e04d639fe220a46f8882b097a358a71cc8651e0221f26e8cdc11ba1358e40c8ec9106534ee4a0882f0836251a4decd3b17fd26de40c841b116526be18a835a90a7252c49f897f128d071642981c48dd33fdc4d786e8934738e424d89a2838b07144db840d13792c8e4a18d7d106115662ac8fe684c7098c6b18b229baf375c3394ea394aa290c21589fa9d1b0d841af83a6825701a40954e8391c22074702c41911ad37b614b80fb05213766746894a9a4b1ccc67a8f531a4925ce2458972996720cc659882e9afb106c4a44d2599d222e25d5cbab127d339e59d8d7d15d11d8e2578dc10a7e1d8a659c8111eda2062452ce290d290cd619a832f11492d4e208841b12412a361f683ef072232aa531c5c1127d262e5468a850856298a2dfc819103e20cc4138ea90b7d262647288e31bca239a41ec989107a101c4c542ab8c8219e430382ab16a52eae496840510592e26201841b104d09a61348b34966f26bc5c449798506349421e495387b207c41ed479788fe0db4812436f86da32bc659861706dd0efe802866d1dee34ca1bdcc4d1bb1095e70a825681970bcc4bc407592a60dea035c48f0ace339c03a806b0042032c1df8e2a86f7123440084cd06da32bc1bd83db1d461e5c5d541dd8c0a03fc0ee815482230444175862916862cdc7024845861621126cdc1ad1b350e3e010838f0189376e00f835f0fba046a6b8c4691e2913f60d684fd034e14343198290986b30d4311864703b22ffa4b9c64b1bd916262c489729ac3134466f84591ae1351e0db82949a830ba47c54d198cfe3a0c34b8d190cd92b8656c8acf0cba2b8240bc30b102d05860448160913b10a444e437b86c60dea400ce131a811d163a28cf28da7116c36941c581b2200209bc137038932ce2458fea801f003c0024bdf88762f7a624c6471965180e340860286f70dec6244d4186f635823a2ce131a811b4e22786d28dc308043a243838902351a0f6cddb11e107ae2b686e08127134463b873103da07ac66a809307c213dc0038bed07053936234847510e50436246810c9c4f3c544784c23876e37ac4cd8d0289230ca424848819c9a389c60e802689a70604440449386663cea248c70909a626ec67a84930922308a79ac415122d3a3676488b2910304a44404beb8c5212047464b47868a2faa4cec41708222672232cf3f168e1194785444382c6110a390c72118153b3e0ef86729ce313d479c46b59e7e1ad2687c9311062100448b410d85a204b4086807502a9136626c8869056a21aa098c0ff1a1e04c2701ca43149e0f244f149878c9a0d222c7c0990b1d136615d82c111a5035e26c81250c86035c738495d92f610044c3495992ba25626ccc40111f9264e18788dc931f152c475495f9bea235a3a5c96f056e263a2f5c74b0bd50b1616288e692b325644af899292b30cd419789588d1313fc280868886e70dcc6cc49a1877602844d04ce1929e171449742c999c20b225eec45308c2158a0b0cb6102c104be0978bdc8cd7331c3354ddf89a2380c7a646af87d61abc1c88ece958311740aa49a98c2a2262058cac1186202c22f6cddf1bc516b629390128b2b16b42f641a3866626a2002c005034516460fa81ee89e3164427885948423022c1088efc9e5707d4055402580960092793c48109161b42308c4a50c2139662528e588afb15f42eb48018832200212ccbff04b13c961ab8b328dc334c481d405180a21b82785c5830d611ad62c186b48cef108433b4cb38c2e32ca783c5010a6e14f444390289e0b07d40f6476389c2414a081c7630b0216140814f038ed60aba02ece0d08a63112012c02500b92eb622984550a8e3b3a4dcc1831759027602d89b88107020c100809c9df316040cf4e919d2220b24d8c8c307ee2312423c84710a710444d8484d841638d2423c847081e2132423c853082a211a76cc09912413b4e411836710513b4641385c5106509ae08c826a9d7f20b4489805b10ed070e14e81c2910f0ba43394625910e0aec3124ebb83ea02ba484c31912113ad667489509d67170474c4bad82522eb2428c40b10a13aae0f488be9d5302e405f88269d3b22cc45a854b11513a664a585c312653a562bd8585016a07ca484c33312113a462e0883296c7000c5b141fb83ea092a019c03303f5277619e89dd0f752a761ff8986913b183444e889e8bff0bc42478621153a17fc1364d0986f634222c7c58f15b931661db8c58930717042e289829b33366464443418cae0d02391c2db09061c8c6b44e85809e03246324bab816213345d54bd7800e2f5a692cd250ead356e6298d5a9c7b1814607c643057a31b25ebc3bb183d2d160918b44975b394c27549b59b8226d23b4c7691759189e6968c0e85cf05fc17343818c4e0e0206ec02b01b9099e0708e9e82a7099c0a94945849225121b4c3c906d1180e32386028c6b0a1431a48ff927a23fa1bdc48306f51d7e2e585c70b9e013c28744498b9e2f5c2598449030a1d7a714ce830b8e172c804804f198d370e19390489133226434a43958cae0e526ccc4610ca238f23c9cdff0f25258605c80bd12c11c7e38f86ec9b23370c7ff46318c623f426b0c5a51a13312462c4ccf89ba195c6c84c498776)) (q (ReplayFast.packedGroup 6 0x4b403380790656231c12887008657056c78d40bd825a019c16188bb00f2094446384bd183a1ce439988d113763f2418280b7017e233c4628945017a3b54465416980ce1e943d181690586379c45d41b589c622fc0338139058e110c45081699a52378434788d081af019c201840f082a23144618d3d118102f6086837a80d705fc04d406780ce230440d8523082e2322033c0bd119a206c24580d70e6626ec64281b5017a23342458067071605a426e87a50f460cac0948467084e01ac125432b817a23342458523036a22fc06b873d0e1e019c1c5816909ba219c0cd85df117a04d45068466836b02f4466878102d3148c464881b02d2105c4604169817a233432488d10c9a22f419c864b0c8e18fc22a87a50f46035c3998cf51cf61a9c66488cf0b7a232c6dd85670be9035e05e88cd0a462324033881b0822307446188c708360db473f88ca817b148c46480bd117a057445f8d290a46232405e88bd02ba035c0cc87231a2102f606b85231192206c05e819908363b9205ec0d70a4606d405e834f02d102f629188c9017a23446e188be817b148c46480d7036a231c60e873d0e1e36ac05e40d78e46234403380d711421cbc45e832b08ca148c46484730f4a1e8c6a18b4b06863aac1828c0f0496233c30285cf0bda1a5206bc81b0a462324505872f117a1c8c468847300ce106c06b88cb070e117c333472f8e46234429188c900ce206c0ae86551b4a22fc4508059119e106c6fe88ca8e47190429188c908e6019c40d87a30e4622f40ae88bf063a1ce46a284bf0836233c461874511951c8e29188c908e6206c69b87771a361c8c20d88ca8e47148c464881b08223f3460e84171186233c4638e451181148e2918e010e462b1c397840b1dcd1cbe7a788c28e472e2c45f40bd917e060405e416983023ac2033c8c500ce1cea05ec8bf06863ac40da88cd20862dfa033c06702d22344462881b017a1c8c06a872f15d23804758472f869e064c5744723965214ca033c16911a21cbc033874f16521c8a3a7c72f118a206c05e80d50a4622fc0c78ae88e771cec40d472f91922314202881a82d3231440d873b10361cbc43385c5017a019c33c8401158e060c0c788a1117e0ca40accfd302b205a2397c5c5080a232439788a10e9e0fec20088c3158e13240c48e1f117e233419382c716251d3e33c80670e771014464472f880a048446487fb0cf2019a315c8c50f4610141fe89b11036011c46041b5919206d440d862b033610ec6a64723860a22fa315c62b0ccd06d6464881b036a199e20888c2836b22ec40d88c9036a18ae0c0815d10ce22f420b874f118115567d78f8f0ee6181436b8a19193514ce45f8523860a019a279c4f3174607fc5bb44f383ee08145e843798caa04b41bc82db1ead0de633f86551bc61e64241827910aa133c34c8c9f1d810b5e267862b0a460de4299427984f2195c280812d087613cc16b8c5b1f0e3e92279c421090604b413c8fc109be138432b8501087613cc7c38b6c89e71084241812d1f82136c270872285ab3f1448142798cae1404096843b05b6071c1a082af04f20d5c7c38d6884f304b413c843b0a020b6c32b81c7055e13cc7c3872284f310ec280866705b604b432b81c7055e13cc2aa81d905aa08f42418421199e223c7c385db1d061cbc5d28bf704f22cba397ced11d3226cc531455589063e1c7dd44f38906391a16ac2db0cae04b40e382af0cce120c2108ccf0a0210ec16a84f304b90b56333824b0aaa195c096848305aa133c39784391c223a8439d84a919e51cee241842108ce14fc2fa824a8e5f199c12581c717be0b6c2aa81e50cae04b4157843b1bf2052467346678cae04b4241843b084208ec16d81c700f23d545ef82af01d207946fc853b0a6e27bc5294493813e0eec37542d5825a133c16d8970855318846e5417982f22a3c1048aec82f308141018a9482bb0b540bc815d1e8a37c415488b902b6090c41981e9066202e433384050822105c2de8933124e1ca448c42a982f205747a28df10552323c25e893d060e124c122872f0876207420d88e08e5f190432d8cb3136e3d6c4d18e3889270aa419981790c82323c18384bd127a12fc0ae8f451be2138c124872f1eb62e0442384150c5e366c249872d10de3f8c454449391563db442842a9848605747a28df109c6091469d8ff1127a12f460e8d631a4a37620bcc23902ba22847a28df111a23b2425e893d1fe223343208f6d0e76219c05c872f1035057611c824502f206140ae8b3f119505760ae8f45026a0cfc11c84931e7a40bc65b417982ba0cfc1228135047205ec05b817904862cfc2e081e919d20ccc6c1417984720cfc0bc8b41119505767a2833f048a0aa46f887d1129605743ae82c5882a24620aec2c51ede0572162cf451be2253c7a28df11ede35941628b569edf3d146f882451296061420d88329eb722cc6bf88769eb30c1c4734f53840607f45bb4f459e8a138c122824316452c260018b0892e3120c4b84f4b8c0e18344714f45848a08e418588cb04862cfe20d881a92f30a144bc48638a4a218a54dd0631535081e59a8b65040e2aa24b8c10f1f7d23de4908409122511e623c88f086df2cfc42f4335814e13341b7432d866a23dc19688b892d71054470485f91e21054475485190ee103c438484b9a5a25aa423c8a311be) (ReplayFast.packedGroup 6 0x108c1b08e01001a09247708d2d0f8616f4239801b097e007c221806109ca120c399843919ea051c233863f015e126c35087d0815f013c00a8e01001a09243e1806308e6006c25f801f09ca1ccc4dd8c65016e0d841b18ee118ae059c19287f8803f003474287a0803702ac70987b8801b0034284801b03e5003611e80ab1c26007c013800d003602ac70980ad048a0054700806302862f7c0eb878b03361ec41638b5481571f3c18284d50f6101ae3ed8014803f13ec10a8d2c802b007c3d880151ad5018e03187ca803f08e4013801f048a01ac2c587c680d702ac11c850909f6005412285b5009e0d8c1b08b8f00d502ae11c850909f6005412285b5001a006c05780ab06be0f72057c2450472142427d80150b6a006c00680af003e1f8c035c239004e142400d8add03fa07bc5e8401f8f9e0056035816901a2018c006801f003600543e887cb0f561e843e181b502ba25fc3d641b58f62092c59e406b899605a406880631c8e1224035878b0fa21f2c3b687a082d305a40da8e850472003400d80ab0f861dfc1af836308223d343dc41b5969205a60688063009e05a43e1844b0efe36dc3e887cb0f621ed43208f2f0ee61cac1818027036a363c3c541b580c61f2c20c86611ae61f1a0b4c0d1001a007c00d80150fa21eac25e80630f961ce43d840d182d2034455587c3009e0d843e381b50f72337c10fc41b0efd06d620787c681a305a43e180d1003e0054006801b0f56307439989bb0f421ec421183610fae34543d6878b15561f643924169809e3f5c6db867f001a0d843e387b508161ee43bd8c4b1cbe00da068c7f100620c546978df1001a007c00d80150f561eb43d08e190f8501ae4068df70f61018e035806301a205a476f87d482d31f0c031806b18ca0d841af87c701ce17dc30940d181a21f0c03587c7081e1ee208fc23b004d03460318c6501d2382a035c063155634b46328e850b7a02dc06886cf06363b7c3d8878b0f421f443e783290cf201aa068c0d100c609243d840d199861ed455587d101a2013c0318e8509ba1f0c238878b1766047c3d089670f59034606887c300c63a1415087a081a32aac3e8406380c61f0c3bf81b5198620243da840d0f71018e06887b1060a06d4027835f00c6295c3e7406380c610a4717406389c606d4661816900c61ee2040d01b004d018e0068015003e006c3d5821f00c6003400a81b5198602041af82bd00b60d9c54242bd836a330c3da42a18652226c4eb87770d4a092e2de8d2c843f018c3c541b580c606d43c541c5873629fa0dac77f038a03fc10f8b1b0f5206d46a080d10efe07143d880ff043e2c6c3d486231ad5087e06887b106be10a4240843d1c5e18a418787a8838b018c0068015038a0204245856d1d1907160688063009e0d7c3e381c503363eb420c87b4838b018c027835f001a007c00d8015038a359c2438d391f5a045c3d587b9160a1ed20e2c7c708361f0a0dac24b01a303441228b8081a32aac0688d2f1019034632481b50d660d5c06841b5803608e400680ab0a1213ec2da81b50c920bbc0ed8673090e1e041af8e590389034611c8027002a007c00d800d1b3a000c28484fb155616d45b2406380c60af410f80d105e2123c02784dd176600347398cd1186a376a068c063043e08e401382bd01a2142400d84fb03de3d0412285b709a20dac59b421f8f9e018c06bc2390616009a031c0d700c61ec418787ce80c71ec406b82bd0efe1f3c3d48e0b003e0054006801b06be2d0c3d5804f09ba2ecc03187c3183a087c3998f090f41035e15e8cd305421f0c345804f09ba2ecc006801f0036005403187b10f4238bc1908eef0fa2288406b87a885430af466987c30cde1a2c02784dd1766003400f801b002a202c03182a10fa10af602784dd1766003400f801b002a20344058183030219bc3e180630f621f4410f82a19ae238ba10fc00d0036005402784dd1766007c031880b0fa20c8c1af8d35061e11a43d48b430f5506d6284801b03de050a0d7c48f19420a820b5cb8503ee2ee2068c16b009e003428483610036140c05680d10bae3832068c80901a21f0a0b5c04f001a0d8400d801510162aac06780ad18961f0c3bf841b0f8d034666180d082d31e143c384090f05050e10f81af004d035e23484bd09ca1cf438780d6827f11a425e8cfd09c9035e6ac8352817b19f4322812502b60ecc0b5409b989a1ca405b85bd00d727447b140678c463462013c02700ce0c643074027804e090c0334027804e14cc4644027917e009c466809b00d6228405e88cb081e105446188c1189a02dc1828fc9119e26ec7fa87331fb902f603588a1013634a43d181690d9223443a281a51d9101ae04d80670f4a1e8c06b80c91196023c0358305119e05a436488d10e8a230c0d284091e2a230445e848b0ace0ef4326866a813723144d88403119602f4433813f11420c1403388cf02d233cc2d2809b01de184209fccbb0602233c2d188ba817b231420188cb07fa23042b380670c5601ec66088c70756118460e83650e6a315421686051bd101ae033847508e2219c35488c0804f22fc05e88bd060a019c6d088a101ae232c32182bd08e6233c0b488d100d6217471886db0ede3b144338773097a144c09186d70dfa050c1518027027d05a603389451b7e26c205ec8bf036a219c0b488a1017a))))) (q (q (q (ReplayFast.packedGroup 6 0x7d473047e383ea3882049c1f5012500ce0fa80328d6b07d435a47db83ea33aa3ecc1f518f11f564d08026800b07d400247d183ea3c2a058c1f501611f3e0fa89a882c307d40b047cb8fd2009a3e3c1f519491f0e0fa8ac48f2707d43c946618cc2009a2cfc59f004d1efe0fa8c80837b06f401347bd9426009a2cac595004d15862b080268f73397c01340b383ea02ca007c1f5001d1ed60fa8cb68f6307d468547af83ea22123d6c1f519ad1ea60fa8b0a8f4f07d477e47a59b6a009a3d1c1f516c11e860fa8cd484cf07d413347999882009a082c1f5020905160fa81448f1f07d464c478b83ea39ba3c3c1f5113100de0fa8036842b07d410a40f583ea03d23c2c1f51bfd1e0e0fa8ec68f0307d4552458383ea160a3bfc807004d031e06380268ef707d47c6473183ea1cc23b7c1f51f091db60fa8e348ed707d4637476783ea3a7a3b2c1f510251d8e0fa8f3c8ebb07d4799474f83ea38ca3a3c1f518ed1d160fa874684b707d412d474383ea317a10cc219004d06fe0fa81be842f085c013421b8436009a054c0a9004d082e1058026841b0834013473d83ea30b2050c0a1004d06de0db802684830904013423d847a009a2d4c5a9004d16e60fa85b88b6b07d42da40a38146009a39dcb83004d16c62d8802680cb0194397d055128d019624382e900c91aa681684e68b4f04d47e0446f8d52009a0a0c67919e1029e0538026803f363c459401b927e006c121894b003e2a7c43b84cb0f8a0d3c70085a711fe251c23786411afe22cc0c48d6518d223c475f8d370246013c15f81408e5b30742088417126e24847fa89128e4b18643384723926e24e42a5890e866f0c1c19b47018616227a37eca7903fa296a367c1ff04120bdc55d429384720a4a35cc58106c100360068f388d5f003479d46a9801a374219ac00d06691a9e00687628d430034808469d801a3b321c7c00d071d032e00680ca877f00341df468f801a308a1b9c00d06e502c600680b08cf7003435745ed801a17b2337c00d175919b60068ed68cd700347814667801a3972331c00d1a11198600689b48abb00342ae459f801a167a2cac00d0b29192e0068d028c8f003458f4551801a1542315c00d1875166600685988c3300346994613801a2bda307c00d183518060068dba8bff0034721406f801a01ba2fcc00d0cc5030e00680c28bef00347d945df801a1d0a2dbc00d1b09169e00690148b3b00346c4457f801a1a722afc00d0abd159e006872c8acb00347b3453d801a3daa299c00d0ed5148e00689ea8a1f00344f64509801a3b6a281c00d13d113f6006857e89f7003465e43b1801a0ec226ac00d0ac9134e0068ccc891700347574465801a1d9222fc00d1b81110e0068618887b00346864429801a331a211c00d1af50ece006876686f700346ab436f801a34aa1b5c00d141d0d8e0068c3086c300342874021801a00821afc4c519c90d0e21d82390bfd0ce6227845d02ad0cbe1978b9b03ee2f2a197c20503fe2dca195c46308ae0ea20f7c143048207ba191c20504122aba190cc6f02850bc641f899f10810bb65ea8b1908562f220c5c18b16b50b9e2a0845085c7003467585b50a1615d472d42bd857a2adc1048ba2857b081415e42e1966a07dc5a542c58472081c01342bd84062b7215cc23916290a8676c882c852716cc013424b8c92261a11dc695043f169c01341b5836a0c043d341f3971a009a056c0ad028506d63d78239004e0c1c3d341818b162ed20b4c00d0aea14f46e0850f0bf21a5a09fc4f50d7104ce00681ab1df5034611c8730819b08e466a40af993a3e1c300869a8157237c2658f4280e7057411c862305ca33144d481db17fd01ae00687c50c461a542d68b79126e018c49f84bd129621dc237806b127e0574713406b801a1f1431186950b5a2de449b887700c624fc3368903027e23c412a8303004e16744f64065801a1f1431186950b5a2de449b846f00c624fc25e84e50e6633d46d78d3711e1018e00686950b5a132c2439016809f0cbc0918643057e34dc3b986fd054609346b788e11e26181407f804f1206351c1818026809f3c4c302832f0246190c15f8d370ee61bf4151824d1ade23841708292809b048c15f8880803708e400d8026803f00544704009830204a4176801500fe002200dc30b1291002600d80090472009c185801f082a245200fc01b0ffa007c178848f02ba30d479a401b801a00243e28913128e00544708d85082e20b2004c239004e0c1c004401584720c1c0134009801224f4269801e801300240ae801b002a007c00684150f66106c20784031046242c4868cdf08a6019200dc0090036244c69b88f70ee60ff420b872b125a20b44078cdf11c2114c173401f92d6235a00ac4730c16105447582b91e21002600a801f00e60034094867b094e36cc49e834302f60024005800702ba01341b780ff16f9005611c8027002a3d640948239004e0d0c0bd830700990056006865b0252134c171801f1a5e0d0c27e81330762381c0668014803f0b144a5401b82ba217a00acb89136620b2006c0ab001a006c03587c70f8600543d08e85043d005600d80ab00d61f0c0ae87ad002a133c1b587d112fe018a00dc01f001a1f1c00a801b0155007e00a80ab0f1e1ec200dc7bf0f7a1ed420a87c2801b005405584cf00c6013c26e835f06c6) (q (ReplayFast.packedGroup 6 0xd3c0fc472f8d4e392c120872089db1e7412087490e5e13b43538e4b0fce1c823cec72f09da1a9c725879d0fce0c44418479d8e5e13b4725831110f51d2635388108e5f1a9c2648e4b047202ec3f5881689db13b443686a71c961f9c42244ed89da21b43f3874889db1a9c2648e3709da205214ac11705291a9e11e872f0d4e1db60c48f4e8e93132427384891e9e08e40c9472f8992036412285848dbb1cbc26487111fae392c36e8917080224c236ec3050db91cbe36e86671c961c8618288308dbb1b74390866709921c447eb88210e5b366447c47219c9608e4594830b116d1b7636e8e4b1fae199c264871101ae343a36ec1630cce311424481931e9d1ae602b80208d4f392c0fc46678482392c2648df703f1194e18289168bbb02343d345a7836209b408c80fb1ba508d61cd83a114e607dc536413d8c0e31c2090c905184e23fa081c4a31d49024613882bc80a7040c09e80910242033c02982348b0b139c3fb8d5c8243048412042359c762f6a090c1030e8e1ec422980e909dd040e081874719de0fba081c1031fae0484182895082433f5c09e83190ca616141c583870206079c26b85dd0cce190470083f10b7a38743b887730eea1ddc62a86f70dca048445b88ab115e302c45441219c02048411a85a7206620c44128823181620a2333c65302061256182894c8243048423d84951b8d177673287d50bb9194e2c28e0b08c204f41a78e8f048e064a2aac2c7179e23944c4855513251736434818d103916162c283ec8b4f21f4432887b10f221bc439887102ca1c82081cfd71c8e0fc422985cd020504f609e8e4708a638ec5ed83ed09661d1c3bf413d860a04f22cfc3110479153630288dd11ae11ac46c413d8a9a387c251878d1c02382c0c18809089606ac418887b127624942cf83ef188e160448b813d0cce23922cfc809124a112c418859f081a245a2cfce1f09463a5c3b6823c8ae7379436e88928a9b0c147eb894d12a2338c82a887a8a7f298452e842b14bd0fc61f883ef08a63bca29bc9c1138612e2288c44f158113fe29b86b8899b0c1445b4479864e3792231c1490335113627085a68317062c5a5444196ee2e94211c22516d50f6e2078403123504960848020809f19140928771009e1dca1c8cc1d11b90cd62d788e682bf144429a854c81830c0c48140978a5616d2037c3350166091c0d380c10aea0674268867f02be1764677853f0a821a5c04b875d0e8a33641a1806f034e06e4062c5df018a00821a1c30706062352060c0b31b4e07e419a40978182025a19ac1b7066a0cee6c08fc70612241a19ac7cb01650ade26c886d11aa0adc47441ed8e7a24020b4c1691285057e1db899b0166134433f8d6102be07b20cec52b0d5d02ce12380090f3a0674059890107b61e744808009076e349c5b440b3860a02ca109c4c1082a3d844378fcd1e2e0c44726833510f105a618289008167091c004879d033a02cc4a18951120e05a4266893b0b820c9c60e873319ea41320b4c0b3033a241c0b48303014d05a6059824712a200242e081a702d22b7c08f820903fa304c1098bd282d3176c62986bb19be37ac1c886af0b3d02ce3ce80b3023d02f628c857281670c0c0ce8901017a0674123811f0f0a05a405280b282d3002468f83da817b067419d84d1048e069c0dc81bb0846032473283b719be266c2298461017a194c1a140bd99be114c1db8d271336069c04f81690c9602f4368442380120f6e20188fc82d313440d380c91cca0edc66f899b188605a422983438d4e07b219dc4d1067616c4053858507bd0cee26887b4833b091c0ce85db030a00247598b66833b061412380c9076e337c4cd8a8d025e025c0ce84631ca50b56160892b07fe2442160c41508062432154c4ff077213f204bc09f02be025a0fcc3030616241a0f6c4e114ca06760d380210c9601141ed40bd834e108c4bc8cd880e72f2456a81f9173101ae66e842c809f11341c380bc8013007c00d815d11e2252c027893d00d6002477788b280d7007c027893d1296006c0ae88f100e6252467c806b116501ce00f801b02ba23c4027893d097a252c0ce88e100e61d244a3419d803e006c4a581ed10ed013e00f801b033a22cc0048877009e23844a581ed82ba11e20cec01f0036013c470815d11e2252c32284e30676214c0ce8877048620b41a189490cf235142028e2308e22d4c49680b7189a244a0cec01f003605744788c391295013e4a5801f0036057447884e3009e22cc429819d187221da027c04f00d7007c00d89491296002443b847502ba07b2027c01f0036002443b847502ba23c4091894b00e6251c15f804f1e31007e481801f105a0196181811e803f007c032806b11c20b0415a82c310ee23c44a3830f12920aa46ac893680d7252c1938065003e252c03589471c4a0b1c4a48877087624dc25e873880d7019400f894b00d623c415d8877033a348449b406b80ca0acc182894917ca01aa032c01f12960c9c578894706a61c243868cf51a361cb42208948803f24fc4a5830512920b544788c2f0602007c470806510ed0b56182894912960b5443b87f9003d0b5616a8d070e5d1fe616a8d071e02251a0fac1f51de10c860fa83208d5f07d464342e383ea0b8a013c6af004d0cd619a802680cf07d403346a18d42009a11cc239004d1fc66a380268fd3) (ReplayFast.packedGroup 6 0x504469864d02ee101c46d809b10d204b438b9026813702ac02988e111ce00e44518177080e236c04788e50cf20ca404d817282ef02ac473808f11ca19e401c88a30652207470d815911b505060a088d90156014c4708177082620720bbce1b07f2236a0a0c0ab11ce023c472867911be014c4708039114637d471180b7189a236c0a084070b9902ae055881d00a6381447040ab80a6238447385c111ae237c02988e1015621a43f3840b11b102ae473808f11ca19e401c88a306523af4352408f80a6238401c88a311ce023c5a8881c8147132c0da84871c02018c3888c450a99023e46f805311c2239c05588691dbe354c471405391ce00e445181b502b6014c46f8ec916ea12fc25e88e511b2237436488e3134a21a440088d707fa105c46d881d06061e92029c07302ea235c276840d11b100e60bd88df02ee238c2398fcb00a6238401c88d3069e023c4738d370ee61cac7d186050145023e7e5817b11be023c02988e1128a36fc46d83f711b105de7e5817b11be014c470803911a606d41a786c911ba30743998cf51a6e05dc473417b811e00e41a78795154e40cc6de88dd0c6e0adc7c088e51e962fe20bbce2901470d0c11d408f903a028c0bb88df0072234c18f805311c206d404788e71f8e087c2fc869511ba18147148469181e238a047c17711be014c470817b11b216a4047417b82ee104446f41778072234c18f81771f8d028e40e803911a60c7c05188df02ee0c4447241778072234c6db8d8f11ae0a9443440a381462364208881c8147207402988e109da237c18888e51b7e1694473808f8072234c69b87771a3619f40da8cf10822105c60e886911b2235c33188dc80a7014c46f805b881e106c20a840311b2023c40e405380b6014c40e405b8896061c46d83f907fe016a047c8d71a7a236a02dc95f11b1014e209841911b237bc46b40398b5e014c470805b103a00e420d88de8073239c18e805311c2023c01c88e71bc23f1a01cc319026a00e40bd80b71c0e014c4708ce90b821dd43bc86f70e1e08dc0e08fed1f25016e02988e1007204d40da834f00b60ec424f817702f612d4064830311b6028c1fc88d91b0216c41ef405b8b5e239c02988e1007204d40c3817f11be21a433e831d19d217046a987771626238c68d82b30c9a10542078c1d055a235c46c8d6d11b9014e19a803900a6237c0ba84ed00e6235c6bc80d910d211e43b4805b1501014e02988db080a1b7440e405380720c54473837300a6237a1b9cd7906fd0c5608a85cf1ca9014e123881d00a6105c46b4053826a06d41938372807304d40da8315068a239c01c88d700a6237c355843711b60dce1de861b0eee346c60e88dd084211fc6448ccf0ca20dcc2af8c8a8c3719f435186a51e5e18fc2de8d8d11c510de18a83450072235c02988df11ce19f43f287771a360e441a283150072235c02988df07ee236435581b5084211fc2268fc706c30db4657811d086e186c1dc83608d570c541a2803911ae014c46f80090d56100c46d46ab862a0d1401c88d700a6237c1c5840f11b2337c1bec41b1039014e473834f00a6236c0ba801f011e37d41fc88d882eb38041be405391ce05d40048e0100a505d604786ab1f95023e2e0834f0cfa060c58988691b020b1c76f88e280730d1447383990072023c46d844b02ea060c741837f9c0211e20bac8e71d06382c7008fdb06fd05ce20988d8811f0d3c1fa88d909da0ffc00f4039826a237c047803907fa236a01ccead036a105c204881d11b203241db8175025e266c01c8020811f237c238834509c206d40b7817307fa236c3928fcd183a102420a88e511ba2364004808f08421c641db84fc8e4b0c541a288e70cfa237c1fe88db02e61ccc67a86a50b7a399420488d8855313dc15444c58cda1c9221fc261087d0cde19b823885af16ac16b42ab898a0aaa12bd04704ad13ee0da84fa89ff06ac27f472f989e06d233dcf05047119b66cd81b48c573adc0da45fd835a17f41b0459f8cfe38a474086491b2d13ae33d866c899b3acc004447986fe13b476f84790b3e249223cc37d06fe3b7c23c859f122d11e6206807286ff0df403984ed06fe21c4206886e86ff0df403984ed20aa248c206891486fb0c146db807309da24941be83fb12610df6736807301b20d3c19380531116064a029c4ed090a0e2c03980d90e22128c62387e11d2e014c7368db702e62f0c56985f10bde07f47e387991dd501ce03986dd1dbe167c41841ef860608f20acc0bf0b8a0562039c4ed0e5e01cc7008479099a061c2778457201a33fc0f784eb11220c4412041ef9f7a39d41bf837d09ee07ba275c18716bd11e6700903309da36f42658db710ca22ac45a879f115222bc3aa82c70c823c8c1fa88a3115a3c3431583191f6a1a5a039c72f09da209440c882f0efa19042758811058e11e441884cb1b6e208c70088291f223c8c1b3881d17de3c341fa882700a618ac3bf869704e20a24039457387ea209a23cc4eb10220b1c23c8e01105113ae2448d8f09d635e409481831062131c18a857310511cbe3a4872f1eda0ca40b18e01206621cc27688710d3e0d3c6128db71f2221bc1b3834d17f91d260b18721069e0212397c82f0dbb0c0c12046a788be1a62333c96110ae02fc41a44ed8cce1cbc27681390d4e1b7440488210eda32ca397ce4b0e5e))) (q (q (ReplayFast.packedGroup 6 0x90c1228037000109de6588a328003113c22d867301a231141e085110a56108438d86d1095a11641f68277033a176c6978195140a27c44e28a0113ca281c09d887f000109de212842108b2116c2a380b10c663a8a13ac083005a14ac0e781db03ae08640d384b108b6117413b8745055e09fc13a83791ed20d1c58e8a0284ff1094210845908b617bc32885470c0218ca13bc09708421c6c3688ea284eb00b410c80bd81de07ea04bc02d03b2075c21084270082020c05e845b08ba075c10c877b0506073c15781db096212bc212845907ce03bc04b8547016207e41ab8dcf0d620cb451e409784321d7425784a10aea17bc34b8096817b0ce408b4083805a086435581cf03b6086422c845b0e4a33da016c421084e00b4041802d08421c6c36880bd050a3a8a05ec0bd04ea085c3c184f703fe067c50f4275817a108438d86d103ae128413a84af005a1a645344275894212b41f084af0d3609dc11c82750136014c470858912dd02f601684210e361b4421380bd149a0a1463a40bd8842109c041c0410506046a016ca4f039e0da434680bd0416287c041802d0855020e0208421084e0a3408d402d8416287c210871b0da21bec01683c9010502f61b4845b08ba075c15784ad0942108438d86d10d1a0f8425786e10e921d543ae829b0d360824210871b0da2277c13f899706ce2652041c0830d9a1afc18880bc86d3076434685370416287c215868d095a1284210871b0da20f8429b820b143e075c288845b08ba0abc387836913ea272c09d8a2a86d3082c50f823903ae108438d86d1079206dc0ed836909b21d2a387c4a10a2212b4210871b0da20f8438786fa86d328ac4e38a2d073e0da229bc1d70a22116c22e82af096212bc25684a10dc21d243aa829b10d608244e9813b0a6d1d5610489da8e9308244ec46e184122752346c08b143e1b840ff82168117085c01e81a7039e022c3b181d907610c4634683108e4b33bc2a3471b83b6116422781d9075d1c5e22c844f1f310da64ed836914551c3e1e488708df70bec51146e185f628921b4c02d07921b841b4442b85f62762188c2fb144d09fe34689e084ef12bc250869b04fe293413b820913c109fe210893b062223fa13bca4d0412274c21589de84eb09dc4fc8275146109de13b827f13e51aae50f81fd13c5186e0ed867286f30de401e82110ece287c4f281cf044627fa1bcc61b06f21aaa30dc61b0422000c50446ab83e2287a117c1f10cc905060a08b6f04061bea0a0c1fd0df503463558357028208e419180d103fa34145e1852b042a073c5e9822f17511c26207841b10490eb61d6881c828309140a042299306239a0a0c6ab06ae08e40a0878b01a20c8c5618adf04522b4a37dcabd03ee2ac20a0c2390a5603441918140862b0c5449246f7887e0a5c47146df942a285c25c45ad86b216b2355c0d10d551ae635c890b082e209235cc4110812208a355c23906461a8e82f8aa88cf329bc0fb8a748ccb287c0fb8a148cc7195c77485468ca3113c22d8f2c8c7f058464a41b1852e06c404d461b941208144fe45e79e9216ec6ad45cd953608e22dcc30b12c911465f881e4820b1f6c2ba8451076e04122d7cc530f1516a64b18859106d0a8e2f485e70545159e1cf875100561c6a2afca8703fe29d2164c29d0592070a21bc4371712101c495455581f2045a2a6c0031ef5144e7a08238893f07641d54445888a0ffc20a8980888b25dc2018974886f2e2441543b188ba116421386b88723114c22b805686fb29ac0ff8a7086f307dc4fe437386e62afc1048bca86e707fc0fe8ad6866b064413840b9864602e411c833502e60d6410343358472034468243238472090c1384315813220c2151cadb04062e82124c4db0842131c05a40b9848602e2109c2bd0f4213ca05cc2450cb608e410985b90f5e09240c48357006202e47d087c720b2035400484cd05462094156c3f9104d0a8e79f8afe817308e41098271048a054451c80b882a3054411c40b98472084c159827115c208e439880b8846f16e42bc8236849308e410982450c7a16e211bce090a4e1072109c0910471028e26580a28383385c10481fd177505ee11c8143049209c20bbc4cb0786391a0b9c323159a080c5c3416583fe2b720a8c0b9028333b456140b99ea608e205ac7470b0602d457340ab815607fc0fb8b9081572dbc1028bc08147160c34c409b848a023e02988d4809b048c1a98c0f0e121c2c38686fb0e561b5c68d82a30cca3f34289804c80ff257441d405989da09c2029c065103a00e445180b900a60d3c0a883051f6226ec47282b30e66016403f88e31f5621a41bc88dd183a021446f407f82a226ec39986df18aa352446e8c1d0146237a02cc05300720d3c1a38b7b1be6238a029c05311c2016403f841511ad01fe02c805311c20df402c808f0e660e4402988e100b2023c399840f11b201fc0da8ff5008e084c472408f8072014c47088e7114611147f78165016e368c46d407f8072016402988e11146239c19481b511c63894472807f103a023c46b85c1167a2374207856711b1023e02c805312d501fe02c88e70072228c1a788e312fe234c4d2886900a60b6c09684e301b2066403f8e8280b3014c47080391146239c19488df011e239404d88e300b2155443485cd091231140b9409b91be014c47084870156) (ReplayFast.packedGroup 6 0x50c12d808b0b760d5c56886cf176902e605187a10492022a055c1150486006432a864f08c2116c22a8b29047200e426f8bff087e156c05587470ec602d46468cef07e613240bc80b90ccd02ae11c8143015609c41ab8d38822b045400c84551889045608a8239048609c41ab86b50072076c0e0905d1c2d045600c845509dd022e7be86331e0a14bc0a140198032022c0c88f4f01a20482045c01909ee19ec045813f0d6604540dd84f3047104fe00c83570116048627b867b052504160bd81ff1799022e11c8731003214ac29380d11fa213242d58aa1165200e404580d10472137c3d183cf045e058474584b91f3a0452045c0d1099213b400c85ab0a5608e42e68357020a1ada00cc08b0032002c00e81a7035618ac12181211542380408b41218472034475d8142811709140458d4f012f0d5c31e408b8116132404b81210d6e0d5c0e781db0cde13a2090c239012e07640458def1542048409f8b290072218c0b886850d5a05bc245835b03221ba43d38e0104721b44319893d1e3a0604333853f0e020774571813b15e5077638081ff04f906060bd81ff05d905ee7208173982a1974606417181161acc1ab8f4e82df022c11c813f0c21025e0908239027e025c0a1413f8b6a1abc34386b0812f022c6f784c91542025c1ab8d5c812f08e435986b706b61a141b785230322150401981e48117048411c80d1012e114c244847d0116050c09f833506b504fe06880b9027e04840a1823900720d5c6ae82710f86128c5c780ed1e52153428388890c72169a09fc12104723c9435b408b82420c8c0454121847233bc3e8408b812e022c0ed81cf0cdd022e04b848501a2048404583570d661a142458848824308e40c88f40812f03445948239007213bc0c8835704e21acc35b86b502861a141b7852315a2122c3748541012e18d470b82a103020c5204bc271038241743338a9104422a4a045c23919de03447a04039890e192401c808b0242025c11c85090fc60bbc0b78da90a060b8c1ab81431cd609c204bc0970116121c09f825f1d0217442e9843d02e605c40474173812e022c32484c7053e185c24541718c9204fc243809702e20bcc16e816f0116097c74085d10ba610f4805826a82e3121c3248121007205bc045813f04be3a042e880970ba610f40bd8e63188a36a4339848b0bfa15b46248c21011e09945ae8c1902e20f14187892482e32084481841311f505be0eb861a827f3b7c01c84870116048412f8e810a0e04fc65a81fb012e192426f8e0b010e09d44dc816f02e2077425084c9098e05cc2338f070c76367c63081b71c5a050a13ac277068e064c16e8fbb1b5a04b40ea89a684bf19243428687022a143c443416f890e09d404b808b0072192426f8cb51d0205c40b7813f0a0e3ae400086d304be400433484ff18d60a3c1f3814283bb04840c98039012e022c324848709be15b433982e916fe04540ee816f1d0204fc28386d30c7625cc26383b284ef078c76742758c9228fc5a742198e4220820eecb7f02e2064a0bdc4870c92158c04b808b007231142bb86150c1d05ce01c84a50bca3a02090c487188a00e40908edf0aed04867318e0b0322025c090817305120cea0b9ce0b01de0af408f41218c92121c27384a51d02382c07781912066025c0458673192e076c08f81430f0205cc2c0843d056d02b638e83e8812f3cdc0f085c8811700e424381a7035606d40458def1c9215dc0a1809701de39b204bc1ab034e002c00c85770159022e24380390f8a1ecc622840b0f6d00e601c8487012e05ec2cf88310636241c045812082f73b7c3e6408b80721924243859f011620c45538dc91c3d04860da859f1f8d025e34580390c92121c0418aa70636139c6c584a51f6e025c045c2d30885020e182830b0472208201cc039069e121c76f8d8b01163f1a01cc0390106025e184809a810700e434580831652362c243808b85d2110a041c0d90106121c0458edd1d01022e2e585c70bde17c427684870b92022c7434083810603643248e0b1d1e064a041c08316fd00e62438039036a2dfc2cf890701070d5c70540398072020c27684871dbe025c17584651d0e069c0d587f50a2e05ea04bc90705ca1cbc221403981b2192432d8db716221c4467d8dd5094a32d474083550b96171c7478193195200e40908097120d04866c5843c812f026c474886d1dea048201cc711094a03646ea864919f632d41aa8b111c023a042e585c71d1e064c65482b3097636dc18286050f9a21ec47a893b087a048c728803881170a2421e8019001606ac056408389da1924263829f208a2b2c0da855c805b193416f812d091e12f42348c1d0e6a315421681dd085d00062108001127a07640418217005a075c25784a1011614443ae869b03f1022e2108083011603bc10b802d0e361b4425684a1012e07fc50f83d91dc5025e04183e703b600b400081d708421c6c3688a41145e29144e689f7073e04ec44b408b8106085c0168a4f0116000a041c71b08421b440168001095a12841f0891d0e3610843688e02805b086400081d70842116c22e8083005a28cc3bd875d03b6073c1418a551492286c1578a290cba0a6c4cc408383ae116c227861a805b075c0ec85110002108438d86d113f6273c5218277073a225a000c1d7005a076404b8219010600f40ed81cf04ea)) (q (ReplayFast.packedGroup 6 0x2b941108b25010e2c3a02fcef904162a64104820f165900ae11c81db039e075c012813f015606c41048a8b181230345d7810100560e7c025875d0ace017c59680990d86054c14d8be90532096a0d8cad515ba2b6452d8ab90a320e7c015804b0a6a1b12055c2390362082456a8ad914b62ae402580ab1552070c1ab8ad283632a2c080813b0eba2cb2012c23901a20f0439886fd15862f245de8ba901061d4402580250e26159c64182bf06b9063e56a81fd1791020e5e681fd15b101b6276824501063f5c0368db7104615cc412408385122082036c721048a2082026c083106219fc41588110602014c6a58829009a01b440c404d8cfe0d3c0cd830100a620ac18187b9104a369440f8317009a0204207882c809b20441a7819b1b4a207c15d882b08ea20bc321804c82e720b43908073106600e4276882510220aec14c877d069e15fc6db85f91f220bd47698bee82e3060c37f872082d70c04047413383560fac3138393026505960ab8bd104122b0a0abc1fd02c905060a5819a827b104c208893e8243347c2ec4101951630246068add175e05cc01240a38782159a03fcb2d165e178c59540638b621a52020c50109f2117c39d403588aa3a6a019c66b006a079200ac527013900161218005002a39ac019823904e203441624033800a005466984870b76010421881db1bad0056002863d000a16ec49e80150032238c147823911ca239c2c582ab06be0acc4d7401b8e623412002ce01031e06240208019048608e4271893d023200143c281bf0572091400d81db195a01fc184806300661fb42668e6501a204046084063800a010411c807f0f0609143c28ddf00c501fe00c8243008208e400281bf0312063c08c8cad039e0d5c0ed84e3048a006c21880a300c601fc229848707c6312c42785db04c620f42ad8c02814718dc2438dd680ff09146228063899610c40208239036a034434a813d04d6121c2ac40338032010411c84310f061abc0ed86bb0c760c240e0831111c5001611c80190486063c020893d02320d6405181b100c60484138800518c63be401f805d099a1fb2002c2390486063c0208189127a04641ac80a30362169c031812104e237bc01984c9000a13cc357838500ba1fb470f898b05da2b2403f822b1601048615e81210b69018e1ac818f0146169c08c81b106ae06240208239036a1a54689878708be018c39882390282156c32b89e680c7028c34a80d1036a0d640318239031e04640d887871c120064271801b0b4e0d5c0c482430f46001462281f104ba114c7bf8f890ab60fb40b585db0dee300c44640a38312090c11c80a304e2055c0b88691079e05840bb41718146055c11c824304e2132434c868302e1055e11c824304e2132470f8636827b132c35340a3847204f40688143014608e44018f04827b202461482391e0a054204ec57b0b69010611c82290f260274020818f0231010611c82290f260274218804117b203dc0ec81190912055a04ec01909c6091400d82f3045214bc295852504721e4c27a8243013a24f413884310625040611c893d0d2a04043058310820308e4138893d0eca238c303831515b9027604e801909c6091400d82f3045214bc29586950a4a08e43c2879309ee13d46e68def15421754608893d0202238c3038a9d12f5040644e8101160d027600c84e3048a006c17982290a5e14ac34a852504721e143c984f709ea090c0c7893d027a09c46e68def0baa00cc04e413d847208a43c9893d031e0064271824500360bcc297852b0d2a14943c284f709ea090c0ec8359062637346f785d5013b304442d898b00fe2274306860b013901fe09e807e86271a54189831b131a20e42c7897c86370eb457043138d2a0c4430581c119563042188c31312990bce114852f09f213dc0da861284530c4419185ad0622149c0688fd1036a13d427c82f30b562a8408c832d1aea24f46f7801909c6006c27b82430bae017403f831b0c0e08a460b432d86b20c8e1888f4f01a10c6e41c840713090c4627b823902e20af411c430f86062412185c98f11e10c260ed905a85e7166406842ef8a42148a175c3ed17ba122a0e2c1c514fa0e845fd41c5873a0712172ce751bea1b42171c445051d043e087848302550806539820114b1009628a802484f30c6413c42b788ea11cc43c42a1800217720d1c31903450a7e0088883025d0a6e015839f009615141ae4067823e090c174806703f1049623f836106da154c7f4410f821e0492149c8b1081e22aa062c45301890a3e04d88e0851301cc419428386da39e213fc333135509e61998894804b0e7c29a80250a9d09de0cd85b284eb37bc6e68e011d2509ae6148639083a3cc2132ca351476178c51b425f92620ffc48b422f85aa0e74489420389022bd479083750285056619e815883eb10841db87190f1a13f20eec03d0fd106462fd84fb04f218e20c0c37d040a07dc53b40db95d2036c55441799042026447d417183ea13ca0b7c03d0f4e00dc761415f980207fc5e1413f97ea082456741218af6341208ac20313c502e64ce86ee81571bd438386f10e2a0e7c3a8858d02bd00961cf873f0e821c54363875101320092045c4ef01de09c200cc01906b237ea00cc01908aa022c62280d08117090c00c84550472022c6228270811700e411c80190c9e02ac05c8e630caa) (ReplayFast.packedGroup 6 0xba46f6866d052e0efc745401f8bb635da007c043005e00a4008800f0f8a007c68283d501da03bc1d58f4f0f8210543d9401f801e00a400e800b008600bc00980111f2a07840f1866d0c5618bc08b8d0507aa03bc1958d5e801f010c01785ab0052089c008800f003e3d3a007c1ed061e341433283d5014a027c07680e301de0184060800f177e07540278303114d013e2ef812f071e03145f8400f8a920eac74e812f0582003c32540499a0a0042021c02903f60042020c6810d221472017c0290286004405e802e806700cc5e381f7172d00ce10281ff16e100a600885a509e5009e1db8fe48027004c01880490d22010401385a50012001400884d11a0a0f3c014804308422fb404688df00b60e9401940498022341470480410062009c00883d50b4a001426880431a4632bc57d803b05c6114c01b83ec80870024002893d083e239c46f84d702ba016c25e840308d2234c45188db009e34da020c307002100ce1ea83cf161a10e416a8453001e2e3c0d9403189e60042017cb33002100a625582330dbd009e009803100220d5c170401f81de3412009c343002313442d886990d021a54009800d07821a2c00882f900222ddc58c8bd10a3600bc37686bf09e2164c17b8571176e2f4c0d682ef0bd22f32008cb2517262f0c0088c00802716c43e5801309da050c34a82751bde00347008e930472007c1e085db02861a2c0138029008200cc03f81d5044a2c5a020cba30bc62e7c0ea8422806700441158afd00a208945d74029974a304c0088b2e804f009c5e94013801a16c40a180a704720f04345801303362d2c5878b3500222d92009c2390f9616c41a4823d09a21a6434182db0026075415381d30155004e00682390f9616c41a482db0c56050c009823d00121a540f984d10d3200a403481e30d4236b4129808f0322314c03f827b088100a6315868103ca053c73e8ef70a46021c73b402796ee2c645e48bd1005e14642b8871e802716c43e58143014e10dc11e8008802309bc017400d847a004c2d882390052050c008808f0152046c64881b50d4202842ef80a700d20c0411c848305ae06d42d884d11042240c34c8695004e106400686750d8223e2009c029002216c40a18013008600cc35080a10152177c6c78153022e0a4402086310cc20e5412c40438b62004c73184ed0052138400881430152029c11c81ad0a161434019866d02a618bc3118129030637d409f809901a500ce1458062802700a400885b10286018c3e5862f0c0a03fc05480a10066004c3e087530f5500ce26885b104721a6434184af03e602a40a98129050e0a2c27080a10d4217dc03481c903ca14ec0a6853d160500a62d886950b62050c0088049005202a40a98033023608e405381990142043c16d81d1015d00ce2d88143015200440a9805500921a8411c80a70052066405084d10516188c316861d050e3f64021812b00d2114c29e8033135a07942a0846e806716c411c8143014e066401940af83320d1c0c540339c1a00ca02ac5b10286029c0148dbf047206642d88695069a327417e4049835a16c40a180a7005201246df81b08093004c0a180a701421f1406787c1082a10dc20d8c4d104500a611c84ed0b62398c0088143014e13441a6802901aa012407c8193028e052c0a4848900aa02bc07b40558d021a0c25785b11cc613b426d80a9014203ec3de81bd0c460dac6f7805508a103ee0d68ba70d4231ec230813681f316c40a1801109a216ec6808e8a813316c4731823909da37d40a180a70152028416781010f7901262d88143014202a40538560805308e405384ed0b62398c1a680a1074a02a41db8dcd027e401c0c986bb18a604e40a5814901321cec3658675008632745f082610732311c4ac80cf13922844024802881331a0c13a836b04b20a44136808e802316c40a18011013209d434a40998282026407c801d084e004426d82a9047213b42d88e6301f6050c0538109032606a42d88e63047213b40a180a70152028416787bd020217dc242844c835313b400f8119011e03dc0ef81e11faa0c04410841911f1042607d81088283026411c801109da16c473180fb0286029c1a48c3703260426083814b01ef176c2668a1d011d02662d88143014e0a7c0088e63047203ec0d440118f960042019cb1d068e299c1178b58802303e407d8427003a16c40a180a1014e08e426881b109c20aa40df823d01ee03ec00e80110d321a5425985fb021204bc7038883069202640e981df03c600cc23086571c9d026634a81410156135404c4141859e09a404740ab8d2a00240f280ab038e023c2eb81c11511042600480fb0282066c0838109011e18e4544852118a6070650e85e3173e09cc5f941bf81f2007421385b10286029c07d81b109c20aa407b82390c0606fc231814103360534083808f0a1e10fc0f28543085106fe07d860301f2007421384e1055203dc00885b1028602a405080a7047213440978e071106092c1a483b705ba143c01981c703a613f4214904b04062c820d8c239033206a61a682fc82a71e4408b413f9bea13b42f340d38bb6007c00985051f2a1cbc06983970cb212241a48f4708ce256413241018c5e0404096872f0a65040600f80ab055e195c2fb87b308321df2055c1a9038e17da04ccc3303aa14e4157405f80be2c640e78b170446)))) (q (q (ReplayFast.packedGroup 6 0x248c2358938809300f401c89431c2a0c64477804910560a9402788748093019c01540438086253401e80491b7e10244914049807a10544a34043807a012402187cd11ea01fc0314043807a3854021841511e1013e510802a8093192402780810092017452887cc8103013c01e847100c6288404082b500a5013e01e8471009e018c04082bb082a21da040c0050cfe0c5c180808f0c461a5c25d8d5509c9018e20a8948809f010c01e84e3082e013422483fd1261010e0318048807b028432980a1009e1ecc01e8dbf1216010c180828f0afe3c344888303018e08ec251861d0ebe13ac430407f80920d1416984d2807b00f448c404f9226010e05788230086106c4884043800a010c0b180af0156021448b40439152028401e89190072245418c80ab122e400c6f086051b1e23ac607847b10dd00f6054803d1222132c0408d5c807b029c0218db1009e010c201890d0f6602a403f86230bc211d434f8c1d09ca106c018890f0976208c7f0810b0f4a044c01e868e80ff0284271809f1229010e05084e3013e245448980a1008602a2027c07f0142138c04f80a90f66245443789130b3a013a03fc0a100fe21bc4548cdb0142138c04f89150f6616dc20d882280ff0284051807f0c11028e00280a9011e21bc5d880a280ff0284271809f0152020415a891510de23ac5d8848f1eaa01fc48740ab860a0282054c6530141020605080b1013e245405583050606336c48b80a90102244a058c0ab0142060c0c688a9104630bc475830519b6245c6838f01122902ae0558005033602be03280a08157028466d886f01562454050867d19e223ac68386528157415405040a98cfa02a40c1818d115234fc41140a99222029c21d8eff121d029e66d80a1800a23e204fc0a11222027c48b831d0db60c0425e8053014710ec48740a1a0aa21ba04fc7f3122102761938af0813300140fd4097800a066a046c733011a251c4a087c91f9a3074272894d127212fc0928922811b25042078923183a1394201893909761e5c4974083800a20bc4d28811087605aa03fc41b0e123fd44114069882e10543be86c91059018e181808080bb1194024405b82461e6a02ac005120d01460028902809f0c0404d4049813606d402583070091012e002833a8093087c452404386060c04040809a8083001447d403d8186189c2d7802718fe399201bc127020e0552018c40f082a242a017c2d5122624b41fe893e805700140b5401d9ce21e14090400b8cfe06b4005801d034e06d43e48a210c46352c14a40298ba2174c2fb4019800a07b200ac321023d0016121800506b2005400c82390e621e8410340258b0607c46c38270802b00640028029047100160028019047213cc11c87a10056001600c823901a200c40128005154213b401b802f0af6005404e8591052e3f4478e403781a2006401d823880630094068801903e2004c1eb8239000a2a8470f8e011f3a1e8c745402f80320542015c23900320af200fc17b1c8200bc32e81048033009400f801906ae00ac26d8245007a08e43b38271099213a4150845702de010a015c02500320d5c015801f048a08e42dd81db03b20b9400084db099202d400281b902ca06ec3df8aa10aaa0102015c01906ae16ec17281d90062079c015403180320d5c0688512803f025c00cc239004a0cdc26d8005037606e400081db03b209140e780190ec633bc12480b5099239d41f883ab1091006600f802506b6062411c801901aa3d7c01880d102c900c62648c45076e11f460f4019803e08e40b2802500320d6c0c4823901a2012402e8031006e2be406b85a88063009402e835b0312006400281a70062198c027804b15f1013e0128019197d012e79f85be8093069c0ce85db0d7636e41b1401f804a0d6c0c4801909b6069c11c826704e21324150804308be3114013801e8087009400c800901ae1a242be805d0b5226fc57f404183ae073c11c802b03ce07f40ab86fd031e020c55c8acf15320344025813b014500de19983310b7100be0ff8bd4804b08e40f48041005e073c5d480250472059401e803715de08b40af83570b6501060178243019a0ae4113823903ce000405a81b9037609140ec802b01ae08fc591402f804a084c11c402581a2009406b8943048620c4202802f076e24c2017c41b080a105c4a48931122e17bc74b4025866e034411c8041039e07640ed802f0f0a08740f48024808308e4068803b8e62004a017c23909a21ed4017403189a2117c018861d0d2d00c622f83631b0d00be00981d9039e076c017835700762f0c19b834f04c22ef45e68ba914f214d414e804b0062068201dc1e9047100c637982c90e0609f4165828d0cba2f52017c0130472073c0dc8b3b169607f41118aa9006e2ba2009c01305c20042009c0111a0a0044009800f0062089c268802f01de1e8c1ac8f51137a1a4433287ac805f03bc008800f0062004c1668255007600bc11386650c7d00ee19f8185026a0d04058402f8026095400782cd002200c401783d50b56089c26884af096e1a446f6866d052e17fc01d80411d16347402184570ece065419f817c8087192c07080eb03960e42020c657028e05342a18357056100be1e784d1153e02ec7008189188a1e8c0b083c31d161a4402082cd052d00a61ac82e0801f004c0078623005e166c02483d50fba) (q (ReplayFast.packedGroup 6 0x13b403584c71cea128c1c584851d2e17c41d3405b9fae016c06c844b01160384705801500c222e403980888117016c03584ed09460fb4229808b0481016e276827100d6132c02d406b847a091c01f81db00d613b40ee80ad0be902be1b9839b0742080454140ad909a0592002c005017102ae0028178811f001404740a9800a1cb2053c0050b09028e0028198814300140cb409f800a2402046c0051041022600288a6810f00141a5406b800a00fc11e84e708a60fb403181f8807f17cc0028fd709da00fc7af803d1c023ef42f783f100d6021c48481c480d713bc6ae8453078d00fe01f806b0479016e002805a80d707642f783f1155a341202cc57b0b221e3c00380170c4d00fe01f80df01d613bc0818d5c807f016410d4035800a0862008c7b9002208343084003800600d401f808900d500d60468003095612c42538034811b1694042c00503f101ae1238f2a8007001400185a503f1017e6bb8c92806b02d40b24003800a000c3088cf303f1007e15e83d10796045436f4003848e021425484af07aa0f4c276808d0f0a017c10881d703b6073c0ec801f000618a40f58e92800714c43c2803f00d619c462e80350da204443b3800280d715a417484c4803f001400a801f0eba2d3413b4003800a066c0018b6304622ce202fc08d0422023479383d503ae076c02f801f0029017e04681db03ae3c9c3c2808507aa13b41b286050eba17ec142843310863a4c6df848d0bea073c0eb896d000a0d240eb8e4100be057c0d1827906a209fc035813b194e2642046c3d5007e318c279408587aa021410984210e361b42042c3cd07a6089c25c4071800a04c40cd8119152d01be0db82cf052d018e25184b30d310056031806f125e01c404280151fae0dfc4a740818caa04d46ee40158102018c4a3808510f201c4037892f089622d4192808d090a027c73680150e21027e6fa8c4d0e52038405b80e50b7a39a47b18f5f0b0e1b8c2a4874c811b251c01e808d0816248a046c06f125e01c41db8f4f188a114c07483ec810b01c4819807100de24bc031882f01023f5c276894f124605d4206803c8103251c417808100e302840028071128e2504037892f061e02144a78ce90eee346c2078415183a248c01e89390b623162042c005128201c44a3830f0cfe0212014c67f0e5200a439d4085881e1ee44914071800a0c3c11e4043808637f41de8f0d06f501be1f2808500de2504201894700e2018c037894107ee248c6df849480df02141f2806f00e333844a78159093601c2037c08d0b7a018c0428325017e01bc4a384ed12460ed41fd83f5105e00f4819848510f23d8c371871d00fa0fa41c38956811b02344a3806f87f20ffc037408d89da248c046809387ea00f2046c4ed12461c4425286b11b26024a042c3e5116a021467080430b86251c2de87c9013e25342f6856b0be902160428941011a100c4a3408d810a250404680a307ee248a051cdbf0143253404fc30500c5023603188b5010a027c4a0894f064e0fdc49180a1011a4132050c7c9098212f44a68125127102363bb8d1b19ea25041fb8923080a20bc04682b709c902364a084e10f9201d449c8469011901d60238074813f25041fe803c810b018c45a8085013e002c4a78e0119c611e204fc4ed124639b40c3809387f620ba042c947010a061c1fc83ff124637d401e4085928e101c4174071817e05643dd89dd092e1b8c22380ac802b3144700801501ca383a00ac485071601c41d48045007e0dc41bb8f650946132c74b87df00290206209841900df248c6f7803c80cf010c38884a51951018e002890480c30014030405b836e0cea021c005007a002c021890300b60ffc47e405b800a002c0218903001e00f422584191041012620c89488017002c182803d001e01244a48ccb0896097a024c00b060a003c01e84ed1fae24941fa8930801f003c021c00b000a07e411e400f800a002c01e800f060a018c0b4400f800a00f40058169082a0142005c00500ce19fc01e8ca90016095c2678d4b001e023c4ad8301000a23a40288905049e152c5f3400b80ce0124345805b0086002c00282f080b7019c024803d00b601bc2a5893f00fe1024490407f8cfe361c18185b080df196c007803d06061f2c7c88c0700de247c20a892080df0d9c204893480b7019c32d800f0cfe137c01e80510a96016c6c385b1012607a45e6405b807a3e440208c0706ce23fa007c67f1dee15ba005c0050cfe1a2c02189051d02019c007805b0016032408f867f1d0217442e984291c12191c3e782ea801f001433f84df0f9601bc049800e80b7013c01e83f5008101266de804900ce00f400281fb0f96001447d840b1205012670080051bc2019c01c80491b1e132c21a807f02d6107c8018e630cfe019c01c8049099610d46c78de109be00f423b8ea70c0a02042a5830b10ee190c7d181230eb21d8439386d9125a016c2258172810329245f98e9505022f3417d8be680ff00f449b88ed0e4621cc5258a470fa610641c48829089624a2033c67f007a019c6de877f060600140368dbf081a23ea033c067007a10240338dbf00820c0c12086b880cf00140f78900809f001447e4049860a010e01e8043009225344a08de11b1e23cc43c804f105e061c7a7844b12460fd4497404fa006181402d86d506062c9c62a87cb0c5e) (ReplayFast.packedGroup 6 0x9420c8e6d007900960258025116e05fc0c1800d128635f402e8951005a23d44b4804b004a22dc0c1894300aa01744a8802d11ea05fc0068dc3002a10144988c1d0822105c49d8925050600f2016c04b006e00340c68943005a00f402a84150dba252201bc047126200dc2028942806f011c49880370c9a012c16f840716622522023c02d008e00b4032803c806f00b401e804b006e003402488b70306019620b8942809300dc006805d12a2005432080491cce24c2024c03702c6028c006802d008f00f401f8048806f005402e895100aa012c096818d02fe250c45b849106520d4c1618079011e09445d8893a805b012c096805d12a201543e6848d00ca22dc194802d002a1904023800d031a01ec4a1849106a60acc161808f021a00dc128893b183a2cf439985bd19ea212c3f78930808f015402e806512a203640518175129237bc2098924805b015402e895100ca012c246812d0c9a00b400680a302ea2524203893107160222016c64d009604b43e6818d128600b449d8047191224941fb8930805b019c047804b031a250c03d8065116e01744a88055167a00b42e083651fbe2522033c04b031a250c03d82df00ca22dc246805d12a201543e681cd021a00dc49d8b3d0b7a1714425893080cb012c0c1894302fe00342028931111635f202ec04b004a22dc02e88f500aa002c0f7848d0caa04b426f8aa30f1232a40b684a5095e020475c402580aa01940b1804b001a028c24480251292104c6228924804b012c01f84ed12620094492405d8096015402e8943031a060c01c800d116e3d7400a405d89c6137c02580550f9a019c06c80a3001601bc4a4805d002a36ac3868d1b183a104449d8075124901be20d806780aa012c3e6800d02fe22dc6d0801500ba2524201893100a7105470d803c8097015402580531286028404b8067001602dc2078925080634f4498406790f6015447a82d912a1014e02588f510f6019c02588f500720054321887b08f6014c02a831f02460aec5a28dab12aa31b4126870b011e181436b8f9f0fe1019e02a89511972252401f84ed00e624c41fd892480a70c0c02a404b8096025c026c06500a9012e02a804b0072005443d82c70632013445b8b47059e3f1a025c053129221ec02a87cd12a201346a988b7002a012c0c38135090e19340068381080e24c420c803d0ada37746448eeb1ebe109c62680770d39014e02a803f09da24c4492805312a205d4049405380ce22dc026c163014221ec02a8d150dce1de45f182c7002a00e46338eb50011009681983fb0019001611e800500de188c04d8621048e15a40128165057a160c0ec81d70eba33cc0d7804c804b1ea401284f2800b001403785a50b2e087c311809b036a188412380cb009b0c340558070800b01bc31181b50b2e154430f86190c2a18042d2821f013618846398247042a0034065804d19f634c401e874f000a395c20b862500a50136123800d03a2077c026830d000901be34a821f0b4a091c1388247001a1a542d285a1043e085477683090be63c7c0ef8d051a2e06d404d902300b20c34054406181620184149406d80da0e841cd8a6d040a2a0a036c069040a2e545ce8a6f01ba2baa034ca87073a301202fc3a107362a0c0ff8a7280a73b2c53d404d8aae017a021c3cd0ffd00d622c842509aa0eba015c3db123e0fe4495402989a21d0c34d402180c222aa007c02103723d42006c08d006a20cc18e800f00da02e418283011062014c0218d07002a1904006881902e220441638028801b00d4419800f0602014c18288310086341c00a8f2f0eee1b943b88705060619f418e806d0172056c68a881108760b44414841f08da059c0db802b0cbe181403787bd049a0bfc0f3800d104a0fe4261840b104e127401e402b80563aa2021c0351066207c0218c2f1031010e007803502e22044419881f0576191418e806d005202e201ac77d001e01b405c830506060c0441887cb00a6400c73188250c5a18742ca848b055900ae2a4854b1aa200f2007c00f006900a60468d911065003e046802b0086003c4158029105220cc02685a31dfe02e2026c00f011a20ac0148829097a20cc39c80148087003c0468825105600a44148469097a20cc33e831d183a3c5436d8733103e005467a86a50086102401e404385a619340078cfb1d2100a60148227001e0234419831d105610ec267881108ea010c41284bf1e2a1b6c40f8015026a19345f583830fba0e8c33b4043811a0c0c3178227195e1cec01e84b710561df420a83fd017207d44134029801e0234419882b10323b245d884bf10522094041875b00d200f2007c04d011a003c05188190efa20ac014805d002a2ad46d08dbf0cfe207c7d388250b9e02fa014c82b001e028c40c80b90052105401e402980523c3c40f40299b42005418287d710623524414400f811a00d402180b910561df400784370e120c04029830300510136026808c80870234415877d006a36fc412830100a6010c05fc3f7104d02f6242803c81771c4401e40b9816220b205bc2470163019402840ad92920c14028407f80a20024182807f1291022e61f882c8113136c354405b81da050a01fc05b007e084c11e406b87d60fbc22980e909d1016e01f84ed00d6131c73a805b011200f40ec808b047a076c057408b80d6132c042820a8113))) (q (q (ReplayFast.packedGroup 5 0x3a4625802a8003001400d8001096a00647a78e0101de307c7a68045007500661238005007a02c420a8018801f1b44317878480030124023800f09ba1b2c34983b7084e0004325801f1e99003e12380050092166c023802f09b63b7c6228f4f02ee00d4700845308aa115c07883bb005600946f181d70eba213c00e82e7055e03f400780e900ad00ae1238005005e3b7c015404980361a5a01acc7d192900ae002803d048e02c41ff8933002a152c2c3801b17ae009405988ad0b8237142f54025828a004a002c01b0e22009403e8005006a004c0ed83ab00920f54015804b189900ae0128247000a00ac03f404b81d21a8a024c005006a004c012824700fa076c1d58785008e01fc00d80490dd637ac30883b90d3617dc1c68ca3005501260028025048e01fc00d80ef01c631a4626802a806b0014012807d044e011c00d874712a60dc4024844f08ba116c22c8717006a1be40ea857b09260ec2024c01b044e02d2023c1a70356004a015c01908060c0c0274025800a02642d280030ad604741ee83ab07761f6200fc691003d00166db8047004a09c4006801b0056001400a80490096247c3db84051236222c2b28871124e0b1c04e404b801a0fec208892b11160ef404b8f051e81011e6db8025001a011c024c0410822027a023c0251b6e00ac006804708221cf2023c005002a247c3db84051856246c493888b013a0b1c438402b801a04f448f87091241009600d8711048e02c400d802b004a03a4715823700c500961238025016200ac71584b5096612b41c584dd00fa386c079801501ea018474483a8804b091c058802b0192018470d80148037128c26884cb0036091c058802b005a38ac693838b01d2039c030903b0029006e26784d1003639d4265800d006e009401e4037882e103448f4031848e0854058802b1d2e00b200dc4cb09a2128c01b8031003603bc6828aad048e02c40158e2b0059006e138801a806f132c26884a3006200dc12380b1005600b474b8e2b042a1f1c07386bd075500de00682711a0a2ab406d4031899613442518091048e02c4015802d1d2e38ac7b280e3064100b601e80310816247a012c1db093d002e02a81ef001624c44a4804d080e0032005c02d001a011c012800b128500960128055089600e401b400b9292011c016800d00160edc20789248017015402488b71a4e002a024c055004a12640298014808f00b40068949004a01544a88327008e250c5ad840f124a0edc20a803d1a4e313445b80e71fc6126443d8087187a0052023c94900aa00b40068025089622dc7a78499124a005470d840b007900de45b8499002900b66be89431292) (ReplayFast.packedGroup 4 0x1cd439b8c550e563e8c4788fa7000a122c0d681a7100a0b3c6ca400589c602e406c8baa80071f2c000c001000e000c27680988007001c002803d000200342008419082e006c49f85a50006310c4954007800a00f4000800d006e001401e8001001a10042068419011600fc48d40018002001c123800f14721dbc3d78005007a02c420583ff005a246c8018cab00b1003e00980070002091c002803d003602c4007840b07fe00b428f852912363b7c00b844b002a03c40104017846a19e41ce8b9503ee2f12009c0070002001401e801b0a56003e123841d0af20854058803108160ffc035891a800f0004002803d000e004c3ab800e802700f40a1805b03020e741d0832f004600ca007c1db03b2017c2af8069073a07fc5e2400799de00041238005003a02c401e83ff0816001c00b80950266246a000c247000a00042498019002600a43b5800f003e2acc151807e803f091c01e80ef01da038c0528e6500da00bc2968042801f000424980130052001400d800f07ba38fc0cf401380320004002803d0026076400f80ef161200140078694803f004c01e801b015e1844007869a803300042498019003b006c3a186988033076c00940018b56011c12380050036000422f801901de038c6ae8027005d006600c80010cfe31147a78e0108a6)) (q (ReplayFast.packedGroup 3 0x247c05e80411c8e004a000c001000613240048419017500060008005000e0022000c0010109001e003841b013d001e009800189a2001c000806307bd002e00780048013003c00640018002085c008400389da000a002c23d0007002402880b9000a24fc182800b00062d4a002c051000a005443b8d8f002500560048039002a11ec0288005063202b46f090031c7a23c2002c051000a004e182800a801b047c0064011800e0042007c0010109001e00085b0800b014400080050d2a16c405c80091242400c09e400580121814180828f0c3a18b43118005127e02c426580a6800b19fc6a580010f9600540d2847309ca) (ReplayFast.packedGroup 0 0x90016000420c84130836))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24864 : (runProg 6 (evenMask 217) (s24864,get4 s24864 0) p24864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h40 h64 h78 h84 h87 h88 h93 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4624,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1105,(R Z6254 u16 16),Z1105,Z1105⟩,⟨(R u40 Z2056 40),(R (R Z7814 u64 64) u128 128),(R u40 Z2056 40),(R u40 Z2056 40)⟩,(R u113 Z2937 113)⟩,⟨⟨Z189,Z4957,Z189,Z189⟩,⟨Z1337,(R (R Z6862 u64 64) u128 128),Z1337,Z1337⟩,(R u107 Z2271 107),(R u109 Z3137 109)⟩,⟨⟨Z475,(R (R Z5152 u14 14) u78 78),Z475,Z475⟩,⟨(R u30 (R u29 Z1520 29) 30),(R (R Z7172 u64 64) u128 128),(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,(R u113 Z2512 113),Z3579⟩,⟨⟨Z809,Z5633,Z809,Z809⟩,⟨Z1780,Z7442,Z1780,Z1780⟩,(R u113 Z2720 113),Z4004⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4758 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1159 23),(R (R Z6448 u64 64) u128 128),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u109 (R u107 Z2129 107) 109),Z2984⟩,⟨⟨Z283,(R (R Z5058 u14 14) u78 78),Z283,Z283⟩,⟨Z1382,(R Z6922 u16 16),Z1382,Z1382⟩,(R u109 Z2314 109),(R Z3232 u64 64)⟩,⟨⟨(R u43 Z519 43),(R (R Z5168 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1578,Z7255,Z1578,Z1578⟩,(R u113 Z2550 113),Z3707⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5757,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u40 Z1856 40),Z7483,(R u40 Z1856 40),(R u40 Z1856 40)⟩,Z2771,(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1243 88),Z6638,(R u88 Z1243 88),(R u88 Z1243 88)⟩,(R u43 Z2213 43),(R u43 Z3005 43)⟩,⟨⟨Z328,(R (R Z5093 u14 14) u78 78),Z328,Z328⟩,⟨Z1425,Z6967,Z1425,Z1425⟩,(R u45 Z2332 45),Z3339⟩,⟨⟨Z589,(R (R Z5184 u14 14) u78 78),Z589,Z589⟩,⟨Z1605,(R Z7324 u16 16),Z1605,Z1605⟩,(R u113 Z2614 113),Z3799⟩,⟨⟨Z936,Z5954,Z936,Z936⟩,⟨Z1943,Z7608,Z1943,Z1943⟩,(R u23 Z2796 23),(R (R Z4170 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4899,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1307,Z6746,Z1307,Z1307⟩,(R u107 Z2238 107),(R Z3075 u64 64)⟩,⟨⟨Z381,(R (R Z5123 u14 14) u78 78),Z381,Z381⟩,⟨(R u84 Z1450 84),(R (R Z7036 u64 64) u128 128),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u109 (R u107 Z2421 107) 109),Z3463⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z5295,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7388 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2668,Z3863⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z6094,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1994,Z7707,Z1994,Z1994⟩,Z2840,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4692,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1115 30),(R Z6278 u16 16),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u40 Z2060 40),(R (R Z7829 u64 64) u128 128),(R u40 Z2060 40),(R u40 Z2060 40)⟩,Z2959⟩,⟨⟨(R u65 Z225 65),Z4988,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1348,(R (R Z6877 u64 64) u128 128),Z1348,Z1348⟩,(R u107 Z2275 107),(R Z3153 u93 93)⟩,⟨⟨Z489,(R (R Z5156 u14 14) u78 78),Z489,Z489⟩,⟨(R u30 (R u29 Z1526 29) 30),(R Z7184 u16 16),(R u30 (R u29 Z1526 29) 30),(R u30 (R u29 Z1526 29) 30)⟩,(R u113 Z2516 113),Z3614⟩,⟨⟨Z813,Z5637,Z813,Z813⟩,⟨(R u43 Z1789 43),Z7450,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2748,Z4048⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4762 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1163 23),(R (R Z6530 u64 64) u128 128),(R u23 Z1163 23),(R u23 Z1163 23)⟩,Z2155,Z2988⟩,⟨⟨Z292,(R (R Z5064 u14 14) u78 78),Z292,Z292⟩,⟨Z1407,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1407,Z1407⟩,(R u109 Z2320 109),Z3237⟩,⟨⟨(R u107 Z545 107),(R (R Z5172 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1582,Z7285,Z1582,Z1582⟩,(R u113 Z2554 113),Z3718⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5782,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1885 u104 104),(R (R Z7500 u64 64) u128 128),(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2776,(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,Z4869,Z88,Z88⟩,⟨(R u88 Z1247 88),(R (R Z6686 u64 64) u128 128),(R u88 Z1247 88),(R u88 Z1247 88)⟩,(R u43 Z2223 43),(R u107 Z3031 107)⟩,⟨⟨Z335,(R (R Z5097 u14 14) u78 78),Z335,Z335⟩,⟨(R Z1434 u20 20),(R (R Z6991 u64 64) u128 128),(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u109 Z2357 109),Z3359⟩,⟨⟨Z602,(R (R Z5188 u14 14) u78 78),Z602,Z602⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z7330 u16 16),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,Z2628,Z3823⟩,⟨⟨(R u84 Z972 84),Z5998,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1962,(R (R Z7617 u64 64) u128 128),Z1962,Z1962⟩,Z2816,(R (R Z4178 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4908 u14 14) u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u30 Z1312 30),(R Z6775 u16 16),(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u43 Z2243 43),Z3093⟩,⟨⟨(R u88 Z387 88),(R (R Z5128 u14 14) u78 78),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u84 Z1454 84),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u84 Z1454 84),(R u84 Z1454 84)⟩,(R Z2483 u104 104),Z3491⟩,⟨⟨(R Z749 u16 16),Z5441,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1754,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1754,Z1754⟩,(R u84 Z2672 84),Z3874⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),Z6116,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z2022,(R (R Z7729 u64 64) u128 128),Z2022,Z2022⟩,(R u40 Z2852 40),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4733 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,Z6318,Z1127,Z1127⟩,⟨(R u40 Z2064 40),(R (R Z7848 u64 64) u128 128),(R u40 Z2064 40),(R u40 Z2064 40)⟩,Z2971⟩,⟨⟨(R u65 Z232 65),Z5000,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1355 u94 94),Z6887,(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u45 Z2300 45),Z3189⟩,⟨⟨Z501,(R (R Z5160 u14 14) u78 78),Z501,Z501⟩,⟨(R u30 Z1534 30),Z7192,(R u30 Z1534 30),(R u30 Z1534 30)⟩,(R u49 Z2523 49),Z3620⟩,⟨⟨Z823,Z5666,Z823,Z823⟩,⟨(R u107 Z1827 107),Z7464,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2758,Z4076⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4766 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1167 23),Z6562,(R u23 Z1167 23),(R u23 Z1167 23)⟩,Z2178,Z2992⟩,⟨⟨(R Z297 u78 78),(R (R Z5068 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1411,Z6938,Z1411,Z1411⟩,(R u109 Z2324 109),(R Z3258 u128 128)⟩,⟨⟨(R u107 Z554 107),(R (R Z5176 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 (R u23 Z1586 23) 29),(R Z7294 u16 16),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,(R u113 Z2558 113),Z3756⟩,⟨⟨(R Z904 u20 20),Z5792,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1889 u104 104),Z7578,(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2780,(R (R Z4152 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1278,(R (R Z6700 u64 64) u128 128),Z1278,Z1278⟩,(R u107 Z2227 107),(R u107 Z3041 107)⟩,⟨⟨Z348,(R (R Z5101 u14 14) u78 78),Z348,Z348⟩,⟨Z1442,Z7012,Z1442,Z1442⟩,(R u109 Z2363 109),Z3418⟩,⟨⟨Z613,(R (R Z5192 u14 14) u78 78),Z613,Z613⟩,⟨(R u30 Z1626 30),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u30 Z1626 30),(R u30 Z1626 30)⟩,Z2659,Z3842⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z6032,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1986,(R (R Z7629 u64 64) u128 128),Z1986,Z1986⟩,Z2827,(R (R Z4188 u14 14) u78 78)⟩⟩,⟨⟨⟨Z180,(R (R Z4913 u14 14) u78 78),Z180,Z180⟩,⟨Z1317,Z6789,Z1317,Z1317⟩,(R u43 Z2247 43),Z3102⟩,⟨⟨(R u88 Z396 88),(R (R Z5134 u14 14) u78 78),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1458,Z7118,Z1458,Z1458⟩,(R u49 Z2491 49),Z3500⟩,⟨⟨Z756,Z5611,Z756,Z756⟩,⟨Z1770,Z7416,Z1770,Z1770⟩,(R u49 Z2682 49),Z3882⟩,⟨⟨(R Z1093 u93 93),(R Z6170 u16 16),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z2047 u104 104),Z7759,(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R u88 Z2873 88),Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4751 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1134 88),Z6392,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u40 Z2068 40),Z2976⟩,⟨⟨Z263,Z5026,Z263,Z263⟩,⟨Z1360,(R (R Z6916 u64 64) u128 128),Z1360,Z1360⟩,(R u45 Z2310 45),(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R Z508 u78 78),(R (R Z5164 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 (R u23 Z1574 23) 29),(R (R Z7226 u64 64) u128 128),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,(R u49 Z2528 49),Z3639⟩,⟨⟨(R Z827 u78 78),Z5695,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1837,(R (R Z7473 u64 64) u128 128),Z1837,Z1837⟩,Z2763,Z4108⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4835,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z6616,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,Z2203,Z2996⟩,⟨⟨(R u23 Z308 23),(R (R Z5072 u14 14) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1417,(R (R Z6958 u64 64) u128 128),Z1417,Z1417⟩,(R u109 Z2328 109),Z3263⟩,⟨⟨Z565,(R (R Z5180 u14 14) u78 78),Z565,Z565⟩,⟨(R u23 Z1590 23),(R Z7316 u16 16),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u113 Z2603 113),Z3762⟩,⟨⟨(R u84 Z923 84),Z5814,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u109 Z1924 109),Z7589,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2784,(R (R Z4160 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z4887,Z141,Z141⟩,⟨(R Z1302 u93 93),Z6724,(R Z1302 u93 93),(R Z1302 u93 93)⟩,(R u107 Z2232 107),Z3047⟩,⟨⟨Z353,(R (R Z5119 u14 14) u78 78),Z353,Z353⟩,⟨Z1446,(R (R Z7030 u64 64) u128 128),Z1446,Z1446⟩,(R u45 (R u43 Z2395 43) 45),Z3437⟩,⟨⟨Z617,Z5248,Z617,Z617⟩,⟨(R u88 Z1668 88),(R Z7370 u16 16),(R u88 Z1668 88),(R u88 Z1668 88)⟩,(R u84 Z2663 84),Z3858⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z6058,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R Z1990 u104 104),Z7694,(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R Z2836 u87 87),Z4248⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4918 u14 14) u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1321,(R (R Z6817 u64 64) u128 128),Z1321,Z1321⟩,(R u43 Z2251 43),(R u45 Z3108 45)⟩,⟨⟨(R u65 Z437 65),(R (R Z5148 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 (R u29 Z1468 29) 30),(R (R Z7151 u64 64) u128 128),(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,(R u113 Z2508 113),Z3553⟩,⟨⟨Z774,Z5622,Z774,Z774⟩,⟨Z1774,Z7434,Z1774,Z1774⟩,(R u113 Z2713 113),Z3886⟩,⟨⟨Z1101,Z6226,Z1101,Z1101⟩,⟨(R u40 Z2052 40),(R (R Z7768 u64 64) u128 128),(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R u113 Z2921 113),Z4588⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4636,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u30 Z1112 30),(R Z6262 u16 16),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u40 Z2057 40),(R (R Z7816 u64 64) u128 128),(R u40 Z2057 40),(R u40 Z2057 40)⟩,Z2942⟩,⟨⟨(R u1 Z200 1),Z4979,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,Z6865,Z1341,Z1341⟩,(R u107 Z2272 107),(R u109 Z3139 109)⟩,⟨⟨Z483,(R (R Z5153 u14 14) u78 78),Z483,Z483⟩,⟨(R u30 (R u29 Z1521 29) 30),(R Z7175 u16 16),(R u30 (R u29 Z1521 29) 30),(R u30 (R u29 Z1521 29) 30)⟩,(R u113 Z2513 113),Z3585⟩,⟨⟨Z810,Z5634,Z810,Z810⟩,⟨Z1781,(R (R Z7443 u64 64) u128 128),Z1781,Z1781⟩,(R u113 Z2725 113),Z4016⟩⟩,⟨⟨⟨Z35,(R (R Z4759 u14 14) u78 78),Z35,Z35⟩,⟨(R u23 Z1160 23),Z6506,(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u109 (R u107 Z2139 107) 109),Z2985⟩,⟨⟨Z285,(R (R Z5060 u14 14) u78 78),Z285,Z285⟩,⟨Z1383,(R Z6925 u16 16),Z1383,Z1383⟩,(R u109 Z2315 109),(R Z3234 u64 64)⟩,⟨⟨(R u43 Z522 43),(R (R Z5169 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1579,(R (R Z7256 u64 64) u128 128),Z1579,Z1579⟩,(R u113 Z2551 113),Z3708⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5763,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1866,(R (R Z7485 u64 64) u128 128),Z1866,Z1866⟩,Z2772,(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1244 84) 88),(R (R Z6650 u64 64) u128 128),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,(R u43 Z2214 43),(R u43 Z3009 43)⟩,⟨⟨Z330,(R (R Z5094 u14 14) u78 78),Z330,Z330⟩,⟨Z1426,(R (R Z6970 u64 64) u128 128),Z1426,Z1426⟩,(R u45 Z2334 45),Z3351⟩,⟨⟨(R Z590 u16 16),(R (R Z5185 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1608,(R Z7325 u16 16),Z1608,Z1608⟩,(R u113 Z2616 113),Z3800⟩,⟨⟨(R Z960 u20 20),Z5956,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u40 Z1955 40),(R (R Z7611 u64 64) u128 128),(R u40 Z1955 40),(R u40 Z1955 40)⟩,(R u23 Z2797 23),(R (R Z4172 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4901,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u30 Z1308 30),(R (R Z6763 u64 64) u128 128),(R u30 Z1308 30),(R u30 Z1308 30)⟩,(R u107 Z2239 107),Z3076⟩,⟨⟨(R u88 Z382 88),(R (R Z5124 u14 14) u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1451,Z7049,Z1451,Z1451⟩,Z2435,Z3464⟩,⟨⟨Z724,Z5296,Z724,Z724⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7392 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u84 Z2669 84),Z3864⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z6098 u64 64) u128 128),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R Z1995 u104 104),Z7708,(R Z1995 u104 104),(R Z1995 u104 104)⟩,Z2841,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1122 88),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u40 Z2061 40),(R (R Z7831 u64 64) u128 128),(R u40 Z2061 40),(R u40 Z2061 40)⟩,Z2962⟩,⟨⟨(R u65 Z226 65),Z4989,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1349,(R (R Z6880 u64 64) u128 128),Z1349,Z1349⟩,(R u107 Z2276 107),Z3158⟩,⟨⟨Z495,(R (R Z5157 u14 14) u78 78),Z495,Z495⟩,⟨(R u30 (R u29 Z1528 29) 30),(R Z7185 u16 16),(R u30 (R u29 Z1528 29) 30),(R u30 (R u29 Z1528 29) 30)⟩,(R u113 Z2517 113),Z3616⟩,⟨⟨Z820,Z5649,Z820,Z820⟩,⟨(R u107 Z1815 107),Z7451,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2749,(R (R Z4052 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4763 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1164 23),Z6542,(R u23 Z1164 23),(R u23 Z1164 23)⟩,Z2175,Z2989⟩,⟨⟨(R Z294 u78 78),(R (R Z5065 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1408,Z6933,Z1408,Z1408⟩,(R u109 Z2321 109),Z3250⟩,⟨⟨(R u107 Z547 107),(R (R Z5173 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R (R Z7286 u64 64) u128 128),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,(R u113 Z2555 113),Z3719⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5787,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1886 u104 104),Z7512,(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z2777,(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4871,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R Z1251 u87 87) 88),(R (R Z6687 u64 64) u128 128),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,(R u43 Z2224 43),(R u107 Z3033 107)⟩,⟨⟨Z341,(R (R Z5098 u14 14) u78 78),Z341,Z341⟩,⟨(R Z1435 u20 20),Z6996,(R Z1435 u20 20),(R Z1435 u20 20)⟩,(R u109 Z2358 109),Z3375⟩,⟨⟨Z603,(R (R Z5189 u14 14) u78 78),Z603,Z603⟩,⟨(R Z1621 u93 93),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z1621 u93 93),(R Z1621 u93 93)⟩,Z2645,Z3826⟩,⟨⟨Z982,Z6002,Z982,Z982⟩,⟨Z1975,Z7623,Z1975,Z1975⟩,Z2818,(R (R Z4180 u14 14) u78 78)⟩⟩,⟨⟨⟨Z176,(R (R Z4909 u14 14) u78 78),Z176,Z176⟩,⟨(R u30 Z1313 30),Z6780,(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u43 Z2244 43),(R Z3099 u128 128)⟩,⟨⟨Z390,(R (R Z5129 u14 14) u78 78),Z390,Z390⟩,⟨Z1455,Z7077,Z1455,Z1455⟩,(R Z2484 u128 128),Z3495⟩,⟨⟨Z750,Z5593,Z750,Z750⟩,⟨Z1755,(R (R Z7410 u64 64) u128 128),Z1755,Z1755⟩,(R u84 Z2673 84),Z3875⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z6120,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z2043 u104 104),(R (R Z7747 u64 64) u128 128),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R (R Z2862 u24 24) u64 64),Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4738,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1128,Z6340,Z1128,Z1128⟩,⟨(R u40 Z2065 40),(R (R Z7850 u64 64) u128 128),(R u40 Z2065 40),(R u40 Z2065 40)⟩,Z2972⟩,⟨⟨(R u65 Z237 65),Z5001,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1356 u94 94),Z6888,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u45 Z2301 45),(R Z3205 u128 128)⟩,⟨⟨Z505,(R (R Z5161 u14 14) u78 78),Z505,Z505⟩,⟨(R u30 Z1537 30),Z7200,(R u30 Z1537 30),(R u30 Z1537 30)⟩,(R u49 Z2524 49),Z3632⟩,⟨⟨(R Z824 u78 78),Z5671,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u107 Z1828 107),(R (R Z7467 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2759,Z4084⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4767 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1168 23),(R (R Z6566 u64 64) u128 128),(R u23 Z1168 23),(R u23 Z1168 23)⟩,Z2195,Z2993⟩,⟨⟨(R Z298 u78 78),(R (R Z5069 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1413,Z6941,Z1413,Z1413⟩,(R u109 Z2325 109),(R Z3260 u128 128)⟩,⟨⟨(R u107 Z556 107),(R (R Z5177 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R Z7303 u16 16),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,Z2574,Z3758⟩,⟨⟨(R Z906 u20 20),Z5798,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1890,Z7583,Z1890,Z1890⟩,Z2781,(R (R Z4154 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4879,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1283,(R (R Z6708 u64 64) u128 128),Z1283,Z1283⟩,(R u107 Z2228 107),(R u107 Z3042 107)⟩,⟨⟨(R Z349 u87 87),(R (R Z5115 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1443,(R (R Z7015 u64 64) u128 128),Z1443,Z1443⟩,(R u45 (R u43 Z2383 43) 45),Z3432⟩,⟨⟨Z614,Z5213,Z614,Z614⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z7354 u16 16),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,Z2660,Z3843⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z6034,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1987,(R (R Z7631 u64 64) u128 128),Z1987,Z1987⟩,Z2830,Z4204⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4915 u14 14) u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u30 Z1318 30),Z6811,(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u43 Z2248 43),(R Z3103 u128 128)⟩,⟨⟨(R Z401 u104 104),(R (R Z5135 u14 14) u78 78),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u84 Z1459 84),Z7133,(R u84 Z1459 84),(R u84 Z1459 84)⟩,(R u49 Z2496 49),Z3503⟩,⟨⟨Z758,Z5615,Z758,Z758⟩,⟨Z1771,Z7418,Z1771,Z1771⟩,(R u49 Z2688 49),Z3883⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z6194,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2048,(R (R Z7762 u64 64) u128 128),Z2048,Z2048⟩,(R u88 Z2879 88),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4753 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1137 88),(R (R Z6398 u64 64) u128 128),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u40 Z2069 40),Z2978⟩,⟨⟨Z270,Z5042,Z270,Z270⟩,⟨Z1362,(R Z6917 u16 16),Z1362,Z1362⟩,(R u45 Z2311 45),(R Z3209 u94 94)⟩,⟨⟨(R Z510 u78 78),(R (R Z5165 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1575 29),Z7238,(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R u49 Z2529 49),Z3641⟩,⟨⟨(R Z829 u78 78),Z5697,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u40 Z1849 40),Z7479,(R u40 Z1849 40),(R u40 Z1849 40)⟩,Z2768,Z4116⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4836,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1239 84) 88),Z6618,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,Z2204,Z2997⟩,⟨⟨Z309,(R (R Z5089 u14 14) u78 78),Z309,Z309⟩,⟨Z1419,Z6960,Z1419,Z1419⟩,Z2329,Z3317⟩,⟨⟨Z579,(R (R Z5181 u14 14) u78 78),Z579,Z579⟩,⟨Z1591,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1591,Z1591⟩,(R u113 Z2604 113),Z3763⟩,⟨⟨(R u84 Z924 84),Z5819,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u109 Z1925 109),Z7593,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2786,(R (R Z4164 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,Z4891,Z159,Z159⟩,⟨Z1304,(R (R Z6730 u64 64) u128 128),Z1304,Z1304⟩,(R u107 Z2233 107),Z3052⟩,⟨⟨(R u40 Z357 40),(R (R Z5120 u14 14) u78 78),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u84 Z1447 84),Z7031,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 (R u107 Z2409 107) 109),Z3439⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5253,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1674 u94 94) u128 128),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,(R u84 Z2664 84),Z3859⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z6062,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R Z1991 u104 104),Z7695,(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R Z2837 u87 87),Z4252⟩⟩,⟨⟨⟨Z185,(R (R Z4919 u14 14) u78 78),Z185,Z185⟩,⟨(R u30 Z1324 30),(R (R Z6847 u64 64) u128 128),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u43 Z2252 43),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u65 Z440 65),(R (R Z5149 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 (R u29 Z1471 29) 30),(R (R Z7166 u64 64) u128 128),(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,(R u113 Z2509 113),Z3572⟩,⟨⟨Z775,Z5623,Z775,Z775⟩,⟨Z1775,Z7436,Z1775,Z1775⟩,(R u113 Z2714 113),Z3976⟩,⟨⟨Z1102,(R (R Z6230 u64 64) u128 128),Z1102,Z1102⟩,⟨(R u40 Z2053 40),Z7798,(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R u113 Z2924 113),Z4592⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4678,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u30 Z1113 30),(R Z6266 u16 16),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u40 Z2058 40),Z7823,(R u40 Z2058 40),(R u40 Z2058 40)⟩,Z2946⟩,⟨⟨(R u1 Z206 1),Z4985,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1342,(R (R Z6868 u64 64) u128 128),Z1342,Z1342⟩,(R u107 Z2273 107),(R u109 Z3143 109)⟩,⟨⟨(R Z484 u14 14),(R (R Z5154 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u30 (R u29 Z1523 29) 30),(R Z7181 u16 16),(R u30 (R u29 Z1523 29) 30),(R u30 (R u29 Z1523 29) 30)⟩,(R u113 Z2514 113),Z3591⟩,⟨⟨Z811,Z5635,Z811,Z811⟩,⟨Z1782,Z7445,Z1782,Z1782⟩,(R u113 Z2726 113),Z4020⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4760 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1161 23),Z6518,(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u109 (R u107 Z2140 107) 109),Z2986⟩,⟨⟨Z286,(R (R Z5061 u14 14) u78 78),Z286,Z286⟩,⟨Z1391,(R Z6927 u16 16),Z1391,Z1391⟩,(R u109 Z2316 109),(R Z3235 u64 64)⟩,⟨⟨(R u43 Z531 43),(R (R Z5170 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u23 Z1580 23),(R (R Z7271 u64 64) u128 128),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2552 113),Z3715⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5777,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,(R (R Z7487 u64 64) u128 128),Z1879,Z1879⟩,Z2774,(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z6674,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,(R u43 Z2221 43),(R u43 Z3018 43)⟩,⟨⟨Z331,(R (R Z5095 u14 14) u78 78),Z331,Z331⟩,⟨Z1429,Z6984,Z1429,Z1429⟩,(R u45 Z2335 45),Z3352⟩,⟨⟨(R Z591 u16 16),(R (R Z5186 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1617,(R Z7327 u16 16),Z1617,Z1617⟩,(R u113 Z2617 113),Z3813⟩,⟨⟨(R u84 Z970 84),(R Z5966 u16 16),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u40 Z1956 40),Z7613,(R u40 Z1956 40),(R u40 Z1956 40)⟩,(R u23 Z2807 23),(R (R Z4174 u14 14) u78 78)⟩⟩,⟨⟨⟨Z172,(R (R Z4904 u14 14) u78 78),Z172,Z172⟩,⟨Z1309,(R Z6766 u16 16),Z1309,Z1309⟩,(R u107 Z2240 107),(R Z3077 u64 64)⟩,⟨⟨Z384,(R (R Z5125 u14 14) u78 78),Z384,Z384⟩,⟨Z1452,(R (R Z7052 u64 64) u128 128),Z1452,Z1452⟩,(R (R Z2458 u16 16) u64 64),Z3465⟩,⟨⟨(R Z747 u16 16),Z5312,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1731,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1731,Z1731⟩,(R u84 Z2670 84),Z3866⟩,⟨⟨(R u84 Z1039 84),(R Z6106 u16 16),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1996,(R (R Z7711 u64 64) u128 128),Z1996,Z1996⟩,(R u40 Z2843 40),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1124 88),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u40 Z2062 40),(R (R Z7845 u64 64) u128 128),(R u40 Z2062 40),(R u40 Z2062 40)⟩,Z2965⟩,⟨⟨(R u65 Z227 65),Z4990,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1353,(R (R Z6883 u64 64) u128 128),Z1353,Z1353⟩,(R u107 Z2277 107),(R u30 Z3176 30)⟩,⟨⟨Z499,(R (R Z5158 u14 14) u78 78),Z499,Z499⟩,⟨(R u30 Z1530 30),(R Z7186 u16 16),(R u30 Z1530 30),(R u30 Z1530 30)⟩,(R u113 Z2519 113),Z3618⟩,⟨⟨Z821,Z5650,Z821,Z821⟩,⟨(R u107 Z1818 107),(R (R Z7452 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2750,Z4062⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4764 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1165 23),Z6550,(R u23 Z1165 23),(R u23 Z1165 23)⟩,Z2176,Z2990⟩,⟨⟨(R Z295 u78 78),(R (R Z5066 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1409,Z6935,Z1409,Z1409⟩,(R u109 Z2322 109),Z3252⟩,⟨⟨(R u107 Z548 107),(R (R Z5174 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 Z1584 29),(R (R Z7289 u64 64) u128 128),(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R u113 Z2556 113),Z3722⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5789,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1887,(R (R Z7560 u64 64) u128 128),Z1887,Z1887⟩,Z2778,(R (R Z4144 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4872,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,Z6694,Z1254,Z1254⟩,(R u43 Z2225 43),(R u107 Z3035 107)⟩,⟨⟨Z344,(R (R Z5099 u14 14) u78 78),Z344,Z344⟩,⟨Z1440,Z6997,Z1440,Z1440⟩,(R u109 Z2360 109),Z3380⟩,⟨⟨Z604,(R (R Z5190 u14 14) u78 78),Z604,Z604⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z7345 u16 16),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,(R Z2651 u20 20),Z3829⟩,⟨⟨(R Z988 u87 87),Z6014,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1976,(R (R Z7626 u64 64) u128 128),Z1976,Z1976⟩,Z2819,(R (R Z4182 u14 14) u78 78)⟩⟩,⟨⟨⟨Z178,(R (R Z4911 u14 14) u78 78),Z178,Z178⟩,⟨(R u30 Z1314 30),Z6786,(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u43 Z2245 43),(R Z3100 u128 128)⟩,⟨⟨(R u88 Z391 88),(R (R Z5132 u14 14) u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u84 Z1456 84),Z7078,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R (R Z2485 u104 104) u128 128),Z3496⟩,⟨⟨Z752,Z5597,Z752,Z752⟩,⟨Z1768,Z7412,Z1768,Z1768⟩,(R u84 Z2674 84),Z3880⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z6160,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R Z2044 u104 104),Z7749,(R Z2044 u104 104),(R Z2044 u104 104)⟩,Z2867,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1131,(R (R Z6346 u64 64) u128 128),Z1131,Z1131⟩,⟨(R u40 Z2066 40),(R (R Z7851 u64 64) u128 128),(R u40 Z2066 40),(R u40 Z2066 40)⟩,Z2973⟩,⟨⟨(R u65 Z239 65),Z5020,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1358 u94 94),Z6897,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u45 Z2308 45),(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R Z506 u78 78),(R (R Z5162 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1572,(R (R Z7201 u64 64) u128 128),Z1572,Z1572⟩,(R u49 Z2525 49),Z3633⟩,⟨⟨(R Z825 u78 78),Z5678,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u107 Z1830 107),Z7469,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2760,Z4088⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4781,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u23 Z1172 23) u24 24),Z6610,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,Z2201,Z2994⟩,⟨⟨(R Z299 u78 78),(R (R Z5070 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1414,Z6942,Z1414,Z1414⟩,(R u109 Z2326 109),(R Z3261 u128 128)⟩,⟨⟨(R u107 Z557 107),(R (R Z5178 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1588 29),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u49 Z2579 49),Z3759⟩,⟨⟨Z908,Z5805,Z908,Z908⟩,⟨(R u45 Z1892 45),Z7584,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2782,(R (R Z4156 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1284,(R (R Z6710 u64 64) u128 128),Z1284,Z1284⟩,(R u107 Z2229 107),(R u107 Z3044 107)⟩,⟨⟨(R Z350 u87 87),(R (R Z5117 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u84 Z1444 84),(R (R Z7021 u64 64) u128 128),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u45 (R u43 Z2393 43) 45),Z3433⟩,⟨⟨Z615,Z5221,Z615,Z615⟩,⟨Z1657,(R Z7358 u16 16),Z1657,Z1657⟩,(R u84 Z2661 84),Z3848⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z6046,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1988,(R (R Z7632 u64 64) u128 128),Z1988,Z1988⟩,Z2834,Z4232⟩⟩,⟨⟨⟨Z182,(R (R Z4916 u14 14) u78 78),Z182,Z182⟩,⟨(R u30 Z1319 30),Z6813,(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u43 Z2249 43),(R Z3104 u128 128)⟩,⟨⟨(R u1 Z414 1),(R (R Z5136 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1462,Z7149,Z1462,Z1462⟩,(R u113 Z2506 113),Z3506⟩,⟨⟨Z772,Z5618,Z772,Z772⟩,⟨Z1772,Z7419,Z1772,Z1772⟩,(R u113 Z2708 113),Z3884⟩,⟨⟨Z1095,Z6206,Z1095,Z1095⟩,⟨(R u40 Z2050 40),(R (R Z7765 u64 64) u128 128),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R (R Z2887 u104 104) u128 128),Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4755 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1140,Z6440,Z1140,Z1140⟩,(R u40 Z2072 40),Z2979⟩,⟨⟨(R Z272 u14 14),Z5045,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1365,(R Z6918 u16 16),Z1365,Z1365⟩,(R u45 Z2312 45),(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R Z511 u78 78),(R (R Z5166 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u29 Z1576 29),Z7240,(R u29 Z1576 29),(R u29 Z1576 29)⟩,(R u49 Z2532 49),Z3684⟩,⟨⟨Z830,Z5753,Z830,Z830⟩,⟨(R u40 Z1850 40),Z7480,(R u40 Z1850 40),(R u40 Z1850 40)⟩,Z2769,Z4120⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4837,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z6626 u64 64) u128 128),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,Z2205,Z2998⟩,⟨⟨(R u23 Z310 23),(R (R Z5090 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1420,Z6963,Z1420,Z1420⟩,(R u45 Z2330 45),Z3326⟩,⟨⟨(R Z586 u16 16),(R (R Z5182 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u23 Z1592 23),(R Z7321 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2612 113),Z3764⟩,⟨⟨Z927,Z5828,Z927,Z927⟩,⟨(R u109 Z1930 109),(R (R Z7596 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2787,(R (R Z4166 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4892,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1305 u93 93),Z6731,(R Z1305 u93 93),(R Z1305 u93 93)⟩,(R u107 Z2234 107),Z3067⟩,⟨⟨(R u40 Z360 40),(R (R Z5121 u14 14) u78 78),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u84 Z1448 84),(R (R Z7033 u64 64) u128 128),(R u84 Z1448 84),(R u84 Z1448 84)⟩,(R u109 (R u107 Z2419 107) 109),Z3460⟩,⟨⟨(R u109 Z657 109),Z5257,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7379 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2665,Z3860⟩,⟨⟨(R u84 Z1031 84),Z6072,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1992 u104 104),(R (R Z7696 u64 64) u128 128),(R Z1992 u104 104),(R Z1992 u104 104)⟩,(R Z2838 u87 87),Z4322⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4920 u14 14) u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u30 Z1325 30),Z6856,(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u107 Z2269 107),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z455,(R (R Z5150 u14 14) u78 78),Z455,Z455⟩,⟨(R u29 Z1477 29),(R (R Z7169 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2510 113),Z3575⟩,⟨⟨Z776,Z5629,Z776,Z776⟩,⟨Z1778,Z7440,Z1778,Z1778⟩,(R u113 Z2718 113),(R (R Z3978 u14 14) u78 78)⟩,⟨⟨(R u30 Z1103 30),(R Z6234 u16 16),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u40 Z2054 40),(R (R Z7802 u64 64) u128 128),(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u113 Z2928 113),Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4680,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R Z6274 u16 16),Z1114,Z1114⟩,⟨(R u40 Z2059 40),(R (R Z7826 u64 64) u128 128),(R u40 Z2059 40),(R u40 Z2059 40)⟩,Z2958⟩,⟨⟨(R u65 Z221 65),Z4986,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,Z6874,Z1343,Z1343⟩,(R u107 Z2274 107),(R u109 Z3145 109)⟩,⟨⟨Z488,(R (R Z5155 u14 14) u78 78),Z488,Z488⟩,⟨(R u30 (R u29 Z1524 29) 30),(R Z7183 u16 16),(R u30 (R u29 Z1524 29) 30),(R u30 (R u29 Z1524 29) 30)⟩,(R u113 Z2515 113),Z3613⟩,⟨⟨Z812,Z5636,Z812,Z812⟩,⟨Z1784,Z7449,Z1784,Z1784⟩,Z2734,Z4032⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4761 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1162 23),Z6526,(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u109 (R u107 Z2141 107) 109),Z2987⟩,⟨⟨Z289,(R (R Z5063 u14 14) u78 78),Z289,Z289⟩,⟨Z1397,(R Z6928 u16 16),Z1397,Z1397⟩,(R u109 Z2317 109),(R Z3236 u64 64)⟩,⟨⟨(R u107 Z542 107),(R (R Z5171 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u23 Z1581 23),Z7276,(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2553 113),Z3716⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5779,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1884 u104 104),Z7493,(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2775,(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,Z4868,Z87,Z87⟩,⟨(R u88 (R u84 Z1246 84) 88),(R (R Z6685 u64 64) u128 128),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,(R u43 Z2222 43),(R u107 Z3028 107)⟩,⟨⟨Z333,(R (R Z5096 u14 14) u78 78),Z333,Z333⟩,⟨Z1432,Z6988,Z1432,Z1432⟩,(R u109 Z2356 109),Z3357⟩,⟨⟨Z592,(R (R Z5187 u14 14) u78 78),Z592,Z592⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z7328 u16 16),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,Z2626,Z3817⟩,⟨⟨(R u84 Z971 84),Z5990,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u40 Z1959 40),Z7614,(R u40 Z1959 40),(R u40 Z1959 40)⟩,Z2815,(R (R Z4176 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4906 u14 14) u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1310,(R Z6771 u16 16),Z1310,Z1310⟩,(R u107 Z2241 107),(R Z3078 u64 64)⟩,⟨⟨(R u88 Z385 88),(R (R Z5126 u14 14) u78 78),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u84 Z1453 84),(R Z7064 u16 16),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R (R Z2482 u104 104) u128 128),Z3467⟩,⟨⟨(R Z748 u16 16),Z5435,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1742,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1742,Z1742⟩,Z2671,Z3868⟩,⟨⟨Z1042,Z6112,Z1042,Z1042⟩,⟨(R u40 Z2006 40),(R (R Z7726 u64 64) u128 128),(R u40 Z2006 40),(R u40 Z2006 40)⟩,(R u40 Z2846 40),Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4732,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1125 88),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u40 Z2063 40),(R (R Z7847 u64 64) u128 128),(R u40 Z2063 40),(R u40 Z2063 40)⟩,Z2968⟩,⟨⟨(R u65 Z231 65),Z4997,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1354 u94 94),Z6886,(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u107 Z2278 107),(R Z3179 u64 64)⟩,⟨⟨Z500,(R (R Z5159 u14 14) u78 78),Z500,Z500⟩,⟨(R u30 Z1532 30),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u30 Z1532 30),(R u30 Z1532 30)⟩,(R u113 Z2521 113),Z3619⟩,⟨⟨Z822,Z5664,Z822,Z822⟩,⟨(R u107 Z1819 107),Z7463,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2754,Z4072⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4765 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1166 23),Z6554,(R u23 Z1166 23),(R u23 Z1166 23)⟩,Z2177,Z2991⟩,⟨⟨Z296,(R (R Z5067 u14 14) u78 78),Z296,Z296⟩,⟨Z1410,Z6936,Z1410,Z1410⟩,(R u109 Z2323 109),Z3255⟩,⟨⟨(R u107 Z551 107),(R (R Z5175 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1585 29),(R (R Z7291 u64 64) u128 128),(R u29 Z1585 29),(R u29 Z1585 29)⟩,(R u113 Z2557 113),Z3735⟩,⟨⟨Z883,Z5791,Z883,Z883⟩,⟨(R Z1888 u104 104),(R (R Z7563 u64 64) u128 128),(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2779,(R (R Z4150 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4876,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),(R (R Z6698 u64 64) u128 128),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u107 Z2226 107),(R u107 Z3037 107)⟩,⟨⟨(R Z347 u87 87),(R (R Z5100 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u84 Z1441 84),(R (R Z7000 u64 64) u128 128),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2361 109),Z3412⟩,⟨⟨Z612,(R (R Z5191 u14 14) u78 78),Z612,Z612⟩,⟨Z1625,(R Z7349 u16 16),Z1625,Z1625⟩,(R Z2652 u20 20),Z3830⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z6026 u64 64) u128 128),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1979,Z7628,Z1979,Z1979⟩,Z2821,(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4912 u14 14) u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1315,Z6788,Z1315,Z1315⟩,(R u43 Z2246 43),(R Z3101 u128 128)⟩,⟨⟨(R u88 Z393 88),(R (R Z5133 u14 14) u78 78),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u84 Z1457 84),(R (R Z7106 u64 64) u128 128),(R u84 Z1457 84),(R u84 Z1457 84)⟩,(R (R Z2486 u104 104) u128 128),Z3498⟩,⟨⟨Z753,Z5609,Z753,Z753⟩,⟨Z1769,Z7415,Z1769,Z1769⟩,Z2675,Z3881⟩,⟨⟨(R Z1091 u87 87),(R (R Z6168 u64 64) u128 128),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z2046 u104 104),(R (R Z7753 u64 64) u128 128),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R u88 Z2870 88),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4749,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1133 88),(R (R Z6348 u64 64) u128 128),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u40 Z2067 40),(R (R Z7852 u64 64) u128 128),(R u40 Z2067 40),(R u40 Z2067 40)⟩,Z2975⟩,⟨⟨Z244,Z5023,Z244,Z244⟩,⟨(R Z1359 u94 94),(R Z6901 u16 16),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u45 Z2309 45),(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R Z507 u78 78),(R (R Z5163 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1573 29),(R (R Z7214 u64 64) u128 128),(R u29 Z1573 29),(R u29 Z1573 29)⟩,(R u49 Z2527 49),Z3635⟩,⟨⟨(R Z826 u78 78),Z5685,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1833,Z7470,Z1833,Z1833⟩,Z2762,Z4100⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4782,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u23 Z1173 23) u24 24),Z6614,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,Z2202,Z2995⟩,⟨⟨Z300,(R (R Z5071 u14 14) u78 78),Z300,Z300⟩,⟨Z1416,(R (R Z6945 u64 64) u128 128),Z1416,Z1416⟩,(R u109 Z2327 109),(R Z3262 u128 128)⟩,⟨⟨(R u107 Z558 107),(R (R Z5179 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u23 Z1589 23),(R Z7307 u16 16),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2602 113),Z3760⟩,⟨⟨(R u84 Z920 84),Z5807,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u109 Z1918 109),(R (R Z7587 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2783,(R (R Z4158 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,Z4886,Z139,Z139⟩,⟨(R Z1301 u93 93),(R Z6715 u16 16),(R Z1301 u93 93),(R Z1301 u93 93)⟩,(R u107 Z2230 107),(R u107 Z3045 107)⟩,⟨⟨(R Z351 u87 87),(R (R Z5118 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1445,Z7027,Z1445,Z1445⟩,(R u45 (R u43 Z2394 43) 45),Z3434⟩,⟨⟨Z616,Z5235,Z616,Z616⟩,⟨(R u88 Z1659 88),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u88 Z1659 88),(R u88 Z1659 88)⟩,Z2662,Z3854⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z6048,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1989,Z7689,Z1989,Z1989⟩,(R Z2835 u87 87),Z4240⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4917 u14 14) u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u30 Z1320 30),Z6814,(R u30 Z1320 30),(R u30 Z1320 30)⟩,(R u43 Z2250 43),Z3105⟩,⟨⟨(R u65 Z434 65),(R (R Z5137 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 (R u29 Z1467 29) 30),Z7150,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,(R u113 Z2507 113),Z3540⟩,⟨⟨Z773,Z5620,Z773,Z773⟩,⟨Z1773,(R (R Z7422 u64 64) u128 128),Z1773,Z1773⟩,(R u113 Z2712 113),Z3885⟩,⟨⟨(R u30 Z1100 30),Z6218,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u40 Z2051 40),(R (R Z7767 u64 64) u128 128),(R u40 Z2051 40),(R u40 Z2051 40)⟩,(R u49 Z2902 49),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4756 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1146 u94 94),(R (R Z6446 u64 64) u128 128),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u45 (R u43 Z2103 43) 45),Z2983⟩,⟨⟨Z277,Z5054,Z277,Z277⟩,⟨Z1381,(R Z6919 u16 16),Z1381,Z1381⟩,(R u109 Z2313 109),Z3211⟩,⟨⟨Z512,(R (R Z5167 u14 14) u78 78),Z512,Z512⟩,⟨(R u23 Z1577 23),(R (R Z7247 u64 64) u128 128),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u113 Z2549 113),Z3691⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5756,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1853,(R (R Z7482 u64 64) u128 128),Z1853,Z1853⟩,Z2770,(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1241 88),(R (R Z6628 u64 64) u128 128),(R u88 Z1241 88),(R u88 Z1241 88)⟩,Z2206,Z2999⟩,⟨⟨(R u23 Z320 23),(R (R Z5092 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1423,Z6966,Z1423,Z1423⟩,(R u45 Z2331 45),Z3328⟩,⟨⟨(R Z588 u16 16),(R (R Z5183 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1604,(R Z7322 u16 16),Z1604,Z1604⟩,(R u113 Z2613 113),Z3794⟩,⟨⟨Z934,Z5852,Z934,Z934⟩,⟨(R u109 Z1931 109),Z7607,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2795,(R (R Z4168 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4894,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1306 u93 93),Z6741,(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u107 Z2237 107),(R Z3073 u64 64)⟩,⟨⟨Z380,(R (R Z5122 u14 14) u78 78),Z380,Z380⟩,⟨Z1449,(R (R Z7035 u64 64) u128 128),Z1449,Z1449⟩,(R u109 (R u107 Z2420 107) 109),Z3462⟩,⟨⟨(R u109 Z659 109),Z5276,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2666,Z3861⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z6074,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R Z1993 u104 104),Z7705,(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R Z2839 u87 87),Z4334⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4930,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u30 Z1326 30),Z6858,(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u107 Z2270 107),(R u109 Z3134 109)⟩,⟨⟨Z459,(R (R Z5151 u14 14) u78 78),Z459,Z459⟩,⟨(R u29 Z1492 29),(R (R Z7171 u64 64) u128 128),(R u29 Z1492 29),(R u29 Z1492 29)⟩,(R u113 Z2511 113),Z3578⟩,⟨⟨Z808,Z5630,Z808,Z808⟩,⟨Z1779,Z7441,Z1779,Z1779⟩,(R u113 Z2719 113),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨(R u30 Z1104 30),(R Z6238 u16 16),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u40 Z2055 40),(R (R Z7811 u64 64) u128 128),(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R u113 Z2934 113),Z4616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24864 ok24864)
