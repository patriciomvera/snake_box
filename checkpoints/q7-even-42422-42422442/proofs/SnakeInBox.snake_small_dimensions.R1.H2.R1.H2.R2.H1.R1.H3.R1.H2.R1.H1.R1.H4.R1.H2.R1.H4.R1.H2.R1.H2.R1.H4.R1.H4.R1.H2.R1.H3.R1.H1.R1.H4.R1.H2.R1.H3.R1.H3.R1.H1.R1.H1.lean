import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s26304 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309923) (lf 90117) (lf 90117)) (node (lf 31339370061833) (lf 954868684722700318) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595147913) (lf 7674674271766769500168) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 9002866882067200196644) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 92919001391241) (lf 105564056305694) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040583335) (lf 1080969475899916342) (lf 16040583335) (lf 16040583335)) (node (lf 132505178595533) (lf 97859890708492) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510795824) (lf 127550328635440) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 1080976073842098252) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 14160363532) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 9002947934765865107470) (lf 5973385289) (lf 5973385289)) (node (lf 2089211) (lf 140753461166140) (lf 2089211) (lf 2089211))) (node (node (lf 12953329823) (lf 954875280852942924) (lf 12953329823) (lf 12953329823)) (node (lf 140200551866527) (lf 140752455336016) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876163) (lf 129753110380592) (lf 1876163) (lf 1876163)) (lf 3424537))) (node (node (node (lf 1089541) (lf 3277175) (lf 1089541) (lf 1089541)) (node (lf 1044936279962468488) (lf 954868685393788968) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15772262603) (lf 8707800026287440527368) (lf 15772262603) (lf 15772262603)) (node (lf 13429734148749317144620) (lf 1044926379994775590) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11476885643) (lf 105564659540012) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 9371954898024021098554) (lf 3959873587) (lf 3959873587)) (node (lf 132505178546321) (lf 936849882931986444) (lf 132505178546321) (lf 132505178546321)) (node (lf 1153054011597586640) (lf 140751447654448) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 31337759285257) (lf 918817896531591192) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526455) (lf 122606552743972) (lf 12953526455) (lf 12953526455)) (node (lf 1007709) (lf 9002749779680795328532) (lf 1007709) (lf 1007709)) (node (lf 16779215084) (lf 1153055658985029712) (lf 16779215084) (lf 16779215084))) (node (node (lf 319523) (lf 7822131139562495524888) (lf 319523) (lf 319523)) (node (lf 565315) (lf 7674485120582419595272) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 17181179964) (lf 7315693637) (lf 7315693637)) (lf 3326247))) (node (node (node (lf 1105927) (lf 94568939913260) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 7822257251347178405932) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362968260804) (lf 1098959680723648524) (lf 114362968260804) (lf 114362968260804)) (node (lf 15906480301) (lf 1153049059096592422) (lf 15906480301) (lf 15906480301))) (node (node (lf 87420906365063) (lf 918841538581725238) (lf 87420906365063) (lf 87420906365063)) (node (lf 4094058517) (lf 1008922877649223764) (lf 4094058517) (lf 4094058517)) (node (lf 102762974726248130400632852) (lf 1098986069003108364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 9003074055346641010738) (lf 2023543) (lf 2023543))) (node (node (lf 7969822186296669536392) (lf 837764098355052588) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 94905178124557991190806554) (lf 122606955397162) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1663131) (lf 828743699323617300) (lf 1663131) (lf 1663131)) (lf 17249067201)) (node (node (lf 1026915284114751620) (lf 8264979098121896673304) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111478853765) (lf 7674584199774221926408) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 8560036937906308562980) (lf 7047274567) (lf 7047274567)) (lf 3391803))) (node (node (node (lf 40133852209159) (lf 878301993096364056) (lf 40133852209159) (lf 40133852209159)) (node (lf 33538124849165) (lf 8265060173910305767468) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297806) (lf 1062939679260966924) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718439) (lf 1044928579018129450) (lf 17114718439) (lf 17114718439))) (node (node (lf 114358941237384) (lf 1144021520219095098) (lf 114358941237384) (lf 114358941237384)) (node (lf 11363716797751540088852) (lf 8855446073854818779212) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 1777875) (lf 8781388847497343172622) (lf 1777875) (lf 1777875)) (node (lf 17248985321) (lf 140750239547452) (lf 17248985321) (lf 17248985321))) (node (node (lf 10738679956) (lf 954865385248292922) (lf 10738679956) (lf 10738679956)) (node (lf 69823216705567) (lf 127558314950704) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 855774099891798052) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935)) (node (node (lf 26940786663461) (lf 6862963501421172195358) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486430125394151096454) (lf 828737101985349640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807456308923179341512744) (lf 9002812838871671652388) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 101716168335525) (lf 7822338308443889827870) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906181) (lf 936823494652952584) (lf 128107668906181) (lf 128107668906181)) (node (lf 8255266859) (lf 8560226089090658467876) (lf 8255266859) (lf 8255266859))) (node (node (lf 6198790635083801870468) (lf 927848736225869854) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130854635782310) (lf 8855446061760190873654) (lf 130854635782310) (lf 130854635782310)) (node (lf 114912858284177) (lf 107756703318028) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107217) (lf 17180360752) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893331) (lf 1080977173353726030) (lf 10268893331) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 116011227922444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973286937) (lf 1153051256509267982) (lf 5973286937) (lf 5973286937)) (node (lf 17114816755) (lf 1153052359242137662) (lf 17114816755) (lf 17114816755))) (node (node (lf 123705863954585) (lf 1008919575893114958) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325151) (lf 765686706262343688) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 855781796473192498) (lf 1990891) (lf 1990891)) (lf 3440927))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380184383522) (lf 8855337967672552390696) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8634004080183119200394) (lf 1153049057083326472) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177963) (lf 7674674288259443916838) (lf 16175177963) (lf 16175177963))) (node (node (lf 1207006482449645572) (lf 918841537910636588) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 133602945163411) (lf 1008916280579457096) (lf 133602945163411) (lf 133602945163411)) (node (lf 8855446076609906966672) (lf 107756703416332) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16443662515) (lf 1071986461069115440) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560988168) (lf 1143997877900525592) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953526441) (lf 1004417077119418404) (lf 12953526441) (lf 12953526441)) (node (lf 679963) (lf 6789167512429386874900) (lf 679963) (lf 679963)) (node (lf 14093884496544902398014) (lf 1153052362329145452) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1368227) (lf 864783497632743448) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 720657313366704136) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1044949473497514064) (lf 15906709733) (lf 15906709733)) (lf 3309867))) (node (node (node (lf 4764852231) (lf 12886237328) (lf 4764852231) (lf 4764852231)) (node (lf 33538124898341) (lf 900825490133680172) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 10737811468) (lf 1695823) (lf 1695823)) (node (lf 62129856897103) (lf 882798990016774186) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 113810124972175) (lf 1080963977066709046) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852154901) (lf 1144037463540351072) (lf 7852154901) (lf 7852154901)) (node (lf 1098997070630109380) (lf 1098992666072973324) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2089207) (lf 1062950674377441336) (lf 2089207) (lf 2089207))) (node (node (lf 2080595987) (lf 927836090902626348) (lf 2080595987) (lf 2080595987)) (node (lf 102816351084699) (lf 122606955495466) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 855765297222090772) (lf 6510321741) (lf 6510321741)) (lf 2105569)) (node (node (lf 10847144904496058220550) (lf 927847086555775000) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7822338331541218279556) (lf 1153011673687425032) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 8707628904894762926116) (lf 16577798375) (lf 16577798375)) (lf 3195205))) (node (node (node (lf 9740205152082650513412) (lf 918841536568459288) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130303739125925) (lf 8265096202707324796972) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523156041) (lf 91263491948556) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 828760191729549360) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 112163273834572) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930775) (lf 950352988990685192) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777815) (lf 855761998687109134) (lf 1777815) (lf 1777815)) (node (lf 16443449529) (lf 1071964470836232252) (lf 16443449529) (lf 16443449529))) (node (node (lf 1302559) (lf 109964048859208) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 122609505796156) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345375905) (lf 1098968479770247204) (lf 141302345375905) (lf 141302345375905)) (lf 3227913)) (node (node (lf 31339370061863) (lf 7600833264370896437278) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729796874309) (lf 936823494652854280) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 7674674287159932289060) (lf 132506789404873) (lf 132506789404873)) (lf 3391835)))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 7822194198753371848744) (lf 128104447402121) (lf 128104447402121)) (node (lf 7969930299079227113608) (lf 1098953083654209544) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 1153035864822644772) (lf 15906726091) (lf 15906726091))) (node (node (lf 7379454317793767399558) (lf 774711505823563816) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 62125695672361) (lf 927847088837476410) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085556937) (lf 130849266073612) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419347177) (lf 1044942872669356080) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10671546515) (lf 1144037463741677664) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 17181597708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368537) (lf 87970862825492) (lf 14564368537) (lf 14564368537)) (node (lf 16846250171) (lf 1153052359644790852) (lf 16846250171) (lf 16846250171))) (node (node (lf 15100813465) (lf 1144030863249358932) (lf 15100813465) (lf 15100813465)) (node (lf 141300197744801) (lf 882780298318807048) (lf 141300197744801) (lf 141300197744801)) (node (lf 1597603) (lf 855785095008075832) (lf 1597603) (lf 1597603)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 9371954888128416448552) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 78068546912268) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175177957) (lf 1062940778772791334) (lf 16175177957) (lf 16175177957))) (node (node (lf 1207006484530044932) (lf 1008900885470511148) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1089971177395601554) (lf 954875284074168396) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1745107) (lf 130849266171916) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 8560118010396182773810) (lf 2007157) (lf 2007157))) (node (node (lf 88520954912905) (lf 105563720646686) (lf 88520954912905) (lf 88520954912905)) (node (lf 1531963) (lf 140751649669156) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 828743699055116308) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445881521099734106334)) (node (node (lf 3020234789) (lf 6862963498122637312024) (lf 3020234789) (lf 3020234789)) (node (lf 46734412128261) (lf 936836692550746120) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 1071986464424575084) (lf 16443613413) (lf 16443613413)) (lf 3244337))) (node (node (node (lf 13355786375) (lf 116559172468820) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723179) (lf 1008911881190768684) (lf 59927477723179) (lf 59927477723179)) (node (lf 100948774286038799349235726) (lf 747687700647411724) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735783) (lf 140748897255466) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13892706439) (lf 107215270133818) (lf 13892706439) (lf 13892706439)) (node (lf 3825508373) (lf 8855355999663247949896) (lf 3825508373) (lf 3825508373)) (node (lf 729159) (lf 140753326931980) (lf 729159) (lf 729159)) (node (lf 16577880247) (lf 1153025970560024632) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269899) (lf 1144008873016803372) (lf 1269899) (lf 1269899)) (node (lf 1126004372998013082) (lf 1071972721200316458) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1040479) (lf 8781587009179482718228) (lf 1040479) (lf 1040479)) (lf 17248952545)) (node (node (lf 15503532199) (lf 1144019868669952024) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 7010510420318724866056) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 936838887815643172) (lf 16577781927) (lf 16577781927)) (lf 3424585))) (node (node (node (lf 92919001325703) (lf 1080953530968047640) (lf 92919001325703) (lf 92919001325703)) (node (lf 15839109284) (lf 864793395250806838) (lf 15839109284) (lf 15839109284)) (node (lf 62127843434569) (lf 801734195516096524) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 140749434142768) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46730922074131) (lf 123158390112352) (lf 46730922074131) (lf 46730922074131)) (node (lf 93696104730989123407855654) (lf 950373879711924232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827015) (lf 140747018207246) (lf 1827015) (lf 1827015)) (node (lf 1153056760913527000) (lf 1071971067906097212) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 86441664369572064459407374) (lf 123158188392544) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200686117047) (lf 130856849883196) (lf 140200686117047) (lf 140200686117047)) (node (lf 1153045214564843680) (lf 936839992696242214) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3195149)) (node (node (lf 57728185999399) (lf 864791194616905758) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745161) (lf 1098953083654111240) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108608430249) (lf 1153022670682914852) (lf 128108608430249) (lf 128108608430249)) (lf 3440993)))) (node (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (node (lf 128105521160329) (lf 864793394311282728) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443753096) (lf 8707718961494147710984) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 91263492030502) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 837764099630121004) (lf 2885787659) (lf 2885787659)) (node (lf 167133284016172) (lf 1144019870951653434) (lf 167133284016172) (lf 167133284016172)) (node (lf 123709085556881) (lf 97860561813516) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153054011731837160) (lf 1044949469739221040) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12282159239) (lf 774702708455473176) (lf 12282159239) (lf 12282159239)) (node (lf 31339772715033) (lf 17181696160) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777865) (lf 738671705970737172) (lf 1777865) (lf 1777865)) (node (lf 17248985325) (lf 8781713142954398154832) (lf 17248985325) (lf 17248985325))) (node (node (lf 106113677861009) (lf 6346391613663047041048) (lf 106113677861009) (lf 106113677861009)) (node (lf 1153027620231119008) (lf 6051171642093026263048) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852597349) (lf 104464342564924) (lf 7852597349) (lf 7852597349)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 89620399390744) (lf 13221568645) (lf 13221568645)) (node (lf 12550758539) (lf 8264961094718503436332) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323595) (lf 81367081844748) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057627309) (lf 8707718977986822127654) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1216014781350232070) (lf 1144021519279570988) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 3825623077) (lf 954876383585796174) (lf 3825623077) (lf 3825623077)) (node (lf 1744981) (lf 1044939574134423564) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 855781789896507442) (lf 2007269) (lf 2007269))) (node (node (lf 101715631349897) (lf 774711504548495400) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638576115755) (lf 1004403883113906214) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728715) (lf 6789203541226405904404) (lf 1728715) (lf 1728715)) (lf 9408965512754617893054)) (node (node (lf 774711505958748292) (lf 9371720692151699734552) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 117111747322053) (lf 6567779555349635563528) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 6789149506826970382372) (lf 16443547813) (lf 16443547813)) (lf 3359031))) (node (node (node (lf 11208417415) (lf 139651064135806) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 7600959372857044434988) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405666967755) (lf 90163980304396) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194319) (lf 828755793951522858) (lf 16175194319) (lf 16175194319))) (node (node (lf 114909770817679) (lf 954870335869190202) (lf 114909770817679) (lf 114909770817679)) (node (lf 7852236837) (lf 8265069198701746569292) (lf 7852236837) (lf 7852236837)) (node (lf 974919) (lf 6125057700878335901710) (lf 974919) (lf 974919)) (node (lf 17249001717) (lf 9003074058645175894072) (lf 17249001717) (lf 17249001717))) (node (node (lf 12550627475) (lf 1008906381753581622) (lf 12550627475) (lf 12550627475)) (node (lf 173726931304492) (lf 122607492284464) (lf 173726931304492) (lf 173726931304492)) (node (lf 2089183) (lf 90170691289124) (lf 2089183) (lf 2089183)) (lf 3195139)) (node (node (lf 12282290311) (lf 6346436652957855711262) (lf 12282290311) (lf 12282290311)) (node (lf 13490512007) (lf 765686706665242632) (lf 13490512007) (lf 13490512007)) (node (lf 62129454243913) (lf 1098968476816900132) (lf 62129454243913) (lf 62129454243913)) (lf 3457359))) (node (node (node (lf 92918464454789) (lf 878296495940796446) (lf 92918464454789) (lf 92918464454789)) (node (lf 12819193999) (lf 918839889314283574) (lf 12819193999) (lf 12819193999)) (node (lf 62128917192781) (lf 1044928579017981964) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 140749836845104) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876933) (lf 139651064529022) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957911) (lf 116009482878988) (lf 101717107957911) (lf 101717107957911)) (node (lf 1630359) (lf 8707718964792682594318) (lf 1630359) (lf 1630359)) (node (lf 1153056760108089528) (lf 1071984262045827132) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 8191210140627843072142) (lf 927851484065415240) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325111) (lf 17181696060) (lf 12819325111) (lf 12819325111)) (node (lf 106994141370981130044981282) (lf 936842191719497770) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162383)) (node (node (lf 57727649128485) (lf 8264979101420431556638) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614661) (lf 9002812823478508863496) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145161) (lf 1044925280483246116) (lf 16175145161) (lf 16175145161)) (lf 3539297))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 90119) (lf 90119)) (node (lf 57728186064937) (lf 1008911880251244574) (lf 57728186064937) (lf 57728186064937)) (node (lf 119311039013061) (lf 8560117987306438590472) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449976939) (lf 1153025969217847332) (lf 7449976939) (lf 7449976939))) (node (node (lf 110511187435657) (lf 107215269904414) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040386703) (lf 1144019870683217974) (lf 16040386703) (lf 16040386703)) (node (lf 114912858316945) (lf 101158828245004) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312604388730732592) (lf 129749620326448) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2080579607) (lf 1144026468625399884) (lf 2080579607) (lf 2080579607)) (node (lf 105015642841255) (lf 14965669900) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 1153035863346249742) (lf 5973385241) (lf 5973385241)) (node (lf 2056435) (lf 140753863868476) (lf 2056435) (lf 2056435))) (node (node (lf 15100813471) (lf 1008918476381487180) (lf 15100813471) (lf 15100813471)) (node (lf 12819292319) (lf 140753462091886) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 17181179952) (lf 1925351) (lf 1925351)) (lf 3522841))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 1044936279962452104) (lf 1008911880922333224) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13758980235) (lf 8781587002582412951560) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 1098969576328527910) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624500363) (lf 107215270019116) (lf 13624500363) (lf 13624500363)) (node (lf 7717969971) (lf 918844288031883336) (lf 7717969971) (lf 7717969971)) (node (lf 132506252353681) (lf 1098979471933243404) (lf 132506252353681) (lf 132506252353681)) (node (lf 1990771) (lf 1062977062656868400) (lf 1990771) (lf 1990771))) (node (node (lf 10330428896601853558792) (lf 954846693550620696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107875993) (lf 1004403882979688484) (lf 101717107875993) (lf 101717107875993)) (node (lf 761883) (lf 1153011674492731412) (lf 761883) (lf 761883)) (node (lf 17181868268) (lf 8781713156148537688168) (lf 17181868268) (lf 17181868268))) (node (node (lf 352291) (lf 8264852997332330070040) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 8781289765007005958152) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 936853186835775550) (lf 7315693605) (lf 7315693605)) (lf 3162411))) (node (node (node (lf 1006706695) (lf 107213927612460) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350187) (lf 8264979109117012951084) (lf 33538393350187) (lf 33538393350187)) (node (lf 129756332400842) (lf 140747420631052) (lf 129756332400842) (lf 129756332400842)) (node (lf 8855504637150434525356) (lf 801734195516145706) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9731956871) (lf 927848737836482614) (lf 9731956871) (lf 9731956871)) (node (lf 7852236851) (lf 1080980471687282772) (lf 7852236851) (lf 7852236851)) (node (lf 102762974708232082422267924) (lf 140750642249740) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800631) (lf 1153055656971763762) (lf 8523800631) (lf 8523800631))) (node (node (lf 7969822190145161576584) (lf 105564660170796) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015911276715) (lf 950357389318963242) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056347) (lf 8707691946493453205524) (lf 2056347) (lf 2056347)) (lf 17249067249)) (node (node (lf 1368103) (lf 8855274908481676066840) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 8560027915313891016712) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 1153012775078117412) (lf 7047274535) (lf 7047274535)) (lf 3195197))) (node (node (node (lf 40133852209157) (lf 878304192119652376) (lf 40133852209157) (lf 40133852209157)) (node (lf 59927477723173) (lf 8855355984270085161004) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092566125265038) (lf 1071946878649925644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 1062942977796046890) (lf 16040911055) (lf 16040911055))) (node (node (lf 114359947894926) (lf 109964049014856) (lf 114359947894926) (lf 114359947894926)) (node (lf 1499191) (lf 8855446074954330406990) (lf 1499191) (lf 1499191)) (node (lf 1827033) (lf 7010510423617259749390) (lf 1827033) (lf 1827033)) (node (lf 17248985305) (lf 936856480001851452) (lf 17248985305) (lf 17248985305))) (node (node (lf 1310874) (lf 1008908580776837178) (lf 1310874) (lf 1310874)) (node (lf 69823216672799) (lf 129756532932656) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348696) (lf 882795697656070180) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3547567)) (node (node (lf 31338833174565) (lf 864785697058684958) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 74770817613832) (lf 1646665) (lf 1646665)) (node (lf 13282160193960348811304) (lf 1153019372147982372) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 9371954882630858309662) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 1044909887320457224) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181262891) (lf 8707800041680603316260) (lf 7181262891) (lf 7181262891))) (node (node (lf 7379382255801213173892) (lf 954870333990141982) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130853293572238) (lf 9371954895824997842998) (lf 130853293572238) (lf 130853293572238)) (node (lf 132506252353743) (lf 114354578391052) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363561) (lf 1062953972912341040) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671562903) (lf 1144027568137027662) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651925158) (lf 122608297689100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 738678309751390228) (lf 15101272277) (lf 15101272277)) (node (lf 17114816747) (lf 8781587035567761784900) (lf 17114816747) (lf 17114816747))) (node (node (lf 106113677910161) (lf 1080977169931173966) (lf 106113677910161) (lf 106113677910161)) (node (lf 9371810785588751548574) (lf 74770012012552) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925315) (lf 1098976176351641650) (lf 1925315) (lf 1925315)) (lf 3490079))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 10994736873683535806474) (lf 7600977385056530694184) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1679437) (lf 1153051256106614792) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 8560118003799113007142) (lf 15906726093) (lf 15906726093))) (node (node (lf 9887797121270128132100) (lf 927848737165393964) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 133603213598867) (lf 1080973874617516104) (lf 133603213598867) (lf 133603213598867)) (node (lf 8855446076609906933904) (lf 114354578489356) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577880243) (lf 140753326932016) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560971784) (lf 774706006990356510) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526425) (lf 1044951123033391140) (lf 12953526425) (lf 12953526425)) (node (lf 1007691) (lf 765693304540315668) (lf 1007691) (lf 1007691)) (lf 14093884496544365527102)) (node (node (lf 1400995) (lf 7527028270378879615000) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 666607514862911496) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 1071971071261786192) (lf 16443580645) (lf 16443580645)) (lf 3326251))) (node (node (node (lf 9597689991) (lf 13087801488) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 918839888643194924) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028331806735) (lf 10737909772) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574799) (lf 1044928579018031146) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892722831) (lf 1080971125167358006) (lf 13892722831) (lf 13892722831)) (node (lf 4094107685) (lf 1144046259633373296) (lf 4094107685) (lf 4094107685)) (node (lf 972894631594852500) (lf 140751447654412) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023655) (lf 1098979471933276216) (lf 2023655) (lf 2023655))) (node (node (lf 3959676955) (lf 954857688666898476) (lf 3959676955) (lf 3959676955)) (node (lf 855786745484361882) (lf 950367284923760682) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241820749) (lf 1062930883168141332) (lf 6241820749) (lf 6241820749)) (lf 2105537)) (node (node (lf 88859811120682653817520134) (lf 954868684320047128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 747672308155727880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 828752495148138532) (lf 15638257863) (lf 15638257863)) (lf 3227973))) (node (node (node (lf 84122371432583) (lf 927848735823216664) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611226276) (lf 8855392013067104190508) (lf 11611226276) (lf 11611226276)) (node (lf 53331750412365) (lf 855775192826560524) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946281) (lf 97860561813552) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 113262785462350) (lf 12013707411) (lf 12013707411)) (node (lf 65425170178103) (lf 122604673695752) (lf 65425170178103) (lf 65425170178103)) (node (lf 1728711) (lf 882783596853985294) (lf 1728711) (lf 1728711)) (node (lf 17248887001) (lf 140750642249788) (lf 17248887001) (lf 17248887001))) (node (node (lf 10551960965571011592206) (lf 112163072114764) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117051) (lf 129749620514876) (lf 140200686117051) (lf 140200686117051)) (node (lf 1153045214564909264) (lf 140748495519780) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3293449)) (node (node (lf 26940786663433) (lf 7822194193255813709854) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 1044909887320358920) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 8560118002699601379364) (lf 132506789404841) (lf 132506789404841)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 8264916056523206393896) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560226109437932765320) (lf 140746615652360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 1153052357497307172) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379454317793767399556) (lf 878296496611885096) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 167129056116776) (lf 954868686601748538) (lf 167129056116776) (lf 167129056116776)) (node (lf 132505178579145) (lf 134148203610124) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 1062957271447273520) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282159251) (lf 1144046259834699888) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 950352989795991572) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 936836693356052500) (lf 15101272265) (lf 15101272265)) (node (lf 17249034485) (lf 8707908152260916215888) (lf 17249034485) (lf 17249034485))) (node (node (lf 12953329809) (lf 1080987065535823968) (lf 12953329809) (lf 12953329809)) (node (lf 141300197695649) (lf 936823494652559368) (lf 141300197695649) (lf 141300197695649)) (node (lf 8929278100447367282850) (lf 936849888300892216) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 6863008545114027376684) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 78069352218636) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 140748628918310) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 1008913530458210348) (lf 1171471) (lf 1171471)) (node (lf 1089973376418857106) (lf 1008918479602712652) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728707) (lf 134148203708428) (lf 1728707) (lf 1728707)) (node (lf 2007283) (lf 8707691962986127622194) (lf 2007283) (lf 2007283))) (node (node (lf 101715631349909) (lf 954849992085504030) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638710399027) (lf 140752454975524) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827019) (lf 81367887380500) (lf 1827019) (lf 1827019)) (lf 9445881521099733975230)) (node (node (lf 88255274378863047984037892) (lf 864785696656031768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 140748226887688) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 140753461575790) (lf 15906676933) (lf 15906676933)) (lf 3309873))) (node (node (node (lf 10134610055) (lf 116561319952468) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964941) (lf 1080969475228827692) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465358) (lf 765702099425329164) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192058063) (lf 6789203553321033809962) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13892837519) (lf 900827140340645946) (lf 13892837519) (lf 13892837519)) (node (lf 7852204069) (lf 8265069196502723313736) (lf 7852204069) (lf 7852204069)) (node (lf 974937) (lf 140753461166092) (lf 974937) (lf 974937)) (node (lf 17114783975) (lf 1153029269094957112) (lf 17114783975) (lf 17114783975))) (node (node (lf 1532059) (lf 837769595913191478) (lf 1532059) (lf 1532059)) (node (lf 1126002723126591642) (lf 1098994318964588586) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778271) (lf 9003074038853966594068) (lf 778271) (lf 778271)) (lf 17248952513)) (node (node (lf 100616656707719) (lf 7822338305145354944536) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302198343) (lf 7674593206973476683784) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 1044925280483147812) (lf 15503777959) (lf 15503777959)) (lf 3539273))) (node (node (node (lf 110511187370119) (lf 1080971123154092056) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819194023) (lf 8264979114614571089974) (lf 12819194023) (lf 12819194023)) (node (lf 62128917192783) (lf 828755793682972684) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 101159096746032) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5704458261) (lf 131954281570416) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730989123407855638) (lf 1004417075240370184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023647) (lf 936826793187835918) (lf 2023647) (lf 2023647)) (node (lf 1153056760913526968) (lf 1098992666072973372) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 8191075032088930599054) (lf 131954281414768) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 17180549180) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 140748629737510) (lf 843877) (lf 843877)) (lf 3244301)) (node (node (lf 57727112241161) (lf 8264961087021922041886) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 140746615554056) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241481) (lf 855774093315112996) (lf 15638241481) (lf 15638241481)) (lf 3473761)))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 828755251310133384) (lf 8264979106917989695528) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1663051) (lf 1153025967338799112) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 855775192826642470) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885804043) (lf 878304193461829676) (lf 2885804043) (lf 2885804043)) (node (lf 167133284016168) (lf 7822338323837052616762) (lf 167133284016168) (lf 167133284016168)) (node (lf 132505178579089) (lf 1098976173398310924) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919587536) (lf 1062963868517138480) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6715326495144419672198) (lf 819738704729260056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825541145) (lf 1004393987374891044) (lf 3825541145) (lf 3825541145)) (node (lf 14564270233) (lf 6567779561946705330196) (lf 14564270233) (lf 14564270233)) (node (lf 140754267570412) (lf 9003074071839315427408) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 123708011454617) (lf 6862900447727854010392) (lf 123708011454617) (lf 123708011454617)) (node (lf 140750441922720) (lf 6124958618387998687240) (lf 140750441922720) (lf 140750441922720)) (node (lf 7047258181) (lf 114359947362364) (lf 7047258181) (lf 7047258181)) (lf 3211559))) (node (node (node (lf 11074183301) (lf 107212585435160) (lf 11074183301) (lf 11074183301)) (node (lf 15772115115) (lf 9371765739143089799212) (lf 15772115115) (lf 15772115115)) (node (lf 130305886871749) (lf 801722100888010764) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 1153025969352065062) (lf 15906676941) (lf 15906676941))) (node (node (lf 87420906365067) (lf 878304194132918326) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825623061) (lf 1008919579114340430) (lf 3825623061) (lf 3825623061)) (node (lf 64327135043605) (lf 1062953972912341004) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007253) (lf 882803388063383602) (lf 2007253) (lf 2007253))) (node (node (lf 6789122479188201341064) (lf 105564391735336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638576050203) (lf 1004407181648838694) (lf 34638576050203) (lf 34638576050203)) (node (lf 2056403) (lf 801722101559345172) (lf 2056403) (lf 2056403)) (lf 2105599)) (node (node (lf 1026915284316102818) (lf 864791194214252568) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 125907840344261) (lf 6789140484234552836104) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 747687702123823140) (lf 15369543845) (lf 15369543845)) (lf 3408183))) (node (node (node (lf 13356032135) (lf 878288798956634136) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350157) (lf 7822320301741961707564) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405666967695) (lf 882795691481792524) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773485263) (lf 9002839863767970807850) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114909770817673) (lf 1008908582051905594) (lf 114909770817673) (lf 114909770817673)) (node (lf 7852236821) (lf 8855365009061525962828) (lf 7852236821) (lf 7852236821)) (node (lf 581655) (lf 738668407435853838) (lf 581655) (lf 581655)) (node (lf 16577896633) (lf 1153055657374416952) (lf 16577896633) (lf 16577896633))) (node (node (lf 12550627467) (lf 1080963975791640630) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 122607894986800) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 801730904363253796) (lf 1826975) (lf 1826975)) (lf 3219847)) (node (node (lf 15503646887) (lf 864783498035396638) (lf 15503646887) (lf 15503646887)) (node (lf 15503843527) (lf 765686707470549000) (lf 15503843527) (lf 15503843527)) (node (lf 62129453998121) (lf 140748494602276) (lf 62129453998121) (lf 62129453998121)) (lf 3375445))) (node (node (node (lf 110510650499205) (lf 819744752982736926) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040583339) (lf 927847088569040950) (lf 16040583339) (lf 16040583339)) (node (lf 62128917192777) (lf 1062942977795899404) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 104457765879856) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295441557) (lf 918844288233209928) (lf 14295441557) (lf 14295441557)) (node (lf 135802102669491) (lf 122606552645644) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023575) (lf 1153025967741452302) (lf 2023575) (lf 2023575)) (node (lf 1153055660596461752) (lf 140753058463804) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 8191210140077751713934) (lf 954873081829687368) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911309471) (lf 1044951124778221630) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892581) (lf 10737909808) (lf 1892581) (lf 1892581)) (lf 3293455)) (node (node (lf 31338833158153) (lf 900825489194156062) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147973) (lf 1153019370268934152) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145129) (lf 1062939679261163556) (lf 16175145129) (lf 16175145129)) (lf 3195235))))) (node (node (node (node (node (lf 548871) (lf 3178857) (lf 548871) (lf 548871)) (node (lf 57727649128457) (lf 1080969474289303582) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035269) (lf 1153022668803866632) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 7674728330355460833316) (lf 7315742763) (lf 7315742763))) (node (node (lf 110512261177481) (lf 900827138461597726) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040583311) (lf 7822338321638029361206) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573321) (lf 4026925068) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107241) (lf 130849266171952) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691192343) (lf 954876383787122766) (lf 3691192343) (lf 3691192343)) (node (lf 105015642841239) (lf 14160461836) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288969) (lf 8781695092272004923406) (lf 6510288969) (lf 6510288969)) (node (lf 2056427) (lf 8560226103384309628990) (lf 2056427) (lf 2056427))) (node (node (lf 88521357598865) (lf 1080976070419546188) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114325175) (lf 639585914816921608) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 828760198708920370) (lf 1990887) (lf 1990887)) (lf 3359007))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1080969474960392232) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 9002947931467330224136) (lf 13893197963) (lf 13893197963)) (node (lf 13429734148749316948012) (lf 140748628820006) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 909820593553129611) (lf 918828887084204067) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7718002739) (lf 927851487286640712) (lf 7718002739) (lf 7718002739)) (node (lf 8855446076609906966728) (lf 140749836845068) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7986913395) (lf 1071984262045827120) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330573011789929414664) (lf 1008889889079164952) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416639145) (lf 116009483075620) (lf 12416639145) (lf 12416639145)) (node (lf 680011) (lf 765693303735009300) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 1153051262549065832) (lf 2089087) (lf 2089087))) (node (node (lf 417827) (lf 8855148807692109463576) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 9002650693891923230728) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1098982773421408318) (lf 7852564517) (lf 7852564517)) (lf 3195179))) (node (node (node (lf 2617319431) (lf 107214598701110) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131661) (lf 8855274919476792344620) (lf 26941055131661) (lf 26941055131661)) (node (lf 129756131049668) (lf 90170691190796) (lf 129756131049668) (lf 129756131049668)) (node (lf 1957999) (lf 828755793683021866) (lf 1957999) (lf 1957999))) (node (node (lf 113809185431687) (lf 1008906383028650038) (lf 113809185431687) (lf 113809185431687)) (node (lf 3422855189) (lf 1144030866470584404) (lf 3422855189) (lf 3422855189)) (node (lf 102762974726246480931749908) (lf 1062963868517138444) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13798732086116386390070) (lf 855785088431390776) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7969822190145161560200) (lf 900814493138354220) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015911211163) (lf 950360687853895722) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021966727823514) (lf 9002839851673342902292) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 17249067201)) (node (node (lf 10846928731713944436742) (lf 900825488791502872) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 117111747289221) (lf 8781388844198808289288) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 765702099828031524) (lf 7449927719) (lf 7449927719)) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 105564056256536) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403915789) (lf 7822347323339725979692) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092016033906830) (lf 1098968476816801804) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718415) (lf 1098971775351881770) (lf 17114718415) (lf 17114718415))) (node (node (lf 114359947894920) (lf 109964250579016) (lf 114359947894920) (lf 114359947894920)) (node (lf 31339772796967) (lf 950349690455752712) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777863) (lf 7231871352502177021966) (lf 1777863) (lf 1777863)) (node (lf 17248985273) (lf 1044942872669356092) (lf 17248985273) (lf 17248985273))) (node (node (lf 1261716) (lf 1080966174814896186) (lf 1261716) (lf 1261716)) (node (lf 106115691405495) (lf 17181597744) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457348688) (lf 936838893184614436) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178761)) (node (node (lf 22542605918217) (lf 7379472335485979164702) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 855758700152225800) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960214593576) (lf 828752495416639524) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 6862963506918730334248) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 1062924286098374664) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 8781587017975575740452) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454313395251101828) (lf 1080971123556745246) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130854635782286) (lf 900825491073204282) (lf 130854635782286) (lf 130854635782286)) (node (lf 123709085573265) (lf 127550328537100) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192074449) (lf 1098982770468175920) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268893319) (lf 1008922877850550356) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925142) (lf 129756532932620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 801728704534691860) (lf 14564368585) (lf 14564368585)) (node (lf 17114816699) (lf 1153035866970128452) (lf 17114816699) (lf 17114816699))) (node (node (lf 10805780625) (lf 1008922874427998292) (lf 10805780625) (lf 10805780625)) (node (lf 106115691389089) (lf 828737101985054728) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925283) (lf 140749435043890) (lf 1925283) (lf 1925283)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 8265069178910537269288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 42336231399437) (lf 738668406630367244) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726061) (lf 1153022670817132582) (lf 15906726061) (lf 15906726061))) (node (node (lf 1207006484530044938) (lf 954857689941966892) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 837769598262853778) (lf 1144024269400817736) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8855446076609772716176) (lf 127550328635404) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16846315699) (lf 140753461166128) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520954929301) (lf 819742003264143390) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416524441) (lf 1044957720103157796) (lf 12416524441) (lf 12416524441)) (node (lf 614427) (lf 9002776801278559600660) (lf 614427) (lf 614427)) (lf 14093884494345342271550)) (node (node (lf 1466531) (lf 8264898033328603856920) (lf 1466531) (lf 1466531)) (node (lf 55531042054213) (lf 7674512142180183867400) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241477) (lf 1098992669026058320) (lf 15638241477) (lf 15638241477)) (lf 3178801))) (node (node (node (lf 10134560903) (lf 112163273441356) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 927847087897952300) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197523471) (lf 114359947362316) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735787) (lf 1062942977795948586) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671480971) (lf 1144021519950659638) (lf 10671480971) (lf 10671480971)) (node (lf 4094107669) (lf 7600977402648716738632) (lf 4094107669) (lf 4094107669)) (node (lf 1098997070630109332) (lf 1062977062656868364) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023607) (lf 140749836877880) (lf 2023607) (lf 2023607))) (node (node (lf 1302683) (lf 1008900884195442732) (lf 1302683) (lf 1302683)) (node (lf 1126004372998078634) (lf 1044951123436044330) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 794719) (lf 1098959680723976212) (lf 794719) (lf 794719)) (lf 17248952545)) (node (node (lf 12282306727) (lf 1008911879848591384) (lf 12282306727) (lf 12282306727)) (node (lf 8412670170696942895236) (lf 6789149491433807593480) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 90163980402724) (lf 15638257831) (lf 15638257831)) (lf 3342661))) (node (node (node (lf 92918464454791) (lf 954870333587488792) (lf 92918464454791) (lf 92918464454791)) (node (lf 15839109290) (lf 9371900847131911159852) (lf 15839109290) (lf 15839109290)) (node (lf 62127843434573) (lf 140748628738060) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946257) (lf 855781789896425520) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013723795) (lf 116561320345684) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 1004403881100640264) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023635) (lf 936826793187737614) (lf 2023635) (lf 2023635)) (node (lf 17248886969) (lf 1044949469739221052) (lf 17248886969) (lf 17248886969))) (node (node (lf 10551960982613777399830) (lf 113262583742542) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 129756532932668) (lf 12953575607) (lf 12953575607)) (node (lf 1013431976446263456) (lf 91270202916902) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326217)) (node (node (lf 57727649128487) (lf 8855211861385427648542) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 1062924286098276360) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 8707691955289546227748) (lf 15638257865) (lf 15638257865)) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 9371720700947792756776) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262138234951729288) (lf 7674701293364533772296) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 1153055656032239652) (lf 16846282987) (lf 16846282987))) (node (node (lf 1138699) (lf 107215269986344) (lf 1138699) (lf 1138699)) (node (lf 1369155862660481064) (lf 1008911882130292794) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 114912724066449) (lf 17180262412) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419347153) (lf 1098986069003108400) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10671546503) (lf 711652313672171544) (lf 10671546503) (lf 10671546503)) (node (lf 3825655849) (lf 116012436684880) (lf 3825655849) (lf 3825655849)) (node (lf 1843417) (lf 1098966279941685268) (lf 1843417) (lf 1843417)) (node (lf 17249034477) (lf 8781695128555888640080) (lf 17249034477) (lf 17249034477))) (node (node (lf 15100813457) (lf 1144037460319125600) (lf 15100813457) (lf 15100813457)) (node (lf 106115624272032) (lf 1062924286097981448) (lf 106115624272032) (lf 106115624272032)) (node (lf 1876069) (lf 1098979474886524984) (lf 1876069) (lf 1876069)) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431499) (lf 864791195556429868) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939109294114947140) (lf 1071934784021839884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177933) (lf 7674701309857208188966) (lf 16175177933) (lf 16175177933))) (node (node (lf 43432789794827) (lf 1080971124496269356) (lf 43432789794827) (lf 43432789794827)) (node (lf 8929061901273685835922) (lf 1080976073640771660) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990867) (lf 17180360716) (lf 1990867) (lf 1990867)) (node (lf 16443662549) (lf 9002839868166017318962) (lf 16443662549) (lf 16443662549))) (node (node (lf 101715094446217) (lf 1008893187614048286) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638710399019) (lf 950352991003951142) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056415) (lf 1098959680723877908) (lf 2056415) (lf 2056415)) (lf 9445881521099197104318)) (node (node (lf 95119098552453) (lf 7822194189957278826520) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 6125057697579801018376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 140753864228980) (lf 15906676901) (lf 15906676901)) (lf 3326257))) (node (node (node (lf 11208351879) (lf 123158389719136) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350181) (lf 1144019870012129324) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929432590) (lf 90163174998028) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 801734196187250730) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520417992841) (lf 918841538850160698) (lf 88520417992841) (lf 88520417992841)) (node (lf 7852204053) (lf 8855365006862502707272) (lf 7852204053) (lf 7852204053)) (node (lf 729111) (lf 738678309348737038) (lf 729111) (lf 729111)) (node (lf 17114783927) (lf 1153035866164822072) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579275) (lf 105565331259446) (lf 10671579275) (lf 10671579275)) (node (lf 9224227823600260169882) (lf 140751649718314) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 1153055654958497812) (lf 1843423) (lf 1843423)) (lf 17248821441)) (node (node (lf 127005875314855) (lf 8855355973274968883224) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893181639) (lf 8560036922513145774088) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 1062939679261065252) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391821))) (node (node (node (lf 110512261111943) (lf 1144021517937393688) (lf 110512261111943) (lf 110512261111943)) (node (lf 11476983951) (lf 8855274924974350483510) (lf 11476983951) (lf 11476983951)) (node (lf 53331750395977) (lf 93462515236876) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 1044936275599491120) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268876947) (lf 131954483134576) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091763) (lf 1044951121154342920) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826967) (lf 1062927584633257998) (lf 1826967) (lf 1826967)) (node (lf 1153056760913395896) (lf 140751447654460) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 8191210140627843104918) (lf 139650862809214) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 17181597756) (lf 17114341567) (lf 17114341567)) (node (lf 876645) (lf 93469226172458) (lf 876645) (lf 876645)) (lf 3293453)) (node (node (lf 31339370061861) (lf 8855256897381701435422) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135164195684672269221896) (lf 801715504489578504) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241449) (lf 882795691481989156) (lf 15638241449) (lf 15638241449)) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3506545) (lf 1597587) (lf 1597587)) (node (lf 1044936279962468516) (lf 900825489865244712) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5302231115) (lf 7674728314962298044424) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 882796790993518630) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 105564659351587) (lf 11476787339) (lf 11476787339)) (node (lf 1369155862660481064) (lf 8855392020763685584954) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 132506252353737) (lf 101159096745996) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153054011731837136) (lf 1071971067906097200) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1253401) (lf 837753103238774808) (lf 1253401) (lf 1253401)) (node (lf 106115288719529) (lf 950352990869733412) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777817) (lf 6789140490831622602772) (lf 1777817) (lf 1777817)) (node (lf 17181917428) (lf 1153051260938453072) (lf 17181917428) (lf 17181917428))) (node (node (lf 8265006124671624741008) (lf 864778000074522648) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1153027620231119008) (lf 639585917098639368) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258149) (lf 129753110380604) (lf 7047258149) (lf 7047258149)) (lf 3227943))) (node (node (node (lf 13221666949) (lf 89620802043934) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 864793394579718188) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323589) (lf 828743699054886924) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676909) (lf 8560226090190170095654) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956875) (lf 105565331415094) (lf 9731956875) (lf 9731956875)) (node (lf 7852204083) (lf 1080977173152399438) (lf 7852204083) (lf 7852204083)) (node (lf 102762974726248130400632900) (lf 140750239547404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 1098976173398392882) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969714099905612644488) (lf 954855489643642920) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94905178124558541550665754) (lf 1044957720237375526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728667) (lf 8707664924895688933396) (lf 1728667) (lf 1728667)) (lf 17249067249)) (node (node (lf 8412490009117514285188) (lf 8855256894083166552088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713432342661) (lf 738665109706276872) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 7231871364596804927524) (lf 1892455) (lf 1892455)) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 774708756306296856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477755949) (lf 8265042159511796252716) (lf 59927477755949) (lf 59927477755949)) (node (lf 8781650092566125297862) (lf 936838887815544844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718443) (lf 882798990016872490) (lf 17114718443) (lf 17114718443))) (node (node (lf 87970662170760) (lf 1008913531397734458) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852040213) (lf 8265096220299510841420) (lf 7852040213) (lf 7852040213)) (node (lf 974871) (lf 7231862345302922264590) (lf 974871) (lf 974871)) (node (lf 17249001705) (lf 1062953972912341052) (lf 17249001705) (lf 17249001705))) (node (node (lf 10805797013) (lf 1144014370574942262) (lf 10805797013) (lf 10805797013)) (node (lf 34638576148511) (lf 14160461872) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 828752502127525924) (lf 1843297) (lf 1843297)) (lf 3252619)) (node (node (lf 8486322021408760414342) (lf 8264898036627138740254) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893165191) (lf 7674611221371986198536) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960349040712) (lf 6789203550022498926628) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391829))) (node (node (node (lf 110511187370117) (lf 878301993499017246) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040419471) (lf 954868686333313078) (lf 16040419471) (lf 16040419471)) (node (lf 114912858317001) (lf 1098971775351734284) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129454063665) (lf 107756703416368) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295408773) (lf 927851487487967304) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091751) (lf 116009885581324) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002143725928598) (lf 8781532962685419290638) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2056315) (lf 1071986461069115452) (lf 2056315) (lf 2056315))) (node (node (lf 10805829785) (lf 1080973871396290632) (lf 10805829785) (lf 10805829785)) (node (lf 12819325087) (lf 1044957721847988286) (lf 12819325087) (lf 12819325087)) (node (lf 1925349) (lf 107762877497392) (lf 1925349) (lf 1925349)) (lf 3375385)) (node (node (lf 57728185999397) (lf 918839887703670814) (lf 57728185999397) (lf 57728185999397)) (node (lf 110514274869385) (lf 828737102253850632) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 1098968476816998436) (lf 132506789159081) (lf 132506789159081)) (lf 3228003))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 1144019869072605214) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455598217) (lf 882780298319200264) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 8781532974780047196196) (lf 7449960491) (lf 7449960491))) (node (node (lf 110512261243017) (lf 918841536971112478) (lf 110512261243017) (lf 110512261243017)) (node (lf 104465014505614) (lf 8855392018564662329398) (lf 104465014505614) (lf 104465014505614)) (node (lf 132505178595529) (lf 104457765781516) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363565) (lf 134148203708464) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3691241495) (lf 1008919579315667022) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322675) (lf 14965768204) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288921) (lf 1153049057485979662) (lf 6510288921) (lf 6510288921)) (node (lf 2056379) (lf 1153049060707205182) (lf 2056379) (lf 2056379))) (node (node (lf 106113677910169) (lf 954876380364570702) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200551833759) (lf 738665108095467528) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892547) (lf 97867272781874) (lf 1892547) (lf 1892547)) (lf 3408159))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 10994520700901422022666) (lf 1144019869743693864) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15772246155) (lf 1153035862943596552) (lf 15772246155) (lf 15772246155)) (node (lf 13429734148748914294828) (lf 6789203551122010554406) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 1206988890263601156) (lf 918828892922937388) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 133603213631667) (lf 954873085050912840) (lf 133603213631667) (lf 133603213631667)) (node (lf 8855378520966094717072) (lf 104457765879820) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16846332147) (lf 140753058463792) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573028832560988180) (lf 1080947483117223960) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416639129) (lf 122606552842276) (lf 12416639129) (lf 12416639129)) (node (lf 1007699) (lf 6567806583544469602324) (lf 1007699) (lf 1007699)) (node (lf 14093884496544902529118) (lf 1153052362060709992) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351843) (lf 6346436649659320827928) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 1152999579059339272) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 140750240350270) (lf 6778560549) (lf 6778560549)) (lf 3244331))) (node (node (node (lf 2617368583) (lf 107214867136570) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416811) (lf 9371783753541599313964) (lf 59926672416811) (lf 59926672416811)) (node (lf 129756332400836) (lf 93469226123276) (lf 129756332400836) (lf 129756332400836)) (node (lf 62129856929871) (lf 93462515286058) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10671497359) (lf 1008913531129298998) (lf 10671497359) (lf 10671497359)) (node (lf 7852154917) (lf 1080987068757049440) (lf 7852154917) (lf 7852154917)) (node (lf 134704470204565) (lf 1071971067906097164) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023667) (lf 882806686598266936) (lf 2023667) (lf 2023667))) (node (node (lf 1269787) (lf 918828891647868972) (lf 1269787) (lf 1269787)) (node (lf 138001528610987) (lf 116009885728810) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321749) (lf 1153022669609173012) (lf 6510321749) (lf 6510321749)) (lf 2105585)) (node (node (lf 10847144912192706764834) (lf 918839887301017624) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8412670172896167502018) (lf 9002749773083725561864) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 765702100633337892) (lf 16040927463) (lf 16040927463)) (lf 3547567))) (node (node (node (lf 9740061028098481635332) (lf 107215269855256) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59927477723149) (lf 8265069181109560524844) (lf 59927477723149) (lf 59927477723149)) (node (lf 1712209) (lf 140748494503948) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017742) (lf 140748897353770) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10134659219) (lf 112163072270412) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930791) (lf 1004392885984198664) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023641) (lf 78069352497166) (lf 2023641) (lf 2023641)) (node (lf 16443580601) (lf 1062957271447273532) (lf 16443580601) (lf 16443580601))) (node (node (lf 1310868) (lf 1144016569598197818) (lf 1310868) (lf 1310868)) (node (lf 12953575611) (lf 1044957721445335096) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457315920) (lf 1071946882005975076) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211529)) (node (node (lf 57727112241189) (lf 7527046288075924013086) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 882780298319101960) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145191) (lf 7010591500505180471332) (lf 16175145191) (lf 16175145191)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 864785697729773608) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769540) (lf 1071931485487333384) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 9002947946860493013028) (lf 16846266603) (lf 16846266603))) (node (node (lf 7379454317793297612932) (lf 1144021518340046878) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130854635749518) (lf 918839889582719034) (lf 130854635749518) (lf 130854635749518)) (node (lf 132505178595473) (lf 129749620228108) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363537) (lf 936856480001851440) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12282175639) (lf 1080980471888609364) (lf 12282175639) (lf 12282175639)) (node (lf 9076626847213796245654) (lf 130856849883148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777877) (lf 828750302298963988) (lf 1777877) (lf 1777877)) (node (lf 16846315707) (lf 1153049061109858372) (lf 16846315707) (lf 16846315707))) (node (node (lf 12953329817) (lf 1080980468466057300) (lf 12953329817) (lf 12953329817)) (node (lf 141300197744825) (lf 74770817318920) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990851) (lf 101165807665208) (lf 1990851) (lf 1990851)) (lf 3178789))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 12550774955) (lf 8855364989270316662824) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 747675606019325964) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 1044926379994873894) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9887797121270128132100) (lf 954870334929666092) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1089973376620322978) (lf 927853686309896268) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 696403) (lf 129749620326412) (lf 696403) (lf 696403)) (node (lf 9224480056519836713138) (lf 828760191998033970) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094462613) (lf 837756401773658142) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495894168) (lf 1071979317867429924) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1007643) (lf 801722100888240148) (lf 1007643) (lf 1007643)) (lf 115457101795695841518534718)) (node (node (lf 1351717) (lf 6715389545532692463640) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 87970057420808) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 140751448309840) (lf 15638241445) (lf 15638241445)) (lf 3211569))) (node (node (node (lf 11208302727) (lf 113262785069134) (lf 11208302727) (lf 11208302727)) (node (lf 33538124898317) (lf 954868685662224428) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465414) (lf 129753110380556) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194347) (lf 1098971775351783466) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671480967) (lf 105565599850554) (lf 10671480967) (lf 10671480967)) (node (lf 7852236857) (lf 8265060189303468556360) (lf 7852236857) (lf 7852236857)) (node (lf 1098995421161226388) (lf 140753058463756) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783987) (lf 9002866893062316474424) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269907) (lf 1080958478233501740) (lf 1269907) (lf 1269907)) (node (lf 1126004372998078618) (lf 1062965521945559082) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778319) (lf 140747420958740) (lf 778319) (lf 778319)) (lf 17248952513)) (node (node (lf 11342766215) (lf 1080969473886650392) (lf 11342766215) (lf 11342766215)) (node (lf 8412670172895966150788) (lf 747672308961034248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 882795691481890852) (lf 16040911015) (lf 16040911015)) (lf 3408201))) (node (node (node (lf 110510650499207) (lf 1008913529116033048) (lf 110510650499207) (lf 110510650499207)) (node (lf 129753983303844) (lf 9371954890327439704108) (lf 129753983303844) (lf 129753983303844)) (node (lf 53331750412361) (lf 93461709930508) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946225) (lf 1098976173398310960) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220629) (lf 123158188548192) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 1004407179635572744) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728663) (lf 1044913185855242254) (lf 1728663) (lf 1728663)) (node (lf 15638143161) (lf 1062963868517138492) (lf 15638143161) (lf 15638143161))) (node (node (lf 10551960982613777367054) (lf 116561118625876) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691372703) (lf 129749620613180) (lf 106115691372703) (lf 106115691372703)) (node (lf 1153045214564909216) (lf 828753601639153702) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3178765)) (node (node (lf 31338833174537) (lf 9371720695450234617886) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 1071931485487235080) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257833) (lf 9002839860469435924516) (lf 15638257833) (lf 15638257833)) (lf 3408225)))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 864791195287994408) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769480) (lf 8560145008904202862600) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 828753594659766310) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 819749701120606252) (lf 1006739467) (lf 1006739467)) (node (lf 1369155862660481064) (lf 1080969476168351802) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 132506252353741) (lf 828760191729549324) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419314385) (lf 140750642249776) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282224791) (lf 756688309945958424) (lf 12282224791) (lf 12282224791)) (node (lf 3825655833) (lf 122609506451536) (lf 3825655833) (lf 3825655833)) (node (lf 15101272217) (lf 140748226986004) (lf 15101272217) (lf 15101272217)) (node (lf 16846332141) (lf 1153049061915164752) (lf 16846332141) (lf 16846332141))) (node (node (lf 15101075617) (lf 1144046256412147824) (lf 15101075617) (lf 15101075617)) (node (lf 140750441922744) (lf 140746615259144) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315726437) (lf 140749837697080) (lf 7315726437) (lf 7315726437)) (lf 3326245))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 7822239236948668891180) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939109294114947084) (lf 765693303332175884) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177901) (lf 8560145025396877279270) (lf 16175177901) (lf 16175177901))) (node (node (lf 43432789794823) (lf 1144008874291871788) (lf 43432789794823) (lf 43432789794823)) (node (lf 4094107699) (lf 1144026468424073292) (lf 4094107699) (lf 4094107699)) (node (lf 1728659) (lf 936853181466918924) (lf 1728659) (lf 1728659)) (node (lf 16443662549) (lf 1153022671622438962) (lf 16443662549) (lf 16443662549))) (node (node (lf 119307280490633) (lf 1144001176435408926) (lf 119307280490633) (lf 119307280490633)) (node (lf 33539064487979) (lf 122606686961702) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826971) (lf 140747420860436) (lf 1826971) (lf 1826971)) (lf 9445881518900173848766)) (node (node (lf 125905692598437) (lf 8264916047727113371672) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 738665108900970504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 747687701318516772) (lf 16443547845) (lf 16443547845)) (lf 3391797))) (node (node (node (lf 13355835527) (lf 131954482741360) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 7527172396562072010796) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300615) (lf 828752495148040204) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114734831) (lf 9002812842170206535722) (lf 17114734831) (lf 17114734831))) (node (node (lf 114908697059465) (lf 927848738104918074) (lf 114908697059465) (lf 114908697059465)) (node (lf 4093943829) (lf 8855446071655795523656) (lf 4093943829) (lf 4093943829)) (node (lf 974931) (lf 87970460073998) (lf 974931) (lf 974931)) (node (lf 16577781943) (lf 1153049060304551992) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550660251) (lf 954863186225037366) (lf 12550660251) (lf 12550660251)) (node (lf 4094124077) (lf 116010422517808) (lf 4094124077) (lf 4094124077)) (node (lf 1827023) (lf 747687708834709540) (lf 1827023) (lf 1827023)) (lf 3187075)) (node (node (lf 127004935774343) (lf 9371954879332323426328) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503794375) (lf 1153012773199069192) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 1071946878650023972) (lf 1908841) (lf 1908841)) (lf 3359055))) (node (node (node (lf 84122371432581) (lf 774708756708950046) (lf 84122371432581) (lf 84122371432581)) (node (lf 16040419495) (lf 900825490804768822) (lf 16040419495) (lf 16040419495)) (node (lf 62127843418185) (lf 882798990016725004) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695761) (lf 1098979471933243440) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295408787) (lf 139650862964862) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957927) (lf 1044957718224109576) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023623) (lf 140747018305550) (lf 2023623) (lf 2023623)) (node (lf 1108019664322756792) (lf 1062977062656868412) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 8191210140627843104910) (lf 918844284810657864) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200686117023) (lf 17180647484) (lf 140200686117023) (lf 140200686117023)) (node (lf 876647) (lf 93469226270762) (lf 876647) (lf 876647)) (lf 3326221)) (node (node (lf 26940786647049) (lf 864793393640194078) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485877768) (lf 7674647250169005228040) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108474212521) (lf 936838887815741476) (lf 128108474212521) (lf 128108474212521)) (lf 3514795)))) (node (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044928033423917192) (lf 927847087629516840) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893214411) (lf 8560226073697495678984) (lf 13893214411) (lf 13893214411)) (node (lf 62129722466349) (lf 936839987327270950) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624270987) (lf 105564660326444) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 8855446063959214129210) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 882806686598234124) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153054011731804368) (lf 1098992666072973360) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 31337759301641) (lf 105563317993496) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719513) (lf 116009482977316) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 738671706776043540) (lf 761931) (lf 761931)) (node (lf 17181917420) (lf 1153052360450097232) (lf 17181917420) (lf 17181917420))) (node (node (lf 303139) (lf 7526983234382605828120) (lf 303139) (lf 303139)) (node (lf 140750441873568) (lf 639585917903945736) (lf 140750441873568) (lf 140750441873568)) (node (lf 7852630117) (lf 134151156957244) (lf 7852630117) (lf 7852630117)) (lf 3309863))) (node (node (node (lf 13221798021) (lf 107212988088350) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 7379535393577343860780) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697860) (lf 81367887151116) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130307497500845) (lf 1153035864956862502) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113809185431691) (lf 107215270101046) (lf 113809185431691) (lf 113809185431691)) (node (lf 4094058533) (lf 1144027567935701070) (lf 4094058533) (lf 4094058533)) (node (lf 102762089264516544363790356) (lf 1062957271447273484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547861) (lf 140749434224690) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969822190145161576596) (lf 819749699845537836) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550600218) (lf 116009885630506) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056395) (lf 1153019371074240532) (lf 2056395) (lf 2056395)) (lf 17249067233)) (node (node (lf 1026913085091496068) (lf 864793393237540888) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125908377215173) (lf 7231862342004387381256) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 7674593222366639472676) (lf 7449944167) (lf 7449944167)) (lf 3506487))) (node (node (node (lf 1122313) (lf 878296495538143256) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 7600977387255553949740) (lf 59926672416781) (lf 59926672416781)) (node (lf 8191291231262545068174) (lf 1044925280483049484) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 936842186350624810) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 936836693155233928) (lf 1080971125435793466) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11363716799950966112276) (lf 9371900864724097204300) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 103367511432038938879508502) (lf 7674584203072756809742) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17249001657) (lf 1098982770468175932) (lf 17249001657) (lf 17249001657))) (node (node (lf 10738679956) (lf 105565599694906) (lf 10738679956) (lf 10738679956)) (node (lf 69823216705591) (lf 14965768240) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 90170691387428) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293443)) (node (node (lf 1384489) (lf 6715389548831227346974) (lf 1384489) (lf 1384489)) (node (lf 15503777927) (lf 801715503818473480) (lf 15503777927) (lf 15503777927)) (node (lf 13282160193960349040680) (lf 801730897652367396) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3539285))) (node (node (node (lf 110512261111941) (lf 878304192522305566) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819161231) (lf 1008911881861857334) (lf 12819161231) (lf 12819161231)) (node (lf 123709085573325) (lf 140748897206284) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510992464) (lf 114354578489392) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 954846693886673028) (lf 927853686511222860) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107859607) (lf 122606955347980) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 1153029266276384782) (lf 6510288981) (lf 6510288981)) (node (lf 8523833403) (lf 140753326932028) (lf 8523833403) (lf 8523833403))) (node (node (lf 10805829777) (lf 927853683088670796) (lf 10805829777) (lf 10805829777)) (node (lf 17114325179) (lf 1099000918584492112) (lf 17114325179) (lf 17114325179)) (node (lf 1990885) (lf 114359947362352) (lf 1990885) (lf 1990885)) (lf 3408153)) (node (node (lf 57727112224777) (lf 927847086958428190) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 7010591485112017682440) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638012073) (lf 140748494700580) (lf 15638012073) (lf 15638012073)) (lf 3260771))))))
set_option maxRecDepth 524288 in
private def p26304 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x69c7ca82ad184a0b8c1678c01041208545e98c1f06b3170c33c8fcd052908b64128798834b069c0d081a3034a2f4c5ee8bf7045a0824600835918120b341678bad184a03ac3ad435983422f4c1168209180206945fb81a317ba069c7c58bad00763e02116c1a317ba069c7c480210b6a09a40dd4021854606e41ac8c24800b2fa40d38005004208fc7c281ba804300140d380210b6a06fc01d8c091f862eb2010c0050f4a30740d38c21054630943ae81b906b22f7431081bf00422e4c04c84330459188600282a3184a06e41ac8bdd1842167c5f485af183e19e4310880d0eae1e8c7dd47a5834e00fc2dd81be837330845f481a71f2206ec0dc8c1d0b5e307c5c984470cf210cc5318f77114a0a0c34d475d8546309461086030c0a308c5ee83591f2230745c9844704fa10cc7bb4359834e302416182db17ee2eb401d80eb037e15fc11782b2854730840d385b9037606fc0068021007e00ec5c98c1d088e2eb41ac82a30c0a2f7460482c117ee1d6e1178f9486b330847e58be8854730842d084330742069c311880f0eba1f2c1db80f318120b341608c0117ee1aa415886e70dca0c9c35089d4800b0d645fb80051ee63002002c35917ee3f4c002826917d2085460f8c210cf2165c1048bd30b86077c15181c705db3dec3cc42a397d2085460f8c210cf2165c1048bd30b86077c1768c15100a1d5c3cc82790392011c5d040059f12085460f820917a6170c1ac8bf703be2f747df8fbb05461e943ad879b039200147e08c210b2e200a7e0c35917ee30241618fc09fa70d645fb8fd300762eb47eac2c118113f4e1ac8bf7034e07042dc8c25058630227e6c7b1038e1e763ae879c914f069c0e085bb183a16d46108be91726111c21988a71eed200e3fe86050f5615e43b088029f9308fc5f481a7001607047c2cb930b6a097c61046a3834e0aec15e8bad0d4630927bfc42b08663d7c60e4f73856e3022351c03b0b7207021accbe9034e3e145d6803b0d4607042d785b5183e308433c83590f870974604435983be0a543d7875b0f860d6460447fd8c0a08a2351cf85175a03ac01d81df034e3f245ee8f7f1f9a300410482151f7e2f4c60f82e31f76170c79687a50f4e163c35186a90e1e1d6c3ae8c250f361ff42cc81c91ee600140208ba10af2007c303815b18460a141a84fcd9f9a30241678fc09fa3183c7e7c6110a893f367e48bdd1f761e8c3ab87ad1812308411f81df17d20b3c61282951f9719e460f86e1184d3eee7dd8be89eff3f247c28bad01d6069c7ca82ad184a0b8c7df8f7f18013efe7df8bdc9f933e145d680eb034e09a41178f9505661ab635687209f8f1e6441287ac9f7b04641884f8583be2fa47c28bdd1f1608fc1348c0918420b346008215183e19e414a87af0eb61f0c1ac4f8b9f16069c0e0800b001a3ef4159858904793ef6077834902c93e265c98be904b630227c2cfbd05c63e147c48fc5834e16e435481c1001a0ac27c2cbe9047e3e146008215183e3f1461086050b2e19e411487a30eae20343104fc598123f0e16d8fc1984a1c646134fbd83be2fa47c28fbd18013efe0ef8be91f7b082410a8bd3183e170c0e3879b0eb61e947ddcb931f73026412282269f6f1e6c7dac8270f493ece0a9834e9f63069c0e04faf9f4a1dba7d6c3a3007e16ec1e54fab874600fc2dd83cc9f5306840e34fa7834e16bc0dd4fa5904a1e8a7c0c1c10b723e027d1c3a3079e007c7d0c42308853e7e00983d901fe146c20b4f9d9eb205927cdc8110eeb1fac3ba4f7d8a1a1332116c22d0f461d5c7be4f998ee63e5e40f87ca9f2b1aa41594f93834e06e27c8c1a7007e16ec0de4f8f901e1e4e40f87929f1b186c051823c9f1716e47c4cc251f0f0b6c6044f85859a30227c1c5b90d520acc00681c09f0330947bfc2cf1811229e2eb88a7038216d4610827d0cf21a6c53148a597a6175c0f685c3114a229c006802117263ddc7bf8bdd04fa308c3398a630d3e1d3c5254f7f81323df43ab87990f46071c11382e305420cc41568bf69efb1dbc0574f7b8eae201640285de9ef3188c3d1882510193dde07089469eeb142c2b64f738346011c0e44f6f905a1e124becbc118120b5c5d6497992f23dbc23b8469131525e67b7897d08da25e27b8c1ad029e054c1594f6f92fe261423889769edb01142e181c89ed7054405185448ca7164c32986429ed3027c2a24f678aaa144c24f856c818303047a64f658aaa12c428584fc9ec707b40f08bc288ff155423f841f08bd3d360a681729617155c7a6440988120fec27e4b0996122c2c27e46158c2a199a7b0c35308331c4438785928827106427284129ebf0e8c26385b7079d3d760d385bb0381185630b86150a893d6e28d81409eb3053c0a8801e9eaf146c0a14f558fde179641487dc8bc717942b985e29ea7155c1ea841f08fa117a7a8c7071e9f08bc1a84f4d87aa118a7a5c70d0e693d2638387209e8f107c21f4f458f0a20b43be4f43864e14740a1434d8e5205163c587f7106904ee0a284e902750d2e1a685430695188630286209e8318ac31d85929e7f18b431e85929e7b055c0ba4f3b82fa3cda79cc54d09fe151c2b14f37829a05d279ac10702d93cce283855e8b1b16342be8f3180760702797c1a3066a08a2796c0eb05613cae0cf81b297233cac016802717213cae62d8023177d) (q (ReplayFast.packedGroup 6 0x1aba7edc7450d9215641ba86509fb312c42664fd7877213227eac483083e11027e9c41b0889300608b8c009f9b12c42644fcb8e021c723fac7f70fe93f2636489a78ab21c044d34f8781f613324bec60d0d0a25f27a2c0eb05593cc67a28126980305fc79b4093822a0f6427e40918122002404948078b8e16a44034a158e02284e39d871c94230a8475f4a0d8cba19842c949d981e613024d3c6570e6119363a186c90ab21acc35c87010c99224e36485590e8a0ddc328c7010e651936398864d0ca2164a448c9a7142a1b242ac889111261c0439d871f0e6218343308bd2934f1ac44d38a0d0dfe1aec5088c011e623e1c4ec836102963cbc7e48a129f0f1aec50886b1134e28346008f310ab605347c34f85862e0bca600cc0113b2060c7c28a1298031bfc1b0814b1802284c2a38fc989fe05562a881549f8720b43f64c01832e283a0b9c55b06de045c0ba41558ac61fb441687851056300209fc51d027d030608a80c08177055405d8172984f03bc0b249a7934e283a60ec503095e30725eec55503222f724d3cc27031e269c35d8a110eaa284c7e0c6b118413e2628c85f90df1309e35d8a111e621d5450984ff1f12276425786b11f820c4c19589a70206309a3aac5550a2a1d527e0c74b06ce0e627dfc7ed1f7720b44154f8b8c6a1c7a7c4cf891f16060c5094f8b9f121aec50886b11f0b151c7c2817d134d3e260ab855b0d7628443588f311f0f2f745098c2501de05827c2c0f318493e0e07d81609f0304a416681249eff154436183630e513dee11d85929eef0dec08b8f3c8eab065c3aa4f758a0e158a7b9c0f901ea007a798c5471e613d7e2aa856e9e63284c797c55517b9309e0798c1c9843140c3eec4af0a8e03cc61047558eaa15ba3e7c7dd10521f3a612c4af09fe30862608f551e71307626081270fba20a43bf4c0182da1374394436b8e1a1b242ac874506d61cca5eec515175904fe087813e97a71acc35c85928f171fdc3c54bad8e9215ba5d0c10b1e79109e2138544972715547ba4af38a1e1bd20d9c03303652bc628684ca93ab0ee4265479980d21e6441287648ba3174c2e884fc900b06a42e9880492fb16a432148a59812016c5fb8005057e2f02409c0a10a89016e02d8c01000a2f041658c088ec306b43b047a38c0e1e8a406c05309f91e8e04d822a879f1b3428c85ff0ded0ede1d08433076d0bee0d686a905610a8e116878e84ff0f5c20b420f87b2007a0e3c3a109760ed202dcbe9000a2f040e381e117a6077c17b81ad03f2307c2e681dd00b2016c0098af115e60ac435586ef09f9071e5f481c7041e2f7413f8c08841f2fa40e382f7035a00145e08af115e609dc6118c0904aa20343398c1f184e083c1e7427f800a2f0412082fb0f1e20943d182a301362e84141827f184630543038f2e901b0bec0dcc79103720a52151c005178209540cf822b114a181c19a82a31845071e5f481c7104a1e3c60482fb800a2f040cf825505b2309417d8c210b4620340d942fb835a1aa440980051782067c5788af30b6227540d9897d0b4e16747968c1d183e0bec1d1803d098e10241e649d5800a2f04406c02d1725071e5e98be9038e2032453c097014d071e3d18799000a2f040cf82e3038e07142bb85c50006011c6118ba113aa08ac45349d5800a2f0412088a784fa2f72406c1ad114e0ac4354880d1849229e00280eb12f922960cf8241044d071e0028bc1033e0b8c17b8bd303c2071a409c2f901da0ac2407c50d09f920360028bc105b23022403c6850c01201602d81dc8df700f47af46f38de6139c37d48038f62056e40f880682b3056c0ac801e8ee3209c3b847fb8f3220943d682928eb31d6400347cb8b7e19cc2ef47c39f8e0a6a3c1c1a71e611d8e21d85448ebb1d8c3c1475b8a7e110a0dfc1a70b5e06fa351c5b50b1b069c0df43cf8b9a077402c805b0dd61b7427e435987460f3a19bc5c70c010a8e1408c1483831dc40dcc8270f5d06962dc8021834e06ea002c1a7034a001419881c1037208fc01081bf001a0cdc61282a31f2a09a45fb875b17b90cde0e081a7004206fc01d8f87175900860dc823f0382069400281a70b6a16e40108c2517ba302419b82cf17ee200c60041b983822fa40d381bb0b6a30843e181b8838306940028331034e0d640e08c010d462fdc1528c2505aa1d72152c1a71f0507061ac81a5000a0cc40d382a50b720704006803b1f2a2eb47ea8bf6854b085460f8359034a00140d38c25054a2fdc604880305b62f742c68bac854b085460f859904122f4c2e1835903be069400281a7054a0a841648bad007607042da85bb184230741d0858d17ba18140e385790f36209c3fd458d8b1a00ec0d280050662069c11e8fc9114d1d765d6803b01d607042bf82b286b3069400281a706b22f743ae8bf70f963004604880386620cd460a82f5055e0ab435480eb184a0b6c5d647cb8eba2fdc0d280050662069c60482cd059e2eb4612876181d63e523aec35917ba0694002875b866e30221acc1b5047e077c0d2800517d209a46108c0917260d645fb82c11ee60b0c1508bad1802309410482151efe2f4c60f85c3038e165c33c87a10eaf189c310c76110250d660d2800503be0cc45f481a70c4203ac5d682db059a309460086a9041208541578bd3183e0b8c1ac4621834a00140ef833117d2) (ReplayFast.packedGroup 6 0x15c22b6c5550ad915ae2aa856a899f12c426744cb8962132a214c3a708510f261d183c887970e8c1e5445f8aae117a1f0c3a507c108f60d5823c88c3155c230445d8aae1172231c55708c511962ab84648e73156439c47318ab21cc239ac5590e6900160028bc080b7016c5fb42b3835a0aca15ac1ad05690ac60d682b0855b06b415642af835a0aba5d6c1ad1e5920ae0878f4282f3156c0bc47f98ab63cda0bac55b02e905de2ad81768e67156439947378ab21cda248c51309210dee1bd901882e706040b947d18e02408a367c6cf1fb91e160d58f8c8f03020c28e818d0f02037c05e8f73027604f437690548f03147408683d91eae1bb420b4109803e3dcc084813c87ef020c0c680df017a030c7b9815f0a823d641de844081270fdc04944a38aaa0654251447f819611fa1fbc943037714540ca8bac8127024c4d981bb12850c2e08b838302f7156c0bd41bb94a222440dd8a4900ca0c2c529831b0e8e365c60280db1daa11d4237878514950c2e03285070a9a11ec2ed85670fe2208c3e8878107ee136c18d81288377224444f8519037617e425087470df213dc36686cb082e103c51a806f1f220c640ee8df11dae079c71641bb8a322944448889f06161fe4527831b204a1aec0dd8edb1be20b6476647f98a0e224479c87f110461e0418d80f320d6133682f812686172944448830b149e0c6c28c850720d213343fc875d20f10c2e529851914a2141c2a688911e721fb43f8882d104620ac3c0830b13c6156c0bf873b14aa41fc51a81171eee3d3479b8a3d01920d6c37f8a4d0c961caa83fc319020a41f67e981268617294479c87ed105a153444881030e7629541858a35063641aa185c6c306c60c2a600c103020a278c6008a34a0f70f5c27e40938126294283cc89f114603bc07e80f7024e040408189e30ab605fc060906e82d705ac2968450a0ef0f542448416a0e7032c5264f33883a10d2009c01301fd158e283854d02523fac7994093a0e626cc4488093149201941898fd30a0e1534091878110461fc42b185670a92119c23d846f1496294c3c2c785149941d620f8442a0e7143c52789b3062641ac1974fd381de03cc7e950718a321d1c2fc86f093b3141c35886bb149e12bc2a389d88127146418989b30a0e153444f88a3065e1b348358a4f09621aec2668fd701de03f407b8a4b0a92158c3f888230f02049c080810313c6250c2ad817f012641be05d801ea0d7141c2a68f3901e61fb43f8882d104620ac3c0812709ba040c4f1894302fe30047bb906b14a941b6063815706fa156c0bf8176980315641c38c00a0d740ec51e50698a0e15342b185670a92119c52583b91fae419e38c8446a0771bfc81f8729146a045c81d502589621afc81250658c521b4a831c55707aa13f2830c2d505ba379205dc55b017512462aa84910ad9417e0828a34a0bb16bc300505b821e050282cc7cf07e5283e0858a0ea0af15342b1505589f2105a829c553020605b25d6c5551759414638287030b25413e2a18720a09b208c3e8504b865e3b32824c59317a61b1c37850438c62410a823c509025141160328944a08718a42c9418582160614041813c934f1cf44d34a6188d22982820c82d0aa220ac3944fc98e8e3f2281fc6ff0aa20d7c361872882ab055426a84d3069940f636683270df13f4e2668a4e8adf19fc227861d1fa512fe25784be8313156c28b81890add40ee2ad835b018e05e2264c4c91fae0efc32150398c1a1b4a81bc3d307ed40d628784cca0671be42e584fca0631cec817c6c90de9407e3a3901e9e6b154c8158f3514aa0d6c811475f88f211ec2398a4b14923d4c5264007800e1fac3af481b8e0e206a3e3c5530f8d40b6081812690370dfc40d502b8aa60d8c79a47d7905a1f5a095c5c70ccd048e09584d50245206e2ac881a899b12c42664fd789623f5a4eac4b113a9206e39e86570e69206640d8818a05313a427d86f4a04f1b2c2f386f0a04b0efc26450238ab21cec3648732a03f1c8c80f86f4899b1aec26650218e8e1a7280fc6310c523f9a80ec6850de1406e3a38f8aa0270d841a6c55106990dc61b89012a033156c08b815702f5405e3588fe48f0b107c31a844286171e14415816d0a5e1ca2184c30909f60c2a80ac10318390d361a6816ca0271b54328c5590e8219427bbc55b1eed40467ac815e80ef01dc035801ea01f1d3c1cf4f7d89623df23e0c8290f811ee641687b8a01b197436947e1905a1f8426f46d38d9e1b4c2c9500b8c1a16c43214f7f8a5e3dfa804c4b101f61444266449d8aaa1274289856aa00f0afc6ae47d990361f62802c6351e7b126c22144a3894615c2507c55b07023cf2448c8910e96283a801c0f3024905ce0a681728abf141423d855e9ef71c1c1bc834f06a20a9c7bd50018b9a18027c3c4b11f0d3ffe01a806b1ffb3d640b14939819a007a448ca0f1122064c49c4ffb8e061c727fcc6cd0de93dd62ad83691e791f1e7ba81030ff205b43c6c7c70f193fde6c78d9f05a6357a7fac4990ad922464488ff382c6150c38e4ff185b2378a7f7c2f30f7b208c3de4fed824e3fae3f88fe990461e027f3c6cb0d8e164a7f2c7070e393f8e0a981629e77156c085837d1e753f86082835d1fc10dde2ac83771e6d3f0e7e187849fc3141c2a6814b1e6205b27efc70b0e12164a7eec4b50e12))) (q (q (ReplayFast.packedGroup 6 0xea405b8025149629247ea84410192037c526841b01661142323c9b30a0e001c6c98827149e40d43239078904f26cc283854701e615847f583ac904b1c0439a481f839a0a3a3f3c1cd06211f4e0e98fbc8d8b008c3624759839a0882362c8a70eea1ecc14946a58c3208f2324c03f1eb9191e7f487f1076515e67b787ed0765133620e844e877f13dc37b43b18a1e1bcc7e68fd90bea05221d7cf3520561c0452a43ad812626cc18983250999052601e83ca81930f441e98a4d0192107c22f40b787520eac0128a48816b10e42a240638c96113a012c5ff0825001e4d9817f032a278c52881030a0e02dc06d8025149e001c3ac4025816e036c4d9819514a2141c0bf89e30206024c2878063149615247a587f11fd202d44d98a4b0a923d2c3f88fe90a0e3e8c04989b30bfe0efc1e08fb10049018e28780b701b626cc0ca8a510a0e024c24a8483149229341e983b30fe241347f48063016b3f3426586bd01fa41e47d88313062e086c0e68a3480c726cc283809307520f141e183f31f62175c012c223062641e481a40079366141c52785471e961fb43f787f10bca3fa40308a4b00c6001c4148a48800f1f5c7b784af1366040c2a9809303be228444e83e30942122428c85ff082a294c52683d1083a05ac3f0844f008602d401284bf0982049c1d783b10d4a001a031ca4f13660ea441340619366151c7a587f310321fc47f487ef0bca1fb43eb8f6f095e141c08185531142227424a8483093629245268a5300c2018c1e9816b0fc202d407884bf0982049c1d483ad07da1a942b780078c92192c32385790d8a1f9c17580070292414a05bc9b3032a2944283817f13c6040c04980b7103e143c3e98a4b0a923d2c2b187f11fd2049407782d11fb2132c00286bd007202141e547d393660654528817f13c6040c28787d30a0e024c44f88a3105a03540368079010a2094265844101ee108c00f47d38a0e1f4c3ae8fd3024920961d48a49104a0fd422183d3083e2932416c19514a205fc4f180931eda17ec4ec481f93660654528850702fe278c0818a4f0eb3151c7a587f11fd2400a329c7950eea02c205bc9b3032a2944283817f13c6024c02f882d0bf602dc527850f13b2292c2a48f4b0fda1fbc3f887d70faa3fa440f86531f9a132c35e80fd20f23ec418982228ca7292428780930bf626cc081889f11463eb43ac8223149a0c4c83c8fd90b6e1ad437286a10ca61a7a40fc50f103d27662878093113e228c4ec8fcd0996110435a86bd01fa03dc21084231f62164c00f81d7043d2766070850f1366141c081809307720f141e18a491f62088c18989d90efa41f24ecc75920e502de4d98507016d20b602f89b3032a2944283817f13c6040c529882d0a1e3d8c1d987ef0fe217947f48f6d1f7227647e64fb99366141c7d1c50f012626cc35d8fd3206a049c07e8313062e0f2c51a85f51f3f1b3437b4f6d832a29444d9850714a60ecc3f68f63149205fc4f181031eda1d647ea8a4c9edb0f0c0ca8a5114a63d8c524850f096226cc283817f13c6040c44f88a30fda1fc47f48759149a155c20f84430d763f4c81a812702ba1d8c18983170e2a414451a86d70de91d663eb8f6f07a61d627b1c50f012626cc2ff90770826105c52683a907720f445258549083a3d2c3f687ef0fae1f5422784350c96187452a86bb184b1c0439d871a905b26cc2838a4f016f151c7a587ed0fde3dbc3eb85e5016e29241f28a4b10530eac413c0f3097d0f964d980b71492017c08180f1097e0ea41f28fd5149a1d660b580b301c103c607989b2816f017c4d981030126077c450889d07c614642ff9077082e104c52683d1075205ac25f80b5016e009601280f100d21d643b3482594920ea401c85b307ea0f2c1e883d30876117c5264823806a00e4265482180a213f240fc417082641dc1e883a907722934525841d08d610d4227861d0c8a1a6a40ac113003d15be2a7856e901700f47d1416b8a9e05aa264c4b1099120060c68ffe8ca7183432947ff80123e7a3fec54718491fde16d90608367169c0d943b78b420eda3f5c1eb1ec51fa60f98f6c8347068c7dc456783461ff20e2c1a103890ece2a68566839306840e4422b834608aa113c1a3044d08a60d1822887430e841d943b587420ed2261c4af098511462a78450898312bc26044bd895e12f2262c4af098915962a685648e53154439441718aa605c20b7c55302dd1cae2a8872a8e4f1544393472f8aa21cba22ac54f08a9113e2a7844e88a7153c22947e58fee1f923b4c81f0ed11d6641387588f93209c3e44791904e1e4226fc82309bd1f8e41487e28fab20a43ea47b790521eda298c82d0a611f163e2880a8f9b1f143e6477b8fd61dea3b5c7eb0ed51b1640a86c48ef320943bc46c590421b122bcc7ff0af11f9e40085788a631f9c29847e38fd214c226fc7e309bd1f963f284de9f2b1bfc0a590129f1b170c0e5c1a10395157e2a6855e9e9b041c0b6c55302d93d2e28385618a9a15827a2c50d1fad3d0e0a6817d021605d2396c5510e593cde2aa8ff49e5b147481e41858a36061209fc327027d3b5e0d68f449743156c5d04af189622bc23d1c1a30f450f3e19283ce8183156c0604d978ab63d325fbc1ad1f292f062ac8f4a878f0e8c1e343cd87460f32357c4b50d5d06f60d381bc83bb06a40ee45718aaa) (ReplayFast.packedGroup 6 0x1c28e8747113e228c07a80f91fca407c51e832d026a0c9c4488f93146a0ab41508bfb1bc607dc73840f181e2130252ac3cd0b66110a529c17b019a033c00f480b949e01f4524880b14960eac528854709fe11d42b087ef0bca12f435887ed1f761af404980070a3a1d1c09f8a35105228f481f8a550e021b24398901d0e35202e049807d1492294431a880b08ce11bc83a8a4c9017024c35e8a51149e151c27f85610fda3eec003889f114604fc5298a350c9a295481f880a94a718d40038747027e1c6c51a87070e0228f481f8a5492873ef4390448189023d1a2b7c1cf00b9024e35e8a5100fa29245298093128603bc2b740bb821602ec0608f728adf293c27f85470abe1fbc2f284bf0756292c1d487f310321fb43eb847b000e3f5452683d3204a15bc22a85db0166224404080dca04b19143258a5513c71cec38083af8d921cc2049ca53149e151c2af87ed1f763dbc00383af13c6024c7a143af800e04fc51a83af0296202e4148a3c8f030a9c357442789ca13e40a0411f8bea164a074c5bb06b101f608f8a51084e202c003807d00e603a409a87809017001c09c8781913e228c2fc87470de63e2435986b90d9641442c986290e3d1d7e27d81428cc31f643f94427949e1af4330875f0f02119c00380ef0a36151c27f889f114617e4213841507520322213c0f909ee13ac27883d907ae41c47b98f590d722f4c82884268f03001c28d87808fff11ac26647818bf2105c20984f70df641c23afc6bd000e1d7c25089428cc3001c44f863509261e042fc86608f03124c3afc51b027a13e42fc84168d7b001c0c689428cc3104c3ff80f50776202a32ec35d02963d321fbc14d02c504260868108823f293c528811f12850616330865d17a5047e1fb8007031a020c4158a3514a6047c28d854709fe227c45185610fda1fbc7b78fbb0bca061407784c10d62409452a903f0ebe28f45268fe509121e020c2c007031a020c4158a350a3604f44148185020228f44f1835d02961af40b850258e761c04364871b0de21cc42d48ba18c1a190a3afc0070c961b0c81f872d147a0d6c1b18ba113c50fde003889f11460fda08fc007031a227c45184730ebe11e45268a4b018a02fc7b9811e87ef12541fb5023809e08720bac38702e9406629f8720a0271f64419872ca0230d8482950038aa2041436187e5106a1c9a7ffc65908b93fd60a68117070605d27eec1171b2d3f5e1d480ef09953f4e26d81289f7b14fc2224fb98d9a1be27d1c5ff0bea0f2a7b1c1530e0e3d8a7bfc14b10593dde025808a9edb41442a24f638e3e1c742a285b10c22190a7aec4f70df13d562eb84148fcf0e0c3f34f378a561c9a79acf6f1f76344e7bf902a8dab1cfc38086d5070a1cca600c50b0ad52ec601a808a8f9f1f3c25e4007800e250a5d4c50f206a1aec0778fcd024a0ea426d83f4902b409c828871c8ae3108c220447f80720f22049c38907060df452a8a35207e28f2003c00708ce024c23f8a4b17523d9c2b88a490e9a11dc52944918232205223fc093000e119c5d485710e9a3cdc27284911492294c238847f14992ea60ca809293b314543a8856a936714543a4856a91433d141dc906687cb3d5425e411f9faa057c1de8f5881272944003846701260f9452985fb0e8e1a8431a8a4b08ea11ac524811f14990f9623d84731492293404283e4904f3efc82b43e58a3217fc83b411f810a146483b40f18bca1fbc82b40c9897e17943f78560804b152c1d59059097d001e01280071e5d0186088801e804b294407889b3004a0efc3f88fe90a0e001c030805f01ae0f940924061819226cc2838007113e228c0308a4f01fa03dc1df87f11fd241e418b8a351142278c08f81030249047e451889f000e03f407b89b30a0e00941df87f11fd241e418b8a351142278c04987ed0fae3dbc287811f13b2209c35d8fa31f99209e28784890bfe0f3c52684c7082a0f4441349d9892a120c5248a4d07a6209a450c0c1022e41ba413c16b0d7b02cc06e43bf8a0e0eca030c9b30a0e009400380930a8e209c2b087ed0fde1fc47dd85e51fd2130425f86b107520efc52483ab1496120c24d8a4d14a61af40928025000e018406e80c713c51af608084dd020630044f18a550ff2192c1ad872c8193001c049889f114622844ec80c9000e2ea44d98507004a024c2a385610fde179426084bf0d620ea41df8a490756292c0af814d00c2278a1dfc5190bfe0eb61df8414819326cc2838093064a0eb451a877d020a3dbc06486bc81e303bc07889d9a06a293a35ec00702bd0f9608081031b2e278a064c14702a6053451e89e306ba05b2012c0071e5e27640038d13004a293c06489b301fa0c5c51a86cd07ca1af47d88d650596366a1f2c50f062636b47e686f705a616b47d88d6481d3227c4519010816f16dc1e5402594a200944ec85471366141c2a680070126227c4518bb10ac2344c03680790fda1fc47dd8fe9024a040426e8105020628d44f18f77017628f400f80e9207605d41c38a54804b29442a389b30a0e1584049805f13b21fbc2f284bf016e292c3f687d71ede001c01283e513c527660648007012626cc44f88a301de04845d888a180da01e480840c9800e032444ec5150ad920b637f835d069920a60a981608c8f15847aa84c08193191c52840258fda1fbc3eb85e5097e)) (q (ReplayFast.packedGroup 6 0x448e0168f2a9f6b181c14b8fb504554486023912081570a5c0e080aaa243170c88fc2971f8f3f1c0e4511d8ae615dc311511b813208aa88cd1191a720b5c6ee511985820afc68e4ad586e62b5256dc18f02cd11461e9846f08a12b560c590c095a32b54568846f15b5445e076830505612b3623c8acc959f11b42388ace959b11cc23d8acc95ab11ac23a8ad4a22b035c25651138a1e1aec7e643ad8a320eb2888c5a90b621bc2809c505076520ce239864b0fb21c9c26984d90ac2198422747d9906620d43ec87f5089e13442b040638c96018c3619012a21f32146e682651d0517d62fa86f6a21b00e42d6840b0795442e30985b504d2190a884c26921e9441e07d84caa20b20643f951038b6616dc39150f7a1ee07e40f68205176943de87b81ff03ce2f2a633cc6722063a2287bd0f7176d440e6ed8261192944066ec82611925319e6338dff04ae32d2633c25504b6319a6e4cdc91bf232b412b8e809b933724646825518bd3726130825b1ba5371e31d871e849b00d4047424b8496371c63a824d18b1371e1298dc6849732bc6fd824b1cc50926124824f04c23722124cc7b0492318287fc1e703da373287ec15d0a89191e27f8646a11b13fc84650fb9bee32ac12b8e7e9b8f09946e350f9848a325a87bc1f31b6d36466c882b91ac143d62da8020a1e742bc7954921924e11e449050f183020fda877c5490ac142ce23c8560a0e700ec2674939807600fc26547f9a0e6415a08acf3f0e3d044608890b30ff205340bb80fd022a24e2876c1d10ba943ae212801e93ab14344ea50e98c2210a2873c0fd02cd439606180dca1c7073c14347378da61cda05ec0bd0186007a870c151029e437e03c806d003d40367ef87358e66403439a50dd8c92087a86dc50720ad05e60c58178a1b31bfc82050d784ee087a151c59d1e560a8c0e450ad810a42b2858d0d721620b141608d5ea1af34346c382d71ab53e2e3a78f8a81e3151c07850d589420392088c1110ff1434e0c9839aa1a3064c41450cf8c821c7a866c5e100d2432e3b58808a193116c25450c788d6431620e8452a18718dc38f4061822a0182031c477083a0f4c03150c1818e05da0bcc373018e05e285fc6450e6142f60698176a177162432150b9829e10a42a2482d8d8620b285bc3750e6d42d60a78160a16705340b050b19a220afc68550af8f261dca856c5fd0942104a6e2c63704e109066e28241215a391c1308c6e8483090412b825518e942b6124824b190937168568dcd18aa093c6e250ada15a314c12d8dc6a15b09141218c58a157039c08d4e4f9d0e324c1278e4e8027002400950a98076429e2dc8fb0a14b002c00b80fea02b151c80a508ba116049a798c1031e62414a851c03d06b11136226872ea133152c26045cb8b96172427e4ff18a8e13027c0c3571d7d3b0e2d58f809c2b38547618ff11d7d3b0e16182c71bfd385670a8ec31e05425e84a9098a08341042b05095a12a0b0c84b50999b3e42646c5507182a641c2850c707069d427e1d584be8d571aac5d6509d8d522eb284dc09b044d426615f8d68a12f0b646ad50959b0e0b1c6af50938a4614841a64ec3857e3b0a848c22f06a508de11b85929d7734ec25d8eba9fdf40fc361835f1fde20c27dacfb50f5d2bc60438323021e3d5a1e0c3c101fa2bc2847c6210c4541a619086cd20d1410682087eca11b3f0c7bf443f8c6a10fa822d0451121422e7f487f11e71422628c85f9081d421e24d80e0a10b0c741cb4ff986423fe2841c365072d3e062d48722983b03cc18b8c1c825304947c0812905760cf2840c3210e9640f283fc0f320fb0c5c09350798cba291a83acf3920e73cd43f6507186ce0d3a837cbad02c941ae1d385448caf195c39b4bc18cae2f02813c321204d41a63a98f88a07b0d9c1cb4f7f8a8e15822fbc007032e001c2fb8f7ea07703bc81cc15302c940be1ba86650e6d40962e38fdea03b1ccc39b902f0df21c2c38485c70b56164a7a3c14b0fda3dbc7a64d13820603cc18b8127183a1df42918f6f205525063df87bd0f1619464188d128bef001c328901d000e17dc81d47dd82960d8437f81548bef001c2fb87dc915f073410e407f80fe007a3eec7dd1e8d17de45780068be317c42fb8592915f1ac40c98f471e721fb47b789410e963f92328d01d115e22cc4588650915f22bc42e885f0ca122be81287dd115b22bc456865186ea3f2c38087410e3e16c432890390e6940963588fcb8e823f2a4a0d025207a40444a050678c1a164a832c38d0fa140be3a2902ea0c3002c7ce505f9f320e8282cc5ff0df1415611d8350a023052c808503d8326254281dc1931231409e1b68396a04b064c0c0892aa03f07dc73c501da03a26d42838a68a03b140c27f89b69eff064c4a64f478326252a32fc5fb0de5196e32f865b0b2539c62d983ca87c30f8427e46bd820e3dfa003c6bd1e5e001a5fdc5b7078d29462118444949f03ec81a4a4b8e1a1ce203ec4f7082d001e003807d01f6292a526c3d508b9292e81a807c9493043409e4a3d8fea159251ac63120c9228e31a849b0d41202e2a0844289030f4c26640938a3a17ec19686f880fb024c03e8a510902202a44fc54709fe11d41d580c8818b031400f448181de2924527854709fe227c35886b9098217943f7856108de11d45268a4b0c6a120401e83cc913f) (ReplayFast.packedGroup 6 0x190a910c5b30b52103a90fc7710ecd48763f187868f9f10743e7521b834201143cc4a358a8205924d3c6bf0c7a1c8239ec7010e7a28d44d3521989122c2a90bc1510a89485654a83611591484e2a181649bdf3b2c16b8deea23344646f28eaf058a3502908c5d103b9483e18883090da20aca86ac08321a903a601f80e8a41b0f2401e8166a41700ec2c6494192820d8c17952099cee0b646e542b5829e0ad2903c0850441481601d91eaa40703ac15952018dae1b4479f46578cae01d411151ff8e0a08f28fec151047942ee2bf90baa3f7184c11e51f980da074c10d51f7834e06ac13551f5857e37ba550caa106c20d745454aa195420d8c53950b1a1621c7275bc2c11d6d47ce73982c11cd147c601d80fea3df073c10f495d92ba0d841b189528113012c044411386120c4408982b2860f07641884305860e0c1427e50b197ee42c28f6c46b21dd47ae2da8fb0818b1d3c8f340bf817e03128f4c1d504413df62dc858c899f3df426751e786ce434a328c7890ca10f761ee8464a3cb0e346d051e3845e0a328f0c22f0511477e04e828ea3bb064c0b346578cae088a8dbc1930e9e4622811c193201d121e24391b68caf408c045437586ea195a51aca350e3d476e2358abca3b316cc85143e588ea0eac1f28560a3af118423283d50959133e7d684ce8eb30db48eb431d863a1d628ebc1930729132628684c8a3ab152486d51d39fd6436a8e8c4e709d245da8e7c1031f2942fe36090bea123054c3839090a39b03dc07e801ea397054c1bc8f508ad33bfc2b48eeea3930dfc38691c782a63d3a8e2c15102c5470e1d284b309f942e600b84b721713e1e7c38ea70d263aaa7c3c6970d2a3a8a05bd1070a2202dc7c3410989d204228e0cc93097630e22b7c0c307b215ba8dfd0f5004216e438d442582a2109405251bd835a06a418751bb8a86058a4c4ce7d1d0e12ec699487d88f211b44c4433d905e1f0419e47cf895e152c3f143f38f9e0fca43dc87b10fa007a09ec10d00e604f28dcc0fb02cd46de32c8b0a804b03cc012509f8a96427a7c7c2651f1d46d60c68f82a24307b489040bb82fe02ea012c50100494636194918ca34f44dc5935175848a446a568cacd15a12b3e2398acea25b07f489646478a8e191a897c2d5225d16de2ac91a6836716dc8ba4175822e05d20cfc19f03650ede01783b6a36703cc283854709821f6c7b79052819313fc2a380c89eeb042c7ba51b18a16132a8d7c1910a2d03060bf80c0a1d7118c23083dd21d546b60a6817d02c13dd60c38f74901f12c440751ab88de0f4c2274f67832a3d9a8d4c41d08a1469e25983a50a3a1b2427e48338dfe20ca860c17f029a430256ac14d15a9469612d88aaa347032c25251a18326467e3a5839ea33b064c1cf519b87460e9c24d8440a333143c7e648b58a163f32455c8ab1172192c45a5197892a45fa8cac3a3074e111278ac55723093c4e7898e990cde3c528c9c495088146460b1917d8a861c7a5eac4a122fd1fae87b917d0fd637040fb8bd4a31f0e8c1d2851b082905b61b0872909ba05b28c6c5fb0441462e0d7824b04c609221a2c3450a8946261b6839aa30f1c1c38f5185874e12cc8c1c1530e0e151221fc467211210fc47dc8fb08d611d447e48fb91fe11bc47d443f87460e9c21f51078a22441a8c0c7010ab20e9c259814d0a8945fe1d183a50106146c208517da1ee2fac6e981e51c4142261d183a5211145ee28784caa2f3147425983a50d9a043c27e4ebb859e0af475d508da11a05b28bbc1cd06f20c428bac4c7079945ce35d8fe4823f17bc08f4fbf9f7e40fa3e3c5210a5e1f1a8b8c18f0bed45be1b18361146545b632a864f0b25447e21e8fac965f0734187495d92ce0d744ae4b0f961e09845974b61835a06ac1a947e9808e447a0d0c1a10fd12bb65768b60a2cb15243ee4b2789e6138c8b24afb964e2c0c583825515f52c9e8b68b2104b62c9a8b6c25704c22d7a8b5c14b20a545862d79160a2cb1c6437b5161842e3ed601b81bc96b708448b24b2d80d22c8e3b587948b07160c3214af7848a3ed2576caed15ee07dc5964aed83f24582575c5cf03b92b9e5768ae7164207ec5754ae7840207d45734aed96b62c8c0fb8aeca2d300bc4534b6196422bac0ff8b60967315642ad8b392296459e8a38a06967315642ad89f115062cde1b08a7096372c6c5ad8b2103c62cda58dd167163607d459c516783d2078459151658b9a458e02781dca2c30814573515f8c06188a59ed15f22c22c6c0fc8b3ca2c307b40f08b2ca2bf2c845b081e7166d1af636186bca2bb0f8c21584a4a2b719cc14a515987c612928abc505154d42be85780a6a2ab1dd445351538a6e14d42ac855b21220e2a8a8c775014d453e2a387dca29b0d84513514b86c60d7c4fb5149808a44d28a3c35d153145161738fa8a287026c11551418c0e08aa89fc6730b7e178289ec343071544ee0239134a273011c0e451378b8e155c2ac860d0d0a199a7e3c0031f8d44d62e281c8a26718bc2c95131808e170c0e44f7f8fda2d9e27f8f7e85e30bc45b38b5b03f22c8a28bc5171ebd44be16682d11bf90bc61788b6103fa2c82178c1f504062cb2177c2f109ba0bba896c1f903fe2f82895c5190a3a023a894c02f07423e640545127804e3caa892c74f22153e3e2d191231f1e188a7dac0991f69)))) (q (q (ReplayFast.packedGroup 6 0x36e20bbc14d02ed098e13187f504aa095c65747f584c6323c130910e84c7098c132825919091dfe3fa877f18aa099c887477f84ba1dfa3facdd518c2096c6fd43e18ba20f8239fc7010e7e1c7228fc14d09a305fc0b14455a4261c7a227c817103a1f5c3fa85650766147c268844e88a7115422984d91e6d1c3638687309fe30fb41d04d4584d247aa6a0c329073d34766a08d4505b234721eec00d0565034606883dc9fdb043c366832723793db61c287d09ebb014c85545798af245aa2b7c0850add37b627f8ff08f03064c7f146d18da21e02689c501213d32967b8906e98b3439c7fe4b7f8a06344a1bac6c90e8a0dd25b8c5ed0de12c9e249901b0c6a14ec29a853f0a861c8c59386b91ed922be2878b708fa70ee4889431d86da22bc18e87d3006e022a5b8c74b0d763fe2594c4e51eb905b60a58fbb1ede1bfc0b641d586fe07540c6818f16512d860a9870716c213b427986cb0d8e15148c28f4108422dc2594ca4f12ea212c4b784ff0a8e1fe44aa86cd16512dc65e9872096d3041c9384b29864e043c0a9870716c20de41a88311047207647b9903881e313fc16682cf01e1135626a84d321252c9e2f386a083ab07541bfc37f0fa12c3e28784fc95733fb41d94a4b86fe292a3dbc5fb0df112fe322926685bf0c9437b41d582a615740b482df1572067443389d110ca49544e7870720721edc07789cb09fe151c79c87f901e21fbc3f989bb0d62179440c86cd0f021c8425f861d0c8248141d480071faa272432584730d020a444d4832503a92ae616f928503262ae479c89229573064c3f785e512461d2c27f926e94f709b4351826a8eff097c62c441f8d961be216fc1530a0e495481c80ef05be064c3838b610f6e087420f8ac51e7203c43f886b11fd21c848168641240a0c4c18b831b1506289c366878103a9107e0a9925520720b7c0c987070f6e03bc53d91cb0d9a0d340a981930e0e1edc10e8b6101de141c081800725062ae47f287210f023d0420f812724863fa41ad87f1069e3ce41d980eb1586119c23d80ff154e00d401e85ed0825107e38387210c561b343c08b610a0e0c4c18d877f164e07540788a2505a60b3c5928545083e10e450f84731bed2ae638392830326001c0a987b7043a2d84077850702061ac43598b0f01e21c7c5618b27024e490c7f4835b0fe20d3c1d980eb08e603fc55c803d1fa92c9e189831b03aa288210ec01d001e03fa0eac62b1e82047c0ea821c961f064c07785070d621ae438c86e10dca03c45878a21063606c462b8de504ce37b2587c22301b600d404283cd088d29ee283927d0a8e3ce43f785e51fe21ac4390861d24e51ede25886bb22263d14390843d0c821d8c90285571c122dfc5b482d916511dfe2ab84f30e0e0c4c18d91a7164e1dfc3db8781023e28943258a1e8f6f29ec3258a808eff2c3c5b842e181d647c216fc1690aba067481c928705be1c1c3a590ce85bf05a42ae819d01de141c08181530bee1c1c3a58fe50d621acc838812724861dfc1ad87b7069e0a7c5d682e105be0c841308ca4a0e31c1c3a58fe50d660c4c838908317594a260e88220a50f05a42ae819d250b1d2c8b94feb9fd60492941d0a9240a1c82940cdcb0726376a93fc22f04d949f653e834d158949ee3838f8aa4f316bc1069000a4ef1ac43fe45238efa3fa47b787f10a454956383901a87bb107c1ee4e09a4aa3824555525588f6495293ac7f50f16148e86d852320a50d36283810306c61b0c3fc87c70a460d32939c5070206436c3fc87ef0fe21fcc53e8a810bca3fa440c84bf205a04941d4831300be3f5453d84730c9619fc2eb83ed075a29da938c6c3069949b62878fd8947b28f441a51d589fe49b27e1cfc323a9488e0a99222a0d712cc8354e51849e3942937d0391fca03bc936c6b11fe149ae7ac8544a4d349a44b44323821e0c8c597526988f625ca933c0cb0906499620f8460a4c719043905261888e110c26390189e7b18e479e525f8c8249768278164a4b7150422252598c7e09c42dd844488fb107c23e8a4ca10b0db48425257883e190438f8723088611f4924524b81e6191a924c5430a7e49240b25015946a110271ec0f32029382623d924a983f307c70481e51c7949562398aa4a4a719141455251828a05c28edc47923b51d7e273875ea49f175c33f524d839a086a925c46f15790d662d98358a28f054c5b04f67966e451c5414a559ece29526b9cd6b03c235ca52ac49902c6150452a5249888a06ce01e81b283a7074c02e524788f60eca922c7ed2025490e798902d0a46474a920c3d320261fb43eb87fea3c70de48f1523f80763e4a7e1cfc322d548f60f59148a00b46d4802523b835a06ac1a5523984e248de01d8f7ca46b18e413852338b6616c47e64f3d8a823cf28dac54102c5441e05e80dc97271e94222480d80ae203252aca550881292624c8b928a23126c223448188d212021e2d1b50a2203ec8838151029e0f1400f80771491083e1dc850d041e01bc20852318f3a44d2917c1530a8948b610c8da8a457360c5d981f71ad52cde1b18b36903f0de440f52298df63f9228dc5b3078d04f628d818d01f60f0409e910707463d648da47e388361f8a913c79d0ee548960e6821e890b144c242856a8c37186c2144bc186fe2f02107c3a5041d1d363a690c2a4471c1c1a88f510476) (q (ReplayFast.packedGroup 6 0x35b66b68d5903ca2eba6eed1cd2069256e4ad8d129b8f00fc8394d978e9e430a68ec0c71fb92a2636490310e02278c39d86b30df21c7c306811e950f1bfc395445388a62d9a540c6c321b129d60be814d1f0527d63209186937b15343ff90bf09bd256e3ed87d70901232e322872a830b06144f148c982a63f3c8c3461781e63cc203bc07715010f1630b842880ef0f1454390f113ea256c0c98fe314ea052c3a58077137a1d5454488c90d6246cc71e835b06260e62464c1931fe50f164ad81930e961aec7f9415f8a32418a03bc07712b50426084814280ef063c0b188c9119615042a1814f02a201dc195851d23e902ee0a680bb02bd04f61e2813d016d250e32089429a0b146420b4c1fa36a11125ffc59b1fe12e465c88dbf03e6307a5c8c1af03fe307a5b0c17d1b2d0bb617681c89323341467e83ed1745263e0148b90931b0e043e849818b6e23e2409c7850c26204c11e497b89523d142554355835a06ac1aa496f896a0aca0bac14d02e92586003893b052225ca4abcf99015d24f61f691289267053444188811eb1248e28783cc914b143c2e447f79a3a1fdc6f7489385b23772429c2c31bc1214642882bd05a6377a428cde5058e3aba393c5a304ca448a18ec7d71f76133426c8726861b0c84366830c828311e42b2411386ca1d2c1cc409392de024c08989871245044e049811312ae3f8c6e3898d12de024c1b5899103020d34499411392de0c84049874b2105034e1b9839a812725bc3a5896f0126034c08786cd064237541b6830d0ec2063c09f40938126034c366896f064225841b68141039a0c44089830909d21aa43a58ff8828325bc1b689230d9a0c844298851127a0c6c0a0851902e624cc18e899106c21d2c768431d8e8a40720a0c923127a0c6c4b7836d0642450c0488bff12f6263c366896f02e61d54499898d06c211ec4c888a50e8a40bc255409392de034c19089610ea641a41ba836d13220e740498923063a24f48a1809103020c6c499836117fd024e366810f0a3a37540498311061a2fdc3b081d9001a02340a0431da0d21b3419085fb06390cf637f835f0679034e069896f0c9b0cac0c7919e81a72584449893312ae0d740a5892312de214c4288b611322371c4c690530a0e3dbc3f680d31f96260432685492166263a6e3c75512dd2d864ab835d0296248c082831705421b0c17987bf0f1640aa449c9571246041418b89610542224c7f789909127224c4b7433d85420cf481f43af8e021cec93883ae964f055c593448b89162762593c37d1ea1252e28a874903063d7a229c4530fd9034e069896e8c570df41a745178706145a2e4c71d0de61bd42e4905081a7214c42880d30c561d2c1958dd50e461b1c3658f408c5718ac4b080d3031e49244a5816302ce150c0a7928317ee0d5c3a58ebf1bfe0ae41958ecc930f063c7f140d39246034c93989910c5625841af83611f1518ae0a990f11266058c0cb81d51319034e593898f24e626443aa898d0a0e4a1c4bd862b12c21bfc8c687ed076611cc4c3847d1ea61914395883524ea034c499462b8a322c9c4c7874b2492252c42988510e0e3f948c38b611b8e1acc31585930bda1be41898329127a46fc14881b1250235aa943cb27131e49cc4c892470fda46344b0815302c643c40ea8932a31b3eec0b6903f1f1724cc0b98956964f49cc4c8885310a218d49438747230e258437f896f1f1606040c781970e461c144998923131a0d840a5810320a6141c3c38789164e2f4c3e08fe90252017c8a181d123194a1e31a92870e8e1c8a943d249129618d40b390a904c54926429885124921d2c4b7527d82a63d42096c12d24f9492632087230e3e115435c853b0a6a14fc2a1924920a2111422181630a3210141de83f90d961be427e813324fb039c07f527393c61c0442988510e7649c60c2871ca4df18ac38f526b8b521bca933c3670479345668a8d111b3e0b546c74d15a4ce343c1678d14a4cf0b3416d8d94a28724f4032897aa17b16b41e64c538c0a450a591c23f0c85295627482ff13a918e631c844693ab20140ee805909f9092e13491608493092c124826704a2314a3d5c66f22bd1e86336915e8ae300a459180688137026c3d180b90ef61ea21e0c7a10f560724001822a841f12541e089d5077215c407b820f239929261b990bc88831264524816302ce150401e84409493292452a4517822e034c0a6817a8337066c28b4f4387063d0a4a0c6c31281378e0f281f71c490b1616292671a460b046f1526785ae0afc69f42c59bfe353c1628ebea3eb063c58b51f198260fb477551df8ce619e47944b239646067a8d3c7a50b1a16bc20a5177844e3edc7d4514580360064008819318b10dde351826d1f25061e0c3810b06ed443e1b9839ca13f1aa415750938296041c1ae8170878b06341e25071808641be01180689d97166c0d083a10f921e6a3bfc77f04f209aa3bfc03b0d4609e4136426384c61dfa75ed1df04793ad60f491449bc33b2c6f08ebd05963ad2765d06f1bfa0ae4765506f856e47d280dc18f06560e7a58bc13b028603e427784f5021a49aa58acb15162e1512713c2a1062a389a56dc0f915b53ff6366832522ed114e3eb8fbb08a515ae28a856a9e6f184c30783509bab147437a4c61806e06fa40ec1f92245205e027820b011d1fd66e58deb03da) (ReplayFast.packedGroup 6 0x1c3221fc36f109a10fc2928856907f0a3c3a98587002a40f4840832903b914960c38101108e11ac1d191130e8e024c7f286b12076191a21fc187109a11ac08088470aba0dfc42c843f0e96212a1b7c36f10960dbc1d19113012614940c3800f0b16161c2c0836b24f61d2c7f28859107e215c33389f50d62192c7d886471e020b5c709452586de0404423436fa3360dbc080852509a2234a292c18702020dbc46f847310c2216c43183a31fb6238429287d70fda2d9c88988d88a4b0f4c4358507235614ac29290030eb222ea435c6450c9623fc470486186de0404468485b86de040485888d086df0dbc3c08fe303aa220a422c6ff06be4102069c18101a520fe23988569077399c74482471dfd18e624d8638905b46c485488b487cb13fc1f2443f830e162c2c386690c96199c2548f1e873b484c38e4101887e0e740808fdb10b1040621f839d0202235c7ed891123420c4c19088cd10ea064c8ee80ef02c63f840a6888e887f0e7408088f9087e465443383a3001e0074889873b0c8223b407f91eb000e03cc6218d2304ae34da21fc43f11ca04044338187074623a488989e311da19144ad443f8202146421f44d187460e9c8c9443f8d9215643e89181070a046a1cec39d109610fc441800f002a24cc26847258fda47b221fc101073a219c46b843f11e10e76007801d00360054392839d105a2b543ac887a905b21140b9883e873b401c1ce4725873a052c0818725105a235c21f88c68e4b0c841ce88d7087e468442a443f86c2052c28390531ede1e343f68837030e2224435439d8e4a04042c58587107621b4333875315aa216c21f886106420db41ce486d82022414430843f15aa216a21fc35f0202235c437814b020e0e8c21f9113211a21b2482c101030e0c841b689050c9621cc3a9839d83260e72482c1011a3a216c1b0836d0e963c2247fc6c90e8a42da124d18b0491224e6f088eb11262142475cde1059e2142080c64d0201222e3a9901a8203040442542f3947a40fa080c8d7030e42c4080410b8746444c4454101874623c488988ed095e13fc2a3810b11ca45fc041919717aa119c8c788e911ea17fc20e889510662d9c4c088f90fda1fc4080810f0fa21c0439d87b90fae26f445f835b09b20bca085c8f10746444c476854711fe3dbc7dd810b11d6220a085c51d2166042c45f903f130123fe478846f1efe23b2475c65d0fba22fc087898091af1d540dd884a887f061c239843f10e5230e250908890d70e8c8898f3910d60eca1e4c3250791222637f864b0e5521ae21f890e8b6f0e8c889890c870f0e1c3e8436f8e0e0dba1ccc1530715061e0c388ea86df156c0ab906a861b15548c24187a05e24140c388c306421d2c1b8890b06de2224186810f205221ac358839911ae052c1b091b30b6d0e6618684f523090c3647f830d2072235a186c74b030e230c48484e31ff21ac481789050d9a0e64483836f11120c341b8890b02960d848d9818f10d524268178905030e230c3668399120e13fc1b7888911fe0dc448583a30b1e00748bc886b01e6461446b82b302960d847988ebb23650e662aa851523850dbe0c3817311850c363a5818711860c842c7801d07320acc484888906de045c1864909a05e241479789070a8e061c461874b06420e6446b83710fba242a47fc74b030e230c817821d22f223f60c78b18909f085c6304187830e16de3aa8906830f00742c782e3056240bc482800f11fa242c1b588d70542061c43580ff01e60c5c68690651a71061e47e890b06d6235c8178905030e16dc444810102960d74427908c91fb40bc85f886b120a151c27f855d109e420c3f68fbb0ff240fc4448f7511ad213e21f890908f211ec47f88fd232e213a85fc90509fe422e0798105062e422a68ec18b1a3942ce366855b022e470a858c32b2341420e4828b67120d41f629d853509f941ce49c81be806316641f68030a0d3084c7be50638c0a45d2179c2a1062a0bca82cc10520f9411e3a58da0a06303bc8ea4815902a40be1d19112902b143c40a5025977a07ac6dd501d83ea389218ec64b0639403e239864b08a5401e81f88310f7a0d7c3618d889fe3170c8bb4497892e26ca7f7c1850e7d3f767978197000d3e160f18e748f6f1b3419287b69b231b342fd83250df10e261c490c09b1304141508f848f6f14543a887b68eb30c843ac4b619b2236224a3c10b16c11f9e35d91130de610141d843c9822e1b343f3413b879211fc09d45019272429a1f9c501075611a41e983f2928b251c23a894497c31b2c2f386f8979b2f845e681e1177520966c290071b1d0e661b283988333066480745ab8b562092715c3171b092ffe0148bfe8237005400e811b2385385e71581f91c2d20963648825204a1cca7e7c065208d3e6629e816294c300d407f43c9807a0f2240ad1130d76440c40a411183020dcc0884829905205842a1814f2161297687a81a50e450f8617f830107c1256e079895a94af295c2378a6094af29742358a56838f15143808614806300c40e34f8b847e19227afc0371f250bb62e1804705d93c2e2e182ec9da300e473844f789ee1bc26bac42f12ed311e6238d749aef16d43c184ce988f311c12d82451aed311e6258243188d35d66ba8c49049e35ea1f0c1d907c13abe61183ed1e1538f605b83c89bdf1464366832520b1))) (q (q (ReplayFast.packedGroup 6 0x219e320885090c7008c90d47378a321042385c015201a199a384c7090e16283439b48618da2480c38643399dc20ce475f485b835206ac14443398672399a42cc2bb1a9d05ee1418e32818f045c063817a896f12dc4b7481d9e2a00523fdca6b14ca192c53641c183820a5a3fbc25f16d91fd633786030866188a3e6c7cd03f207dc57a47cd95ca081459547c983da44c228dc1ed244e44c21acc4b109d613841ac851b0072105a323c20322b512ce3e6877701610c0e116923c856748f40f587fa8113035404441cb968e1fd458e853d0a7612d425884b709de1384159835106a60ac4171830305ea0d9459a8b4515fa207c07782e5007603fc574837702860634110819101260b3c25989711696191c1f581ca85cb14f425884b7006e03fc098816285670acc57e41bf842a06fa159c4b5096e0acc5a18b470fea2c741728ae9006e0ddc10982b716890b9625a84b705662d0c5a382e5166a1fd458e82b710b208245a242e580462d1c25a84b705662d0c3fa8b1d09621f241728b4505822164589803b065a03fa3e4c85b169a1fd458e82b710b208545a241cb967e008c42d8b4d03d601143fa8b1d034e01a43b28767045a1f240e5923d0b7a15cc5a883a1103a1fda259c7f5163a069c25a84b3096203a47d586490f4a17c4317826c90b72cfc0f580450fea2c742588f8d0f3e1dac03483e307da3eac5a548598fea2c7416082c3162648dc5a94855a46e0592429c5b90ded214601c8358909b16740f385c30bc1211e33a8296907f16a434986008feb1fd416c8b468b170fb42c547f58fea2d4a40fc53d02c91fd63fa8b450dca2d5240ec4b5096616a48334817808601a240ad11d0bbd1fde2198b4e8feb0b2c5a347d98ee202a23a6c79f0ef602e2129c243195d09463a6825318de0944642425384ce094c723474d991e39341278e828e873eb4392d2371f991c3e25885448da31fdc368912f1a3e0b4c6a6470d8e1a21446f0470d90a6224a368c7f7225e0b2c1678d208cb70f8c73843478c0e02648a48fb704550d161a383448caf1b84390461ba38232222dbc65b13c5162e0148eca8b0f1d1c40a43f38a960fca2b1c7531a81134612b881c841f134410743e58a920f9200cc01b003115861238c528a5f017c4c74525806e205a27dc03720d11336051861a890314245d444538012195a227c50724851136083894080330064830443f8a0a491a21bc50720590ef60ed831087031c3c368437f842a3df21b7c5a31e550dae6b6836f06d6355a1b7c1eb03d22f321b5c1f51add07c61b7836b0fea07a40f88dd286df0dbc70b81f503fa38821b7cdb91b6e080c6e0436b83c2079c7c2430d88d6262a178c9211249062e0108f930afa002c11e4187987a310415e8c3a82f3168c893416f888612ac1de844482033cac2b99138818b1c1c3a64015802a0404062830d108d03160dd8015802a23c400a85b70972040446e9185018a08748688854818b1d2c47e4015887e0054062906d02dd05de1c090c082df04041c488e0818b0dbc21f8015018a05bc0c3810108d6152420e83a311a2062c0bc87d902d61cb41ad911311b2114c059817682f3062c2ad84b30b0e191432588df06e61d4c0638179221e0a3c27d832914a905be21f906d002905ae235854909a613642b0866109990316080906d11a9005621f836f030e00540b5816f120211cc178890311d203143f68f350eb22302062c3b30a0e0312178c10106fe23520b7c36f087e0054080816f05e23f6c46842f186de10fc00a837f02df061c0b582f1122623d40b790b110e505be47a846b0a92153c28381031e961fb47b78fbb0eb201dc1b1902b0d8605bc294852f089a1f82178c58b0b0e199c0c3816b02020dac21b82f108d615242b287ed0fae4314059924107460e9446888f911ca3cd428c88bf0ac6187c8f1800685e316042c5846b07460e9430e8643222623e4292844f0a3a19fc2eb82f10901149646888ed10ce114c1a680b323c622fa21bc1870c9623e21b5c58b0b0e199c080852511c20dac38684370c3e49fc455470d86ce16049114437830e11ac2a485650fde1f5420e8437020223840c98d9d24fe46946c0436b8b16161c333836a8ac73c642278db10cfe036c7aa4525830e192c1b5c55d030e11ac1d183a50e96113c6d98f111e3e036c2528cd30a3210cc927841482d704040c3858b0b0e21fc446888306d6199c447864b0e9605aa178c083082905ae5c19184802b10fc1b78101030e230c3868015110e21fc442850523da1fb43eb91a90166220c1b3883e818b23a48588868802b061c080836f087e230c47d870d0a9e03144688525002a239447488f9117e0f4c282810706c61b0c8f687ed1ede1f842948f4c802b230c17881030a0e04740078581002a239447483d30a9247b43f687f11ede1f5c826816b0166207c8f18895011e06f403290370ac60dd610181fd176d0bc6461800f0b02239447488670a0a45e4087832723da3ff43f88895209a163457382f100be175c81b40c586ea1d4c46180c523ce234a062c7530a9e0f4c28280c511aa23848f687ed1ede42c4431810321a60d6c1b69053117614a436187e08e1b230c08081870c8a1c3439280c511d11c9646188fb030e031481786451186120647288ed090219845b3470d91aa234c28284810fae1c92292c6c90e86) (ReplayFast.packedGroup 6 0x2aec32286730a7e1c0c38280cb24323bec232811f0516174c59f497995522acc35d8bfb12df2b7c56048db8d621aec56088c581e6140c84c46438e02278c43a871d0c1a1acc35c864323ee16aa191cb351fb6050c191836d210a0c847708ecd118a236c1b089c10636286a46dc9d7063628c2462c9a306362772191cda103260c8c200caa11412100446289c1062e29ca462c6bd12b110064eb831715150c8e4d189f914160c3e80389f2828746bc0a1896f16ea2de428e8a03242a3b841c5810f1fda45e43668a571e5a0c9c27e86b30d72172c5e990510e3e3f440a88f7106460c3c30081d908023dcc7ad4143a35e14744f186c90e021c7c38e91110d66050c2d5909f11b6284446244a792f2129c77a4b45832a36825a1ca0516862b2a5a0cb41156d2d0e1b08a9696830d845474b3f8cea19cc77a883f1df52cd60cb8da09657064c6d04b1d8296487258cc19d1b412c4e065879522aa33da583cfaf22812c0e33c85971e1520be37f854f105e1d0a3b1c5b30ec52bfe12b8d5e8ec71d8c57f46d783d6370a1dec6d707792bfe7e8864294132bfc1c7ca09071e479257fcd8f1d9a0e447624afd86c62da257ad18716ea40cc79f4a53927601944b44a0994123b821a8c41906a123ae4278c12919339cc12b8de488c3106c2304351846e0d4222ec45d21d521ce2cb887290df0c4c475486d804e21b2434c43310dd0e0e3638868818f0e0c06344d18b3a134200cc0110031229635d88a48c2f140c30b482d80be2e4239bc711119102ee0be80ba8e6b1924416415780c2055a0a2c1450e851c2624d8fa08cc31c2439a435587aa1cda0abc15706fa0d54529456588d6431c330856495d3179c34f4ae5802a02f256fc3ab1dd51186059846095bb055c1be8f4e95ab3efc79c463f8c7e44ca558c2531d11283638087388b57199400a8a0c870b03bc93b41438ab23cb47f69179070a16ac52b410d821a050a54dd1d70951044e1908112950b32741c98cb490f7052c37f836110f5299e2e386f894cb19c4740439586da0e5252fcecd1a9e216416a8a5997ee3c0a52bc3270d9a375252ac27d01c128f63a5902694130e4c6cc48538b5e214a4fac4650029274e317823304d926f6364873893033a241c98d7a92b72ac44ad8a09030226f44adc95b031e256c4c08a85131f0c7c8cf482b900220aa4c0c98f1536260435e8ade92b7262c4e9895b15ba260456f898f15360d843a5834d1b4e0db454249bd87ee28224c7cfe31562262e0c9809293033f6c558496f831e36824adc1bb0125250626683448e870d8444444cf92721d0c7be84ce92672f4c39148fb9a6239dc1648e688333066447d825504ae32ca47dd1011d0d06666fe8dd904b63192009c01306560662009c8fb0025216649982b710b124ce75f82cd1a7d24266b58d8d213e3b5c6da82dd1a2d23668f590a70e45228e02285c3219902863e1913080274774050890904821d3c46c88a3236e408c0c9816321e214f429b8543029e1c7437d911306521ba400980ff112242ac01a92110fd5248627284e70ba9244e61c8b8b0242320a488c70706a5243e1298e891ca23252484c9090652408a486ce4b191a093c740490b9cfa32241278e4892131d3c52e480390060a6a483c24504b63982480c3ed10d5094e1298e6704b631fa46cc90111b2064c8b080e491b302848db874f0482241c448819311b1241e81189010432064c072490583c238b20f1c1e32039240e4818df11bb608045e44903920630140fa8bf2920707ec80f48d991b22d6c915445d874a0e9c22e801492031a4c0c9874f2321123e1d283a7002a123c7ff48ffa3fe1c7a47ec2a11c5502863a781930142464227bc4e509ed02863a7839b11f618a493380a102c523ee3a7863722fa064c0b148e583561f3a470c7cf0d311ade38186b70e3911d652b8a6714be11d452c47cf8cb200548b6454f8a9e1f3a46fce4f11be32cc1228e6491bf096c1218c7c91bb237c46e8d3091bf47cc46ec8dd059a0aec73548dd9a660adc6974253848a090c65a425184a22d7c581824f168109461288b4904b62bfa128c24504862c1a123c251048e2374122825291bb091c731825b18f5091e12e825f048e31d246ccd731b05235601b91ea91a706c41488dca8a03192428048cd94820d844f548c7848a34bc69a82bd1a61230e4618d291cb60b2472948c3918634b415d8e5691870b5415e8d268a0314047e648c18bce2f4a45fc0f3113d22ee1068fa69157054c1a8488d9156058a412c825111a224c3b08894911b2234412c825117e361c45d82cb059e356c91b8d8a917f0ae415e82b70576367c6af92371a2120966c78d85104a0b041618d0f246e365245dcd851b0e0b3468648ab8a86433a44ac8951b1e357c1688d10912b22546ae82d71a1d225616582cd1a15224e7fb889305b20b3c6ae48939b2a0b2c6b4488f8e0e498a2a0c541172522364468d1517ee00347be488d8076480c2bf858c910f3b146f9888705a60b4476f87611a91221e7628df305723ae2399c6c90e65221615f8d8c90ff21fc0fd82011ba521fe73a81f71bd521ee22e845f0c8a02cc928872e90eb1c0439d871e822f045c1c18a5287eb14248268fe91fa60fd2439c66b22bd21be2d0802f07411f663ec876690db16740ff8f2a8b0715ec2c1486b83e6218a434c6b30d5d)) (q (ReplayFast.packedGroup 6 0x942ae82b12216399c12983b71dea073c25643b7813200bc18c82270ede3bec7d280bd22823c02158ccb5005e3a24012855d1bfe319c15887950eea229c67b8319222a3bd218cc14301610ac60cf84d103be078477d8e330b52400209dccb5005e3a2477f825f0b4210cc09d866901621d5c3bb41cf81b6368209dc13b1dea32d477f84330b423a2412f802f001a00942ae84ad01ae036c0588cf702ce1dcc04b80ef1f2e44a41db85050a8e2d9c3f785e5039e130205ec5c70179073e3588722827732d477f84330b423a2412f802f001a00942ae867b045202c478087731f2e21a41f48efb0b8e04ec4278cb51d123bfc12f82710cb211d209dca6304e202f610b905c801b0ac47758fad001a304c74482b11dd63eb46ff81f718ce0e8c0e78ef5027632d40118eff02f21e543ba88a7014e33dc04c80d91cce059c90681ab007a03dc05e42b1839e3bd46098e89196a0ac477f83190cd20c8e34986891df60a6c7804319996a3a2460981cf05623bfc77a813b004600942ae84a508920c648858e6704a60264053876f1f4a1de48a08f0108b633dc02180b8863332d460980231d1237fc63381f70b4e2c4c79542dd996a008c7448dff18ce07dc2d390f301610ac677a8023004a157412f85a1086602c43b9876f0eee3e5c3bc862117fe1fd477d8f010d1a1294224845b19ee010c04b80b8839f04ec65a8c131d12009423380e101ca064c0e782b11dd63eb46ff81f7001a37fc3348467196a3bfc34e84311f1e09f43028e6685630fac2178aa2839f032c568413b9d1232d460980250aba04ec0e78ef5095a1a4c34486691df63c04102829b1dd63eb46ff8c67037306e4268429b840a2bdc733802307da166c89f88a3101238cc3b5907104ea33da0e7ccb5039e3bac7d6800d8b6639c46ff8149001a40e46a782dd14b20b120e7c3eb1ae904ee65a8c131d12009477f825f039e19a409d8ef505363bac7d68dff03ee06e40bc429b804a304c0e7825f00460ea421985a112ee02c48f887771df6188434687f51e0104ee65a8e891dfe097c218894512ee09c41f5813a827304e409a8166844f0fa4113422981623e6c3d04227885e166c89442258b2e10cc49e41cf8aba12b477a8431130a11ec4bb4143886210bc77f8ed11dd5046e21884331dea03162038eea805709f467b402580562d1401591af004a054c062811b093a024460981cf1d1208940a191af0122304c7448225112205949028c66844b07dc1128dfe82873bfc74481431121089691f8164839f46bc24e80911826054c198822f1d12399c1368633039e07dc6ff920b02c9073e11f8669039e1eb414b41cf845a3e9484d8227045233dc00185770c0e07240bd8f008237046c59a89611d11046e11781531fca215413540d38b9a4172062c02b004a034c062811b000e054c0b28c6721523f920a1c25f196904ee7d68eea81a700ac0128b7516f2034c1bc813a81a7034c5ba8b79027749f47b140d396ea2de406983e3090a25042ff8efb1ec6399c74481df02a60cc45ba8b79047e04ec77f8fd10e0e3f9484886b321720ac209dc5670cf21e9c0ad85e281a72dd45bc84a70a2a15ac7b1815316ea2de409d87071fca424435985450db6445c069413b96ea2de4383881d1fca461c39b90910d6618f48a38fe7222e2bd208dc1971a81034e22b84fc805700ac191802b01a625c2015c025005617e42008a030286046c5118d9109d23ff208dc6cd06f2054c744813b023638cc17b90a08287054c0a189cd17822b24744866916e62ddc53f81070d860c640ef85fb05363bec3d8815b0f3a178c1f18509039e089432186511f5a137c6ff85c10b3a177a0e7c0c3039e33dc3e48e32863329fc4e68a230632412a0a1c18d1f0643542e981428c873bac8f883e901b63bd2187c085215a17f486e413b9d9a3e2409d831b139904ee0c68f8302760c3a2fcc02500562cac200c97117820d9c7708935210225641b18994805700941988401047e32d4744822f1cce02640d187a90eea029c015802f1a9e48a477545d395662b041d58aa889b30d9c93e440196ea2de47b1438fa24238ca094d1f11df500960128129030636821b6cacf15a611dc56c4129804a04a4191c17f1b41089655988ef11e22aa462c920d12dd04a64b881811b4100960128129044a0db424e84a3235e1edc191891e86db3f2419fc643067d0c8e0488a53182508966d0836d031a280c7e483231d1227341128def064a25e432f4225a42a3b84511822506363b321b6cb191f920c8c52b8f2d0bf225e2191c64314050c3e559896f1551089617e811b1c65050e9068eea82533f6c0948da1031e064c8138755080104a63aa89f9141604a40c789a302860e5c1b6830e82870c841c7835f13e504a68c4839f13e60cac80389a2823707b40f081eb1df623ac6ff402582860c8c11281bb12e6174c08d86430ad6119c0dd891f020625d44b5895f06c2473c808816d0dfe052c26984d90f0e1e343be87c1106e04a43a1872b1d1225b4339848512d2294c01283250fce024a321c38b1ece3b8208dc6d50e7e1b2428a8b79213e046c7f78ebf119e0a8445e45d3837624c219fca07071627c48a58ee0844b2c643218a03139a48545598ac711de23c454a8ac9029645ac37f816d0f0e1e3474487db0f8220dc46d833f0e861cac391871d044a) (ReplayFast.packedGroup 6 0x32d401180b10ee61dbc3ce87691f4a0c3419d8efb040a0fbc837817902f50cee006826505ba3a246098301196a008c21580b10ee61e743b78fa5061a0cec733911b0aee0ed4719804503d607221dac6850b8e18342da81a70506083440383a19ea60a04385433b85ba00341328e8918260c0465a802308563bd405887730f3a1dbc7d2830d0ef209a413e8cf701c209dc02180971c663f740f5894d02f211bc05c430d996a304c7448f01247a38cc2008f011dea09a413a8cf701c24994225894886030034215843d1dd632d401480b10ee61dbc3ba879d1f2e3e943d98bff1df60c34719804503d648f478083011cce446c2bb81c8861b32d421e8eeb08561734106883f07c60e842ba911b2212399a16ec26518263a2477f8cb504be008c006842b01621ddc310876f0ee61e743ba87b31f4a418c733842b04be0b74780830184ee38cc0f5829285bb1eac91e88730b42167c7198efb1dd63c0c106803f1ef90a6e1cb800684cb304c744800d085637fc01381f704ca32d463382dd1dd602c421e87730ede1dd477a87930f3a3e943d991270ae615d44238f01090a09f413b8cf7227238ca132cc131d1237fc0fb8027001a10ac77f825906de1e543ba80b11969089e01390af10d9073e339829a817b1a3405e41b98cfa028205bc6891741029e014859b102e432c89f4055860213f2012c30d1309003665a800d07c602dc7758055004a101c01c910d1dea3bec0538d451cce0264744867d06762ac414b87b10f5a056c7d2822b0aea15dc2f040a79bfe319c05b8eeb004a443477d8cb5001a101c77a8e8903f219f40dc4025816e3bac02a8265007e3a246a28253196a003402a80b71dd6099401f8d451cce02646098e890676069c01183a307c6009477a84051df6029c3b98769039e01a42cc80411e061bec7ce402580aa304c13280b71dd600fc744833b196a00341f18227004a202477d867d0bc50cee0ef86a2804b304c65a8e89016e3bac132803f0046015400683e3004a089c3d9833b0ee61da483780450d460834719433b816211e414b4265996a304c01180b71dd600341f18dff1d12319c0fb833b1bfe3cac2d28f030df60b143548f7102c9089e011822682f3008c08dc8a7243e205a02ac0b71dd6003465a8eff00aa101c886811b1dea3bec33b81790d42261404287a482f33bec77f8ef50cee32d46ff826504e21a8453140559dfe02dc77583a3001a0f8c65a8c13004605e40d3803f01d23a2412f83b519ee0edc77a84051df6081433c8597114638cc02a8f9d239a02741368648876f304c65a800d016e3bac77f81791d12097c1da8cf70b7600fc07481a700460e8c1f1843101621dcc3b4858d0c92077c136906f013a01048e68f9c876b02dc77585bb007e32d4011800d07c6229c3b9876920e2077c2c641799826008c1f18dff04ca3a240fb817906771e54113c7750ed6029c0a1c00300d102de0068cb5016e050c01b8e8908fe3bfc23a800d016e0f8c0a18cb51d1211fc77f8227081a3bec2cd8467004a15742178e6701320cec67b80d7076e3c0433985bf22821e9c0ad85dc8677166c04c81c7085a15240178b7316ee229c3b9876f0f3a3e5c7d287c9076a08ac8a0909b1c662d9c3048f010fda0a04298833b1dc110be01b8d44844f32d477a842f047e2ac48b0910b1df61a7c113827d012e33da217c42f005e0c8c05885750b361dbc77d8fa50496121688d8e6688ff0f8c09d4433812e089a015cf010056399a0a1c0b7196a00bc00683e3004a15746ff85a702863bfc7448c6706463bd42068efb09a207e43ca87970eea1f14453913f19ee3c0406b83b78d124322191c02f063310bc82f80b0838f00bc4ab83a0828737fc01783e3023621a413284b2816f0ea400683e3196a304c74480b702763bfc0e38ab1221619a419181430825071e65a800d07c63a24609802f038e3bec102859b039e1dcc45380a719ee000c04c80691cce1db413e87c5227e3c020e7c20502b61da489f8069102e3c040bdc04502f633da0e3ccb5001a3a241f18c13016e073c233813b1dfe16d40d3802f004a2dd45b98b7716f2175c349910b1cce026405387730ede3e5c7d2911b228215d4304860b1e020e841da85c70a9213fc5b387ed0fde1fcc29885e51032051c33f816501de1304358871d0a7e41440e3848910ad073e1f1813b1dfe00bc1d48ef5082610bc05887730ede3e5c7d283a10aea446c733910b028717f4884413b805e097c21984b310d102de65a8e89005e37fc63381f7033e15c43ca800322a1003665a8e89001a04ec7758fad08fe00e48868dff18ce02dc77d802d09a21e543ba88a7063233dc77a80d71eed04ee0068e89196a04ec0e783b7006e050c23ac23f23d5115e04b87c9008e1d320a1c0370cd2050c77a86930d123bec78084570ede1dd47d287b308ea33dc0258485094f035c046448583be0a5a23ac5b50f46399c14b826903be06f222bc5bf006e00bc4538cf70096035c04681df041638cc0538fc7052d050e017814306321dcc3b78f971f4a115c77d859b07d20e8222bc68504963c04200ce67013245021dbc1cf0cd204ec65a802f001a3a246ff8c670b4e0ac43ca87970eea1f1418c8ef50d261a2477d8f0103f216fc2ef42b19bfe067c26881f503c23bec7668e3316b60bdc3738e14839f04ec65a800d1d12))))) (q (q (q (ReplayFast.packedGroup 6 0x40fa234c5cf0d3d116e27f91568863143c378442d8296185a045c50b104610b4045442f8cc643b2216c04d00a23d92200c14b105d0f064e88317862e2a0a1dbc9db229a28621dac14b02063e542698f3087430dbc8b38a82868b25d41a28930873328041b08a9286df2cdc1b7438f937e0d844ce4145828a40421b7d14b13e10db6193905a868b0d844af4339804e07fc1f78b2d10d90846108833880ab0bfc02a4025804a264a0d1c665002a06ac0d1433f95a22b5c570846915c503b607682ac867748bc40943399dda30241f68ee2861b41443578f3e86032b341b642fb806e163216ec24519550b4e28786b50de10b460a683988573058c7f191fc85632c945ae825716090a6e61f8ca9097632ca062c0c50ba90a663598ffa82f716c493540af82f602bc70c40bd817a37345f181ff1d010a0631285750c4d099638090ce84b301344104253806e3df20bdc0af02f63732126c04520dd092e28785191f5508ae2d783368143163c1d385ab014108a61698ef2844b0cc484f421184223b941f78c0684230fa41f58c0a839f071c6ef82bb1a3d071e15c82d11a7504be073812f01fd07062588b0e834709ec330419b8a16133a0c4c097044905ee0f28be2826b1ad457940b1864a3ee2015c097005502b601f8444800302b400080b08203053c07f40c589ca1bc205ec0bd177a08146fc40bd83f207dc60540afa04a07dc0f08bce814f0bdc17d40a1874a27d204ac3e3079502361f680a68057008c04a400d9d1205ec015808d1dea02bc05e80370b6a031477d867d001a08fc0de81df041638cc129827d014233da006ce89011a3bd40628efb0cfa02f4057802b02f600342158cb50202399c04c80ad0ede1dd47d287b303460a5c0ef81ed040638cc766804f15d60a0417b8338820316d401b826904fa06f467b820b071d031613280bd98ce37fc74480bd1df60034215824c817b37fc6338e89001a05ec01580af018a38cc0f0842b017a399c65a802d01621dcc3b787931f4a3cac2ba9174818b1a142e385a90c1a06a4108880705060e8205ec0af1d1200342158cb5005a02c43b987930f3a09f467b82771c66078408040af805605ec057823f11aa319a057cf01001a10ac05e80af005610bc0bd40bd9cce181c65a911b013209643d440af9bfe02bc7808e8919ee023477a8675001a10ac65a8097015a1dd43d98298815f023477a8e891e0219d4006842b015e38cc0f08cb5005a070405840af9e02003421582751cce32d40168134812b44ec91380a8811b05ec062802b006e11d401580c50b6a05ec01b81a7001a32d421e8eeb005e3a2421580951e021a2430680bd1df6166c0e78e67013202bc0e387730ede0f8c3ce8fa50456068c2bb8331011a38cc0f687c91f5233dc17180d708b63ddc00a84ab0312066c19f82850cc1023601b81a7009e082c2e7808d0502120c38541cf82f6031404a8f01017a3bec01585b5006e003465a843d1dd600bc744826904fa06f467b820b114e146c7194095805603142da817b006e003465a843d1dd600bc21c8e8908562dd45bc81351cce184c12582691df606f433981df04260a6c1a2823d012a02aa09ac099160e02ba062c02b001a32d421e8eeb02f63a2463380c50ee61e4c15840c5818a3c04015800d18ce32d421e8eeb005e10ac45380af19ee026409a40c5805600346338dff196a10f4775802f02f63a2421582b10f1e1e541168775114e02bc67b80030132399c13a8e3303c244d2015ce89001a10ac77f82dd1df619e42cb802b1dea32d412f82291e0203140e742298b2e21cc1148811000209663ba80ac826b09f473340c59dfe3a241418cf704ee399c41d813480573bfc16e8efb0b2e3a2433c802b02f600342158cb504be031412c8f010602073e71981ed0b86073c733827d224233da180c04f04162bac796852484b33bfc006817b00560b7465a80c51d12097c77d8679085621cc40886210eea1ed412c8e3303da0a5212cc037001a10ac105825919ee025c05640c582f63a2423f80c485db07b417642dd80560996427817a84b3012c25340bd881a02f2126ccb5005a194c26841cf8c0a423c1e0402b9dfe3a240158ef50cf637fc12c85a3001a10ac65a802d016208a43b987771e021e4c31087270c46078430281cf1c6504d63028f790ac100ae77f8e891bfe00342158cb504e200ac71981351df619e40fc8f8f0c06181478081cf84ee399a015c02d1d1209642d1800d085607841b7878f0f2a1e5c7d287750c42418c015413582f610346ff8e8904b2013c5ad8211112207d476682f7026a0b12015c8a70f5600aa09ac135049905ee744800d0856304c13282dd02f6073c77a8cb504a60c0477d820507de0c3467b827510c638ca186c023012e1f64838430198260034744826505ba05ec11f81cf1dea32d40118253085622ec719804503d60c04780868504fa33dc070809701521dcc3b787690ef241bc05c847108de26cc4c9430183d619d43e1923c839f08fc2da81a7001a10ac21e8eeb196a094c0148613039e3c04344827d19ee010c04b80a90ee61dbc7cb877917fe3bec2e380b9089209ec38541cf801a32d421e8eeb005210ac0e78efb117638cc02281eb247a1e6c3cf87710ed602a4033809523f61c1c38e90a91a9e04843738ecc82f70b741328c131d12003421583011dea) (q (ReplayFast.packedGroup 6 0x606009847d0a1e14041a5417381a20604077859f0a0e040c2278523024a017c093c313002611f418d800711224674093850f0a01049e44986e1044503460c08173002611f407d80ef0222167c4cc88790a0e316406890570fda1fc47dd8fe9041e1bf49418369024e04144ef84a71126425c17a8d611b320b646d244a780261aec23e4369802611f4189834b8d76224a107c59f0222004c23e80fb1332141c077872909ba1b0c287812713be1404189831b23f22242068c11110f2004c23e8c590b3e14842a489e7041e3f8c80289e513c227b421f87ed1f761cac444864501a227a20c0c181000d0c7e7f189e083031e04009847d02220c7c43c80fb13320d6c0b9818113c2401c4ef914518b2076414386a5051d0c7e1b08363000e3f8c1ca8a3282e704440d681ab10ee05cc1b0835b06950606088831f06b606040d681ab10ee0d841a5c34b11310c7e009847d01ee03f40b985a08303004c23e80fd01ee16820b9c01308fa03ec07781110b3e217443b834d0a4610dc44b83130d9a46f2088c0070222004c23e8a750bbd0446009847d000e05cc1b4923b022105ce0038173002611f418f811183020534524801502210ef635d9113029a156c25891731e921c1c3a38762863f22648038896858b0e048e884a68027004c003411386f20ef47bd4013897245c41628013063e157c2cf85470fba044c51f431f858a17c418f810f15e23d5c7af83850b3d17c62f8855f0b3e151c3ee85628be3157c2cf80f18a8e436c3f88fe901e610dc07890468ac73f8c4d8455f858a05cc4958759058b3f8c162439f8dfe1b0c2af42c5858a0e7c2cf907507ee27821cfc39f0589157e083814b0fc621ea1cfcad50b3d0b16519859f0a8e1f741fb89de8027167c2a380130abe1fbc2f2859f0e963f8c1cf8329064229741a880919c2a40c4162401387c617c430280130ea6158c0488919208a2eca009c0130be1181644585f18be2167c2a387dd148a1e044a745f1a1e227b22cfcfdd000e17c42cf89b70c0a28e44a680070326401c7f18a428c0b167c30280068b3f182c4a688b11166200430580f501f225340c688b11166441a2b2c5650b3d182e4a68609831a059a303d03508f9181630285f7072b0c841ca4605915e001a301cde705b23b3a2fcc3a30e96440c45245f19fb629ba0abc23902ad03060608c588bbf217c42e811088fb11f47ee8a6888fb11f44f5851f012511f62ef8a6d08fa28dc2f886bd148117c62ef8a6d08fa28dc1a689b50bc3261c003447d88fa17842fb8fe288fb11f42f0c007031e263a23ec5df14da290437f8169119a26d43ee927502da042c41a87ed0e5619142f0874714d61fec21f847d14b5178600385f72311177e45680068b9f173c2e94237835608da2eed261101605922b0c5611d323a8c3368ea48ac3158433b86711d5115862b08e9a8ba73c4c33a867b1e45173e339867d1e3117061218c37097631da2dfc25b049e349425d8e48870b22541c288928b63099c75545a79892312c12a8c44843b0c6c4694049843a01248d045a181962b922a9c3a31faa00521d8c5ef23d10dce2f7928886a3427c7fd82ae838f44640e382cd056e346a178c6cb14cd08763a58049072e0dcc1ad82f1147a3f6c3aa821d213e0d4435d86b101de024c3fe89590b4224d210ec553031e1d2c024839706b60bc451e87230e3a19043168703055e1bcc3868351034e00ec351811f0bfe0ec410e45a38a7614d42e590508683297c42c8340822b414408a407f8be2088c229807e8b43258c35e89948aa701248cf454f86ca22aa26cc553163a45aa20fc70d1dae1b421aac5ef083d0d4642c8a0906833adc6a342ab859a3552086c41902b2007c1a782ab06a101c6038810c85e3012481e41978a320d52024c049032647740b1814f06560ca43a58ff307361aec53084d282df037488380cb0029012687880490e9e18dc6cb87230e061b9c35c85a0821715242a3895a80930cac26c8fdb06420ca43aa874b02de01240cb84b90a1e1aec88990350d6e042c3919103007a0f2c41e809a832f24d44978937032e266c4cf82f11342246c2a484ff0d862112024c32902de1d2c3aa83211fb60cac26c8313047e012435d9113206a1e9476b8e14813718b479f8fe716e101262a9809312ba12bc2d1898312c62654492895902961bfc08185030d860d046c487bb0f7e1ef42a7878b0fca20c484980490135168e4ae84ff0a8e168c0a5861712520bc4540891a8b4724742d38952832f401c496416f8b62065c32085b10726433c92b85a30a7e05ba2d8c64102c6059c91c904e86831bfc15086c3068236222d3c92f069a259a2d2ced7216a0ab22d0c26d11ca1a621a0c7bb0f820d022cfc5a10b3e378c36b45a38e463df413845a18b3e2f240f08bd68b3f2fcc6f18dda8b3310f4138458fa07229ec01d826a8aef474c21b457583aa3f8a2b9cda1105235ac5d688848ad7141c0818feb21b5028600a80cb0141026e04d872e8acf097c73f40a18b0202822b2c6ed0fd515863358e9c89a71dfc06e43558d9641ea19fc48906a90c76236831c86030c0419f41c78596071a260c023114d0236102808c83a704640e942d38d8e0b4a09ac6c702690e0e381838283e707cc45144b38d9640ca255c5490ac9129e08f86f6890b1c4482a447f848247ec131446f904e) (ReplayFast.packedGroup 6 0x1240038637153e0d5c3a5800c8c6f2b1c3c089928c6718f404d44d5964e001a262d1cb000d130e26284d509850c464cb80930a8e1f744b2430786f20c1a066c7490e96092428e80cd158e293c39d8ac31596151c3ee9075152e01dc0a98707021e0c9c366837902260c4445586b910a6076411c85530da10336066874b140903364a380cd019e09242a991ac8c4f047c312c5f10ded188e12e8ccc858317041608d25049e30e230dc2c1186d18263a586088c1701240c982b88c1301240038c67031701240d2818a8c0f312412e8c4e8b831704640824318e1170612d824f1c8512ee25d829b8536096c1218b888977170412d824f09751706489824318e6048461b45bfa3f623fa25dce450242349214dcb8b049e2f620c5c04921ea0a6c0c5813c8537012487a8f488123237c04889890536091469584bb1cb902462df85c10c35003e00780908227003c0894157801e055a060c00f0181168e00785a280ff003c03f4115801e045211bc00f046d026e007809a821b003c086430d801e0c32302c00f2091180e007863e8bf3003c49945f7801e23022f8c00f1fcd045e00781168b6f003c2db45e1801e410a2efc00f21bd17260078a888213003c08440bf801e02fa030c00f00c116ae0078ddc8b3f003c58b4593801e43822c8c00f0e79160600792008ae7003c8e64491801e124208fc00f023d056600781588ac7003c62c4185801e06122afc00f20a1154e0078f728a43003c5e944f3801e1b4a277c00f1fbd138e0078f9c894f003c7ac4419801e1062247c00f1ec111f60078f4088e3003c79f4465801e164a00fc00f003d113e00791c51ee505ce0078172889b3a8c740826719190ebe57689d4874f01246338006874b062c0be43a3a41239ca117c22f000d08a61d182291bed0e8e16582cf1c1d0e6e1f1860080a7003c27a84ef00a605647b4801e872b221c30182cf059638021c4ce0915522aec2388ac686e349a44b843698a3a1bda156c8c306ce0b5416482ac86cf231c0c3434b89c613cc37a42c5858a0d2c75982c91db10d2e16282d505763b0219ec27501b90b166a98d3d057a350a156d0f91cd10096012887d055a11cc4c142ad90fa25fa137c00f032e2f4a136c637000d073e1ad83610fa223da0e3c1c7039d09260d581a723ee09040034247911e001a107d1c7000d02860c680a082fb43d409e41778ec21ab490140a18a3a3db40b38fe3001e278c364873b0e023b5c0c283830e3644442d5401d801e1c8c0bd85150b91006e1ab833c802b1c6409e400f82ee05f42a9851f103a0e8c889801b11ae23d447888e911062344476847916ce1fb47dd8591003605dc00a800f074e00741d280a10b4223e4232836103031bfc465417d891e05de00d884a82eb09f409e41618a2e067200dc81d0092001c007801b0b023ec423f413fa392001a09ec24701a309b400340bb84de09240034091864a0b12009c3252499001e009859f01a2001c05d89b91232206c0bb89990aea024205dc5e1000d024639d89e310ea402c7f240078026001c4218841075e2542003c0130b3e02ec09e8007117222dc523817308fa3ce43f68f6f0cba28ec2cf8013117222dc0b9847d1e721fb47b7818d105604fa003c59f027a058423e8f390fde1794003818d0b3e0dc43a08adb0b4a23640484161831a46e209ec0d1002626e40c0801301a226e44d880bb0b3e3ce43f68f6f0cba3db44d740bb81a2004c05d817d137102ee09e8013017622dc0b08876827b004c45c918110f102ee05d859f027a11f400989ef0e0205d4304413d831a147c873887910ee04f20bec389133105ce0c6817282eb03bc3fe86b114250586380859f02fa29d48d68175141e11f407792830b4a42543fe413f802603444dc813f02c228ec0a9907881a303440038371000e004c4a88193072a03420c0c47d02231aec50a40d1800e083c06890f113bd034608880d1055a06042cf850706950ab62cf8507055a0d2e845847c86571fc47f4831f820a41fa156c01301a2291c088850f0b4a1404150909711fa1b94484420f8222034410782ad08fa143c2d285010d76425a0c0c7450a1e06046d042ad8b3e3ce43f68f6f0cba004c7ed8a46841f044406880130b3e28ec51987451b42083c23e8f390fda3dbc8b5835b0735083e0098a3b0e8a143c0c0c5011ad60afc4844111823a17dc0c9801312a21aec7e540d1823a3f8c94285f68027001c009847d115e0344003801308fa143c28081110302083c189832b135e1af41b1844d1362282415f83671ac1083e003801308fa143c28081110302225444980fb213a26bc35e836313620d9c5b040d1800e004c23e811101a2167c1a688af127d06b62fc911282230444068892a83030344088801308fa167c2ae850f206a293c35d850101ee0674457874b250a0ab470a4173a1ce04f2068c0d10026181a068c0d10326001a093c7070d76444c39083cf1ce10346009847d01f604440688173024e21e443b8c590232277c803831e824f004c23e80fb01a205cc274850101de167c7f18181035a316408c804d22de049c22741ad8b3e154c44d916511510606009847d035a425c263911282e70444009847d1332217c42e8c59023226bc35e856281a30344009847d01f605cc0c08313041e26bc226829f0a1e140484b86e50d6a15ca107c321000d))) (q (q (ReplayFast.packedGroup 6 0x320c64e825518ad1e2e3398ef08ddf39fc1308dd086eb095462d42dd9cbe0b7473f42f98dde13f417c80ec840f081c1ba40718aa6147403847898076059a274c7170a89017627284e900b91e1e0b38163006a129a012c025162919762da803b0379179e1218c8c869f184c1a745b19d1216c464a446982fa0902062c65d09be179c32a84690189197635986b909461f3c57446318e4609b4318865c88d711ac79944df8e3a137c39145f78e8e09b4391871f0d721acc38285f711c11c6e26690e90175197632e8c6687e7184c59140f18e021cec07842658e7609920a0c5490281041e08383f28d5b07b4581431184920c42062c6cb018919461248624803b1d2400e41578356055a0dcc1ed03710dde1bb8240860f19d457b41278052049a08cc119060d0c7e06190e282ff140c18f40c182fe030220cc0490d590d3e38d80488483090413542a786f248ec20c834f090a0a9c2324529894e058a293c4a70a890c3631e830c89bf1c0c2f044a38bc2157c38f43f387e614a42938afc87e7154436184df0ca109c613686988337276428a849d0946125c37a8be10df21ac42eb883f07e6024c0cd826384c609c20c8c19123711e1601d8475088d1dde09e86d504811d5e31c8fab0e1511a62e684688883065422046a58d0a1a94223473994a6247a33dc1b504e1197634681648553218420f82a90e19169e32e85a704b62bfa32ec5a71af609846ac464d8e8a09a2324ccc504ba322a321c50b088d18fe0228799247911661b98520878b11641e2463384fa038a310c7730eee056c31088148c4f366c62682611ac9180e5bd8b7d09f9174e2e986750cf63ca22e9cf1d0cde3c7a1b4c32d06d1023e1f1808e8b9f381c1f68bc48b47024c4b483ab12d513be27787388af307d45f545618a3a03fa2a6d0af1e550cae43f854d03fe372a17ec32b1e950a3617e828c895b468c256454d840a21fa259c4b312e513262798a4a896725c4239896c88fb073414544718466047a17ec2fd05150f460e683250bfe481a1d9c5070af10e7e38388aa86cb180c222435f8d0644141d9431189c212d431341d387be074a14cc5610b9e19e42e941c18be207020f9c5d508c9049e2cd83ed03e503c60c2871c819f273c067874b0c86270a067c04910e2054c067874b1fca461c14c86b91646160c3098f37091e0d9465240cfa1e226942ba8648817f033c05f80f106222b0c2ba854701e62ad43fe8577113e1ac418d8aab079e2892078c0cf019a273c05f80cf0aea2ad481a854901de03f42bb81270636289205fc0cf152e033c07881691686092418885070f8e49d456589730fba05b441a85490fda1cac81a86bb156a0ecc32280f701fa3d1423380bf1c110c4606680cf139d03c654b8acb229e2b0a067c0cd019e22bc188819306be2a7407889c286bf01241ab8193208d033e06688af1fc6064c493809301e61ff43a59016819b19345ee80cd019d0d4636386cb021f157c2388720819f18dc28e824906be0d440678a57021e0c9c79686b30d72168c3b7839f06ae2a5a1cfcb7516f21c7c259847c819f01dc52780ce86a30d7c31b8a4f073e0f4403b80cf95962b0c54b82a1019e0d447c043d18492147452b810f1e5a1ae42d1871e873f0d7c31b8a4f02162b2c54b8ab5073e46b43ee8a04873f293c56182490a3a03bc1cf889f07062aac3fe86b10c661b5470a435f8c6e293c5658ac306be13fc2a380771e761fe4502439f9dae1d8452b435f9fca1ae40a988f3021e0c9c08940cf952e01dc26488f3238a1d5c55a80cf140a052c083835f0d86151c27f84af0a9a197484687870f12119c8ed84df07a20e7a067c947235a033c2a944c9831a25ca04dc7490135001e2648006847f08fc31f43a5847e0e922dfc23f0b7d05f611f817c877b08fc1de4783934e001a23fc23f08fd08de11b80068c6718cc003410d821a001a2c7c58f000d16662cc800689a7134c00340498092001a3c0cf3d000d0c361868006867708fc19d477f847e3ed215cc23f0571099613280068efb08fc4be430f847e0c3a05bc23f016d1cd611f87348c07180c003477995ba001a3b7d0cf000d1d8e11f88d88eb3274c0034583847e160a3abc88d000d140611f85008ea7219c003474d847e204a3a2c23f23f51d0e11f923e8e8308fc7d346398c72001a39ec23f14b91cde11f8d768e5f08fc5d047279286001a0d2c23f03491c6e11f92668e2f08fc8ff4711a3c2001a385d235000d1bf611f92828df708fc85346f3a4fe001a36dd25f000d1b5e92c80068dab08fc90246d3847e42ea2c0c581000d1b2684880068d7f08fc8b046ada2a6001a352c23f21e91a8611f90a88d3b3714003468d847e1e0a342c23f1f21199611f8784854b08fc1524663847e3f12330cf51000d11c623880068c5f18bc003462d8c5a001a0dac1b5000d196611f8fb084d309a400342338466001a118c231000d008611f8020837b08fc0de423d847e08f2138c271000d18f631e8006836f06dc003426b84d6001a11ac235000d190693180068a17190400344c98e061c5c319409b9802142c81a86bb22261adc32c871d0e4600f4382843d1ce2026c2644115822a001a32cd1030d7e22d226cc6490c6e06ec4b9445d8dfe136205fc0bf08b9194e81a80928c931d5431b46438092001c1ab800c8c7f3af41444637958e) (ReplayFast.packedGroup 6 0xa2a17ac68f14a90b2613a80e0858f141c55c41f389d612d40f942c5980644b45dd42a78d9a444c28782df0f490a061538280857702040498368854f3e6c0004187858a061c12f82bb11f5061e153818685870b0c668825d19690b0e12f825b1dfd0af617a913c85770af416a82bb1cdd0af669a82bd1a5d0a9e1538c9b0576328a153c2d50592325a10ec2150e81068e0d18730833709e413e8a0c8323174c7558ead0cda3a820c1c6e71679001e39180070e3905fe3b7850b1f79007628a8355003a1acc08a4161800615c20abce7b1cda0b0c746411982322ef45e382c31771046608c8bf905b22fd208cc2bf058e304208bcf4902ed03de0d381ab0175024e36f875e81171bbc645401b80362124078401b9092022c4b881170126046400d850702ae03bc0b0896901ee255482c8fe90fe210fc2c3897281ef1b340b0896902ae046400d81170126143c04589711092161c88986bb12e60dc421f87f1209a3fa42408739064a17d47cf81490bde157c3908641087a1b5407b862682c3055c077808b12e2046400d8507022e024c42485870d761f4c4b9896b028215243f88fe920b225541e7893b063615dc49880f71fe9055e08b86528233045c5278092822f045c045897109fe151c424815712be0584083c379073e08e436683270232154c81c408b9092022c245817e811721241538093013608744b682a701263cbc0c189310322006c258851512d615544ba8751093a25a41e98509020e255436687b70336022c49d84cf07c21592153cbdd022d0876424849702ff2f7404d81170125058608b816112be2f744b884ff12ea151c4aa8f3b0ff224c20b0c11717ba25c427f854702af25d44b887dd08de24c47a18954822f12e4424801b022e257c0b08157030601fc28a874912620d144ba86bd029605b44aa87db01e6185c189831b049e007449d8ec30d621acc6f78355023e130c2d1855f24dd055e0b0811712be006c4b8819d0a8e05340bf897302ae1c0439d83870e3a255435881051839055e4b88547033a006c281897508de25540ab830a82ff05840ce814d12e2006c3a38c210d6218c20b0c11712be212479789710a8e05fc4b9859102c105fe79789710a8e045c00d88490cd205fc380873b0e3a1ac435c86b30b6e12cc925417f92e2257c0b0c9750fba0fdc49841178036058408b821c82c31c1c0a9801b0a0605840c1807f0a2a1d2449889750e3a1ac435c80f316fe05fc4aa87df0eba40b4189831b12760d5415341618036140c4b8854720ae045e3f785e5022e05844b9421d9e5e25c42a3801b0a06415a0b0c01b01e6054c281817f02c2058a0bfc70702a615543a489b30e3a461c358909912d61dbc05a843920722c445ba86a104c21e620b0c01b12e206744c689751e721fc47f4817f12aa0dec0abc0b3201e058208bc74724aa3f944b586b1118903de4249035149e04440ae80fd01ee006c0ce897502ae257c803811712a905860b0896c82af1c1c3bc80ef12e20ef404987fd0d623f943a389731e721fc47f48707003618ac1be80eb073e055c01a803b02fe25541e4837b127609d42b2821c86431c6413142e58f521e82168c57d04790a963838716849f1b3428a86f884770b440b241d5835608ec2644137826e09620e3cf490d4240e20d8c00b037906b60e3911883132f8c6428e831d02339c0c48e7c831739f45f18e810b1638620c2c54f0562096c1308b1e80ff1cfc12481848037006c127892880370b9448a8839123e0d3c00d874b031606b404985470fba24748c381d500fd062e48f82e5122a006c3a582a5071a0ca4190818b122e246c0d883631c05006e00d8fe31239006e17289150296247c152874b2312006c48d434f923e1d5449242e5a1e2247a152c049123d093e41c80f0848714f412c84a68397090c0e584b101d214e412782a50a16110a152c6a1103d093e12184b1039603a4203824f034e3e2c3d2875908b1093e0e5803f096203a429d84eb09c213ec1bf84170dca10f438f424383963e2c25880e90a761902111c223160a2c3412e8b008447088c3fb8b5c8447096c1338b62839714f40b284eb09c200ec17284150bfe469a0c7c1cb031e2c141218b00831f093c1228b5c81471d3438a8c6680ff0a941b3807f224a0e5c1a7800b1a8901fe0248c6706ce0124152861307262c8c15c85a90da62bec160815d031e182c0d587150722028c11e90a101d61824111845300fe2ec22a7c7970561028e005801701461c3c07f43938e9e0e9a1b3c32903160124633804903160e4c2d342c1a42640e40b2853d0e990a96120836700921a8490982a50cc617042a7861b0092198c1b382410d42484c152825b0581198e2a7824106ce01243509213054a059c63a8e671caa1eac1c982bb1cb1153e120836700921a8490982a502ce1ddc2a787a7048630fc15d8a848a9f1ddc120836700921a8490982a505823212152c049054a153c3314777809209041b386a102ce484c127824513023a241c888ab054a23721b3c0490eee0124120873701d202444c58166855b0ab446183670f46091473782bb1ced1e8e15687a319451eae69582451a651ea6485824504b639723d3c5c119311e8e15681870576326a3d0c90b048631da2f3cc790bce32b23cccb31166615123cbcb0104aa2be23c9c7931192098412d8dca8f27)) (q (ReplayFast.packedGroup 6 0x8763a58049121e1d2c02485bf00161d8c633420d86fa2fb20c5c0290c3e071433c818a8417082c2b38caa8417099c32441eb9d36096c66241e183c2099c12d8e8a83c3329c643825d19750716656825f089906e62119216834b14642f6827e832728644ed89a914460e241d9415b87b610ba090c24901e101661ef84fd00b21752069c6e7092d02e692d8164815343fc74081e11bf100a60548029003502ae0d28f4881531d2c77f402b87c606ca014c2631d0602ac718802903d607b4606884f1ded00a60ad8cf5008e3a0c0908efd22761e6c3cf87710ed61dec01586751dde0acc6068eef02b633d40148caf01ba025c01190710ad202e41f1844901521292015c15b19ea048477e913b0f3e1dec02385c51d061fa465780970172112c777802b01a60acc60640d39d06056c67a81211dfa171429d87e88057056c67a81211dfa011c89d879f0ef632bc04b80b908963bbc224876b00521afc60680dd20e200ac2b4915c8157056c67a8e83005232bc04b821d052e064c0dc8a2901a63bdc0558c0d0a4a06346ce40ab80460fb47738fad0d0a10ac05541b9843a0a5c09e82731dba056c67a8e8302423bf40148b6b16de0824106820b039a3b2477b8c0d01c201dc046846705d60ba40dc8ee707e20f9c01f85bb072e1f8492286368327087414b8193041a07120c9c15b0242486409e8cf51dfa00a4517844b1dde125424f82b3099a0dec0c98a24852f32bc0ad8cf51d06048477e80290cea0dc4777820d01a60f8c2068c0d0e8205e210ec1211dfa3a0c01481df043a19d41b88eef1dfe034c376840d1d920804606421d83be3a0c014821d01a63bdc1028203181a3b2409c8524843b0484741815b2432087477f82b3181a08141008ef70dda3b2210ec1211dfa056c67a80291dde038c2258193157907161f1812106e23bdc74181b99006178a090c12109ce38c2090cd9d0372056c67a8e83008e0a5c06d8263027a30340f5829d02421d9411681c504f63b74173821d1d91048614e81b9052e098c2d78caf01b630340118e8303d6056c67a80470052205c03383e30456085476481210d1a352a14ec297195e036c6068e8303d6056c3628cf4852f06e40ad829d01c106e66ce8ef7052e3034741815b19ea036c0dc8eee852f3a0c0ad8cf50f921e7c3b5879b0ee207b465782630046025c838890107c63b9c7d680a9885602a20adc2f51b3a03546068caf004604f47778e8302b63b9c1f582c882b7367406a8c0d195e008c09e8e8302b60f8c164415b827a056c6ce813d04c63eb42158caf01aa30347778e8309c219d401181eb1f160a5a164c27504fa38c477e81eb0c7d056e13e8efc80530bb40ad82c900510bb61768ee702b630341e58eff1dee1a3c7418efd011a33d417ac0d91b390bb60ad802905da0b26164813c85db13a4250830282b7056c159c0db1b39056e0ad869b053b213c131415b89ce00a62748e31005230341598ee7221a3bdc74181ed0b86056c33482630d0a1fa414e42b39c620acc77b8029181a3a0c1768cf501aa035c1b1813c85db166c33482ec8567098c7188029109e303214bc0ab052e000c91887b0805300a40f58e828053056c274802905660f8c17a8ee706073eb413142f58cd2049c1f58ef707963bba014c029004e0bd2159c04502b619a4034876d0f8a0acc77b8127109a0bd677387a51bf50ace741863f09d9056e131866902b60acc60683031dee0bd4104853b1c610c0e1598c0d027a32bc74181df09d217f41068fad1c623b9c1e58eef01c20fac13e824d1dfa0c0c3b243cb8d2e3bfa17ac2b3181a04f474184e90bae088413a8cf501c2128477f8fad05ea13aa159ccaf09d2021410b8fad1dee3b9c6ce80d501b633d42198eee82b73a0c334815b181a082c10b8e311dee448414eccf501aa36720adc1b70cf63a0c0ef84e90cd20a743d8815b07963bdc1598efe87970f2c2f1453b9dee049c7c58ee689db3bf43458efe87970f8c1f683cb1dcd13ae773808d1df913a613181a709d218e43c0803f0b7616340b2870909d6021403685730ead13ae21584e9195e3a0c00087730ed218e401f85bb0b1a077c09e849b1dde3bfc6069087056609d477b8e3107de0932274cf8b0a210ace345820d1dfa0acc71844e784ee04f2270c2751c61133e13184c98d22319a045c08b21f5130e5db8261171512ce350871918cd022e045825504b6317224ec24908c907ce27681f2892f1bb4391448b807a42f21eec55f0e41061e2d7813d030e1624195c23d001619620c3c1870b5e0f7432c42c586560b12240c21305f5116627981a288a7025c1f043c987923c9c792866f1d4d0f86016854c87a724146f842fd8a8e13fc17e43cf8f9e17c487684648793477c755866b0cf23ab21dec5850afe157c320424f9cfe2994742401d8e920c941278ec3003901f6273807c873f098c39a8195073d093e192824e873f2f743c4810182ce04040b14397893e12641e542c3858616c21c9c25b199d0e4676d82db1a8d0e366688679199d02b621080ac870f1994274437f84b62e521bec25d04ce2e2a1bdc0dd15350dc67418ef70ce63bf21b4c5e7120e24321b3c3671b3a360412d8c4e86cf0d9c133860686cf35ec12f8c4a86c718cc34d43558d6a49b21a7caa701e627121a2c03708e90b7e28782de865308c42b9430b81b2) (ReplayFast.packedGroup 6 0xcea057c0212216003457d82b10e2a1d3411c86131646005c05e8dc90b66165400d82d121d20f1419f800f02ea18cc33988030f95008600b801b004202bc25081290183003c6338fad018102be070827d0d3d008600b801b0d2a0844070839704ea01f200bc5a90c26006c00b800f003203840598275013a09f43a280cb03aa0ae4187800d11420c442ff8021015e066a188c01b032a0392187c017001e006c309801901c202743a280cb0572133c2fe86a4857307dc2668b7505a100662d48693092a2c8a00bc01b05720384028800d0c261a4c2d48b23087210f488986ed061e08f400b800b0032063407f430f8c2616a4591801520720b4415883110cb90c2621d82d085730ae400d83e3013a1d140618249207216ac24542b98b52184c15c80c116450ae600d844107c60ae400d809d0e8a032c060862b0712022a15cc01b0c26036415c42ab85560ab2168d1830c3e2bea094c43d0d261a542498129001d08fe31c8e850cf23be20bacbe3047e3a02093cca9024e32b20a4cbe304be2e3a03ec0e102ea16cc1ac8687013a1d1406582a50e32133403e8149207101f60708175013a1d14309824900fa0e4423286af061e00841a48afb0a8909be05c8fab04c5038e071801a826f09e412040dda1ca006a026c167009a1e240b18543246e1a8c390404d9e5e0134028816305a2186c34e853d1fc614dc00d80e5095a030c0b38249089e158c065824104c6184c31e80dd07e60cf41fb85f1026e3d742d2819704de0c3209bc36b06121d8409b436b80a202cc2b2819b8a7e14ec2a685fb201e162a09bc36b076e0e5206ec4f30335014606e801a809b058c16882630c7a0904309824902c6059c01a84a700a2013429b853d038217c409b810087e7134c00d433d867a006a168c15302a2059c23f87890cba06f4168813c856b319c32e82c28547170c0f382a283ef1a442d483f283eb07dc0fa8be303f637320fac20103ea2ef20fbcbfd1bca07dc739423f87da39f2054c0a9056a38ba060c23f018118fe5e583ed1c3918e6337866b1d0118ce6078ee907da3be2108c4130422003a318c4a1001d18ae36a90388c3f1c1c37e90388c37142c131461787aa003a0afc15f001d144e289800e885309f412041938852460a0bac1750d3501260248192857b012415e401b8092006a0e7c049039d0e26024838886df01241b743a180920e821c7c049071d0ede02483b6862f012418b43c180920f021ccc0490731182e0248b408c13012459c4607809223ca2fdc049144517de02488808bcf0124477419d809206722f1c04910c917860248a828ba7012455b45c180922aba2dfc04913f916de0248a788b63012455945a38092239a2c8c0491579163e0248abe8b1b01244e4458b8092287a2c4c049152115fe02489fe8afb012455d457580922b122b4c0491525159e02489ca8aa7012453e454f80922b022a6c049144914fe0248a208a77012451345258092271a276c049139913ae02489ba89d301244e844e780922862272c04914e113860248a8e897f01244df44a380922a5224bc04911ed123e0248a02890b0124502445b809227c2225c049140110ce02489f6885f0124503440d809226721c5c04907150f9e0248ac287b7012456543cf80922b221e5c04915310ebe0248a7e874f3e2c120430785362e3c5f18bdb060e303a1cbc635070d0e46490827e870f3e2c131437b8a32248a1a7c4b103963eaa199c14f02a62fda0ddcbf70681029600f8159046a02920b9c083001d041e29f871e81e3148438e4087810e003a063ca4d001d016e6048c150666016a060c1290d2a0842007c049001e238c0638aa7018225a2063c049018e2a34007906d12d1031e02481bb070e03c455684ff0a8e11bc53b800f029a031c4b4400f809225a402489fb01e22ab40b9804903760e1c553854708b61f743fc8a8d14ee0124366837902a612140dd8387154e151c4718107138a0d3c61085770d620c6c0078a1c82e701240dd838711c605cc4e28aad06f62a8c2a486bb206a444c07780fd1f5a39c42bb811710dd0dee02488e302e627140dd83870aea2a3480883610f1a20dc2c38aab028a2a1c25f837a81e3012447180f0837701240dd8968870f0124554437b80922a921b8c2490b0d0d8e358904e847f1a44349823e865f39fc5f183eb1cf90c861f68cac856b02a470c81f91b750aae0a982b4818b1d1c06282ab0e7a319c155c2490bed09c61188240847f3bac60983eb1de905ee1c882cf0555031611f824902f61a24062423f82f6193c32a82490bf108ee13b822082f717ec124869904762ca432f817b0bf618a435983ce847717ec34c823f04761ba427290ed0492137a11fc2490d8e1b2c2f0423b809217ec34c91110de20c947e4824904e212cc31486b30946074481c823b047d09c62fd82708607054c24742f5852e0e1a176c22f0b1d0bae02487331f660e82174c4b50b0a0ebc3f542c98092285a159c049065d082e12f826704c612847d68e890d2e0d9c0c4c0db01b206220f5c20b03d600a200ac0ad0b72005401040ad8642319a00ac6a1002a1bec00580ad207216fa056c6fb006e16e41248719015a1acc23286e506e5005600a890e852f0924008800b214a138a10ec55f0e3901263a583a7043a01240a98297038d0a7612d825f00510a5e02486d502c9)))) (q (q (q (ReplayFast.packedGroup 6 0x5c08440498092005c285404980920b942854049801e49e41f683690a150006093815302a21934011815d016e10f405880d9031a000424d8483092a119c05784410a3e04a40248be303130a6c28540498092066c31b4049801e141480987f1209a3fa402480cf0a9a164424290370206080c7e74049801e404c3f988190c3a062402482868313176c929867e8253049c0a981510c9a008c0ae80b7087a02c40c680010882126c24a800f0906119c057851f0252062c0cd818880930d6c024419ba2f6042438c8291012214fa0c4c00f03160d6c30e818900920194276418b819e01942a64189a0261fcc40c85050d020d7c31f83ed0bb6242c7248347191104a6093815302a2193401180b701b20a1a093c0b101820592058c0b7016200540578017004606340008495001e3e2c093843908ea1b546e381650a7a14dc094829b05ca02441f68369042a04d625d8566816302dc24a80b10213142c81a826e8163142c3ac81b703be02dc01180d90002125405781a70a3e10ac09e86f3046209940bb838308ca047c2de81d106e61b94192872707420e2c7d585730082019c02e8ce91c36321c0c5913080bb017433c86ad050231aa033ce371972062c0e4405d99f232ec0cd8e38804702bc0d381630f12053c0b74001815e069c0008023031a147402691c50f1208540844023816e125424d800100460624134927900ba0134115830a80bb02dc24a849b0002008c21e81890c5e019c0d385af0be209a493c80af090606d42f78215023e040425a80d901620d2c37a805d09c6129c17086cf0c2a0a2a058c101096a1aa43538303051644dc05a814f02ba0d02033c1a70a1e466483986b5023d008e05b8495000206240d3813d0046143c49c9073037e04d423840239f5605fa000c0b70002036406181bc800306240578441016e126c24a800f08ce10ac028818d038a10f43d2824b03be02c40ee80011a1233c4683867907e206ca000c42b015e110405b849b0312071421e84950f4a077c0ee824b01623eac169813d0b76003c23381a70086068c667800100461dcc3ce876900ce142410583c904ee186472084650b7a44e20d1c42b015e110405b849b0312071421e84950f4a077c0ee824b016201440c6800f08ce0fc40d18c95071a06ce10580ce834710ac0578441016e126c0c481c5087a12543d281df03ba003c1f8824b01623eac169813d0b76119c0d3851f0002008c3b9879d0ed2019c10583c90bb209dc30c85f1086206cc0b292131ee209ec0d182eb1c75082e31b807720261fc47f4905901de11520eecbf3172e30ac61480010cf2165c31041d5974e33fc1f68d0683471bcc0d1827b03920e840238cfa838b06240bf41bd834e1e24294419ba272062e913800083130b0c00a86d5073903062da920a816f02dc060864282fb3a3c1f68e988293143c4068572818302dc3c29014816f02dc3ad880b02ca110c21080c10a66058c05787a5007e16ec1a781a701c204f413a87210366131c09685f108121b9411040c1816e041c22140b78a1600fc23a40af834e00dc05785930d46069c05785930a8102be01b81a702c6059406d80af1a8a111c22187a50846021403685731f5502be09e81650daa142a049c6e50e410236007849f0035008620a800e802f006c00b802902920084046800f016e0b0c049851104161a5c1908ca88127005c13180930a1e1402049c08d016e006c00b80210586003c01481490126059c92e86e1005207140c483ed015d024e00b82c304c6006c35080c1031a14743a1868d01260aec10a85f48183030400b82630d42023405b8021024e12942ab8223027a071c82782f4824f3ef400a87208183005c1cf801a816f02340078021002e00a40a481eb065e0fac057c25f1951023600b808d004202dc108408d8042005c0148149003602bc1b3808d016f17fc055408d8052071409e80d90312097c0938ca9186631a40468277196102ae13180ab074902be010801704c604f401480af0e8208fc13b818a815f008400b8263015e0854104818a815f005c014813d0bfe08ec11f4021870e005e00b8241004202dc88f80b7001e005c057836902ea07541f6819a816f005c01082410b6a063c128801b092a128405b8b230da6003438c8fd1018201440ae817d051611f410482aa82fb008400d8495002e0904250800d0e321cdc07480c10b6a160c05b80af037a002414581dd051a0eb2060c0170042030400d40af815e005c12085ff02f902be0108017003602bc060c0d9188d02be05786eb001902be00b80210d26090493c85b5015e0cdc14540af80421a4c00b824124f216d400d8249042a17bc2e4828b0c1a199c241872e8043005c1208f8b0042005c12086d5202900860578017048216d4124802101820914307855f001e17a4591424585ba0cbc0ea83eb03372e3c1228bda818302bc3be801705ba00840cd800f065e03040ef830707d6075665482451cb903060cd80af002e09042da81d50d2203020eac5830c01066e00b824102fa066c01080af0036005c12085b5031e09441248215215a2c8c36986110a8a003438c852700763dc4156419b8036030c07040af842200861d380178036184c00b8021015e084407085b3013a2c8c3a2843b05a20d3c15840af815e187c2da8613065502be00680af05622bec21c81298e2a) (ReplayFast.packedGroup 6 0x42624077869a02fc03b40738262138a029c22f06a500962ff800e803b092400e40198102006a00bc0010a163092003c0050002069c01f85bb069e03a47d6850d000e005c3d281bf03be08241b886bb022240d404d8351054e014c76b838300ea16f40d283d70baa009413e82690e4241f4041850d07c6147c00c838b074201040398c1718322f443568be480e701cc671817918d501ce0e4879f0ed6093465d8cb90d5a321a012c209037e0f5c2ea81a50d760a9c81a8ed706e2069c04d81110a1a01cc0cb80250a3e00641c5831e804b432401280508107056c4bd40758002043a039c3e3000213d4278860908322cec577860310d62c22029c0e9007e005c0df86bb0f4a0dc40d3809b206a3eb400280011e9209a402984f509e214cc29b85571a0a244425480eb0ade16840524053800200fc2dd80e90d763d24134862d0e0e005c0df82a7034e0d441b8809b206a001c7d6850d069e001403983f9101e039c0298fe3004a41dc00c80110325005e00b803f1f461e9200bc1a70b7603a47d6850d002d01ce000850d034e09fc20b830d07b203ac00f81510e1e027c030c0e1003500964bd819d084a018200bc0010d760d4437b40158a6e0592003c0e9206a03ec0744005800a00e471e8073000e04c407a8249238a007a003c005007238f4039824909c50016003800504c5001e76883fd080e00e44288005221a1aec00b800700de092400082710b55001e1248001000e16041368015101e09c424840078a1a3f6412484b1000209b431e862d0566001c04280750e2a00540e080e7003e3dac13540199fb2147c8554017800218f4286862d002d001688680010b7603a47d6850d000a18b424080178d76194200ac5550a6614d429b8557004a156c2aa819c800b04f47d680e90072069c00087a500ea0ca42714001803602ac00285a90492000431a86290d221a4c00a85fd0bd6003c23284df0d6e1aa42598bfb0106005c045821511ba096c00c82b7059a30ea045c0050156132400040838d7e08640d640199942327c1f58b8c802b001405580010d2216a463382b5121e40e40574001810611a40558001030a2bec051808b0156000400285a90c262c8c0418249002a319c39d80910c02119400c8f5307020e0c070812b22c60d0c147409198ce1bb43758afb030a16142e685c70b960a3c88b870c811702ac00080050b52184c591816f01aa005c00a8c6703321bb41678792800302ac00285a90c2600045914083849200140558083030a2bec12080ad18ce0b040fb87150372022c10c85df0f2603ac437408b8156020c0c28afb000a05bc633824103ee1c54160815d016a038413a86ed0435020e0b7818d015600142d486bf042a000400b8f8b22162c8c128890f031e3f4438c815d0e6e024409a407d8826003c03e808302fa2fa2041c3e907de2f9a03ec413013a003a002c0ab02de00141208dc90c26020c0078c6700fa036c34a8017011603dc1f681590985022e2d9843d164501f6055800504822bec0c2818718ce1c543a68083001e372404583e901ee0424070827501960c2403e830082b3005c12a825b170d04260028dc90106003c04583e901ee02ac1208afb030a319c38a874d06123b4207bc0f702120dd464440f7995237d412b8e7c810700140c280ab04822bec63387150e9a020c24a823909121c6c8c140838106001412080ab15f6061463387150e9a08e420980e101960c2438d82d08107001412080ab15f6061463387150e9a08e438c824902de036c06a807b00de020c04281590a8a062407b863b03161c6a07bc24904822bec0c2874d0472007c0ac85450c2603da0c4c635090e1c6a07bcb23087640540758fb306f20acc28c8624800b02ac2da8005037a00140558189121e03dc24a84a1221506260028189094206c20c4c0ab0e32005c00281cb0b6a05bc07b849522162c8c12886111fa23e2c0e282d102ba02441ab856881ef001420983a901ed061e0ca816e813b3a645f583eb1d2100160558005068a02ac00083692216187400b809d1f0e1a541c940058156000400781af030e0fa41f681890336001414d910b0d2a2fcc12d8b9683370d14055418981560d1400b418781560d1407bc0ab00023e2c00b82e52216027434a8cc304b63a5a04ec0ab0c26038404e861f047902ae0b780ab001e03dc13181a31f16066c0c440f781ee098c0e382c30dc2034c32b81870e0a1c0c08f8742815703dc0558263058616bc32b85ed0abd02ae0b7818d0a3e098c0e382c30156021443a81dd0442021400b813d07a209cc1d081e083bb04f413186e5038a1c8414b82a483370fa41f681eb01b6066c00b41c58a1a14020b7c2490b4e01340b18789029e164c0b741bd810a1dfa0d9c1b31b7e38440f786ed1bd106ce0fd81e51c7e1bb4714418b819612240c541b19f16104a0c5c3d516161cbc28c9220831306240c5829d1cf9068e226829d0c4632b20cdc20d06fa0dfa0c5c189053a099c7494189991232fc12e8ca882533dbc7dd872b0e52191426e84d702e21184298412784660902091cfe907ea3f5c091410d98be30b43e48c508213096c1308dce816f03ac05886f71f3e1aaa058c50f0ac102be32681b104d1012691d810c80470b14103887f0af22f0a000c0b7087a008c24d8495015e049c0a8815302ba193400080490312)) (q (ReplayFast.packedGroup 6 0x176124808280b3093c3c58eec80830b84120403f836e022a01dc27d00c100ae01e857b0baa016405085730229005e00b81510492110c0cb880b0eb6069c29c85330842041c80c81650a421b8c36c803d0056028404e84fc802f03d40cd803b007e005c2dc802b206a045201dc17f002e1b8c0cd8151017200ec00b9237088a10842998c1f02fe048c12480db0d761b843728521025a17441104017802e066c3d28192802f062c0a89019000211140b787050a6a09240cc8137022e047c05a90090786068c03a80e7038216f40008151209e058c0c581df002e05f421581b901b20e2c1d090ab0082075c033805d02ad039e1ef8328816b02d40c5815120320004222803d0dae045205ac18b02a24064222803d209e058c0b78249013e03dc05f80b5025a022c83e409d849204bc09680e701fe058c8da81b1013904de0a8813c822f045c07a412382a214e41a78444822f048c19981168247045c091802b02c9048e08b86a902a2000412480b902c629443b080eb213a036c06c8263027a16e401d9237046e074c00f411782a2045c0c54053830a014c1bc909c821f109c01040e3827e0042067c22f002102ae0bc8010813300f4080408f800209a200dc3c90d3201da00ccdaf003235946cd82d9059636b43728d92803300040268063003235e46cd808f189a038c00d8099050a0a0c10b82131b4635c46d48d93066a0b9c7f8408f9b5635fc000804d003235e4626801b0132085c10991411b52364c7d287ad0c8d006603f80e300360134000827d003101fe3138d65189a018c6bf80e3003604dc026842904ea368c03f8dab1ae21e3c3c885c5045a1ebc75a82951b2619cc916407f9b3613446d482cb0432364a00cc269042e004e14c869b00ed004603f8195094600442a380130372006421980f30aed021630b80e9021d019632587fe802300442b4401380260c6c00c40118492004c0ef850f0406006408e80110002049c131827124660194159856503b6076424e857306a90196124801303be143c10180110002049c13192330be209c403f84b115ce240c01186910dc201dc7ec919900ca0524084806080cb004c00c8065032a128c287847b087e1fc418d812280ff004c031c1df0099004600981df009a143c41182490026077c1018019023a036c12082630c2648cc2f881b102ca018c8cc8011011e02ac06780f70221004600c811d0026077c28782031046036c13182410c2648cc12485f1036205940319199032a128c258801100de013c12c847f012a2c6c59e870b0dda01dc23d8b8080c709242f8850f0962077c35a84c7093a01fc047804f04b2060c58d401380261aec042401389ce004c03680790492138c273801300f2092403183250d9a006408e90a501fe12440758b2e810b139c009806d00c609242878fd9034615cc10b8241000208c2009c4e700c6092400c811d0002004c0da81b702d2004414b84e3037a021421181a50d6a131c1b2408589ce000400981b502d2006408e8297036e07dc04241bd864a0ec20b4c00109ce004c0da8063049212440b484e700c60c943668b2f02ee05940a78bf7209d05a60098151000e444c27381cb0946021400c84e1117e15a2009c4e70026018a078c55f01e103160ca81e080c7018c272408580c60214272407f815e0792031c0c500c606e421940638032018c251834d02420f2a031c16900ee0b8c03f83a1037a06540f0889d037e0f2c2c4806309c104460888005001d080e3d28725099502160128325039a021411041e18a2607820fdc0cb03f5006600c84be83f7185c074846283ef025488941bd832a14540de856c83df227c1d583e505b60b5476341398a3a0db200cc18d03de04e400c41ef831a059c07c824902c6129c0c680dc80e301c402641eb818a01da0f2c0a102210786046856c83bb030c2d541cb832a3cba0e4c0b300a1071e04f8617001d01de0dc80768033006441240e58c2e117a00dc0e50035037e06f801a81eb03d400d40e981d2006a03dc07b00350716318801a810b021400d406f80de006a0b9c173003506fe24c801a837b123400d40d981b2006a06bc0d70035036e06d801a80f301e400d40cb8196006a0c6c18d003506560ca801a80db01b400d40c38186006a035c06b0035035606a801a8373147c00d41b3836620b2038c32d00e106c629b8242835f000418641a782a217720d2c15107b9068e36682de833b15242354135826a40820cdc0010c35066600083bc803b000400e417f800205fa0cbc0010c85026e2c3809a83270004393418f80021d4a0c5c0010db506260008580830f00043644185800219820bec001048d05e600084d482df0004320415b80021e0a0acc0010c590546000850a826b00041364131800218f2095c3e3078d04561f183cc801f105c0074111881e003a087c411001d0426202800e81f7101c00740f78772003a07ac495001d03a6244800e80f701ec00740e187fe003a067c3fd001d03361fd800e817f0fe40074085810a003a05ac3bb001d02be2f6800e815b17cc00740ab8816003a052c403001d01be037800e81470f6400740a187ae003a04fc519001d0276124859e81230d8422e408b80020d42041c001022901de242808307b6033426c8077019d020e03f8083019e1c0431b873b02221c747e083e68107006c30380a08103) (ReplayFast.packedGroup 6 0x23c03a8039008700ec70640398062000404785d70016015401c827721ee010c5cc8bbf170e2ed4017c02f0a36229a021c5d70a5e010c6168cd912023372021c8170eca1d9c1168771114e043201cc18f1c0e2f146708c63005e081408d40318002023c03a85d7007237440058dcf00862edc1f680e9033200c402ac0d9011e09d404e40318002002c6e78bb71bb61c646ec8c55163e2c8466d805109821dcc7cb80311a3243f438a8dda808700e404780751ba2036c6ac4039807201d464580431716036c6244043800200e403a8c8b001632241f681ff0ae2010c61880d9189100e600085d700aa00e403e803b000900e602a859d011e00042eb800b00ba00e42ce85d7044e0f843f5912d05ae0afc16c8bab17be2fc407580a68073000402a800b012e02a401c8ceb01b235f2054c08f0bae07fc3f58275173900e604b80030bae000402a800b01520fb401c80d9175d02a6000808f0ae22e74052c0d90149017605e8be302ea39f40b083e080ab015438c8e89000200b403a805d0006025c15180a901ae05a2054cced04ea387a02ec00100aa1c642ce83e103be05440f381fd057e05cc71285d71cf20acc36682f705fe027c02e8b5716b213f202ac59d011e000403a85d702ae025c1f081df02a2079c0fe817307460acc04f805505b20afc71182f71cdd01565af8b5d1cfe02a4070805482af01d40ab8ce701ae39fa0abc07502ae33b40b4c0db19ad055e06b82d91d3d01d60b7819100ea023c0ab80ed1d2e373c73e82d90e323a520abc0750002023c0b7815708ce00ec6488dd717de089c001833880eb05bc0c8816900ea3a4a0c8c001032205a40b7859b07d20c8c6474191800205bc047859b07d20c8c62a8c8503221c6416c8c92832332546ed802d0631011e02382a28287050c1f04083810602b4057821c80bb13dc05086b90d660172011c02303d5047e0c881ea80a7047c0f5401783d6005c029405980b207aa032c06503d504ae00b812a8223005c0884141828207aa0d3c01721d1042e00b810a828b05140f541a5863a07aa061c0170185066e20081ea8333005c2664197906607aa0c9c0171f45063e33981ea8317192c0f541898cf207aa0c3c0170ba5061600b85c08307005c2df417f802e16da0bec0170b6105ee00b85a282f311b40f5417788ee07aa0b7c67d03d505a633b81ea82af19c40f5415388f207aa0a8c5db03d5052600b8524821f1a0c0f540839d861acc0578082810f021c087413f8fba020204ac35b012904f600b865a802b00542124137831a13b209ac195091d0496077812500be0182097c12f07a639e2097c1e31bb607a46e1412781b60132091c80522c60082006c3310019008e3348022823f19a41cd40538cd24562008c0530021045e1768010822b0cc41544113866205da084c1130021041e198886081ff0cc420f40498092004207dc33106dd03de19883a081eb0cc41c740cd86620e62061c3310c1502fe7a4801081730cc490740b5830e0042040c081002102561078010811b3f8c00840899fca004203bc185002101ce383801080b7054c008405786860042025c331055d00e65ce8ceb07da33ba015c06d0f0d003600681bb02f5008e2e382170735005611a801080271b9c16c8f20801340e40084005801600540098005001600540048007017e1faa002c1510009002600381270016008c05a80f510b60a241188015005606e43888135001100ae2f881f30ab202344de89210056484a004c01300220a3c42d802303ba02541db80390012012c02b811506f6003a01cc04d00ee00e40a889b30256071c0c680b900b611e42398a2a80b7016c71a8cb710d63c1201cc03900e6022204ac18f043d005605a80f50e220a3c144823110b6002c0118007024e098c06185f101ee005440f80cd03360252066c0cd015e1194290838305f21b4207bc0070ae6066c8ec40f581ce03b600280070335039e0058007048209e403040b5800e002c05a8039017f090413a8060816b06a40058007048209d405a84e3009e018205ac007048209d4131800b04e206a4030804f0ae6063a046c4f309dd008e2d985ad0025002e011800b0119029619e809c8047008c00580fb000e029419e8240814b001c00580fb0212008c04ec21f0099008e00382630016071407a80230e3203a412080d9021202fc07d80a508ce08bc118873b0492098c2d981590be2194412080770372063404e80e7016a03dc0ac85f10ca211940d782f705d1039e12482630b6605642f881cd23de07442d581af096e03b4851801509f902d62d981590be200441db80b9016a1fb43dc80e7035e03de0ed82b281cf070c189829f05ee0bbc164409d80221fac10f83b7017202d43f6809d0c8a0a3c2ea82bd035d02e64d68a2d146205144ee40b582820efc4d5409d9f762a1c29d4023800e098c2d9815904920904011870108b1008e003800b014a03ec05f810901ea02d40dc809d074248941db802315da1fac02a87cd16c90276003800b014a03ec05f810901b203d405a81b904c616cc0ac82490482027413d8273071606242ea8604816b48a481c409584c616cc81a812a8017001c2cc8263049216cc04a812b0012002c2d5409d9c0632f467d8f071836025c11340998132059a03ac00704c5019e00b809480b30164127867d0cea3be2003c017000d))) (q (q (ReplayFast.packedGroup 6 0x33c13585b5002e008427c81090781005e016855d02821fc47f487ed0fae141c20e801708a202cc092402180be000c04f80210bae009408782010a75008e016815300b6000c05f88750d621aec2ba8b670fde17946138dec802b00b41ae8f470281000e001818d0045000e0118195005a008c00a8003006213b42a480270fba0bcc2c6840d0a2e13aa011d1c502c6059c0a7802301f20924015801e804700b40b380ef02c6051c0dc80150dfe000c2a885e301ea103479784ed0a92054c013858d0046159c5b3889f0fda03a40944023a22603b40114027805a152420e8196802b02340168081016a016c03b835b0156000c00a874900521acc05f861d006200cc2a481410fde1f5401c8435075206348898026807300b40a087ed1f761524296852b02aa1ca4361845a8067000c09b4031805a054c09b402f82621ae43904029975a0022013c0010075005602d8073000200c2001c02d002a000c0bb8153005e05e42be8617013e119c0008111004a045a00ac02d0006054c01781790afa06e4247817706c240443c68837150e19140fd4003805a06e40138033005204d42a4850721de1fb400186ff08de069422d857f019603a403080e50d9a01ec0768539146a444c096815e800700b40dc8027005204d428390ef0fda3eec019800100e6000c074857f031605ac04a872c8007009c0008009037200a409a85f7006600e404f80150afe185c0088003109e044200ac02d0a0e43bc3f88fe90fda1f5c0c584ab00ca02cc26d81248007027c00086170022044406a800300de01ec05780ad0dba1b841318241002a012402b81ae8023027c0048085007a004201cc027001203bc0dc8029026a0b1c082808108b500a60138001007212e481a91130d7600a4077815d000e002c114804101ce01da020c361076900e60168039006600bc2a784af0a9601041b08145012240442be841b0f1a03a4063883703010106000811d007700ec0044039805a00cc000811d0a921f7400480ef0aee00e401dc0cf008202d201cc00901fa0046189800900e6016c05a81170022009405b4033806600ec01c911301fa001c09e8262807700b40dc802f0896153c1a68549027e154a01cc02f037240d4004844b0a9e03341d94029805a06e4017805f01da444c225854f0a9215ac3ee8028806703cc01683ab037200bc68980c90fb6123c0b68f3501020eba007c00f00160082018c08900220592017c195004f00b401791c51e5e0fdc04686ff00623e6401380fb06c20334366848f0a0603cc0a990ef0192227c3f683a9013e06942bf815f0922059c01a8084804f3cbc019802f0a9e04741fb808d091e03cc08181670202026401a802d033615f401c87db1a26009a01cc14b1ede07240b84033805a3cbc1fb802f011a00c47cc86ff238a15240a9850721de0ecc82087ed08961b0426e86c301e6069444f845b0afe185c04f855709fa12443c482c706260e12018c02d0bce17dc0e78fc2805f00bc0769112805f4714124816701ba15ca011c0012376056c0b185372226143c35d808b0016008a016c1b90306072c0be8121030e00b40a481030a0e0d340bf808101861f740a283b30a46042c0c28467206a032c092402d82f606348e2807102cd00ae03580dc805303bc0044027813e0212011c4b10ac6203406f4019827a019c2dd80291e360b64705401382b203c2001c0230006006413184fb0e45000e01380231dea00640018f170b5200ac04780131c2100ae17d82408007000c12085b50901009e01180190426086412080031e2d008e06d82490056013200ccea119960064131811f1e3a001c0c48f0d1e2e04ec2d780228033009c68180d50031009e76a8ef5004e0b2c708402799963a840008007011e00dc78691690eea1ecc14981df06ed000e000802f0b3a00c40fc800308a6063c03a802d004e32c4655800b1952067c3c7822d0f9209dc634402d800200bc2ce803103f2000c229818f00ea1c646658cd30016330c13b8033008e31b2013c001005e167401881f90006114c03a802d1992002c013402d85b200ba013c001005e167401881f90006114c660819f0f221ebc1494003800600e4093807900da036c0d585288007000401c800b006200bc0fc818f0076010c001802707da21b43c7822d04ee068467240278072000c000803b0016175c0ea8719005e2e7c16c8ba480070004018818f005e07e401c800b0076010c2ce8277004e2e145cd802d07c2000c15140278b3a21b401387950ed6050c0348045185d010e2eb8ba319fa264461a8161044d00ee04785d7014900e6018802f03f216740c7800100ea00e402184d1005a1e543b58051028600ec61140518062063c03a805100763aba028c031005e063c03a85d7027a00f401d805905ae3542021c0750076331a01cc02f011e01d40288cf31a061c6416c8d00805f00e40768031031e000404780750086383462e8e0504ee36fc02a802f19bd015603a808f008600e4028c0d500fd010e01c8031031e023c06d8d670072036c076808f1ac609dc01c80db0062000404780431aae00bc6224043811e00e406d80d719a900e6018818f0002023c2eb80390086002c2e7805504ee01440ca8017089201741f68b99170e115c5da405d9b7a316c22b8cdc80ab0364141809c808700c40c7808f00ea010a01cc031031e) (ReplayFast.packedGroup 5 0x125c09881590be204bc48180130b9a00d4027912b0df100060008005000e002c0608271000614ec098849700121c6407f81070e1a04542c284b5001a02c400f8491016e076405c80531636028c182400d805a000c00480050e32001c00580c1020e12d43a483cf02a61c540ae800104e203bc29d80fd006a15d40fa8ae70ffa00a416782d90a8a37a407481a6801700b400180070a76001400490350aea01340b2800b002e05340a7815316ce10bc3f880151fd2178400687190da21a8c01b813909d203cc18d8436801700b41898003206a15d40038009009a059400b814d02a62d9c21787f1002a3fa42f0832709d203cc21b4007800a04c430e802d0006001c1e781530022002c2ba889f07ca0b54007400b800240d435d911301fa002c00c400f805a12e401083ab113e0f9409582db1d8d001e001849700122f744a5809b003a13a41e0842f01ee10b42ba40058006002400780050aea001c5ee894b003a13a41e0842f01ee10b2003c02d000600142ba800f079e098c0038011004207ba002c001001e19ec889800701da00140c990d70175003e01680010006125c004853b001e15d404d850f206a1aec8898203079e044c00580ed000a02ec0a9811904ee06ca007c02d0006003c28a809f079e00941b183e4801f00b4001853b0002125c0048027003600bc38f87210e921ac435986e101a20f3c119815316ce0f9423287ef014217940078ded04a603bc0f881ad03b6089200dc0030a76009c24b80090a861c14381802900361c4c08380230f4a157c2d78f9f0bc2012c09182a1062a389c75881ed1cd1006e2fc808305e2006a014c02d0002000c1d58025079e2f744d9874909d2002c18d8ed2804f00b4001853b0002034c015802700520f3c1d5815113661d240058f0e8057024c38f40298006009c06283ce804f00b4189854b000606e4217804d24260634077857709d100960168c27113d008e2bd80af0ca10046016800302a600940088575206a293c35d80ef09d2068c18b82c7020a1782008c02d004a027c0a985490006125c27f8b670fde179401080110d6212f46f688c5075203bc04384e8804300b40a98003064a0cb42f082fd09d10046012809f000200247cf86f7007e03fa004c009000600040108f2f0021008600480e3002f000c0ca83ce8023038c1e740098002038c004802d0046000c07781410fde17940088d130aea143c91980fd00ce444a008c02d000606e421780ef0a9202340c684e90ad6017c2bb80170002004200bc02d0006163c0dc842f01de125c01180010c3a054c2a4805b031a050427487ef0fe615ac2bb81030faa2064189819d0752)) (q (ReplayFast.packedGroup 1 0x4189800b01de000c1e78549000a04cc2748577037210ba002c003000e018c29d4001800e000c29d80050002018a002c005000e002c06080030a76) (ReplayFast.packedGroup 0 0x9081cb005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26304 : (runProg 6 (evenMask 217) (s26304,get4 s26304 0) p26304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h32 h64 h70 h78 h87 h88 h90 h94 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s26304 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1006,(R Z5271 u32 32),Z1006,Z1006⟩,⟨Z1873,Z6842,Z1873,Z1873⟩,⟨Z2677,Z7466,Z2677,Z2677⟩⟩,⟨⟨Z184,(R Z4214 u32 32),Z184,Z184⟩,⟨(R u87 Z1192 87),(R Z5668 u32 32),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2078,(R (R Z6971 u70 70) u88 88),Z2078,Z2078⟩,⟨(R Z2864 u64 64),(R (R Z7655 u88 88) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z512,Z4636,Z512,Z512⟩,⟨Z1395,(R (R Z6054 u70 70) u88 88),Z1395,Z1395⟩,⟨(R u43 Z2244 43),Z7161,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7795 u64 64) u94 94),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4877 u8 8),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1614,(R Z6672 u64 64),Z1614,Z1614⟩,⟨(R u113 Z2509 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3434⟩⟩,⟨⟨⟨Z35,Z3855,Z35,Z35⟩,⟨(R Z1040 u88 88),(R Z5376 u32 32),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1924 109),Z6870,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2756 u62 62),(R Z7507 u88 88),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4331 u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1255 26),Z5746,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2094,(R Z6995 u70 70),Z2094,Z2094⟩,⟨(R Z2892 u88 88),(R (R Z7677 u64 64) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z579,(R Z4743 u8 8),Z579,Z579⟩,⟨(R u124 Z1446 124),(R Z6304 u88 88),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2300 45),Z7200,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7842 u64 64),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4931,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6742,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3506⟩⟩,⟨⟨⟨Z88,(R Z3990 u8 8),Z88,Z88⟩,⟨Z1096,Z5458,Z1096,Z1096⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z6915 u70 70),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u126 Z2780 126),(R Z7560 u64 64),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z331,Z4484,Z331,Z331⟩,⟨(R u26 Z1313 26),(R Z5774 u32 32),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2178,(R Z7020 u70 70),Z2178,Z2178⟩,⟨Z2999,Z7728,Z2999,Z2999⟩⟩,⟨⟨Z615,(R Z4802 u8 8),Z615,Z615⟩,⟨Z1492,(R Z6404 u88 88),Z1492,Z1492⟩,⟨(R u109 Z2326 109),(R Z7248 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z934 u90 90),Z5007,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1772,Z6787,Z1772,Z1772⟩,⟨(R u49 Z2578 49),Z7406,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3591⟩⟩,⟨⟨⟨Z150,Z4076,Z150,Z150⟩,⟨Z1112,Z5483,Z1112,Z1112⟩,⟨Z2046,(R Z6942 u70 70),Z2046,Z2046⟩,⟨(R u87 Z2831 87),(R Z7600 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4552,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1331 26),Z5828,(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨(R u107 Z2226 107),Z7079,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z3089 124),(R (R Z7775 u64 64) u94 94),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4853 u8 8),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1588,(R Z6476 u88 88),Z1588,Z1588⟩,⟨(R Z2457 u16 16),(R Z7299 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3328⟩,⟨⟨Z990,Z5211,Z990,Z990⟩,⟨Z1833,(R Z6819 u88 88),Z1833,Z1833⟩,⟨Z2651,Z7442,Z2651,Z2651⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1017,Z5286,Z1017,Z1017⟩,⟨Z1877,(R Z6850 u94 94),Z1877,Z1877⟩,⟨(R u49 Z2699 49),Z7474,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z188,Z4228,Z188,Z188⟩,⟨(R (R u87 Z1196 87) u88 88),Z5698,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2082,(R (R Z6975 u70 70) u88 88),Z2082,Z2082⟩,⟨Z2869,(R (R (R Z7659 u64 64) u88 88) u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z542 107),Z4660,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1407,(R Z6070 u70 70),Z1407,Z1407⟩,⟨(R u43 Z2251 43),(R Z7169 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3143 109),(R Z7816 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z810,(R Z4884 u8 8),Z810,Z810⟩,⟨(R u87 Z1618 87),(R Z6718 u70 70),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2515 113),(R Z7345 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1064 u23 23),Z5386,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1939,(R Z6877 u64 64),Z1939,Z1939⟩,⟨(R u126 Z2762 126),Z7525,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4340,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1296,(R Z5756 u32 32),Z1296,Z1296⟩,⟨Z2099,(R (R Z7002 u70 70) u94 94),Z2099,Z2099⟩,⟨(R u113 Z2928 113),(R Z7682 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4750 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 Z1457 124),Z6328,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2308 45),Z7217,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3234 u64 64),(R Z7850 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4942 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1731,(R Z6748 u16 16),Z1731,Z1731⟩,⟨(R u113 Z2549 113),(R Z7383 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4010 u8 8) u32 32),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1100,(R Z5464 u32 32),Z1100,Z1100⟩,⟨Z1996,(R (R (R Z6920 u16 16) u70 70) u88 88),Z1996,Z1996⟩,⟨Z2793,(R Z7571 u88 88),Z2793,Z2793⟩⟩,⟨⟨Z335,Z4498,Z335,Z335⟩,⟨(R u26 Z1317 26),(R Z5782 u32 32),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2202 u110 110),(R Z7025 u70 70),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7737 u94 94),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4806 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1509,(R Z6416 u94 94),Z1509,Z1509⟩,⟨(R u45 Z2331 45),(R Z7257 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨(R Z959 u23 23),(R Z5014 u32 32),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1779,(R Z6792 u64 64),Z1779,Z1779⟩,⟨(R u113 Z2603 113),Z7419,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3633⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4092,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1128,Z5494,Z1128,Z1128⟩,⟨Z2050,(R (R Z6950 u70 70) u94 94),Z2050,Z2050⟩,⟨Z2840,(R Z7633 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z437 65),(R Z4560 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,Z5978,Z1366,Z1366⟩,⟨(R u107 Z2230 107),(R Z7110 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3094 124),(R Z7779 u94 94),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z724,(R (R Z4859 u8 8) u32 32),Z724,Z724⟩,⟨Z1601,(R Z6580 u94 94),Z1601,Z1601⟩,⟨Z2481,(R Z7305 u16 16),Z2481,Z2481⟩,Z3353⟩,⟨⟨Z994,Z5215,Z994,Z994⟩,⟨Z1849,(R Z6823 u88 88),Z1849,Z1849⟩,⟨Z2660,Z7447,Z2660,Z2660⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,Z5321,Z1025,Z1025⟩,⟨Z1885,(R Z6854 u94 94),Z1885,Z1885⟩,⟨(R u113 Z2713 113),(R Z7478 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z192,Z4254,Z192,Z192⟩,⟨Z1214,(R Z5710 u32 32),Z1214,Z1214⟩,⟨Z2086,(R (R Z6979 u70 70) u88 88),Z2086,Z2086⟩,⟨Z2877,(R Z7668 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u107 Z551 107),Z4708,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1411,(R (R Z6098 u64 64) u70 70),Z1411,Z1411⟩,⟨(R u107 Z2272 107),(R (R Z7179 u16 16) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3151 109),(R Z7831 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u78 Z816 78),(R Z4893 u8 8),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1661,(R Z6724 u70 70),Z1661,Z1661⟩,⟨(R u113 Z2520 113),(R Z7354 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1071 87),Z5411,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1959,(R (R Z6889 u70 70) u88 88),Z1959,Z1959⟩,⟨(R u126 Z2771 126),(R Z7535 u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4350,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R Z1304 u90 90),(R Z5762 u32 32),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7006 u70 70) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2946,Z7692,Z2946,Z2946⟩⟩,⟨⟨Z602,(R (R Z4774 u8 8) u32 32),Z602,Z602⟩,⟨Z1466,(R Z6346 u64 64),Z1466,Z1466⟩,⟨(R u45 Z2312 45),(R Z7228 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3258⟩,⟨⟨(R u26 Z894 26),Z4955,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1749,(R Z6773 u16 16),Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R Z7392 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4026 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1104,(R Z5468 u32 32),Z1104,Z1104⟩,⟨Z2018,(R Z6932 u70 70),Z2018,Z2018⟩,⟨Z2818,(R (R Z7577 u64 64) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u87 Z345 87),(R Z4516 u32 32),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1321 26),Z5792,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2212 43),(R (R Z7033 u64 64) u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3041 107),(R Z7747 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4812 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1516 u94 94),Z6438,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7280,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u87 Z969 87),(R Z5020 u32 32),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1784,Z6798,Z1784,Z1784⟩,⟨(R u113 Z2616 113),(R Z7428 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3654⟩⟩,⟨⟨⟨Z175,Z4106,Z175,Z175⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R Z5653 u32 32),(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z2055,(R Z6960 u70 70),Z2055,Z2055⟩,⟨Z2846,(R (R Z7642 u64 64) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z463,(R Z4572 u32 32),Z463,Z463⟩,⟨Z1382,Z6006,Z1382,Z1382⟩,⟨(R u107 Z2235 107),(R (R Z7117 u64 64) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3099 124),(R Z7784 u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z750,(R (R Z4863 u8 8) u32 32),Z750,Z750⟩,⟨Z1605,(R Z6592 u94 94),Z1605,Z1605⟩,⟨(R Z2485 u110 110),(R Z7314 u16 16),(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3373⟩,⟨⟨Z998,(R Z5248 u32 32),Z998,Z998⟩,⟨Z1857,(R Z6827 u88 88),Z1857,Z1857⟩,⟨Z2664,(R Z7452 u64 64),Z2664,Z2664⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1035,(R Z5363 u32 32),Z1035,Z1035⟩,⟨Z1889,Z6859,Z1889,Z1889⟩,⟨(R u113 Z2720 113),(R (R Z7503 u88 88) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4326,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1225 u8 8) u23 23) u32 32),(R Z5716 u32 32),(R (R (R Z1225 u8 8) u23 23) u32 32),(R (R (R Z1225 u8 8) u23 23) u32 32)⟩,⟨Z2090,(R (R Z6983 u70 70) u94 94),Z2090,Z2090⟩,⟨(R Z2888 u88 88),(R Z7673 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4736 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1421,(R (R Z6292 u16 16) u64 64),Z1421,Z1421⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7190 u88 88),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u126 Z3195 126),Z7837,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z820,Z4922,Z820,Z820⟩,⟨(R Z1674 u94 94),Z6733,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u49 Z2524 49),(R (R Z7362 u16 16) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3974 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1082 87),Z5449,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1972,(R (R Z6905 u70 70) u88 88),Z1972,Z1972⟩,⟨Z2776,Z7542,Z2776,Z2776⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4368,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u26 Z1309 26),(R Z5768 u32 32),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2155,(R Z7011 u70 70),Z2155,Z2155⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z7697 u94 94),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z608,(R Z4784 u8 8),Z608,Z608⟩,⟨Z1477,Z6364,Z1477,Z1477⟩,⟨(R u109 Z2322 109),Z7238,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3263⟩,⟨⟨(R Z930 u90 90),Z4965,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1768,Z6782,Z1768,Z1768⟩,⟨(R u113 Z2557 113),Z7401,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4048 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,Z5474,Z1108,Z1108⟩,⟨Z2025,(R (R Z6937 u70 70) u94 94),Z2025,Z2025⟩,⟨(R u87 Z2823 87),(R Z7588 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z388,Z4532,Z388,Z388⟩,⟨(R u26 Z1325 26),Z5818,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2222 43),Z7068,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3079 124),Z7764,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4844 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1543 u14 14) u32 32) u62 62),(R Z6452 u88 88),(R (R (R Z1543 u14 14) u32 32) u62 62),(R (R (R Z1543 u14 14) u32 32) u62 62)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7295 u16 16) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3319⟩,⟨⟨(R u87 Z979 87),Z5193,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1819 107),(R Z6806 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2634,(R Z7432 u88 88),Z2634,Z2634⟩,Z3684⟩⟩,⟨⟨⟨Z179,Z4196,Z179,Z179⟩,⟨(R u87 Z1188 87),(R Z5664 u32 32),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2063,(R Z6966 u70 70),Z2063,Z2063⟩,⟨Z2853,(R (R Z7651 u64 64) u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z496 78),(R Z4588 u32 32),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1389,(R Z6042 u70 70),Z1389,Z1389⟩,⟨(R u107 Z2239 107),Z7148,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3103 124),(R Z7788 u94 94),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z775,(R Z4869 u8 8),Z775,Z775⟩,⟨(R u87 Z1609 87),(R (R Z6600 u64 64) u94 94),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2505 49),(R Z7326 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3382⟩,⟨⟨Z1002,Z5263,Z1002,Z1002⟩,⟨Z1864,Z6837,Z1864,Z1864⟩,⟨(R u124 Z2671 124),(R Z7456 u94 94),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1007,(R Z5272 u32 32),Z1007,Z1007⟩,⟨Z1874,Z6843,Z1874,Z1874⟩,⟨(R u49 Z2682 49),(R Z7467 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z185,(R Z4216 u32 32),Z185,Z185⟩,⟨(R u87 Z1193 87),(R Z5671 u32 32),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2079,(R (R Z6972 u70 70) u88 88),Z2079,Z2079⟩,⟨(R Z2866 u64 64),(R (R Z7656 u88 88) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4648,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1397,(R (R Z6056 u70 70) u88 88),Z1397,Z1397⟩,⟨(R u43 Z2246 43),(R Z7162 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7796 u64 64) u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4878 u8 8),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u87 Z1615 87),(R Z6708 u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2511 113),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1041 u88 88),(R Z5377 u32 32),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1925 109),Z6871,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2757,(R Z7510 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z239 65),(R Z4332 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1258 26),(R Z5753 u32 32),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2095,(R Z6999 u70 70),Z2095,Z2095⟩,⟨Z2893,(R Z7678 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z586 u16 16),(R Z4745 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1447,Z6312,Z1447,Z1447⟩,⟨(R u45 Z2301 45),(R Z7201 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7843,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4932,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6745,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7371 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3992 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1097,Z5459,Z1097,Z1097⟩,⟨(R (R Z1993 u70 70) u110 110),(R (R Z6916 u64 64) u70 70),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2783,(R Z7567 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u87 Z332 87),Z4488,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u26 Z1314 26),(R Z5775 u32 32),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2179,(R (R Z7021 u64 64) u70 70),Z2179,Z2179⟩,⟨(R u43 Z3018 43),(R Z7732 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z616,(R (R Z4803 u8 8) u32 32),Z616,Z616⟩,⟨Z1503,Z6406,Z1503,Z1503⟩,⟨(R u109 Z2327 109),Z7253,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u124 Z3295 124)⟩,⟨⟨Z936,Z5008,Z936,Z936⟩,⟨Z1774,Z6788,Z1774,Z1774⟩,⟨(R u49 Z2579 49),(R Z7410 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3599⟩⟩,⟨⟨⟨Z156,Z4080,Z156,Z156⟩,⟨Z1113,Z5484,Z1113,Z1113⟩,⟨Z2047,(R Z6943 u70 70),Z2047,Z2047⟩,⟨(R u87 Z2832 87),(R Z7601 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4554 u32 32),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1360,Z5843,Z1360,Z1360⟩,⟨(R u107 Z2227 107),Z7087,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z3090 124),(R Z7776 u94 94),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R Z4854 u8 8),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨Z1591,(R Z6478 u88 88),Z1591,Z1591⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7300 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3339⟩,⟨⟨Z991,(R Z5212 u32 32),Z991,Z991⟩,⟨Z1837,(R (R Z6820 u88 88) u94 94),Z1837,Z1837⟩,⟨(R Z2653 u60 60),(R Z7443 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,Z5306,Z1018,Z1018⟩,⟨Z1879,(R Z6851 u94 94),Z1879,Z1879⟩,⟨(R u49 Z2700 49),Z7475,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z189,Z4232,Z189,Z189⟩,⟨(R (R u87 Z1197 87) u88 88),Z5701,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2083,(R (R Z6976 u70 70) u88 88),Z2083,Z2083⟩,⟨Z2871,(R Z7663 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z545 107),Z4672,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1408,(R Z6072 u70 70),Z1408,Z1408⟩,⟨(R u107 Z2269 107),(R Z7173 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3145 109),Z7820,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z811,(R Z4885 u8 8),Z811,Z811⟩,⟨Z1621,(R (R Z6719 u70 70) u88 88),Z1621,Z1621⟩,⟨(R u113 Z2516 113),(R Z7351 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1065 u23 23),Z5390,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1943,(R Z6880 u64 64),Z1943,Z1943⟩,⟨(R u126 Z2768 126),Z7526,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z270 u8 8),Z4344,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1299,(R Z5757 u32 32),Z1299,Z1299⟩,⟨Z2100,(R (R Z7003 u70 70) u94 94),Z2100,Z2100⟩,⟨(R u113 Z2934 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4769 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 Z1458 124),Z6330,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2309 45),(R Z7218 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4944,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1742,(R Z6752 u88 88),Z1742,Z1742⟩,⟨(R u113 Z2550 113),(R Z7385 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4012 u8 8) u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,(R Z5465 u32 32),Z1101,Z1101⟩,⟨Z2006,(R (R (R Z6923 u16 16) u70 70) u94 94),Z2006,Z2006⟩,⟨Z2795,(R Z7573 u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u87 Z336 87),Z4500,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u26 Z1318 26),(R Z5785 u32 32),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2203 u110 110),(R (R Z7026 u64 64) u70 70),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7739 u94 94),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4807 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1513 u94 94),Z6422,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2334 45),(R Z7261 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u126 (R u124 Z3303 124) 126)⟩,⟨⟨Z960,(R Z5015 u32 32),Z960,Z960⟩,⟨Z1780,(R Z6794 u88 88),Z1780,Z1780⟩,⟨(R u113 Z2604 113),(R Z7424 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3635⟩⟩,⟨⟨⟨Z172,Z4096,Z172,Z172⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z5495,(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z2051,(R Z6951 u70 70),Z2051,Z2051⟩,⟨Z2841,(R (R Z7634 u88 88) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z440 65),(R Z4564 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1367,(R Z5984 u88 88),Z1367,Z1367⟩,⟨(R u107 Z2232 107),(R Z7111 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3095 124),(R (R Z7781 u64 64) u94 94),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4860 u8 8) u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1602,(R Z6585 u94 94),Z1602,Z1602⟩,⟨(R Z2482 u110 110),(R (R Z7306 u16 16) u64 64),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3357⟩,⟨⟨Z995,Z5216,Z995,Z995⟩,⟨Z1850,(R Z6824 u88 88),Z1850,Z1850⟩,⟨Z2661,Z7448,Z2661,Z2661⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1029,Z5322,Z1029,Z1029⟩,⟨Z1886,(R (R Z6855 u64 64) u94 94),Z1886,Z1886⟩,⟨(R u113 Z2714 113),(R Z7487 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z193,Z4256,Z193,Z193⟩,⟨(R (R (R Z1222 u8 8) u23 23) u32 32),(R Z5711 u32 32),(R (R (R Z1222 u8 8) u23 23) u32 32),(R (R (R Z1222 u8 8) u23 23) u32 32)⟩,⟨Z2087,(R (R Z6980 u70 70) u88 88),Z2087,Z2087⟩,⟨Z2878,(R Z7669 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z554 107),Z4720,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1413,Z6182,Z1413,Z1413⟩,⟨(R u107 Z2273 107),(R Z7182 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3185 126),Z7833,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u78 Z817 78),(R Z4894 u8 8),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1670,(R Z6725 u70 70),Z1670,Z1670⟩,⟨(R u113 Z2521 113),(R Z7356 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1072 87),Z5443,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1962,(R (R Z6892 u70 70) u94 94),Z1962,Z1962⟩,⟨Z2773,(R (R Z7538 u64 64) u94 94),Z2773,Z2773⟩⟩,⟨⟨Z300,Z4352,Z300,Z300⟩,⟨(R Z1305 u90 90),(R Z5763 u32 32),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7007 u70 70) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7693,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z603,(R Z4778 u8 8),Z603,Z603⟩,⟨Z1467,(R Z6348 u64 64),Z1467,Z1467⟩,⟨(R u109 Z2319 109),(R (R Z7229 u88 88) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3260⟩,⟨⟨Z906,(R Z4956 u32 32),Z906,Z906⟩,⟨Z1754,(R (R Z6778 u16 16) u64 64),Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R (R Z7396 u16 16) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4028 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1105,(R Z5469 u32 32),Z1105,Z1105⟩,⟨Z2020,(R Z6933 u70 70),Z2020,Z2020⟩,⟨Z2819,Z7578,Z2819,Z2819⟩⟩,⟨⟨(R u87 Z346 87),Z4520,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1322 26),Z5797,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2213 43),(R (R Z7035 u64 64) u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3042 107),(R Z7753 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4838 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1517 u94 94),Z6442,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7288,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u124 Z3308 124)⟩,⟨⟨Z970,Z5030,Z970,Z970⟩,⟨(R u43 Z1789 43),Z6800,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),(R Z7429 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3660⟩⟩,⟨⟨⟨Z176,Z4108,Z176,Z176⟩,⟨(R u87 Z1185 87),Z5658,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2057,(R Z6961 u70 70),Z2057,Z2057⟩,⟨Z2847,(R (R Z7643 u88 88) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u26 Z475 26),(R Z4574 u32 32),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1383,Z6008,Z1383,Z1383⟩,⟨(R u107 Z2236 107),(R Z7139 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3100 124),(R Z7785 u94 94),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z772,(R (R Z4864 u8 8) u32 32),Z772,Z772⟩,⟨(R u87 Z1606 87),(R (R Z6597 u64 64) u94 94),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2490 49),(R (R Z7319 u16 16) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3375⟩,⟨⟨Z999,Z5253,Z999,Z999⟩,⟨Z1858,(R (R Z6828 u64 64) u88 88),Z1858,Z1858⟩,⟨(R u124 Z2668 124),(R Z7453 u94 94),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1036 u88 88),Z5368,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1890,(R Z6862 u64 64),Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R Z7504 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4328,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1226 u8 8) u23 23) u32 32),Z5726,(R (R (R Z1226 u8 8) u23 23) u32 32),(R (R (R Z1226 u8 8) u23 23) u32 32)⟩,⟨Z2091,(R Z6990 u70 70),Z2091,Z2091⟩,⟨(R Z2889 u88 88),(R Z7674 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z559,(R Z4739 u8 8),Z559,Z559⟩,⟨(R u26 Z1427 26),Z6296,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2277 107),Z7191,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z7838,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z822,Z4926,Z822,Z822⟩,⟨(R (R Z1675 u88 88) u94 94),Z6734,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u49 Z2525 49),(R (R Z7364 u16 16) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3976 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1083 87),Z5453,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1975,(R Z6906 u70 70),Z1975,Z1975⟩,⟨(R u126 Z2777 126),(R Z7545 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z328,Z4472,Z328,Z328⟩,⟨(R u26 Z1310 26),(R Z5769 u32 32),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2175,(R Z7012 u70 70),Z2175,Z2175⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z7698 u94 94),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z612,(R (R Z4789 u8 8) u32 32),Z612,Z612⟩,⟨Z1480,Z6372,Z1480,Z1480⟩,⟨(R u109 Z2323 109),(R Z7239 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u126 (R u124 Z3291 124) 126)⟩,⟨⟨(R Z931 u90 90),(R Z4992 u32 32),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1769,Z6783,Z1769,Z1769⟩,⟨(R u113 Z2558 113),(R Z7402 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4056,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1109,Z5475,Z1109,Z1109⟩,⟨Z2032,(R Z6939 u70 70),Z2032,Z2032⟩,⟨Z2827,Z7595,Z2827,Z2827⟩⟩,⟨⟨Z397,Z4534,Z397,Z397⟩,⟨(R u26 Z1326 26),Z5819,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2223 43),(R Z7070 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3082 124),(R Z7768 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4845 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1572,(R Z6456 u88 88),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7296 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3320⟩,⟨⟨(R u87 Z980 87),(R Z5198 u32 32),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u107 Z1827 107),(R Z6809 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2647,(R (R Z7433 u64 64) u88 88),Z2647,Z2647⟩,Z3707⟩⟩,⟨⟨⟨Z180,Z4206,Z180,Z180⟩,⟨(R u87 Z1189 87),(R Z5665 u32 32),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2066,(R Z6967 u70 70),Z2066,Z2066⟩,⟨Z2856,(R (R Z7652 u88 88) u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z498 78),Z4592,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1390,(R Z6044 u70 70),Z1390,Z1390⟩,⟨(R u107 Z2240 107),(R Z7151 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3104 124),(R (R Z7790 u64 64) u94 94),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z776,(R Z4870 u8 8),Z776,Z776⟩,⟨Z1610,Z6610,Z1610,Z1610⟩,⟨(R u113 Z2506 113),(R (R (R Z7334 u16 16) u88 88) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3388⟩,⟨⟨Z1003,(R Z5268 u32 32),Z1003,Z1003⟩,⟨Z1866,(R Z6838 u64 64),Z1866,Z1866⟩,⟨(R u124 Z2672 124),(R Z7457 u94 94),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3793,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1008,(R Z5273 u32 32),Z1008,Z1008⟩,⟨Z1875,(R Z6847 u64 64),Z1875,Z1875⟩,⟨(R u49 Z2688 49),Z7468,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z186,Z4220,Z186,Z186⟩,⟨(R u87 Z1194 87),Z5681,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2080,(R (R (R Z6973 u70 70) u88 88) u94 94),Z2080,Z2080⟩,⟨Z2867,(R (R Z7657 u88 88) u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u43 Z522 43),Z4652,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1398,(R (R Z6066 u70 70) u94 94),Z1398,Z1398⟩,⟨(R u43 Z2247 43),Z7164,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7803,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z808,(R Z4879 u8 8),Z808,Z808⟩,⟨(R u87 Z1616 87),(R Z6713 u70 70),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2512 113),(R Z7343 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,(R Z5378 u32 32),Z1042,Z1042⟩,⟨(R u109 Z1931 109),Z6872,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2758 u62 62),(R (R Z7511 u64 64) u88 88),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R Z244 u70 70),Z4337,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u26 Z1261 26),(R Z5754 u32 32),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2096,(R (R Z7000 u64 64) u70 70),Z2096,Z2096⟩,⟨(R u49 Z2895 49),(R Z7679 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4746 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u124 Z1448 124),(R Z6314 u94 94),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2306 45),(R Z7215 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,(R Z7845 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4933,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6746,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7375 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4004 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1098,Z5460,Z1098,Z1098⟩,⟨(R (R Z1994 u70 70) u110 110),(R (R Z6917 u16 16) u70 70),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2787,(R Z7568 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z333,Z4494,Z333,Z333⟩,⟨(R u26 Z1315 26),(R Z5778 u32 32),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2180,(R Z7023 u70 70),Z2180,Z2180⟩,⟨(R Z3021 u60 60),(R Z7733 u94 94),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z617,(R Z4804 u8 8),Z617,Z617⟩,⟨Z1506,Z6410,Z1506,Z1506⟩,⟨(R (R u109 Z2328 109) u110 110),Z7255,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z957 u23 23),(R Z5012 u32 32),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1775,Z6790,Z1775,Z1775⟩,⟨(R u49 Z2588 49),(R Z7411 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3613⟩⟩,⟨⟨⟨Z161,(R Z4082 u32 32),Z161,Z161⟩,⟨Z1114,Z5488,Z1114,Z1114⟩,⟨Z2048,(R Z6944 u70 70),Z2048,Z2048⟩,⟨(R u87 Z2833 87),(R Z7603 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4556 u32 32),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1362,Z5970,Z1362,Z1362⟩,⟨(R u107 Z2228 107),Z7088,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3091 124),(R Z7777 u94 94),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R Z4855 u8 8),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨Z1599,(R (R Z6490 u64 64) u88 88),Z1599,Z1599⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7301 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3351⟩,⟨⟨Z992,Z5213,Z992,Z992⟩,⟨Z1841,(R Z6821 u88 88),Z1841,Z1841⟩,⟨(R Z2654 u60 60),(R Z7444 u94 94),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,Z5316,Z1019,Z1019⟩,⟨Z1882,(R Z6852 u94 94),Z1882,Z1882⟩,⟨(R u113 Z2708 113),Z7476,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z190,Z4240,Z190,Z190⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5708 u32 32),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2084,(R (R Z6977 u70 70) u88 88),Z2084,Z2084⟩,⟨Z2872,(R Z7665 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z547 107),Z4676,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1409,(R Z6086 u70 70),Z1409,Z1409⟩,⟨(R u107 Z2270 107),(R Z7177 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3147 109),(R Z7822 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u78 Z814 78),(R Z4889 u8 8),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1657,(R Z6721 u70 70),Z1657,Z1657⟩,⟨(R u113 Z2517 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1067,Z5398,Z1067,Z1067⟩,⟨Z1950,(R Z6886 u70 70),Z1950,Z1950⟩,⟨(R u126 Z2769 126),(R Z7530 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4346,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R Z1301 u90 90),(R Z5760 u32 32),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2101,(R (R Z7004 u70 70) u94 94),Z2101,Z2101⟩,⟨(R u113 Z2937 113),(R (R Z7686 u64 64) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z592,(R Z4772 u8 8),Z592,Z592⟩,⟨(R u124 Z1459 124),Z6332,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2310 45),Z7225,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4947,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1745,Z6758,Z1745,Z1745⟩,⟨(R u113 Z2551 113),(R Z7386 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4020 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1102,(R Z5466 u32 32),Z1102,Z1102⟩,⟨Z2015,(R (R Z6926 u16 16) u70 70),Z2015,Z2015⟩,⟨Z2815,(R Z7574 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u87 Z340 87),Z4512,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1319 26),Z5789,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2204 u110 110),(R Z7027 u70 70),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7740 u64 64) u94 94),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4808 u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1514 u94 94),Z6430,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7263 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u87 Z967 87),(R Z5016 u32 32),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1781,Z6796,Z1781,Z1781⟩,⟨(R u113 Z2605 113),(R (R Z7425 u88 88) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3641⟩⟩,⟨⟨⟨Z173,Z4100,Z173,Z173⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),Z5498,(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z2052,(R (R Z6958 u64 64) u70 70),Z2052,Z2052⟩,⟨Z2843,(R Z7635 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z446 65),(R Z4568 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,Z5992,Z1371,Z1371⟩,⟨(R u107 Z2233 107),(R Z7112 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3096 124),(R Z7782 u94 94),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4861 u8 8) u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1603 87),(R Z6586 u94 94),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R Z2483 u110 110),(R (R Z7308 u16 16) u88 88),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3359⟩,⟨⟨Z996,Z5218,Z996,Z996⟩,⟨Z1853,(R Z6825 u88 88),Z1853,Z1853⟩,⟨(R u124 Z2662 124),Z7449,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1030,Z5326,Z1030,Z1030⟩,⟨Z1887,Z6857,Z1887,Z1887⟩,⟨(R u113 Z2718 113),(R Z7488 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z194,(R Z4276 u32 32),Z194,Z194⟩,⟨(R (R Z1223 u23 23) u32 32),(R Z5712 u32 32),(R (R Z1223 u23 23) u32 32),(R (R Z1223 u23 23) u32 32)⟩,⟨Z2088,(R (R (R Z6981 u64 64) u70 70) u88 88),Z2088,Z2088⟩,⟨Z2880,(R Z7671 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z556 107),(R Z4734 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1415 26),(R Z6270 u16 16),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7186 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u126 Z3186 126),Z7834,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u78 Z818 78),(R Z4897 u8 8),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z6727 u70 70),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨Z2522,(R Z7360 u16 16),Z2522,Z2522⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R Z5444 u32 32),Z1076,Z1076⟩,⟨Z1964,(R Z6898 u70 70),Z1964,Z1964⟩,⟨(R u126 Z2774 126),Z7540,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z315,Z4356,Z315,Z315⟩,⟨Z1306,(R Z5764 u32 32),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2975 124),Z7695,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z605,(R Z4779 u8 8),Z605,Z605⟩,⟨Z1468,Z6350,Z1468,Z1468⟩,⟨(R u109 Z2320 109),(R Z7236 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3261⟩,⟨⟨Z921,Z4960,Z921,Z921⟩,⟨Z1755,Z6779,Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4032 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1106,(R Z5472 u32 32),Z1106,Z1106⟩,⟨Z2021,(R (R Z6934 u70 70) u88 88),Z2021,Z2021⟩,⟨(R u87 Z2820 87),(R Z7579 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z384,Z4524,Z384,Z384⟩,⟨(R u26 Z1323 26),Z5798,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2214 43),(R Z7053 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3044 107),(R Z7758 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4839 u8 8) u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1518,(R Z6446 u64 64),Z1518,Z1518⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7292 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z971,Z5032,Z971,Z971⟩,⟨(R u107 Z1815 107),Z6801,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,(R Z7430 u88 88),Z2626,Z2626⟩,Z3672⟩⟩,⟨⟨⟨Z177,Z4120,Z177,Z177⟩,⟨(R u87 Z1186 87),Z5659,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2060,(R (R Z6962 u70 70) u94 94),Z2060,Z2060⟩,⟨Z2850,(R Z7647 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u78 Z486 78),(R Z4576 u32 32),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1387,Z6010,Z1387,Z1387⟩,⟨(R u107 Z2237 107),(R Z7141 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3101 124),(R (R Z7786 u64 64) u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z773,(R (R Z4867 u8 8) u32 32),Z773,Z773⟩,⟨(R u87 Z1607 87),(R (R Z6598 u64 64) u94 94),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2491 49),(R (R Z7320 u16 16) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3378⟩,⟨⟨Z1000,Z5254,Z1000,Z1000⟩,⟨Z1859,(R Z6830 u94 94),Z1859,Z1859⟩,⟨(R u124 Z2669 124),(R Z7454 u94 94),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3831,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1037 u88 88),(R Z5373 u32 32),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z1892 45),Z6863,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,(R Z7505 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z232 65),(R Z4329 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1227 u8 8) u32 32),Z5739,(R (R Z1227 u8 8) u32 32),(R (R Z1227 u8 8) u32 32)⟩,⟨Z2092,(R (R Z6992 u70 70) u94 94),Z2092,Z2092⟩,⟨(R Z2890 u88 88),(R Z7675 u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z565,(R Z4740 u8 8),Z565,Z565⟩,⟨Z1444,Z6298,Z1444,Z1444⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7192,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7839 u64 64),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z828,(R Z4927 u32 32),Z828,Z828⟩,⟨(R Z1676 u88 88),(R Z6736 u88 88),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u49 Z2526 49),(R (R Z7366 u16 16) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3982 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1093,(R Z5454 u32 32),Z1093,Z1093⟩,⟨Z1981,(R Z6907 u70 70),Z1981,Z1981⟩,⟨(R u126 Z2778 126),Z7552,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4474 u32 32),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u26 Z1311 26),(R Z5770 u32 32),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2176,(R (R Z7015 u64 64) u70 70),Z2176,Z2176⟩,⟨(R u124 Z2986 124),(R Z7703 u94 94),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z613,(R Z4793 u8 8),Z613,Z613⟩,⟨Z1489,Z6384,Z1489,Z1489⟩,⟨(R u109 Z2324 109),Z7244,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u126 Z3292 126)⟩,⟨⟨Z932,Z4998,Z932,Z932⟩,⟨Z1770,(R Z6784 u94 94),Z1770,Z1770⟩,⟨Z2575,Z7404,Z2575,Z2575⟩,Z3575⟩⟩,⟨⟨⟨Z139,Z4062,Z139,Z139⟩,⟨Z1110,Z5476,Z1110,Z1110⟩,⟨Z2043,(R Z6940 u70 70),Z2043,Z2043⟩,⟨(R u87 Z2828 87),(R Z7598 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4536,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1327 26),Z5823,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2224 43),Z7075,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3083 124),(R Z7772 u94 94),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4848 u8 8),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1584,(R (R Z6458 u88 88) u94 94),Z1584,Z1584⟩,⟨Z2435,(R Z7297 u16 16),Z2435,Z2435⟩,Z3322⟩,⟨⟨Z986,Z5203,Z986,Z986⟩,⟨(R u107 Z1828 107),Z6812,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2649 u60 60),Z7434,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3708⟩⟩,⟨⟨⟨Z182,Z4208,Z182,Z182⟩,⟨(R u87 Z1190 87),(R Z5666 u32 32),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2076,(R Z6969 u70 70),Z2076,Z2076⟩,⟨Z2859,(R (R Z7653 u88 88) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z503 78),Z4596,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1391,(R Z6050 u70 70),Z1391,Z1391⟩,⟨(R u107 Z2241 107),Z7155,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3105,(R Z7791 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z804 78),(R Z4872 u8 8),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u87 Z1612 87),Z6612,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2507 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3432⟩,⟨⟨Z1004,(R Z5269 u32 32),Z1004,Z1004⟩,⟨Z1867,(R Z6839 u94 94),Z1867,Z1867⟩,⟨Z2673,(R Z7459 u94 94),Z2673,Z2673⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3795,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1009,(R Z5276 u32 32),Z1009,Z1009⟩,⟨Z1876,(R Z6849 u94 94),Z1876,Z1876⟩,⟨(R u49 Z2694 49),Z7471,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z187,Z4224,Z187,Z187⟩,⟨(R (R u87 Z1195 87) u88 88),Z5694,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2081,(R (R Z6974 u70 70) u88 88),Z2081,Z2081⟩,⟨Z2868,(R (R Z7658 u88 88) u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u43 Z531 43),Z4656,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1399,(R (R Z6068 u70 70) u94 94),Z1399,Z1399⟩,⟨(R u43 Z2249 43),(R Z7166 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7811 u64 64),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z809,(R Z4883 u8 8),Z809,Z809⟩,⟨Z1617,(R Z6716 u70 70),Z1617,Z1617⟩,⟨(R u113 Z2513 113),(R (R Z7344 u16 16) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1063 u23 23),(R Z5381 u32 32),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u109 Z1936 109),(R Z6873 u64 64),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2760 u62 62),Z7512,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4338,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1293,(R Z5755 u32 32),Z1293,Z1293⟩,⟨Z2098,(R (R Z7001 u70 70) u94 94),Z2098,Z2098⟩,⟨(R u113 Z2924 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4747 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 Z1449 124),(R Z6316 u94 94),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2307 45),Z7216,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3232 u64 64),(R Z7847 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4937,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6747 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7376 u16 16) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4008 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1099,Z5463,Z1099,Z1099⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R Z6919 u16 16) u70 70),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2790,(R (R Z7569 u88 88) u94 94),Z2790,Z2790⟩⟩,⟨⟨(R u87 Z334 87),Z4496,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u26 Z1316 26),(R Z5779 u32 32),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2201,(R Z7024 u70 70),Z2201,Z2201⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7734 u94 94),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z618,(R Z4805 u8 8),Z618,Z618⟩,⟨Z1507,(R Z6414 u94 94),Z1507,Z1507⟩,⟨(R u45 Z2330 45),(R Z7256 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u126 (R u124 Z3301 124) 126)⟩,⟨⟨(R Z958 u23 23),(R Z5013 u32 32),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1778,Z6791,Z1778,Z1778⟩,⟨(R u113 Z2602 113),(R Z7414 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4084 u32 32),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1115,Z5489,Z1115,Z1115⟩,⟨Z2049,(R (R Z6945 u64 64) u70 70),Z2049,Z2049⟩,⟨Z2834,(R (R Z7604 u64 64) u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z434 65),(R Z4558 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1365,Z5972,Z1365,Z1365⟩,⟨(R u107 Z2229 107),(R (R Z7109 u88 88) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3093 124),(R Z7778 u94 94),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R Z4858 u8 8),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨(R u87 Z1600 87),Z6552,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7304 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3352⟩,⟨⟨Z993,Z5214,Z993,Z993⟩,⟨Z1847,(R Z6822 u88 88),Z1847,Z1847⟩,⟨(R u124 Z2659 124),Z7445,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1024,(R Z5317 u32 32),Z1024,Z1024⟩,⟨Z1884,(R Z6853 u94 94),Z1884,Z1884⟩,⟨(R u113 Z2712 113),Z7477,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z191,Z4252,Z191,Z191⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5709 u32 32),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2085,(R (R Z6978 u70 70) u88 88),Z2085,Z2085⟩,⟨Z2874,(R Z7667 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u107 Z548 107),Z4680,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1410,(R Z6092 u70 70),Z1410,Z1410⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7178 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3150 109),(R Z7826 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 Z815 78),(R Z4890 u8 8),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1658,(R (R Z6722 u70 70) u94 94),Z1658,Z1658⟩,⟨(R u113 Z2518 113),(R (R Z7353 u16 16) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1070 87),Z5399,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1956,(R Z6887 u70 70),Z1956,Z1956⟩,⟨Z2770,(R Z7534 u94 94),Z2770,Z2770⟩⟩,⟨⟨(R Z272 u14 14),Z4348,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1302 u90 90),(R Z5761 u32 32),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7005 u70 70) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2942,(R Z7688 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z594,(R Z4773 u8 8),Z594,Z594⟩,⟨(R Z1460 u90 90),Z6340,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2311 45),(R Z7227 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3237⟩,⟨⟨Z883,Z4954,Z883,Z883⟩,⟨Z1748,(R (R Z6767 u16 16) u88 88),Z1748,Z1748⟩,⟨(R u113 Z2552 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4024 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1103,(R Z5467 u32 32),Z1103,Z1103⟩,⟨Z2017,(R (R Z6928 u16 16) u70 70),Z2017,Z2017⟩,⟨(R u87 Z2817 87),(R Z7576 u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4514 u32 32),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1320 26),Z5791,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2206 u110 110),(R (R Z7030 u64 64) u70 70),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u107 Z3037 107),Z7746,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4809 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1515 u94 94),Z6434,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7264 u64 64) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u87 Z968 87),(R Z5017 u32 32),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1782,(R Z6797 u94 94),Z1782,Z1782⟩,⟨(R u113 Z2614 113),(R Z7427 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3653⟩⟩,⟨⟨⟨Z174,Z4104,Z174,Z174⟩,⟨(R (R Z1146 u70 70) u94 94),Z5502,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2054,(R (R Z6959 u70 70) u88 88),Z2054,Z2054⟩,⟨Z2844,(R Z7641 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z459,(R Z4570 u32 32),Z459,Z459⟩,⟨Z1381,Z6000,Z1381,Z1381⟩,⟨(R u107 Z2234 107),(R Z7113 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3098 124),(R Z7783 u94 94),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4862 u8 8) u32 32),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1604,(R Z6587 u94 94),Z1604,Z1604⟩,⟨(R Z2484 u110 110),(R Z7310 u16 16),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3372⟩,⟨⟨Z997,Z5221,Z997,Z997⟩,⟨Z1856,(R Z6826 u88 88),Z1856,Z1856⟩,⟨(R u124 Z2663 124),Z7451,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,(R Z5353 u32 32),Z1031,Z1031⟩,⟨Z1888,Z6858,Z1888,Z1888⟩,⟨(R u113 Z2719 113),(R Z7502 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4322,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1224 u8 8) u23 23),(R Z5713 u32 32),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2089,(R Z6982 u70 70),Z2089,Z2089⟩,⟨Z2883,(R (R Z7672 u64 64) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z557 107),(R Z4735 u8 8),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1416 26),(R Z6272 u16 16),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2275 107),(R (R Z7187 u16 16) u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 Z3189 126),(R Z7836 u64 64),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4900 u8 8),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1673 u88 88) u94 94),(R (R Z6730 u64 64) u70 70),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u49 Z2523 49),(R (R Z7361 u16 16) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,Z5448,Z1077,Z1077⟩,⟨Z1967,(R Z6904 u70 70),Z1967,Z1967⟩,⟨(R u126 Z2775 126),Z7541,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z318,Z4366,Z318,Z318⟩,⟨(R u26 Z1308 26),(R Z5767 u32 32),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7010 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z2978 126),(R Z7696 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z606,(R Z4783 u8 8),Z606,Z606⟩,⟨Z1471,(R Z6356 u88 88),Z1471,Z1471⟩,⟨(R u109 Z2321 109),(R (R Z7237 u64 64) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3262⟩,⟨⟨Z922,Z4961,Z922,Z922⟩,⟨Z1756,(R Z6781 u88 88),Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R Z7399 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4036 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,Z5473,Z1107,Z1107⟩,⟨Z2023,(R Z6936 u70 70),Z2023,Z2023⟩,⟨(R u87 Z2822 87),Z7586,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z386,Z4528,Z386,Z386⟩,⟨(R u26 Z1324 26),Z5807,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2217 43),(R (R Z7056 u16 16) u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3045 107),(R Z7762 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4843 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u26 Z1524 26),(R Z6450 u88 88),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7293 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3318⟩,⟨⟨Z972,Z5050,Z972,Z972⟩,⟨(R u107 Z1818 107),(R Z6805 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,(R Z7431 u88 88),Z2628,Z2628⟩,Z3680⟩⟩,⟨⟨⟨Z178,Z4194,Z178,Z178⟩,⟨(R u87 Z1187 87),(R Z5663 u32 32),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2061,(R Z6964 u70 70),Z2061,Z2061⟩,⟨Z2852,(R Z7650 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z492 78),(R Z4586 u32 32),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1388,Z6012,Z1388,Z1388⟩,⟨(R u107 Z2238 107),(R (R Z7144 u64 64) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3102 124),(R Z7787 u94 94),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z774,(R Z4868 u8 8),Z774,Z774⟩,⟨Z1608,(R (R Z6599 u64 64) u94 94),Z1608,Z1608⟩,⟨(R u49 Z2495 49),(R (R Z7323 u16 16) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3380⟩,⟨⟨Z1001,(R Z5258 u32 32),Z1001,Z1001⟩,⟨Z1862,Z6833,Z1862,Z1862⟩,⟨Z2670,(R Z7455 u94 94),Z2670,Z2670⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1038 u88 88),(R Z5375 u32 32),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1918 109),Z6869,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2750,(R Z7506 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z233 65),(R Z4330 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,Z5743,Z1254,Z1254⟩,⟨Z2093,(R Z6994 u70 70),Z2093,Z2093⟩,⟨(R Z2891 u88 88),(R Z7676 u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z573,(R (R Z4741 u8 8) u32 32),Z573,Z573⟩,⟨Z1445,(R Z6302 u88 88),Z1445,Z1445⟩,⟨(R u45 Z2299 45),(R Z7193 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7841 u64 64),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4929,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1677 u88 88) u94 94),(R Z6739 u94 94),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u49 Z2527 49),(R (R Z7368 u16 16) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3984 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,Z5455,Z1095,Z1095⟩,⟨(R Z1990 u110 110),(R (R Z6908 u70 70) u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2779,(R Z7556 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z330,(R Z4476 u32 32),Z330,Z330⟩,⟨(R u26 Z1312 26),(R Z5773 u32 32),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2177,(R Z7018 u70 70),Z2177,Z2177⟩,⟨(R u126 Z2989 126),(R (R Z7704 u64 64) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z614,(R Z4801 u8 8),Z614,Z614⟩,⟨Z1490,(R Z6402 u88 88),Z1490,Z1490⟩,⟨(R u109 Z2325 109),(R Z7247 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u126 Z3293 126)⟩,⟨⟨(R Z933 u90 90),(R Z5002 u32 32),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1771,Z6786,Z1771,Z1771⟩,⟨(R u49 Z2576 49),Z7405,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3578⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,⟨Z1111,Z5481,Z1111,Z1111⟩,⟨Z2044,(R Z6941 u70 70),Z2044,Z2044⟩,⟨Z2830,(R Z7599 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R Z401 u70 70),Z4540,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u26 Z1330 26),Z5827,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2225 43),Z7076,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3085 124),(R Z7774 u94 94),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R Z4849 u8 8) u32 32),(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨Z1585,(R (R Z6460 u88 88) u94 94),Z1585,Z1585⟩,⟨(R Z2456 u64 64),(R (R Z7298 u16 16) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3325⟩,⟨⟨Z989,Z5210,Z989,Z989⟩,⟨(R u107 Z1830 107),(R Z6818 u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2650 u60 60),(R Z7435 u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3715⟩⟩,⟨⟨⟨Z183,Z4212,Z183,Z183⟩,⟨(R u87 Z1191 87),(R Z5667 u32 32),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2077,(R (R Z6970 u64 64) u70 70),Z2077,Z2077⟩,⟨(R Z2861 u64 64),(R (R Z7654 u88 88) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z509 u90 90),Z4624,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1394,(R Z6052 u70 70),Z1394,Z1394⟩,⟨(R u43 Z2243 43),(R Z7157 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3121 45),(R (R Z7793 u64 64) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4876 u8 8),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u87 Z1613 87),Z6668,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2508 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3433⟩,⟨⟨Z1005,(R Z5270 u32 32),Z1005,Z1005⟩,⟨Z1870,Z6840,Z1870,Z1870⟩,⟨(R u124 Z2674 124),(R (R Z7460 u64 64) u94 94),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3771⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26304 ok26304)
