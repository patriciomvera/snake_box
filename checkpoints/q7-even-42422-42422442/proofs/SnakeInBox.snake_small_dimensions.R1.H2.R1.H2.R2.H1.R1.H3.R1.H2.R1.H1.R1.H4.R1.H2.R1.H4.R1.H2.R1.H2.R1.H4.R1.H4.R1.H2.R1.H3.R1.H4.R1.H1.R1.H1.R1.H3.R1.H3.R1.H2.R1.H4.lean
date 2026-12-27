import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s31047 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 8707746009480191049784) (lf 57349)) (node (lf 92919941079177) (lf 927828392710619166) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551833759) (lf 950362886877184042) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 6936741461720796839950) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803497552822404) (lf 1144021517937393688) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304812916909) (lf 783720901215895596) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259970569) (lf 7010402333927667777544) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 6272640672762163413028) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10268876947) (lf 6420178589958019465240) (lf 10268876947) (lf 10268876947)) (node (lf 105564995961004) (lf 7527136373262611120182) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912858300559) (lf 7674692286165279014920) (lf 114912858300559) (lf 114912858300559)) (node (lf 7047094321) (lf 6789167522324991524902) (lf 7047094321) (lf 7047094321))) (node (node (lf 6509813785) (lf 9371864807339775852568) (lf 6509813785) (lf 6509813785)) (node (lf 66524816023607) (lf 8265096221399022469198) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827015) (lf 1044928579017981964) (lf 1827015) (lf 1827015)) (node (lf 3195139) (lf 6936777509209513541680) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3211625) (lf 8707746011679214305340) (lf 1597587)) (node (lf 128104984289417) (lf 7600842277067709333544) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115691421873) (lf 140752455073840) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990887) (lf 8560117990604973473806) (lf 1990887) (lf 1990887))) (node (node (lf 5167489029) (lf 100066497855542) (lf 5167489029) (lf 5167489029)) (node (lf 25841409253391) (lf 918828890037256236) (lf 25841409253391) (lf 25841409253391)) (node (lf 119310502109321) (lf 7674584199774221926408) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846282987) (lf 8560054952304818077732) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282159251) (lf 7822176175558769311768) (lf 12282159251) (lf 12282159251)) (node (lf 499763) (lf 1008906380411404342) (lf 499763) (lf 499763)) (node (lf 5436465225) (lf 8707908112678497615880) (lf 5436465225) (lf 5436465225)) (node (lf 991317) (lf 8707709970787567370278) (lf 991317) (lf 991317))) (node (node (lf 3020234789) (lf 6715371534432717832222) (lf 3020234789) (lf 3020234789)) (node (lf 101717107875993) (lf 950352988990685192) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120901657) (lf 936846584397053964) (lf 8120901657) (lf 8120901657)) (node (lf 3490079) (lf 8707709976285125509168) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 8707800055974254477374) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 864783495753891880) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1614019) (lf 1062972120223285308) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 8707908115977032499214) (lf 7315693605) (lf 7315693605))) (node (node (lf 927837190347636870) (lf 105564056027200) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131404458762415) (lf 819750798014988334) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758980235) (lf 6789167505832317108232) (lf 13758980235) (lf 13758980235)) (node (lf 130307833233612) (lf 8707664933691781955620) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 828746454143238280) (lf 7600842268271616311320) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638307680295) (lf 9371873836529263165504) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912791199944) (lf 738671705165299724) (lf 114912791199944) (lf 114912791199944)) (node (lf 1040507) (lf 8707655929791062081578) (lf 1040507) (lf 1040507))) (node (node (lf 100616656707719) (lf 774706005648179230) (lf 100616656707719) (lf 100616656707719)) (node (lf 8389140541) (lf 116011093688332) (lf 8389140541) (lf 8389140541)) (node (lf 2056413) (lf 1071960072789655564) (lf 2056413) (lf 2056413)) (node (lf 3457327) (lf 8781713125362212110384) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 1153051262549065832) (lf 13356032135)) (node (lf 59926672416805) (lf 8265096200508301541416) (lf 59926672416805) (lf 59926672416805)) (node (lf 125907840311429) (lf 792708304429219848) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257863) (lf 8707655917696434176020) (lf 15638257863) (lf 15638257863))) (node (node (lf 401421) (lf 116559172272212) (lf 401421) (lf 401421)) (node (lf 8781505959783715618958) (lf 8265060175009817395246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301381) (lf 1153018270757289992) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407143362735) (lf 1153024869706203172) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 14765211796) (lf 7527136356769936703512) (lf 14765211796) (lf 14765211796)) (node (lf 135801968418983) (lf 954873080219074632) (lf 135801968418983) (lf 135801968418983)) (node (lf 972894631594852500) (lf 1044925280483049484) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141304358887615) (lf 8560136020396645777450) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 57727649128487) (lf 7527136360068471586846) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228309023) (lf 950357388916310052) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 1071986461069115404) (lf 8389369933) (lf 8389369933)) (node (lf 3195205) (lf 8707718984583891894322) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 8707908139066776682552) (lf 1138821)) (node (lf 128104984289447) (lf 954849990743326750) (lf 128104984289447) (lf 128104984289447)) (node (lf 1144019871287656606) (lf 1071972721200316458) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1013431976714764496) (lf 1153014972625010702) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1138699) (lf 1008913529518686238) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907620) (lf 7527091331768779194412) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 99135754527527676485877768) (lf 8781289765007005958152) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1049465172316979368) (lf 7010510435711887654948) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117108257235077) (lf 7526983234382605828120) (lf 117108257235077) (lf 117108257235077)) (node (lf 942131) (lf 864791192335286326) (lf 942131) (lf 942131)) (node (lf 113813078204559) (lf 7231979435594699227144) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657385142991847472) (lf 6789194543922755797030) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 794649) (lf 9371873814539030609944) (lf 794649) (lf 794649)) (node (lf 4362543145) (lf 1008919574550937678) (lf 4362543145) (lf 4362543145)) (node (lf 2023575) (lf 801737494051029004) (lf 2023575) (lf 2023575)) (node (lf 3482023) (lf 1153019372953288752) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 8781587031169715273788) (lf 1409359877)) (node (lf 8560081976655523119240) (lf 783718702461075496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 141300197744817) (lf 1062965522482430002) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925315) (lf 8560136005003482988558) (lf 1925315) (lf 1925315))) (node (node (lf 3154370575) (lf 900825489529700416) (lf 3154370575) (lf 3154370575)) (node (lf 61027123585063) (lf 927836089560449068) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035209) (lf 1153011673687425032) (lf 128107132035209) (lf 128107132035209)) (node (lf 15772246187) (lf 6567833613938326896676) (lf 15772246187) (lf 15772246187))) (node (node (lf 1253401) (lf 9371702677753190219800) (lf 1253401) (lf 1253401)) (node (lf 4094107685) (lf 7600959383852160712768) (lf 4094107685) (lf 4094107685)) (node (lf 5436448841) (lf 738668406630367244) (lf 5436448841) (lf 5436448841)) (node (lf 8121147447) (lf 8707800042780114944038) (lf 8121147447) (lf 8121147447))) (node (node (lf 8412490009117514285188) (lf 7600815249972386922526) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 101717040758936) (lf 950373879711924232) (lf 101717040758936) (lf 101717040758936)) (node (lf 15101272265) (lf 855785088431357964) (lf 15101272265) (lf 15101272265)) (node (lf 3227941) (lf 1153025970023153712) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3219847) (lf 1153049060707205182) (lf 1105927)) (node (lf 26941055131685) (lf 7822320299542938452008) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734412161093) (lf 140752455188542) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 6567779561946705330196) (lf 15906709733) (lf 15906709733))) (node (node (lf 122893) (lf 954873085252239432) (lf 122893) (lf 122893)) (node (lf 131403384971431) (lf 7822284274044454305838) (lf 131403384971431) (lf 131403384971431)) (node (lf 42336231399437) (lf 8560054936911655288840) (lf 42336231399437) (lf 42336231399437)) (node (lf 1067481769849749676) (lf 7010591500505180471332) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 972878684850667656) (lf 783709906368053272) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107957927) (lf 1008911877701107776) (lf 101717107957927) (lf 101717107957927)) (node (lf 696403) (lf 828743699054886924) (lf 696403) (lf 696403)) (node (lf 8389500989) (lf 7010564482205951082538) (lf 8389500989) (lf 8389500989))) (node (node (lf 127005338427527) (lf 7527055295275178770462) (lf 127005338427527) (lf 127005338427527)) (node (lf 8389140541) (lf 950356287928270862) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 1062953972912341004) (lf 1728715) (lf 1728715)) (node (lf 3424567) (lf 7010591508201761865778) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4899151881) (lf 819744752580083736) (lf 4899151881) (lf 4899151881)) (node (lf 33538124849165) (lf 1008898683561574440) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412670170696942895236) (lf 882780298318807048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 8707664924895688933396) (lf 16040911015) (lf 16040911015))) (node (node (lf 663561) (lf 1144030866671910996) (lf 663561) (lf 663561)) (node (lf 3288719401) (lf 927837188803641390) (lf 3288719401) (lf 3288719401)) (node (lf 990906280989769924) (lf 8560090965708674318344) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1076488969238724782) (lf 1153025969217847332) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14765490324) (lf 864774699392434200) (lf 14765490324) (lf 14765490324)) (node (lf 9076653869361651925158) (lf 1144024264971583560) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729111) (lf 828753594659684364) (lf 729111) (lf 729111)) (node (lf 9445881521099733975230) (lf 7674701312056231444522) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 31339370061861) (lf 864777997927317534) (lf 31339370061861) (lf 31339370061861)) (node (lf 8523341855) (lf 1044951123033391140) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 6493992582353198022670) (lf 14832804045) (lf 14832804045)) (node (lf 3424585) (lf 1153051258925187122) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1153052358839484472) (lf 1138823)) (node (lf 101716705222821) (lf 9371954882630858309662) (lf 101716705222821) (lf 101716705222821)) (node (lf 4362592317) (lf 846773492539424816) (lf 4362592317) (lf 4362592317)) (node (lf 876647) (lf 7010555459613533536270) (lf 876647) (lf 876647))) (node (node (lf 10403045515) (lf 107212987924510) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 864785694508711980) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 6125057697579801018376) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 8781397866791225835556) (lf 1925227) (lf 1925227))) (node (node (lf 2080579607) (lf 711652312061558808) (lf 2080579607) (lf 2080579607)) (node (lf 1089971177395601554) (lf 8265060179407863906358) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092566125297806) (lf 1153025967338799112) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 6936777503711955402790) (lf 16577880243) (lf 16577880243))) (node (node (lf 319523) (lf 9371900836136794882072) (lf 319523) (lf 319523)) (node (lf 8120639529) (lf 1008922873085821012) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 882802288551657484) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 8560118009296671146032) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 1153049060572987452) (lf 2483134469)) (node (lf 3154485291) (lf 819747499211669544) (lf 3154485291) (lf 3154485291)) (node (lf 141300197695665) (lf 846777890585935928) (lf 141300197695665) (lf 141300197695665)) (node (lf 8929278100447367282850) (lf 8560145012202737745934) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113810124955787) (lf 954868685058244672) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524510375) (lf 1008900882853265452) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560226109437932765320) (lf 6789149491433807593480) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8389501029) (lf 7674638258362913259556) (lf 8389501029) (lf 8389501029))) (node (node (lf 84628054252196339615170568) (lf 7527046284777389129752) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 466965) (lf 7600977398250670227520) (lf 466965) (lf 466965)) (node (lf 6510223433) (lf 828740400519954444) (lf 6510223433) (lf 6510223433)) (node (lf 17114783975) (lf 8781695105466144456742) (lf 17114783975) (lf 17114783975))) (node (node (lf 88858040197222780681601030) (lf 756691607138664478) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228358187) (lf 116008409006092) (lf 4228358187) (lf 4228358187)) (node (lf 761931) (lf 1062950674377408524) (lf 761931) (lf 761931)) (node (lf 3211559) (lf 1153029268558086192) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 1153051260133146692) (lf 9597689991)) (node (lf 33538124898341) (lf 9371846801737359360040) (lf 33538124898341) (lf 33538124898341)) (node (lf 117111747322053) (lf 1071984268823871592) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 1153011674492731412) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288457225) (lf 1008918479804039244) (lf 3288457225) (lf 3288457225)) (node (lf 105015105872015) (lf 9371810776238875213870) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 6789194527430081380360) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735087) (lf 8781478931584518651940) (lf 8523735087) (lf 8523735087))) (node (node (lf 1302683) (lf 7527091320773662916632) (lf 1302683) (lf 1302683)) (node (lf 105015777091735) (lf 1144019866925072448) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 765702099425329164) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902398014) (lf 6936804527508742930474) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8486322021408760414342) (lf 9371729702649489375262) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12886450348) (lf 950352989795991572) (lf 12886450348) (lf 12886450348)) (node (lf 1663131) (lf 1062957271447273484) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 7010609522600271380530) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92919001325703) (lf 900827138058944536) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318390292645) (lf 1144006672785539112) (lf 97318390292645) (lf 97318390292645)) (node (lf 15503794375) (lf 1071931485486940168) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 1153022669609173012) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 123158389555296) (lf 10134659219) (lf 10134659219)) (node (lf 401453) (lf 954858786836348974) (lf 401453) (lf 401453)) (node (lf 1062970472298815684) (lf 7231952413996934955016) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7449976913) (lf 8781587017975575740452) (lf 7449976913) (lf 7449976913))) (node (node (lf 105014032031887) (lf 7822320290746845429784) (lf 105014032031887) (lf 105014032031887)) (node (lf 9076653868811560468630) (lf 954875279510765644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777875) (lf 140748628738060) (lf 1777875) (lf 1777875)) (node (lf 141304358772929) (lf 8707746001783609655338) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 57728185999397) (lf 8265042151815214858270) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691372719) (lf 140751649669156) (lf 106115691372719) (lf 106115691372719)) (node (lf 778319) (lf 8781388847497343172622) (lf 778319) (lf 778319)) (node (lf 3457357) (lf 8560136028093227171896) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 8707718990081450033212) (lf 1204363)) (node (lf 128105521160357) (lf 774711502937882664) (lf 128105521160357) (lf 128105521160357)) (node (lf 4362575921) (lf 1044951123838697520) (lf 4362575921) (lf 4362575921)) (node (lf 1990885) (lf 8707655914397899292686) (lf 1990885) (lf 1990885))) (node (node (lf 13624500363) (lf 918828892922937388) (lf 13624500363) (lf 13624500363)) (node (lf 26941189316623) (lf 900814491796176940) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311039013061) (lf 6789140484234552836104) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040960235) (lf 6789167521225479897124) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671562903) (lf 6715371531134182948888) (lf 10671562903) (lf 10671562903)) (node (lf 3825623077) (lf 954863184614424630) (lf 3825623077) (lf 3825623077)) (node (lf 53331750412365) (lf 8560226073697495678984) (lf 53331750412365) (lf 53331750412365)) (node (lf 991347) (lf 8560118003799113007142) (lf 991347) (lf 991347))) (node (node (lf 1368227) (lf 83571206193176) (lf 1368227) (lf 1368227)) (node (lf 66524816023577) (lf 123153624793184) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120967257) (lf 1071953475719790604) (lf 8120967257) (lf 8120967257)) (node (lf 3490073) (lf 7010609521500759752752) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3506545) (lf 7674728344649111994430) (lf 4630814725)) (node (lf 129204361732267) (lf 7527136365566029725736) (lf 129204361732267) (lf 129204361732267)) (node (lf 1153027620231151792) (lf 140751649833016) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258181) (lf 8560226076996030562318) (lf 7047258181) (lf 7047258181))) (node (node (lf 113811198697607) (lf 105561169854499) (lf 113811198697607) (lf 113811198697607)) (node (lf 105015240155303) (lf 7084369475098456277038) (lf 105015240155303) (lf 105015240155303)) (node (lf 1663051) (lf 8560036922513145774088) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 1153018272636338212) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 101715094446217) (lf 6715398552731947221016) (lf 101715094446217) (lf 101715094446217)) (node (lf 1499191) (lf 9371864829330008408128) (lf 1499191) (lf 1499191)) (node (lf 123709085573325) (lf 1044913185854963724) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121032761) (lf 6936768498711723900970) (lf 8121032761) (lf 8121032761))) (node (node (lf 88859811120685952352403462) (lf 7527046288075924013086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228276267) (lf 116010288283660) (lf 4228276267) (lf 4228276267)) (node (lf 104576584825608356753915930) (lf 882808885621522444) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195179) (lf 1153035865627951152) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10134610055) (lf 3359103) (lf 8781713142954398154832) (lf 10134610055)) (node (lf 59927477723179) (lf 918826691282436136) (lf 59927477723179) (lf 59927477723179)) (node (lf 117111478853765) (lf 639585914816921608) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 8707628896098669903892) (lf 7047274535) (lf 7047274535))) (node (node (lf 5436219407) (lf 1008919577168183374) (lf 5436219407) (lf 5436219407)) (node (lf 7010555477762724118670) (lf 900815591039369262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114897932) (lf 7674638242969750470664) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485263) (lf 7674692301558441803812) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671579275) (lf 819738703118647320) (lf 10671579275) (lf 10671579275)) (node (lf 105015642841255) (lf 918844283200045128) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307415701) (lf 846766893925957644) (lf 119311307415701) (lf 119311307415701)) (node (lf 141304358985967) (lf 1153022671085568042) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 31338833174565) (lf 819742001653530654) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592287) (lf 1062965520469164052) (lf 4362592287) (lf 4362592287)) (node (lf 6510321741) (lf 1071971067906097164) (lf 6510321741) (lf 6510321741)) (node (lf 3506497) (lf 8781496953679609561138) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110511187370117) (lf 89620399194136) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125925) (lf 7527055302971760164908) (lf 130303739125925) (lf 130303739125925)) (node (lf 8486430125394151096454) (lf 6272532570977943535624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121032745) (lf 1153035863748902932) (lf 8121032745) (lf 8121032745))) (node (node (lf 7748434236364146507923) (lf 139651063988344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 9371954891426951331886) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644900102929465358) (lf 8781478916191355863048) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449747505) (lf 1153049058962374692) (lf 7449747505) (lf 7449747505))) (node (node (lf 999903581552427150) (lf 7600977376260437671960) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 3825655833) (lf 9371954907919625748556) (lf 3825655833) (lf 3825655833)) (node (lf 1777815) (lf 846770192460890124) (lf 1777815) (lf 1777815)) (node (lf 141304291655872) (lf 8707908131370195288106) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 57727649128457) (lf 918821193455861790) (lf 57727649128457) (lf 57727649128457)) (node (lf 140200686117039) (lf 950373881725190182) (lf 140200686117039) (lf 140200686117039)) (node (lf 1827023) (lf 7674593210272011567118) (lf 1827023) (lf 1827023)) (node (lf 3457359) (lf 8560145035292481929272) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90119) (lf 3473749) (lf 1153029269094957112) (lf 90119)) (node (lf 128104447402149) (lf 927828392979054622) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551768223) (lf 950367284923760682) (lf 140200551768223) (lf 140200551768223)) (node (lf 141302345474257) (lf 7674611224670521081870) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 900812293645844612) (lf 864780749256523806) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304812884133) (lf 783720901484331052) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874249) (lf 7674485120582419595272) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 6494001601647080685604) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14295408787) (lf 6715326495137909162008) (lf 14295408787) (lf 14295408787)) (node (lf 105564995961000) (lf 7600923349557583544374) (lf 105564995961000) (lf 105564995961000)) (node (lf 131405666967751) (lf 8560136001704948105224) (lf 131405666967751) (lf 131405666967751)) (node (lf 1657385143260479568) (lf 6936741474914936373286) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 532511) (lf 7822347312344609701912) (lf 532511) (lf 532511)) (node (lf 31339772715033) (lf 954876378753957966) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826967) (lf 1062942977795899404) (lf 1826967) (lf 1826967)) (node (lf 3219847) (lf 7010564485504485965872) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 1153029269363392572) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 7822203205952626606120) (lf 128105521160329) (lf 128105521160329)) (node (lf 141300197744829) (lf 950360688390766642) (lf 141300197744829) (lf 141300197744829)) (node (lf 1892547) (lf 8707691943194918322190) (lf 1892547) (lf 1892547))) (node (node (lf 5167751181) (lf 107214598504502) (lf 5167751181) (lf 5167751181)) (node (lf 61026049810471) (lf 918828890305691692) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 8560027915313891016712) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 8707628904894762926116) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671546503) (lf 8264898033328603856920) (lf 10671546503) (lf 10671546503)) (node (lf 3422855189) (lf 9371954895824997842998) (lf 3422855189) (lf 3422855189)) (node (lf 6510223439) (lf 8781695088973470040072) (lf 6510223439) (lf 6510223439)) (node (lf 1024085) (lf 1153024869840420902) (lf 1024085) (lf 1024085))) (node (node (lf 88255274378863047984037892) (lf 7084306415907579953182) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115288604825) (lf 950356287525617672) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272277) (lf 1062947375842476044) (lf 15101272277) (lf 15101272277)) (node (lf 3522847) (lf 8781496952580097933360) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3473785) (lf 8781587032269226901566) (lf 13221666949)) (node (lf 1053936882281627786) (lf 9371810772940340330536) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1630403) (lf 140751649865788) (lf 1630403) (lf 1630403)) (node (lf 827461) (lf 8781695092272004923406) (lf 827461) (lf 827461))) (node (node (lf 927837191354310794) (lf 107215269625920) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 131403519221903) (lf 9371765740242601426990) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772278987) (lf 6936741458422261956616) (lf 15772278987) (lf 15772278987)) (node (lf 130307833233580) (lf 8781451909986754379812) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 972861642219094152) (lf 7822203197156533583896) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 93696104730989123407855638) (lf 8265096213702441074752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329751244) (lf 765693303332175884) (lf 123159329751244) (lf 123159329751244)) (node (lf 17114816755) (lf 1153018273038991402) (lf 17114816755) (lf 17114816755))) (node (node (lf 127005875314855) (lf 9371720695450234617886) (lf 127005875314855) (lf 127005875314855)) (node (lf 499757) (lf 127557509644300) (lf 499757) (lf 499757)) (node (lf 1810587) (lf 140750105313292) (lf 1810587) (lf 1810587)) (node (lf 3522863) (lf 1153051258790969392) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 1153052362060709992) (lf 7305658333200028598407)) (node (lf 33538393350157) (lf 954855488033030184) (lf 33538393350157) (lf 33538393350157)) (node (lf 8412670172896167502018) (lf 828737101985054728) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 1153018271562596372) (lf 15638257831) (lf 15638257831))) (node (node (lf 663565) (lf 116561319755860) (lf 663565) (lf 663565)) (node (lf 8781505959233624260750) (lf 918829989548884014) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 6789203534629336137736) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773255855) (lf 7674701308757696561188) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 120958896783508) (lf 7600923333064909127704) (lf 120958896783508) (lf 120958896783508)) (node (lf 105015642742935) (lf 954873080487510088) (lf 105015642742935) (lf 105015642742935)) (node (lf 990909030104334484) (lf 1062939679260966924) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204578824383) (lf 8707709972986590625834) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 31338833174537) (lf 7600923336363444011038) (lf 31338833174537) (lf 31338833174537)) (node (lf 8523341879) (lf 950360687451242532) (lf 8523341879) (lf 8523341879)) (node (lf 15101305045) (lf 140753326931980) (lf 15101305045) (lf 15101305045)) (node (lf 3227973) (lf 1153025970157371442) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1153049060304551992) (lf 1204357)) (node (lf 101716168335497) (lf 9371900839435329765406) (lf 101716168335497) (lf 101716168335497)) (node (lf 1144019871287591070) (lf 950357389721616432) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1153045214564942040) (lf 6567833601843698991118) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1006739467) (lf 89620801847326) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877965025450) (lf 7822239236948668891180) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 99135754527527676485861384) (lf 1152999579059339272) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1049465172316979368) (lf 7674593222366639472676) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14295408773) (lf 7600770210677578252312) (lf 14295408773) (lf 14295408773)) (node (lf 133602945163411) (lf 9371810780636921724982) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405532684431) (lf 7674701293364533772296) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657384043480219696) (lf 7674638259462424887334) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 6510092313) (lf 8265096191712208519192) (lf 6510092313) (lf 6510092313)) (node (lf 4362543129) (lf 9371954909019137376334) (lf 4362543129) (lf 4362543129)) (node (lf 9076798002143725928598) (lf 828759092217905164) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3514795) (lf 6936804530807277813808) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3309933) (lf 1153035866433257532) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 9371729708147047514152) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115557171377) (lf 1071972721737187378) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925283) (lf 8707709957593427836942) (lf 1925283) (lf 1925283))) (node (node (lf 5301854223) (lf 900827140743299136) (lf 5301854223) (lf 5301854223)) (node (lf 61026049777679) (lf 954857687056285740) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906121) (lf 6272640657369000624136) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 6789194542823244169252) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1677893641) (lf 6420241640352802766872) (lf 1677893641) (lf 1677893641)) (node (lf 499769) (lf 8265042170506912530496) (lf 499769) (lf 499769)) (node (lf 6510223437) (lf 747675606019325964) (lf 6510223437) (lf 6510223437)) (node (lf 8523800631) (lf 8781587019075087368230) (lf 8523800631) (lf 8523800631))) (node (node (lf 1026913085091496068) (lf 7822176178857304195102) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 864792845495894168) (lf 1004417075240370184) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272217) (lf 882806686598234124) (lf 15101272217) (lf 15101272217)) (node (lf 3309861) (lf 7674728336952530599984) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1153051259730493502) (lf 1006706695)) (node (lf 33538393350187) (lf 8265042157312772997160) (lf 33538393350187) (lf 33538393350187)) (node (lf 97926681079912863791333380) (lf 1062965524495695952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 6789140490831622602772) (lf 15638241477) (lf 15638241477))) (node (node (lf 3288457229) (lf 109964249989192) (lf 3288457229) (lf 3288457229)) (node (lf 105015105904783) (lf 8265006131814288850990) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928820162629) (lf 8707628889501600137224) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307430383788) (lf 7674674287159932289060) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 972878684850651272) (lf 9371729699350954491928) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107957911) (lf 1008911877969543232) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745107) (lf 1062930883167813644) (lf 1745107) (lf 1745107)) (node (lf 14020088513050138345532) (lf 8560090984400371990570) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6715398561535624495238) (lf 8264925058224903012382) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 68723839311917) (lf 950360685974847502) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056403) (lf 1071961172301299724) (lf 2056403) (lf 2056403)) (node (lf 3506487) (lf 8707691962986127622194) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4899282953) (lf 878301993096364056) (lf 4899282953) (lf 4899282953)) (node (lf 59927477723173) (lf 1008898683830009896) (lf 59927477723173) (lf 59927477723173)) (node (lf 8412670172895966150788) (lf 936823494652559368) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 1153019371074240532) (lf 16577781927) (lf 16577781927))) (node (node (lf 5436219401) (lf 123156242038880) (lf 5436219401) (lf 5436219401)) (node (lf 4362477615) (lf 927837189072076846) (lf 4362477615) (lf 4362477615)) (node (lf 1062963875027697860) (lf 1153019370268934152) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1144045712696787118) (lf 7674728330355460833316) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1302559) (lf 864774699660869656) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925142) (lf 8265069198701746569292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974919) (lf 846767993437601804) (lf 974919) (lf 974919)) (node (lf 9445881521099197104318) (lf 8707718980185845383210) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 26940786647049) (lf 864777998195752990) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216672815) (lf 1062965521542905892) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810645) (lf 6936714440123032567822) (lf 1810645) (lf 1810645)) (node (lf 3457353) (lf 7010609525898806263864) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 7231979464182001549372) (lf 1204359)) (node (lf 97318121808009) (lf 86869741076510) (lf 97318121808009) (lf 97318121808009)) (node (lf 4362592313) (lf 950362887279837232) (lf 4362592313) (lf 4362592313)) (node (lf 106994141370981130044981282) (lf 7231916388498450808846) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 1144003926154002462) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 864785694777147436) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035271) (lf 6272631650169745866760) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 1153012775078117412) (lf 7449976939) (lf 7449976939))) (node (node (lf 3691192343) (lf 711652312329994264) (lf 3691192343) (lf 3691192343)) (node (lf 133052920774802) (lf 918834387863830582) (lf 133052920774802) (lf 133052920774802)) (node (lf 8781650092566125265038) (lf 7674728314962298044424) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315699) (lf 8560090982201348735014) (lf 16846315699) (lf 16846315699))) (node (node (lf 352291) (lf 1008889887468552216) (lf 352291) (lf 352291)) (node (lf 8120639513) (lf 116556555026516) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 936845484885409804) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 8707691961886615994416) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3441009) (lf 8781713131959281877052) (lf 4630618117)) (node (lf 58827026571307) (lf 819747499480105000) (lf 58827026571307) (lf 58827026571307)) (node (lf 869299194305118384) (lf 950363987328352312) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 1153025967741452302) (lf 1876069) (lf 1876069))) (node (node (lf 113811198697611) (lf 954870336271843392) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015240155307) (lf 94566322470956) (lf 105015240155307) (lf 105015240155307)) (node (lf 8560262138234951729288) (lf 6936723444023752441864) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8389501005) (lf 8560081973902582349860) (lf 8389501005) (lf 8389501005))) (node (node (lf 84122774184073) (lf 774702706844860440) (lf 84122774184073) (lf 84122774184073)) (node (lf 499749) (lf 8265060184905422045248) (lf 499749) (lf 499749)) (node (lf 663625) (lf 846754799297871884) (lf 663625) (lf 663625)) (node (lf 17114783927) (lf 1153049059096592422) (lf 17114783927) (lf 17114783927))) (node (node (lf 88859811120685952419553314) (lf 9371702681051725103134) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4228358171) (lf 116009482878988) (lf 4228358171) (lf 4228358171)) (node (lf 680011) (lf 1071957873766367244) (lf 680011) (lf 680011)) (node (lf 3227943) (lf 8560226095687728234544) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134560903) (lf 3473789) (lf 8707908152260916215888) (lf 10134560903)) (node (lf 24741897609229) (lf 7822338313941447966760) (lf 24741897609229) (lf 24741897609229)) (node (lf 125907840344261) (lf 140753059340392) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 6494019607249497178132) (lf 15369543845) (lf 15369543845))) (node (node (lf 5435940873) (lf 112163273244748) (lf 5435940873) (lf 5435940873)) (node (lf 131404458746023) (lf 7527172397661583638574) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947140) (lf 6936768480020026228744) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449731119) (lf 1153022670682914852) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269907) (lf 7600878297068635340824) (lf 1269907) (lf 1269907)) (node (lf 135802505339063) (lf 1144019866925105216) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 792723697592205324) (lf 1744981) (lf 1744981)) (node (lf 14093884496544365527102) (lf 7231952432688632627242) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8486322024707295297670) (lf 7084369466302363254814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564735) (lf 950356288330924052) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 140750642249740) (lf 2056347) (lf 2056347)) (node (lf 3375425) (lf 7231970451485188653106) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110511187370119) (lf 927848735823216664) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915728511147) (lf 1144006672785571880) (lf 103915728511147) (lf 103915728511147)) (node (lf 13490512007) (lf 140746615259144) (lf 13490512007) (lf 13490512007)) (node (lf 7047274569) (lf 8707709960891962720276) (lf 7047274569) (lf 7047274569))) (node (node (lf 12013707411) (lf 1144037461594194016) (lf 12013707411) (lf 12013707411)) (node (lf 401449) (lf 9371900848231422787630) (lf 401449) (lf 401449)) (node (lf 1695823) (lf 7674674271766769500168) (lf 1695823) (lf 1695823)) (node (lf 7449976881) (lf 1153035864822644772) (lf 7449976881) (lf 7449976881))) (node (node (lf 999886538786652302) (lf 8265042148516679974936) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1515577) (lf 9371900864724097204300) (lf 1515577) (lf 1515577)) (node (lf 1827033) (lf 792726996127137804) (lf 1827033) (lf 1827033)) (node (lf 17249059040) (lf 8560226092389193351210) (lf 17249059040) (lf 17249059040))) (node (node (lf 57727112224777) (lf 900806794946347038) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691372703) (lf 140752454975524) (lf 106115691372703) (lf 106115691372703)) (node (lf 1040479) (lf 1153011674090078222) (lf 1040479) (lf 1040479)) (node (lf 3490125) (lf 8707709980683172020280) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 1153025970828460092) (lf 1335435)) (node (lf 128104447385737) (lf 774711503206318120) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362543153) (lf 1062965522348212272) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 8781442890692871716878) (lf 1876163) (lf 1876163))) (node (node (lf 909820593553129611) (lf 878307492130979886) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 61026184060967) (lf 9371846803936382615596) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035269) (lf 6936714436824497684488) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 6936741473815424745508) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893319) (lf 7084306412609045069848) (lf 10268893319) (lf 10268893319)) (node (lf 3825623061) (lf 954863184882860086) (lf 3825623061) (lf 3825623061)) (node (lf 5436465229) (lf 8707800026287440527368) (lf 5436465229) (lf 5436465229)) (node (lf 1024115) (lf 8707691956389057855526) (lf 1024115) (lf 1024115))) (node (node (lf 1400995) (lf 1143997876692516888) (lf 1400995) (lf 1400995)) (node (lf 66524279021593) (lf 1144037459111116896) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288921) (lf 140749299908620) (lf 6510288921) (lf 6510288921)) (node (lf 3359007) (lf 7231970450385677025328) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 8560172060188781084734) (lf 10000343173)) (node (lf 129204361715851) (lf 7822284270745919422504) (lf 129204361715851) (lf 129204361715851)) (node (lf 1153027620231119024) (lf 140752455139384) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258149) (lf 8707800029585975410702) (lf 7047258149) (lf 7047258149))) (node (node (lf 113811198828687) (lf 105564055994432) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524477583) (lf 7822239238048180518958) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302231115) (lf 8707610875103090622472) (lf 5302231115) (lf 5302231115)) (node (lf 110016824868412175078228012) (lf 6789203550022498926628) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 119307280490633) (lf 7084333434206809341976) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638441930803) (lf 7822347334334842257472) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085573321) (lf 1062927584632881164) (lf 123709085573321) (lf 123709085573321)) (node (lf 13872496543862660726840) (lf 7231916403891613597738) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 100617059377319) (lf 7600833264370896437278) (lf 100617059377319) (lf 100617059377319)) (node (lf 11585104751533025017882) (lf 116010422517772) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 1827037) (lf 936852081955274764) (lf 1827037) (lf 1827037)) (node (lf 3244331) (lf 8707908134668730171440) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 1153051260938453072) (lf 11208351879)) (node (lf 59926403964941) (lf 8265069178910537269288) (lf 59926403964941) (lf 59926403964941)) (node (lf 125907571875973) (lf 738665108095467528) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 6567833605142233874452) (lf 7449927719) (lf 7449927719))) (node (node (lf 106505) (lf 113262784872526) (lf 106505) (lf 106505)) (node (lf 8781505959783715651750) (lf 900815591307804718) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082885) (lf 8560081958509419560968) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485231) (lf 8560136017098110894116) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12684845205) (lf 819738703387082776) (lf 12684845205) (lf 12684845205)) (node (lf 105015642841239) (lf 918844283468480584) (lf 105015642841239) (lf 105015642841239)) (node (lf 990910679573217476) (lf 855774093314916364) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 141304358985919) (lf 7010609518202224869418) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 22542605918217) (lf 819742001921966110) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523358271) (lf 950352990869733412) (lf 8523358271) (lf 8523358271)) (node (lf 8389402717) (lf 140751447654412) (lf 8389402717) (lf 8389402717)) (node (lf 3522881) (lf 1153024870645727282) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110512261111941) (lf 107212585238552) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304812884139) (lf 7600842279266732589100) (lf 130304812884139) (lf 130304812884139)) (node (lf 1646665) (lf 6493893499862860808200) (lf 1646665) (lf 1646665)) (node (lf 7047028777) (lf 1153049057888632852) (lf 7047028777) (lf 7047028777))) (node (node (lf 1220629) (lf 139651063988348) (lf 1220629) (lf 1220629)) (node (lf 106114751783081) (lf 95665834098734) (lf 106114751783081) (lf 106114751783081)) (node (lf 100949364644900102929432590) (lf 1153022668803866632) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315726417) (lf 8781713118765142343716) (lf 7315726417) (lf 7315726417))) (node (node (lf 8191210140077751713934) (lf 8265060162915189489688) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8120639543) (lf 112158508515404) (lf 8120639543) (lf 8120639543)) (node (lf 1728711) (lf 855777391849848844) (lf 1728711) (lf 1728711)) (node (lf 141304291655872) (lf 1153049059365027882) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 57728185999369) (lf 918821193724297246) (lf 57728185999369) (lf 57728185999369)) (node (lf 140200686117023) (lf 950356289807319082) (lf 140200686117023) (lf 140200686117023)) (node (lf 2089183) (lf 8560036925811680657422) (lf 2089183) (lf 2089183)) (node (lf 3490127) (lf 8707718987882426777656) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 8560226100085774745656) (lf 77978150488493595035746308)) (node (lf 101716705222823) (lf 8265096195010743402526) (lf 101716705222823) (lf 101716705222823)) (node (lf 864796144030826654) (lf 1044951123436044330) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345441489) (lf 8560054940210190172174) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 900812294652502150) (lf 878307491057238046) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 846773498580123812) (lf 9371729710346070769708) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 99135754527527676485877828) (lf 8559928836122088685576) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108541542600) (lf 6789149506826970382372) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10268876933) (lf 7084261376612771282968) (lf 10268876933) (lf 10268876933)) (node (lf 105564995944616) (lf 8265006136212335362102) (lf 105564995944616) (lf 105564995944616)) (node (lf 114912858267791) (lf 8707709954294892953608) (lf 114912858267791) (lf 114912858267791)) (node (lf 1657385143260479536) (lf 8560054953404329705510) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 794655) (lf 927825094175735832) (lf 794655) (lf 794655)) (node (lf 66524279136297) (lf 954876379022393422) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023623) (lf 1071950177184858124) (lf 2023623) (lf 2023623)) (node (lf 3227907) (lf 7674647272159237783600) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3342697) (lf 8560226102284798001212) (lf 1089541)) (node (lf 6789194545579406164104) (lf 8264925063722461151272) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691389105) (lf 950367285460631602) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892515) (lf 7231970431693979353102) (lf 1892515) (lf 1892515))) (node (node (lf 9887797121270128132100) (lf 100066497888310) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61027123585067) (lf 9371864818334892130348) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107668971721) (lf 8707601867903835865096) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943787) (lf 8781415881189735350308) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282224791) (lf 756688308335345688) (lf 12282224791) (lf 12282224791)) (node (lf 417829) (lf 100063880609846) (lf 417829) (lf 417829)) (node (lf 6510223439) (lf 1153049057083326472) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 8560145025396877279270) (lf 2023543) (lf 2023543))) (node (node (lf 774711505958748292) (lf 7379454321087469649950) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 105565532897448) (lf 950360685572194312) (lf 105565532897448) (lf 105565532897448)) (node (lf 14564368585) (lf 140749434142732) (lf 14564368585) (lf 14564368585)) (node (lf 3178789) (lf 1153024870511509552) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 1153035866567475262) (lf 13221798021)) (node (lf 1053937981793255562) (lf 7527172394363048755240) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1663171) (lf 140752455172156) (lf 1663171) (lf 1663171)) (node (lf 827429) (lf 8781713106670514438158) (lf 827429) (lf 827429))) (node (node (lf 927837191354310790) (lf 1144019869408149568) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105015105904807) (lf 7527136368864564609070) (lf 105015105904807) (lf 105015105904807)) (node (lf 13893197963) (lf 7231889363602151653384) (lf 13893197963) (lf 13893197963)) (node (lf 1067481769849749676) (lf 1153019372147982372) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 972878684850667668) (lf 8264925054926368129048) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 93696104730989123407757334) (lf 954868682172563520) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159329751240) (lf 792714901499052044) (lf 123159329751240) (lf 123159329751240)) (node (lf 17114816747) (lf 6789203553321033809962) (lf 17114816747) (lf 17114816747))) (node (node (lf 100617059360903) (lf 6715398556030482104350) (lf 100617059360903) (lf 100617059360903)) (node (lf 1024061) (lf 17181597708) (lf 1024061) (lf 1024061)) (node (lf 2056415) (lf 936853181466918924) (lf 2056415) (lf 2056415)) (node (lf 3359031) (lf 1153052358302613552) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3539327) (lf 1153052362329145452) (lf 1122313)) (node (lf 59927477755949) (lf 954855488301465640) (lf 59927477755949) (lf 59927477755949)) (node (lf 7822338331541218279556) (lf 846751500762972168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 6789203541226405904404) (lf 16577847527) (lf 16577847527))) (node (node (lf 5436219405) (lf 116559172304980) (lf 5436219405) (lf 5436219405)) (node (lf 1450033) (lf 918829989817319470) (lf 1450033) (lf 1450033)) (node (lf 130306960662733) (lf 6936777487219280986120) (lf 130306960662733) (lf 130306960662733)) (node (lf 1144045712696983758) (lf 8560145024297365651492) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14765490330) (lf 7822284261949826400280) (lf 14765490330) (lf 14765490330)) (node (lf 135802505322663) (lf 1008916275747618888) (lf 135802505322663) (lf 135802505322663)) (node (lf 729159) (lf 1071946878649925644) (lf 729159) (lf 729159)) (node (lf 140204310388927) (lf 8781496949281563050026) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 57728185999399) (lf 7822284265248361283614) (lf 57728185999399) (lf 57728185999399)) (node (lf 4228243487) (lf 950362886474530852) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 140753461166092) (lf 15101305037) (lf 15101305037)) (node (lf 3342661) (lf 1153035865762168882) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 8781713129760258621496) (lf 1335429)) (node (lf 128105521160359) (lf 1008893186003435550) (lf 128105521160359) (lf 128105521160359)) (node (lf 1144019320927797406) (lf 950360688256548912) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1153045214564942032) (lf 6789194530728616263694) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 2885787659) (lf 107212987891742) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877763674276) (lf 819749698234925100) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912455614661) (lf 6789068426640514777096) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541313192) (lf 8560036937906308562980) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 954846693886673028) (lf 7822131139562495524888) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 100067571941522) (lf 7822320307239519846454) (lf 100067571941522) (lf 100067571941522)) (node (lf 8781650092566125297862) (lf 8560145008904202862600) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990771) (lf 8560081975002093977638) (lf 1990771) (lf 1990771))) (node (node (lf 794689) (lf 954846691940007960) (lf 794689) (lf 794689)) (node (lf 8120705081) (lf 113258020143182) (lf 8120705081) (lf 8120705081)) (node (lf 1777753) (lf 846773490995822604) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 7010591507102250238000) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 8707908141265799938108) (lf 4630585349)) (node (lf 8560118009301034123400) (lf 7084369471799921393704) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197728441) (lf 140751649783858) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 1153024868229808142) (lf 1990851) (lf 1990851))) (node (node (lf 5301985295) (lf 918839888039215168) (lf 5301985295) (lf 5301985295)) (node (lf 91277957943850287122169870) (lf 954857687324721196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262142083443769540) (lf 6494001586253917896712) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 6936768495413189017636) (lf 1941613) (lf 1941613))) (node (node (lf 31337759285257) (lf 6715389545532692463640) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825508373) (lf 900825486644019264) (lf 3825508373) (lf 3825508373)) (node (lf 6510223437) (lf 765690004797243404) (lf 6510223437) (lf 6510223437)) (node (lf 17114783987) (lf 1153035864956862502) (lf 17114783987) (lf 17114783987))) (node (node (lf 1026915284114751620) (lf 8264898036627138740254) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 105565532782744) (lf 1044951121154342920) (lf 105565532782744) (lf 105565532782744)) (node (lf 14564270233) (lf 936849882931986444) (lf 14564270233) (lf 14564270233)) (node (lf 3326245) (lf 8560172052492199690288) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3391869) (lf 1153052359242137662) (lf 2617319431)) (node (lf 26941055131661) (lf 900812292504485928) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926681115941660810297348) (lf 140752455336016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 6936714443421567451156) (lf 15638241445) (lf 15638241445))) (node (node (lf 5435940877) (lf 109964250021960) (lf 5435940877) (lf 5435940877)) (node (lf 131404458746027) (lf 864786794020339758) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535388872717) (lf 1153014972222357512) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 8560118002699601379364) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 7084369463003828371480) (lf 1269787) (lf 1269787)) (node (lf 135802102669491) (lf 9371954901322555981888) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728707) (lf 140747420631052) (lf 1728707) (lf 1728707)) (node (lf 2089087) (lf 8707664936990316838954) (lf 2089087) (lf 2089087))) (node (node (lf 8486322024707362447522) (lf 783713204634501150) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8389107757) (lf 1004403881503293454) (lf 8389107757) (lf 8389107757)) (node (lf 1728667) (lf 140750239547404) (lf 1728667) (lf 1728667)) (node (lf 3391803) (lf 8781478939281100046386) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40134926082057) (lf 864780748853870616) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403915789) (lf 9371954888128416448552) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302198343) (lf 1044909887320064008) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 6936804515414115024916) (lf 15503777959) (lf 15503777959))) (node (node (lf 663601) (lf 123158389522528) (lf 663601) (lf 663601)) (node (lf 401455) (lf 8265096203806836424750) (lf 401455) (lf 401455)) (node (lf 1062970472298815690) (lf 6936804508817045258248) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1144045712428351662) (lf 8560226089090658467876) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 4228112399) (lf 7527172385566955733016) (lf 4228112399) (lf 4228112399)) (node (lf 9076626847213796245654) (lf 927853681746493516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 581655) (lf 936839987327189004) (lf 581655) (lf 581655)) (node (lf 9445881518900173848766) (lf 1153025969620500522) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 57727649128485) (lf 9371810767442782191646) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216672799) (lf 1062972118612672548) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810637) (lf 7674584203072756809742) (lf 1810637) (lf 1810637)) (node (lf 3375437) (lf 7231970454783723536440) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 7674701321951836094524) (lf 1335431)) (node (lf 128104984289445) (lf 1144001175227400222) (lf 128104984289445) (lf 128104984289445)) (node (lf 4362592305) (lf 846773493344731184) (lf 4362592305) (lf 4362592305)) (node (lf 1892581) (lf 7674638246268285353998) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 1144021518340046878) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994347) (lf 7822320301741961707564) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912455614601) (lf 6493992579054663139336) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742763) (lf 6494019616045590200356) (lf 7315742763) (lf 7315742763))) (node (node (lf 3691241495) (lf 9371657641756916432920) (lf 3691241495) (lf 3691241495)) (node (lf 1089971177395601554) (lf 8265069186607118663734) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092016033906830) (lf 8560172030501967134728) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1126035163082014898) (lf 6936804525309719674918) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 417827) (lf 1008889887736987672) (lf 417827) (lf 417827)) (node (lf 35737953443865) (lf 1144030862041350228) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385241) (lf 1044931877552914444) (lf 5973385241) (lf 5973385241)) (node (lf 3293453) (lf 8781478938181588418608) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 1153051259596275772) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 9371765736944066543656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9445602264933595545776) (lf 1062965522885083192) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315726437) (lf 7674728318260832927758) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938911367) (lf 1008911880586788928) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524510351) (lf 1144008871808794668) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560262142083443769480) (lf 7010510420318724866056) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8389500973) (lf 8707655926492527198244) (lf 8389500973) (lf 8389500973))) (node (node (lf 101715094462613) (lf 774702707113295896) (lf 101715094462613) (lf 101715094462613)) (node (lf 499733) (lf 918839885153534016) (lf 499733) (lf 499733)) (node (lf 794705) (lf 855761998686830604) (lf 794705) (lf 794705)) (node (lf 16577781943) (lf 6567833617236861780010) (lf 16577781943) (lf 16577781943))) (node (node (lf 88859811084653856798556166) (lf 6420241643651337650206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4094058539) (lf 122606552645644) (lf 4094058539) (lf 4094058539)) (node (lf 1007699) (lf 140749836845068) (lf 1007699) (lf 1007699)) (node (lf 3326247) (lf 8707800048277673082928) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 8781695128555888640080) (lf 11208302727)) (node (lf 59926403964965) (lf 8265060171711282511912) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713432342661) (lf 1071986467847127148) (lf 112713432342661) (lf 112713432342661)) (node (lf 1062977070777794724) (lf 6567806583544469602324) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 401423) (lf 112161125793868) (lf 401423) (lf 401423)) (node (lf 131403384938639) (lf 7600959373956556062766) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 7010555456314998652936) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826438094895) (lf 7010609514903689986084) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1269899) (lf 7822239225953552613400) (lf 1269899) (lf 1269899)) (node (lf 101717107859607) (lf 7600977402648716738632) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704818709) (lf 801730896981164044) (lf 5704818709) (lf 5704818709)) (node (lf 14093884494345342271550) (lf 8560118005998136262698) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1384489) (lf 7822239229252087496734) (lf 1384489) (lf 1384489)) (node (lf 4362592311) (lf 950360686377500692) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956932425629850) (lf 1044949469739221004) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408193) (lf 8560136024794692288562) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110512261111943) (lf 954870333587488792) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304007577771) (lf 6715398563727063498796) (lf 130304007577771) (lf 130304007577771)) (node (lf 15503843527) (lf 6051171642093026263048) (lf 15503843527) (lf 15503843527)) (node (lf 7047258185) (lf 1153024868632461332) (lf 7047258185) (lf 7047258185))) (node (node (lf 12013723795) (lf 10939760760) (lf 12013723795) (lf 12013723795)) (node (lf 532529) (lf 1008901982096457774) (lf 532529) (lf 532529)) (node (lf 100949364644900102929465414) (lf 8560117987306438590472) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449944145) (lf 8707908128071660404772) (lf 7449944145) (lf 7449944145))) (node (node (lf 999903581552459926) (lf 900803496411463704) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362543159) (lf 1008918474770874444) (lf 4362543159) (lf 4362543159)) (node (lf 1777863) (lf 801734195516096524) (lf 1777863) (lf 1777863)) (node (lf 17249059008) (lf 8707800044979138199594) (lf 17249059008) (lf 17249059008))) (node (node (lf 31339370061833) (lf 900806795214782494) (lf 31339370061833) (lf 31339370061833)) (node (lf 140200686117047) (lf 950352991003951142) (lf 140200686117047) (lf 140200686117047)) (node (lf 778271) (lf 6494001589552452780046) (lf 778271) (lf 778271)) (node (lf 3359055) (lf 8781496956978144444472) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597579) (lf 3195235) (lf 7674728343549600366652) (lf 1597579)) (node (lf 101716705222793) (lf 6715398561528040243240) (lf 101716705222793) (lf 101716705222793)) (node (lf 11806208975238779568176) (lf 1071972721602969648) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876131) (lf 1153018271159943182) (lf 1876131) (lf 1876131))) (node (node (lf 3020005387) (lf 878307492667850806) (lf 3020005387) (lf 3020005387)) (node (lf 34637904994319) (lf 7600977387255553949740) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912455598217) (lf 7010501413119470108680) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 7010528450110397169700) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282175639) (lf 7379454317788934766616) (lf 12282175639) (lf 12282175639)) (node (lf 466995) (lf 9371900852629469298742) (lf 466995) (lf 466995)) (node (lf 5436465229) (lf 8781587002582412951560) (lf 5436465229) (lf 5436465229)) (node (lf 8389599317) (lf 1153022670817132582) (lf 8389599317) (lf 8389599317))) (node (node (lf 1466531) (lf 1143997876692549656) (lf 1466531) (lf 1466531)) (node (lf 106115288719529) (lf 1144037459111149664) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901705) (lf 828760191729549324) (lf 8120901705) (lf 8120901705)) (node (lf 3408159) (lf 7674692308155511570480) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 8707746012778725933118) (lf 11074084997)) (node (lf 783720904639398026) (lf 8265006128515753967656) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1153027620096901296) (lf 950373883201585212) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 893029) (lf 8781587005880947834894) (lf 893029) (lf 893029))) (node (node (lf 783713206178758790) (lf 105561169879104) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403519221927) (lf 8264961095818015064110) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893214411) (lf 8781397851398063046664) (lf 13893214411) (lf 13893214411)) (node (lf 130307900154029) (lf 6936777502612443775012) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 119309428007061) (lf 7379481339386699038744) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772796967) (lf 8265069192104676802624) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556937) (lf 1071934784021839884) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523849851) (lf 7674638261661448142890) (lf 8523849851) (lf 8523849851))) (node (node (lf 96218610196615) (lf 7822194193255813709854) (lf 96218610196615) (lf 96218610196615)) (node (lf 1548349) (lf 116010825220108) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 1044938474622779404) (lf 1810643) (lf 1810643)) (node (lf 3309867) (lf 8781695110963702595632) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 1153052360450097232) (lf 13355835527)) (node (lf 33538393350181) (lf 927833890268758056) (lf 33538393350181) (lf 33538393350181)) (node (lf 125908377247941) (lf 747672307484426248) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 6789194534027151147028) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288440841) (lf 113262784905294) (lf 3288440841) (lf 3288440841)) (node (lf 8781442908838841073806) (lf 9371846805035894243374) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323595) (lf 8707655911099364409352) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452495) (lf 8707709969688055742500) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14832607381) (lf 9371765728147973521432) (lf 14832607381) (lf 14832607381)) (node (lf 135802505322675) (lf 8265069196502723313736) (lf 135802505322675) (lf 135802505322675)) (node (lf 8117540287063797563540) (lf 882795691481792524) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141304358953199) (lf 7231970447087142141994) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 57727112241189) (lf 9371765731446508404766) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823350956079) (lf 950356289404665892) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241820749) (lf 1062977062656868364) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 7674701316454277955634) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261243017) (lf 89620399226904) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915728511141) (lf 7822203208151649861676) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874309) (lf 6789041405042750504968) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 1153051256911921172) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5704425491) (lf 6198817661073102192664) (lf 5704425491) (lf 5704425491)) (node (lf 106114751766697) (lf 1144009971320422446) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912858300615) (lf 7010609499510527197192) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315726385) (lf 1153051257985663012) (lf 7315726385) (lf 7315726385))) (node (node (lf 253977) (lf 918817894920978456) (lf 253977) (lf 253977)) (node (lf 35737953558569) (lf 1144026463994839116) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023635) (lf 882798990016725004) (lf 2023635) (lf 2023635)) (node (lf 17248813248) (lf 1153051258388316202) (lf 17248813248) (lf 17248813248))) (node (node (lf 97318121824421) (lf 9371864810638310735902) (lf 97318121824421) (lf 97318121824421)) (node (lf 105015642808479) (lf 950357389318963242) (lf 105015642808479) (lf 105015642808479)) (node (lf 1826975) (lf 6494019603950962294798) (lf 1826975) (lf 1826975)) (node (lf 3539279) (lf 1153025970560024632) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 1106053) (lf 3359067) (lf 1153035866164822072) (lf 1106053)) (node (lf 97318121824393) (lf 954849990474891294) (lf 97318121824393) (lf 97318121824393)) (node (lf 1144019871287656622) (lf 1062965521945559082) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9445746397716005191888) (lf 8781415869095107444750) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 900812294652502148) (lf 900827138461597726) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8707709976289488486564) (lf 7379517379178834346028) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99135754491495030974873608) (lf 8707502788712033533960) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 128108541542568) (lf 6936723459416915230756) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 14295441557) (lf 7379409281792660979736) (lf 14295441557) (lf 14295441557)) (node (lf 450611) (lf 864791192066850870) (lf 450611) (lf 450611)) (node (lf 131405666967695) (lf 1153024867827154952) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657385143260282928) (lf 1153014974235623462) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 532505) (lf 927825094444171288) (lf 532505) (lf 532505)) (node (lf 66524279136281) (lf 1008919574282502222) (lf 66524279136281) (lf 66524279136281)) (node (lf 1630359) (lf 140748897206284) (lf 1630359) (lf 1630359)) (node (lf 3252619) (lf 8707664940288851722288) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 3178861) (lf 8707800054874742849596) (lf 872488965)) (node (lf 8560118009301034123428) (lf 783718702192640040) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 141300197744825) (lf 1044951123972915250) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 7674692289463813898254) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 107214598537270) (lf 1171471) (lf 1171471)) (node (lf 61026049810447) (lf 927836089292013612) (lf 61026049810447) (lf 61026049810447)) (node (lf 119311039013001) (lf 8781388844198808289288) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846250155) (lf 1153014974101405732) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282159239) (lf 756688308603781144) (lf 12282159239) (lf 12282159239)) (node (lf 417813) (lf 1144014369366966326) (lf 417813) (lf 417813)) (node (lf 663631) (lf 1153051256106614792) (lf 663631) (lf 663631)) (node (lf 8523817079) (lf 8560226090190170095654) (lf 8523817079) (lf 8523817079))) (node (node (lf 1026915284316102818) (lf 7527028273677414498334) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 105565532897432) (lf 1004403881100640264) (lf 105565532897432) (lf 105565532897432)) (node (lf 14564368537) (lf 846777889042399244) (lf 14564368537) (lf 14564368537)) (node (lf 3195173) (lf 8707718983484380266544) (lf 3195173) (lf 3195173)))) (node (node (node (lf 882795696851320965) (lf 3187075) (lf 8707908142365311565886) (lf 882795696851320965)) (node (lf 1417261) (lf 7600959370658021179432) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 950373883335802942) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 6493992585651732906004) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739465) (lf 1144021520621748288) (lf 1006739465) (lf 1006739465)) (node (lf 96218744414351) (lf 7600923345159537033262) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 7674611221371986198536) (lf 1679437) (lf 1679437)) (node (lf 130307833036972) (lf 6936804524210208047140) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 7969822186296669536392) (lf 783709906099617816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015777091763) (lf 954868682440998976) (lf 105015777091763) (lf 105015777091763)) (node (lf 123159329734856) (lf 801722100888010764) (lf 123159329734856) (lf 123159329734856)) (node (lf 139654823035114) (lf 6936777505910978658346) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 127005875364007) (lf 7084333437505344225310) (lf 127005875364007) (lf 127005875364007)) (node (lf 8389107757) (lf 17181696012) (lf 8389107757) (lf 8389107757)) (node (lf 1826971) (lf 1044939574134423564) (lf 1826971) (lf 1826971)) (node (lf 3408183) (lf 6936804531906789441586) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2751668233) (lf 734173610880778264) (lf 2751668233) (lf 2751668233)) (node (lf 59926672416781) (lf 9371900844932887904296) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412634141899923931268) (lf 855758700151930888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 6936777493816350752788) (lf 16040911047) (lf 16040911047))) (node (node (lf 401417) (lf 116561319788628) (lf 401417) (lf 401417)) (node (lf 3288719405) (lf 8265069182209072152622) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629957) (lf 7674647250169005228040) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144045712696983726) (lf 8707718976887310499876) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 120958896783508) (lf 8265006119719660945432) (lf 120958896783508) (lf 120958896783508)) (node (lf 7010591510958326464662) (lf 109959485259848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974937) (lf 140748494503948) (lf 974937) (lf 974937)) (node (lf 9445881521099734106334) (lf 1153024870108856362) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 57727112241161) (lf 8265006123018195828766) (lf 57727112241161) (lf 57727112241161)) (node (lf 8523341871) (lf 950363985986175012) (lf 8523341871) (lf 8523341871)) (node (lf 1843421) (lf 6493920524759159963662) (lf 1843421) (lf 1843421)) (node (lf 3408201) (lf 1153049059901898802) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1153051259327840312) (lf 1597573)) (node (lf 128104447402121) (lf 1008893186271871006) (lf 128104447402121) (lf 128104447402121)) (node (lf 1581121) (lf 1004403883784994864) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 6936768483318561112078) (lf 876645) (lf 876645))) (node (node (lf 2885804043) (lf 89620801880094) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877965025444) (lf 819749698503360556) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 128106595147973) (lf 7674512142180183867400) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108407095464) (lf 8707610890496253411364) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1237015) (lf 8264852997332330070040) (lf 1237015) (lf 1237015)) (node (lf 133053122240674) (lf 900819989085880374) (lf 133053122240674) (lf 133053122240674)) (node (lf 8191291231262545068174) (lf 8707718961494147710984) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 942131) (lf 1153018272770555942) (lf 942131) (lf 942131))) (node (node (lf 303139) (lf 954846692208443416) (lf 303139) (lf 303139)) (node (lf 3825541145) (lf 1008922872817385556) (lf 3825541145) (lf 3825541145)) (node (lf 6510288981) (lf 855780690384781324) (lf 6510288981) (lf 6510288981)) (node (lf 3326217) (lf 7674674293757002055728) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 8781695117560772362300) (lf 1409392645)) (node (lf 8560118009301034107016) (lf 8264961092519480180776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 141300197728433) (lf 140752455090226) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990819) (lf 7674701296663068655630) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911371) (lf 927847087293972544) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122137102) (lf 1008900882584829996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7969930299079227113608) (lf 6567788562548890320904) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8389501035) (lf 7010555471708161441828) (lf 8389501035) (lf 8389501035))) (node (node (lf 3825410057) (lf 7379472332187444281368) (lf 3825410057) (lf 3825410057)) (node (lf 466981) (lf 900825486912454720) (lf 466981) (lf 466981)) (node (lf 663629) (lf 792711602964119564) (lf 663629) (lf 663629)) (node (lf 16577880247) (lf 8707908129171172032550) (lf 16577880247) (lf 16577880247))) (node (node (lf 30239724216359) (lf 756691606870229022) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228358195) (lf 140751649439752) (lf 4228358195) (lf 4228358195)) (node (lf 1008925627771322520) (lf 1044936275599491084) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3162407) (lf 8707746005082144538672) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 1153035866970128452) (lf 2617368583)) (node (lf 59926672416811) (lf 900812292772921384) (lf 59926672416811) (lf 59926672416811)) (node (lf 97926681115943859833552900) (lf 1062977069569114216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 8707601874500905631764) (lf 15906676933) (lf 15906676933))) (node (node (lf 122889) (lf 1008918477656555596) (lf 122889) (lf 122889)) (node (lf 131403384971407) (lf 864786794288775214) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162573) (lf 6567833598545164107784) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735119) (lf 8707691955289546227748) (lf 8523735119) (lf 8523735119))) (node (node (lf 253979) (lf 7379517368183718068248) (lf 253979) (lf 253979)) (node (lf 105015777091751) (lf 105561438748736) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 747687700647411724) (lf 1990867) (lf 1990867)) (node (lf 14093884496544902529118) (lf 1153019372550635562) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8486285992611741450374) (lf 783713204902936606) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559213) (lf 140751649488910) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 936856480001851404) (lf 2056395) (lf 2056395)) (node (lf 3522875) (lf 1153022671622438962) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760605869319544422404) (lf 878307490654584856) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59927477723149) (lf 92367299215400) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893181639) (lf 1062924286097981448) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 8707691946493453205524) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 123156242071648) (lf 1204243) (lf 1204243)) (node (lf 3288703017) (lf 954858786567913518) (lf 3288703017) (lf 3288703017)) (node (lf 1062970472097464516) (lf 7010591485112017682440) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449976937) (lf 8707800041680603316260) (lf 7449976937) (lf 7449976937))) (node (node (lf 86441664369572064459407374) (lf 7600959361861928157208) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9076653869361651826838) (lf 954875279242330188) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038938879508502) (lf 1062940778772611084) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9408965512754617893054) (lf 7674728333653995716650) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31338833158153) (lf 7822320294045380313118) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823216607263) (lf 1071972720797663268) (lf 69823216607263) (lf 69823216607263)) (node (lf 794719) (lf 8560027918612425900046) (lf 794719) (lf 794719)) (node (lf 3391821) (lf 7674692312553558081592) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 8560145037491505184828) (lf 1597575)) (node (lf 101716168319113) (lf 1144001175227432990) (lf 101716168319113) (lf 101716168319113)) (node (lf 4362575929) (lf 1004417077924724784) (lf 4362575929) (lf 4362575929)) (node (lf 1925349) (lf 8560081961807954444302) (lf 1925349) (lf 1925349))) (node (node (lf 11476885643) (lf 878307491728326696) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994343) (lf 900814491527741484) (lf 34637904994343) (lf 34637904994343)) (node (lf 128106595147913) (lf 6567779555349635563528) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960491) (lf 6567806592340562624548) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268893331) (lf 6420223625954293252120) (lf 10268893331) (lf 10268893331)) (node (lf 4094107699) (lf 8265096208204882935862) (lf 4094107699) (lf 4094107699)) (node (lf 1712209) (lf 1153029265873731592) (lf 1712209) (lf 1712209)) (node (lf 8121114709) (lf 7674674288259443916838) (lf 8121114709) (lf 8121114709))) (node (node (lf 1351843) (lf 9371954879332323426328) (lf 1351843) (lf 1351843)) (node (lf 66524816023593) (lf 1144030862041382996) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288969) (lf 1062946276330831884) (lf 6510288969) (lf 6510288969)) (node (lf 3326221) (lf 1153022671488221232) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 1153052359107919932) (lf 4630683653)) (node (lf 96218878664843) (lf 7379562412976084877352) (lf 96218878664843) (lf 96218878664843)) (node (lf 1153027620231151800) (lf 1062972119954849848) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 860261) (lf 1153029266276384782) (lf 860261) (lf 860261))) (node (node (lf 113810124955783) (lf 1008913531800387648) (lf 113810124955783) (lf 113810124955783)) (node (lf 131403519221931) (lf 1144008871808827436) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262142083443753096) (lf 7674593206973476683784) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315497005) (lf 8781442902787499622436) (lf 7315497005) (lf 7315497005))) (node (node (lf 101715094462601) (lf 9371720692151699734552) (lf 101715094462601) (lf 101715094462601)) (node (lf 303125) (lf 918839885421969472) (lf 303125) (lf 303125)) (node (lf 114912858317001) (lf 936826793187459084) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144050111280365750) (lf 6789194546121779052586) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88859811120682653817520134) (lf 7379472335485979164702) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4094058523) (lf 116009885581324) (lf 4094058523) (lf 4094058523)) (node (lf 1007691) (lf 855787287454646284) (lf 1007691) (lf 1007691)) (node (lf 3162411) (lf 8781587024572645507120) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 1153049061915164752) (lf 13355786375)) (node (lf 33538124898317) (lf 918826691014000680) (lf 33538124898317) (lf 33538124898317)) (node (lf 125908377215173) (lf 140753327775852) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 6789167512429386874900) (lf 7449944167) (lf 7449944167))) (node (node (lf 663567) (lf 954876383787122766) (lf 663567) (lf 663567)) (node (lf 131404458745999) (lf 7822320302841473335342) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114947084) (lf 7231916385199915925512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110621361574202983892762670) (lf 7231970443788607258660) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10671579283) (lf 8264961083723387158552) (lf 10671579283) (lf 10671579283)) (node (lf 135802102669479) (lf 8265060189303468556360) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 828752495148040204) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141304358985975) (lf 8707691958588081111082) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 26940786663461) (lf 8264961087021922041886) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592303) (lf 950367283447365652) (lf 4362592303) (lf 4362592303)) (node (lf 6510321749) (lf 1062963868517138444) (lf 6510321749) (lf 6510321749)) (node (lf 3440961) (lf 8707709977384637136946) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92919001325701) (lf 1008913529116033048) (lf 92919001325701) (lf 92919001325701)) (node (lf 103915460059301) (lf 7379481350381815316524) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893165191) (lf 6124958618387998687240) (lf 13893165191) (lf 13893165191)) (node (lf 8121032777) (lf 1153025968144105492) (lf 8121032777) (lf 8121032777))) (node (node (lf 12013756563) (lf 13087244408) (lf 12013756563) (lf 12013756563)) (node (lf 97318524526761) (lf 1008901982364893230) (lf 97318524526761) (lf 97318524526761)) (node (lf 100948774286038799349235726) (lf 8707691939896383438856) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449944113) (lf 8781695104366632828964) (lf 7449944113) (lf 7449944113))) (node (node (lf 999903581552459918) (lf 900803496679899160) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 3825655849) (lf 1008918475039309900) (lf 3825655849) (lf 3825655849)) (node (lf 2023641) (lf 828755793682972684) (lf 2023641) (lf 2023641)) (node (lf 141304291655872) (lf 1153035865225297962) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 57728186064937) (lf 8265060166213724373022) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115691307167) (lf 950356289538883622) (lf 106115691307167) (lf 106115691307167)) (node (lf 1843423) (lf 6936723447322287325198) (lf 1843423) (lf 1843423)) (node (lf 3440975) (lf 1153024871048380472) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335443) (lf 3178857) (lf 8560172059089269456956) (lf 1335443)) (node (lf 128105521225897) (lf 7084333443002902364200) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115691421881) (lf 140751649767472) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925351) (lf 7010591488410552565774) (lf 1925351) (lf 1925351))) (node (node (lf 5167489035) (lf 954870335600754742) (lf 5167489035) (lf 5167489035)) (node (lf 34637770743847) (lf 8265060173910305767468) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107668906181) (lf 7231862342004387381256) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 7674611236765148987428) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671546515) (lf 7600815246673852039192) (lf 10671546515) (lf 10671546515)) (node (lf 4094058533) (lf 1008906380142968886) (lf 4094058533) (lf 4094058533)) (node (lf 5436465225) (lf 1153035862943596552) (lf 5436465225) (lf 5436465225)) (node (lf 1024121) (lf 8560136018197622521894) (lf 1024121) (lf 1024121))) (node (node (lf 1351717) (lf 6420223629252828135454) (lf 1351717) (lf 1351717)) (node (lf 106115288719513) (lf 139646433460344) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973286937) (lf 846774590507466764) (lf 5973286937) (lf 5973286937)) (node (lf 3473695) (lf 8560136023695180660784) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 8560226103384309628990) (lf 13221568645)) (node (lf 1053937981860438178) (lf 864783495485456424) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 565315) (lf 1062965523153518652) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1153035863346249742) (lf 7315693637) (lf 7315693637))) (node (node (lf 927828394254614662) (lf 107215269593152) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015240155279) (lf 819750797746552878) (lf 105015240155279) (lf 105015240155279)) (node (lf 15772262603) (lf 1153012773199069192) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 7010564478907416199204) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 119309428007049) (lf 7527055291976643887128) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638441930791) (lf 927847084408291392) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008921229322191048) (lf 140747017928716) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1024123) (lf 8560081977201117233194) (lf 1024123) (lf 1024123))) (node (node (lf 127005338443943) (lf 774706005379743774) (lf 127005338443943) (lf 127005338443943)) (node (lf 532541) (lf 122607894986764) (lf 532541) (lf 532541)) (node (lf 1810635) (lf 1062952873400696844) (lf 1810635) (lf 1810635)) (node (lf 3326251) (lf 1153049059767681072) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 8781713156148537688168) (lf 11208417415)) (node (lf 26941055082509) (lf 927833890537193512) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747289221) (lf 765686706262343688) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 8560081965106489327636) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435924489) (lf 1008922877850550356) (lf 5435924489) (lf 5435924489)) (node (lf 8781505959783715651726) (lf 7822338317239982850094) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871749) (lf 8781442887394336833544) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452463) (lf 8781496945983028166692) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12617728148) (lf 7379562404179991855128) (lf 12617728148) (lf 12617728148)) (node (lf 100617327796375) (lf 8265096218100487585864) (lf 100617327796375) (lf 100617327796375)) (node (lf 990910679573217428) (lf 936838887815544844) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 141304358953151) (lf 7674692304856976687146) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 26940786663433) (lf 7379562407478526738462) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228309039) (lf 1004399484933111844) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 140753058463756) (lf 8389369941) (lf 8389369941)) (node (lf 3178821) (lf 8560145031993947045938) (lf 3178821) (lf 3178821)))) (node (node (node (lf 756688309476966532) (lf 107212585271320) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304007577765) (lf 8264925065921484406828) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 6936615357632695353352) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 1153052356423565332) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5704458261) (lf 6346391613663047041048) (lf 5704458261) (lf 5704458261)) (node (lf 97318457409704) (lf 1144009971320455214) (lf 97318457409704) (lf 97318457409704)) (node (lf 131405666967755) (lf 7231970428395444469768) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315529777) (lf 1153052357497307172) (lf 7315529777) (lf 7315529777))) (node (node (lf 4362330137) (lf 918817895189413912) (lf 4362330137) (lf 4362330137)) (node (lf 35737953558553) (lf 1144026463994871884) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728663) (lf 936842186350477324) (lf 1728663) (lf 1728663)) (node (lf 3187075) (lf 6789203556619568693296) (lf 3187075) (lf 3187075))) (node (node (lf 101716168335525) (lf 8265069173412979130398) (lf 101716168335525) (lf 101716168335525)) (node (lf 140200551833775) (lf 950360687853895722) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843297) (lf 6789167509130851991566) (lf 1843297) (lf 1843297)) (node (lf 3391829) (lf 8560172056890246201400) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p31047 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x187c0e947818f0200123bfc6510d851a4e35385d48c67065c833446b89ce137c2ea41ab832e19340d543098ca20a560cb81aa835b01742c541a7888211aa0d2c0610b15065602d81ce81ef024c3764049832e069a012c049032e0c240d58041191e31ac012800b035a091c86f8d13032a03dc193833519ce3404186827705060a546638d1b034a0234268877f04690c263288692835b01240cb81a70ca242d2024c197009206b4679831d19ce0cc487641ad843234640248197035a339c3c18d010c660cd466387b9191d06b610c8d190c6e07fc65b8659009207540ca80f7032e0c241838327191e01040d686510ca6346c689843f0f72331c14986950366184c3d8884910391ee68348041032e090c87588988f07012485b8049073a0f42024c0f719b2065c8788cc721e6339c0248cf30432346431990b91a0118ce1d88d0b068e0c340798335191d01260248d1b050618ca024d0f319ce43c46638247032a03dc0cb869521c23404635808d0662323c079830d052a08d43dc87830f620122879d0f1198e091c0ca8307076a34041418c6b1a36023434a90f3063a33ca879ccc703aa03dc0ff8219196e0a4c68c86590366437411a50f184f209dc68d8d0121c303dc8708cd8a1df211c3d741958322064c65b8cc721de07fc679819504ee18ce1958d00832b065467381930c66331a876cc8f008203cc87681aca1df064c663819721de194413c81a6a1df43bc85a46939a3603dc3498cd8a1bf065c0228653035542d668d80f719b2065c0d386938c9a437a0d2cd1b01ee33640cb86910d261a5468e8cc721de06940048241059e42d2877c19704ee3404190833519ce323c02080f3035643b630c83128f67197434347878f0e1eca44cc197035a194c68986511a3603dc66c8c6b09d6134444c50eb848e03dc66c8197001206b4635865104ce346a85cc283217143a6221805d0a16199c23c50e78d82439634d869d0ba90a566638cd905260a541ac8d0a809303cc0cb83130e2618b4186804103aa03dc66c80490406437a024c33917522eac65b81b10092013c0118c83012a0244871c15d0ba943861958cf30432437e37e8d18a183049c1b74633832e18cc30b8619062600641214633832e06b4004800b0626189c12140f781ee18cc67990c10662323a86ec7b110921ee232bc1fd032e0ac486e81a90c2a185c32b50dd800e00240e7861f0481436e158823ea1b3065c00481aca1af065c0d650d5a19a1e4285bc197216d434e22080450ca6119a3bdc7610ef5434622080450ca611a2867c1970c9a069a866c8470f6d430607b81972181195e0e78011048113c62bc836e89d713c42df84ea81ef065c13f827d04e2346c6808c6b198e195c07b8d130ca606ac108832b19e5432e84a8166a1931aec052882b0f2b20343ca50bf8b4a42f62f5855e8eff1dfc3db48298f261f8e41d87e281ef31ac019827f1a36134431f843f04fa34041388cc70cae1a54123819701ee06ac30c87490d7620a43c387e3089e0ed42aa8ce7217e323a07bcc6b006609fc68d84d104fa09c4663808d048e065c0fe8215196e346432c80f70eff1dfc85e40f79a3618fc21f86950326340440d8613076a1c34673831301e603dc0af4657811a091c01280450082344c647843f0c7e134405287930f0e1f8c2aa844e8c6708440cb90c51a2643240d38041191e31ac012800b001210fc0cb86170c3218cc32686511a32346c2688555089e1f7c3f1877f0f0e1ebc40d87930cae331c387c08d04b6029232bc24105220adc15a82b11a3a320c65b86930cae013c0c8861303721c3c19c831119cd432610890c7832e0692862c197008a194c0d447a990761ea2861c6a90132090a860c041034a06b4108861919e60c7467390bf81e60c4a85dc42b07a1226644c90bb03591b2634f86c8a17b1e4405250bb8ca242e637e8d1aa16f0c34187800b0c3206b285acc6b0196320a365c5e30b461822363c6c70c2e1b2a859c2810d8542c60c9804f054206d23cdc85b0f35031632586848187030c00880c496ab14cc297852716a90e5e1cb838107322462857c19d215b054c18950ab809a19640da4845833a425401180f302c11fae0aa80990ba91e2e049869f04891a3e34789a50cf227ca3c4c843108a1e243c587eb0f3212242b68130852732dc66c8293198d1a3e33d8677135d1a3634786150d1942a62fb854b0b46162a853c1e103ae328a852c5f70a7212f428750a382a205ca850c5f92105427e0c8818f03263a0284ec6a50dd1426e83c817b096f056401144b1896e15d42585097832e194c0d646a3852202a484b46a18d461a842ea50998b5a051a84bc901015a242a84ac15302aa008a849c5ad0291424642787fea11f056404d508d909e2042845c4c50a2942260cb81990455421e2fd858b0eae17523fdc78b0ff542162fc846f097a14dc287508388de144a840c5f70a7a1794303507f874626ba83ec71306251bb635282448dd71bb430f86ea82971ccc2054141829615e40a0507b812e090a83cc11f02ae05ea83bc37507aa41d61838342a0e701f425950718dea1bc4816506fa0de06340c18a0ca0df27a40c28b48a0db05440ba506ba0d60e2c1bc8b06a0d725a41ba8958a0d318ac30b9067808206b26aec0f30621327e0c781a298d3327c018802b18d1327e6ae8027193d) (ReplayFast.packedGroup 6 0x189c11e91a980320c4a2adc5a50bd2156a8d3c151223f04640ba47558be61d5288dc5fb223d44662fe911aa147152c88c42a783260a9a647c19b191d06560cc8194a11717f4851478b83361e2a83ec5f9211541ee0ce907c8ddb066c37644638882118a234c44108d11c562a7871499cf066c83d40f98aa203e20d4c197035107460cc81d083a706640e9423d833608f2306c5f70c1918262fb86088c0f17dc30341cf8332073a0e6c1990399072e0cc81ca8ac7152c2b1455d8a9615722b0c54b0ac11196220846488cf1104233450f8bf2143a23cc44308f109160cd8244847f066c11f42438336090a120c19b048114462fc85108a1b17e428645138bf2144a28ac5f90a291dbe2fd876e8ecf17ec3b3476b8bf61daa650c025194103de07b8ce6862706741894311833a0c42187c19d061d35760ce8d5c82f317f40bc41738bfa05ca0bac5fd02e91da62fd87688edb17ec3b651878b52461a89dc72d227543ee0cc90faa187066c861465784e2195a840c5a9210141e62fe9078a34b008c42681170285468e2f3860b8bee16a430551a1810a1a3466d519f80a201fc8cec009017d466e0a8812507fa05ee2fe817aa0db17f4836519988e2162a8cbc0130219465625e84ec82ef17f40bb51918bf64642895c4012255464e3108686a3230494200906ca23f1cc488f518f8b1205128c6c5f908de162a8c5c331066e3b1a3cec7cd0f39461e2fb91868fe720643f951898c9a1a228c3c5e50a7a18228c2c5870969460e2fb87750c151fa642087e8a3031cec41e885990b617cc42c8750a2971d048a5517f8aa2162a8bec38522f71ca439d51138bfa100488950838bfa02ec84145578a92155a8bcc5f70c1545de2368488a2eb07ec654516d8282050c08e83a490871cec367916d108545ce2fb85ab0c1532f602e80c0994f348c65381dd19791fd642d87f4a2e317cc39386d10e121d542b4d127105d0d162b485670689156e2a5855aa22f152c88b516f8cfa1674035846d0a4212228b6c709106b20dc41a47c38fba1f0a3e0c861106e1f023eac7ff0fa945ae33b848886d312f42ea436786ce16241b45169820e04742d38144a2cf141c061512b8b8616ec8955165a12a058285fc54b217d458e1a187c787761f1c3e6c84f0f991f1642d87c4a2c3179c0a885fd023216ac836860b1437108c0b24a1994361c7c50c51258bd6449236dc6db22b9457e893883ca2bb1cb43988630a2b717ec89f83fb0b121da285ec54b2179456637b873a8fb71f743ed515790c21fe641b87f8a0eb1ca41bd9074a2ab167433b873aa2a7054489651518cc61a228a7d09502c945360578022a29717cc39583e30ea145262fe83f3225a446c0ab8022a1e3152c87847a38fba1e8a8a3c3331d8945161a187c990821f228a1c85905ea216c3e9841ca28317ec1fd87690ba605d289fc5fb07f641b289ec7450e8618c289dc54f0e861c522afc54b0abd156e228855aa273192436151378a96156a40bc819102d021e239858a810b02140038086a26b1974899c6490d1144c636d86df0c6144be1bc8342a25b17f41f9912b824a05d2894c15102c9449e42d8858a24b041c0b151238be61cac1f68750909b041408080228fff213c42647e789161ffc42787e69003210440051218232051288fc65d0ecd4236846884c8f4320643d0511d823a1ccc1b546cb8bee1b2a88dc15902e9068e01c81a2a23316942f5855ca22f17a4228855c8cdb19b4335858aa22b1a9437351138e661da2689c1990cda344a85dc199074a0d5c2c5866d217542b6313862b21591e6640c8798a223198c887c6490d0d443612386c2a21703dc6738025064a3282884c0f719ce009418f8ca0a20f025c2ea4293833a0a4a86dc69f21b5441631386c2a207192433182090d0d440621783d081ef03dc6798025065e328287fc19d06b2198c10482b9039943f634c828c854f1a5c153808f046943ee15d86630412065287cc0590b1543de079830d833a0c3287ac65d0dcd43ce04782a1046943c62f1855ea17701840e750b9821a42d62f58164991f024c6474cb7887e13442274c8f856a09023d7c6490d8106ce87787a48363077465b40f7a17606740128ca1031e42e419c83470692342c65b90b50362346431d865903ba068c3d288470f5e06dc0d9804f05220a7c1548c8301ee331a0d8c1b1033a00946508337191e03cc18986190c42087c34350ed8cb219fa85dc1b1048e43b485d8d00a1db0094650826918d543ae32f8630a1c3109415f83029a3b11cc0114d1b811a02925d5c43f0aaa11320d8ccd9004a32840d881d7196e07541a4819d03da346433181d100be01840098ba917560c4430c87110b160ea42d6868a862b067418a47b7833a187c31381d3062b004c18a41b183620d2485c4293802200640e98621062906c666c819d196e06c4148829905260a6c64180f781ee34720d8ccd9004a32840c781b1108e1e948708d1b0f6e068a85ac02519421ede0188c6a836332dc66c90b90f6e1ebc0ce80251942063c19c90b50362184432d8003009e347464190e1046a331c35282cf01260912870c0251942097c63550b9833a0c340128ca101e60cdc64750b5804a32840c78339069232dc0eb81b2a0cf16942c54d1b804a19146504d1380c2074244cc6990d851ee63dd878721611e0e163805b0482)) (q (ReplayFast.packedGroup 6 0x456c2e08745225245e4121842b25761db45aa872116362bc41838f4896ab173c2e080bb0dbe0b5489e82290d0619242a284ef16aa3f967f283251de54afe89f811f021a01042c4815107f605dc94e842d086244a42e0876f25764a9495ec2cf04794aee3908aaca5731c7c6cf52b78f521e4a6cfc39d24a2367c95ac72316314ace0be89d89b3f0c1c6cf46b98d721d2a6cfd2510746367c958c723251d367e8a283a307f6054489f81770b12047c08680411b3e4abe17e83cf050a0a3c0b2878b0b820b3c3b74d9fa4a2367c956c7231555367e92883c50746451489f811f021a0104021803b001e00341fd929d073a43dc6cf823d1e924aae3918aee9b3f0bec9558d9f1f02097c75e52ab82a20fec0bb80bb05f644fc2c48579085a05748bc915b0eda173c36f82d5227a08a4324868309de2d542a28fe4a4a30e8c4cc925103122e627a4c3df04623d22928c3a3228a179c3b891790aee15e48a0926aa28b0e8c1ce9145073a0e8c1b9871f0e424942952d2a5255a4aac79c82691ae54ab6124825f04ba35e2955c25104a63632952d2a51d5a354c12b8e94a54b4a946a882631d354aa6124826104ba3d8a953c25104aa3e82952c24d049635628cbc007232d4a8e1f183e707d22712950c6d120994a7e33b91709423265c0be8a10a53b002400c810ca52f166494b529b8086069a94cc7c910be452a94bc5930b42262a249c4a50926162a94ac6610cbe162a949c6e505b94a464c6859b171d4a3e933898ca51b27640be8958a51706044ac528984a209747a15147a512451c7ed528986420c9477052878bae14d442c52858e56216642c85eea507255c0be89d6a50317f42fd840ca4ff044c83a527d963628241f68b96a4f703cc0865279973e0fb450945578892155a936d26d131d49de38f8b90a4eb49d44888185132549d60c4927382fa2832938c7111ab949be0be8a14a4db05f4504526b933249a60be8a12a4cf05f450352538bda05928a2c373228a498c3919252a4cb10b48bc52638e4626328a2d145133149862eb85eea4bf0f8c83a525d931a496e3918998a4b31c8438f8b1aa4af1c8438f898ea4ab45e420f857902e945165929145173d494e58c8b95228b452c1f18113060e1cac8a25251931e2c6c5cb8b9302261ca48a583e3060e45168a2885ea49f174c2e08160a49b10b420f8e76a14701f41d0811d2125116622c810b2145216642c880ea397002404048058b22472a264c4c91009492e3688754a4930bb43688708a48f024c011478381261e0a3bfc69f0efd49161fc86e30ed9490e2c4817aa483071401151dd87ce477291fc3071efd48f60dd8226a4771a043418630a47306f411252378d3218c291ac3f90ed1432e00490caa4670af43745231800e07423d6c7e50f5948be7d885551cc548b62d59226a45705640588172a45311e42c552278bce45e23f9c7f310c5487e40587e90ade1cec244810f06e6487a912c32f1acd215e6d6832f1abd1f3e3e78856a447130427752218236020a90fc06502914876237850ca43704740a4521980e2046c0a15217859e427290ac4bb1009484e2e884eca423010c234520f88d2193c276520d82f6482e05780b5004548262f691c8a19717b4865520789f6034438452058e564702901c4bd0a29480632981a6a3ff046484551fd8b7a058a8fdc589029147e63fc8814a3ef04640a451f5823646928f9c46f0a8547c602a8226a3df111c89b51ed8b0a1452549c40102e91f9e22485dd0fce155a548ca930e3e2a428ead1d510c147ae27a91570e9d47a605b908aa3cf179c0b251e58b1205d28f1c5e70b5218228f0c5cf09dd477e39984010edd476639e872723b1021e02c8086a3bb1b443a951db8e7a4766367874ea3af16dc3a7483f8b4620fa8eac7f909f1474e393874ea3a300ec040484f909e17528bdc38722f5473e237850ea39b1304274483b824e20ea8e5c4490aae134c3f88802a39305440b051c78ff620e28b2c5e722c945ae236916aa38b047c01151c38e4e470639e85f4a37f1acc38351bd8af2422a8ddc4bd0a1946e62f38608a36f18ec64f51b582a246ce2f58160a363047c07c51af8d421ba28c5c6b30e7e1d2a8a4c7410be944063998768a1e7192c23350db83760dba860c1c12181425e0229096a16712ec27a50ab8086119a853c6d107d61d5284dc1bb06cd32de26e85d490b71b3c27a484f8982008a424c03b007e1572423c1271083015c2c5483f8bc6181a41dc121004520de09291488f13167c3c4482d8bfa426a412c3352315068e32381a2903b066486d478383361e0a40dc19121e5206631f8cb6901b0a0488047dd8d3642ca3a8c1df214d18060f390aa836b06440da41b9832206e211ac1930469112e21f844a889b10fc226444f887e113a27bc5f109ed17be2f786008beb17cc3a8416f8bea05ba3a9c5f30ea51d3e2f9874e89f717c427d44f58be213d227cc5f109f11f3e3ee87ce8b7320642dc400590760012403c849100d1e0642487808fc321243f047a790921e9a3f8c8370fe115be420856e9017210441f4785909e1e123f7c84f0fdd201642d88048fa31f4441648098fa220923f2c7d10fc91e36406878c8c27211c40d8612900f207430945b9901616e2402c8070b711e1640485b88adf20142b740058f0a00128d6c659036f06440db51ab847e) (ReplayFast.packedGroup 6 0x21da438c6230c521b9400e816b002e02fc30d8685110221c44398e8d8d9e02ac7214cb9a46a1d9a438c87b0cee21c2656cd231e62076c77b4751995a3b0c3a88e8d03d632e29d8c441088616b42595333a4a2424a998d33326614ebe0cf932304d64cba99dd33b050d4c462fd854d08860c7e399831e9feb169c9884fd982a217527e6cd8b1b62093c6bb4ec3995a336c75981db1e190c7e08e858a862f3b0c18b8ed1063e3fd218bc319062e3b7a761cec31f9a0ca47ec53ada1ae0bf414a469ba68a1b0434d8766a757163c2f751bf8a5e46fa9d4c5e30ab94e9e17886b50e0d4af604992bca74b2adc3678aa893531b3c4d453a38cc607f432681a9000e073a9d0cb4b13d606044b5539f815a280a300c1910c014e7602a807ea737160c2b98142a733066c12186290045303e6078267186d4e5e326821b007a06a29cac61f0d894e4e2fd85f70ef14e4616c86690dc94e3e1f88432a48308dc920538d93ca11244ef538b87c227b29c4c05503a14e1e34a8234a70b4df41f385fb0bfa0f944f65383969606144f5538180b6072a9bec3d726f94dfe0558ac6a6fb17ec2fe83d907b627429bdc03b01054de602a81ce94431b443678a20a6ef17ec2fe840894870fa4521537587b626ca9b9c5fb0bfa271c1f48ad0a6cf01349b353718cd2073a9b7c69704694db602782ab26cd4dae02a8022a6d328ac1f4899ea6cf196c0da53658d7a18c29b1c0930dd94d8602880bea6bf4d7c4d6818911f94d7e0c2817d12454d763348194a6b70cbc772535983da07cc668535799b6348c3798d20a6ab00ac64f535380c2016c28753518d3e09d4647534f8062327a9a6c49d21a54d2e36a8752a69316ac0a252f58b121d9c3b4866905a60d8c0e952358c524bd491a86e4a68f0cb418d8ea8a68b1a64360508f8162423a9a1c4a30c9600fc23453418b2e47e62ed85eea3bb1d048ee4567824a0fcc0bc44f58a461b3c9a0874f0ace15ac2f791f909e94d0643088630ff2205c27a85650bdd46ce08391b2a67f165c2988858a67b3634756826d1f414cee147823ea67300fc32584a308cd4cde34f865104f21b1299ac39106f60e4c48c5311820e157278ccf191d9a3a340f18ca29e333c640ec81ef19713c6667a81db1e313c4e23d8684995b32b40f681e103f23242656cf1303e607746564f13a6223252674ceb904d2366a657cce903e607746574ce99e26076c6745333a6663b641298dbaa667095c1288d5ea6633d7c6bf82691d3d4c8e99893231af209546ac532384b64c8a998cdbf1dba094c7b1532fa65e095c1348ea2a65f360c1288d62a65b4cb49978f6b04ae3722997c25904de35ea996d0191eb6096c6db532b802a005c8ae53298a72181a993cdc304a63d9a992ced91b76097c7ce532384da3a6a990c85507514c7e1268d9ca63b3dfc7c683b91e6d4c6e75c8d6704ce3bf298cc2b726294c5e67385d4a62b1a9411f531380ee01c4011531183ce3a0a987c213218d4c3618389d8a6170c1c58f4e979d2e4c2c12a82531b454c2e760825b1aa93a5e7a68e9704da35d2984c37b072624e2732ce65065e0cc47244e659cca0cdc75d5307a60e35541248d88a60f094c1268ea8a60b35d479a825f1d2d4c0e3288048a603178c2d191788cbf197c39b52ff8ed61db4398913ca2931c9c8a452fd8bb217ba97dc0b70162008a97cc199032e08a297bc0410ac54bd631186290dd14bce30b86e8a5e3074c39886690edd4bbe2f5913689a7178426952ed8b6e13d2269c6b30b46178c36585170976476442e87ef23de134a3f9c4bb0d9e135c3f9874ea5d70c3c38987110ed1453696b91b520da05440bb810b0246453288bc5a5222d4ba630f868482d317ac0858168a5cf17ac89450b5a12a42d225bd2d702f205dc09184b6a5cb45743b6415f82be170c0b452e3a27a1b6e3b486db0ed54b867dc80dd1bb54b7e30c830ea5bb17b40b152518af2161c2594855a4a21c8442a41b38c76327c0d981b4a5b71c7c5cb52d9822a497a42ad2510e3e21541d18189131d494692883a3131a062442a479d8f3a0eea96bc157023e05d2928c72324a14b561788932a5a70e8c0c48998a4ef0c841a1485590aa49dc968cb8f0e462e6293bc85517231c8493b4b178e422c5c50287c717211eb63d6844aa363055c8d847c7829e0f1439f87c68f970f8408a8b55029e1f2c3d0816ea59f05440b152cd84be09b473052cb860e256a964c78d10454b1e2838542a4b712ec27c52558b9e1daa8e2c12323891f1e18383e10f8e2d52926c5930b3a25c28a0c77123ca45e42bb8579228147962e185c107f647941fd8768a0eb02ec0bb4855a49a1c8442a4b55822a41d242ad24d16aa495492d8854a587054c18652998226497e94c925ea51f0c1c1f083c51fa1496e92683a3257149365aa925507464a3c1d18b55258649542f3925b01fe1c8c50983e1249a05a2962c15302c54b0e1ce92c307462d5492a928ca5870e7492c52c18bce058292ac5e702a2058c2169254a0eb0f8483a52bf8e4221526cfc1891225215638f8a088b7316e442a4b559b3e1c7c1d18b551b3e4aee95792b982fa495a957c7211411456e218842b228b456c2e091289e9308f412182cf0e8a1dba5aac3a3228a0fec0a88177227e162408f810d00824abc021803b001e00342bc8d9f253a0e7487b92b9257e))) (q (q (ReplayFast.packedGroup 6 0x1dc421982e51c4105b62d190bd11f6010c98087710d96193ca1786c70d82119c30f848d02da10c4a258309073a1cdc854810f02fa52120b6c5eb0086193c23393d50206168c980942f06264d1436386cb21e61dc49de816b28c25144a1c82f9085251ec51080c30cf205b222bc4c70d96168c98087710bd60f3c93284d9085e108c2d190bd098e23ec02190f3287a115c0be8935133a25dc1f486b70cee411aa1ec4c7008643cc2d185eb0c6651fc117943ca927185c30c8746a92303cc189548fa3e201d4117548d84be36faa45c19906aa0d5ca3b93fea8d719dca35547b872651eaa44c1cb039a017c3365487a1e6434c8f84a2194e6288418b544b8c9e512aa42c95b28d3497c4ce4e21a90a0bf417c817d133a249ca34894882db3fe40b68e20a90b131c363817d126a267435b83e907864062a41c42f02bd520605593daa8ff12744248466a8fb05f449a54618206042c98087710b464ef436585eb0d8e23ec32794610d82437c34f8284a87b05f449a89270d6e0e44a1e547b8722249a098d127214d04462d08111026151e604c8244a8ef11cc8335475a1861752a39c69f048551c60cb819b050916c638f946c89b30f3c36344d589aa16c426c546f8cee415aa36c17d132951ae1769170a8d319e41f49170a8cf19e452454658ba605929dfd3bf10a5518e1f283e915e543ce24d90f2a8c31b1c1e79450a8bf07141b8545da0f61752a2dc6530c6551663249445221d515e0be8928a8ab14042ea54538c9e1a7436054518d8e193c17e93f90d82119c219862b09361274a1d8022a89f0bf421e544d8a5225caa25c28528931a7c36054478c921a14a22c61f0d814e3e17c938ea88715dc2bc836aa883014403f543f8ee20fd4880543da0123b3c0f98cf6a87708b40e081bd081950e613f86c6a86f0e4c1c88922a01b3e4c80486f7201950d61ae835b0b1550ce399876ca8633e5c80886f7201515ce2b985d4a85f186431386c0a85b10b40af45938b2616745af542b8d3e08faa14c51925f9509e32890d6a81317ac85f9408a84b3d9c7a1825d1d4d508e23b8514a84317ac2ea541f8172008a8f8d1f1045d50761e7815ea8370f9c42c46b98e7e1ae2278c57709e147c68f88080a8330fa48a4524185c2490416f46b9878e1ae2a0bc7410a5a21628f9c4b323e612c2a0ac64f2535504e02a8082a823144428a846f0a8d503e0d08edc886b0be421a540d820e057aa05c0fb02bd50268698562a80f21240a154058da6496c8e38706a80714bc369925b238e46fa92dc6d324b550061898370a7ff040c0858022a7fb066c8b24c559d6a4a9c7a04c4f8e3e1c845a34c1b9836313c37b8c54a7f727ac0be896aa52718940cd862b25254fe60aa81649ed74fe47b58fe1076a40629fcd3f91ec60ebc7a653f987720ec47eb53f78486185c86b53f5888615342c552f98c3a189434292f8a7e70af415c876ea7af169c9eb51f58af247d229fc4770a7d400e10c849b008d3ebe1928da49ee3400c80784d11b693cee2aa8d44822f045c133824d1ee1045e7d7825b1e7503e608b80f8a31f15dc8c753f18b9a42542c5862508f14fbe0aa84c5013535066a58d4104c235129f6c19d03320db29f5c57d0a9e0c4c1b644198832105c20d8fa488333e5c20c8ff6a7d34fac9f450179f3233f40fc9016a7d7105c209841b1f314fa69f48f8d08323faa9f4c41508223e2a4eec3d913b94f9e0a9819d062218b484a53e5831a060c5074bcd830606345024bcb979a2f2c2c553e38b5a32e4083849d02854f8642e87cd07751e162a485dd0f094f7e92d91c70e11210e3938842a7bb14a433b87e6a7b71c9c9ecc6cf0eaa455c92d4b0d96c61f1c58650db87fe1ccc08e83a121b54f5e08390bca7ab16a429d8608a7a7060c48953d18aea18229e7c12507fa41b22abc5dd0aad4f3633c8677123927761ea83db13b94e160c1818d121d462e2f0918a9e93024c7a447e78b221f9a9b9d38526e54d660f89358a14f1cac853411f823e05ca953c249254d4a4694b9290a2f716848bd53ab8bae4eaa9c2c29127094f2e32e910ea653179499452f580be4bd2847c4c5211d4c3e01e930ea49b168492651cd8bda4732549c1251525068e0c781a2903b09d440e4819806620629e4c7110c4e188437487130edd4ea62d193a8a78f1d041ed93c0a78b0e7c08e9348a7871b3c9768752a7831c9c2fa53bf906a1c2a833c54b20cd4ef622092eea7771d0427a53b98782462a9dbd3b706560ccc76753b79fe60cbc76e48e78e421c7c47353b58c52186c36193b38bda3cc2746c2f11f411fce28d87f2997317ac7fa4cad888223ec65688f70e42239a656c44111f61c7c39188e2994f110447dc5a30bc644da474ccad194e079c0f98e9091af17948bc48cd88823fd2464c7470ba921c630d86290d861b0422084450c460f3c2f6816509d2174c9d991870a7221c43b891790aee32e2438c01d02d6005c05f861b0c461a1422086290dca05f44388ff5119223dc47d88dd119a19dc74648c98c36188c34288c911ae1c8c33b88e29193232438e88ca91af188c31486e511d200740b58017017e3a3446d871d11ad4ece314861b0d8217b422088731fea0614478872311bd23a639188e8a46b09141424f31888211142774ef7a0a63ecc37990549d871b9c28a4881842606a2439c18502fa) (ReplayFast.packedGroup 6 0x2b461f28ad0a977187c36154b98f8e2c02a5bc69f19cd52d62e881648f9f1f3c3a554b38c561b0aa58d0df09dd52be3568fcd04b6099c79b54ad878e1d2a87cc05d21f152ae3b98436a953484c92954a788ee4292907d20f09d152960558aeaa947186c0114fff8e660ffc7ff54a1a2624e9283bc1bb0e660ffc1b7483d907a1f1483b4a458cf219dc52253d18bca14e49e891baa93314e4304545f8b56182222cc45d11f5083e22c820f27fd471e38491c709f5513e399945ea3df140c2c550f1906a214a3fdc6770b3a202c8f7856b22a91f663fd87d882db513ca4c85ab02da041c878549d8cee1f32a33c67728cd05b60b68183189d13de25d84f6a933060ca4c549b9b3633840638e1ca3331cd48cc549982da1c7c5a547d58faa1072a4ac3bd083943ce05480ab12811f360a783e90e8243cc9e0885d0f9a0cac18e83baa89f05b4a275463837608a2a27c183289d514638e8964a89f05f4a22c71f12d513de28e84f6a87b19dc8bd542d8696162aa02c5a321e134762218d1ca7bb14bc1769404a30716a42f39182a3df1fa48f78484a74b1ccc1ff876ea6b71ccc3b352db8cee2ca294ac2491dc14a4e3ba9300a4fb192434246b98bc21ae2844c1bd0451405e2e881669fff1df43b44fdf8cee14a43844b1d8dda51e4524c1550ba908b68578160841f20eca3b416d82da5144916822d289e109c21684310746083c2f385ab0c12145c3b88fff21ee04e4a1e868d14921c84a318b1d202e0c847ef4fffa45a50b411643178c561b04143422da45a1dc41078317020e179c2d586090a2e50f41164be78c2a5112116d22d0ee208b418b810714924b6a586d25f156d0c5e10785e70b56182428b922d02820c5c9ea849d19721dc493e431782be08b434684c727ae16ac0a2811b02821364041803f1ffd08b610785e70b5648b43b885f7292a2c34116813300fa01c4464831727f20bf4a42884c862f01f403280fb098e4f5c3638be70852084c110831697cf01f409988c900e20414a42914e9193188c316873727e90c5e9db935b0d6e1acc9ee8a98845b2c34107949521ee041426385e70b5648b43b8816b0292046c11693d517ce1a0c18b93f905fa02fc219840d119232b48d248c983324a4a222c62d0c5211144644317a1ae422417d86eb062d42260b58433044a10341698317898e1b1c9db83170d6e1acc9d24be78236041484493b1229d08b62d58149023604142f3822d17ce453c619c61d0c4a1a125f3c61b0c461a12116c5ab0292046c2c38105245a1dc42f3860921122f9c9fc82fd234a10cc1168445081a150416882d30a292f9e84485ab0292046c08285e717ce08bc86b861b229d2f9e84485ab0292046c082922d0ee2179c30482fb29321502586d495020a131c9eb820f245a1dc42f385ab0c1217dc217842309b2056ca4e813300fa01c42328541290a1314586821b252a17545f3872116392f9e619832f17cd131622284c510994a562e5949aa08f4a543424b0d8e422c3458e8677208e40ec2688dc6a6b72c3458e867726b55276a4a815b098e48b421783cf041e4f5c2f385ab0c12145c3b885f702925274a1ed3d524fb1c84a1e8b1d82d60fa493e87c7163952760828541290a527486b8225045e198c342549d823615fc30d9493109a13142ea5495a45a16ac0a0921900ee01f40af842f290a32b48b2420fa78a0414080839f22d204742d581490bce182428b922d0ee2131c1079495294210a4a30805501064f54a5186c7261e52749db86b30d6e0fa455b54a383324fe417c884d0c46073aa50d22d0ee20e7c8b493c5292a16ac2f38609041e10cc1e985f7023a05241f88165293e1cd42c281550ba2145ca5093d5293952860b584c728761a34a3d85410a2a1b9c34c8ffea93f05542e6811d27da4fd4423884ca93b1c84a1ec71f287952562d5922d0bce18243b893c5041e0414080811d073e05240b584c7214601c42a09495086652141f89499a9320592a4dd29529261a12a4cc155212a02f476154958852081ca304ec38c46110c31484451d85083e08080fb073e45a408e8149098e108c26c946100aa083c9bd849d09523ffea4c8fff072252527ffd0091b5e13447ff54998cf252563909462a5b71c84a4a859d28c60e4487992daa8c71c7c5324a498cee19e4524871d149d083e08e814900ca428c0dd8201041e525c33b93dd28c64d6aa4bc721292b1c7c5b1548f8c3a1894343548b8c2a4a6a9add35b1ff1521630e86250332065c3428226a90304741b7547f84ea1b1aa3dc05101795146a288b90a8c30dbc1b3872f062551469eb816ca89f10b4a06544b90aa513a0b6c71f02da05f4390898ea4030114900543d972e52045c2543b88ca010c0af534d8d3e0912932c06b1a4943ce393874107d24602746c6170c3e1a1a710c04105292d561768af8944312a434645b185961e2a22bc041284d05b638f85b111f6168c85e8457098e4c040b6843106e61b2c02190f30ee24ef42fb85eb27f205f44ce872707d21d049e0885f10161f248aa8b5512ee256c24e839d2916437c3a8892682db115c263816d11f6168c85e9301144210a4365804321e61dc49de85eb02d638849fc8e8d050e05f40cd93ff291e51ec493867905e63e42746c04321e6065c9a690df28764ffa710c17d126a0f0c35b8e8c9443115c36585172602)) (q (ReplayFast.packedGroup 6 0x444c2e98a92997b16ac09285f70e661004549912b2a4244642e686090b16141465e406180c2073a8dcc5ab2371535e092906ca65f046c0399092a64740d477082551ecd490e921876ea42b04940ba51db87ce535a28cc51925fa485440747b98f72206a8ccc2c70cc60652362c2470d8941d6249868c9ccf04742d691989a2709f4024405f9a26074402f858a9c9310941814a7d85020c12538c0110012020a534c13902bd2976534833314b929a65348335064e3af2534ce490642393252ec337064a399a52bc011001201fa3f7c7ef2645216e50c8a7d275e1fbe997826f04b235423dfd44100a2469c05f41b58f6a1efc001c1b5000608d22cfc5d302f513e62d486068263556c492955d14d2061c0be8a3f135e45048a9815114e228c427c8a5d0a3a289c2cf8131105d167eaae8a690bce13e452e93d5149a14ccaad8925030e28fc0be89af02a213e452e851d144e5574534914114e2179c36882ed0e0e29bc35a8a190adf0f3c894451d87ee41d227cd55b124a061c51f955d14d205f44d7914114e2557c2b78a4d230e476c52b885d0976147453786cf0fde178435984f90192135a2b7d55b124a061c51f955d14d205f44d7914114e2454c518872b022617cc2cf846d10b615bc42f955b124a061c51f817d135e454c518955d14d245048a58a7090b71484236955f2ab624940c38a3f2aba29a40be89af228229c42d9885aaabf1fe443091dbaab624940c38a3f2aba29a40be89af228229c48a98a310e56476c537534ba2ae4d2aaaed55b031224928b1c72b022a053c1e18741060e458aaadca6f27ae298e3918a62aab302ec8cd5557909a0582910c14524420502423c5fb0e66211aaaac10723694f6628d93d8aaa7107c1d35551868e0c32aa7d54f065a0c8c7e7554f9ce20c64735554d83b607ac78751f3a3e6151a9c2d385120a06144b3554b9a0e1204811554988e212ca261c4c30a29419637b86fd20c954fe004953ea7b7146c9ed554794b2295c38e8a52aa8b0c3487b80f50285550625990df0ea1522e0e8948b2a81550e082941caa83344c0e88663096554fe049950c934f26c435989a6aa7b437c14a864d096554ee0498244aa730c2414590c6aa17046489f54a3832e528c14a54a1807a06aaa3cc0930479501ea038fbf0dea3ee2a03c6f90dee415a084c5a70212501a99ed15709f52a160a7811507c205ba53ed323051a286253cc6390c02112c3f087b08b6329e414785b1050929e60208309052a0a2c30b80930596091253bd33d2a1529d68a08a8514ea528453e4a758e9a4c04541877514f224ac53a817d136929d698085a10e9a1cf43ba947914ee19dc8a98a75070e0f8c8c054798d96461c29d9478aa131a9c12154ef82820524082857f0b06046ca7753ad832e54249d65537820a057aa9ac771260154ce1cf9168aa63469c967841f22410abe0d782aeaa5f09dca8f831300324fdaa96c277218d392e1938e4aa91b05440bb533daa5a4cf412e948ca67b54b46cb8269267954b6135826d04c23632a85d52d2a16354c137933caa170994a85552d9d6a358c1318edca45319b4914552b881e0e3483555298d4e08fa90ac5f10bb24852a93c7330edd475e27d84f90ad6475aa92c733048a1a9c3b355238a1e161c0b95521823205e2a8cc34f2a31547e005800904ee090c3138312aa3b1204225551b84f2509aa8cc2d103fe072aa8bc05900ba162c09e83a6aa2b14d42998b2a9cdb39b41998e4aaa27061c54846a98d520902a88c1490866015410381ceaa1f1dc421b4a7ba7ae1c7453e4a7995022a0c39e85f30b561c9ca508a7d0d96145c53c91870a7229dc53d86770d9e4764236885f23d616cc90f4a798bfe29e40b691611369528638e8a82a8f329e42698a7aa8a7049c1b5537d817253f29b9d13d294108c60548230a6434c841d3525b8a36496a2c9c5990b251ede26f94528aaf16442ab4157a6fa4dca08fc157023d0d66354947885270d6416282930f6e091290fc59d243d481e2939206a16b05a485a53b98bc24ee2a5ed4bd09d147b68f6876ca08712fc3554ae9815602a45745041a0864104377903eaa1b0a2c1848284aa17099c6ac5509801e18c2a83c64d0c655416195874aaa071cf43a555019a6e037470a53c38aa2153c18847558eaa15ac9e154ffa10a0b0ca6e54fd897a508a594c5311651494603e9250a9f70e4c1bd894ca4a316b49288146a9f3031c68854f7a7ae313aa7ac4c1013553ce12b8f42a9e31c845c254efa12a1752a76cea71dfa096c6b354eb908e020aa74c4bd0a21539e846874aa95b1cfc35a94aca83f040c085883b28c10da62fc83688abb117c2ae45858166507a031c58500c553963f08820a9c71ad4178870aa9c317b435f828f0ca613baa6fc0692215537625e8537243908c61f28230855b1ccc1fa876c84630b9c11882ac96db14945b65017a02e13a268ccd191dda076c7934b298a462ca2a6dc5d102c145c617491708e7711d42c5467d8cfa0e4439d54d9820e0502a6bc741230147ee2bb91faa2fb19e48be54d583760892a69c64f034d53461c983911235533e0058619062553361c0839912ad07060e08062a99705b449851818e4e4602a64c041218d531e0b6896ca17f4ffc85f54c582da2cdaa61c5ff02d9530602d81d0a97f193c89b51c78da6471aa5ec64f0d85) (ReplayFast.packedGroup 6 0x2d6406480db0212337416a86ef19bd2d666b98d890772363a42dd22d0ee216ac0da916d020a0c7c08e81010bce216c9fc94a327f20a5430c861702ca54e4857824507fe513a42dd22d0ee216ac0da916d020e2d6218fc5ab245a1dc40da916d020e0c7c42d8b5982b62a4c5e484938d1a124a42dd22d063e1a342d581b50ee245b408385e702ca05445e4849389261f466ca80db19b5124e0c1868e863f16ac9168771036a45b408285e72372461c3e893110e6604742fd841302ca0c7c249815508e6469430e8199033618ac3a882850d82216a3e8d22d0ee216ac0da916d020e2f248dc811d0e6617ec209849302b62a4c08081830fa236546a98c6103e604c4423c71f13611f462d5831f08e646e42fd8a930a76179c06d80c9192a042405f80950baa41ec1928cce88272ee406d8ba2836b179c20980fb02c216ac20991b9036a01e40398495245a1dc42e6815502a6528c18f83a5061a03ec73293470646392a18fc5fb063d14160a8888511064252279c3371d5d06d620980fb0bce05842e6922d0ee216ac0da80832442211c1d241b5836a0424916841301f6179c0b0815109e61a3c3b885ab0bfe212401f87d10a0a29123e8c16d0192060c6c886d7968a11245964505a45a179c20980fb02c20544279868f036a04243b891b90a72060c05592db167d13ce0da8109237228840648d9485a3046c42041b5882603ec2f3816102a205542e691b9245a28843b885ab0bfe17ec3a680511bfa02f404184f30a0e14e42828291007a2d843af82cb05a2162c09b8e0d16b236547c88f0d1f7a3cfc0ec865b0d2e094c36b87d103692d663478a4502da04c40ee81f11e11291652281310cf62d62706ceb31d563a0c34781e5026205b45224b6181f6493c9d2876f074a463a209d3d71c1a0424843922d0ee22f242098e0d021246e409c8b61071a03246c54b618ee22f24510813107123e4433d8b610e462d9a209ce0d021246e491687710b56125424e8cb9082641c65e49087026604e40ad9070a10f03246a244138b5646e424e8cb9092a3834084922d0ee2179c0b081330272104a838c5fb27d21d7c2c58c0d082e304a209c5fb179241c42c5875f0192362c2098d8ea0e303245dc4e0da37248b451087710b56179c0288e0d092a127429d8cb91bfa0584099813920e202fc04a90871832303439c8bc9071204c2838c139026617ec549906d21ee1d7c2c58e5f98160c746064e0d80a24dec0418e5f109205840a8868f1c17060c5e44dfd8122054405f4df584b63a526f3c6ef1b3113f60648d9688231854a5d41098bf648b408484111c361b7c371875d09fa0aa25e4cc4f169e1cb63918b4489fb2f248dc85ab08f2162c09b8e0d02660cc46f34479892a015c23c441182121b346fa922d0ee216ac9eb84fd11ce53dc3968dfd07fe436c708916d082204140808e0f24820f426fed3d724b255141838e0a8e5b16ac08493d709fa48b43b894f71bfa38344738df50272493c9d2872c9bfb0e04209925907fe384227ec4fd023248b43b8907102324f5c91687711bf94a9e471872311ed37d60cc819b05b91cb61d2921900ee459227ed22d0ee2422c9eb92a6855331ec06d8d2e82132f2491687710b56179c8dc85fb0552047439993112116162c39687610eb6386c0848ab91bea1b4c953871f023a2f24a78847709fa17540aa884d1bce05141a383271c154a9e6fe90719426060c5a74dfd8e462d140c18a069beb06640cd8df5054637f255cca7f15032bbc3918afa94ff1c7c53dc72115e11cb608e908b17923844084872d14f6313c5664a7b94f61c7c1ec89cc94f70f644e7472d87ae313c3964109823a4f8c8b4810702120e84a7581428e5b0f944f442a98552383c0af8101061a0c847054341938e0f8455c42a9a45a1dc453a8bc90b56179c2fd8a7b1c360aa46fa83410ba6056c53f43419792522453a8e1102c2040408383d1061a382c1a082a51bfa0d6413b85d50d4e091400881d30cda198c09a8133045d0d06540833b1c1a07fc1928de88553179c916877114ea29ec70d8e1105521cb40b08101020e0c3470583411503496455f472da45a1dc453a8e110bce29ec70d82a92a42174c0a9876f0e5a0c44705834115720f644e24a7b9c2217ec3ac8a7b02a605543768dfd07720c347054a7f8bf64bc490c948894f72f240b086a121ee2c7470583b91bf929d653a908b080929d608e8119080913160808105027201f40389485004613142608540936b05c4a2a492b94fe29ec4958a81030e05f45488a75136929ee5408a7b150540a68149071204a1bbc8135029a05240bc37d90329d5b3ab495492a71e713ab67568edd049e3a6aab8cff71dc207647914e6d83de078c7434825904a39b2ab7caf50e3e2bdaab6c3331d753f1e7e3831d065e3af27e3cec7064a3f1aab5c215219d55a61c8900aaacf1674a4e556587ea1ccc88e907b0ed1539601486370902155422694e50cfd558609c95609a270844689556384fa4c3aab0c03b043a51028eac64104da4d3a36ac6d5015a47543a7533d8d9e4cf48ec50b38d9e149c39e91bf105e15ae3fa9127216615ac3a7555f8bce44a2aaec5e529314bf61c39154a11b423497e555b8cba1b9c30b8686a7c30c1c9f0914aa25744acaad8421083e3e5aaadd12b1ffa10ac7d4512b885a108c2178f8ca233)))) (q (q (q (ReplayFast.packedGroup 6 0x1c744de49b7a30e05f42ff893102da24ca497c92f152e05f44db914122a62a6c94c8a86a4431004a19521982fa24ca0d2c1a5245147d615a9478a3db046c0a451e98c421cd4189836aa3bf06144e0481b805a206a8ebce6d1965474601d810ca38f010c232516d87c62a3a8b2c3f722994546310868aa24348b41d44d158892345286ac5e70c1942ee0bf8932a1630af49b85087a3f652025d5c481005a1adc53c4037806e2eaa784c5e91e111efe15f87bea0e308248a8478f8fca1e3c0374f6f843a04e41d64881807a2202116d491045929f6215821f14f93cfe33f92c900dd2dce23d80808f471e8c5bf482da41620b2432c15125811e8e3d1871d16e51e8e20787a325262de23d1c18313fa05440c591b313011e7e3d188650f3e1fe405586cf23ad3c368e881609e13011497b4e5f9526174c8ef4e35a38a162a706c39f0e660dba290c46d0a4213ea605c74125090d163e4834497ef17ac08385a72a610cf66068c0b067a2fda628c6f30dfa31426ccd25523d934762f193d4999f00f40a04cbda45a04243ba456f8bda15ba634d1f5029130ce28386ea985717b4a5a84ee944b0f941f389b2892f162c24b8148933f28940c28189133e469c48b4c2787ce28ac536818507be26cc8a98a3497df06740cc8366903718e4a8e40038cb61a5c15180028c2343bc86690b10c22206a0cfc19f1d16079c68c419f833e07cc68c4be99c72320c2408e3497873dbc2408cc6975b00b46344b59a06e3d9c1518f22959b100c05d876f0b9e174c28a858702f52b1602d82c70395238608d91e89087430c34f93168fb3150c2ad854489e7149c4214109958a16ac9eb922d0702131408482e50bce0efc51c89c5036a32f408c908b014e06d49eb87d90e4623845b78aef09e6500c5c147d98232422c05391a707a606d45bd88f515f62c9427983750fb22e32562d3d7098a2d648dc85390a7a16ac1c093d7254e48b408487710bce17ec0a891a7023206d48458cbd02c21d843af875b06020c0c87b8105159a0594406827d158a2fa4038805d0b162fbc5e180db17592fa69eb92a7109a13042ea8bef184e0c945f44bef98560c945f586ef17dd30ae61586ef18512b1600a801b01810e0651c838102a222c69eb89c4870346e42f381091162058408384c5147214f41728ac502ca0ef44e291a7197a0f4c92c83810e5210743eb880b22aa525a566cc33043e08840a494ef098247d2562c107036a271246ad0d5046922c638f8a39116248b42d585e7237227ec46a811909e615049f1872116e128e60c184c491634f5c38f88b091cb0464890821d028522c6458922d0bfe05b42d585e711ca13cc95748e58e422392458c5ff02da131408485e7116228e41c0871f15891f663ec925a958b0b944e294f1234e06d484583d314fe029c92d87fd02a21f6ca4a8164947317fc0b687210e3e28248c88b1a916317fc08c84c7199d1f3e38f89da8f3b1ffc9dc44c5a45a1dc49eb8bc888f301549bd43bb815a471a084d22d0ee211e408484c50775042623c8109237248b43b8853b0f3a469c08c840327c622c43e7871d05da2b221ddc479021246e49168771077614e43ce91a7080653dc458c2ed15991f3e1768ace8f3b53dc4f48b4f167e0bb417980ab159a28fc86d8b070e7e0f140a78a8507c20c1c3ce43bb88f2042491687710b56179c8dc854109e622c459a89e9169e0bb417986b30bc22b3451f90db160e1cfc1e2814f07c20c1c3e783ba916348b423c81090ee222c459b82f313c20bb451c8ac521b652e2458c5ff245a1dc423c816d0e424f5c4f244f38bf605448d3811902e602c43af80b727ea555a262c8bb27ae1c84458447985ea0422209c76105b906d620191a6826f033c66e4109a7ae124c8dc922d0212104c0da84c5020201f409c948500ee01c484a813327ae1dc42f38bc9026e2a4c5ac41378bf604dc9e1945c826f17ec09b875b1cbe175209bd06d16b104262d5922d036a104c9eb807d00ee01c43b885e7237217ec0b0815f02a20f44249916527fa18743128199032e18aca428289026e0e8436085391bfa11e49f881090ebe0b645e49071063e13ca209d3d70825337e3918b6e8fb31f6420e4ccf938a1c7c390816d16e1239e6cb80db19b9213e6cc80db19bd124e47392a68827333c249922d0ee216ac2f391b90bf605448d3811902e6058454984030ebe1d6c0a4884f0a76104ca8b85d5136b0254060484f823205440b991a7082626d42a04493836a48b43b885ab0bce46e42fd853d25f2124c0a891a7023205cc0b08a930ebe1d6c0a4810502024fd42099517109d333e91687711745124e91687710926041c5d1cbc916b3060c4e2d2bf10b7284c3918a06892706d48dc85390b56179c90c81611bfa2e8a18fc3d907aa0f5c4e241b5836a48b43b8831f0b560e940a481190236161c8b68107020a2f2424991872a7a522c42d8c95065e334242dc1490b0e0464249953d16b2516406d885b1aa607bc6c54b598292161c08c93332a82534c42dc18301b6269c6cb48299052029218fd22d0ee216ac0da916d10b6040418f8197020a54f468e8155152646e429d8b5907fe030c5d1c10916c3033c0648c6096b316ac9168771036a45b442d8105063e06ac08081972a7a34743e882950c32179c9fc8313023a0524a96857b06121ccc2fd83712176) (ReplayFast.packedGroup 6 0x1c0e08c88c889f717dc2a685e70a4a13ec0a8844489f7149400788db0e06232c47c888d08da147c3a986cf10c21fe405584fa8e07149400788db0e06221c44a93c70d9e217c43087e90ff220d43c447038306003a292c525001d188e77e8de304a63df2292c109194e061c43f887b0e3a21d2221c18b10f50e067b38fa5049e40d2007c885117e236c00788b70a4a0e044638a990e06203c893914907a6469a1c0c00f116e2a64442801d002e04640da8a86801f22fc55183811546110c44b886f00ce22fc1cd8017001e01fc44286230c36464434383ab0cf233d2442c88502fa21bc0c288b714722a92381c441275632e44594443888622fc4618ca70e3a22ca221c8b7154a236c22084430da6226c55088b70a4e4eac407879b1532436c0da889d110a02ac5424443917e22dc46d85270882110c54e88b32756203c40988150fea1fa441a878911562a9c437807d0b5a4ec425786710a861c0c2f686ad1e612a9e0c488b6953b22dc2208a9c954b236c29388bf0882231c3a086cf23a6218c40b8aa3116e4eac5504aa391b622fc46386cf0e82474c42f87e910c21fe441a8789230622aa3c4c5270b3a19dc2368788954322cc54eccb915312a6e09281788b3f100488981250b3d2a660c4886e952f399418e83251c9521c643893b2886b0fe421a47efa75e1fba53dc11914f52a5654a956d1f8d2a561958fc6951f056c8714a7b803a005c53d475387b61d4a544c125003a005c9e78a878182422a3a9c7410d9e1d4a541c30707aa3f2246ec18b11e1236e46d871f11b92a0610d94a094f7469c8458a1b87ee03024e1c5cb0b8a162a4e0cd571aee09546d8493d87ae2be249ac5e50c0d24ae15d819490b3439489c483da12616b48c2479f89a2370a2c8c627285e4cea242c591090a0fcc1fb879f0e462aec5fb883c8f3f0f4c1fd83f70b2212143cf885917ee270454048598bb6252c3a092050e560f1429a885d267e21643ff858f231624f44a1479f831212162c8848507e60fdc1fd83d3157a2be449585df15da2fdc3cf894492570f4c2c883fb07ee121457c83f3157a1cac8e0885d0ffe52b4495856f126a2b824e0c71f0b2124f649f855b127916462c8848507ee2bdc0c48bf7129116461fb83fb15fe0fcc1fb83d30b222b0457887410e56163c943475584fe55aa2c8c48507ee2bda242c3f70b22270c53d83d30b220fdc24289c307f62bfc1f98ac10eaa2b9436593010a76109c21486eb15d6270436793db12920e1c06a8f9493871c7c2c849c18d9616a48fb8941893a23ea242c7550b2212141fb83fb07a62b74569914910ba1ffc56d8935878a462a3aac48507ee461c56d83d3090a0fec1fb918715ba16448a4885d0ffe17fc49a8ad70bbe52b43aa493587a612141fd83f7230e2b742c8914910c220d42ff86cb0a2e14e456a86cf274e1d562b7892a8b2312141fb81510bce2b6450d860a890b0fdc1fd848515fa0fdc1fd84850eaa1c7457f44858eaa0fcc1fb848515821c7455f4485a296217c3f4880b10ba424439587550b2212141f983f712822bec33b915506e64c2408c85ab269247dc07d80650a66155c49a91770bca526457549418e461d523c4d20722ed1d5624283f307ee0fec55d8af30eaa45844a147558e56452c42f880b25fa2bba242c3f307ee0fec36593010bc6145c211848515862bf433b8bf7129601a41c3917b0f1203ec967448587e60fdc1e98741090a2b0457d859d0cee0dec8c044858e824c04214842707e60fdc1e9848507e60fdc55f872b2296217c3e4875517ee251a3aac3f707e62afc1e98754890b1b2c28b85a308f6470c2ce867710be46043f488fb280a111c0218485091611b403291f7128201a449c4941870a0e1c48b89410a72521a4deccd31377035463f49b79b16355c1248d76926b2b8c56f871d15c924be8e38160907b062449c4831884e48b23f6c15124a51f361f1879f8e561e7a262c46d0a3e1b3c97691d287331f3454784c5126a1fb44e083991562062c8a98a9087332acc0b7859d0f9a2a3c3f689c1098a24d48a993cf23222a445418ab7073219dc8ed47ed898a51f23e6c4c5126a1f340be89c08f9b1f345588ab30e5205bc262893502261fb4548883d098a24d4a1e8ab28fdb1f345588ab3098a24d4089914116191f36262818912691e7e8a5885f0f921d560898307225d13162628721156513162628ab123be5554556456b873e486a262ccbd02de2acc33b859d081e13148b08ab70f9a270226bd1270fea1b3c293875489a70b0c180416f925e134c41891870bce4f548dc85170212135c5518aa5153a2a848b089b901560fa40a7879f267a15b40b744d78bfe15ac3f684d7156645840b689c08fdb04242ff8ab522c205b44e144d78e7a135a2b5c5ff154e45840b689ba89af1784359852f09761b3c859856b01c21fb426b45b98b72462a497ca9709a62a649eb871d152920c665e84d28f3b1e7441844d389a61fce49a871f1265134e26995128dab060c47f44d3925e134c8a0918722a61b545508a8912624a6455246d589a645042d485ff0bce454c9ea86090a2e1fcc55b8ab315521c9c25d916d0e824f6c36a80a712560fdca4647f38bc2454c8a086b30e3e2ad45468aa70e7a42cc39587f307c6032c9ec44d38b52461c4db89c11372179c91393d5137e1dc44dd89c309a6)) (q (ReplayFast.packedGroup 6 0x16f42768283212d04ae2bf8571029101be10c81aa8053153c2a8831317d62f6c014827d18020c845fe40299cca2fac5ed8029025607540fe8211042a2fd45ff8c050c6e1ce4a2d8c050cb22e840268c03005a120433f881f104643bc3c681b706f201ba095cbeb29922f6a014cbeb17b617342de802917fe04ac602864d1a26059a095cbd117d62f6c0148bff0422431460185551cca15fc2b881430af615c4732867109662e8460184810a9604ac4b840299cca2e845e8802917d62f6c2a5857f0ae20dcc0968147181207540fe821517ea301402686590c6e1ce4a728c0321a211ec79f4c099cca2e840968beb17b6172c2e4854b0af615f48628c030aaa24840f181fb17ea30149d190fb057a4fcc604851513221b3c4c14e6597d62f6c9878beb17b639945ff827d06563002732cbeb17b64c3c5f58bdb1cca17342de827d02cd399601e854b0aa204e40864e4d807e534a725c5cd23f92fae5f58bff1c1a364464a4e2188f602122a6c65d0a9938365d080db176d36462a585511aa304e48e84a79890229e26a3c72319bf1c7c555454d8a9e15343249236995b1a643744c958b9a16f40b04beb8a9e0cb418c8bd129222ff25d6c5cd0b7a059259cc54f0aa20c4a2b9c5710ae52c761258dbe961b2c3458e8d7304b2363258ec26f04b63ce2586cd971e82095c7d04affa95e3f341268f5695fb52bc7c94af395e6097c133824d1d452bce5798d630492360a579c24f04c23542578c25f04ce2faa3d1c7a316712bae30a86170dcd2b8e2a59420803b005c00e80bc95bf17b49074add8a5e14d45ab44cb8996374c82784cf20a114262fc857b0a12175256dd007065640aa265c4cb20b613346f144cb899613446ed47a38f462df256bc40526b6102a412c82515ae0cc41978e4c952b3f1c1908a9495b31b9c88a90fc95af0cac412414b8296101256ac69705464d9c86e823491c7081c4714ad38e5e43aa566cf3b1b2126de4db8acd1d56093474c4acd84be094c79b4ac381525292560c485234d2afe240844c86830c7c1a04a79805a29e255dc3e122c52a5e1768a968f5b00e43d64ab784ee224244ac0e911292ace08e8e0c900b15444024a7b803a29ea227c647089d1dfe13c877e95631a6489c4aad85021b1a554c347061d2a9e0328bac806f190c01b4aa5859a1bb2551cec3001d2a8613d94b68d5302643544a9d8b8e527a54cc6a516392a5e05694028a37146c9ef4a898446400a33ec59d0cf92a1e05693dc900b15fc9f545dd8bba201253dc01b219528e61c694d0889f00e4227474f8e9e455c2904a1b838e0dba478c5ed0bd6069a3d6c6470f5a068a471c0552161237e2d5877c91bb03cc2ac80430219236e20384850819233616a935c91973b340f38e848abb17a42ae48c98a82235c2a241ed83da232475881e11dd923260ee81d71f6507b67938f0b03da3a2a463cecf04ce355a461c19b25ae226c9cc823d002e02d425b48378bfa17542bf8174855746d41e78837055607544488a97083e454c8d39320913b14d4297897a9137066c004801d012612da41bc19b106e08f412183f70c4e225e96b8312906f00440048019003a20dc18648918092431c30b800904850aae1e790c3055622440499509112e2274a3c819b0176003c8b28855056a226c21d48b38e3e337a455c52d2899227e6a4831d1a8d19063209354913b17f40a8906d0bce15fc2ea4897879e2244049824305564b5ca3c82b5112e227c216889c913f10ec8a99120913b189c30b831300922a5a44dd06d0ee616247a44897879e224404982430d3e189c30b82ab28f202eca8482b52186286496b85fd22a6054483683110afe01242ea85ed0a86225c07680e31aa635141918d88912f225c0708eb104da3ed244bcd931abe09846eb489581ce036c6c9489185565232443cddb20b609b477942ab879e108424283f707e6107c211823f28f208f498a86170c4e002400c83112a9e435c1558e9305363bfa155ce831d6e0aac6f44871859e4d8a3c4c12528c11e1630c91928eaf1b8c56645f188061b8c05d8d99159a1d5c9214549a0ae416c377905c8a4b05b446845198e3a227a27dc7f710be131227ac1f703e232521dbcddb01963ee21d9c1811119003e2928cad11da23dc39f88db08821e24469800f029e060443d8cb911c615242c78518801f149447b873f195a23b446d85db0f12234c25d84f511f21acc30d86290d8218b400785f1004222348a984fb07f644fc188887b0af2166c9de942911c620443ff878523160ecc1db8fe08f1314940078871111a1e249d948738b321d04a0d47038e061d4e1fd911e8e0744b43814525995a1d4c43985248ea7110465c8525195a06143a94885873e559243bcf5f1e7a097474f487584323882292c5250e3e22423c4c6290c361b042b786c28a4b14949de84928a4b003c00e80170af2422c50d906c888b15e489f81510bfa15342f5844489f729ec007c00f09f621d40c181870a4a222443b8a890b5a1e22292c4fb0bce182c292877490eb0634007486f830e21da3c4c01d002e17f408c91a721161e2446447f98b4a4bba3c4c40301811d4e478871d11bd13ee00784fb0926236c3a988ed119623dc29193410e7e0f042ed88110ffe4ee43a588d30d5a17a479847538bd61d4c466871f10fd1d4e38f88dc8b731cfc2f884bb0b71) (ReplayFast.packedGroup 6 0x39867bf8ebb04c23f2a25bd20b096d0bbe0d082ef1d552bce08e909b037651841b780f3231d2a0e5798a828bdf16642f74e57849a396c18e8e5c9cab00f410090c69ca7099c79a4d4b9a96395c1938f449a970cc418e8e549a87394c1338d429a8b3514126825b1cc135166a2824f1a953b263198619292139c611f823d0c2e43626fad42715f92bfe53f951f21ad2bf657f8afc9ae7092412f8d869aa73ae47a182531b352fb634c90f495072a0c5f6826d1be92fb66a982551ae50c6eaa7831b1ca12f7e5f6826717bd2f8618e8be0984f359c75c824d1d4d30361338c0c918f231c7554bfd84ce3b3a559cab3065e0cc47284ab39ce20cdc7694a7f8c2e18648d4824294db0c1c7f14a679f1a0c747c14a618406433a52cc03d218d295e9708d1e946b0c3c18686270032090a517c2e501d60344a804a2b85ca4c6c130825f1bc528a60968432944f0fd45594a258bca517a1b5c3670cd20daa4d3c733024a269c1b74a238b96549a4d3ce5f119a05e24d0c5350e15056602880c30182056488f8a56922f19dc52743f393621c744d5412d85fa04b421483f305ca0be45118421122e4d7c4d08185281a2984390813093430bf41f982e505f2288c09684290842245c9af89a1281a26aa4d0c2fd07e61c8c4d84917922e48b447e91a302621a3c34689a5010a0e4c5fe491787a605f49168917234602a4098891d0f9614cc94f89a107ea26ca4cfd301245a0432439c0b120f90fce09683f30842557a1f9c99f0ade04b424283fb07e60bf452c8a3314e629ac29785d902621cac439499f85fa1c7c0984707905e1c1a48cc16d0261211e2e885c329610dae0e681cf0e66514a096ca67085e288c17c82fd108e09fc13890df1232057c6158a1d21be04b44d3899f06d628941ef83071fa20cac7e44a25830a28ba4d3c5ff11f604c4aa3816d06d7269c7b5412d80820a5430a90df06ce04b40e7812706d647ec9af88fb232d287602094910c320a5248cca67108e10bc96b91a702a2057c02090b8908f0bf417c8a2314ce28a40988847144e28743b88918943b28d45158a1c9233267c8d383df123206245174847944a1dc44cf83e5108d28a6533842f14460be417e8a7f026228a45138eb3078a29b2514ca23085e0bf475982f905ca04c43a687730bfe0f1451489b102fa309c0b691b914b2145c29e929f149d3ace7f5832f1da9309e1e2892694ff04c438f8a730ee229ac5368a27030a26c2536ca3306f63b241998fea94cf288c1e78436944f4b5c09281790f1247a40ca4a23886229fc9808a6d08560be417e922d2642309c51183e714ce1c8c5394a23944e28a438e8a22944b28949b44c27a87e1704a324a2b87c628aa51ac3e707be28d253fca6d084a10c417c82fd133e29fc1d491a702623e4c0c28ecc94ff0e7c9af912d184e174c8894a6d85fa29b41cf8a7f22a64d7a53fc2fd05f210c42128a6d073e454c98081311f220ab4a1f85c10c16183453f91671d6526cea2b89b294db109421882fd1e8229b41d4911f0b8645ca536c4251e82469c7a0842508620be417e82e50ade52347e3899f14da24a444e86d1208a4b1c8264a6d831228bc5368a5514d61b448538fcd8ad246fa7e3d15b1e830bf47a08fc711fa211c83f4f4185fa0ea4098842508620be4916899f015206147a04fc782520ea27c8cfc71f2205f448b4fc7a6be468c346868f20913e469af817d015224a471992a122ce43524d0c91902fa2682766c3df13413ace34690491c6602a434741f58b9e1d8c28a41eb83d607bc0fa8eb283d73e440f58ecc9f2b1dd43064f93945e29ac3e389ac9e8328bc3e589ac9b2f1fec4284ce787464c4c0a04a8395e63ad47a082531b2d27661ec83d513b10e5e1ba8a82872b4e141ca818902fa279a1cac18727090d066739474863f0c7c1a083df07ca274a1bfc37f072e0e527c7c9c104b609b474c4395872a0df44ac4f499e920cbc18e8ea89f0b0c746c44f499d560c947bf4f3f9f0a0c747c74f3b824a0ff49064f3991f642aca024387859e014428383869e6f18fc019844a870f024c060437f86fe246c1cb892486ff0dfc5168387147d0dfe1bf839714613cc628385409e1718ec0f98c9e9dff1a5c151823497cb094c12b8be49d8718549ca4eb7811a076c1298ad49d0b17ec2fc86ea9d0717a41b44e658bd246521a8c3510b15383632682150d1136466ed80db1a3d344e00786e925c61b92659c651050618ca2cad291252e163c2ca89928e8b1d0c3a2913125c930261ef89ca980f2094a488a949807406c6018fda980b06640cd82da98070ee47b3431b9da60c6c7624c018a5642348c54823904632ca442c3f5110a0ab25ffd4e70bdd2ff60348cf497f70e7483b4bf58c9644da5f5c379164922161cf8ab3110a447421d80f311c605025edc5990b1e2e4a5e8c0ad05da383a411c8231e3d2ede2d390bc97431c7c95a4a53a97a1b1a411c1f31d0d207e29c91948f1b1acc9df93b88c6f0b2ca3c41b78b92152c2de920121a2126c27641ab859a09dc98a41478cd20b4c0e9412d84024de2014cbeb17b638345408beb17b6383401e802917f617242a7854b0aa216f4602812d18062edc0a38d91042e2f441848555180e13bc2688a5303c20c9c5fa8bfd06920c420a3cbff16720c745fe412d8a962fac5ed90d11c1a12749008bad0b92))) (q (q (ReplayFast.packedGroup 6 0x283c7e38a1113ee243c297902b0a8649d42d08ad913960bb47d290758e162d5e33c812c95b310d417c92450dc60dcc7d2872522b240da34dc6d701da10e434d4a118d8e2a7c81a47a396221f1c5ba469b8d3605b493a469b82fa25ea21cd3012346489c2bb8439206a1b1ca23869b1422512c32887a294231b1ca23944b142129362a18b6b0a4e40aa4e4c54716ae14cc81546d7872a4c0436b8183030e26e6489891112331c7448646d7872a4c0436b91a32876246236bc9312602468ca1d902302da1b5a498c17d12c124668be90228f3f278435989ea87bb463c5bf40ed81da0f747d285e7234618343cf944720621bdc81b8f3101aa38b23cfd1a3206a24c481a8fa50dfa1bcc81890370cba1a14326828e87bb03b44dc93010bce468ca1d860d22f2408c2bb85790f3e40d43638be7287251fca23824707ba370c7708f67011a1e8c0ea82f70346102c56c87a5203640dc86682a526dd1e8e81880850d1e3d1448c479f8bce45e42bc85772602468ca1d90230c1a24c43cf83dd8f46293417b840b20360fa44f083dd139129366218c4520ea28465229030937303b421c903513723e9436393012896468ca1d9447010a40c4683868f148a552c0fc816d149926e63639301289650e409691a3288e02147a24439887224c649883991eca1adc0be89fa92631acc35a893102fa26e221cd3012896468ca1d868d204640c43cf8a4481db0e540768a1122ce3e9421c843d238e0fc4941914b10ba218c3ff87a123a2474e06a8a84a3a3283c8c589f6a38f10341ce82f326bd459e5f386c705f250e456c90370da255ba076c395206a03b454f469386b21a4a076ca1101da3e9417c956f0da240dc6e180e3019240ac8b38e2ca3833fdc770957103de238c68340ed81da0354379902b232738b496390369f8f1acc4fb4a9f953e3f1c5bb4a9f8d6a1acc54f518f87d227ea8c2c8fb09c61b2a882c6192209460e3538746a2fb4e344f050039b4e3b1c1298f509faf369c763826d1fe52ff60ef8e9295cf1b3c5734a1b84be2ff239ac73514353d9635a86b712fd3b7e3919257133128de6b183251b45207e76e83191fad1d3e76f8dc104a63d922d3c295051d157e2d3855e8be70fbc801459d8bca0a0440f44fb80d2019c51b448987ce3e42157c2e9055d11b633b859d0a661c9c3a784fb08da13143f480d1091116ce39386cf0be611b42d945f38e4e17cc33b84fb08da487a8bdc7230e422e7a8bbc6e50a0e0b627c5c42708523e2a7ccc4311f3145c69a5925aa2db09b47e1516b85d62b828afc7272496457c8be453f8a9651dc29f858aa2cb147c262c677098920be97a822a8e13149c33b83ba898b1b3c384882f0fea449c26247038bfa1c0a8aac74122a92a7609c8a9c8717103c1c549a78802269a1bfc40f06fd458e218877c957f18e455f4f0b80563c2a79bc4d11e6d458602d951894f7004453d515b8586459a8abcbef283d125e2d68496a2ab0f8c9f04a9d82762a7249ec3db1279067e032819e9b2f365c8c551518196322a27bc0a709ed2fd65fa9046a293425c47d513f88061b6a898cae9139a02b4500512f9f52032c719473b8bf21cd439d4745a27a1dba36dc7450db5448e1eb8900a2431adc3598398a23f14cca6f46a1a15a1a8288ed13b20fd444e2a594bf21cd43f635e9234a1cb439436147078a4e1b3c26b8706a1eb14e48dd50eb8172529a030c58b0cda0182874c5390dd5438e2f2828d09de13b429e90d0a1bb02eca7450db87fa485286cc64920e1432e35f9364a18b1adc35a8b7aa163179440f407b80f608a2120c241001206a225bc4030eae4b5c00784b68eaf100c3ab80bb0b1205e2855c27b285542466c18fa4a11b1df43b6507d8c4241f283fc6e3001e44c283ec6270dd141de91580b70045416e8778600a0a314cc27d87e90b4201a48b543bb88da0eea72fc401024a1ccc2fd853d1526397c0bc85cd0ba643a488986050b15400e33c91709fc31acc1f64fc99b3634fc06c8dda9f8f1adc1cc4f93a822150a3a7c6cf0e9d0eee17683ba9f2314cca354bff8bb61cfc1e28bfe8b9f17042e784e895172aac1bd8a8a9f1f021467d4b718d7a08e41454b6f87d2053c3a083c527c116d65b7871f16e116ce2da85b2922f245c5374f399e723e3c76d826f1ac13e3e135826d1b793ce66ee8ef504d240b23e4c1dd196116ce2d991ea834b0d540d245e38bc6168c5fa8f3887db1cf4395811507da448c42e885f0ffe1f243a5950524ed26d62d194bf1e71142602e857b0baa14244da4a5d833a065c52e4f8d83ba3c527a2cd071dc207cc8184f41879a503a79ac25b19ed35e672e83271efd0e2e51c838b071224924e0cf8f1eae27041298ece99d328e4835487790ee35e41288ce89af335e476c4ec1863a0cbc7544eb59d6a3f3c1978ec49d53355475482671d813b3630c91509d6b0c741928ed29d5b4c1c9824ea3863a26da74ac5bf0b86026a6c1cd831ece098c6c34d83849a092c6e14d7990ee092c7584ce99ebe09247ce4c55a84a315494a8fa498ab4a241258eb8963b3ab458e8c55049609947514c559d6a096474a4b1d9d5a4aa41358c54961b2c34674825d04c6359a586cdc31dc2097c7d24715961a1c546bc824d163935e638a8f6304c6360a38ac26504ce093c6bc462f8c5e1cbc011830b0e293aee31087352801) (ReplayFast.packedGroup 6 0x2bb441480ed098e081c50c81f11fee370c10289450f22433415382351c5a0a4415283632701063e07684c71e16063c3d5444f9dc203f4818863b11ca40dc41493511c5a113c79181dd26da1ec43d3934f1b85113e40e882881fb3b844729037105203b426380fd1ece1a5c2278b591b86081446a8944889f20a481b80ed098e43ec71682a70f7a063e3ca89c881fb23947708aed0d3e44e2002c7e3031e10fc22780050aa603bc07e8d511ce92bb64729037105203b4263824704ea370c7b382050d2e25143c987910f52433411a82a716b20a94716901b21f640c431d934f03aa07c48708ff6956309b46e148e5a06e40d447286ef206127266e189458062346a472c829206e40d44e48d0704421bc4510902a91a308845104881848e2ac2414cdc301c23e923c5d0df20451b2612390c68d4f0144041466d89522512314c2d31a2514b604180510d4d0d8e1a7901a86af0d5c2c540ed91ca0d8c81186290c9e284424e9339205640c4076866d0f1503b61b190230c52193c6e18ee101da091c12986c91ecd03b61b1902314224ce481888e5093a40ac3148e4d0bd600fc22080ed0a5a1e2e3808fa48a5b18ec6e18031040a14b43c987a9193e0774791819900aa453a296c52d014918a61b1902311ca40d4508849d26721e2c81544cd848e425a1b1c8e514220d8c6e18fa50c5212a481880ed0bfe1332314cfa51b860394815436386c6284431490350f2f1944336c27f110118a61b18a1111ca11ec6e186290cda40ac25490310f2e1f96123930e8f2f18fc07685ff08961bbc04591928cdb19b4123825b11023d9c30b8c8f019a38b2336c63f08961bc4046808b206e3d9c716861184e24af21b1ca111b86239407685ff06c63e94072902b095240c4266c0cb0dee464a1b1cdc311ca28443cb90351dc20d8c129947f1ecd0d8e6e188e514221e5c81a82051dc2191c23d80ed0bfe112c266902b0952129c818947f1ece184481b88d118863114028836303aa07c40ee8ff71e4624ac15d81cb06aa19b21b1c697188631140d187a521de433400182351e460a44152820712564e0480d83630cd9184696388e31c5a3c8c0ee86110f4a068a225c0331052112a3cbcee1006611ec3148f3704da1f943cb80a5011a022c7b38e2d15da038c8154aed89520e1c81886ef206d2b9e020815e9423341c4e4c0db1b85265e1239426928b197410d9188927b16fca5a48e581da17fc2a385352055218e12386c6840b023404582051ecd1e2e37d90308e77037c81546a7819238b2314c4cf09a240ac2f8c49d204514a66838ee11e8a076c32490711e450dfe19f91ac860b2e6c483429ba992057a102d3511c59074e2839216828f091c18240ed81da05448f38146832b1a9ca9d4147828e218a0bbc2371d29051e07681772ab2065481581d302ee051c14d82f51f4a0c0c85181871139074e4e4852915b905de0e98147032a40ac14d8205017647fc0bb429b8a5e2cca0cac14703a6065414d80bb23fe55640bbc15102ee25141e994cd030e255c4cb914322950a6e05d91ff2ab22c144b387cd169906560e9814702a20814092819502e618a496390370da22d340c38996832b051c0e98205024a151c62191a723fe23842d680b1258e428c8c6873b060606541a9829b08322b2a102c407203624f452683e71595074e0e98147040a40ac44e8e49030e2cca102c14702a217c40e991190a8e234405892c7040a02dc4724205a06e18a41bf82f51f4a2514a668ff7043e08148188b590dde1e2c81a4945830e264a472c8b5116e2d245a5871d217e2d0a468ce2d0e0703246e146299596061c4a241d3828e05442f888e1023248ac31481d31c9118a659988cf11a245ac4e4884d1f4a16b4472830283a7046491591a7080223840a8912523fe17c40a38c430a8e4b1c2d6918d0e62074c381829b9e4640dc8ff8b590536066ca9d8fa50c520c0c42688e48e072bd457b871d15d9147628e86d115cd14765c586d315f1051e43181472056038c6e14147a28a054428e870322a628440a3901b05330f9c5914147890a1b4481b85071c5a05cc09181471e460a8414c8f671f4a4c641388425238204b2508cb55149a3e9480d842514223fda591c3e31579293659183df15f11c0e38188638a8640ac2978a4c8e07469c1fb811911c248ac38188cf11a2218c42689c91f4a16b421281448e071c0c724c52f20551c0e08c922b11c2469c1fb81510ea647fc5608547258e16b481b87030da223cc5aa884d1f4a05144728e489737531c4ba4b11962202a49bf4b1193c602b44e3437f86fe0eac7fb4ae192c205b44b44ad9927e05b44a34a8584a6370a508c99706f22c8a442c8e31e45218e1768ae08f47264c5cd87cd163d1e6e34f8359220e091234dd0ad0ba903b6076869b0f3648b45078a11141a5074083871d14091e8617290748f371a6c07687a1245a22143d1816d17322c7c8c583e11096406c3cd83f9150a02a457a47a3910a1e8c5bb47a18d3603b49168a110f4205b45cd8b9907d2462c359884b206a449c8b39205087a0e7c58f47a196f227245ba941907d2218c80d87a115b210341cf90a31fee0e4452a4ad987e20be458891d31f491a6e076869b245a272e50786d78e3e283234dc0ed245a10e40b6906e8873060c59940ed81da1b5c34d843923a22144429880b106a)) (q (ReplayFast.packedGroup 6 0xd461a9835087771c844c84343881e1dd41dd834289ef1c8458d4343877a061c2ff9075021f46444ad872912fe0e342f382f50a5e495c96583d5083a1f6c2d187d30fae1ff43e287fb068625dc087856d27aa422c27b8986a0eb25fc0b68912877741d42f290850b463cdc0a891870d9655740b085170216061c43e8977130e12dc33b83bb129142160c39256a0eb103c3ba5071a98a27aa6c5ccd101b6362a811c1871219407e2f085b4a02f03640728c589f8f037c6974ae195c2241279acc631e6a33027a2c71d13213cde0c393d29e47179c83685790c113c7e2f391bd0c113c2e0c3818311f93b6e0c381831221144628885129d2b321463b81dd18e9144628885750b7e1822726c06700d625d2724cded018e357a700ce0101d238f2700c0d3018e3762471c8e31afe034c69648e3818e037c701435791c639221aac35506ad37ae70082531bd5326e64d8c64957f00b455f46298cd206643718628988739340718c428eab1b8c007819b0ea939b62fd87631531399e32886c081eb03d41864e4d9b76036c6804e49a04a3404240901c9937330c1298c9a9c6b35ac6de8c6514f236e2716cf6104a63b6a6dbc03d0529346e1268dba9a0f17b480b4d038022472a5f2c02917ca2f0267fcedb1b7a094c7b04c8f9daa3d6c1298db686c700ec1b14529807a01542948e670105018e2c48062937b114406240fd937a03f40678e0e988b11ec2a3484180a62102411c8231a66033c63249c98d521bac88a92bd1391310e0748c64986717048f04b9b8b86484a5c5c2f905f60a6a5aaccc31647341457cc25b18c92bb62f68a7ba7f21bb250ccf2103b23fca508cf511fe6095476349c98cce143a4ddc53315b925164a291d71e2925164a281db1cda3b1a4a2cc9b03b233b2442c5ed29511eae3d588851fe2076476d48e391c6407c2418cfe91cb023422548e388fa11fc6814885910a1eaa46aca3907160e3c4b448cd819e035c885488583ca077476348238192036c63f47b98f72208a414c26d1b6d2076a9487668f731ee40ee81e719351ef656189ce8f733b6c68181db1e3d1eae78f8e8703e23c523c5d0271db209b46dd4755859a1b6a39dd1210b691c0e29b8684847f091c11f468b94f60912344d097185519b61668a988c2317f471a45f1a38a422a0bdd1c502f514b651e8185134500de3f180368a5300f49ce436d90760db2233d0f50aea4ca20d6c09302e302fc0b881ac889f15f42e5876686c7465c03f42ff87fe50ca150d201093620fa120c0dd1b7d074e2f3922d02be059498081a382a604320c7d22d234602120b8c059017d000e866800281fb039c4dd40ed88f6150201cc47b08cd009e23d868a800b20a400280270f2e2842013c0fd105200140768ee1004e075401c8d0711c63c8c0ee93cb2061022e129894480733b8434c806503b63d142948f230cba43ec8429232804f3b8400280fd105203b426380271a0e00e47b38dc30062094c4a287930f52327c0d1863b204640c411084a3226900e600280fd007220a2044c253128a4adc0d1403984ea0adca154027804e40ac06f8dc2804f0194770800501da131c27190231b86191c0138f6704a6251495b9354804f00146e1882926a2063c7164005a06a0014818808901fa20a40138d0711c63c8c01c803d03a6075407690351b86131c0ac81711c5a3d9c04582a104b64e1c3de87950e1e00cc2f8852c83a700e441480fd206a00148188dc3004e341c4718f230cb202244718f230426056471681711ece073e34a825b0f7105c613882b705fd0566161850722b630cc18183fb02b1009e81a80052062009c044c6fb2055009e0e78f231b86022441480fd01da40d400290311b86009c01c84c718863114161915b186618447b3870f0f261e1c3f1860110360a7c811901b09b613840b887630ba9073e41480fd1b8600e40fe88cd0113031c7164039800a40c407e88291dc200e47a281dd110900e6076882901fa40d46e1803104da131c8ea87ab0f2a25140528f6701120adc3764005a06a03f441480ed0cba370c01c80051c1a113c41480fd03aa19341208f670cba383423d80ed098e009c38787930fc63cdc3c540058072075407688291b8640d42638ee104da00147b3828d011a25143c890cd270e0a4417f4005839e3c8c01c8ee103b6341c076882901fa370c018903504da47040ea865d098e0adc84e81d31c5a4214027808b0d1202943258793000a408a0e9c2b7213a12f488a805103a6024c18180bd23ca13b201cc0ed105203f46e1865d206a00e4770864d042a38341208f6706c6113e683866d094613aa1b1c0ed098e009c1b187930e1d090613882b70d4a09021b1c47b0fc63cdc06f9023093640aa01cc0ed105203f46e1865d206a131c136803123aa1eac3ca8945014a3d9c04582b7213a38b42838e65205613ac06f93431a0d001601c8004839f03f432e8829057a08240e780110d0e1934376828d05fd03f641480ed098e239407e87971a0e0d8c818844f1e46370c0638e2d26a22d6453c902309c61cea227c82911ca03f43cb8d0704fe07f46e180c71c5a0aec17f4363905223943aa80fd91ca20a477080fd0e0638b49a89326854b025c929418f818e341a07ecee101da131c07e90310c76113c7b3818f1e4607746e18205928a4adc9a7418f91ca063c68390370d2e) (q (ReplayFast.packedGroup 6 0x281c17886b507d21c1a040c8490a96021404091f100a62fd20b7c5e10aae177440085b710a21d2a062d071169d021e0628087068605bc65e839328890f8e0be89ea82df03140438343197a1dd426d8969232205f40d240c5879e1dc42178423010e13ec26c816f01890f7648a816d130105be1c983730bfe0f8c23d816f09ee0f74a6b81ad20e90f763e891a7222a290c35b83dc89ef11ec49c816e87c70dcc2b983e30fa253641bd84f68ae717fca6b81ad0ae63d9488a4573a99623fa1f1c5e7077a0f8c2ce857287c70dcca6c871d0b6a24c454540c589f613641e7842f018a11ec0b790c5222903160438373084610bc3b883cf09f6136406285e329ae49a40be89f90d6626fc4e982f119b903162f388c3109e11ec9ea816f07c6469c49c80c516f524e635a911492631acc88a48c3a9ae06b44be899925aa1f543598fa6909f179c427859d24b9213e8d3884f16f60e64062c6b70189213e8d38a43018a1ad455644fb879e1dc42178423010e13ec1c984231186535c043842f0ee20f3c27d9269010e108c2178771079e13ec46194d7125a168c8c3817d137e274c427492d8e46499a461c087084610bc3b883cf09f60e4c0438423085e1dc41e784fb230e178e5f585e306f2168c5878a8d00d2213e17886b519aa33722f1c379256913ee1b984fb230e0ef42f185a32aba1f5ca6b880d901a213c4ce89772232261a427c71f101b266c4998999130a1f5496a884e8faf0f8c3e8837b12ba253c4a9873d08d90f8e4cd8933133225644c292d507c6213a2f1d1870ae6535c92e924d0bc626744bb949d1225178e9268723121a2644a4e897086df17dcaae93d10ae215d42bb8579288642941b786a10cd20b543734573a4ba178c3e8857306f614cc4a747d186f6256a2f1c37b12a915ce1bd895d125a253c33b893889f7461c2f385f70b56469ca6c814123f60524aae815b020a15fc27d84c102e20aa227dc5d5292611a487284ee89b753ec835422fa29625320d6c5ab243506961c989e8818b365c88a8aac810f021c4619191021203141a181a516120e9c183886521ee06b20d2c087118646440a88109018a179c1a185f7074e2f242d181a52226219487b87d70d662c0418381ad99c6036c6ce41a5810e0d0c06288c3021246441d38bc90d96168c9de81510bce17dc8c38573280a23ec87b84db15c61d6c0d2871f165a2c1c034830719c506964b4886d12c6257c8a69084810f230c08480c506864fec46181090686031427d83a7075a0f442f383bd11ce069404382f7101a168c365851702fa27a44f0879f138e08bc54393d513c5021e39985e70bee0aa4406854b0b4616749ea8087018606b40b88dfd037624c22cec6cb055226d42f18f310fa106968c38343018a230c08488e709f60eb41e881a50b3a0bdc0be89e913be278c38489c6834b461c08483a70e66179c2fb82a9101a152c2d1955d034a05c40d680c302aa24c604a83ff0baa1d6416d480d82fa2c2a27dc8c3021203141a185ff101a2d3c4b584fb20e1203646180c5068604244d78b1b101a24c43eb49af86860314461810911ce13ee8c380c506860f4458d89af101a167406182f705861a3427d8cf719ea1bbc67c48e78e3e25a209bc1371c31213e35a87068553213c5b082a8909f039c06a80e118b11f4689a88e7109e1bbc3e8513581ce03849ab86fd18dd44961f483e7138d4486861824309de185c90851198e8211b288ac2f111cd43c630b92e899ab179c2fb9405230a056c8894a4399aa03840738c669347290c4d14d8f9b1e319c0648c809b1f036c0678d3499ab363c06d8cd49b2f343c06d8dc896171c8c4f243ed8bc20fb24d7cb0b135d2c6e6c580e101ce318a585c0db019e34c2498c6b312621e7a55dc9a302fa246a4d7cc63019231f2177c2ef27162c2a49cc6b50bbe538c87895029253038463148c3818a1dd2177c3e912710316211842f085a1dc41e78d97229203141779153280a24a408588c3136e24de38f839892534b5c18691491e920bcc09842ef879e365c0629149157626bc58d9115126e0bbc4944b1b879e2aec6cb9149018a26bc58d91158e3e0e6417790e182fa26c258dc3cf1576365c8a480c5135e2c6c38f90be935f26bc87040c5a2921b2c06288fa935f05f44df82ef135d43863ea8b1a9b2f2aec6cb50bf87d2244a3eac7d51221365e1e790e122a642fc38f8d96a17f43d45cf90bf164943d63918ba1131a1f345ca50e1a1c24ae44e250e1a56249aa863c17d133142fe1f18b1a9577050408385ab0ad6469c1e78d970e3e2aea6cbc39905e2362a55dcd97173e284c5928abb0731365e3918a0716322dbc5ca422f93be365c4f040c5845e089424d866301894216384893a963744ac0738cee955b26fc1f48ab493a701a44f9493987c6274a3eac3e913350e5e8c583d50fa90d0e1a1840f197a0e5c0c388699dbe1c7c4c643978d9e05442078775152632f42f38aad02c243dc2b99187074e17dc365810b11f6136c571875b030e0e5c4ac886912a6253c25b870912712ab61a1840f0d9e1dd465e8151152654ac1e883a70bce472487b81870e520d0c35982f50fae2ab41418f488faf33dc06d8db08e531c7c4be46cf881e32f41a1871f1db515ce25e85392aba4f447ca87590ae515b63678527274d0d0e1a1840f19790d0e0c383431331) (ReplayFast.packedGroup 6 0x277e4c1890f030a277638f891293af260c99049d39a4a10c466d49b78bce461c8d193d513f21dc450090b3142926be9398992932306146cf4983879e50341d183cf1306179c084922d084e10c44da89af13222e845924991860e2644537927905e63e0a4dad0f7258a0c324d7d2590e3e271408a872124be2e5a4c1c9571305264694789c493072c5c96849718e462e3a4abc1851389243e4ca890f12ae1f1c4c9496f92de275c1f28abc92df0f84604495f9fc60ed47b64943a85e0c3a49cc5d10b8613a20ebc1d7127255345fe43dd87ba266a4a0cfa91a2203746e641d7927232a40eb8cbe92733384aa68eb89263138c147492f941e1c8c50241cd9326243c0b6897a839707340e58621062924660be8a0e91ff4b74a8680410509239e0c2891291ab061448a43ed933225f435983ec803b007455148c3823a17ec3998061144d1cd639a9372870b19e41c2900a8fef1fdc7fb485b85e60bb450f42af855e429a428d04507623dda427c03d294521263778fb6908f0d642ea480d8aee42f2401c54b1d0514c6291853112dd1d160df82c90e8920061668e6c8ffb075446a44dbaa56136a150c2a121a5070609381c08fef108c7c547f181021df23edc0812a1d1f5e17f95248fa302040af47cb85ca3b02087c10f21c51f0e1d08af28d432ce4350462f8c5a18ba284c5810a111f0613f88468f0702ec007920a8e974a94a398a768e5b0fac8af42af8f820aba394c79b05091c260c089da8e0f460c2ea46cf94564c6c8b68d9a8c1b354c6b98c268bc70f6c89245df9b0e09b475343e38bbe0f8c00745b98bda0da48d745578316244a290c401153513de040839489ab17842dc42ab8f060aaa224cd4707310f8e37182fe855b366c1568fc285cf454463942ad89a23ec2118c1dd197d02060409301010248b41f182ad0462043c1e788b3255a028c224898d05ce499a224c0a31dbe1314173c081244e15e48d185e722a6005c8369321084212141738d8b025e31821f1c2ad04620204916810f16f602044cc8b930bce468c1e780ff0c1a2d9c1cc85570a2e112405188030fe2431426a42ad810248b411887210e3e02049138579079e0e64936915320da13dc1e9848505ce44aa118c081245a02049808231021e0ab459a8b450102468c596844912d201a42f3817d13d2054400b892f1a2d0ab60409301189e08c611881870102489c2d1925c8463061c156410f810217948b985e50102043c3068539244e15e498083cf21020f8c2f1823124c60ab6040930124ad08c68a089771226261c4cc839901561f2c4ad82ad0d9a14843fb87fd0fd21f0c8b78231124e2fec4a445e3a282020498084c582fa27121f1c5e50102043c3068539244e15e41e7908107c620341e7915302a205d43eb83d3090a0bb489543e38bca02043068539260242040be83e310b61c7c26245b78e46282a262ca03142e41444fa43e38102043c913857922a605442db81752aa6108424282ed19c204bc7cb410f87c613144b4896b021e5142262c3e3098a178c76d83e3098a178c9e981830bc61c74087890c8bc7020484090d5244e054472f85390af2168c0ba908b0d9e0f4c20180a70bc60bd41de8707128e1b4c29087fd0fb654ac20e47078e12252438e89428d9f25dc26bc9750e3a25c2262c3e30102135c26281831222244c4858539107e2462262c2f50102420429386cf0306245426289108d9f060c48344d787c6020486a922702a214e42bc85a302ea135c2f1c985130e1c744c144d7877a0f4c17a84d7083a0e3492e44d787a61f4c26b899d1e8a266a2efc3ff0db513ee4f4872113c90f8e04092270b46061c5e440cb8196039471f42ef93ba0bba087c0812601021e2998d1e8103021c040810f09f60424062c8e712d5021e0be80c5021e02042ef83e30bce021c094801712821b2a2efc0c5021e020438f872c8bbb177c80f43e38e3e27a2062c10f01020f8c09485e7010e17fc5a780c5002e16a4304849d0e4223ec5a343e3810e04a42db810f01020f8a2dbc5e7230e005a2d9d3ed26d60db21cbd0751331043e36784fb0212179c0438017230e04248c8952b077a0bd40c3810f0e521c7c1cb8958821f042408789988b3b08dc9f74573a7220b7a27dc0810ee90fa602980572151053e6fa89b6802f05440a780171e19053e0a88f0d1a06001c00a80510be102061e78771085a10bc211814f01022e7c1cc83e9133a0e4c178817d142e454c8368b2701ea48fa1f4d3d722f62e5a040c71f029e0f3c3b8842d085e021c1f4872301022e521f4d3d722f62e521a1c03b24f5053e1e7842d085e021c1a1814f07d2020495d915324ae1f3492c44f787261f421f4c9990f9a2c948a99268829f0d0c21185ff234e053c1f484f727ae16d40b68a0889ef46e428b85ab230e4f5caae8b630b662e121f4c721029f108c8d383cf06860e64216842f010e0ef450982f107d2053c8959155164a4f1408e810128c239541978eae86871c7c211842f085a0d0c1e7808709f613643918081131a13dc3e69153163102062f385f70b461b2c8a48941010113de5558a070d6a0fa427b44fb8bce17dc8c384fb0e4615cc2d19149010115ce496898c89f7179c0a8906d00a63c321a1c71f079e0d0c26c93d7255a469c35a84f707d2271227bc2f11f4d0d0e8d385ab2aba1c8c9eb8b831556)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6bc00783cf031e228c4ac95430236041c5d0418f835e003c2ff818f055e4f5c38e85b502da275208dd3490236175a157c90302da25420c7c1af001e063c1e785e727f2461c0af82af0e3a0ba417c81050216255217cc3cf05f251c439e925302a6461c2f393f9061221ac4a7802308da43ac4a94309879e461c08985ab27ae146418442e9822610343a9848505fa19e434692a31b8e036c0648d0d28f638c2157c1af001e063c21a895c831f0f3c08495350ee225648d182e72896063c4a786790d1a4992007c1af0bce0f3c894800e821f26044a58a971311003e087800f035e0abc3b8817d05d1043e00783cf035e179c9fc8113021e23d447b89992a8616ac8dc856f18d2145c9eb8b7b00ca2e4c1c2932f0236217c5b3934914de19ec07d87e6870b21342eb410f801e043c4588912821f06bc2ff816d25b2003c0d785ff021e0e5c0848b7e821f003c0d7810f0ade26721c1c06719ea0cf60be868e801f06bc00782af0ee21c7c19e42af82520f3c08991a3055d0cf63e6926e855f0e0c173400f835e132c1c285ff001e0f7438f83ed1221003e0d784cb070a0f3c2f393f9022617dcaa185ab27ae46e428b871f001e150426280fb0202186c18683cf0bba550c0898825032e1cac0118c690236217c23b805100aa0a5409886150c320abc1bb873705f22f2c16880d506791cae4698fe11119186e5be8b9516d21acc1e2816e898b4d2408d85d7111a2dbc47c400f8bce4f54997800f098a175e9608a5d21290abe3918aef055e281a262c101109a0c340cb8a94870b044c1e781092a6a1dc48d182e72896063ca1d868d070a393426244cb835e043c2b783cf0996266c3e389148adf10d40d7430982be041c9298153061a174418444358b56557400783cf24a6054c186815f020e550c2e89187022610d417c8309a9c251c423490951856217c1848a94886b044c3a982fd0f81043e1e792530ba617442e685e7022654d421a87710fb61d4c91385770ece2004087827f1049132e929814d078a4552242c11314510e0e0ea838300ce3e3a173c113025a10f2068d49b05ce034406e8d3e8777061450443639e3a32fc0f78e92835f0f3c0d785eb22520d8c0d785eb079e44a41dd43fb822652aa1ddc3bb1416132c1dd817d121d0eee0c48185099627721b1c4cb24e906be26583cf02260d8c30d82f905fa04b43b9843707a610342b784850bae0fec99a9259031206bc1dd461b86c60f3c08987730879175e5c887a287f743d42eb436389960f3c0898363086e0fec30d8b91135d186e1e7811306c6239c21b43638c36132c1e7815f022610a41b192d7021a010441243638c3610a417e84cb079e057c1b1812d05f2044c4ab896f118636a406d8cee8c370f3c089892c89970f3c08984cb05fa10f430d89b70ee5175e2eb8bdb173e2c945bd872b282d186e1e7940c8997550c1e7811313560be44e98773086e103446d856f17ee47fc08c9381104a065c86f827f04e20a540af861b15d604045ac90770a862b6c26585b513ae2ddc38e8b7493af0f145b649d3a7ae26de4c6950b136b4f5c4ab47c18f8220924d5c3cf022610cc21e89ab07f21dca4d5c3cf022610ccaa193d7125a10348ff953f104a0a5430b82452a7124b6496898d97224b42496c43311cf0fec4ab45a78bda494c9fc950d0ba2091434f94e10b4d230e1c88377163d21a650b89f5139e3e4450946938d260912412ca9521ee209242fc07123d910d60898771086920c657b8b9d0ee619e4368900b2ab6404214cc29914991cb60ec8ca8855f02a415743eb9df2402c0f78d24868b179430441af835e429c1f5872d068a217a157c3eb0da20aba3eaca27265e16b49b88a2311851d4e0408433087a1dc420645d78bb2175c2da44c592fa26344ba867b1a290ea61d4891305d2276a1d4c18528d90ba63e68a168227131417481130ade0f3c1d4875314de4b4c5cc4753879e044c2b782e90752454c3ea83a317ee298a1d4c15122a607541d491a717ee1d4c1e98427000a0f145928b7b17322e7c2ec852b17b6302a174c11305d21c7c8a983cf0faa0e8c5fb872114c90ba608981d522a60ea48d38bf7158247fc213842507ee4e041748f0f035e4962262c113098a0f3c08991530fab4b9c99044c59062469a089c113073e131493584c502260e7409888e7098a044c1e7839f0faa24b41e2930108620e7c1ce817d00ce0bcc4db808519a51f5617983c510d254d498087d5084e3e62473c4c502260e7c93a44f3941e05b45bb44c58226239c38f89ab073a438447384c5260210c4a9a81130e3e26ac2d0839d073e0dcc033817d142e19e417984f3140634748d044c58226239c38f84c513570e741cf892705e619e42ff9075230e25dc042868d00d6274a4c1c7231355239e4c1871f11cd260e38f8113073e1fea48cc7fb11cf062448c47fb91ce265208ac18902fa24ba089c11313064a3408989d7130604543fd92692a6a26d43e68a14936b4c0421385eb079e26d494747fbaa6a26644888b6f13350456089898324e9044e4eb898306e6044c4ef95350d96145c08a87cf82fa1f3a08ac5a30bfe17ac481895d02da50644a8885f230e1fec4a7411393ae277ca9a8115022605f438f925f142d04564c189dd13ae54d44c181150f8e51a24efca0113be282e38f8a0e93bf05f44ef4a018312) (ReplayFast.packedGroup 6 0x285c8c383e710d100760368113079e0184007938f01f6019c8a9801d0bfe043c0d6817d072d043e2ff811301f6043c1e785e727f24e3c8a9843307a6045447a8afb16f602a48ee87410a5e45c44308b8d106a05f49ea9249072e2d9c9e2811b0cf629ba08ac3cf022610cc1e985ff01f6043c9c7915302da2b947c88b5b02fa073483a410f973e05b45bf406d879e01848c38113001e4e3c07d806722a6043c17e812d00da021408a90c702fa25dc4a490bf1f210456346899d173e0e6c1c1410f879e01840af91870226003c9c780fb00ce454c00e8433031e0f4c08790c7022a05f44a441159f2205f44bb410f82fa2672033c10f00ce044c007806101f60f3c9c791530e3e27341578a14821f043c09480670226003c03080fb079e4e3c8a99187022a0bf4096868d010a0e3c1c14115a30e1c7c4e68a1513e60bb436883c50a663e8c8748f9c821f019c087811300c2003c1e7938f22a603ec08a81ae855f04444fc41af922a24240888900821f044c007806101f60f3c9c79153230e043c0368911122a241c2448900821f0f3c030815f230e044c007938f22a603ec00e8433031e0f4c4888915120e3e44480406782fa019a07dc3f50fb5019e00783cf022601849c785ff22a6019c17e812d01f606b4087868d060a021433d806b1a4a1dc421483dd1a1a0fbc56c410f8bce17fc8d185a927aa1dc4304810f0a2e1cf40d7816d0be624fa0d7c94715d226144be83ef22e106b61e780610bce4fe40078113271e454c9e2811d245a04240d68101085200745f7884d00aa518207dc06705fa003c1e7811300c24e3c2f39153230e494c2e9943f00da021407d853906de10a486a40fb81860f14411406d879e01849298153230e0bf40078113035d019e00783cf022601849c785ff22a610cc1fa806705ce01b418283dd2ace0aba036c11300c2003c1e7938f22a610cc1fa801d0bce4fe49e2806d290a046a036c00f2a6601848dc8517278a040407d8113035a0474aa183cf271e454c21983f5003a0f4c2ff806d0e4a0ba439f861b0bea218441a92ab2492044452242e982da22ca173c113079e003c8a98061271e10cc1fa8067003a179c2ff93d50186073408782af02da25e449f83c517a10abe4a3811112f907361e785e727f2044caa193c521464cbc080884d294618740cd831680cf00742f393f9230e019ca38815f02361c7c4a38975078a02a417685331f3a383c29c80c2835f550c08e922d035a504c2149460831f179c9fc806728e2046e2d5885f109901b600783cf022629c42d99491143a1642030c06d00c2003c8a99275022b54cc8a989c480db01b40c28061173101b60be806c8223477436882ed1f9901b60c28061001e264ca99897080cf17b4929815f0b4e17342e385d3008601043948c2a80c3003c8a9806100ce13cc0c481150ff5019e03083cf022604442a380670ee610f417382fd0cf21a344dd905680cf01840888547001e0f3c08983f50866121417e86790d1a045404280670736401467a806d15b9045600791532a66255c5c8411180c2003c1e7811322a604443b983fb087a0b9c1e982e505fa19e408a811b0b420e6c8059459201e1cfc359918113fa06145bc411b839a22742cc91f9101e449c8e188d4822b54cc5c886790b3214d48fc871d102a16d441a86b31341044600783cf02264e3c8a985fb0e660fd45f7843305fa1f54033941d022a17ac2d293f9277a083a033c3cf001e0fd4089843300c2454c0e6889d0b3247e440a88350f421acc0c2890880c30f3c08980670222019c00783cf0226454c1fa8433090a0bf4346806102520e6c042838280c3044c007806122a6046c8b487fa82370f3c089800f07ea10cc17292530ba61ccc3b786cd090a19e40af82fd271e0dac50e85cd0bda171c54c828d0d5a1c1441c881700ce01842e891530b2606bcaa18adf0a2e2e449d583ba80c3019c1e7811300c204463b9843d05ce0bf433c868d2ad1018603383cf24a6174c2e385cd0bda003c089938f0e660fd421984850ede0bf433c8a990d1a0abc1e7815f0226003c1fa843305ca494c2e987330ede1b34242867905fa4e3c1b58a1d0b9a17b42e38a99051a1ab4382871d1072205c033868d17de17449fc811122d2042c857862d0c5e4f248ab883b26a6018428b858d23f250dc1e28ff08223003c8a985930236550c56f851723f22e42033c00f079e044c9c7915300ce04443b9801d087a0b9c17e818f0ff60e6c0c488308223019c1e7815f24a6174c2e385cd0bda003c089938f0e660fd40888433090a1dbc17282fd0cf21b341b58a99143a0a342ad86ad279616543828839102e06bc157c39b1ff23fc41d88f54835f26544c7853524c1019e1e7800f22a6019c3b983fb05ce0f4c33c855b035e16841cd873f230205f42db41af8226003c1e78067271e454c00e8773087a0bf438e811b031f0f3c92981530bda4fe40899543023a16b49978149109e211454a4111823a16b454e814880cf0f3c0af80fb24a6174c2e385cd0bda003c089938f22a61ccc1fa8433090a1dbc17282fd0cf21b341b58a990faa2874146855b0d5a1c1441c87990e3a046c0c4839b00ce0444502411b921a06144c5400f879e06bc2f391290236003c959811b001e1f3a08dc00f079e06bc089818f164a229c4ad95430236041c92c418f8226)) (q (ReplayFast.packedGroup 6 0xeee007812109b20eec222900f085610f47e143bb885a048426c800f08920eec57f82ab855612141938fca877710b4217800f09b20be457e8449085e003c26c82f906620eea242c33105551126217812109b2003c17c8ec908921214249c31d1f0e368c1268f4c890b0484007950720d23b24216842f09b202048618e710486024c24294111f260f3c82c8f3f0dee414a242c0810ee602042fd86e30eb2150c1e78c4b151d1126090800f2a0e05748348633085a10bc26c82f9186e30d457e834129261d64806444586620c7473e8ec91fd110f60708de28777351472c42ab9cd20c7473740ff801e0be413080ff06f2227c1338e5c84db003c0a8948d22a6226c1dd815d0555098635b86b516250486130800f088a46ac00782f904c2111451a84490242430c26c808104da10bc8fa9319087909b60078a35089209b40078a3522a60be40d08081065e0cdc2448485020e4d7a244d2cd1a8112160078a3521862ce417c949102b6057431387130baa090c94e839f08db303c5df426d870a003c08482f9073a06ec91e94d509e24ce413680f300761f0c9779461253a20ea136c32f066e11b41368d4888db0cbc19b8e6e8893003c1f891aa884b16ec2e3816086172a3c5ef8bb482430e14130800f088a29fc51a84d90212020417c8449085e10b43b988c7084a0064090830b0e6a08f2212c5fb001e430c59c907b151e0cc42128e468893003c22284d905f21b3c6b391f5019237ca222c4d90887003c17c8a83085e53b400782f9150610ac19789c0888306047b240ff801e0be47b280ff0e7510f6a088f93079e221a212c00f05f2103e72782671a81098600784d905f2103c2068261084910d65ee8af11765109626c800f05f210b498d441d8d6e27ea130c00f05f21364207826104be09b41928f8684c328dc19282611b11103e215842f1d6910367a487cb1cc2286c1928d5687f732cc667942687eb4c7c7bf43e79d463ab21ebce7105f622421e7c5270a5e14d45b54117822e35f21e4cf59201e096c6da43bba18618dca84883685130a2417c4109829e042445d814f02121c7c4604109831a04241dd88ee82130f240408109079e053c0cb819d152a0e9c0c181092322061c43343cf829e22d41e4810910da05f40848081029e065c006819d002a220c2828a93074e2a521e4c14f07ea0f5c1e483cf05fa220c17283e7115a22ec0be886d0b5646e4aae853d115e459445443f587920bf40c1888b0e3e223a1e7c14f07920bf4449818311890f260a788b511e60f6c47983d705ca053c45a83cf11de0f2439e841d0fa6449c9e088ea87af053c1eb88b50ef20bd40cb819d07df3ae41928f8887db0c9c1928e5087cf05b445d43d781020a1a1e7c38d11d50c663bb8eb4850f066c0cb9471254a0be2124c287163a0be20a7c14f0632065c00782f9033606741838eac829f09241e7841f0632003c17c819b032e00340ce8ead063a053a1e7c3cf114a1c7c45043cf849202045f7839f22a60f3c1eb88ee879f0eec38f88790302222a1ddc71f11d50c660cb824908560674315861d001e0be40cd86c31d2e0c744e04249801e0be40cd819d04920f0c31581970c3a0c641dd83cf1d7a09543618f6a84930c6400782f908520f0c12443d790fa06044474319801e0be4315819b032e18743618b1c8493003c17c819b032e06747708fdb1ece315418c8249084a1fda1e7c3bb001e0be41e1819707723acc218901a8777003c17c83c30336065c0ce8f471d360c647a8843118050b9e21482e687671854979439b870a066c923439984d23a821c2c3850926110465c8ca7073221bc45b43858732003c2498ca707364ed41c2439987321c7c24984411972062443f43998926329c4768441197221ec1cc88bf07660e6e249844527790e662498441194e23b465c844286d70dac848439787a6440418f438591da14944444381855a48bc2da436d88fa34321b5cd8329e6366a145c71505160be2174c2e907023d0c12c8fc2862f17442e1853d09d10a3614687ef05f10c161ec83d713a10be618281890fe60c5c17c4305926e11241b5838515220db455a830512660e5c4df8151225a1f34546439786d60c1490c4385870a24dc207836b197a42ea1c7c3c91fed0e1649b89bf05fa0daa1c1d2d70f0652321b6c36b06da2a4417e8109030e1b521b7c08123cd0db61b5953508910be69eb82f886d70e6438f8aae862f1c8c1cc4309944e1dca182c08128190bf62f3808122510be666f8398833f0b940cf81ac85d30e0412582651ef90b9e99182e71dfa096475342e784a209ac7be42af9a4a076c79941cd8dea1bc477a8f2f03b634820d8d4071f8a418c380905c835f06bc7d98fbb0de23ef20d7c1af0df61bd47e041af90923ed20d6cef70df21bfc82f419f8dee1c0482c418f833e34640d88ca082ef12fc276412d84de3f0a08dc25b1e8504562f488030d421ba2089d097226d043e2f48ff481f7166c8fc406d932a2e743e68b2080cf05dc9fc402180160084079836c80c343f4147401d8cf62d9a007c0670226003c03080fb079e4e3c2f39153003a284c50b89cf0e4e0bb4368806d13f6043c9ea89f510d23f7c1e98833090a202c33e410f801e454c00e806700c2044c1e7938f01f601b44fd8a17139e1b441768a131406030c37580ad0a362d5c70d406d939e) (ReplayFast.packedGroup 6 0x19c17c474b848e1d2a030c06105f1044e1238112902b23fc17c480b92620be2007c00f05f1104612384108ff7091c89047f7848e27223f9c24710390a6e123829a8fdf091c54f47e7848e44123eec24722911a8635082f88fb7091c87247d5848e29623e9cb7105f11f3e1238a7e8f97091c76147c7848e541a3e1c2471d911f061238e708f47091c53047a1848e28d21a0c24706811e6612388428f17091c89c4773848e47d231bc2470c6d1d4e1238a528e8b091ca394741848e216239ec24729911cee12390ce89a7091c2694737848e55aa39ac2472a111cb612395288e57091ca3c45b18b620be2354c2470d51115e12384568e53091c9fb4727848e4e5a392c24726311c5612392bc8e13091c9814705848e46aa319c2470c651bfe12390c28d7b1af417c428385060be213fc27f05f11afe12390d685030a0417c427d84fa0be213dc27b05f109e613c82f884ef09dc17c427184e20be213ac27505f108e611c82f884e709cc17c4237846e0be2024c247009106a612381a8847b091c11e4301848e0c02121c24704850a3e14782f8884f1afc17c4285850a0be21e8c24707a10bde17b82f88747188c85e439d87fe440208ec6150c32357408e951106110c1e65e877c85d304242ef42978422086410b81ff048e0e8c42a839d212e42dc2a982e9084e0f0c14b85eb2252091c8a486ff060e1c1438f870925951c16945930c8dff4c2c183871f16410a5e7c08fd11fa633947888fd5157e0a5c82d87de85d3057c1238457008217ac17493f7012e0592374cff30e7240b2001d0ef00051616007858505f11b6e35285ba8b0b12247284385870a161236ac38525f51b461c287448d8f0e1497f4611870a18422f8c3850be105ee1c2817a8d870e1489f46b7870a20b2350c38521951a6e1c290768d1f0e1479d4689870a1b6a33ec38515a518c61c28c688c5b0e148e2462b870a53ba107c385041d188e1c293fe8c370e1441d45f5870a42d22f9c3852475178e1c291a48bbf0e1442645dd870a45722ebc3852279170e1c290948b770e143184023870a008a12ac62329da09542ef45b782be115c344426184c23d9c6c382691d4d007600e89168b674f344ba867b1249007633c801c8b4f1874a5945a184de3b3c74781e3194907be13581ef19ee076465d41ef83de076c78d45958b2a09ac63781ef1b61165662d8d4f03c6355a2c9cc5b03b231722c8c00f053515be0f28d4e8aab07c40ee8d688a8315040f88f8c8a833a1c0f28ec6822f045c3c54525801e1b1a08bc11704d609bc6af43eb87d614940f881f319f514968ba8ed2875310ac1d4451f9f763e7c1378d948a3702043bc451986ee0e44583450584d609bc6ab42e786560cbc76c42498492003c17382f889e7178c56889ec89b32ca4595851f16790e2e51c838b147d13162628c3a8997132c5f183251845132e1978be0898b0cbc5f94493865e3bca224c7790847359c77980df19510fd675c832f1f2d0f9e1d4800f220a03fc17c84490bda08b41f3800f220a03fc2f6822d08920ea417c8cb31a960fd4211448581022632224c00f0d3e1b0c53f877f07523d2407084491aaa0c746ab4449865e0c946ce44458baa0da42fd86e4883b2fcc5e3825f18410fee0148c1f049a2f121d4c00f0822441407f842f084211149818651196607f49d683fb0fba1a6434e876b0bda10940b0841d02a20d9c04083a90e3e49d2222c00f220a10bc75a9491156511062f4856287eb0cc419383f48847395c44f441d8bda0fde59c869a86c70d8c1fb81e30e590fde67d81db1da50eee2fc8543079e313219dc8ab12f509b675282691b09098613082511509098677082571acd04860908ee11ace09bc77e412182422ac481a412184d609a46f141179dde09a46eb40ff801e0be404083bb153e03fc8a9841c81ff11241dd800f0242425c26c82f904c203fca649409022e1cea07fc3bb001e0be407f841f01022a7c090909710aa0e8c9778f650af20604836848484c303fc20f800f05f20eec0408a9f0242224413683a3067503fe00782f9077609841838121216e03fc0408a9f0892136421d84231ce20fdc20ec1850839108e00782f90477110457e40ff801e0be41dd84490242136421680ff04763b2457e842304c20c1c220c445049e096c7c24423801e048411d8ec907760be4211842d01022a7c1b3944322a639542b5833b8882107211dc3bb001e0be407f8423085a020454f8449024208ec85b9153083a06047b281411caa0c2211dcd4b049e299c98e83b90662396a07fc385084610b422483bb0242042400782f911222bfc738909b0926502419d86170476435c0058ce701fd0cee09084932812003c448842d15fe108c738909b08920eec17c833b01ff03fc7b2433b8242003c121800921ae193424982f9077622442168aff084639c484d82610892425c04092510675124e00782f907760484448842d15fe108c738909b04c2112484b808120d2541c121833b0ff24a7403e9332867726ec2a38f3f04ce37146d6833b1b41045e24981170aaa350a249c24f04b62b321ebc00f07ad1126224842b085e003c09083bb01020be454f8181090a454c85b8261060e0de47e744858776003c17c841d8d6a1072224c3bb001e0be40908421212e020454f8f651972469c4ab44459ca635d221ec49315f9))) (q (q (ReplayFast.packedGroup 6 0xe5205ac00f0fe2011c03d807702720a0c079800f016a040c27d4077828a050c27181d7197201ec02381d7027a04d408781450286137427284e304f60a0c0848081001e01dc08081050676551410586a10a9e0b4c2a284b30b022a3c3a1843885a70414080937d070a4fbc2ef420b82120204aa4854508ea0e149014077850209ec09a807b0d3a003c0eb8047069e04f403b884c83af01ec00783a7021e01ec1418281001e151a09ac07b001e075c1d6810f03ae01ec0238135027a003c0a284270d7a050c105851b09c604241d282d30d421b942a7872f04190b4e3709549119108362fc91ee8417137408485fb20fe1b7c2eb854f151d075e087814300f6011c0a286bd084e0a0c14081090102003ca31822905a619a416a86a10a9e075c09e81350efa05e43148d130bf2140c2c587110e8d075e03d800f074d06fe00187a48117023404587930f221ea48668c9f0c1e08d2087c145001e109c35e804700f61fc40df814304f60a0418c810f0d3a43da087c145084e1af40a1800f008e01ec3f881bf0632020413d8281021e0e9c1d6820d04160b6a087c283001e051403d87f1084e1af402381bf02860c64271827b050204e409e810f05ae0e841a7868700ee198c0eb886e877730bc1928bf28633197438186e485af01ec00783a5041a05143f884270d7a011c0df813d04f60a0416e82db00ee10220dfc1090bf60f8c87b83a5074e04f409a911d2276113c2f9904682870b5c140800f0fe20c62048c00f0fe101ee0a2804705ae0a0c00780910a3601ec75a4091828a011c2138283001e1fc408483e321ee3ad203dc15b1672524487b87130122146c262807b092502460408ffe808f003c3f8804680f7139465b4047828a1af4213827b05060a0408487af09ca137402383ed156601ec310854f0e260244961844481230d241f1834722ed01ee0a287af09ca138c0078281050609ec02383ed0ac62acc08480810d422aa433286690cba1b8433382d9012217f42a2830f0696050c1d683bb00f6162c2a887828287042419d4091861e158c040834b037e0e540a19361012205820dfc3bb027e06fa1ddc081075a16bc253946284170ff41ca41bf84520eea023c28307da05143d784dd09ca138c13d82830502003c0df86210a9e1c4c388876715661a743fc82db05be016ca6083a70416011c9cd93e70ba91fe620485fd1fb106fe0a2827b05060a04084800f0d422acc34e8aa9037e0b6a3d7c2d70506157234ec349068e0b6a0dfc1bf0749124e2499006869f0d3c16f4547a8c60eb20a2c00f05060b5c41d81450fe23f9227fc51b1fc90eee3a8886e828b0eec27f81450102151c24d87f909f513fe1dd87af0d3a13fc41d82830102003c2a18f93017202cc3f881090bbe0fb21ddc83b0506020400783bb0efa3ad49eb83ed027a04e4a0a91f2877720ec1418081001e1fc443383ed02b60eec2d28546877717ac04083bb2225219e0a284fb801e219c27d89b9031621a2437c86f030629043918a3a90df260c4d84869810224ba433c0810306219c0c08b430e462d2a433c96b0e46259242fc73306e11d1e141800f0873146c42f43ed87da10e227fc83b028a0a0c007886709fe1fc41f644ff8d322f9ca17815b10d21b943a385f909fe2b8c42648678d322f9ca17886710d2146c3728747185e30b427f8a8e90d30204371854290cf1fc421cc4391d89217e17784091dd20c947f1483b92860b5c13d82830502003ca178be72922493c41d87f1073a2acc1a482d905b61a643728507063121660fc81ea90770ffc1a3851b15651b0e77483371ced05160a2942f279e0c3a18ccddb01c23ee20a2c00f0fe20c6416b82830d8502d69e783a71d6901de05780b5021204649e785df236205140a180770f051b0e05d80810a863f9218cc00f0506466c8ff948d080602041d383188abb3bcc19b8e7888730cdc735407780ee0e9219dc15110750b5e040800f05ae1b0c297885f0aba0f3c21c80810a2e420c05d91ff030e0cea2aec85f0d86060c16b85170102003c29985270aba2164a6e89f08abb020486e8b5d10ce04242d2855d08a2445c8e6810310c31e0c2f8485f831a1b0a41dd1ff016a02bc41d46c3801e020416b84418a5e545429a8b3329ba218216bc5350a5e003c36182d70a36145c1408441087202ec0718fc88883003c28b82d7010211042b9cb4b0e3e2d22220c4bd088202ec0a895228883060c04089ca85af1b0c16b869917ce1b9216bc6c30d321b9431087470d861a643728081001e1de4141844105ae188442f83fd061e47fcaa98eb488831b0c34c800f04f60a04084857310be17f405a80af02a214d4434854b0c4611ac22046c3801e1fc4361486b810226b40c18a3c90d3149c433c08117121c8c5c048618a6a149c59e46c38dc602043618427079d1b0e00786e302121b0c42fc53510b3149c04089ff03062cf221cc081087227da427cbcd13ca06145a1484d92ae1212424cf552012096c6d7434f869e0b72423d3d70909211620482e090871334277483b8bbe058241cc6ff09dd1576085855c906f1d6c4234831945e54040638d92835f536c27741ad8c5a05ca0cfc1af033e1bf40d6482d8cde16ea412cda5064e353240ece63064e3e2240bc0bb079d091e1238afe8b6f091c44c45a7848e169a2cec2470b6d0be62ce82f880cf) (ReplayFast.packedGroup 6 0x1eaa00ec01d085e041400788630fda0bec09585b30ad2017c218855508b202141c1833d1e310e0e098838312421c74493438382fa0fca00ec00f085e0bec082812b0b6615a402f84290862158c36d85a710c616dc1c185ed05c651041cc93310c1e150400e84e30c0a155409891370e3a519a36dc00f020a1a6e34f910c8ac7003c21782fb020a04ac2b4805f0862057c01d85630c1f218c3f6935f12320f1c4a245b3820a0bec0078411221d168634f878a8adf0bec0078411226515a60828567801e10c417d8567085e057c2b1805f0fce0c246ae8a948ac710c4217800f06de1f9c8578a948aab158c00745418a82155413482570d3a079474045558b2a15542b745678f2e0e440a04105894e0412282cff303ca3c8200ec919230e0072253c2fb03df10bc2c841058a0a159c15a82b700be0bec2148431085e003c2b481ef033617b4a46925302be4d7c04b8105020e15b42534583949606144d2456da65e05220f7c1170b72160c0f78f388ad314142b3842f056a0adc0078117127a3e4a282c567056e0bec21785050b66168430282fb230e5574346813105ca0bec3b8860f001e1a6c33b8a51148e47642b4856c8d37003c2178f388c1f293c52f8a6f22ca29ca2d9c00f23c61a3481485a10bca18242d585b304d61ad400e8eec8b671a3419e90528b4316840984505885e003c08b800f00be10c421782fb0ace07bc15b85051e7107be51081ee8a0b1504282858383ca07c474786ef1d21159e217828c896f40b468281fb1fe5017e02f842f05622e2c146447984ae3dd202fc42f0332017c02a800f10c605e60af92530076170a02fc42f00be0aec411412b8722057a03ccdeb0c1d017e02f812b05f6003c1e6801c80bf04ac338817905f610c400785ad00f220f4999805f09c61f2a03cc17900f210c49978199085e003c43181498bda132a095c179029205e415882fb086210bc00790d9025605041cc83918ca201040d44149a20616b4158842f001e04ac00782fb0862104402f412b8f2e0e6202fc12b029247ec2b5858300bd05e615d82bd05620bec2148431085e0b9400784b70db610444319111230e4f4423c833d0d3605e42b383911c9a332412b8c6c8acf16cc09841798ace05e409181d08b6726cc2d9891f22ca24722d9c12f02fa26a4691433d8b661fb419e46db801e1b0c15d8429291912de17d8431001e1dc420886c3033212dc4d392308d870f1c48c46a38d4636041378f788d47096412b8ddc8d373d547f882571b5d168600780810b421a6c351843110c616e2351c00f0102149409045b98a0a3f5a1ccccff0732095c2dc469d9d3235dc1348f508b43168434dc00f0102218c14746679ac607646b745a18bce168417d800f10c60204146816502aa090c74687391e7118a62f380810bee18a414646659bc240cc1348efa8c6304bc682462982ca17342c0423f847e0a322d0c00f0b4208f404b836e8b43003c43185a08c1f34b469482511a6516e61288d608b43020414645058a0a36c41348ece8b2b35dc1288d568b031aa43969107047911e6042805508f24f140e84563a30e218a0f7c1ef12890e661cc8d80825b3e940968d9a83df16540f785a08ab7003c2a3c45702bd14c630d917f004501ee129807a840b094c102402180320082294d53909b90cee28b833a81b3034c06c4297852e003a1bfc1e506fd110e221828c8a3b0f44023451b801e4dda27fc71323050c660cd8318848f091c13b42f981660be227dca8305111396121800e89bb4a9414244d9869a49c2265c5c302c9129e3a287fa89273a142dc444f8ee6003a0e1c1c30a510a3e53b828e888b077465a443988721ef2220c28b08ae4a9221ccac3273d106e35190f312010fd650883f51d3209ac7ab43f584a2096476743e380a20e6a1a7c077004a0d3c06c8c7a812301dc88580d9067631ea03bc09100ed0e2e15b8a7a869f0cec517802486972ef46068c34867728bc80b424f9bc6093c6c343198cba1b6a16bc2170fa906560ad8125279e05cc1ac8195151d0b563fe838a85071bb43eb4281824a03d213dc5d70edd07a63d2934e821f07a466d40d981b20334630409181a620c203bd50101d63f1a023c00f0fe20a0c023810f07d9011e0878077008e0a0c140800f1672024413d82d5068e2aa420392810c421c44389942f0b721d9a16ac27b0d860b548d383a7069605d216ac27b063e0d3416a816084f7174c0a98151258655441a6827a85ab170413dc76904f61b0c20a84f282af055c62442d39df20cdc73d42d19552225a0e5c349039509ee75c83371cc5082e33086a0821f043c00781d797920634242414581b633820a1cb39185a0c945f8410f80ee003c08383a701021df4081810b008e0a0c140810902864644092906d21161a6c1a386eb0fb213fc22083cf0ab6043c17a851d1f89050e00784f6827b17f42fd81570816312209ac1eb10b207cc75541159672132a087c18b0a61022e08285df05a218c203bc04705060a04007808b00ed02d6388949080ef003c040877d008e0a0c140807707e9022e040877d01162acc0ad8eb507ea1314a48871315c61884a1781151006137493e84932862106c26c408b8bd602043be808b045a3ad2045c55b285d01ee018808a80ef2f241758ab8808f0424040800f008e01ec03b803b0272056c05a83a70d1e)) (q (ReplayFast.packedGroup 6 0x96c78081fd0092185449580c71bfd002e6b481fd0e7a01243648d490c32002c19383131b3904360c9810d17560a4457e83c9003a0c02086cafd138208cc12d826f1ea604347a8423395fa27046d58d77021a0964184419395fa27047ab8db104ae3fccab18f3504ae3fcc08690010c72064c39e80490d92533c1554193890210fc0c981d503fa3c6c32c833f0cfe1c8438c8abf0fbe43bc30982330c010cfe41087e10146206a17dc9d913d20f84583429f933e054c1b74203801e1c943b683f90fe5075e21b801d086506de8c8839482cf173442085c2821b133413e407d80fa04342668047036e09f400780810efa314c62b86fd183d043603e854b24021734929407d85f601f4086803d02ce265c16b834b06fe0ddc1988bb082cf01f423d854f0aa2059c023827700520c4c0eb833f040618fc26888e48137026c011416780fa392a086c5710af612cc32684af00fa0bec14f85cd0afe16f40b3810d0d7e1cec3d18a89213203fc1c1834b100a136a1c1c0ff266e1fc41fd437f86960cc45ec43778d5a099c1a5833117a50cfe5d883271775080e5ec83271851075e5eb8327184904362b8857b096601f400782fb0a9e154418985bd0b9a059c040810d03ae0b541d68bd5064e308a086c57f0432080c84c88050efa136c61c407d832e172c2e4854b0aa215ec2de85710082043403e84b300de18aa0ebc307178a307c06e8bae80fb15442a58041021a17342de807d0e7a0594007854b03ad0cf60c68bc885f717342de82fb2ac6059217dc2fb008215ec2b884b3042a54f217dc57b0ae20bec259873704fa392a17dc5cd0b7a558c0b3429f853e0a6429e85c90af616f42b884ef132e115c384803d09661cdc5448e4b07ce0bea195c02906562f041258bb88657095c1268c1285f71dfc3be83fa853f065c2e685c90b7a13bc02382790d7a09fc96e80410b9a4b742a7854b0aa215ec2b88815021a17cc83942998b9216f4274405f80be095c34e425184a22eca136c2991d3a09a41364299991e095c136cc8f1af609446ad423f9f3a09a4758423d9ebe346c7ce41ef8e9e09b412b82511ac9044e9909153022506860fd84f48303110c0a7c42d07cd044e4e284850302495c92e402d9c0e381437a8e02803b0074217802d0862003c3f38c0680bf16546d3401d801e0074016842f051a1aa402f81130c5204143958f92823b3b9c6e482692031044e217800f005a0a34352801d047d017e007801d085e00b414686a9022e017c38a87f70ee204144dd91cf079d017e016842f003a017a080c6fb0dea199202fc00f022e0a343148105089e017a016c00f085e053c0f782130852044c01681011996330c1378c5e8203003c1098b23001e09641d88d0e805b10bc2188429029e07bc0808113047a07f410981d5001e0a6417d825904ae35bc007825704b2131c02681a1005a0a7c53c8dd0805b0474016903c85f70a6421784310226003c17d83099fe6096c6d342fb8226003c217814f053210a40f78101047a07f4109821503aa0bec790825b1ad50bee09784c7001e013401684cd001e4084809825b053e38d214cc42f086210a40a781ef0202131c089823d03fa003c14c8f511e063d6c026837f0f6213343f0881b1eb90a660078113029e10c41958f5704de35da016c481103600b43c7423d842a003c11e86a31ec108f6007823d205a096c6de423d8d46003a0d0c4cd001d04060808113885e156a080c1ef03fa084c10a814f085210c4217800f0202044c0d0825904de35dc0978c5e834306847f5812f19f906860d08f151fe233b47a8829f175613347f641a1825e2be46614113822618c47f9411d9ff604bc6874113801e0cac7ab82571b610406a4181ef03fa084c2148431001e0104080836709e203cc2b584cd25de0432080c00f0202053c214842f21ee044c3b887ef1ed5044e214814f001e0074080842f02264cb417e82988227003c0f780410202044c35f801d12de4a8c1098197086210bca4985e707ba24f42d5862a822710a40a7800f085e4cb2080c5ff029e065c214842f001e2b9c08092d7291a469c36a85351eca150c6eb8479204d04062ff800f02024f5c2f5889d1eca2644089858d17fd0406007842f02be10a40a78ae70bfe07bc0fe801d0862040407990f7021a18cc278811c820308f408081a0847b3d947b541a1936a04320a7c01d0f82003a095cdaf0dde36ca082d25302aa08f202fc517079e42844dd401d820a10a400e805f085e52343f68816820b017c00e851708523c8a02fc01d0a2e017c365852f0a66041409591870bca18242d5814f02fa135a0a7c9ef0e3a27ca095c6cb0b6a04ac38e89f8825705f42f391b90c1216a44b6410580be0074299852f0a2e04148f18b5a820b461c2f289f50c1205f42d5897680bf007417d8431085e017c9af814f020a04ac2998582820b14d42978a5480bf129c082801d00be10a4218842f001e0cf4184833f0de21ad41f981a106ee0fd415b8ed0867f0f347678ee71d1e0e0c19f83f38a6a2c821e6ca1904d2199c2dc4383879a3b7219ec9190d6a3d02082c567020904aea9b856c820b003c43181050ade017c17d8429086210bc00794ff11021e2c34f82e3233e183a082c05f086210bc00786c30f550076082800f085e0bec09585b30ad2017c21888630fda007448c935f079a) (q (ReplayFast.packedGroup 6 0xfbc0d780e11acd06be0a7825f1f5d06061f381138226107c0d783f10f4210340ff84cd030203fa0d7c7050f821032089c11302ba06bc23080fe835f053c3674113829e10ec08984cd156e06bca04885482271094927814f0b0a0d6c19384351d521e840a0839f0bd6044a230c6ff10850ff60a78eb521ee2aca191c5eb074e041c2af429f808e053c124cf9720161bf480741d382120b2c11b81d30216041c2f884f683a7011c16682cb04ee17ac107840904920d1c0a781d303ae3f9c1918ef88493053c91e855f05aa50c2107c14f23fe0ff4aa98ab283af41947e186ef0dfa3f12037c04100dd074e73e8e7f0dde39ea04cc081051e1f7404c8081197a179c57381a382be068c0b240998132003c04081d30c66057a0e9c2650102451c040800f03a614943f385e5041d074e04082650242003a04cc26501321f44020829e8133074c04c85250c321794040820e83a709940409146813309940e985e701022eb404c865483a74c042f3860b010250ec23081d281330994980860b010217dc346885503ae0264124412d832604b2219cd6701b632a2216c08110d60634296440f9bc61bf46ef43f99a6a0384708436d86da342c81c8481207d0db61b68d09090640ea1b6c47f06d90a5e13287768133185c27280970132003c2c085d507f2524a132c265029e00742078591051d099614b814f081e00741328217051d099e60d8c5118321bbc60e4265829e00742198485094a0b341658297092e003c393840f04ca147c21686ef04ce3e8a216c4fd1c31099e1378de684cb10b413382650dfa36f2216c4a704c610b2253cde10dee3772252c00f090a1f0424bc14f003a103c1474297829e103c00e828f052e003c39e814f02bd0a5e0a78297003a0aa40078485029e007431b843289131d843754485803a053c207828a885b3e8481686f72065103e00e814f0a4a003c0af92530bda17342e385d30f321102185cf3d04ae364a123d201230e4342107d0af02c90606007815d1071053e20787f1085a0074007824702ba053c2668cb300821f0c1078729244603fa0a7c7f1001e0604216801d081a053c3f841818fe210b400e800f03021bfc1f3830a881f1fc421683e701fe003c24287f1085a0074207800e890b13340d7447981024e840c18557141d0cfe59c833e88db448c48244598312063448d44578af6153c416444982122182024cf1903e2012221ecdd71baa1bbc6ec442fa7ae10ba21bc71f16890d7e67a935919310d0e8568244841f083c21e423b84221cf2107c23b063a002a0f2c21d028d06de0db86fb0dea3bea0dbceef0dde3bc20a0c6ff03c9025604a82471d69025622b8247098a05049eb815d02b62ce4a4887130baa188430c80b521ee003c0848081072a0a040b98095041e1a120a0c45729221c4c59c80b521ee05740ad8247098a17540a0827306b2026404594d50f09022e08483430276022a0a0c457048e131459c9491016a011c144814104420d0c09984368283115ca488247098a1c4c3108619016a43dc007808102821da40db824f0909050622b9491008e0a2412384c50e26188430c8b39016a03cc87b815d02b6003c040846d06be11e4127814102e64f3c284858b090a16bc46e84a508b20cbc22444859672125c3424141849e003c040840b072a0bdc0a0447981021e24a40839486bf43dc04090ff06be0824836814126bd11b622b949103aa1e1222cced31eb236d47b886450409115e1238ab2889f1b542f84445810206dc1d342478fe2091c007842d003a053c206814f088a003a123c7f1001e10b400e814f089e091c37f830b9672103ca488713151e0c2c197846c881f0d6c4638331081e391a227c7f1029e007400784fb088b1f1c26680ff035f17b40d74437892e3b320a0d09302823b34a4844318e865244927442f9c1622c2214c09500ba18ba1fdc5c302c10d6e19b8488855717743b7429d8a1205ca127c35b01e90936019863f09a243220ffc2ab03fe099c2148d7883ff0fec44f41ab8bda13ba0c9ca2b0326093c6f1843704ca37946e18715035634fc6e684cd086210bc14e8dd30d7e1864326952f1bbe369418e8db505ae07fc6398bab1ae1064e1338263049a40d47be84450082547c0c9444584ce098c81a824d1efa1afc30c952f1fd20c7480782d701b6349a21bc6f31bc510be020842e88631b2439e842faa3e2092214c331063a396a1fdc331064e36721fbc0810ef20fb21fac7550ecd0fce30d885e861710d418543e18fc620621eeccaf192e036c6aa41d38102074a1e6c3d32a4e0c7a142c2850f360a3a1e4c33306423afa136c26d191d06fe0df8640867f13fc2ea426b867e09aa1c4cdcb1b8e1bbc6e4423f847e364a1c2c3852846008a0a4d53702910e0e30b824286ff0544347437b83ce3a021bbc5dd0ecd0d2e631825719810d061a08f0503b633221a0c1f303ba32aa19fc33f1e4a076c686433f83e61112135c26b1dc90c260c1818d135909ae74481e71939047608e830904de09ac6ad430990523b5212cc6ff0e0d017e02f9002846708cc1c4838d06ea28c2119c519147e0dec51641fb9df23a4c0f38ca883cb0fdc1a041939fd20c9c73e410da34e0afc8ff404983ca07ec648400b9382212457e819300163cd4ab180491aee09646d3404984b609bc7a8400b83262bf44e0810d0016) (ReplayFast.packedGroup 6 0xa3c790936d0f621e9c8db801d03ca4eda00ec0170039056e00b8e2b204e03346df401d803a40d20a7c0172815051623d868c8287005c147413f802e40a209ec0170fd904ee00b81df03f23c848cc902c8273005c9928017047e09741318d5e826b04242dd41338afa115a090c0170241046e132877c822b005c20c4113802e2a5207fc01702c5025600b88848117005c5734049802e057a023c049008d020609a835e80db41e435b40479e32011c3e48c98808f07cc465401780da011c0408047001e022c04a8017008e003c06d8114812b0f9c0234017812a011c0078017011710ac045811b02721c2200bc14f012a011c0078db502260c7400b4095808e053c04a8d6708560cbc6da408188860ea404a404787a2011a00bc017029e1f0c67580db1b49011e0238017029e020467d8c73065e32a413e80e119c10206023814f010209f406d81328103036c0a780e71b35011e09e8047196604ec0408047027a32cc037827d029e103c6cd4081827a09f400b814f01c20512023c13d06e6053c1e8804704fa02048da9209240204fc16883810c3203fa09fc13d07a209f40a7882501c2207209ec081027a005c0a7813f074e0d1c21983251f5e036c675413fa7ae0cf4423413da0da469c09283a6810304f4040906e827b1c7c2178478827708ec04541398a4a3c2442a4115802e01b40a78ccd04b6349a00bc017029e0454ab1803d1502366c08d8047081d045600b8115029e04ce9128db4822b04e400b814f022a04cc09d80c521be186441283ad027e0b442b08ba28277005c09c814f1a9a0cdc6b3409580da053c04a413380da053c099413980da053c09c8115075a04ce007842b05ae183208ac06d029e087410b80958c1a057200bc06d027a011c08a8289001e02540a78017043a3dbc1d283ad05a60fb41a391a7010210b433c906e802f04f408a814f098a2acc75a803b002e04ec099815b020e050ca4890f7016a1c4c2c58a8f085205cc426401781e600ec007810901020e5493d815b0bd6524487b80b50502005c389837f053a419a04ac11500da053c04a860d04aa088453e83e7028d02560a7804700da045414482211442003c04a8f6f01c6157209ec11500da053c306813d04a905760238288827b0ea428e4115807a558c08d8047029e060409e808d022a437c01e95630236011c0a7869501c20ab47d88033049a0574387418181c23f0a09ec03d2ac6046c0238a8100da053c09e415d8f261c8c1f04115aac600f408d8047150201b40a78115027b3dec7be86fd1e850456ab1803d022a046e4cb808a822b0804ab1814f01c23c3c5408fbf0cb202340ea8081008e3f0c0b08635039e1bec70e8fb90a0e4b1c2a284c708f612742258fb08227053c6a683311b6903fe0a780e11b6a039c63980c5842e36da045c06d029e064c7e1811b1b3501b604580c500da469c08a80ff04e6003c0a78112822b022ca6b806d818a0634062818301021b5c0364113aa560e9c7cb84151ff901b6062818301fe003c040806d141e062c217891280db044c062808b029e02048d3811500da2c8497583d514d90456062818b018a044c04591a701fe003c0a7895b06ea0f541d38ffc8227045404093e5018b022c07f800f010203140898b0929ae4e0a089c13d0226031407f800f077a1c7c583815d166a30042cd93d712d105762ed80ff008e003c0a7815d186606ac25c8359097a0e7459f93bb16a1057607f800f008e057445e88b904ee09cc0a7844708a22cb49a0859710262ffc3f486b10d5e1c6c9eb896903021bf4339867b1b363ae430981e8830301a4245415d8a2e14ac2918b351cca2cfa09ec0ff001e2f2208ac08b29ad044e07f800f010215ca062c0c506f204a419c80ff04ee011c139800f029e0e9c04a8248818b03fc0078113018a03fc00793d7086e2d1a089c0ff001e154c5e4408b822a03fc13b8273029e050c09e818102b605740ca84c51d6a044c1ae82370596022c154419581fe09dc0078115027a06040a78143068e0eec0ca8ba28303053c559834707d904f608a80ff001e09dc139814f07fa04f41f6830d15520a4c00c86190c4e1c4c3888aa5048a0fd4165820f108904f607f800f04ee0ff4990814f0286056c0ae90f7077604f453a80930d2504f609c80ff04e6053c16580d0822b03fc13b8273001e053c09e82cd022a0bfc0c08107074e136c04a829e830303fc0078277029e20343b38743061e2edc1d3831a822b03fc007813d04e6074c1658277012a0aa41118114827b17ac2a580ff04ee003c0a0813d080e102c0a8819502260fda09ec5eb0a96200409e80ff008e09cc0a7816183ae418c83086f31f7d05062fe85fb081504f607f800f029e04f407f8277012a152c007811506460d1c0a0840b032a0fda0a0c0ff04ee025400783230742111208ad3d70759025e04b834282270d6419f86930baa1d0c8d440ff822603fc1d483d081ff0f4408a811307a210843b987250dfe04240a782030ed61b1c6cc85770b821cd407f922309da114c4644115822610ac1eb8115029e058426280ff0bda13fc0a04161822610ac1eb814f1d69044e1e881130a4a2a842f687450032024c0c08161035e354415441af835e044c55085250bda1d14004951b029e152c20e87e704b106be0898745030242ac20f814f02121a243e780092a36))))) (q (q (q (ReplayFast.packedGroup 6 0x1459f4553800a2cea2a3c005168115060028ac68a5300144b14525800a278a291c0051605147e0028b3c8a3b00144b24519800a2d0a284c005168914160028b4a89ff00145a344fd800a2d3a27bc005166d13d60028a4089e300144b044ef800a25a2276c00512d51396002896689bb00144a644d7800a246a1d6c005075913460028b52881700142054407800a101a265c005159d13160028ac88983001456544b9800a24ea25bc00513d112a600289e6894f00144f244a5800a271a24bc00513d512260028904875700141d54405800a1012204c005081112160028b4888f300145a64457800a2c121d3c005074d112e1dd84ec888b38740668fb880fb152c03e90d088870f040af43cb8796000a220c4b102fd0dae002906e81f300143be80f386d603cc3bf80f88877461c0bf4437897a48740bf44358406342c1d780f6885f14cca37442d806e399c0c54429800a1de40af43498d66000a0bfc42f000a10a465e842d02fe060c1a4417f885a25dc0bf89f4885f0bf4214c429085b0014596871f165d10ae1e38002885306345b2800508522cac215818313e110aeaaa872116bd10a60028b2b030e25ca1a4c71f13e50cde002877d02bd097619b825c862b0ccc14541d186920c540e84421800a2aea20fc23703150d7e1af808b031510760a8817a866b0b2427d428b85160cd47284419800a33a21d2c00507491056519871f1461103e0028af7197a2522206c3bb0a290ffe2e085d302c90e56002839486af00149c1428fa13a09ca0e1c00303861bbc1474017802e0d5a1fec0171a0d068e00b81a28537005c14d4169802e05a21fbc01716a901e600b807883df005c0f7438f802e0e3a142c01705090fd600b87b880bf005c02f423d802e08f2195c01706550fce00b84ca87e3005c71a4399802e0e620bcc01702f10fbe00b8a688717005c1c54261802e098208ec0170239040600b810087db005c64d43e7802e1102082c01702090f8600b912887af005c2a343d1802e1672033c01700cd0ef600b93f8822f005c08b42e7802e0b9a143c017050d0eee00b893c8753005c3a543a1802e301a030c01700c10e7e00b880a84db005c136439d802e38b21c3c01715d90e0600b8c4281fb005c07e437f802e208a1bcc0170d150dae00b836a86eb005c79c4373802e1f4a1afc0170a510d7600b8c0286b7005c43b4347802e30aa1a1c0170b610cfe00b93e8867b005c9984331802e17d2196c017228d0c9e00b90b88647005c6b5431d802e3a1a18dc0171b790c3e00b8db885ff005c71242d7802e3fb2169c0171eb90b4600b8f9a855b005c80e42a5802e389a14fc0171f450a7600b902e8527005c6e0428f802e40da146c0171d790a2e00b8ee08513005c74d4281802e356213ec0171dad09de00b8ed484e7005c1464265802e30f212fc0172029097600b8e7484b7005c7e84259802e30c212ac0171821059600b816484a3005c8124249802e3e7a120c0171fe108fe00b8f9c8477005c6dd4217802e3192107c0171db1080e00b8d0083ff005c6fb41f9802e3fba0fbc0171b1907a600b8cd283cf005c71441e5802e34ca0f1c0171ebd078600b8f0283bf005c63f41d7802e369a0e9c01719d9073e00b8c14839b005c6e141cb802e40aa0e1c0172061003e00b81c2800b005c00783c304ca00120e1c2a50e8906be5e18f72832b1304524419393460f649ba418b802e13720c0c01700522f9412b825082c7005c929415f802e00120aec15529e905660848149802e052209dc8e9039a063a098c2c10911047e08f82bf25ad04b631d81dd21d903e600b8b0c81e7005c096408387fe0fca01ac5df01f100c63b0801d84ca1dd2001c01700623e8401a8017003a00c47d080032066020c1c382411a09020e00b8031051500d606a8e2a8063005c01a8d05002e00c47158003206600741c3815904260a3200ec017003900c600b8030806f005c1454003802e000c00ed02701c636fa001c0171b7e000c00b80e11f41000e00b80f3002e000c1098dbf007a00740af80c91c561a9cab084a90dd204c200ec017003a38ac018c0c91b7d007600b81d5003a34140188fa102760a2a018c0170006007468280310c9a43ec79081e31fe621d40244031802e0074682800303aa40b425b81e71e420aec32b916103963daa00ec0171b7e00740719026803b005c6df81d5000600f4a208051010616b461f8c4109521254816801d1f420a2c0fb81e11fe63c841aa8ac4803b005c0ea8003187e310400e814704e23d8c0468031057624ac0e193808063005c00181d5003a051c1388f6300a200f4041849d204212a4816847b1e42141477f95610f7600dc7394003802e00c400181d502c60a3a001c01700060a3a0adc2fd0185000e00b800301e7341401ac01701b636fa001c017006203cc00b801d02b600c476e9561043a0794739803506060aec15a8f211ec6000c51087a5236e40b20adc0170062056c682815d0286087400b8163851a007415a830282bb005c018815b1a0a03ce7f9801700a23b7440f832d1ce600ec079839b0519056e00b80e9204d00c600b8e2b1b7e056c01880db1a0900c600b828f11a2005c146828f1dba40b401881d503ba05747904031802e36fc01880c71a0900c600b828d051e00c4103815d856200741814031802e3b748168dbf0062) (ReplayFast.packedGroup 6 0x1a0c0bf431b895605fa18ac4a302fd0c4e24c817e861f12840bf407380e605fa185c5a502fd0c16239817e85ff11c40bf42ef82a20c9a169c5eb02c90abe2fd883684db3a148d7406187520182051c199014508c61368d1e83f707ec15781f3046105ce36a8172851f32b4147429b8a7a05fa149cdcd29f238ca146c28d18ce0334640428d81a6037c69a428b9c5e37140638d0a8513060c0be8590836f06dc0ee8f290dde3caa131c34d2859092e2698eec847b08f41858263049635fa13ecbc308fa120c662404d896205fc13e8289009a3362144c47d0906335a13ec4b104fa05fa005c00b08110a0623e8481221509f67d98cdb08fe3eb213bc4e329a50946258825102fd01c6038814884db415c240904e84af031c21e4251800a094412d825717850946136825084cb0994128426d9baa095c7b942659dda09a46ea425d8b060a5a12dcdcf18d63754258826484a742040bf42498a7605fa0ffc3c904ee0c9412d41ef8472062a0f5c3d301f20bbc84d819283d30f3407c41e788f213943e6845683cb4f941ab41e185160c5412e41d799d63e2406e8da48343062429441918236043e1db8e3e810302040d081eb021e328a097c36d088103e607c84f2825b0544024803b064d03e61ed830481df07a400140a3858a1b4204ece2319ee031c6d84099832e17b404583f280f30eec274404d9f5612047d9400b88261012002c0f9049200141f6804d0016031c03c404d800a03e41f6835f001602649a8812d05220aec16782bf03de09b40a380a3009a094c0f082d314f20e7410f832f00bd01360ea809d213e2a9c13e8289063a10fc34b804d0cb64d9c3d8878101de0ee41468643100e1c34189412d86020262002c09906e2079400282bb0601001604c837103ca0d7c187800b05020fb419181db025e0c6c2408301000a0a4414993670f621ed43f08809157e1c84096412f80160a0404c8147043e0cbc0eb40f980160e64139400b8132002c07c83ed07ee0c8c0c8835f061e10fc32881470602075410a829106360fc430084810cb218e426387b10f6a1b143f088090d222afc33f8717100d03e606d83ec80170fb41fb835f01f20264001800b025e079c187412f86020adc09782930dde0c6a097c301056a0a4409780c7175607fa0f3c301018e0ad417f412f8602031c15a81e681f31cdc04c400b81321cdc04c800307da0d7c0058347025e03e47b2400b80160a6a1fbc09903fa0a6a1f6c39907da0f5c1fb4371814e0dfa1afc35f06e20e6604c8301056a0dfa1b8c4cd04e5080e101837105490e0e021804886bf0d7c431845f0c9e0a741c186bf07d90e0e1af886308a205fc22f84e709c6193c3db8411053a02641cc8e0d07050e6635f833d09060e621afc64f06be434423184e309ce137c34d8382874b14cc10183710a660a921c1c17f067a0fb4241875321e20e620f0c1e104a60c8a18bc4e3062d0dc606980c704750dae2e585c50ba61f6a1afc31702be461c08d4317a82a012214fc4b302fd03e6183815e813303e404c824907ae062a14ec64f0d350926007886283d3092414f86fd053906a60d481e9047e037c0fb41e981d6037411d41a983d2080c0728216801709cc108800a8227034c06f81e4810b044c0248085023604540d481070add06a608982d51f2e03846da411382260fbc1d6411382260e941af8317055201240d494d6862f02140248317020e1654390836a86871dbc1b882ee862f0eb4089429585520a1c119c7830729044e08982a900920d7c0d4c6370685044e58d82a90226016c119908705a9044e154835f01262c6c14380490bbe0b52042c36f052a050c08985e70b2e012401d81a9010a0e0c2d740858b2e138c18b8084835318242d4808482270dbc14a815505fa06a4089818b055202fc43893d10b5d044e14a80490c3252442cb811287f30b1c1544113875a044a0d4c5e7052a050c2cb800703520e0e327838283530dbc0d48153000e0a542e685e70ba601244cf818b0bee0a1415482cb10e2050c34f83670ede00721c8c23906cf4cac00e433f82960cfc1b38585063e0fe214ac08b052a022c2cb85e70ca60e0e47d81a28353055402483a901160e440d48383006d06ce32c81dd036514b62ee829689e313c435984ec88b311642b4818712450c26184852c85af3c2c210424185ae07e423e824084931bcc3778248802f12c400b817e848f1b2c1234265890205fa014c029188e0ec413245af828651240c5407580ea05fa2d6c27f09d511be237817e87971ad41e545ab8b5205fa27cc4f902fd0b3e16782c30315167617e90b10185134e80281d91e4d001600284d2828300140a0446d800a11b222cc00508b1166e002885a8467001411943cd800a0f3217dc00505f514b6002852c8b2f001465e42d5800a0b520abc00502ad0c1e00283068b2b001442744f3800a13ca1cbc005072d0bbe00282ee832700140c941a5800a069226dc00509b508be002822e8b230014570458d800a1e7a2c2c0051621160e002908c8b0300147ca4577800a1dea18fc005063d15ce0028ad6829700140a54571800a237a2b7c005179115b600294f68ad700149c94569800a28f22b3c0051169051e0028146860700141814301800a0c022b1c00510d915860028b088abf0014598455d800a27822adc0051669155e0028b328aab)) (q (ReplayFast.packedGroup 6 0xf84061409981720c2c2fc846f0daa05fc8ad850106620ffc3558098816f0004022865311e2065c86f92010072027400882f7042a02e41de80b68173004c08183fa816f0bf41858023060a05fc12480c3016b0704052c405063e363a008c09d0ca60114478822500fa065c01b80b500220bf415485f700024804329804500720c2c03e819721f202dc0618239005e0a8405240b7860a092405c83588023004c0958395002218b40a880b704ad04ae024810f864e0aa40a8826e816b000490081970661027600092010ca6011401c90df032e01d419840018002012204cc05b21f2052c296830d0181000604c8653008a23c411290df00fa465c2ac83b9021e138c00983270b8e0ffc09e819703d60a4c138821105ee08540fe80b500c60a548bc955d000204c46c790c1063d00061bf82af013a000406d812a855f105c240817d03490a5621f811b08ee00840e084051b1d02d68ad90f90b3a410c05a814b0a5a0302149c5c707fe04f40098037055221c487c8293052a052c0f48a42852745e41c8859c83d704f40ea819704260804062805102ce00dc05a81eb22f255741c8833e83d7171c1ff813d032e10fca7e8387223a19b41c881eb0931043e11280450132004c1939197077215643298197048e2e6c13f86bd0a662254012805102ce14b4087426f852a030a12bd06d01a20abc14b424f84ae0362126ca5705f60bd42b742258b2e4f5c90081d3827a0cdc1e281e4825f121c2b2848a814b09c443881608143030c149402f8bba0072000c1d3025e09bc07a827f04e233dc6608c630c7a1d2434a808d049a33c41908ce3014a000401780a1191a1aec41390df21de075410a81fd19ea32c48d6833921ed0296137812f01ea318c13f8cf704e2330434a81d30e9202341268cf10ca6011431e80a50d76131c267803919e60f3467a86ef19f2089467d40a583a604bc13780f504fe33dc3a482711982318c34a808d049a33c40228653174e2e944158795014a0ec426384cf19de480401c8cf328120c2c1af824f016a162a07ac0f503a509be0e9826f05de3262137c34b03a61dfc67b826f18c50bbe1348c62844b04bc5d381d3174a0ec41da8cef19c604c42bb87610582101c2818605286904d6276817d092d04be4948cd08247165c16b40f586663262078c03b02cd002600482fd20da048c09280f1291a0e6c07a8041025b046c196400985fa04b4004906d024a16242c38579021203d4847862d0086010401d818b04e6116c11282f7026a0a7c097813d188904d6324825d0d3219745f6913b026908961818757052d04b6836812501ea030624a835c801341b409180f1234e0544096948d01820024193412d827a0bf42a183cf025a41b409191a709360bf408d8d90825b04b40c5804120da03c48d382ee825b41b4091812501e2469ca468093073604b40608041072e0ad404283a70449126e01d807f04260bdc4318116893344bc6e64471886a080c14583b111c509f62938535162904be220812f002e0ec41d7827d1e950d661ac8470846308c422044958932257a0cec19d03360d7424a849987620ebc7a74495833a066c4af835c891b14bc29a88ce86773ff41d88f5885f7366c06f8ce083af25041d781d6835f06bc00b4217842e17a424642a38cee0bea10bc5e900f108262d585a307ed036671e8e390dde38ea06bc5472296148a043c6070b5601a4043407b85ea0bb42a0402d81ae145c10480d90a5e01ec69e80e51c360c0c180821303aa08846f88e430df618ec722820504ea00b203dc20901b21be437886f500f6390470c820784420c0a03dc6f50df2145c299820901b214bc03d830301c634ba03dc1d500f6385c18a821b063a384c0c58de90d361eb203dc1d50602081c1098275044200b46f78d3900f637ea104c5170226037c06980771c020c0c18086f10dea34ec69c827f043e34a41948d3081b3077c10b86f10dea082406680d918de31b4181830104fe087c62d832918c5082637a86f1067614bc63d8c59190e3214181830104ea09fc10481d5092231d463b807b854601ea10bcc71019a32220efc217019a077a248cc5f019a31e207bc20301ee2ea41da85d506b2331a207ce0100d2123c1e089870da6103a247c5290da612e2246c59700921b2c146c04303450a2e146828a852707a42b98292835f11040978533076206ba241c3f705ff0bfc0bf42318a6608c2240c3bf078a13b223fc65109c64d12186cb390026017402c830d04c651821f8c5790b0e0fc223ec17f088208a4185920088f719740134479877e0f1427a44738bce16ac304447190e214320e8c6190c2a0742234c5bf29b5119614d84f888c716ac14d860888bf1ccc2fd853088a312f422840a38bba028a22dc3c30009115e237851288ab11bc0bf42e991c20ba2229c84100fd1146237850e855f100c15741678b8e059a1fccbe9088100d60a9803486970d2c002439785620fe21b5c5c106d506562f6819480430e5c07c401f803e00820abc2f50b3505060a08156887f11ec2a2441388f6118a1fbc47b08d10fce23d846482ff12d40bf43f1895a05fa1f6c4af02fd0f6e29b817e879b126c0bf43c9893a05fa1dcc45102fd0ede22a817e873b127c0bf4399892a05fa1b8c49102fd0db6247817e86bf12340bf432f8d0205fa192c45302fd0c8e22d817e863b) (ReplayFast.packedGroup 6 0x640608011012e0f241af83cd0056012c00c83b90bd6152c1398543004208ac05182d30bf217442e98a990a29008600c93d70032025c1dc85430bf200440258273028617ac2a5802b079a0d7c18983a706a203bc1ff838b03d208b200cc097004200641ed809c8033150c27080190b8e059200cc0210a86138404b802b0096006400880b704e60f240b285d31532046c0504021804200ac008804b0c2e02941394021812e0c942a1802b0022012c0a1830304e600641af83c90b7a16fc2e0804900b6145457580b11b1e046c01040b1802200640158097079a0d7c1e483130169016e04b83250a8617e400c802b079a0f241898011012602f402d90f90456136405840b7879204c41ed811b018602da05ac5f9029610143b081f5016e08341a8882e816300440964019803204f42a14019812e0f6c04e8151012e187419180190afe15440b940198236025c191861d0c320f240a8804b00560f341af8313002202c405a8aeb0b3e04ac00c8311065904ae308876502f502d6008809706260f241af83cd0056012c08d8323016218740a88873035902c630e86190a0e1b5405881610c220c0c05a81e11aba0cb205ac12b04560d941b080b482570d341a980b5801246c204ed29b0091012e08d804a80c7042405a833080970c5c031804b012e0d7c27182d30ba2084428a406380c600ac04b804b060609d42a583c902be17e427183cd06be0c4c00892c7014608ac07782d302aa02740a980bd092a43e43888263062103be2f583e08147016c0cc833080c7138c32780110b5d012e27185428057025c1e683c9002200ac0258063058e04d2031c02b033608dc04b83c90022012c1e680ef211208e4114812b01460c8c32782c5083a0c4c07e85e300c5028e0cd80a28257012c04b83c9025503be008804b0366025c0dd839f038609dc1e681d108f203ba0e8c0970022012c1cf81bb0056070c11b819b059a07420e1c3230b5d012e0d9802b012e0d7c15a82b703860c8c1db804b03d5070e0dd82f700560ad41598237033607420d9c02b0376025c1e6835f079200441dc81b30a86070c15a840c8387025c1e68011079206ec0e182290181070e04b83c900560b1c08d80d083670adc16482290a861b8c23c8428805700440d9802b03160b040e141d1883a0c220e1c01103a24b1c04b83c91b1d06ce00881bb044a0bdc0d981fd061106ce04b835f0022074411285430a2a06ec17b81b30182012a0d9c1b305c6025c008822503760bdc1e6864f0466070c14b84030611070e0e1874906663bf2119ca6b031a13d20d9c097044a00ac1e682b90366193c116c11b20924134377904a8367025c1af801103a208942a185150ba206ec17b804b23661162025c5d10b7e4a6c07f402b8022074401581ef09f6193c360402b837600ac00881d105ee150c2148757061100ae00881d1045a00ac10884fa805708b41d8801103a20a4404b83cd07920b0c15e85430dc60a5c7538ccd1ef63824783802b009606ca116c225021200440e882730c9e150c17b81bb012e0d7c00886c10c9e0f4c261811b03fa1a240c942258022062a108c64f268907fe1a08c9306f63a820ddc1bb009107f615a80bb03a2150a0f5c5150a8506ee0dd81d5012e0f341e4801102360eb41f541d189c609ca0e0c355075506ee021810704ee06ec0ea801103820e7c13982b10605070608381bb03aa025c1e683c900224a6c08d83eb03a20cb20ddc097079a0f240088137823607ea09ac229010904c62a5929b192904ae14b80d081cf17440a9838481834f5c22c409d8ba605442b94097812e004421f8c4509c613841cf82730336027415a82b729fa05941c185c2813b0c0c09e809c816f2f145d780c7179d02760088273016e0274008829708520ccc21940b7833600fc0388b7300a20e1ca7e409d802209cc1de811b013902961de8244812f025c32784e3007205a420940978bce165c04b809a813b066c3768283048a101430b86c681370a34024409780fa00442d190bd0086026c22e8097013a0bdc0a2409d8606087c4de86210741025e13982fd0212168c2f3859702c60ffc1c59301013a1674181809703d202941ff8109008a02dc3af8167078a0dfa05bc3891b1e549c064821d09b6387a052c40b03fd027613982f705620acc15a82391c4200bc6c7876f032619ec0358e95019231b204dc5a3217a010c01c861700fa03b408181090bce004413983bd07760e2c1c2824480fb00440a140639232018c06a80e70e92321a031c1370e92011679b81348023194c0228001007248044788225032e02e4008827f00c601f41e6836d26724d143db850d021e502203ec063002209fc0009337032e011432988f1240202e401c822521be01f49a287b7013a026c18280750a2a150c1a7409b8b86026a04ec09d285e0cc4185830500ea01640bf8165045a171c0a8853f0296046c060409d817208cc9a282dd05be06f40dd85c30a36439a04cc30500ea06f423e406380024804329804500720bf42fb801104fe4cdc18588f121be01f40cb8331048e45e403a824908fe0aa4061805b21f20b6c3af801c802302740cb80450ca623c40009201017200e418590df00fa004413882f7042a07f405b809902564fbc23780230382018c30880a48257065c2a183cf02fe0bfc01283050b8609b412740998132))) (q (q (ReplayFast.packedGroup 6 0x11c041803500320a5c71f80c91bb500d6003804700a60bdc1848019000e011c029808300720bdc01a8e21062a028433c9274806b006400380830072019402582e50022111c01a867b025e1fa4419870b0d5a0fbc036824a806b00e4187837100e60424033838306620524011845f034e4b7c01a408380a6011c00c85330a4e14d422b809a810314d429381830a3d014e00382f7070600e48458053023201fa01cc04b003200440408083221600e40678df91bda38f471d8e0303b606fa01cc019010600e43258047000e066c11c82b307fe364415582968107020402380190a6614bc293853508ae02545b54081808e012c00382f70032004404085330a4e14d422b8a5b0106023406f8d2903b634aa046cc8b18ea31dc8b181d918f9020e06680d30b2603d48b18c728103012c003827500720bdc00c8011221638044718083011a076c0528dec8073011c025800705ee0064008803904ea0204885818f1c02238c041808d95aa023c0468d36810314cc293853508ae296c28f83f5009f0f045c44039808e012c00382f70032004409d8039009e149c29a8a5a809f006402a403987060064289845729d20be42ba847707e600e430e83a2808f006428880191e3e02dc02580070032004402382e304ea013c040806d2216020c0ed8e48810737e40638d6c810306dc71c80c9087901b604a9338809f012c02382e3000e09d411b80b707060bdc00c8597009e01b4820828b1c420c52036c19b07aa064c20a808308624e92027c00705ee1082023c00705ee048c0238007016e0bdc00c8011010237b40528eed0cf212dc0558554808f001c15980b700960bdc1488019002201b40408ef11bda3a2c74f865b009e0a9c3dd878703720ce41be80471d9502960a283151199020605b804b000e0bdc00c8081028a0c5488581db119a37e2040c0110032001c17b804b016e0acc2fb818f014a19ec0f881dd0b560dc45fc8f2d1e2e0c1c04040a58096006405b800705ee0a4482a8f271c72134c7b9865b009e0a9c3dd878703720ce402340a19c7203246ea406d800e0bdc091404b800e0bdc00c82bb0572012c299845700da030405093890b2e0292050c0c1000e0aec00c804b0a66115c15881990706071405c8597079e05742ef80a08183001c15d8019009614cc22b8383017202dc1e783b911e2068a05cc00705760064025853308ae149c297864f0c960c9409f83bf0abd02de29980b1803211ca052c5350a4e147c13e83d5051501b600382bb0032012c299845705620ae40cc838305ee072433581c700da4e7405285ab04ba0eac20c833b02bd01b6058811900d902c629a85270b2e026e28f818313fd0266327827280ab233406c404b8022001c15882730c9e0ae415d838305ee00640258055034e11c4083939c80ab0064238819900aa05249ce404b800e0aec00c82b1057211c41c18011000e0ac4139864f0332015405040478b2e0eaa010c5dd0cde011a003c04b01320b6c00c80070042301417080850022089c11483ef007e0f8c47880b90135028647883fa800f02c4025809905b608dc1708c05003200440f780070182006418a81a906da008405b80110286036ca0a91bb017e016405089c30ede006400e824c81b700640d48021016e109464a84690a1a02fc87c80a18bba19f432f801d0141001e058804b01320b6c11b82e10032008406d80070cc23c4a06dc0190096026417082db046e3014060c5eb0d9605a40b2804927ae0cc405c80e700a2043a05bc575073a001c2ac8048800f104c1fb91bb000e02fa058c09900120122050c71103ad02660258099002207bc05080110316066c00c8021007e4d0c1fb81a702660c3c239819f007e00840d8802f052e059c2fd875b08d50266050803f0bd6004420f8019004207bc143818b01720b2c01180b1267200e404c808481630a1c00c8021016220fc05ac02f07d102c600c83b90a660642050c0110316006416580908097004400c80a10095029633182fe814300fc04bc18b058e0242025c1990032008400888f103160b1c02583fb00aa0242025c01100320084478841f033202140de86230bbe026a023c5dd04f50086327864b033d006600880a10286012c17b8019014a180c02383bd00420b5c432811f00861122023c0a10096025c1e683c90022011c05a8751058202c205ac2bd066902c63a883f504d60adc1d881fe81030d441d540478022025c1e483cd01021d44025804704d60acc0508272808f006405280810c060f4c023857f0afa153c2e585cd02ea03fca488342808f025c1e483cd00320044040802106be0c4c1fa804703aa17dc1d783ab04c60f72040c1d50032028401080970bee0f341af83c906260044058826703820202058c0a1009600441588272814b025c00c8313244d0286008809707920f3400c802100960bf404e8275072e04d204ec18b05ee0eb416a80f501b60b5c6d781f31aad018e05584a48097012c17e80188097018c04e80970032179c0108249053600440a1804b01860114050817d21e613c42478e4480c700642f383bd00224d34031818a8147049c2c5873300390286252855d152e1492031c09700320a6c124835f07920c0c17e80490186018ca0a409d812e006412483c905fa030c1df837e80b70f041a4404b871609ca015c63b040900862cb80198376) (ReplayFast.packedGroup 6 0x4f2c003403d8cba00f2003c005000e1894143803d843e443a003c0070ba6058a003c649000a446c1bb86bd0d0e087c0794005801a001401e856b00960194003822100f6021c18a8073053213ac1fe8649011300ec007807e810f08840a2407b863615c47104007801a001c1c040518406044c0ef4007809600f4002800706060144006811b0f0a523c2d580870c961ecc0104051800e0034299910b00d611e2003c005000e022404e4007800a012c17b803d001a0cbc08d82fd000e0144061807b0059014601e811b0b5600742b585ed001a12f421b8451232a13a43ae8759076e04242a680ac809f003488f404b800a051c110845a807b00f41e1815e807b001c29385350102057c01e804f0a3d00f60028089001a019401e8081000e14d4293853321f601441b180ab05ee54ec1398141063a0cbc2f684bd086e13a402586e7076e0e74084854d0bba02b624990f90b8502ae006830314b60b0c21b4051801a0884028831500e601fc054c03b07f900f600385330a4e14d4040800d08a2147c2218b88800f0014044803c800b00140038081801a4352003c007000a0034143803700c2295c028817880c30bd417682f30a6a03ac07286f9098215a46398de504360b3a01bc00d1f72038c6cd4007800a00347e48445001a032a002c005006e001c2f6811b00c214cc23140618b420bc4006835b1c2a1c9c0678024800b15ac01b80070b420cac01b8649000e0dac2db85ed001a1d040ca8151000a10dc2998080800b02fc02880ab0009001e00680070316000403640078bda00341dd84e90152001c01c88710121001e054800d0bda0eec2748037052e018400380910cba1b8c90b406184f217b41de8060815300342f683bb09d200dc13c8315013b14cc01e4037801a00dc03e4089801a08540a38082810b0034008827909d500f6006803d05ce07e201ec00d007a0ccc765403d801a0b9a00ac5e51e26118a009c305053d003e00a802f10810036007801903a60a6c2cb8013001a021401e86bd097e06aa042c00f0032109c1a3400d802a00345b9403d813a074c14d853905fa165c00980851c4207540078019015200f410980b3098e02b469f8e37011237ca056c0590192073201ec09d002600f405681d30b2e17b42d181a2815b074c05488d6807b00ec01e8379031502a600981d30c0a00bc0b180f1009102760e9829b0b2e004c710800f00320bdc1438373013a18140b183470092109c01780f0813b003c0e9829b0b2e004c71082f70a720bf4042809d1c3a03246cd409d81c2035469f408580a246745b9405d91fa060c26b4013802601740e9859705fa0a6c0078019068e02140a28275013a0c0a044c0891c11024e05f836702e1016620d8439078201640be84a480b302b40548524802701740e9859705fa14e414d800f0172050c0c580c1084e030c04982cb058e02fc91c9089002601641d38ebb1e2502e617b80c301720dfa060c0fd0173018c0be848081170efc1e284fc80bb065c0e98597001e00640b183470092022c0a985c3084e1af413f82a900b201744cf9197005e42a205ac07502f102ce2f6800f00320d1c1de934c816304f4061407380e6056202bc6750409003e02b800f006f050c01b85ed08c1003e02b83d7001e062a055c3c70149015e02b87e500bf00141e3816302a2029202bc0ab00ae046c1304057815609842cb80b105fa17dc05581810b4e051c30280a5078e001410e817900ae017c05184da816302ac13940af8d6a10aa055c00f015615ac05082b3056e02bc08d85ed01420a6c17e83ff274a1dbc2be87310fd6090c30b8f13023a0a8c1ba40af803a02ae0078120814b07942cb804481430c04024810507cd026e0b1815507a20ea204cc3e507b212e2047c03f011b0824304408789d6082c1f64083802216b203dc3b320fa197418c8cad00f613aa040c1390efe08f203ec07d09d501ee008827280db17b403c4063877e0f1424b4053876e1102025cbed0cba1d643b1819d0bad00e621d82fd0b2e008400c85330096029ca74841b00d200e488483a4807310ec2cb803f16e6006401082fd0096029ca74803900ca17b4029864f0895014e00a803f016a0fda01cc0390b2e106c29985ed2262021c21782071f71012e21d853305fa165c2ff802100320044029806d009620fc23383f7018600fc03182a480db00540cc801b001a066c05e8b731c0634dc6f68e3d1bf23adc64140538c9e192c2ce80d8809710ec29982fd0bee00640328021009600d62f694e9237612f42bd805d08ea02f42dd809302aa06543898743006a03e402940658bda1af40bb404b85fa00840618019087614cc15285970bfe012c01f8063881e320a025c21707ed00e6176807b05ea018a01ac5d50eb6102a010c007070600d415a80210072012c21d40539fba097c1da8f6880970044023809907ed011e00c86ca807300841c1801900721b2c1f940398162008601a80390a6614bc29a8021064a0f3c2ab80bb030627da010c039006a0e0c01083cf091a069c05980e705a500860238019000e00e429985270a6a00d415a82bf00960e0c17b801104e61af421b8a5b11b2014c0108297010207ec4ff80af0f7d014e0088371026d011e00380390a660c5401a82b5057e046c0af80e9199a0ec468840398236001c01a82b5057e006442881ca806b)) (q (ReplayFast.packedGroup 6 0x1c8c014400f831a001a006c0070306006a003c71f00490006021800102361acc003800d090a14bc01c800f201d00e600684850072003e00795550726139201cc0390236401c00c8041090a003e38e8518800f0004003811b071a0e3a003c11b000204540218007141a061c4c9810d15ea2a5c5c3800f0091001e0c180068087061429580430b321acc5ff404380860634295804701f64eac27795550a11011e40887ff0116462a021c18d096d0006023800100960054021811a8003012c023818d060e00741d3919100022712025c0470236012c0218039015d012e2cb85ff008e0e9c00e91910e4600a4284816d094d010697788fb00820c2a023c3c502bd010e02388fa8003000414440418002311201fc00101d900f6000842c8073000443140378002164201ac0010b1900c60009112805f00045f3402d80024d12015c00112f500a600085b4804b00042ad4023800213da00fc00112fd006e0008908802b000443183ca8023072ca9d8850801f046491582e8801b12a4003c001000e155a005c00116ed001e0b68484800300340e98a25000e000400680150022020c0058533001e009402680dd04b5003e005801503a60034003801107fa01042758427053201945b980290b46465a005c015027a074c006800700220ff402084eb084e173c2f2829912720da48e680850106065c03285f70036000412985ab08820fc4017800f012600b40628201003e002c16c4015807a001c0e98023007e003400d801500420adc03e842704120d12014c1d30bee003400789348047005400d800700020034011802109d6110413a8533009e013404b81ed05ea08a426b40238036003416782b70121005600d800700020034139818b084e00a42998031088200ac00a828b00a20ec4011403183a614cc2d5801b000e0bdc05b802d805a003400381d300ca17dc01a4029800e006c0c582f7005a09cc213800d03a601942fb80311c4216ac0148035853202241fe402983a638842d5802d001a001c03285f7005600fc03f8029001d00c6003818b003600040068031088200ac00a84708063003400d910b000e062c17b813d009e01ac02e402d83a61794000800d08ca14cc710804f221601ac21789248057001c00d802100220b04166818a8047238c248401b801a00c400d8533005a10dc058401b801a006c0ab83031b26008c0648e148047006c181800d0002055c0188fb7280e305c003807d0d7a109c14380b1027a00d200dc031001a001c2f680390035007e00f93ed0045006e01881d5003602c4016811b000e000400684c7036215246ed9057010609d4779802b1eed006e006800700ca17b40ea80310bf253a421b91bb232a04f42998477084e02f400d80350a66001c000800d098e06c42a48ddb20ae020c13a86751de608147bb40318062046c01b8031001a010c02582871f720bb417a8157098204f403880048097003402181cb006e001c0418303043a3bcc1949006808700dc01880010a6614d40718ddf039a1c046cd8303043a01d46da84170ace05e201bc0370062001c000800d002202141188577035d00de018800d02360cdc199842280633a1400685e5006e0ecc02a80570062010c299808d00bd010e01880570002003422083b9009500c602b8001001a014c02b8055006e179474280070a66017c0088043051e001c74285e500aa015c299805f0022000430f866900b200c4172822902ad00c6299805700aa0034018807719b101661bc8272806314cc02a800d00ae014401b800704ea165c17e847100b200c471f405f800200342e784e907f2096c2e880c701ed015e0068057007e02a202bc00d00ae179403c4057806e0ecc2f2800d0119015601b815a809700dc1d9800700220a3c000800d0412120a01bc5e5000e003425e90b109d2109c047800d0bca00dc36e8580806f00dc006803121a900de17e85971d0a001c85886bd0dce00dc18181d504ea0154299800d009610d4034809908d90156000800d0b561152025c007001a179425e84e900220004145804b0a1616ac0bf404b800200342638533207e37147b480571dc500de003800d0bca12f427480112162109c14386a10bae153c142401585860082003c0070136051c02f80150b4e02d200ac09b028e017c10980a10002003408b837504e60adc0804007813602840a38001001a14cc0038213002a0ad415b877f00a9005604d8147000e084c2998001001a133412840078a66000400682650136051c0068007050208742238533000200541738240802b026c0a3800d000e0a0410e8533001a215c13482e71d95001e2998007002a026c05082b700020034156829d027d00562998007001a005414e8116802b003477582691b9d001e006833c800b06140c484888003000400680948003001c00e8081002a00040038005003a00340328649006e087c181803d00421974372847b059e114201bc005007a00dc111831507de388201bc00d01a2295c0308036807b00340364001800a0034000806f07f9005600380050822168400a8297007a051c079403d843e08643064015800e19242f6801d1e261192003c649000e046c01e8411002900f601e8007023617b40068039807201e201ec0070236192432e8014800f17ec32485ed000a001c32e803d050e15342eb804b0432062c3aa879a8097) (q (ReplayFast.packedGroup 5 0x76001801b85ea08fa009c00d0026078a00cc003002a0084327802c8027000c0038015046a4ee4348869710a600f441a82e5237d003e0018033002a1eec3f182f5047e09fc10786470e461132006c009001e001c001800105ea16ac124800d002a00641e0878d0ce2004c1cc836f0006001c9dc884b0e7e0f0400085e722f200541de859705ea17dc00285e1029a1734024803b003609d417b939d08a601fc3df82e30ebe028c204401b800e0b4412a81cf099207da009c0010bce0ef42d58005002602fc1bf400f801e00fa008c649004d003e00180070012003400a80190d66003c00883c1029e05ba008c0010b2e001400181832045003e001801505f200042f385f70b464ea4085810901ce00c2006c00700061b3417a879d237d002600180010b2e00140c381831201001617e80018002001a001c007000a000ca6180070012000c0b5800112310026003800302d6165c0114005801a17fc001816b0b2e05f401b4003800a003400380050002125c00380010006046c00484d1001e158429785050bb217bc40787c50eae132c1ef927f0ada13b2007c0070eae14bc91084010a421b642838010800b0bf424b871f096d000e0038005003a003c00d85ff003e009401a84970e3a129c00185970912018c02581a504b21352001c5e70bee05340188063000500960038025001f00142cb84ef003a003a00dc0050b46007400d8007004b530c002401f800e05b4292401d85fa001600380010a0a001c29780010bb200740028189003e13b427e91ff036a17bc05384cb101e1fd492d401f800e000400484d0800b00140c284b727ae006a00ec01d030a149200ec5550342555439085528013009400e80090a3a1c8c2764009803a00940048037003a009400482fd09c9002600480490206042c00e80250ac6061400f84890a520494915844e8013007401284dd0052001c00e80250e9a08bc42e87ff0092040c08585630012101c3c1886100ce1ae42764029804a00742448b6f008900969eb80250052001c2cb80010a0900a6003852f030a007c9d5858f101e449c8ee8029005600d45ff849680571d340a891ff21b602ec06b4029800e165c00084ca804b001c2cb8519030a007c253855323fe02ec262811109fd007e00385d909764eea00ec01f05fa007200fc007003a007c01293cf0222062426040258e9a04a40c481e6803f0624282401d800e1d34007801d003e008e0008356803f05f4980801b892e1c74253400f82fa12da006c007000213f2005c24908e5001e0038023000e00340c6800a801b001c2cb8187003d001e0068187000d0036007801b00560bf4006401ba7ae) (ReplayFast.packedGroup 2 0x305fa0002001c11b02be0efc0014001814a001c00180010b2e002454b852f05d600140c1878d030e242c00586771db50026003852f0006001c02d80030782000c006801b0006001c004800d002208ec00c82ad002a09d404f800f002500460018019005e000400a801d05ee165c7108011002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31047 : (runProg 6 (evenMask 217) (s31047,get4 s31047 0) p31047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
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
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h29 h56 h58 h64 h70 h78 h90 h93 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u122 := (R u58 Z2946 58)
  have good : Claims4 f s31047 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,Z7750,(R u1 Z3 1)⟩,⟨Z1018,(R Z5295 u124 124),Z1018,Z1018⟩,⟨Z1617,Z6414,Z1617,Z1617⟩,⟨(R Z2456 u64 64),Z7098,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z189 u72 72),Z4120,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1136,(R Z5428 u124 124),Z1136,Z1136⟩,⟨Z1853,Z6740,Z1853,Z1853⟩,⟨Z2664,Z7398,Z2664,Z2664⟩⟩,⟨⟨(R u78 Z486 78),Z4923,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5664,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2026,Z6850,Z2026,Z2026⟩,⟨(R u56 Z2859 56),Z7491,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 Z784 16),Z5035,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1420,Z5838,Z1420,Z1420⟩,⟨(R u107 Z2235 107),(R Z6966 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3319,Z7634,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,Z7778,(R u65 Z32 65)⟩,⟨Z1034,Z5333,Z1034,Z1034⟩,⟨Z1653,(R Z6492 u64 64),Z1653,Z1653⟩,⟨(R u113 Z2512 113),Z7132,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z260 8),(R Z4502 u124 124),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1160,(R Z5485 u124 124),Z1160,Z1160⟩,⟨Z1878,Z6787,Z1878,Z1878⟩,⟨(R u113 Z2718 113),Z7418,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4946,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u58 (R u26 Z1314 26) 58),(R Z5700 u126 126),(R u58 (R u26 Z1314 26) 58),(R u58 (R u26 Z1314 26) 58)⟩,⟨(R u8 Z2056 8),Z6874,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u58 (R u26 Z2962 26) 58),Z7535,(R u58 (R u26 Z2962 26) 58),(R u58 (R u26 Z2962 26) 58)⟩⟩,⟨⟨(R u26 Z894 26),Z5196,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1447,Z5978,Z1447,Z1447⟩,⟨(R u43 Z2252 43),(R Z6986 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3465,Z7656,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,Z7804,(R u65 Z69 65)⟩,⟨Z1091,(R Z5380 u126 126),Z1091,Z1091⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6588,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),Z7163,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4582 u126 126),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1183,(R Z5530 u126 126),Z1183,Z1183⟩,⟨(R u109 Z1925 109),Z6808,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7440,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z612 u80 80),Z4972,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1371,Z5773,Z1371,Z1371⟩,⟨(R (R Z2098 u72 72) u120 120),(R Z6902 u70 70),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7574,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z970,(R Z5220 u126 126),Z970,Z970⟩,⟨(R u29 Z1523 29),(R Z6066 u70 70),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u109 Z2316 109),(R Z7006 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3540,Z7682,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R Z7845 u64 64),(R u65 Z130 65)⟩,⟨Z1108,Z5403,Z1108,Z1108⟩,⟨Z1776,(R Z6719 u70 70),Z1776,Z1776⟩,⟨(R u113 Z2604 113),Z7234,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z4682 u124 124),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1199,Z5561,Z1199,Z1199⟩,⟨Z1980,(R Z6828 u64 64),Z1980,Z1980⟩,⟨Z2832,(R Z7460 u64 64),Z2832,Z2832⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z5013,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1401,(R Z5804 u124 124),Z1401,Z1401⟩,⟨(R Z2205 u122 122),(R Z6941 u70 70),(R Z2205 u122 122),(R Z2205 u122 122)⟩,⟨Z3246,Z7600,Z3246,Z3246⟩⟩,⟨⟨Z996,Z5269,Z996,Z996⟩,⟨(R u29 Z1584 29),Z6306,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2337 45),(R Z7031 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3633,Z7708,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,Z7759,(R u65 Z20 65)⟩,⟨Z1022,(R Z5301 u126 126),Z1022,Z1022⟩,⟨(R Z1621 u93 93),Z6438,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R Z2483 u80 80),(R Z7106 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z194,Z4236,Z194,Z194⟩,⟨(R Z1144 u70 70),Z5446,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1862,Z6745,Z1862,Z1862⟩,⟨(R Z2677 u120 120),Z7403,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z500,Z4929,Z500,Z500⟩,⟨(R u29 (R u26 Z1261 26) 29),(R Z5670 u126 126),(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨Z2035,Z6856,Z2035,Z2035⟩,⟨(R (R u56 Z2865 56) u64 64),Z7502,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z5041,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u26 Z1424 26),(R Z5845 u126 126),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2240 107),(R Z6971 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3335,(R Z7642 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,Z7784,(R u1 Z37 1)⟩,⟨Z1038,(R Z5338 u126 126),Z1038,Z1038⟩,⟨Z1660,Z6518,Z1660,Z1660⟩,⟨(R u113 Z2516 113),Z7140,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4554,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1166,(R Z5492 u126 126),Z1166,Z1166⟩,⟨Z1882,(R Z6792 u64 64),Z1882,Z1882⟩,⟨(R u113 Z2726 113),Z7423,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z565,Z4951,Z565,Z565⟩,⟨(R u26 Z1318 26),Z5754,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u56 Z2061 56),(R Z6886 u70 70),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u43 Z3009 43),Z7553,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z932,Z5201,Z932,Z932⟩,⟨(R (R Z1463 u90 90) u124 124),Z6006,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2273 107),(R Z6993 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3491,(R Z7666 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R Z7811 u64 64),Z88⟩,⟨Z1096,Z5384,Z1096,Z1096⟩,⟨Z1742,(R Z6628 u64 64),Z1742,Z1742⟩,⟨(R u113 Z2549 113),Z7191,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4600,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1187,Z5545,Z1187,Z1187⟩,⟨Z1950,Z6813,Z1950,Z1950⟩,⟨(R Z2785 u126 126),Z7445,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4977 u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1388,(R Z5780 u124 124),Z1388,Z1388⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6907 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u58 Z3176 58),Z7580,(R u58 Z3176 58),(R u58 Z3176 58)⟩⟩,⟨⟨Z981,Z5227,Z981,Z981⟩,⟨(R u26 Z1532 26),Z6122,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2322 109),(R Z7012 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3575,Z7689,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4074,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1112,(R Z5409 u124 124),Z1112,Z1112⟩,⟨Z1781,(R Z6724 u70 70),Z1781,Z1781⟩,⟨(R u113 Z2614 113),Z7244,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4692,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u56 Z1208 56),(R Z5569 u124 124),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z1991 u70 70),Z6834,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2836 u120 120),(R Z7467 u64 64),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z5018 u124 124),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1408,(R Z5815 u124 124),Z1408,Z1408⟩,⟨(R u43 Z2214 43),(R Z6949 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3260,Z7606,Z3260,Z3260⟩⟩,⟨⟨Z1000,(R Z5274 u124 124),Z1000,Z1000⟩,⟨(R u29 Z1588 29),Z6330,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2360 109),Z7070,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3654,(R Z7729 u64 64),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R Z7767 u64 64),(R u65 Z24 65)⟩,⟨Z1026,Z5306,Z1026,Z1026⟩,⟨(R u16 Z1628 16),Z6457,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2495 49),Z7110,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4248 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1148,(R Z5470 u124 124),Z1148,Z1148⟩,⟨Z1867,Z6779,Z1867,Z1867⟩,⟨Z2681,Z7408,Z2681,Z2681⟩⟩,⟨⟨(R u43 Z519 43),(R Z4934 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1304 u90 90),Z5682,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2046,(R Z6862 u64 64),Z2046,Z2046⟩,⟨(R u113 Z2934 113),Z7513,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5046,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1428 26),(R Z5855 u126 126),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2244 43),(R Z6975 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3372,Z7647,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R Z7790 u64 64),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),(R Z5360 u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1669,Z6533,Z1669,Z1669⟩,⟨(R u113 Z2521 113),Z7147,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z341,Z4566,Z341,Z341⟩,⟨Z1175,(R Z5501 u126 126),Z1175,Z1175⟩,⟨Z1886,Z6796,Z1886,Z1886⟩,⟨(R u56 Z2745 56),Z7428,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z589,Z4958,Z589,Z589⟩,⟨(R u58 (R u26 Z1323 26) 58),Z5761,(R u58 (R u26 Z1323 26) 58),(R u58 (R u26 Z1323 26) 58)⟩,⟨(R u56 Z2066 56),(R Z6891 u70 70),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u107 Z3042 107),Z7558,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z957,(R Z5206 u126 126),Z957,Z957⟩,⟨(R u29 Z1468 29),(R Z6034 u70 70),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),(R Z6997 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3500,(R Z7672 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R Z7829 u64 64),(R u65 Z115 65)⟩,⟨Z1100,Z5389,Z1100,Z1100⟩,⟨Z1768,Z6678,Z1768,Z1768⟩,⟨(R u113 Z2555 113),(R Z7201 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4632,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1191,Z5550,Z1191,Z1191⟩,⟨Z1962,Z6819,Z1962,Z1962⟩,⟨(R u56 Z2796 56),Z7450,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4994,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1392,(R Z5787 u124 124),Z1392,Z1392⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6933 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3234 u64 64),Z7588,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z986,Z5234,Z986,Z986⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),Z6182,(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u109 Z2326 109),(R Z7018 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3613,Z7697,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z175,Z4088,Z175,Z175⟩,⟨Z1122,(R Z5416 u124 124),Z1122,Z1122⟩,⟨(R u107 Z1818 107),(R Z6728 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,(R Z7256 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),(R Z4704 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z5575 u126 126),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R Z1995 u70 70),Z6841,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u56 Z2843 56),Z7476,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z764,Z5023,Z764,Z764⟩,⟨Z1412,(R Z5826 u126 126),Z1412,Z1412⟩,⟨(R u107 Z2226 107),(R (R Z6958 u64 64) u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3300,Z7614,Z3300,Z3300⟩⟩,⟨⟨Z1004,Z5280,Z1004,Z1004⟩,⟨Z1603,(R Z6346 u64 64),Z1603,Z1603⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7079,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3675,Z7736,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,Z7772,(R u65 Z28 65)⟩,⟨Z1030,(R Z5324 u124 124),Z1030,Z1030⟩,⟨(R u16 Z1639 16),Z6474,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2508 113),Z7114,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4338,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1154,(R Z5479 u126 126),Z1154,Z1154⟩,⟨Z1874,Z6783,Z1874,Z1874⟩,⟨(R u113 Z2708 113),Z7413,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4940,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1309 26),(R Z5695 u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2051,Z6869,Z2051,Z2051⟩,⟨(R u58 (R u26 Z2950 26) 58),Z7526,(R u58 (R u26 Z2950 26) 58),(R u58 (R u26 Z2950 26) 58)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5054 u124 124) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1432,(R (R Z5866 u124 124) u126 126),Z1432,Z1432⟩,⟨(R u43 Z2248 43),(R Z6979 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3437,Z7652,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,Z7797,(R u1 Z45 1)⟩,⟨Z1072,Z5374,Z1072,Z1072⟩,⟨(R Z1675 u80 80),(R Z6566 u64 64),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u49 Z2525 49),Z7158,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z345,(R Z4577 u124 124),Z345,Z345⟩,⟨Z1179,Z5522,Z1179,Z1179⟩,⟨Z1890,Z6801,Z1890,Z1890⟩,⟨Z2754,(R Z7433 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z605,Z4967,Z605,Z605⟩,⟨Z1360,Z5767,Z1360,Z1360⟩,⟨Z2077,(R Z6896 u70 70),Z2077,Z2077⟩,⟨(R u58 Z3067 58),Z7569,(R u58 Z3067 58),(R u58 Z3067 58)⟩⟩,⟨⟨Z962,Z5214,Z962,Z962⟩,⟨(R u29 Z1477 29),(R Z6054 u70 70),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),(R Z7002 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3519,(R Z7677 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,Z7837,(R u65 Z125 65)⟩,⟨Z1104,(R Z5395 u126 126),Z1104,Z1104⟩,⟨Z1772,(R Z6713 u70 70),Z1772,Z1772⟩,⟨(R u49 Z2579 49),Z7223,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z363 8),Z4654,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1195,(R Z5556 u124 124),Z1195,Z1195⟩,⟨Z1969,Z6823,Z1969,Z1969⟩,⟨Z2827,Z7455,Z2827,Z2827⟩⟩,⟨⟨(R u109 Z659 109),(R Z4999 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1397,(R Z5793 u124 124),Z1397,Z1397⟩,⟨Z2196,(R Z6937 u70 70),Z2196,Z2196⟩,⟨Z3239,(R Z7596 u64 64),Z3239,Z3239⟩⟩,⟨⟨Z991,(R Z5255 u124 124),Z991,Z991⟩,⟨(R u29 Z1575 29),Z6218,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 Z2331 45),(R Z7024 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3618,Z7702,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z182,(R Z4110 u124 124),Z182,Z182⟩,⟨Z1128,Z5423,Z1128,Z1128⟩,⟨Z1833,Z6735,Z1833,Z1833⟩,⟨(R u56 Z2646 56),(R Z7282 u64 64),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z455,(R Z4728 u124 124),Z455,Z455⟩,⟨Z1229,Z5580,Z1229,Z1229⟩,⟨Z2020,Z6845,Z2020,Z2020⟩,⟨(R u56 Z2850 56),(R Z7482 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z775 u80 80),Z5029,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u26 Z1416 26),Z5831,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2230 107),(R Z6962 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7623,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z1008,(R Z5289 u124 124),Z1008,Z1008⟩,⟨Z1607,Z6378,Z1607,Z1607⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7089,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3684,Z7743,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3712,(R Z7753 u64 64),(R u1 Z8 1)⟩,⟨Z1019,(R Z5296 u126 126),Z1019,Z1019⟩,⟨Z1618,Z6422,Z1618,Z1618⟩,⟨Z2475,Z7101,Z2475,Z2475⟩⟩,⟨⟨(R Z190 u72 72),Z4214,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1139,(R Z5429 u126 126),Z1139,Z1139⟩,⟨Z1856,Z6742,Z1856,Z1856⟩,⟨Z2670,Z7399,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z492 78),Z4925,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5665,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2028,Z6851,Z2028,Z2028⟩,⟨(R (R u56 Z2861 56) u64 64),Z7492,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z5036,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1421,(R Z5840 u124 124),Z1421,Z1421⟩,⟨(R u107 Z2237 107),(R Z6967 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3320,Z7635,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R Z7781 u64 64),(R u65 Z34 65)⟩,⟨Z1035,Z5334,Z1035,Z1035⟩,⟨Z1655,Z6494,Z1655,Z1655⟩,⟨(R u113 Z2513 113),Z7133,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4504 u124 124),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1161,(R Z5486 u126 126),Z1161,Z1161⟩,⟨Z1879,Z6788,Z1879,Z1879⟩,⟨(R u113 Z2719 113),Z7419,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4947,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1315 26),Z5701,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u56 Z2057 56),Z6875,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u58 (R u26 Z2965 26) 58),(R Z7538 u64 64),(R u58 (R u26 Z2965 26) 58),(R u58 (R u26 Z2965 26) 58)⟩⟩,⟨⟨Z906,Z5198,Z906,Z906⟩,⟨Z1456,Z5982,Z1456,Z1456⟩,⟨(R u107 Z2269 107),(R Z6988 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3467,Z7657,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,Z7805,(R u65 Z70 65)⟩,⟨(R Z1093 u93 93),Z5381,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6598 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u58 (R u49 Z2530 49) 58),Z7164,(R u58 (R u49 Z2530 49) 58),(R u58 (R u49 Z2530 49) 58)⟩⟩,⟨⟨(R Z350 u72 72),(R Z4584 u126 126),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1184,Z5531,Z1184,Z1184⟩,⟨(R u109 Z1930 109),Z6809,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7441,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z613 u80 80),Z4973,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1383,Z5774,Z1383,Z1383⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z6904 u70 70),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u109 Z3143 109),(R Z7577 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z971,Z5221,Z971,Z971⟩,⟨(R u29 (R u26 Z1524 26) 29),(R Z6082 u70 70),(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨(R u109 Z2317 109),(R (R Z7008 u64 64) u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3543,(R Z7684 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z139,Z3885,(R Z7847 u64 64),Z139⟩,⟨Z1109,(R Z5405 u124 124),Z1109,Z1109⟩,⟨Z1778,(R Z6721 u70 70),Z1778,Z1778⟩,⟨(R u113 Z2605 113),(R Z7237 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R Z4684 u124 124),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1200,(R Z5563 u124 124),Z1200,Z1200⟩,⟨Z1981,Z6829,Z1981,Z1981⟩,⟨Z2833,Z7462,Z2833,Z2833⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z5014,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1403,(R Z5805 u126 126),Z1403,Z1403⟩,⟨(R Z2206 u122 122),(R Z6942 u70 70),(R Z2206 u122 122),(R Z2206 u122 122)⟩,⟨Z3252,Z7601,Z3252,Z3252⟩⟩,⟨⟨Z997,Z5270,Z997,Z997⟩,⟨(R u29 Z1585 29),Z6310,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2356 109),(R (R Z7033 u64 64) u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3635,(R Z7711 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7762 u64 64),(R u65 Z21 65)⟩,⟨Z1023,Z5302,Z1023,Z1023⟩,⟨(R Z1622 u93 93),Z6450,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R Z2484 u80 80),Z7107,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4242 u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1145 u70 70),Z5448,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1863,(R Z6747 u64 64),Z1863,Z1863⟩,⟨(R Z2678 u124 124),Z7405,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 Z503 78),Z4930,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1296,Z5671,Z1296,Z1296⟩,⟨Z2041,Z6857,Z2041,Z2041⟩,⟨(R (R u56 Z2866 56) u64 64),Z7506,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u16 Z796 16),Z5042,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u26 Z1425 26),Z5846,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2241 107),(R Z6972 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3337,Z7643,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R Z7786 u64 64),(R u1 Z38 1)⟩,⟨Z1039,Z5339,Z1039,Z1039⟩,⟨Z1662,Z6522,Z1662,Z1662⟩,⟨(R u113 Z2517 113),Z7141,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z309 8),Z4556,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1167,(R Z5496 u124 124),Z1167,Z1167⟩,⟨Z1883,Z6793,Z1883,Z1883⟩,⟨Z2731,Z7424,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z576 16),Z4952,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u58 (R u26 Z1320 26) 58),Z5756,(R u58 (R u26 Z1320 26) 58),(R u58 (R u26 Z1320 26) 58)⟩,⟨(R u56 Z2063 56),(R Z6887 u70 70),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u43 Z3018 43),Z7554,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z933 u90 90),Z5202,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1464 u124 124),Z6008,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2275 107),(R Z6994 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3495,Z7667,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R Z7814 u64 64),(R u1 Z89 1)⟩,⟨Z1097,Z5385,Z1097,Z1097⟩,⟨Z1754,Z6658,Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z7192,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4612 u124 124),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1188,Z5546,Z1188,Z1188⟩,⟨Z1955,Z6814,Z1955,Z1955⟩,⟨(R (R Z2786 u120 120) u126 126),Z7447,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z617 u80 80),Z4978,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1389,(R Z5781 u126 126),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6913 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3182 u64 64),Z7583,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z983,Z5230,Z983,Z983⟩,⟨Z1534,Z6130,Z1534,Z1534⟩,⟨(R u109 Z2323 109),(R Z7013 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3578,Z7693,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4076,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1113,(R Z5410 u126 126),Z1113,Z1113⟩,⟨Z1782,(R Z6725 u70 70),Z1782,Z1782⟩,⟨(R u113 Z2616 113),(R Z7247 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4698 u124 124),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u56 Z1210 56),(R Z5570 u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z1992 u70 70),(R Z6838 u64 64),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2837 u120 120),Z7468,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z724,(R Z5019 u126 126),Z724,Z724⟩,⟨Z1409,Z5818,Z1409,Z1409⟩,⟨(R u43 Z2222 43),(R Z6950 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3261,Z7608,Z3261,Z3261⟩⟩,⟨⟨Z1001,(R Z5275 u126 126),Z1001,Z1001⟩,⟨Z1590,Z6334,Z1590,Z1590⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7073,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3656,Z7733,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,Z7769,(R u65 Z25 65)⟩,⟨Z1027,(R (R Z5310 u124 124) u126 126),Z1027,Z1027⟩,⟨(R u16 Z1631 16),Z6458,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2505 49),Z7111,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4250,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1149,(R Z5471 u126 126),Z1149,Z1149⟩,⟨Z1869,Z6780,Z1869,Z1869⟩,⟨(R u49 Z2682 49),(R Z7410 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4935 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5685 u126 126),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2047,Z6863,Z2047,Z2047⟩,⟨(R u113 Z2937 113),Z7517,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5048 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u26 Z1429 26),(R (R Z5860 u124 124) u126 126),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u43 Z2245 43),(R Z6976 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3375,Z7648,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,Z7791,(R u1 Z42 1)⟩,⟨Z1046,(R Z5361 u126 126),Z1046,Z1046⟩,⟨(R Z1672 u80 80),Z6538,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2522,(R Z7151 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z342,Z4568,Z342,Z342⟩,⟨Z1176,(R (R Z5506 u124 124) u126 126),Z1176,Z1176⟩,⟨Z1887,Z6797,Z1887,Z1887⟩,⟨(R u56 Z2748 56),Z7429,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z593,(R Z4963 u124 124),Z593,Z593⟩,⟨(R u58 (R u26 Z1325 26) 58),Z5763,(R u58 (R u26 Z1325 26) 58),(R u58 (R u26 Z1325 26) 58)⟩,⟨(R u56 (R u8 Z2068 8) 56),(R Z6892 u70 70),(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R u107 Z3044 107),(R Z7560 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z958,Z5207,Z958,Z958⟩,⟨(R u29 Z1469 29),(R Z6042 u70 70),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2306 45),(R Z6998 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3501,Z7673,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,Z7833,(R u65 Z116 65)⟩,⟨Z1101,Z5391,Z1101,Z1101⟩,⟨Z1769,(R Z6686 u64 64),Z1769,Z1769⟩,⟨(R u113 Z2558 113),Z7215,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4640 u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1192,Z5551,Z1192,Z1192⟩,⟨Z1964,Z6820,Z1964,Z1964⟩,⟨(R u56 Z2797 56),(R Z7452 u64 64),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4995,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1393,(R Z5788 u126 126),Z1393,Z1393⟩,⟨Z2155,(R Z6934 u70 70),Z2155,Z2155⟩,⟨(R Z3235 u64 64),Z7590,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z988,Z5248,Z988,Z988⟩,⟨Z1572,Z6186,Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R (R Z7021 u64 64) u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3614,Z7698,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z176,Z4096,Z176,Z176⟩,⟨Z1123,(R Z5417 u126 126),Z1123,Z1123⟩,⟨(R u107 Z1819 107),(R (R Z6730 u64 64) u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2634 56),Z7261,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4706,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5576,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z1996,Z6842,Z1996,Z1996⟩,⟨(R u56 Z2844 56),(R Z7478 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z772 u80 80),Z5024,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1413,Z5827,Z1413,Z1413⟩,⟨(R u107 Z2227 107),(R Z6959 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),Z7618,(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z1005,(R Z5282 u124 124),Z1005,Z1005⟩,⟨Z1604,(R Z6348 u64 64),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7081 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3677,Z7737,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,(R Z7775 u64 64),(R u65 Z29 65)⟩,⟨Z1031,(R Z5325 u126 126),Z1031,Z1031⟩,⟨(R u16 Z1642 16),Z6478,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2509 113),Z7115,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z244 u70 70),Z4384,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1155,Z5480,Z1155,Z1155⟩,⟨Z1875,Z6784,Z1875,Z1875⟩,⟨(R u113 Z2712 113),Z7414,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4942,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1310 26),(R Z5696 u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u56 Z2052 56),Z6870,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u58 (R u26 Z2953 26) 58),Z7527,(R u58 (R u26 Z2953 26) 58),(R u58 (R u26 Z2953 26) 58)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5055 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1433,(R Z5867 u124 124),Z1433,Z1433⟩,⟨(R u43 Z2249 43),(R (R Z6981 u64 64) u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3460,Z7653,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,Z7798,(R u65 Z63 65)⟩,⟨Z1084,Z5376,Z1084,Z1084⟩,⟨(R Z1676 u80 80),(R Z6568 u64 64),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2526 49),Z7159,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z346,(R Z4578 u124 124),Z346,Z346⟩,⟨Z1180,Z5526,Z1180,Z1180⟩,⟨(R u45 Z1892 45),Z6802,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2759,Z7434,Z2759,Z2759⟩⟩,⟨⟨Z606,Z4969,Z606,Z606⟩,⟨Z1361,Z5768,Z1361,Z1361⟩,⟨Z2080,(R Z6897 u70 70),Z2080,Z2080⟩,⟨(R Z3077 u64 64),Z7571,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z967,Z5215,Z967,Z967⟩,⟨(R u29 Z1489 29),(R Z6058 u70 70),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u109 Z2313 109),(R Z7003 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3521,Z7678,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R Z7839 u64 64),(R u65 Z126 65)⟩,⟨Z1105,Z5398,Z1105,Z1105⟩,⟨Z1773,(R Z6716 u70 70),Z1773,Z1773⟩,⟨(R u49 Z2588 49),Z7227,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z4664 u124 124),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1196,(R Z5557 u126 126),Z1196,Z1196⟩,⟨Z1970,Z6824,Z1970,Z1970⟩,⟨Z2828,Z7456,Z2828,Z2828⟩⟩,⟨⟨(R u78 Z703 78),(R Z5000 u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1398,(R Z5794 u126 126),Z1398,Z1398⟩,⟨(R Z2202 u122 122),(R Z6938 u70 70),(R Z2202 u122 122),(R Z2202 u122 122)⟩,⟨Z3241,Z7597,Z3241,Z3241⟩⟩,⟨⟨Z992,(R Z5256 u126 126),Z992,Z992⟩,⟨(R u29 Z1576 29),Z6298,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 Z2332 45),(R (R Z7026 u64 64) u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3619,(R Z7704 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z183,(R Z4112 u124 124),Z183,Z183⟩,⟨Z1130,Z5424,Z1130,Z1130⟩,⟨Z1837,Z6736,Z1837,Z1837⟩,⟨(R u56 Z2647 56),(R Z7286 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z459,(R Z4732 u126 126),Z459,Z459⟩,⟨Z1232,(R (R Z5584 u124 124) u126 126),Z1232,Z1232⟩,⟨Z2021,(R Z6847 u64 64),Z2021,Z2021⟩,⟨(R u56 Z2852 56),Z7483,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z776,Z5031,Z776,Z776⟩,⟨(R u26 Z1417 26),(R (R Z5835 u124 124) u126 126),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2232 107),(R Z6963 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7626 u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨Z1009,(R Z5290 u126 126),Z1009,Z1009⟩,⟨Z1608,Z6402,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7090,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3686,Z7744,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,Z7754,(R u1 Z18 1)⟩,⟨Z1020,Z5298,Z1020,Z1020⟩,⟨(R Z1619 u93 93),Z6430,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨Z2478,Z7102,Z2478,Z2478⟩⟩,⟨⟨(R Z192 u72 72),Z4216,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1142 u70 70),Z5430,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1858,Z6743,Z1858,Z1858⟩,⟨(R (R Z2675 u120 120) u124 124),Z7401,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z496 78),Z4927,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5667,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2029,Z6852,Z2029,Z2029⟩,⟨(R (R u56 Z2862 56) u64 64),Z7496,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z5039 u124 124),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1422,(R Z5841 u126 126),Z1422,Z1422⟩,⟨(R u107 Z2238 107),(R Z6968 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3321,Z7637,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z7782,Z35⟩,⟨Z1036,Z5335,Z1036,Z1036⟩,⟨Z1656,Z6506,Z1656,Z1656⟩,⟨(R u113 Z2514 113),Z7138,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4506 u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1163,Z5487,Z1163,Z1163⟩,⟨Z1880,Z6789,Z1880,Z1880⟩,⟨(R u113 Z2720 113),Z7420,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4949 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u58 (R u26 Z1316 26) 58),(R (R Z5705 u124 124) u126 126),(R u58 (R u26 Z1316 26) 58),(R u58 (R u26 Z1316 26) 58)⟩,⟨(R u8 Z2058 8),(R Z6877 u64 64),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2999,Z7541,Z2999,Z2999⟩⟩,⟨⟨(R Z930 u90 90),Z5199,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5990,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2270 107),(R (R Z6991 u64 64) u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3488,(R Z7659 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R Z7807 u64 64),(R u65 Z71 65)⟩,⟨(R Z1094 u93 93),Z5382,(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6600 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u58 (R u49 Z2531 49) 58),Z7167,(R u58 (R u49 Z2531 49) 58),(R u58 (R u49 Z2531 49) 58)⟩⟩,⟨⟨(R Z351 u72 72),Z4586,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1185,Z5543,Z1185,Z1185⟩,⟨(R u109 Z1931 109),Z6811,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2783 u120 120),(R Z7443 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z614 u80 80),Z4974,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1385,(R Z5776 u124 124),Z1385,Z1385⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z6905 u70 70),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u109 Z3145 109),Z7578,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z979,Z5223,Z979,Z979⟩,⟨(R u29 (R u26 Z1526 26) 29),(R (R Z6098 u64 64) u70 70),(R u29 (R u26 Z1526 26) 29),(R u29 (R u26 Z1526 26) 29)⟩,⟨(R u109 Z2320 109),(R Z7010 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3572,(R Z7686 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3886,(R Z7850 u64 64),Z141⟩,⟨Z1110,(R Z5406 u126 126),Z1110,Z1110⟩,⟨Z1779,(R Z6722 u70 70),Z1779,Z1779⟩,⟨(R u113 Z2612 113),Z7238,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4686 u126 126),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1201,(R Z5564 u126 126),Z1201,Z1201⟩,⟨Z1983,Z6830,Z1983,Z1983⟩,⟨(R Z2834 u120 120),Z7463,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z5015,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1404,(R Z5808 u124 124),Z1404,Z1404⟩,⟨(R u43 Z2212 43),(R Z6943 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3255,Z7602,Z3255,Z3255⟩⟩,⟨⟨Z998,Z5271,Z998,Z998⟩,⟨(R u29 Z1586 29),Z6314,(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨(R u109 Z2357 109),(R (R Z7035 u64 64) u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3641,(R Z7722 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z7763,(R u65 Z22 65)⟩,⟨Z1024,(R Z5304 u124 124),Z1024,Z1024⟩,⟨(R Z1624 u93 93),Z6454,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R Z2485 u80 80),Z7108,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4244 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1146 u70 70),(R Z5451 u124 124),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1864,Z6754,Z1864,Z1864⟩,⟨(R (R Z2679 u120 120) u124 124),Z7406,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z509 u90 90),Z4931,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5674,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2043,Z6858,Z2043,Z2043⟩,⟨Z2893,Z7507,Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z5044 u124 124),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u26 Z1426 26),(R (R Z5850 u124 124) u126 126),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2242,(R Z6973 u70 70),Z2242,Z2242⟩,⟨Z3357,Z7644,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,Z7787,(R u1 Z39 1)⟩,⟨Z1040,Z5353,Z1040,Z1040⟩,⟨Z1664,(R Z6530 u64 64),Z1664,Z1664⟩,⟨(R u113 Z2518 113),(R Z7144 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z310 8),Z4558,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1172,(R Z5497 u126 126),Z1172,Z1172⟩,⟨Z1884,Z6794,Z1884,Z1884⟩,⟨Z2734,Z7425,Z2734,Z2734⟩⟩,⟨⟨Z579,Z4954,Z579,Z579⟩,⟨(R u26 Z1321 26),(R Z5758 u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u8 Z2064 8),(R Z6888 u70 70),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u107 Z3037 107),(R Z7556 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z934 u90 90),Z5203,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1465 u90 90) u124 124),Z6010,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2277 107),(R Z6995 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3496,Z7668,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R Z7816 u64 64),(R u1 Z91 1)⟩,⟨Z1098,(R Z5387 u124 124),Z1098,Z1098⟩,⟨Z1755,(R Z6672 u64 64),Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z7193,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4616 u126 126),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1189,(R Z5548 u124 124),Z1189,Z1189⟩,⟨Z1956,(R Z6817 u64 64),Z1956,Z1956⟩,⟨Z2787,Z7448,Z2787,Z2787⟩⟩,⟨⟨Z618,Z4992,Z618,Z618⟩,⟨Z1390,Z5782,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6916 u64 64) u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3211,Z7584,Z3211,Z3211⟩⟩,⟨⟨Z984,(R Z5232 u124 124),Z984,Z984⟩,⟨(R u26 Z1537 26),Z6132,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2324 109),(R (R Z7015 u64 64) u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3591,Z7694,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z161,Z4082,Z161,Z161⟩,⟨Z1114,Z5411,Z1114,Z1114⟩,⟨(R u43 Z1789 43),(R Z6726 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),Z7248,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z4700 u124 124),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5572,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R Z1993 u70 70),Z6839,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2838 u120 120),Z7474,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u16 Z732 16),Z5021,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1410,(R Z5821 u126 126),Z1410,Z1410⟩,⟨(R u43 Z2223 43),(R Z6953 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3262,(R Z7611 u64 64),Z3262,Z3262⟩⟩,⟨⟨Z1002,Z5276,Z1002,Z1002⟩,⟨Z1591,Z6336,Z1591,Z1591⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7076,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3671,Z7734,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,Z7770,(R u65 Z26 65)⟩,⟨Z1028,(R Z5311 u124 124),Z1028,Z1028⟩,⟨(R u16 Z1633 16),Z6459,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2506 113),Z7112,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4252,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1150,Z5475,Z1150,Z1150⟩,⟨Z1870,Z6781,Z1870,Z1870⟩,⟨(R u49 Z2688 49),Z7411,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z531 43),Z4936,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1306 u93 93),Z5688,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2048,Z6864,Z2048,Z2048⟩,⟨(R Z2942 u122 122),Z7522,(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5049 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1430,(R Z5861 u124 124),Z1430,Z1430⟩,⟨(R u43 Z2246 43),(R Z6977 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3378,Z7649,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R Z7793 u64 64),(R u1 Z43 1)⟩,⟨Z1065,Z5362,Z1065,Z1065⟩,⟨Z1673,Z6554,Z1673,Z1673⟩,⟨(R u49 Z2523 49),Z7152,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z343,Z4570,Z343,Z343⟩,⟨Z1177,(R Z5507 u124 124),Z1177,Z1177⟩,⟨Z1888,Z6798,Z1888,Z1888⟩,⟨(R u56 Z2749 56),Z7430,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z594,(R Z4964 u126 126),Z594,Z594⟩,⟨(R u58 (R u26 Z1326 26) 58),(R Z5765 u124 124),(R u58 (R u26 Z1326 26) 58),(R u58 (R u26 Z1326 26) 58)⟩,⟨(R u56 (R u8 Z2069 8) 56),(R Z6893 u70 70),(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨(R u107 Z3045 107),Z7567,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z959,Z5208,Z959,Z959⟩,⟨(R u29 Z1471 29),(R Z6044 u70 70),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2307 45),(R (R Z7000 u64 64) u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3506,Z7674,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,Z7834,(R u65 Z117 65)⟩,⟨Z1102,Z5392,Z1102,Z1102⟩,⟨Z1770,Z6690,Z1770,Z1770⟩,⟨(R Z2574 u122 122),Z7216,(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R Z4642 u126 126),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1193,Z5552,Z1193,Z1193⟩,⟨Z1966,Z6821,Z1966,Z1966⟩,⟨Z2807,Z7453,Z2807,Z2807⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4996,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1394,Z5789,Z1394,Z1394⟩,⟨(R u58 Z2175 58),(R Z6935 u70 70),(R u58 Z2175 58),(R u58 Z2175 58)⟩,⟨(R Z3236 u64 64),Z7592,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z989,Z5252,Z989,Z989⟩,⟨(R u29 Z1573 29),Z6194,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2328 109),(R Z7022 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3615,Z7700,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z177,Z4100,Z177,Z177⟩,⟨Z1125,Z5419,Z1125,Z1125⟩,⟨(R u107 Z1827 107),Z6733,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2640 56),(R Z7264 u64 64),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4722 u124 124) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R Z5578 u124 124),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2017,Z6843,Z2017,Z2017⟩,⟨(R u56 Z2846 56),Z7479,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z773 u80 80),(R Z5026 u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u26 Z1414 26),(R Z5829 u124 124),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2228 107),(R Z6960 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),Z7619,(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z1006,(R Z5283 u126 126),Z1006,Z1006⟩,⟨Z1605,Z6350,Z1605,Z1605⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7083,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3680,Z7738,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3767,Z7776,(R u65 Z30 65)⟩,⟨Z1032,Z5328,Z1032,Z1032⟩,⟨(R Z1647 u64 64),Z6482,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2510 113),(R Z7117 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z250 8),Z4476,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1156,Z5481,Z1156,Z1156⟩,⟨Z1876,Z6785,Z1876,Z1876⟩,⟨(R u113 Z2713 113),Z7415,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4943,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u58 (R u26 Z1311 26) 58),Z5697,(R u58 (R u26 Z1311 26) 58),(R u58 (R u26 Z1311 26) 58)⟩,⟨(R u8 Z2053 8),Z6871,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u58 Z2958 58),(R Z7530 u64 64),(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5056 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1444,(R Z5868 u126 126),Z1444,Z1444⟩,⟨(R u43 Z2250 43),(R Z6982 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3462,Z7654,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,Z7799,(R u65 Z64 65)⟩,⟨(R Z1089 u93 93),Z5377,(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨(R Z1677 u80 80),Z6578,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u58 (R u49 Z2527 49) 58),Z7160,(R u58 (R u49 Z2527 49) 58),(R u58 (R u49 Z2527 49) 58)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4579 u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1181,Z5527,Z1181,Z1181⟩,⟨(R u109 Z1918 109),Z6803,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2770,Z7435,Z2770,Z2770⟩⟩,⟨⟨Z607,Z4970,Z607,Z607⟩,⟨Z1362,Z5769,Z1362,Z1362⟩,⟨Z2086,(R Z6898 u70 70),Z2086,Z2086⟩,⟨(R u45 Z3108 45),Z7572,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z968,Z5216,Z968,Z968⟩,⟨Z1519,(R Z6062 u70 70),Z1519,Z1519⟩,⟨(R u109 Z2314 109),(R Z7004 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3524,Z7679,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R Z7841 u64 64),(R u65 Z127 65)⟩,⟨Z1106,(R Z5400 u124 124),Z1106,Z1106⟩,⟨Z1774,(R Z6717 u70 70),Z1774,Z1774⟩,⟨(R u113 Z2602 113),Z7228,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4668 u126 126),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1197,Z5558,Z1197,Z1197⟩,⟨Z1972,Z6825,Z1972,Z1972⟩,⟨Z2830,Z7457,Z2830,Z2830⟩⟩,⟨⟨(R u78 Z716 78),Z5001,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1399,Z5797,Z1399,Z1399⟩,⟨Z2203,(R Z6939 u70 70),Z2203,Z2203⟩,⟨Z3242,Z7598,Z3242,Z3242⟩⟩,⟨⟨Z993,Z5257,Z993,Z993⟩,⟨Z1581,Z6302,Z1581,Z1581⟩,⟨(R u45 Z2334 45),(R Z7027 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3620,Z7706,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z187,(R Z4114 u126 126),Z187,Z187⟩,⟨Z1132,Z5425,Z1132,Z1132⟩,⟨Z1849,Z6738,Z1849,Z1849⟩,⟨Z2648,(R Z7289 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u26 Z469 26),Z4921,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1238,(R Z5585 u124 124),Z1238,Z1238⟩,⟨Z2023,Z6848,Z2023,Z2023⟩,⟨(R u56 Z2853 56),(R Z7485 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z5033 u124 124),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1418,(R Z5836 u124 124),Z1418,Z1418⟩,⟨(R u107 Z2233 107),(R Z6964 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7629 u64 64),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z1016,Z5291,Z1016,Z1016⟩,⟨Z1615,Z6406,Z1615,Z1615⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7095,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3688,(R Z7747 u64 64),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R Z7758 u64 64),(R u65 Z19 65)⟩,⟨Z1021,(R Z5300 u124 124),Z1021,Z1021⟩,⟨(R Z1620 u93 93),Z6434,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨Z2482,Z7104,Z2482,Z2482⟩⟩,⟨⟨(R Z193 u72 72),Z4220,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1143,Z5445,Z1143,Z1143⟩,⟨Z1860,Z6744,Z1860,Z1860⟩,⟨(R (R Z2676 u120 120) u124 124),Z7402,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z498 78),Z4928,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u29 (R u26 Z1255 26) 29),(R Z5669 u124 124),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2032,(R Z6855 u64 64),Z2032,Z2032⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7500 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z5040 u126 126),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1423,(R Z5844 u124 124),Z1423,Z1423⟩,⟨(R u107 Z2239 107),(R (R Z6970 u64 64) u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3322,Z7639,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,Z7783,(R u1 Z36 1)⟩,⟨Z1037,(R Z5337 u124 124),Z1037,Z1037⟩,⟨Z1658,Z6514,Z1658,Z1658⟩,⟨(R u113 Z2515 113),Z7139,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,(R Z4508 u126 126),Z300,Z300⟩,⟨Z1164,(R Z5491 u124 124),Z1164,Z1164⟩,⟨Z1881,Z6790,Z1881,Z1881⟩,⟨(R u113 Z2725 113),(R Z7422 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4950 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u58 (R u26 Z1317 26) 58),(R Z5707 u126 126),(R u58 (R u26 Z1317 26) 58),(R u58 (R u26 Z1317 26) 58)⟩,⟨(R u56 (R u8 Z2059 8) 56),(R Z6880 u64 64),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u43 Z3005 43),Z7552,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z931 u90 90),Z5200,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5992,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2272 107),(R Z6992 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3489,Z7663,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3866,Z7808,(R Z87 u70 70)⟩,⟨Z1095,Z5383,Z1095,Z1095⟩,⟨Z1731,Z6606,Z1731,Z1731⟩,⟨(R u49 Z2532 49),Z7190,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z354 8),Z4588,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1186,Z5544,Z1186,Z1186⟩,⟨Z1943,Z6812,Z1943,Z1943⟩,⟨(R (R Z2784 u120 120) u126 126),Z7444,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z615,(R Z4976 u124 124),Z615,Z615⟩,⟨Z1387,(R Z5777 u126 126),Z1387,Z1387⟩,⟨(R (R Z2101 u72 72) u120 120),(R Z6906 u70 70),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R (R Z3153 u93 93) u126 126),Z7579,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z980,Z5225,Z980,Z980⟩,⟨(R u29 Z1528 29),(R (R Z6100 u64 64) u70 70),(R u29 Z1528 29),(R u29 Z1528 29)⟩,⟨(R u109 Z2321 109),(R Z7011 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3574,Z7688,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4054,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1111,Z5407,Z1111,Z1111⟩,⟨Z1780,(R Z6723 u70 70),Z1780,Z1780⟩,⟨(R u113 Z2613 113),Z7239,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z4688 u126 126),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u8 Z1204 8),Z5567,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1986,Z6833,Z1986,Z1986⟩,⟨(R Z2835 u120 120),Z7464,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z5016,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1407,(R (R Z5814 u124 124) u126 126),Z1407,Z1407⟩,⟨(R u43 Z2213 43),(R (R Z6945 u64 64) u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3258,(R Z7604 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z999,Z5272,Z999,Z999⟩,⟨(R u29 Z1587 29),Z6318,(R u29 Z1587 29),(R u29 Z1587 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7041,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3653,(R Z7726 u64 64),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R Z7765 u64 64),(R u65 Z23 65)⟩,⟨Z1025,(R Z5305 u126 126),Z1025,Z1025⟩,⟨Z1625,Z6456,Z1625,Z1625⟩,⟨(R u49 Z2491 49),Z7109,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4246 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1147 u70 70),(R Z5452 u126 126),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1866,Z6758,Z1866,Z1866⟩,⟨(R (R Z2680 u120 120) u124 124),Z7407,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z512,Z4932,Z512,Z512⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5677 u124 124),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2044,Z6859,Z2044,Z2044⟩,⟨(R u58 (R u49 Z2902 49) 58),(R Z7511 u64 64),(R u58 (R u49 Z2902 49) 58),(R u58 (R u49 Z2902 49) 58)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5045 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1427 26),(R Z5854 u124 124),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2243 43),(R Z6974 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3359,Z7646,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,Z7788,(R u1 Z40 1)⟩,⟨Z1041,Z5358,Z1041,Z1041⟩,⟨Z1666,(R Z6532 u64 64),Z1666,Z1666⟩,⟨(R u113 Z2519 113),Z7146,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z340,Z4562,Z340,Z340⟩,⟨Z1173,(R Z5500 u124 124),Z1173,Z1173⟩,⟨Z1885,Z6795,Z1885,Z1885⟩,⟨(R u56 Z2736 56),Z7426,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u16 Z582 16),Z4957,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u58 (R u26 Z1322 26) 58),(R Z5759 u126 126),(R u58 (R u26 Z1322 26) 58),(R u58 (R u26 Z1322 26) 58)⟩,⟨(R u56 (R u8 Z2065 8) 56),(R Z6889 u70 70),(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨(R u107 Z3041 107),Z7557,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z941,(R Z5205 u124 124),Z941,Z941⟩,⟨(R u29 Z1467 29),(R Z6026 u64 64),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R Z2294 u124 124),(R Z6996 u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3498,Z7669,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R Z7822 u64 64),(R u1 Z100 1)⟩,⟨Z1099,(R Z5388 u126 126),Z1099,Z1099⟩,⟨Z1756,Z6674,Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z7198,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4630,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1190,(R Z5549 u126 126),Z1190,Z1190⟩,⟨Z1959,Z6818,Z1959,Z1959⟩,⟨(R u56 Z2795 56),Z7449,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4993,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1391,(R (R Z5786 u124 124) u126 126),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6932 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3232 u64 64),(R Z7587 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z985,(R Z5233 u126 126),Z985,Z985⟩,⟨(R u78 Z1559 78),(R Z6166 u64 64),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2325 109),(R Z7016 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3596,(R Z7696 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z165,Z4084,Z165,Z165⟩,⟨Z1115,(R (R Z5415 u124 124) u126 126),Z1115,Z1115⟩,⟨(R u107 Z1815 107),(R Z6727 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,Z7253,Z2626,Z2626⟩⟩,⟨⟨Z406,(R Z4702 u126 126),Z406,Z406⟩,⟨(R u56 Z1214 56),(R Z5574 u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z1994 u70 70),Z6840,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u56 Z2841 56),Z7475,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z750,Z5022,Z750,Z750⟩,⟨Z1411,(R Z5825 u124 124),Z1411,Z1411⟩,⟨(R u43 Z2225 43),(R Z6955 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3263,Z7612,Z3263,Z3263⟩⟩,⟨⟨Z1003,Z5279,Z1003,Z1003⟩,⟨Z1592,Z6338,Z1592,Z1592⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7077,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3672,Z7735,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,Z7771,(R u65 Z27 65)⟩,⟨Z1029,(R Z5312 u126 126),Z1029,Z1029⟩,⟨(R u16 Z1637 16),Z6472,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2507 113),Z7113,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4276,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1153,(R Z5478 u124 124),Z1153,Z1153⟩,⟨Z1873,Z6782,Z1873,Z1873⟩,⟨(R u49 Z2694 49),Z7412,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z542 107),Z4938,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1308 26),Z5693,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2049,(R Z6868 u64 64),Z2049,Z2049⟩,⟨(R u58 Z2949 58),Z7525,(R u58 Z2949 58),(R u58 Z2949 58)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5050,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1431,(R Z5862 u126 126),Z1431,Z1431⟩,⟨(R u43 Z2247 43),(R Z6978 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3380,(R Z7651 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R Z7795 u64 64),(R u1 Z44 1)⟩,⟨Z1071,Z5373,Z1071,Z1071⟩,⟨(R Z1674 u80 80),Z6556,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u58 (R u49 Z2524 49) 58),(R Z7157 u64 64),(R u58 (R u49 Z2524 49) 58),(R u58 (R u49 Z2524 49) 58)⟩⟩,⟨⟨Z344,Z4572,Z344,Z344⟩,⟨Z1178,(R Z5508 u126 126),Z1178,Z1178⟩,⟨Z1889,Z6800,Z1889,Z1889⟩,⟨(R u56 Z2750 56),Z7431,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z599,Z4965,Z599,Z599⟩,⟨(R u58 (R u26 Z1327 26) 58),(R Z5766 u126 126),(R u58 (R u26 Z1327 26) 58),(R u58 (R u26 Z1327 26) 58)⟩,⟨Z2076,(R Z6895 u70 70),Z2076,Z2076⟩,⟨(R Z3047 u124 124),Z7568,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z960,Z5213,Z960,Z960⟩,⟨(R u29 Z1472 29),(R Z6050 u70 70),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2309 45),(R Z7001 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3517,Z7675,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R Z7836 u64 64),(R u65 Z118 65)⟩,⟨Z1103,(R Z5394 u124 124),Z1103,Z1103⟩,⟨Z1771,(R Z6698 u64 64),Z1771,Z1771⟩,⟨(R u49 Z2576 49),Z7217,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4652,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1194,Z5553,Z1194,Z1194⟩,⟨Z1967,Z6822,Z1967,Z1967⟩,⟨Z2813,Z7454,Z2813,Z2813⟩⟩,⟨⟨(R u109 Z657 109),Z4997,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1395,Z5791,Z1395,Z1395⟩,⟨Z2177,(R Z6936 u70 70),Z2177,Z2177⟩,⟨Z3238,Z7593,Z3238,Z3238⟩⟩,⟨⟨Z990,Z5253,Z990,Z990⟩,⟨(R u29 Z1574 29),Z6206,(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨(R u45 Z2330 45),(R Z7023 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3616,Z7701,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z181,Z4104,Z181,Z181⟩,⟨Z1126,Z5422,Z1126,Z1126⟩,⟨(R u107 Z1828 107),Z6734,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2645 56),(R Z7271 u64 64),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4724 u124 124) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1228,(R Z5579 u126 126),Z1228,Z1228⟩,⟨Z2018,Z6844,Z2018,Z2018⟩,⟨(R u56 Z2847 56),Z7480,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z774 u80 80),(R Z5027 u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u26 Z1415 26),(R Z5830 u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2229 107),(R Z6961 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7622 u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z1007,Z5287,Z1007,Z1007⟩,⟨Z1606,Z6354,Z1606,Z1606⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7086,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3683,(R Z7740 u64 64),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3793,Z7777,(R u65 Z31 65)⟩,⟨Z1033,Z5330,Z1033,Z1033⟩,⟨Z1652,(R Z6490 u64 64),Z1652,Z1652⟩,⟨(R u113 Z2511 113),Z7129,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z251 8),Z4492,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1159,Z5483,Z1159,Z1159⟩,⟨Z1877,Z6786,Z1877,Z1877⟩,⟨(R u113 Z2714 113),Z7417,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4945,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1312 26),(R Z5699 u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u56 Z2055 56),(R Z6873 u64 64),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u58 (R u26 Z2959 26) 58),Z7534,(R u58 (R u26 Z2959 26) 58),(R u58 (R u26 Z2959 26) 58)⟩⟩,⟨⟨Z883,Z5194,Z883,Z883⟩,⟨Z1445,(R (R Z5872 u124 124) u126 126),Z1445,Z1445⟩,⟨(R u43 Z2251 43),(R Z6983 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3464,Z7655,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,Z7803,(R u65 Z65 65)⟩,⟨(R Z1090 u93 93),(R Z5379 u124 124),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6586,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7162 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4580 u124 124),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1182,(R Z5529 u124 124),Z1182,Z1182⟩,⟨(R u109 Z1924 109),(R Z6805 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2779,Z7436,Z2779,Z2779⟩⟩,⟨⟨Z611,Z4971,Z611,Z611⟩,⟨Z1365,(R Z5771 u124 124),Z1365,Z1365⟩,⟨(R Z2096 u120 120),(R (R Z6900 u64 64) u70 70),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7573,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z969,(R Z5219 u124 124),Z969,Z969⟩,⟨(R u29 (R u26 Z1520 26) 29),(R Z6064 u70 70),(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨(R u109 Z2315 109),(R Z7005 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3525,(R Z7681 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,Z7843,(R u65 Z128 65)⟩,⟨Z1107,(R Z5401 u126 126),Z1107,Z1107⟩,⟨Z1775,(R Z6718 u70 70),Z1775,Z1775⟩,⟨(R u113 Z2603 113),Z7233,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4676,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1198,Z5560,Z1198,Z1198⟩,⟨Z1975,Z6826,Z1975,Z1975⟩,⟨Z2831,Z7458,Z2831,Z2831⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z5012,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1400,Z5802,Z1400,Z1400⟩,⟨(R Z2204 u122 122),(R Z6940 u70 70),(R Z2204 u122 122),(R Z2204 u122 122)⟩,⟨Z3244,Z7599,Z3244,Z3244⟩⟩,⟨⟨Z995,Z5268,Z995,Z995⟩,⟨(R u29 Z1583 29),Z6304,(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨(R u45 Z2335 45),(R (R Z7030 u64 64) u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3632,Z7707,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4116 u126 126),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1134,Z5426,Z1134,Z1134⟩,⟨Z1850,Z6739,Z1850,Z1850⟩,⟨Z2652,(R Z7291 u64 64),Z2652,Z2652⟩⟩,⟨⟨(R u26 Z475 26),Z4922,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5586 u126 126),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2025,Z6849,Z2025,Z2025⟩,⟨(R u56 Z2856 56),(R Z7487 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u16 Z783 16),(R Z5034 u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1419,(R Z5837 u126 126),Z1419,Z1419⟩,⟨(R u107 Z2234 107),(R Z6965 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3318,Z7633,Z3318,Z3318⟩⟩,⟨⟨Z1017,Z5293,Z1017,Z1017⟩,⟨Z1616,Z6410,Z1616,Z1616⟩,⟨Z2435,Z7097,Z2435,Z2435⟩,⟨Z3708,Z7749,Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31047 ok31047)
