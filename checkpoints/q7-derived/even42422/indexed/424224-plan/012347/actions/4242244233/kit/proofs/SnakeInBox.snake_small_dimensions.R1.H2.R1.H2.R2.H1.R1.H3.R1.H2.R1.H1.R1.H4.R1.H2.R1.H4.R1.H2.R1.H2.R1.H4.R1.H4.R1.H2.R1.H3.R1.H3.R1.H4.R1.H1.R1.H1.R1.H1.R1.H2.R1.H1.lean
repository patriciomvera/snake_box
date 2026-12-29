import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s35410 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 213279) (lf 16793889448004) (lf 3589)) (node (lf 25442841) (lf 34131213336) (lf 25442841) (lf 25442841)) (node (lf 8471211567) (lf 15349712975884) (lf 8471211567) (lf 8471211567)) (node (lf 27576901) (lf 6626775386841100) (lf 27576901) (lf 27576901))) (node (node (lf 4758336132710927364) (lf 213321) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 16103487915146) (lf 34124382236) (lf 16103487915146) (lf 16103487915146)) (node (lf 14870436743304) (lf 15348109172774) (lf 14870436743304) (lf 14870436743304)) (node (lf 12814822275061804) (lf 6697145205284884) (lf 12814822275061804) (lf 12814822275061804))) (node (node (lf 21378702987) (lf 212349) (lf 21378702987) (lf 21378702987)) (node (lf 6589010449) (lf 32257400876) (lf 6589010449) (lf 6589010449)) (node (lf 15192072777) (lf 29980401726) (lf 15192072777) (lf 15192072777)) (node (lf 13097123361892404) (lf 15964957614116) (lf 13097123361892404) (lf 13097123361892404))) (node (node (lf 4974933053049678340) (lf 20438855696) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 64318117) (lf 17345794844730) (lf 64318117) (lf 64318117)) (node (lf 113363) (lf 6626774849970184) (lf 113363) (lf 113363)) (node (lf 17626207205564) (lf 9023989657692202) (lf 17626207205564) (lf 17626207205564)))) (node (node (node (lf 83595) (lf 220457) (lf 83595) (lf 83595)) (node (lf 5262036981152760836) (lf 32241635356) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 34141465758) (lf 15348102881294) (lf 34141465758) (lf 34141465758)) (node (lf 29151847) (lf 8175849842965516) (lf 29151847) (lf 29151847))) (node (node (lf 13764334260868) (lf 214357) (lf 13764334260868) (lf 13764334260868)) (node (lf 8200149517) (lf 41448478) (lf 8200149517) (lf 8200149517)) (node (lf 10354461197) (lf 14523476500522) (lf 10354461197) (lf 10354461197)) (node (lf 34288293583) (lf 8175850916707348) (lf 34288293583) (lf 34288293583))) (node (node (lf 6581132813) (lf 42807320) (lf 6581132813) (lf 6581132813)) (node (lf 32258742416) (lf 55617582) (lf 32258742416) (lf 32258742416)) (node (lf 6128983214008076308) (lf 16386429344872) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 33353271) (lf 6908253855309862) (lf 33353271) (lf 33353271))) (node (node (lf 40185491) (lf 17474107494416) (lf 40185491) (lf 40185491)) (node (lf 64843443) (lf 54050894) (lf 64843443) (lf 64843443)) (node (lf 25475669) (lf 6909211901459464) (lf 25475669) (lf 25475669)) (node (lf 9024755801373886) (lf 8175854674803760) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 37032581) (lf 199987) (lf 37032581) (lf 37032581)) (node (lf 5298136284355380230) (lf 14180391872540) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 30791801541) (lf 14522128550932) (lf 30791801541) (lf 30791801541)) (node (lf 15194165801) (lf 9018488341415950) (lf 15194165801) (lf 15194165801))) (node (node (lf 10342375949) (lf 197987) (lf 10342375949) (lf 10342375949)) (node (lf 6626779844921484) (lf 47212584) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 10892383759) (lf 15349722413104) (lf 10892383759) (lf 10892383759)) (node (lf 33874537) (lf 6626366291203108) (lf 33874537) (lf 33874537))) (node (node (lf 10884489737) (lf 45172268) (lf 10884489737) (lf 10884489737)) (node (lf 16654588274338) (lf 47215668) (lf 16654588274338) (lf 16654588274338)) (node (lf 114393) (lf 6624438387743752) (lf 114393) (lf 114393)) (node (lf 64344793) (lf 6909215927991334) (lf 64344793) (lf 64344793))) (node (node (lf 56963733) (lf 13763247902736) (lf 56963733) (lf 56963733)) (node (lf 8202774043) (lf 16520084242508) (lf 8202774043) (lf 8202774043)) (node (lf 114383) (lf 6624438924614668) (lf 114383) (lf 114383)) (node (lf 203659) (lf 8175717504284722) (lf 203659) (lf 203659)))) (node (node (node (lf 39654023) (lf 219451) (lf 39654023) (lf 39654023)) (node (lf 6587435529) (lf 62971932) (lf 6587435529) (lf 6587435529)) (node (lf 14114132549) (lf 14523474927652) (lf 14114132549) (lf 14114132549)) (node (lf 54827) (lf 6907426805663764) (lf 54827) (lf 54827))) (node (node (lf 11839114384516) (lf 203119) (lf 11839114384516) (lf 11839114384516)) (node (lf 8468059687) (lf 14183076237352) (lf 8468059687) (lf 8468059687)) (node (lf 10892384841) (lf 16795918985266) (lf 10892384841) (lf 10892384841)) (node (lf 17624595026096) (lf 8175028430464036) (lf 17624595026096) (lf 17624595026096))) (node (node (lf 47000211) (lf 53577292) (lf 47000211) (lf 47000211)) (node (lf 10844766129644580) (lf 26891292726) (lf 10844766129644580) (lf 10844766129644580)) (node (lf 23374361) (lf 8385168833792008) (lf 23374361) (lf 23374361)) (node (lf 66975475) (lf 12117465915434) (lf 66975475) (lf 66975475))) (node (node (lf 81439) (lf 20426280984) (lf 81439) (lf 81439)) (node (lf 16793237021) (lf 15349980363784) (lf 16793237021) (lf 16793237021)) (node (lf 124645) (lf 8385169370662924) (lf 124645) (lf 124645)) (node (lf 208141) (lf 8598481070491708) (lf 208141) (lf 208141))))) (node (node (node (node (lf 9739) (lf 198949) (lf 17624163474512) (lf 9739)) (node (lf 18979) (lf 7473126079240216) (lf 18979) (lf 18979)) (node (lf 17062196783) (lf 28356681740) (lf 17062196783) (lf 17062196783)) (node (lf 51749) (lf 8597100238495756) (lf 51749) (lf 51749))) (node (node (lf 4758337233298133508) (lf 211277) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 8200149547) (lf 21221625886) (lf 8200149547) (lf 8200149547)) (node (lf 15971962423432) (lf 15349719791654) (lf 15971962423432) (lf 15971962423432)) (node (lf 15195754031) (lf 8385995078131732) (lf 15195754031) (lf 15195754031))) (node (node (lf 27824824975) (lf 210303) (lf 27824824975) (lf 27824824975)) (node (lf 15179471401) (lf 7473128763594796) (lf 15179471401) (lf 15179471401)) (node (lf 6056784125626454032) (lf 16795922131006) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 34021435061) (lf 8600951750447140) (lf 34021435061) (lf 34021435061))) (node (node (lf 24333593221) (lf 19337852944) (lf 24333593221) (lf 24333593221)) (node (lf 32932981397) (lf 28506630216) (lf 32932981397) (lf 32932981397)) (node (lf 114387) (lf 9019312169836552) (lf 114387) (lf 114387)) (node (lf 6886012574028577854) (lf 12255710176304) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 6836920372497540) (lf 204075) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 5263726381305709572) (lf 45111324) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 102083) (lf 14525348215822) (lf 102083) (lf 102083)) (node (lf 64869095) (lf 9020687096252428) (lf 64869095) (lf 64869095))) (node (node (lf 19667467) (lf 212315) (lf 19667467) (lf 19667467)) (node (lf 16013861) (lf 27690310686) (lf 16013861) (lf 16013861)) (node (lf 21273101) (lf 15349720840234) (lf 21273101) (lf 21273101)) (node (lf 16524813913294) (lf 8600949602963476) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 10876100105) (lf 51138588) (lf 10876100105) (lf 10876100105)) (node (lf 15450532403) (lf 66649134) (lf 15450532403) (lf 15450532403)) (node (lf 7755433910044820) (lf 17624188387438) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 126695) (lf 6626916315456550) (lf 126695) (lf 126695))) (node (node (lf 41758355) (lf 7260369503938576) (lf 41758355) (lf 41758355)) (node (lf 64843431) (lf 55623764) (lf 64843431) (lf 64843431)) (node (lf 24422989) (lf 9020274242518024) (lf 24422989) (lf 24422989)) (node (lf 17347443297) (lf 8176266991667248) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 39131781) (lf 212277) (lf 39131781) (lf 39131781)) (node (lf 5299825684776764422) (lf 24442858524) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8036632260609156) (lf 12939147638804) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 12674084653010984) (lf 6626775655276558) (lf 12674084653010984) (lf 12674084653010984))) (node (node (lf 4830534739116168196) (lf 201065) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 12942525941900) (lf 24452820008) (lf 12942525941900) (lf 12942525941900)) (node (lf 6020121941324106766) (lf 29976731696) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 33874481) (lf 8385584908751908) (lf 33874481) (lf 33874481))) (node (node (lf 23794622089) (lf 99886) (lf 23794622089) (lf 23794622089)) (node (lf 92725) (lf 27696077876) (lf 92725) (lf 92725)) (node (lf 108231) (lf 8383657005292552) (lf 108231) (lf 108231)) (node (lf 131817) (lf 9020278269049894) (lf 131817) (lf 131817))) (node (node (lf 8141339) (lf 14175564766224) (lf 8141339) (lf 8141339)) (node (lf 8471209515) (lf 14518635730952) (lf 8471209515) (lf 8471209515)) (node (lf 6345578553394901072) (lf 6202638773266444) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 209815) (lf 6909217538604082) (lf 209815) (lf 209815)))) (node (node (node (lf 43851399) (lf 205117) (lf 43851399) (lf 43851399)) (node (lf 10421727417093128) (lf 14183076237340) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 14116229641) (lf 15349719267364) (lf 14116229641) (lf 14116229641)) (node (lf 62772939) (lf 6203876797598740) (lf 62772939) (lf 62772939))) (node (node (lf 14041895736452) (lf 215409) (lf 14041895736452) (lf 14041895736452)) (node (lf 14914706987) (lf 27405621288) (lf 14914706987) (lf 14914706987)) (node (lf 13040393801) (lf 14526165583932) (lf 13040393801) (lf 13040393801)) (node (lf 64349875) (lf 6909078220601380) (lf 64349875) (lf 64349875))) (node (node (lf 76309) (lf 49187) (lf 76309) (lf 76309)) (node (lf 49638067) (lf 47759414) (lf 49638067) (lf 49638067)) (node (lf 56994505) (lf 6626087655197704) (lf 56994505) (lf 56994505)) (node (lf 33880637) (lf 6697972791801898) (lf 33880637) (lf 33880637))) (node (node (lf 25677344399) (lf 7189452077160472) (lf 25677344399) (lf 25677344399)) (node (lf 16793229853) (lf 15971274248200) (lf 16793229853) (lf 16793229853)) (node (lf 124647) (lf 6696456936770572) (lf 124647) (lf 124647)) (node (lf 202005) (lf 17617452572732) (lf 202005) (lf 202005))))) (node (node (node (node (lf 75397) (lf 207141) (lf 75397) (lf 75397)) (node (lf 84643) (lf 41434140) (lf 84643) (lf 84643)) (node (lf 17062194719) (lf 17620542750732) (lf 17062194719) (lf 17062194719)) (node (lf 64344805) (lf 6697968765270028) (lf 64344805) (lf 64344805))) (node (node (lf 20573393541) (lf 215375) (lf 20573393541) (lf 20573393541)) (node (lf 6051088909) (lf 12528165346334) (lf 6051088909) (lf 6051088909)) (node (lf 54368971) (lf 28363497510) (lf 54368971) (lf 54368971)) (node (lf 17074789935) (lf 6697282644239380) (lf 17074789935) (lf 17074789935))) (node (node (lf 7258857692533894) (lf 217471) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 5480321169996402704) (lf 24442858542) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 108227) (lf 15971289976900) (lf 108227) (lf 108227)) (node (lf 64342741) (lf 6204154091426854) (lf 64342741) (lf 64342741))) (node (node (lf 12389946041476) (lf 16512031143952) (lf 12389946041476) (lf 12389946041476)) (node (lf 8470160935) (lf 34143796296) (lf 8470160935) (lf 8470160935)) (node (lf 108235) (lf 9019449608791048) (lf 108235) (lf 108235)) (node (lf 34560931567) (lf 6697973597108272) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 9703941) (lf 216367) (lf 9703941) (lf 9703941)) (node (lf 30783392389) (lf 23580) (lf 30783392389) (lf 30783392389)) (node (lf 5840188786643076100) (lf 15971275821070) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62770887) (lf 8389842295115788) (lf 62770887) (lf 62770887))) (node (node (lf 44898955) (lf 207763) (lf 44898955) (lf 44898955)) (node (lf 25413638827) (lf 33864349726) (lf 25413638827) (lf 25413638827)) (node (lf 29715958413) (lf 28364546090) (lf 29715958413) (lf 29715958413)) (node (lf 123505) (lf 6274247689784356) (lf 123505) (lf 123505))) (node (node (lf 4463113) (lf 99868) (lf 4463113) (lf 4463113)) (node (lf 5516420955310679586) (lf 16520084232238) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 45639) (lf 5779876012365832) (lf 45639) (lf 45639)) (node (lf 66973415) (lf 9019453635322918) (lf 66973415) (lf 66973415))) (node (node (lf 48049799) (lf 27418204176) (lf 48049799) (lf 48049799)) (node (lf 48065177) (lf 62972000) (lf 48065177) (lf 48065177)) (node (lf 32815645) (lf 16785836384264) (lf 32815645) (lf 32815645)) (node (lf 34560932593) (lf 16791205093424) (lf 34560932593) (lf 34560932593)))) (node (node (node (lf 51718789) (lf 210231) (lf 51718789) (lf 51718789)) (node (lf 15829951136902) (lf 27400369180) (lf 15829951136902) (lf 15829951136902)) (node (lf 54366919) (lf 14526155098132) (lf 54366919) (lf 54366919)) (node (lf 61198025) (lf 8175712672446478) (lf 61198025) (lf 61198025))) (node (node (lf 4830535840239196676) (lf 199021) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 6589011471) (lf 53516328) (lf 6589011471) (lf 6589011471)) (node (lf 32132404935) (lf 17622162800688) (lf 32132404935) (lf 32132404935)) (node (lf 34557255401) (lf 6697147352768548) (lf 34557255401) (lf 34557255401))) (node (node (lf 12114126772360) (lf 47737891) (lf 12114126772360) (lf 12114126772360)) (node (lf 7126927893) (lf 33870116916) (lf 7126927893) (lf 7126927893)) (node (lf 126687) (lf 5851894024521736) (lf 126687) (lf 126687)) (node (lf 128635) (lf 16789862916134) (lf 128635) (lf 128635))) (node (node (lf 41760395) (lf 20411594776) (lf 41760395) (lf 41760395)) (node (lf 5660817894048293914) (lf 15346490689544) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 51779) (lf 9017388561344524) (lf 51779) (lf 51779)) (node (lf 201993) (lf 9020279879662642) (lf 201993) (lf 201993)))) (node (node (node (lf 6977933276680327) (lf 222127) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14376787499) (lf 17344721098780) (lf 14376787499) (lf 14376787499)) (node (lf 5912387943877872648) (lf 28362973220) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 17211874710698) (lf 11427318352916) (lf 17211874710698) (lf 17211874710698))) (node (node (lf 6316368399) (lf 199029) (lf 6316368399) (lf 6316368399)) (node (lf 14910508559) (lf 7190004517333036) (lf 14910508559) (lf 14910508559)) (node (lf 13040393745) (lf 16383604743228) (lf 13040393745) (lf 13040393745)) (node (lf 125557) (lf 8597928093448228) (lf 125557) (lf 125557))) (node (node (lf 11416121877) (lf 66143868) (lf 11416121877) (lf 11416121877)) (node (lf 25414690469) (lf 52465722) (lf 25414690469) (lf 25414690469)) (node (lf 56988313) (lf 9018624975064072) (lf 56988313) (lf 56988313)) (node (lf 34560404157) (lf 8386822664648746) (lf 34560404157) (lf 34560404157))) (node (node (lf 15281266961550) (lf 39875608) (lf 15281266961550) (lf 15281266961550)) (node (lf 11126790996121628) (lf 17620541702152) (lf 11126790996121628) (lf 11126790996121628)) (node (lf 120515) (lf 9018625511934988) (lf 120515) (lf 120515)) (node (lf 214297) (lf 9023579756747836) (lf 214297) (lf 214297))))) (node (node (node (node (lf 75399) (lf 202023) (lf 75399) (lf 75399)) (node (lf 84517) (lf 15224860) (lf 84517) (lf 84517)) (node (lf 66682550) (lf 14522126978062) (lf 66682550) (lf 66682550)) (node (lf 64342693) (lf 8386818638116876) (lf 64342693) (lf 64342693))) (node (node (lf 10464723799172) (lf 203089) (lf 10464723799172) (lf 10464723799172)) (node (lf 11818509) (lf 17475986545694) (lf 11818509) (lf 11818509)) (node (lf 54367883) (lf 16385209588774) (lf 54367883) (lf 54367883)) (node (lf 32409245391) (lf 12939146852372) (lf 32409245391) (lf 32409245391))) (node (node (lf 14177456166022) (lf 21915258896) (lf 14177456166022) (lf 14177456166022)) (node (lf 46487696) (lf 33855403054) (lf 46487696) (lf 46487696)) (node (lf 15725791765) (lf 31193878608) (lf 15725791765) (lf 15725791765)) (node (lf 34021427893) (lf 11704612181030) (lf 34021427893) (lf 34021427893))) (node (node (lf 14592727393412) (lf 37769232) (lf 14592727393412) (lf 14592727393412)) (node (lf 10915272581729302) (lf 32265789516) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 104091) (lf 8175711867140104) (lf 104091) (lf 104091)) (node (lf 34290392767) (lf 8386823469955120) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 18094597) (lf 203057) (lf 18094597) (lf 18094597)) (node (lf 15692243223684) (lf 32241638428) (lf 15692243223684) (lf 15692243223684)) (node (lf 30789702341) (lf 16797520160782) (lf 30789702341) (lf 30789702341)) (node (lf 8671741968485542) (lf 9023985631160332) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 53302923) (lf 217441) (lf 53302923) (lf 53302923)) (node (lf 25413638821) (lf 14041878648872) (lf 25413638821) (lf 25413638821)) (node (lf 29581743244) (lf 16795916888106) (lf 29581743244) (lf 29581743244)) (node (lf 29679153) (lf 8174203796737060) (lf 29679153) (lf 29679153))) (node (node (lf 21242381) (lf 17587240) (lf 21242381) (lf 21242381)) (node (lf 32662973107) (lf 32241664046) (lf 32662973107) (lf 32662973107)) (node (lf 61011) (lf 9639001331720) (lf 61011) (lf 61011)) (node (lf 131831) (lf 8175715893671974) (lf 131831) (lf 131831))) (node (node (lf 20574972553) (lf 32250060816) (lf 20574972553) (lf 20574972553)) (node (lf 47802520) (lf 34154282096) (lf 47802520) (lf 47802520)) (node (lf 49759) (lf 9023572777425928) (lf 49759) (lf 49759)) (node (lf 197891) (lf 9023165829271600) (lf 197891) (lf 197891)))) (node (node (node (lf 3936775) (lf 220471) (lf 3936775) (lf 3936775)) (node (lf 14103629349) (lf 53516316) (lf 14103629349) (lf 14103629349)) (node (lf 54365831) (lf 16795911120916) (lf 54365831) (lf 54365831)) (node (lf 63296201) (lf 15962004824078) (lf 63296201) (lf 63296201))) (node (node (lf 23257750149) (lf 207213) (lf 23257750149) (lf 23257750149)) (node (lf 14911036967) (lf 62971944) (lf 14911036967) (lf 14911036967)) (node (lf 15283559959694) (lf 15349991373874) (lf 15283559959694) (lf 15283559959694)) (node (lf 34423037160) (lf 9019315927932964) (lf 34423037160) (lf 34423037160))) (node (node (lf 75283) (lf 99898) (lf 75283) (lf 75283)) (node (lf 15719492133) (lf 17341499883572) (lf 15719492133) (lf 15719492133)) (node (lf 126615) (lf 6625950216243208) (lf 126615) (lf 126615)) (node (lf 32298555) (lf 9023576803957798) (lf 32298555) (lf 32298555))) (node (node (lf 16005653) (lf 10878088920088) (lf 16005653) (lf 16005653)) (node (lf 8202775069) (lf 15348101308424) (lf 8202775069) (lf 8202775069)) (node (lf 58947) (lf 6625950753114124) (lf 58947) (lf 58947)) (node (lf 199949) (lf 8175856285416508) (lf 199949) (lf 199949)))) (node (node (node (lf 9804456457) (lf 204101) (lf 9804456457) (lf 9804456457)) (node (lf 5372024290913567754) (lf 17482429013020) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31329718981) (lf 16795915315236) (lf 31329718981) (lf 31329718981)) (node (lf 32825901) (lf 6626364143719444) (lf 32825901) (lf 32825901))) (node (node (lf 10615528967) (lf 203659) (lf 10615528967) (lf 10615528967)) (node (lf 90673) (lf 27425544236) (lf 90673) (lf 90673)) (node (lf 10891858449) (lf 17620555333692) (lf 10891858449) (lf 10891858449)) (node (lf 16807930421) (lf 8598065532402724) (lf 16807930421) (lf 16807930421))) (node (node (lf 11422415381) (lf 66684542) (lf 11422415381) (lf 11422415381)) (node (lf 49638053) (lf 49210) (lf 49638053) (lf 49638053)) (node (lf 38427) (lf 6907837511914504) (lf 38427) (lf 38427)) (node (lf 17626208790716) (lf 8176266186360874) (lf 17626208790716) (lf 17626208790716))) (node (node (lf 25443869) (lf 28494047256) (lf 25443869) (lf 25443869)) (node (lf 66157228) (lf 14522126453772) (lf 66157228) (lf 66157228)) (node (lf 8530729332999330) (lf 11701122520076) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 212253) (lf 15968447275070) (lf 212253) (lf 212253)))))) (node (node (node (node (node (lf 5637) (lf 217375) (lf 17618526314564) (lf 5637)) (node (lf 25442833) (lf 7472851201331224) (lf 25442833) (lf 25442833)) (node (lf 8471211551) (lf 14525347691532) (lf 8471211551) (lf 8471211551)) (node (lf 27576869) (lf 6908250365648908) (lf 27576869) (lf 27576869))) (node (node (lf 4758337232222555140) (lf 214345) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 31451858058) (lf 17349552955420) (lf 31451858058) (lf 31451858058)) (node (lf 15969948371080) (lf 14523743888422) (lf 15969948371080) (lf 15969948371080)) (node (lf 12815646908782636) (lf 6908251439390740) (lf 12815646908782636) (lf 12815646908782636))) (node (node (lf 27821153931) (lf 213919) (lf 27821153931) (lf 27821153931)) (node (lf 15179472425) (lf 33868019756) (lf 15179472425) (lf 15179472425)) (node (lf 13040390673) (lf 15971288404030) (lf 13040390673) (lf 13040390673)) (node (lf 66448115) (lf 16377276047396) (lf 66448115) (lf 66448115))) (node (node (lf 24333593235) (lf 10464712994832) (lf 24333593235) (lf 24333593235)) (node (lf 64318101) (lf 33855422522) (lf 64318101) (lf 64318101)) (node (lf 113355) (lf 6908249828777992) (lf 113355) (lf 113355)) (node (lf 130687) (lf 6626917657633840) (lf 130687) (lf 130687)))) (node (node (node (lf 99979) (lf 197931) (lf 99979) (lf 99979)) (node (lf 5263726381306497570) (lf 33855393820) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 35395) (lf 14523737596942) (lf 35395) (lf 35395)) (node (lf 27577895) (lf 13487828928524) (lf 27577895) (lf 27577895))) (node (node (lf 71179) (lf 218453) (lf 71179) (lf 71179)) (node (lf 16015917) (lf 17475986551838) (lf 16015917) (lf 16015917)) (node (lf 20223501) (lf 15348110221354) (lf 20223501) (lf 20223501)) (node (lf 34288291535) (lf 8598063384919060) (lf 34288291535) (lf 34288291535))) (node (node (lf 10876100109) (lf 39880216) (lf 10876100109) (lf 10876100109)) (node (lf 91699) (lf 49198) (lf 91699) (lf 91699)) (node (lf 29718055573) (lf 16798746208360) (lf 29718055573) (lf 29718055573)) (node (lf 31247927) (lf 12116929044518) (lf 31247927) (lf 31247927))) (node (node (lf 41759383) (lf 23123220496) (lf 41759383) (lf 41759383)) (node (lf 50163367) (lf 32266313806) (lf 50163367) (lf 50163367)) (node (lf 25475661) (lf 13074975194120) (lf 25475661) (lf 25475661)) (node (lf 8989227831901374) (lf 8598067143015472) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 39129733) (lf 202035) (lf 39129733) (lf 39129733)) (node (lf 5299825684777029154) (lf 24184383516) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8036632798268098) (lf 14522665423892) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 12674084653025352) (lf 6626088460504078) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 10346570253) (lf 202083) (lf 10346570253) (lf 10346570253)) (node (lf 12942929384612) (lf 13768073439272) (lf 12942929384612) (lf 12942929384612)) (node (lf 14919441935) (lf 15349990849584) (lf 14919441935) (lf 14919441935)) (node (lf 29676113) (lf 6696735035905060) (lf 29676113) (lf 29676113))) (node (node (lf 21258769) (lf 51206188) (lf 21258769) (lf 21258769)) (node (lf 8527149196461202) (lf 24184386612) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 111303) (lf 6694807132445704) (lf 111303) (lf 111303)) (node (lf 125673) (lf 13079001725990) (lf 125673) (lf 125673))) (node (node (lf 56963721) (lf 7262018771392528) (lf 56963721) (lf 56963721)) (node (lf 16524801587) (lf 16520352677966) (lf 16524801587) (lf 16524801587)) (node (lf 130783) (lf 9776977157132) (lf 130783) (lf 130783)) (node (lf 205711) (lf 8386823738390578) (lf 205711) (lf 205711)))) (node (node (node (lf 43848327) (lf 220475) (lf 43848327) (lf 43848327)) (node (lf 14105727525) (lf 66123804) (lf 14105727525) (lf 14105727525)) (node (lf 10890807817) (lf 15348108648484) (lf 10890807817) (lf 10890807817)) (node (lf 29152843) (lf 8174064210298900) (lf 29152843) (lf 29152843))) (node (node (lf 14038137640068) (lf 205711) (lf 14038137640068) (lf 14038137640068)) (node (lf 6319525391) (lf 26868748328) (lf 6319525391) (lf 6319525391)) (node (lf 13040393805) (lf 17620552712242) (lf 13040393805) (lf 13040393805)) (node (lf 34423034032) (lf 8597240898675748) (lf 34423034032) (lf 34423034032))) (node (node (lf 47001235) (lf 54101582) (lf 47001235) (lf 47001235)) (node (lf 10844766129644564) (lf 27428165686) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 25473609) (lf 9018487536109576) (lf 25473609) (lf 25473609)) (node (lf 66975467) (lf 6626916852327466) (lf 66975467) (lf 66975467))) (node (node (lf 16530959) (lf 16513104891928) (lf 16530959) (lf 16530959)) (node (lf 8201198109) (lf 14526151952392) (lf 8201198109) (lf 8201198109)) (node (lf 117443) (lf 9018488072980492) (lf 117443) (lf 117443)) (node (lf 206095) (lf 9020693538703420) (lf 206095) (lf 206095))))) (node (node (node (node (lf 4650039322884967428) (lf 199973) (lf 17624968783952) (lf 4650039322884967428)) (node (lf 20003) (lf 8458288505067544) (lf 20003) (lf 20003)) (node (lf 17062196767) (lf 15971275296780) (lf 17062196767) (lf 17062196767)) (node (lf 30722629) (lf 9019312706707468) (lf 30722629) (lf 30722629))) (node (node (lf 20573393543) (lf 212301) (lf 20573393543) (lf 20573393543)) (node (lf 6588487181) (lf 41439262) (lf 6588487181) (lf 6588487181)) (node (lf 104011) (lf 14525354507302) (lf 104011) (lf 104011)) (node (lf 17075330639) (lf 8597101312237588) (lf 17075330639) (lf 17075330639))) (node (node (lf 27824823947) (lf 211867) (lf 27824823947) (lf 27824823947)) (node (lf 15179471377) (lf 14041883908140) (lf 15179471377) (lf 15179471377)) (node (lf 6056785156821258256) (lf 16797532743742) (lf 6056785156821258256) (lf 6056785156821258256)) (node (lf 66448101) (lf 9023164218658852) (lf 66448101) (lf 66448101))) (node (node (lf 28628560517) (lf 19339425808) (lf 28628560517) (lf 28628560517)) (node (lf 32930876053) (lf 52478024) (lf 32930876053) (lf 32930876053)) (node (lf 114379) (lf 6626912288924680) (lf 114379) (lf 114379)) (node (lf 6886012574026480702) (lf 8175030041076784) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 68101) (lf 207147) (lf 68101) (lf 68101)) (node (lf 24338844293) (lf 14041878648860) (lf 24338844293) (lf 24338844293)) (node (lf 104131) (lf 15349981936654) (lf 104131) (lf 104131)) (node (lf 61198023) (lf 15961736388620) (lf 61198023) (lf 61198023))) (node (node (lf 11279883) (lf 215387) (lf 11279883) (lf 11279883)) (node (lf 11815437) (lf 28495620126) (lf 11815437) (lf 11815437)) (node (lf 20220429) (lf 14525355555882) (lf 20220429) (lf 20220429)) (node (lf 17487022118094) (lf 9023986704902164) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 12853775) (lf 17948) (lf 12853775) (lf 12853775)) (node (lf 7933290003) (lf 14045636759598) (lf 7933290003) (lf 7933290003)) (node (lf 8600134121530516) (lf 17624990548084) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 126647) (lf 6697285060158502) (lf 126647) (lf 126647))) (node (node (lf 48049811) (lf 24465402896) (lf 48049811) (lf 48049811)) (node (lf 25683650215) (lf 32267886676) (lf 25683650215) (lf 25683650215)) (node (lf 32815701) (lf 13487292057608) (lf 32815701) (lf 32815701)) (node (lf 17347437153) (lf 8598479459878960) (lf 17347437153) (lf 17347437153)))) (node (node (node (lf 43326085) (lf 214325) (lf 43326085) (lf 43326085)) (node (lf 24471487622) (lf 47737884) (lf 24471487622) (lf 24471487622)) (node (lf 8036632797480068) (lf 14525081352212) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 12674084652486696) (lf 6626913094231054) (lf 12674084652486696) (lf 12674084652486696))) (node (node (lf 4830535838627795972) (lf 202089) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 12942929381516) (lf 29736) (lf 12942929381516) (lf 12942929381516)) (node (lf 6020685853485732878) (lf 15972895346736) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29663793) (lf 9018903611069476) (lf 29663793) (lf 29663793))) (node (node (lf 23794621065) (lf 33855407662) (lf 23794621065) (lf 23794621065)) (node (lf 8201201189) (lf 28501387316) (lf 8201201189) (lf 8201201189)) (node (lf 126675) (lf 5780425768183816) (lf 126675) (lf 126675)) (node (lf 131801) (lf 13491318589478) (lf 131801) (lf 131801))) (node (node (lf 15481371) (lf 8458424870280208) (lf 15481371) (lf 15481371)) (node (lf 16524273195) (lf 14518904167432) (lf 16524273195) (lf 16524273195)) (node (lf 52837) (lf 6624851241478156) (lf 52837) (lf 52837)) (node (lf 220075) (lf 13080612338738) (lf 220075) (lf 220075)))) (node (node (node (lf 52240007) (lf 207165) (lf 52240007) (lf 52240007)) (node (lf 87595) (lf 14183613110300) (lf 87595) (lf 87595)) (node (lf 5912387943877872708) (lf 14525353983012) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62772907) (lf 6274245542300692) (lf 62772907) (lf 62772907))) (node (node (lf 14041896524420) (lf 216433) (lf 14041896524420) (lf 14041896524420)) (node (lf 14910510607) (lf 17349552955432) (lf 14910510607) (lf 14910510607)) (node (lf 15187877449) (lf 28369264700) (lf 15187877449) (lf 15187877449)) (node (lf 64874163) (lf 12941294336036) (lf 64874163) (lf 64874163))) (node (node (lf 11415071251) (lf 83552) (lf 11415071251) (lf 11415071251)) (node (lf 47539877) (lf 32260022326) (lf 47539877) (lf 47539877)) (node (lf 111317) (lf 11425707740168) (lf 111317) (lf 111317)) (node (lf 32827965) (lf 6909079025907754) (lf 32827965) (lf 32827965))) (node (node (lf 15277104901262) (lf 39869464) (lf 15277104901262) (lf 15277104901262)) (node (lf 11122461266434076) (lf 15972884860936) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 118467) (lf 11426244611084) (lf 118467) (lf 118467)) (node (lf 205077) (lf 8389848737566780) (lf 205077) (lf 205077))))) (node (node (node (node (lf 83589) (lf 208165) (lf 83589) (lf 83589)) (node (lf 85667) (lf 14177439071260) (lf 85667) (lf 85667)) (node (lf 17062190623) (lf 17622153363468) (lf 17062190623) (lf 17062190623)) (node (lf 61196997) (lf 6909074999375884) (lf 61196997) (lf 61196997))) (node (node (lf 27015844485) (lf 216399) (lf 27015844485) (lf 27015844485)) (node (lf 11818533) (lf 21221628958) (lf 11818533) (lf 11818533)) (node (lf 61709003) (lf 15971282112550) (lf 61709003) (lf 61709003)) (node (lf 6597710796861000750) (lf 8597238751192084) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 14175577117830) (lf 219519) (lf 14175577117830) (lf 14175577117830)) (node (lf 10703752285149200) (lf 47737902) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 124627) (lf 16383606840388) (lf 124627) (lf 124627)) (node (lf 64342709) (lf 6274522836128806) (lf 64342709) (lf 64342709))) (node (node (lf 14588969297028) (lf 17336668010512) (lf 14588969297028) (lf 14588969297028)) (node (lf 10911423350197270) (lf 27702369356) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 128723) (lf 6697968228399112) (lf 128723) (lf 128723)) (node (lf 34560931519) (lf 6909079831214128) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 18092549) (lf 219439) (lf 18092549) (lf 18092549)) (node (lf 12392634598532) (lf 27400363036) (lf 12392634598532) (lf 12392634598532)) (node (lf 5840189336398889988) (lf 16383592684558) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62770855) (lf 8600948529221644) (lf 62770855) (lf 62770855))) (node (node (lf 53287563) (lf 211297) (lf 53287563) (lf 53287563)) (node (lf 23801976461) (lf 34132786206) (lf 23801976461) (lf 23801976461)) (node (lf 29581743300) (lf 15971283161130) (lf 29581743300) (lf 29581743300)) (node (lf 29679209) (lf 6626091413294116) (lf 29679209) (lf 29679209))) (node (node (lf 6581131785) (lf 33855407644) (lf 6581131785) (lf 6581131785)) (node (lf 5516420680164066322) (lf 16520352668718) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 61017) (lf 6202088480577544) (lf 61017) (lf 61017)) (node (lf 66973367) (lf 6697972254930982) (lf 66973367) (lf 66973367))) (node (node (lf 78361) (lf 27686640656) (lf 78361) (lf 78361)) (node (lf 93877) (lf 66123872) (lf 93877) (lf 93877)) (node (lf 58043085) (lf 17610473250824) (lf 58043085) (lf 58043085)) (node (lf 67501809) (lf 17615841959984) (lf 67501809) (lf 67501809)))) (node (node (node (lf 51726981) (lf 213303) (lf 51726981) (lf 51726981)) (node (lf 15829951136902) (lf 28476208156) (lf 15829951136902) (lf 15829951136902)) (node (lf 60658375) (lf 28358778900) (lf 60658375) (lf 60658375)) (node (lf 63296229) (lf 8386818906552334) (lf 63296229) (lf 63296229))) (node (node (lf 23257750155) (lf 200045) (lf 23257750155) (lf 23257750155)) (node (lf 14911036971) (lf 54041640) (lf 14911036971) (lf 14911036971)) (node (lf 32132404879) (lf 12943174170674) (lf 32132404879) (lf 32132404879)) (node (lf 32409244337) (lf 6908253586874404) (lf 32409244337) (lf 32409244337))) (node (node (lf 23660403852) (lf 47793718) (lf 23660403852) (lf 23660403852)) (node (lf 15717393957) (lf 34138553396) (lf 15717393957) (lf 15717393957)) (node (lf 114327) (lf 5992631513925640) (lf 114327) (lf 114327)) (node (lf 33356411) (lf 17614499782694) (lf 33356411) (lf 33356411))) (node (node (lf 21247108234) (lf 39860248) (lf 21247108234) (lf 21247108234)) (node (lf 5660817894048289818) (lf 14522125405192) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 54887) (lf 5851894561392652) (lf 54887) (lf 54887)) (node (lf 206089) (lf 13492929202226) (lf 206089) (lf 206089)))) (node (node (node (lf 70153) (lf 198981) (lf 70153) (lf 70153)) (node (lf 5370334616419582986) (lf 14596199980060) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 31325523653) (lf 15971281588260) (lf 31325523653) (lf 31325523653)) (node (lf 32825963) (lf 8174201649253396) (lf 32825963) (lf 32825963))) (node (node (lf 10611335695) (lf 202101) (lf 10611335695) (lf 10611335695)) (node (lf 14914706959) (lf 24472742956) (lf 14914706959) (lf 14914706959)) (node (lf 15187877393) (lf 16795921606716) (lf 15187877393) (lf 15187877393)) (node (lf 16807945813) (lf 9020140561659940) (lf 16807945813) (lf 16807945813))) (node (node (lf 11415071237) (lf 66123843) (lf 11415071237) (lf 11415071237)) (node (lf 24340417173) (lf 53516346) (lf 24340417173) (lf 24340417173)) (node (lf 111257) (lf 6204150064894984) (lf 111257) (lf 111257)) (node (lf 34560391869) (lf 9020141366966314) (lf 34560391869) (lf 34560391869))) (node (node (lf 7824008685366414) (lf 26883428376) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 34006723245) (lf 14519710525452) (lf 34006723245) (lf 34006723245)) (node (lf 120483) (lf 6204150601765900) (lf 120483) (lf 120483)) (node (lf 218393) (lf 9023992073611324) (lf 218393) (lf 218393))))) (node (node (node (node (lf 83591) (lf 208167) (lf 83591) (lf 83591)) (node (lf 7125357093) (lf 20508) (lf 7125357093) (lf 7125357093)) (node (lf 34141465758) (lf 15346760698894) (lf 34141465758) (lf 34141465758)) (node (lf 60132005) (lf 8597924872222732) (lf 60132005) (lf 60132005))) (node (node (lf 13763258682500) (lf 206161) (lf 13763258682500) (lf 13763258682500)) (node (lf 8200149541) (lf 24200636446) (lf 8200149541) (lf 8200149541)) (node (lf 8247326714725514) (lf 16795915839526) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 34288819943) (lf 8175713477752852) (lf 34288819943) (lf 34288819943))) (node (node (lf 74257) (lf 42803216) (lf 74257) (lf 74257)) (node (lf 63005356) (lf 34124362798) (lf 63005356) (lf 63005356)) (node (lf 6128983214411523140) (lf 31999188048) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34021419701) (lf 9018903879504934) (lf 34021419701) (lf 34021419701))) (node (node (lf 14592728181380) (lf 14175560028176) (lf 14592728181380) (lf 14592728181380)) (node (lf 50163379) (lf 33876408396) (lf 50163379) (lf 50163379)) (node (lf 128667) (lf 8386818101245960) (lf 128667) (lf 128667)) (node (lf 9024756340350174) (lf 8597929704060976) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 9710085) (lf 207153) (lf 9710085) (lf 9710085)) (node (lf 8034429470852228) (lf 33855396892) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 27567426181) (lf 17620543275022) (lf 27567426181) (lf 27567426181)) (node (lf 119401) (lf 5992632319232014) (lf 119401) (lf 119401))) (node (node (lf 7118946179815563) (lf 218465) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 23801973389) (lf 23592) (lf 23801973389) (lf 23801973389)) (node (lf 15145852569740) (lf 17620550615082) (lf 15145852569740) (lf 15145852569740)) (node (lf 17343766121) (lf 8385310030842916) (lf 17343766121) (lf 17343766121))) (node (node (lf 10884489741) (lf 83496) (lf 10884489741) (lf 10884489741)) (node (lf 32662447763) (lf 17349552955438) (lf 32662447763) (lf 32662447763)) (node (lf 60999) (lf 8172413332232200) (lf 60999) (lf 60999)) (node (lf 126697) (lf 8386822127777830) (lf 126697) (lf 126697))) (node (node (lf 40185493) (lf 33860679696) (lf 40185493) (lf 40185493)) (node (lf 8471737907) (lf 34157427836) (lf 8471737907) (lf 8471737907)) (node (lf 48719) (lf 9023985094289416) (lf 48719) (lf 48719)) (node (lf 199555) (lf 9023990462998576) (lf 199555) (lf 199555)))) (node (node (node (lf 10228231) (lf 210235) (lf 10228231) (lf 10228231)) (node (lf 6587436553) (lf 54041628) (lf 6587436553) (lf 6587436553)) (node (lf 60657287) (lf 14522132745252) (lf 60657287) (lf 60657287)) (node (lf 16524007557320) (lf 6274108103346196) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 27552717445) (lf 209261) (lf 27552717445) (lf 27552717445)) (node (lf 8468585999) (lf 66123816) (lf 8468585999) (lf 8468585999)) (node (lf 16385086166158) (lf 14526162962482) (lf 16385086166158) (lf 16385086166158)) (node (lf 17624595026096) (lf 6626916047021092) (lf 17624595026096) (lf 17624595026096))) (node (node (lf 13380115) (lf 52512328) (lf 13380115) (lf 13380115)) (node (lf 15719492117) (lf 8882978632556596) (lf 15719492117) (lf 15719492117)) (node (lf 8670640303869078) (lf 6907425195051016) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 66976507) (lf 9023989120821286) (lf 66976507) (lf 66976507))) (node (node (lf 16005645) (lf 21246262296) (lf 16005645) (lf 16005645)) (node (lf 16793237045) (lf 14523736024072) (lf 16793237045) (lf 16793237045)) (node (lf 6381115388755739682) (lf 6907425731921932) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 203021) (lf 9020281221839932) (lf 203021) (lf 203021)))) (node (node (node (lf 9808650761) (lf 206149) (lf 9808650761) (lf 9808650761)) (node (lf 23130358922) (lf 28479367196) (lf 23130358922) (lf 23130358922)) (node (lf 31325522569) (lf 17620549042212) (lf 31325522569) (lf 31325522569)) (node (lf 29661741) (lf 9018901463585812) (lf 29661741) (lf 29661741))) (node (node (lf 10615537167) (lf 215971) (lf 10615537167) (lf 10615537167)) (node (lf 6589012521) (lf 27693980716) (lf 6589012521) (lf 6589012521)) (node (lf 15192072781) (lf 17622165946428) (lf 15192072781) (lf 15192072781)) (node (lf 13097123365570612) (lf 9020278000614436) (lf 13097123365570612) (lf 13097123365570612))) (node (node (lf 4973805503337735172) (lf 17349552955427) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 49638037) (lf 62971962) (lf 49638037) (lf 49638037)) (node (lf 63003) (lf 11700585649160) (lf 63003) (lf 63003)) (node (lf 9024618900863164) (lf 15965762920490) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 25443865) (lf 39895064) (lf 25443865) (lf 25443865)) (node (lf 33872505004) (lf 14522663326732) (lf 33872505004) (lf 33872505004)) (node (lf 117349) (lf 8174475453420556) (lf 117349) (lf 117349)) (node (lf 215325) (lf 8600955240108094) (lf 215325) (lf 215325)))))) (node (node (node (node (node (lf 5639) (lf 218399) (lf 16386402865232) (lf 5639)) (node (lf 25440785) (lf 13764321644568) (lf 25440785) (lf 25440785)) (node (lf 17062196791) (lf 15349981412364) (lf 17062196791) (lf 17062196791)) (node (lf 60005) (lf 12113439383564) (lf 60005) (lf 60005))) (node (node (lf 4758337233296296964) (lf 218441) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 88621) (lf 17486992433180) (lf 88621) (lf 88621)) (node (lf 8177644761352328) (lf 15348377609254) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12815647714089004) (lf 12114513125396) (lf 12815647714089004) (lf 12815647714089004))) (node (node (lf 21378702983) (lf 215421) (lf 21378702983) (lf 21378702983)) (node (lf 15179472401) (lf 34136456236) (lf 15179472401) (lf 15179472401)) (node (lf 15187874321) (lf 15972899016766) (lf 15187874321) (lf 15187874321)) (node (lf 64349909) (lf 17614231347236) (lf 64349909) (lf 64349909))) (node (node (lf 28628560531) (lf 8876926486720528) (lf 28628560531) (lf 28628560531)) (node (lf 25414683285) (lf 27432884296) (lf 25414683285) (lf 25414683285)) (node (lf 128733) (lf 12112902512648) (lf 128733) (lf 128733)) (node (lf 17347436095) (lf 6697286402335792) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 83603) (lf 199979) (lf 83603) (lf 83603)) (node (lf 5263725831013024772) (lf 23097530396) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 38467) (lf 14525079779342) (lf 38467) (lf 38467)) (node (lf 29150759) (lf 8176262159829004) (lf 29150759) (lf 29150759))) (node (node (lf 3938827) (lf 221525) (lf 3938827) (lf 3938827)) (node (lf 12868109) (lf 26885001246) (lf 12868109) (lf 12868109)) (node (lf 21273157) (lf 14523744937002) (lf 21273157) (lf 21273157)) (node (lf 8953355324476622) (lf 9020275853130772) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 4464137) (lf 51195928) (lf 4464137) (lf 4464137)) (node (lf 7933291059) (lf 62971950) (lf 7933291059) (lf 7933291059)) (node (lf 32939281045) (lf 16799551514734) (lf 32939281045) (lf 32939281045)) (node (lf 126707) (lf 8174891259944998) (lf 126707) (lf 126707))) (node (node (lf 40185479) (lf 37772304) (lf 40185479) (lf 40185479)) (node (lf 50163351) (lf 33876932686) (lf 50163351) (lf 50163351)) (node (lf 32817757) (lf 8175849306094600) (lf 32817757) (lf 32817757)) (node (lf 131713) (lf 9020279611227184) (lf 131713) (lf 131713)))) (node (node (node (lf 43324037) (lf 207155) (lf 43324037) (lf 43324037)) (node (lf 5299825134215644166) (lf 17341499861020) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 7473132551373956) (lf 14523470733332) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 12674084653025320) (lf 6204150870201358) (lf 12674084653025320) (lf 12674084653025320))) (node (node (lf 10346576397) (lf 207203) (lf 10346576397) (lf 10346576397)) (node (lf 12117892221068) (lf 24184383528) (lf 12117892221068) (lf 12117892221068)) (node (lf 14918915599) (lf 14526162438192) (lf 14918915599) (lf 14918915599)) (node (lf 29676081) (lf 11704343745572) (lf 29676081) (lf 29676081))) (node (node (lf 19499129481) (lf 83502) (lf 19499129481) (lf 19499129481)) (node (lf 16654319568018) (lf 26890768436) (lf 16654319568018) (lf 16654319568018)) (node (lf 126681) (lf 6905913366551560) (lf 126681) (lf 126681)) (node (lf 125657) (lf 8175853332626470) (lf 125657) (lf 125657))) (node (node (lf 14863981684872) (lf 14038125811728) (lf 14863981684872) (lf 14863981684872)) (node (lf 8202769947) (lf 17344989544526) (lf 8202769947) (lf 8202769947)) (node (lf 114335) (lf 8172551308057612) (lf 114335) (lf 114335)) (node (lf 206083) (lf 8597929972496434) (lf 206083) (lf 206083)))) (node (node (node (lf 52236935) (lf 198973) (lf 52236935) (lf 52236935)) (node (lf 14103628297) (lf 66649116) (lf 14103628297) (lf 14103628297)) (node (lf 14112033289) (lf 14523743364132) (lf 14112033289) (lf 14112033289)) (node (lf 29152811) (lf 8596276678510612) (lf 29152811) (lf 29152811))) (node (node (lf 7189451020506244) (lf 209263) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 14910510631) (lf 17481623703592) (lf 14910510631) (lf 14910510631)) (node (lf 15187877453) (lf 14525360274492) (lf 15187877453) (lf 15187877453)) (node (lf 124531) (lf 9019453366887460) (lf 124531) (lf 124531))) (node (node (lf 47003283) (lf 55658068) (lf 47003283) (lf 47003283)) (node (lf 5552520258378024980) (lf 27696602166) (lf 5552520258378024980) (lf 5552520258378024980)) (node (lf 25473561) (lf 6203875186985992) (lf 25473561) (lf 25473561)) (node (lf 129661) (lf 12254904869930) (lf 129661) (lf 129661))) (node (node (lf 5155429569463331854) (lf 17475181236248) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16793233965) (lf 28355633160) (lf 16793233965) (lf 16793233965)) (node (lf 117411) (lf 6203875723856908) (lf 117411) (lf 117411)) (node (lf 208143) (lf 15968178839612) (lf 208143) (lf 208143))))) (node (node (node (node (lf 69253) (lf 202021) (lf 9023585662327912) (lf 69253)) (node (lf 22051) (lf 21216902172) (lf 22051) (lf 22051)) (node (lf 8470158879) (lf 15972885909516) (lf 8470158879) (lf 8470158879)) (node (lf 30722597) (lf 8175025209238540) (lf 30722597) (lf 30722597))) (node (node (lf 27015844487) (lf 210255) (lf 27015844487) (lf 27015844487)) (node (lf 12868139) (lf 21231587358) (lf 12868139) (lf 12868139)) (node (lf 20748875) (lf 15349988228134) (lf 20748875) (lf 20748875)) (node (lf 17075330607) (lf 9019313780449300) (lf 17075330607) (lf 17075330607))) (node (node (lf 27824823943) (lf 213375) (lf 27824823943) (lf 27824823943)) (node (lf 15179469329) (lf 8882977558814764) (lf 15179469329) (lf 15179469329)) (node (lf 43603) (lf 17622166470718) (lf 43603) (lf 43603)) (node (lf 66448085) (lf 9023576535522340) (lf 66448085) (lf 66448085))) (node (node (lf 28635902613) (lf 37763088) (lf 28635902613) (lf 28635902613)) (node (lf 8597930391455892) (lf 32264740936) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 128735) (lf 12250341467144) (lf 128735) (lf 128735)) (node (lf 6886012573489609790) (lf 8597242509288496) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 3412485) (lf 208171) (lf 3412485) (lf 3412485)) (node (lf 30783396517) (lf 14591636559900) (lf 30783396517) (lf 30783396517)) (node (lf 100933) (lf 14526153525262) (lf 100933) (lf 100933)) (node (lf 61197991) (lf 16374054821900) (lf 61197991) (lf 61197991))) (node (node (lf 37558923) (lf 218459) (lf 37558923) (lf 37558923)) (node (lf 16013837) (lf 41467934) (lf 16013837) (lf 16013837)) (node (lf 5984022775292528652) (lf 15349989276714) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 17487022116046) (lf 5992772710976548) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 21242383) (lf 83484) (lf 21242383) (lf 21242383)) (node (lf 15450533427) (lf 14183613110318) (lf 15450533427) (lf 15450533427)) (node (lf 8599858840176788) (lf 17624993693812) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66973427) (lf 12254367999014) (lf 66973427) (lf 66973427))) (node (node (lf 41758343) (lf 37778448) (lf 41758343) (lf 41758343)) (node (lf 25683644055) (lf 33878505556) (lf 25683644055) (lf 25683644055)) (node (lf 24422941) (lf 15961199517704) (lf 24422941) (lf 24422941)) (node (lf 17346912865) (lf 15966568226864) (lf 17346912865) (lf 17346912865)))) (node (node (node (lf 51714693) (lf 219445) (lf 51714693) (lf 51714693)) (node (lf 30917873314) (lf 24452819996) (lf 30917873314) (lf 30917873314)) (node (lf 101959) (lf 14525349788692) (lf 101959) (lf 101959)) (node (lf 63296231) (lf 6697969033705486) (lf 63296231) (lf 63296231))) (node (node (lf 4830535840239196682) (lf 207209) (lf 4830535840239196682) (lf 4830535840239196682)) (node (lf 6589011495) (lf 25195560) (lf 6589011495) (lf 6589011495)) (node (lf 6020685853485730830) (lf 16385212210224) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15194169905) (lf 6274934884556836) (lf 15194169905) (lf 15194169905))) (node (node (lf 12114126772360) (lf 47269428) (lf 12114126772360) (lf 12114126772360)) (node (lf 8201201173) (lf 47235124) (lf 8201201173) (lf 8201201173)) (node (lf 108183) (lf 6624850704607240) (lf 108183) (lf 108183)) (node (lf 119513) (lf 15965226049574) (lf 119513) (lf 119513))) (node (node (lf 15482395) (lf 16512031178768) (lf 15482395) (lf 15482395)) (node (lf 5658706694147429402) (lf 14519709476872) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 54885) (lf 6906326220285964) (lf 54885) (lf 54885)) (node (lf 222127) (lf 8175854943239218) (lf 222127) (lf 222127)))) (node (node (node (lf 43855495) (lf 208189) (lf 43855495) (lf 43855495)) (node (lf 7931189803) (lf 14595931543580) (lf 7931189803) (lf 7931189803)) (node (lf 5911824443228325896) (lf 15349987703844) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 65918635) (lf 6626089265810452) (lf 65918635) (lf 65918635))) (node (node (lf 73231) (lf 218023) (lf 73231) (lf 73231)) (node (lf 8468057615) (lf 45112364) (lf 8468057615) (lf 8468057615)) (node (lf 10892382737) (lf 15968178841148) (lf 10892382737) (lf 10892382737)) (node (lf 65922739) (lf 8175715625236516) (lf 65922739) (lf 65922739))) (node (node (lf 11422411283) (lf 49219) (lf 11422411283) (lf 11422411283)) (node (lf 47539861) (lf 33870641206) (lf 47539861) (lf 47539861)) (node (lf 56994457) (lf 8174200038640648) (lf 56994457) (lf 56994457)) (node (lf 6849983639570135100) (lf 12942099642410) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 15281266963606) (lf 24199063576) (lf 15281266963606) (lf 15281266963606)) (node (lf 11126790997698604) (lf 16383591111688) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 118435) (lf 8174200575511564) (lf 118435) (lf 118435)) (node (lf 206101) (lf 8600954971672636) (lf 206101) (lf 206101))))) (node (node (node (node (lf 99973) (lf 197927) (lf 99973) (lf 99973)) (node (lf 87715) (lf 12079132) (lf 87715) (lf 87715)) (node (lf 34275683999) (lf 14519711049742) (lf 34275683999) (lf 34275683999)) (node (lf 61196965) (lf 12938073110540) (lf 61196965) (lf 61196965))) (node (node (lf 27017941637) (lf 218447) (lf 27017941637) (lf 27017941637)) (node (lf 8199099917) (lf 41442334) (lf 8199099917) (lf 8199099917)) (node (lf 53843595) (lf 15972892725286) (lf 53843595) (lf 53843595)) (node (lf 6597218146260130862) (lf 9019451219403796) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 14177456430730) (lf 221567) (lf 14177456430730) (lf 14177456430730)) (node (lf 10703752284622864) (lf 17479207775278) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 108179) (lf 16795923703876) (lf 108179) (lf 108179)) (node (lf 64334517) (lf 6626366559638566) (lf 64334517) (lf 64334517))) (node (node (lf 14592728181394) (lf 10877015178256) (lf 14592728181394) (lf 14592728181394)) (node (lf 10915272581735462) (lf 28507678796) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 108187) (lf 6909074462504968) (lf 108187) (lf 108187)) (node (lf 34560925375) (lf 12942904948784) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 5511685) (lf 198961) (lf 5511685) (lf 5511685)) (node (lf 15692245060258) (lf 27669322780) (lf 15692245060258) (lf 15692245060258)) (node (lf 5840189336935760900) (lf 16385203297294) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64868007) (lf 9023160997433356) (lf 64868007) (lf 64868007))) (node (node (lf 44899979) (lf 213345) (lf 44899979) (lf 44899979)) (node (lf 25412589221) (lf 8880639217540126) (lf 25412589221) (lf 25412589221)) (node (lf 15145852569740) (lf 16383600024618) (lf 15145852569740) (lf 15145852569740)) (node (lf 33874543) (lf 6696460157996068) (lf 33874543) (lf 33874543))) (node (node (lf 10876099081) (lf 42810398) (lf 10876099081) (lf 10876099081)) (node (lf 5516420955041973266) (lf 17344989535278) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 45591) (lf 6624300948789256) (lf 45591) (lf 45591)) (node (lf 64868023) (lf 6909078489036838) (lf 64868023) (lf 64868023))) (node (node (lf 6564361) (lf 28491950096) (lf 6564361) (lf 6564361)) (node (lf 93849) (lf 66649184) (lf 93849) (lf 93849)) (node (lf 66435797) (lf 8389841758244872) (lf 66435797) (lf 66435797)) (node (lf 67500785) (lf 8389847126954032) (lf 67500785) (lf 67500785)))) (node (node (node (lf 6907426824589445) (lf 214327) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 6587436581) (lf 25195548) (lf 6587436581) (lf 6587436581)) (node (lf 52792967) (lf 15971277393940) (lf 52792967) (lf 52792967)) (node (lf 32407669449) (lf 9020137608869902) (lf 32407669449) (lf 32407669449))) (node (node (lf 27552717451) (lf 203117) (lf 27552717451) (lf 27552717451)) (node (lf 8468586023) (lf 55617576) (lf 8468586023) (lf 8468586023)) (node (lf 32132402831) (lf 14525089216562) (lf 32132402831) (lf 32132402831)) (node (lf 34557255345) (lf 12116660609060) (lf 34557255345) (lf 34557255345))) (node (node (lf 23660403848) (lf 51211318) (lf 23660403848) (lf 23660403848)) (node (lf 15717393941) (lf 7473129837336628) (lf 15717393941) (lf 15717393941)) (node (lf 126663) (lf 6203737748031496) (lf 126663) (lf 126663)) (node (lf 32831035) (lf 8389845784776742) (lf 32831035) (lf 32831035))) (node (node (lf 3899402765) (lf 14039194286104) (lf 3899402765) (lf 3899402765)) (node (lf 96829) (lf 15346759126024) (lf 96829) (lf 96829)) (node (lf 52803) (lf 5992632050796556) (lf 52803) (lf 52803)) (node (lf 208137) (lf 17616110395442) (lf 208137) (lf 208137)))) (node (node (node (lf 5509485063) (lf 200005) (lf 5509485063) (lf 5509485063)) (node (lf 5372024291182269986) (lf 27674057756) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 27030030985) (lf 15972892200996) (lf 27030030985) (lf 27030030985)) (node (lf 32825957) (lf 9018626585676820) (lf 32825957) (lf 32825957))) (node (node (lf 10615529999) (lf 205173) (lf 10615529999) (lf 10615529999)) (node (lf 5444222897855681574) (lf 45118508) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 13040392777) (lf 16797532219452) (lf 13040392777) (lf 13040392777)) (node (lf 15733664309) (lf 6909215659555876) (lf 15733664309) (lf 15733664309))) (node (node (lf 11422413333) (lf 66160252) (lf 11422413333) (lf 11422413333)) (node (lf 32930883237) (lf 54041658) (lf 32930883237) (lf 32930883237)) (node (lf 47691) (lf 6626362533106696) (lf 47691) (lf 47691)) (node (lf 34021423805) (lf 13079538596906) (lf 34021423805) (lf 34021423805))) (node (node (lf 8141337) (lf 27420301336) (lf 8141337) (lf 8141337)) (node (lf 49637548) (lf 14521858017292) (lf 49637548) (lf 49637548)) (node (lf 124611) (lf 6626363069977612) (lf 124611) (lf 124611)) (node (lf 220441) (lf 13494539814974) (lf 220441) (lf 220441))))) (node (node (node (node (lf 99975) (lf 211241) (lf 99975) (lf 99975)) (node (lf 7124306437) (lf 27400359964) (lf 7124306437) (lf 7124306437)) (node (lf 66682526) (lf 14522663851022) (lf 66682526) (lf 66682526)) (node (lf 16798750967972) (lf 9020137340434444) (lf 16798750967972) (lf 16798750967972))) (node (node (lf 13764332424324) (lf 211285) (lf 13764332424324) (lf 13764332424324)) (node (lf 6588484109) (lf 12528166399006) (lf 6588484109) (lf 6588484109)) (node (lf 105037) (lf 16797526452262) (lf 105037) (lf 105037)) (node (lf 32409243343) (lf 8597925945964564) (lf 32409243343) (lf 32409243343))) (node (node (lf 2285640201) (lf 51191824) (lf 2285640201) (lf 2285640201)) (node (lf 32258742416) (lf 53516334) (lf 32258742416) (lf 32258742416)) (node (lf 6128138514200037396) (lf 34415116368) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 8883330578753716) (lf 6274935152992294) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 14430743) (lf 19352539152) (lf 14430743) (lf 14430743)) (node (lf 48064167) (lf 34144844876) (lf 48064167) (lf 48064167)) (node (lf 8811378329097370) (lf 8597924335351816) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 9024756340341950) (lf 9020142172272688) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 18098693) (lf 208177) (lf 18098693) (lf 18098693)) (node (lf 7394316839) (lf 47212572) (lf 7394316839) (lf 7394316839)) (node (lf 30791799493) (lf 17622153887758) (lf 30791799493) (lf 30791799493)) (node (lf 15194181161) (lf 6625951021549582) (lf 15194181161) (lf 15194181161))) (node (node (lf 72205) (lf 220075) (lf 72205) (lf 72205)) (node (lf 25413638797) (lf 27400363048) (lf 25413638797) (lf 25413638797)) (node (lf 29581740172) (lf 17622161227818) (lf 29581740172) (lf 29581740172)) (node (lf 15195755089) (lf 9018628733160484) (lf 15195755089) (lf 15195755089))) (node (node (lf 12853769) (lf 99880) (lf 12853769) (lf 12853769)) (node (lf 32662972051) (lf 17488603052078) (lf 32662972051) (lf 32662972051)) (node (lf 60951) (lf 5991119685426184) (lf 60951) (lf 60951)) (node (lf 67496681) (lf 8597928361883686) (lf 67496681) (lf 67496681))) (node (node (lf 40185481) (lf 34129116176) (lf 40185481) (lf 40185481)) (node (lf 8471737899) (lf 14183617829964) (lf 8471737899) (lf 8471737899)) (node (lf 65119) (lf 5780013988191244) (lf 65119) (lf 65119)) (node (lf 199939) (lf 6697973865543730) (lf 199939) (lf 199939)))) (node (node (node (lf 10231303) (lf 212283) (lf 10231303) (lf 10231303)) (node (lf 14105727527) (lf 55617564) (lf 14105727527) (lf 14105727527)) (node (lf 8106588688450694) (lf 15346766466084) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 120427) (lf 6625951826855956) (lf 120427) (lf 120427))) (node (node (lf 27560059533) (lf 197999) (lf 27560059533) (lf 27560059533)) (node (lf 14914708015) (lf 66649128) (lf 14914708015) (lf 14914708015)) (node (lf 16385086164110) (lf 28366643250) (lf 16385086164110) (lf 16385086164110)) (node (lf 32408981680) (lf 6697284791723044) (lf 32408981680) (lf 32408981680))) (node (node (lf 39660179) (lf 52528712) (lf 39660179) (lf 39660179)) (node (lf 15717386773) (lf 47739958) (lf 15717386773) (lf 15717386773)) (node (lf 25473621) (lf 11288268785672) (lf 25473621) (lf 25473621)) (node (lf 66451187) (lf 6626779413372970) (lf 66451187) (lf 66451187))) (node (node (lf 8194894349) (lf 39866392) (lf 8194894349) (lf 8194894349)) (node (lf 8202770973) (lf 14525078206472) (lf 8202770973) (lf 8202770973)) (node (lf 118501) (lf 11288805656588) (lf 118501) (lf 118501)) (node (lf 204045) (lf 13494271379516) (lf 204045) (lf 204045)))) (node (node (node (lf 9808654857) (lf 209221) (lf 9808654857) (lf 9808654857)) (node (lf 31452124834) (lf 17345794844700) (lf 31452124834) (lf 31452124834)) (node (lf 31329718921) (lf 14522670142502) (lf 31329718921) (lf 31329718921)) (node (lf 32807469) (lf 6274932737073172) (lf 32807469) (lf 32807469))) (node (node (lf 4865508142411944966) (lf 199555) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 6589012497) (lf 28499290156) (lf 6589012497) (lf 6589012497)) (node (lf 13040392721) (lf 15350799829054) (lf 13040392721) (lf 13040392721)) (node (lf 13096641922902068) (lf 13491050154020) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 4974933052512019460) (lf 17349552955459) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 64322229) (lf 66123834) (lf 64322229) (lf 64322229)) (node (lf 6237280849675981850) (lf 8174474916549640) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17626208778428) (lf 16378081353770) (lf 17626208778428) (lf 17626208778428))) (node (node (lf 25443857) (lf 32252157976) (lf 25443857) (lf 25443857)) (node (lf 33872505004) (lf 14523737072652) (lf 33872505004) (lf 33872505004)) (node (lf 53861) (lf 9018900389843980) (lf 53861) (lf 53861)) (node (lf 218397) (lf 9023167708319806) (lf 218397) (lf 218397)))))) (node (node (node (node (node (lf 9735) (lf 220447) (lf 17623358165072) (lf 9735)) (node (lf 83491) (lf 8458013627158552) (lf 83491) (lf 83491)) (node (lf 8471207455) (lf 14526153000972) (lf 8471207455) (lf 8471207455)) (node (lf 51781) (lf 8385994004389900) (lf 51781) (lf 51781))) (node (node (lf 4758337233298133510) (lf 206155) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 6588487205) (lf 12528165343262) (lf 6588487205) (lf 6588487205)) (node (lf 15971962424456) (lf 14525086070822) (lf 15971962424456) (lf 15971962424456)) (node (lf 122479) (lf 8174888844025876) (lf 122479) (lf 122479))) (node (node (lf 27821153927) (lf 221565) (lf 27821153927) (lf 27821153927)) (node (lf 6588486161) (lf 7191378906877996) (lf 6588486161) (lf 6588486161)) (node (lf 15192072721) (lf 16385215880254) (lf 15192072721) (lf 15192072721)) (node (lf 64349877) (lf 8389845516341284) (lf 64349877) (lf 64349877))) (node (node (lf 28635900563) (lf 8947295231422480) (lf 28635900563) (lf 28635900563)) (node (lf 32932981413) (lf 27701320776) (lf 32932981413) (lf 32932981413)) (node (lf 113307) (lf 8174887233413128) (lf 113307) (lf 113307)) (node (lf 6886012574028586078) (lf 6908392636441648) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 99987) (lf 203051) (lf 99987) (lf 99987)) (node (lf 5263726380768838660) (lf 12392604915740) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 101059) (lf 15349713500174) (lf 101059) (lf 101059)) (node (lf 62771943) (lf 8598474628040716) (lf 62771943) (lf 62771943))) (node (node (lf 11278859) (lf 210267) (lf 11278859) (lf 11278859)) (node (lf 8199096845) (lf 27421874206) (lf 8199096845) (lf 8199096845)) (node (lf 10891856397) (lf 14525087119402) (lf 10891856397) (lf 10891856397)) (node (lf 17487022118118) (lf 17612083863572) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 6581132809) (lf 42749980) (lf 6581132809) (lf 6581132809)) (node (lf 7932765715) (lf 66123822) (lf 7932765715) (lf 7932765715)) (node (lf 8600134121530564) (lf 17624185241710) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 130807) (lf 9019316196368422) (lf 130807) (lf 130807))) (node (node (lf 48050839) (lf 24196966416) (lf 48050839) (lf 48050839)) (node (lf 48058007) (lf 34145369166) (lf 48058007) (lf 48058007)) (node (lf 25475613) (lf 8386955540200456) (lf 25475613) (lf 25475613)) (node (lf 17347443313) (lf 13492660766768) (lf 17347443313) (lf 17347443313)))) (node (node (node (lf 51712645) (lf 208179) (lf 51712645) (lf 51712645)) (node (lf 5299825683971458054) (lf 17478939338780) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8036082504795268) (lf 14523739169812) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 6489131342348980264) (lf 6626363338413070) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 4829408839209325572) (lf 209251) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 12942929384588) (lf 47737896) (lf 12942929384588) (lf 12942929384588)) (node (lf 6020685853485732934) (lf 28366118960) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 33874513) (lf 8174478674646052) (lf 33874513) (lf 33874513))) (node (node (lf 23794622093) (lf 34350) (lf 23794622093) (lf 23794622093)) (node (lf 16654588003474) (lf 27427641396) (lf 16654588003474) (lf 16654588003474)) (node (lf 111255) (lf 9776440286216) (lf 111255) (lf 111255)) (node (lf 67490521) (lf 8598065800838182) (lf 67490521) (lf 67490521))) (node (node (lf 79387) (lf 8458287431325712) (lf 79387) (lf 79387)) (node (lf 16524801579) (lf 17349552955488) (lf 16524801579) (lf 16524801579)) (node (lf 33866321) (lf 5780426305054732) (lf 33866321) (lf 33866321)) (node (lf 207763) (lf 9020142440708146) (lf 207763) (lf 207763)))) (node (node (node (lf 39657095) (lf 203069) (lf 39657095) (lf 39657095)) (node (lf 14105727497) (lf 14045636759580) (lf 14105727497) (lf 14105727497)) (node (lf 14114132489) (lf 14525085546532) (lf 14114132489) (lf 14114132489)) (node (lf 65920747) (lf 9018489146722324) (lf 65920747) (lf 65920747))) (node (node (lf 14041896524426) (lf 211313) (lf 14041896524426) (lf 14041896524426)) (node (lf 8468059663) (lf 14595931543592) (lf 8468059663) (lf 8468059663)) (node (lf 10892384785) (lf 15349993995324) (lf 10892384785) (lf 10892384785)) (node (lf 30729779) (lf 6697971986495524) (lf 30729779) (lf 30729779))) (node (node (lf 7400970914441363) (lf 55674452) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 10844766129637396) (lf 28501911606) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 23368217) (lf 6274243931687944) (lf 23368217) (lf 23368217)) (node (lf 33880693) (lf 9019454172193834) (lf 33880693) (lf 33880693))) (node (node (lf 25677346447) (lf 23125317656) (lf 25677346447) (lf 25677346447)) (node (lf 16793233949) (lf 29966245896) (lf 16793233949) (lf 16793233949)) (node (lf 120551) (lf 6626088192068620) (lf 120551) (lf 120551)) (node (lf 198933) (lf 16380497272892) (lf 198933) (lf 198933))))) (node (node (node (node (lf 71301) (lf 204069) (lf 71301) (lf 71301)) (node (lf 26147) (lf 21218475036) (lf 26147) (lf 26147)) (node (lf 17062194735) (lf 16795909023756) (lf 17062194735) (lf 17062194735)) (node (lf 26511909) (lf 9019450145661964) (lf 26511909) (lf 26511909))) (node (node (lf 27017941639) (lf 213327) (lf 27017941639) (lf 27017941639)) (node (lf 8199099941) (lf 23126890526) (lf 8199099941) (lf 8199099941)) (node (lf 5948486421909898250) (lf 14526159816742) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 15195741743) (lf 6626913899537428) (lf 15195741743) (lf 15195741743))) (node (node (lf 10877042234502) (lf 215423) (lf 10877042234502) (lf 10877042234502)) (node (lf 10699422554935312) (lf 47212590) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 109267) (lf 28371361860) (lf 109267) (lf 109267)) (node (lf 66448053) (lf 9023988852385828) (lf 66448053) (lf 66448053))) (node (node (lf 28635900549) (lf 14038120544272) (lf 28635900549) (lf 28635900549)) (node (lf 93751) (lf 33875359816) (lf 93751) (lf 93751)) (node (lf 114331) (lf 8175024672367624) (lf 114331) (lf 114331)) (node (lf 6885977045520137278) (lf 9019454977500208) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 5509637) (lf 210223) (lf 5509637) (lf 5509637)) (node (lf 30781295237) (lf 16515789248540) (lf 30781295237) (lf 30781295237)) (node (lf 11428729413) (lf 29967818766) (lf 11428729413) (lf 11428729413)) (node (lf 64872167) (lf 17611010121740) (lf 64872167) (lf 64872167))) (node (node (lf 40704651) (lf 221531) (lf 40704651) (lf 40704651)) (node (lf 23801976485) (lf 32253730846) (lf 23801976485) (lf 23801976485)) (node (lf 27567950477) (lf 14526160865322) (lf 27567950477) (lf 27567950477)) (node (lf 17486886587598) (lf 6203878945082404) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 10884489743) (lf 34332) (lf 10884489743) (lf 10884489743)) (node (lf 5514450355327091730) (lf 27405621294) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8600133718083732) (lf 5005819820644360) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 64874167) (lf 8175028698899494) (lf 64874167) (lf 64874167))) (node (node (lf 48053911) (lf 26881331216) (lf 48053911) (lf 48053911)) (node (lf 8668436843023510) (lf 34146942036) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 24418845) (lf 16373517950984) (lf 24418845) (lf 24418845)) (node (lf 67501821) (lf 16378886660144) (lf 67501821) (lf 67501821)))) (node (node (node (lf 43330181) (lf 220469) (lf 43330181) (lf 43330181)) (node (lf 30913938566) (lf 29724) (lf 30913938566) (lf 30913938566)) (node (lf 20746823) (lf 15349983509524) (lf 20746823) (lf 20746823)) (node (lf 32407670473) (lf 12938341545998) (lf 32407670473) (lf 32407670473))) (node (node (lf 4830535840238408708) (lf 209257) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 8468586027) (lf 52465704) (lf 8468586027) (lf 8468586027)) (node (lf 6020685853350202382) (lf 16795918460976) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 6633810031208865840) (lf 6626778608066596) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 19498866824) (lf 51210292) (lf 19498866824) (lf 19498866824)) (node (lf 15719492147) (lf 32259498036) (lf 15719492147) (lf 15719492147)) (node (lf 114375) (lf 10188757149704) (lf 114375) (lf 114375)) (node (lf 17625267687640) (lf 16377544482854) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 41760403) (lf 17336668045328) (lf 41760403) (lf 41760403)) (node (lf 5660817894048293930) (lf 14521856968712) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 58981) (lf 8172963624921100) (lf 58981) (lf 58981)) (node (lf 200969) (lf 8598067411450930) (lf 200969) (lf 200969)))) (node (node (node (lf 52252295) (lf 209815) (lf 52252295) (lf 52252295)) (node (lf 7931188747) (lf 16520084232220) (lf 7931188747) (lf 7931188747)) (node (lf 5912387942937561096) (lf 14526159292452) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 61707947) (lf 6696458010512404) (lf 61707947) (lf 61707947))) (node (node (lf 6312697355) (lf 219505) (lf 6312697355) (lf 6312697355)) (node (lf 14914706983) (lf 24204306476) (lf 14914706983) (lf 14914706983)) (node (lf 15192072783) (lf 15971287879740) (lf 15192072783) (lf 15192072783)) (node (lf 8813030826419378) (lf 8386821859342372) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 7121154581) (lf 99936) (lf 7121154581) (lf 7121154581)) (node (lf 64318131) (lf 34139077686) (lf 64318131) (lf 64318131)) (node (lf 111305) (lf 8385306272746504) (lf 111305) (lf 111305)) (node (lf 34023008957) (lf 8175716430542890) (lf 34023008957) (lf 34023008957))) (node (node (lf 15281266963598) (lf 24467500056) (lf 15281266963598) (lf 15281266963598)) (node (lf 5696916990821685276) (lf 16795907975176) (lf 5696916990821685276) (lf 5696916990821685276)) (node (lf 124651) (lf 8385306809617420) (lf 124651) (lf 124651)) (node (lf 213273) (lf 9023167439884348) (lf 213273) (lf 213273))))) (node (node (node (node (lf 71303) (lf 200999) (lf 71303) (lf 71303)) (node (lf 91811) (lf 24441802780) (lf 91811) (lf 91811)) (node (lf 50162846) (lf 14521858541582) (lf 50162846) (lf 50162846)) (node (lf 64342725) (lf 8175712404011020) (lf 64342725) (lf 64342725))) (node (node (lf 27017945737) (lf 201041) (lf 27017945737) (lf 27017945737)) (node (lf 16013867) (lf 14589757512734) (lf 16013867) (lf 16013867)) (node (lf 61710027) (lf 16383598976038) (lf 61710027) (lf 61710027)) (node (lf 34288819947) (lf 6909076073117716) (lf 34288819947) (lf 34288819947))) (node (node (lf 14177456430726) (lf 83523) (lf 14177456430726) (lf 14177456430726)) (node (lf 32392960657) (lf 29742) (lf 32392960657) (lf 32392960657)) (node (lf 109141) (lf 17620557430852) (lf 109141) (lf 109141)) (node (lf 34021427925) (lf 6696735304340518) (lf 34021427925) (lf 34021427925))) (node (node (lf 7471476828873860) (lf 21244165136) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 10915272581735446) (lf 53526604) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 128715) (lf 12937536239624) (lf 128715) (lf 128715)) (node (lf 34291441343) (lf 8175717235849264) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 9705989) (lf 201009) (lf 9705989) (lf 9705989)) (node (lf 15691169481860) (lf 25189404) (lf 15691169481860) (lf 15691169481860)) (node (lf 28642218693) (lf 16795909548046) (lf 28642218693) (lf 28642218693)) (node (lf 60657319) (lf 9023573314296844) (lf 60657319) (lf 60657319))) (node (node (lf 44906123) (lf 215393) (lf 44906123) (lf 44906123)) (node (lf 23264578189) (lf 45111336) (lf 23264578189) (lf 23264578189)) (node (lf 27567687820) (lf 16385210637354) (lf 27567687820) (lf 27567687820)) (node (lf 29679185) (lf 11429465836580) (lf 29679185) (lf 29679185))) (node (node (lf 12853773) (lf 51199006) (lf 12853773) (lf 12853773)) (node (lf 24609384083) (lf 28479367214) (lf 24609384083) (lf 24609384083)) (node (lf 42567) (lf 6905775927597064) (lf 42567) (lf 42567)) (node (lf 126709) (lf 12941562771494) (lf 126709) (lf 126709))) (node (node (lf 9857674860046344) (lf 37797904) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 92825) (lf 33885845616) (lf 92825) (lf 92825)) (node (lf 66435789) (lf 9023160460562440) (lf 66435789) (lf 66435789)) (node (lf 34560669936) (lf 8600953361059888) (lf 34560669936) (lf 34560669936)))) (node (node (node (lf 69127) (lf 217399) (lf 69127) (lf 69127)) (node (lf 5513169417) (lf 52465692) (lf 5513169417) (lf 5513169417)) (node (lf 60661447) (lf 16383594257428) (lf 60661447) (lf 60661447)) (node (lf 61197001) (lf 13488097363982) (lf 61197001) (lf 61197001))) (node (node (lf 27560057483) (lf 204141) (lf 27560057483) (lf 27560057483)) (node (lf 6589009423) (lf 49192) (lf 6589009423) (lf 6589009423)) (node (lf 16385086166214) (lf 12943177316402) (lf 16385086166214) (lf 16385086166214)) (node (lf 34557252273) (lf 8174890991509540) (lf 34557252273) (lf 34557252273))) (node (node (lf 23660402824) (lf 83514) (lf 23660402824) (lf 23660402824)) (node (lf 8201194005) (lf 8881054487193652) (lf 8201194005) (lf 8201194005)) (node (lf 102039) (lf 6274106492733448) (lf 102039) (lf 102039)) (node (lf 33355323) (lf 9023164487094310) (lf 33355323) (lf 33355323))) (node (node (lf 7612941) (lf 20426274840) (lf 7612941) (lf 7612941)) (node (lf 8202775085) (lf 14522662278152) (lf 8202775085) (lf 8202775085)) (node (lf 58987) (lf 6203738284902412) (lf 58987) (lf 58987)) (node (lf 198925) (lf 9023990731434034) (lf 198925) (lf 198925)))) (node (node (node (lf 5509489161) (lf 202053) (lf 5509489161) (lf 5509489161)) (node (lf 5372023466279846922) (lf 16520352668700) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 31325523593) (lf 16383598451748) (lf 31325523593) (lf 31325523593)) (node (lf 32825933) (lf 6204151675507732) (lf 32825933) (lf 32825933))) (node (node (lf 10615528971) (lf 207221) (lf 10615528971) (lf 10615528971)) (node (lf 5444222897855679502) (lf 26888671276) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 15187876425) (lf 17617452574268) (lf 15187876425) (lf 15187876425)) (node (lf 16807938645) (lf 8175853064191012) (lf 16807938645) (lf 16807938645))) (node (node (lf 11416119813) (lf 66668158) (lf 11416119813) (lf 11416119813)) (node (lf 32930883221) (lf 55617594) (lf 32930883221) (lf 32930883221)) (node (lf 63051) (lf 6696731277808648) (lf 63051) (lf 63051)) (node (lf 17626208790748) (lf 13491855460394) (lf 17626208790748) (lf 17626208790748))) (node (node (lf 8141329) (lf 27688737816) (lf 8141329) (lf 8141329)) (node (lf 66157236) (lf 15346491738124) (lf 66157236) (lf 66157236)) (node (lf 124579) (lf 6696731814679564) (lf 124579) (lf 124579)) (node (lf 211229) (lf 8176268870715454) (lf 211229) (lf 211229))))) (node (node (node (node (lf 75403) (lf 219433) (lf 75403) (lf 75403)) (node (lf 13569905189) (lf 25186332) (lf 13569905189) (lf 13569905189)) (node (lf 34141465758) (lf 15347297571854) (lf 34141465758) (lf 34141465758)) (node (lf 118375) (lf 13075512065036) (lf 118375) (lf 118375))) (node (node (lf 13764334260870) (lf 212309) (lf 13764334260870) (lf 13764334260870)) (node (lf 12868133) (lf 24469072926) (lf 12868133) (lf 12868133)) (node (lf 20223557) (lf 17620549566502) (lf 20223557) (lf 20223557)) (node (lf 34288819919) (lf 9020138414176276) (lf 34288819919) (lf 34288819919))) (node (node (lf 4464141) (lf 39863832) (lf 4464141) (lf 4464141)) (node (lf 63005328) (lf 54041646) (lf 63005328) (lf 63005328)) (node (lf 6128983214411523092) (lf 34418262096) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33353319) (lf 6626778876502054) (lf 33353319) (lf 33353319))) (node (node (lf 14433815) (lf 17336668016656) (lf 14433815) (lf 14433815)) (node (lf 48064151) (lf 28508203086) (lf 48064151) (lf 48064151)) (node (lf 113245) (lf 9020136803563528) (lf 113245) (lf 113245)) (node (lf 9024756338244798) (lf 13080343903280) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 18106885) (lf 197939) (lf 18106885) (lf 18106885)) (node (lf 7394315783) (lf 14042952394780) (lf 7394315783) (lf 7394315783)) (node (lf 28641168005) (lf 14521860114452) (lf 28641168005) (lf 28641168005)) (node (lf 14119899689) (lf 8174063404992526) (lf 14119899689) (lf 14119899689))) (node (node (lf 6047408653) (lf 221537) (lf 6047408653) (lf 6047408653)) (node (lf 25412586125) (lf 25189416) (lf 25412586125) (lf 25412586125)) (node (lf 106063) (lf 14525088692272) (lf 106063) (lf 106063)) (node (lf 15195755057) (lf 6204153822991396) (lf 15195755057) (lf 15195755057))) (node (node (lf 21242377) (lf 42778664) (lf 21242377) (lf 21242377)) (node (lf 12531150963858) (lf 24474840116) (lf 12531150963858) (lf 12531150963858)) (node (lf 111315) (lf 6202225919532040) (lf 111315) (lf 111315)) (node (lf 131829) (lf 9020140830095398) (lf 131829) (lf 131829))) (node (node (lf 40184457) (lf 7191375148781584) (lf 40184457) (lf 40184457)) (node (lf 8202774059) (lf 8458432923343948) (lf 8202774059) (lf 8202774059)) (node (lf 48671) (lf 6202226456402956) (lf 48671) (lf 48671)) (node (lf 201987) (lf 12943173384242) (lf 201987) (lf 201987)))) (node (node (node (lf 37556871) (lf 215355) (lf 37556871) (lf 37556871)) (node (lf 14103629321) (lf 49180) (lf 14103629321) (lf 14103629321)) (node (lf 102985) (lf 14522669618212) (lf 102985) (lf 102985)) (node (lf 56939) (lf 6696320571557908) (lf 56939) (lf 56939))) (node (node (lf 27560057477) (lf 201071) (lf 27560057477) (lf 27560057477)) (node (lf 14911036943) (lf 14045636759592) (lf 14911036943) (lf 14911036943)) (node (lf 8389164117101710) (lf 15971285258290) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34423037104) (lf 12254099563556) (lf 34423037104) (lf 34423037104))) (node (node (lf 40708755) (lf 53560908) (lf 40708755) (lf 40708755)) (node (lf 10840916898629652) (lf 17479207777334) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 23374409) (lf 8174062599686152) (lf 23374409) (lf 23374409)) (node (lf 66451179) (lf 6697148158074922) (lf 66451179) (lf 66451179))) (node (node (lf 5119330265992800268) (lf 14039194292248) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 16793237037) (lf 15349711927304) (lf 16793237037) (lf 16793237037)) (node (lf 120549) (lf 8174063136557068) (lf 120549) (lf 120549)) (node (lf 206093) (lf 8176268602279996) (lf 206093) (lf 206093)))) (node (node (node (lf 4757210232804084740) (lf 211273) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 16103487915146) (lf 33855422492) (lf 16103487915146) (lf 16103487915146)) (node (lf 15971962424516) (lf 15347303863334) (lf 15971962424516) (lf 15971962424516)) (node (lf 12815647715674156) (lf 6626776460582932) (lf 12815647715674156) (lf 12815647715674156))) (node (node (lf 4866635141830415366) (lf 201607) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 15179472429) (lf 45137964) (lf 15179472429) (lf 15179472429)) (node (lf 15187876369) (lf 25523167294) (lf 15187876369) (lf 15187876369)) (node (lf 6705727163172169780) (lf 8176265381054500) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 4974933053048890372) (lf 17349571573872) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 47532693) (lf 66649146) (lf 47532693) (lf 47532693)) (node (lf 114397) (lf 8385581150655496) (lf 114397) (lf 114397)) (node (lf 17419646122172) (lf 17615036653610) (lf 17419646122172) (lf 17419646122172))) (node (node (lf 7614993) (lf 33862776856) (lf 7614993) (lf 7614993)) (node (lf 97855) (lf 14525079255052) (lf 97855) (lf 97855)) (node (lf 30724709) (lf 6274931663331340) (lf 30724709) (lf 30724709)) (node (lf 220445) (lf 9023992342046782) (lf 220445) (lf 220445)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11a4fbf30c84621088fbe163809655cc70211c4fbf6bd8cc21188fbe3e3841a1c3857e83c9a726d5814e2558c0e505db4e13b4f8f6bd84626c2a07e1688f8e0349a8d3e3daf61189b0a108a07e169849e3199b5d117d572142845e3e39b61117c692108845e11c809e6a7809669c80560089572142a0f26d58846833846230586aa1ad9b1a6cb867e15aa0da6bda0ea053895613ba086820445f55c850a833a0de10894166bd845e69c857e6cb877e8409b19117d57214294166bd84626c28c2a6d68d8a30c9b6283a845e2fd8bba1a4a0f26d58846833842201c814e2558d0246891aa3dd8f8241190ee13b886a81f8a2e28c849e6a7a0fb00c833155cc6921189b0a1088466025a0fa55c61031a4877a6d187361a0867e37482c26d886b66a751b726a8ab53e4cf9246d60ff47e9029833c41a6bd86925058422142a0ce11954173e395725059b61837c6921189b0a108a0de1428466025a0fb1529a7183dce866d660df1a4a0f26d588461088f8e6d88c0a83a95725059af6837847201580960279a726a7814e255a08282184f1837cf8e6d895725059af683a8c0a1a4a0f26d584626c284222f08c2a6d68d8a83d9a7215f9b2e1a786b63b59b1a6a7a03a80991a28368f76411a0dd83dc14e2559b4e13c60f310880a630d847183bcc0a2118072255886a37c8d0555ccf8e6d886921189b0a108a09a11a84666d58bba30a801a025809e6d69a7225b9a9e25586aa55c9b1a1ce84a583acf8e6d886921088cba3309af6505846600784fd505c6921189b0a108856a15b9b2e69c869e1ad9b1a6a7809e11c8bc230a8c368099b5a6d5896e1ce87362559ad65059b453e3c692118842230c846a11c80220158096029809e69c9b5625b9a9e3ef8f8e3309af615a9b2e1a687f66c6541712e85aa55e4fbf6c28d8a3649b5a39e9b653e3cc0e25588461a484621088d0246a91b23e08f8e43b8fbe21a82f20ba819e0539af615a9b2e1a69b1a37486863a18e7e1da8dc650560e74688d0140ccf8240c518f2ed8f9246360e321480d626a8c6222e60df1428fcd836daf66c2a07e16787566d160d740a91fa41a60d300f8689833c09669c84621529b093f3ccc213a44633f38461412d1fe412497b108a0ca11b8bba2ef8979832c01a007849e2f384fd831c2b619760c30ee814e14a87d613990cb82190c982fe0863eb60bb21380a630d888d827c84e0298c362244fdb3e38fd9821d1fa411508340b91fe420400f107800e02b86661c784a125ec49e00b84fd25bc97a2c1896d3f3c42215c85761579b2e69c9af6827a0866d58c363f3847182dc92a25c4fcf8219b5630d85726cb857669c855e6bda09e330850a1a486fe6a78fce1b59b1982cc19e82bd1b282ad1623ef4fcf01a83ba213814e106877e0ad84f24118f763eb8fce06782fe24e8a2e225608715d9a721579af60538cc210685726cb850a303895601ca08682a9b1a1df84f24118f763eb91a20678d060ee8ed66a787166d860ab01c88461b986ea6a79b620ee8a32067886a829cfb6828d1f243b608715d9a7201c8956303884615c9b2e1579af6827814e330841a142842211c8bc230c9b623b58d0646891aa3dd8f8241190ee13c886a1df8a326c6a0866a7609f0538cc2106850a108802201580a6115809e6d59a9e2118c0e25583ba0678fae3ed8f763e0904643b84f221a877e28c9b1a6d887f73748689118c4228269b56827801e01580960279a726a7846211a86921b587021bc9b1a6d89b2e10782b63738a320ee82fe3f38f7641f866a1df84f66bd44630279a9e0259a72015801e21184222ef8bf630c84626d8895628c886a43b8f823ed91aa13f9af6330814e14c819e34183ba3b287f66cb609f8269b56108846611b86921bf86d61c086f22ef8bf66a79b1a6d89b2e0ad8a321078dce3b58dfe4788f7641f866a1df84fa6bd609b10880a630d846d825d1aa824d1f2406608f3048076114608b337817214060870b0868955cdad612e9571820cfae439819e0bc8869461cf824618bb5731ccd613f5b4f3409aff41191fa468422f10680ba171848908ac22a00b822d6bbdaba6cb86ae6a75a936a49cc61ad9dd96a4c6b21ae9d356a1c0b6311848969eda8669e9a921739afd69ec5e61749a796a1daee6a185d66d3607f6b59b0a1669af581ec4ba12a9abd811cb8281160770588566070607323c88e62ad580b3358d51601d8066028ab581bcf32355606b33684fd819cb8620f98d9815e056352606380c83e6817c3a2014491322988aa12949072448a86241605b2138a4a30b8895815ccd23338b39814d16a325d20644f4c933258b96324604f45091f63fd512b24689593e5cf9644a604b2e088a224889b1811c8a226e60432488965356ccd61414d573568bce355603f402917a489512f0e587b21e84a17231886228590ea47f912d80eccc233f60373108cca34a60330d4839e0f9602f6d78d726c2602b05781662ce60270b08685808c412112601f02481c5) (ReplayFast.packedGroup 6 0x6cb9b6201d8536110901a47c91aa84c9af6816877a6d1845e6ae8c1a6c285363b5a03a80b8d928469b6584cc45e6ae84126c29b2e14d8076110901a47c91aa306a1323358ed680b61331179aba1049b0a6cb853601d844240691f23eda13269c83ba8429a8e05a85961406133058850580bdb5e80ba12f32f8cfd842c14a090818d4bdd04640a842e1179aba104871e4bd84822e98c4a00280ba6d79a8e84284ee6bda11f335816a141610b10b845e6ae850a14e850e69c9af683bc16213d541710b941619f605b411902a13a84e62e9800a12254176c2842e1179aba104803e008804e0b182c26a7807650586822f08bde3728dd63749b6230686ba113901a40791f247191aa47aa05a83b9b2e8428dfe845ceca1fb610b1179aba30697ca5f38a2e28c9b56224889681c893a6d68d8a34060ef1179aba1ae8c1a3b5a10a341605b1179aba142850e1409af5505c03e10b8cba33085066bd52f71179aba104871e1ce9ad612a8485128d0121179aba01b841250584a26b591a243990121179aba01b97ca5f386923308c1280884b26d692f66d886a61aea0ee6c69a9e6d5884e30980a239d8e926d98ece341893a223a0721cf961b0dd87714bddad61179aba404806e304a02212ca0f5465cad22ad44a3404845e6ae806e5f297ce10991966d68c5a4bd9b1a58686923a19b621ae9a9e1ce84a280980da0378dd63a68ab55ade07232d561b1179aba104941730484514bdd1966d690121179aba01b8412505845230692f5505d1966d6845e6ae86a64bdce866d8519710991a24048fae053845e6ae806e1048c0680884521319b0a4bd8d663589b5e319863e12682361ce81966c6893a25591966d552f73308692109845e6ae97ca5f38d0233f941624e9b564659b1a1ce87722b992f66d886ba3b39a9e6d9a0260dd8e722f48ab64bfc0de12852f71ce84263748e6e1a180320b184a2478cc6e2ad51971179aba1a886a66a79b6241fc0a28164feb47c91953ecd1fe3ec4fd33b58d053efd04e40c822d187c26e1874f733dc80153e6c2421874f7b3de80153e3cd7e3224f8747c91a9118c09610884613e0c8463058a3221a44631bc8475117c45e1189b0a152854669c9b2e380c6f2836445f3ef9b623e39b2e380805602580a60279a726d59a9e3b5845d3ddd1fa41f445f0ee845e1189b0a1f88a3243390d23e08f863f48fba0bf80128434f033e68fe9380cf8e6cb8fbe6d8845e1189b0a1088f026a78c0a3b58e026d98ef236492f61b59b1a1078dce0ad91e23dd907e19a877e6bd961a11b856e69c83ba01a87e257590da3e492fd586cc2a1168dc658652f710884725ad8c2a3714e033ef9b623e39b2e3b58c0a3c09a9e11784626c284224bd8bae3739b1a1b5a0f211c9b5630a8a326d68d8a33f91aa3e091e638052f73ef9b623e39b2e3b58c0a3c09a9e11784626c284224bd9b1a1b5a0f211984726d58c2a28c807a8379b5a37f895636291e669c8f8215b91aa80e9af54bdd2f63ef9b623e39b2e3b58c0a3c09a9e11784626c2841e19182b64788f7641f866a19987761c79b468458c2a30d9b5a6d58d8a211a12a6d7a11b3ca8831845cf8e6cb845e3c09a9e0ad841e19191e23dd907e19a877e6bd8fbe6d88ed6302842211b856e69c83ba01a95d628b8a326d5884e2258b6e3bfa1032cb8971575cdfe0bf91ef3f691ed4bfcf026a78fbe6d88a2e28c9b5621392fd478cfbe6d88f8e6cb8ed63028f026a7845e46891e237f8a2e28c9b562138c364bfc89624ea1014bed08647c904d4bdcf026a78f8e6cb8fbe6d8845e1189b0a3028ed68468e926d68d8a84592fa58692f657592fe1b5845a12e9b1a6b58dce0ada12a6d7a11e41f8f7646891e2342a10b37f893a842611f319845e108a11e199612b32f8c42849ccfe848cbb646891fa460611b3c08fbe6d88f8e6cb8ed66a7845e84586d66c682b6846611f1c78499846cdce1078ed630287663d98df64788f7641f866a1dd88326d161176a78fbe6d8845e5f2a0f26d58a325ab8e962964f033e39b2e3ef9b62117846210886fe11c8c2a6d68ed63c08dc63da96a13c0c4626c28d8a8454ef33bc8b0a3c061171bf845e5a761130ed87d5843c26e063610b28b8a322259b55841c84e22561032138fbe6d88f8e6cb8ed630284626c284225f28d063428cba3588d8a80b9b5a3138bf23928dde3b08d4d83acc4e32d60df211886a37fa08343c95e347191e951fe0824694f8f1bc8fbe6d8845e1189b0a83c9b56305947e30a9b5a362a0da69c896e25595e215a9af63e39415836c422025857e1195417330841a0538956505547f3ef9b6283c9b563058846108846a11c856a15f80560279af63e39a726a7841a0538cc22558a3213b886a41191fa4394fbf1088c323ef947e6cb870e15a8469833c0d2127608347f906d55cc496126802e2f3850551fcfbe6d3856e30c842255c9a7211780a6115809e6d5896e6a789560ee947d6d3cc321089b4d3efcc321088fbe6d3c702)) (q (ReplayFast.packedGroup 6 0x41861f710093cd0c6ca1e0c6430f0c7830e01461f32488b3987bc7b63b661eb048811601461e71e890a7429a1e348190b9877ca1a2178a35853cea685350a348590a1876ce5a3988bf1295cada29561d748891274769125874ce362da8ef5873c64a44b431b0c68a55872cac62808b91871c21281261c33168cb586fcca62fca1bb3af8eed86dcc2a11a61b30e7805186bcb6a295500f438900d86acbbe32d61a72cd8ef5868c6b2772619f1cb90ab47d90a9866d16e3f8d1f63f861973948e4a2fc51e747c91e5864cd3e26b618f3b18ec22fc618b2898ec237761871759f31860c21226c617f2878b66295617b2878a55293c86e29361772878a4d45dd17a45d61730b0867d85bc35a050c8aa2ad413f04f801a0506133329a13185ac64a7e34e0f3838e262fc61673d98e4e2e18e063858eb63cda16334b8d362fc615f0e882020f550b343890b1856d166855d21648461532db8ef9853cb7a39088223c4614b228890d480d206480520b482a14228f51434508eda47d920944fd13e851d206440614347d914184fd2064864fdf44f92063f7613b3138f3584cce4e2e18c9a2fc8ec634b8f3584bce063858bf1402d17a4024ff34818ff184ac3a20f6444b01f8449847cb6621b8a51731c162731611b3358d4d4bfce663ce4bff2ff8c8931bc42631b92fd372c42684687522ad8c6e372611b109849a478ce5247861172f98bce031849d3f9d17a3f960f705881c183bcf764044f0b1a4a11535dcf0a35d8d2580ac28e07041d705b8b39073c1ce00781d56b5cade2ad57cf0b083211bbc42e1bb51eb33285d605584ed43dcc5a83350d30338ab5433d1c6434504710193a51bbc2c21bb87f540ac15617184ed406c42e1d58499372c0de1274beb05a84fd225c0a20cc47df211895621a44a310b86de3748685121d16243d43a783f9011013c4b26b540130e9842e1179aba104801201384861a0867e2f08bea3728dd200882c26d89a9e30680761ae8452406901e47c91c646a91ea1289b2e1fa87ee1588eca6bd8dfe3308a2e28c8d0684c9b55128c45e6ae801210b84861a08dd26d8867e0b09a9e1ae804e80a448701380120e9845e6ae84121cd873a6d19ad612187ea15e856269c9af61708cc205384a282184ed121c73a6b587366d1871e013801210b845e6ae9b2e1f79b621fd803e0b09a9e6bb807683d845e6ae84123018c4612c845212191fa40447df6cb87366d1804e00483a61179aba1ac947a6cb845e6ae86b25a095de1de9af615983b669c45030248321121c45e6ae841240a904612182fe1779af63569b5d013c012142804e1fa9b2d013c45e1549ab9004c45e6ae86d26cb85521179aba1b79b6230686da6a780761b49b2e1a483a610b8412114901247e902a411a12a004804e1a3871e1cd873a6d19ad60bf9af6124c56683b42ff170877a13a84e62e9800a124404f1179aba1048c1a1a48076114901e4718fd610b82b20b2866e01383b20bf404f013802200f97ca5f38a2e28c9b561409af60ec87dd140c566140a08a2ef8cda22589622ce47df28c9b561179aba1048c1a01d845240691f243391aa84b8c266d68ed680e87de8478d821de9b5e6d9a11a6d1612f28c9b5628b804e008845e6ae8c1a225893a3b58a473308d05004e12a1179aba10486de6d88c1a1a486da6a78076114901e4718fd640691f246a86d26cb842e5f297ce69c83ba2919ad600484b26d687661a3802201382b20b182fe28b8a326d5a12e309889281ca1373148bf184bcbbe84ba13324e8895004da721b69a9e1b49b2e0eea12a1179aba10486de6d88c1a1a48076114901a47c8fb60e9842e004a132141803e1d9868d84cda726bd814e0638236117a135004da721b69a9e1b49b2e0eea12a1179aba10486de6d88c1a1a48076114901e4718fd640691f23ed91aa40491fa40a83a684b893a004818e08da13184dc59218c613332e845e6ae8c1a3b58cfe123cd6218f40132f88bbe1179aba01d842e104800a004814e0bf9af628b8a323359b566d788963128022123871e1a3612f32e845e6ae8c1a3f4612b1b79b621a486da6a786d280a9b2d140c566140611f359a12d81fcd6684a602f22a805180acdca1179aba1048c1a01d845240791c647a8ed637d5417053819d4bdc84628c88650e9db0a1179aba0e984aa6b5873a10b84c66d68c5a12643a70e9873a10b8a462f48499291c42e1ce868e00c8495111c3ba84243a76c2842e6b583a616ba07e16c9a8e8479b5d0e9db0a10b845e6ae84125f297ce4bd91fa40484466cb86d2505a02e112805601f807601b9b566a79a7221382c20c883320e08376291a05a2f08dda375a02a2ad805222a80d6223895e2ce83a619f87360f8605b0b0868b10b868980bc45e3049ab9505c45e14f9ab9111c42e1179aba10487aa14d94166d886de3748c12111844a6bb805601fa0260b09b56292876a0cb54171048c1a1ac84454bddad66c2842e1179aba10492f650586921b686d21b79a9e) (ReplayFast.packedGroup 6 0x12244ef10684ed139c41a13944f310684f113ac41a13a48632118861219c846219486b2118869114c41211449932dd899128fca1a28f4a372868a35290ca1a2904b932dc8b912dfcb7a3c443cb2df83c93c5cb7a3c54f0f2de8f0d3c7cb7a3c7499f2dd899d266cb76266498f2dd898d265cb76265444f104844d110c41211050c743890c5410d0e2410509f438909d453d17a4534ffb45e8ff9442d17a442401747c80153e8d1f23e84f7b47f8f7943ad1fe43a501747f9015458d1fe469509747d90953dfd2063df51174819115443d21644350b748590b5417d21641750df43791c9457d0de46750fb43790f9247d162247513745891353f1d1623f14fa74588fa53f5d1c63f54bb747e8bb53dcd1fa3dc515b47e91b92edd1822ed51574628bb52bed15e2be51534558af9453d15a2be510f4538af93dfd1522be491f443891d005cf7e005615f2dca1c9293cad22d98a4d84ec3460f64f1b2de8f194a1cb864a1612b2b8a1f5833cb8a84a608b10ba1713e0c07a3e051eb10691e92fac42a2fa606b109a0cd731c42a73147f710b87f5244c426244603310aa069356c42a3564477108847511cc42211c48872138885224c84e2244ddf2898ddd0b3ca2a0b3446b108846911bc42211b44671088465129c42612944f710a84f5127c426127449b1098499125c4261254a5f2878a5d294ca1e2944a5b2878a5924dc85624d488b2138889809c15e807488f213888d26ccb8226c48bb21488b9141c42a1415b1b10a84f913fc42a13f49b72e089b526bcb8226b49bb2e089b926fcb8226f4f472e18f453cdcb863cd4f3f2e18f3d6aec45e6ae40130049b191a3c42e1a3468710b868519fc42e19f468310b8681582c42e80943e32e283e10f5cb8a0f543db2e283d93cecb863ce4f432e18f41581ceb68845603396a18943dc42643d55ff10aa08925ec55e25e55f72e2a03157cc3420e243e72e283e557bc8a62ad55eb28c836d579c0320cb55df2488971576cade3da951f32c8e9d4f3d20a01443df2e283dd4d1c08204c5287398a1394a0cb822288ab543bd5fe43b8ad628795f258192824a1840210183f24f393465478b8a0d1920a1db876a57687fa57795e657b87ce87d830a0c5805285b8e723938e4a582868257a8f5285a55db10093ce2dc95f25818b621db876a57795e61f395f65808f5a872916657a92160e58eaa19290b61e8880257655f757c960610093ce1db95de1f3876a57987fa0fc951e0d18b8a101934643b8ad62878b6255b95da372847a57da25a57ecb8e79b55f72b18f4a3d9960a3a995f5482cb8a85751d328c999d451cdf248250ef47495fa57c960645195fd3e1cf8643b51472ae8ade2868b6210084060fc93ce4d1951e87d876a0b495e61db95de1f38df228f914645e909a1b1864a57a51d389c95f9441cd9e4749105482ca1a2d887ce4826147227912a236a146445627357f840289c627730a8cb589cd3ce57b95f289c520b3b682f2482625b67c95da55b876a37295e688dc47a79f55f757a8b72582a25a88d95f62748d222e4a15a3c56273581876e57782f289c87ce2868abe2d88a3e451917a42686c61da95ea19295e589ccdf21db95dd44fd13e235626f080a26b0828051899c6f61dc626327491d986dc42286d625f3af8eba2fc624f2c38b363bf621747d91053ffd0e23ff61f70d1812e0e2613f1bd87e97c1ce1238ca161484d2162de92123c4508747c908557cd5fe87d95fe84f8eb63d795f28938b8639392fe885956e58095da181863657983462b995ea4a0a25e04b838a1dba1721fa95de1ec864a7c1625f55b95e6576847a580860618d95ee280a2576639e4631b8ab584fd60a57f95ea57ca13e580623f3ab8b7a2028e423c4613f3d5876a1db95e65778e4286ca23e42ee13e42e55f34a0928689595f257f62573daa1661db87ea3bc55f3101934657ca24d86cceae202a1cd57cc3462e28ae64a0928657c8cb204b8906243876a0e280a222a883284aa1b20f655f3895834657b95f21da95e657a960a88d83462e2928255b95da20c847a0f89e860828495896c3462e2821289483e1895c3462e28b0e0f6a2531da8831893c3f2547624b2e18d3e3cd8f3e399882d860cb8a228a1814bfcb8a20a92fd891cb8a34f82123cd8aaa26e624344690fd88fceae2dea2363c455f32e292824a189ea27495f257d821224883d626c89720e783a222ca23b06d805128eca1a28e623720495d9476c89e2385063476906217b51d347d91d186bcad686b4f8b00591623e24a572878b6a2956193228a19188ccaae0e25adf45e91456b0db6a6b084b26b7511b485911988bc082070622b207a201889ce4e3d7a166888ce9e862a13186bca1e86b4a6b29a8a661cc4a4f2878a4d847ca1e847509321c896d1afd20642486bd475d1da475621f3948c9a3a7621b2db8eed885c4064d162132e18f5e3938f3986bce1a86b620f3da8dbd882c9526f362073daa151880c47a1cc61ff17ba1fb48891da))) (q (q (ReplayFast.packedGroup 6 0x2e8c46835c5ae188a0d61224b972e58ba634064ab041a4a743e8fa9928c14e16684ed927cd223c5649b34789de265644f37486858fcc0820a2a3f10dcc0c20dca44d925cad62da8e1a85d649334e88ae26b648f22089658aecb6e8ae648b23d8c260238891921cac62748b91920cac691fcb4a2e4607f2fea07d8adceae8ad647b2778d1691d8f0e2998a762e4a2e22636477488922644991762638a622e464732b681220c5838991bcac6280921191adc021559d9d919db1a141816216564630238c2623d888d917c56e02581d1916d1d645c64572da8b6e841642330b8ef16a8e42213184ba1339aa1908e42213284b26b264239089aa9914c022071560b706960a6e75b1f6c784ca12c9acd6c7de5e12b9b1d913c08604e643790d9bea1499bb190dc53290d644b17084e9911c28e26c6443007803e0c95c2312c84ba7675bef708852e1569bed708ded214c9c2190fc4b212e9da16e6c07601f806e6e6643b30c846990dc5567606433025846590bc6a6755642b76c854a6f164273359b19908c4be757641f00f8331906e1760cc64170248331904cb5e06283bd903cc668bd640b2da8e2e3bb63fb2ab83520d6a3fa26c64072d18b91900cb4627d8b918ffcb4627a8b918fec21601463f7026a3f305681c58fbc09e0298a518fae17685e80a20c855f747884a547ed5f68f983e647e8b3222c89b18f9caae0d689b28f8c93201463df2cc83e5847cad284763db13f8cd636f63d7024809a294626f8eca26e817e3b20f883de0d6a05d8f4e1da3d04edb3aa8ed98f3c15a08963cb2f086818f1d15e409512b0eb91298f0ceae48463bf2cb89658eeca8e2ab89098edc8b208389b18ecc39e0d483d98cee33a21862130e7a2118ebcc8e041a3ab3e991998e9e1b242ea23d8e8c39e2ce636302081c589cc91a2655fab0629b957dec35a89c562319288061ed9f79579c1f68d883c91b1ca3e42686c554ee0167ea86a6782454f8248fb514ac52a579953a7ae854e6f955e7143853a14d9be954ec51e1489c0114ad53a7679bae14a9d7d54ed53a6ea8542760553b14585126ec552700695e5548d52654888262049539548d5222059621549d54620288225495547206880220795458e7c0a2841615b3c6a15a2e4639b3158c522ad63972d08a3d8e4e25e868cc223bc5adf6b7a3928689f8d8e4c69e1a99de56b7de1e6b79fe58d4e3520db638f39092134848b918e2c2120f548432e28b862105a5b3b59a598e1c85e28e638300784fd8dfc15616884e56b7c6967eb50b342c9229426dade426619f88f880a0ce864a390a19e48750a70ce872f192880a390a1b2429872d8ded04a41b63773e48d01484d21245943372db89650cac33600883298dcccb223f636f05a8051344ccc634491558dacea64514bb72ed90e58d9ccd613f63638af89992dfceae2048b7d8d7c16213f635b03193458d5c08e841635303989058d3cd3e26b634b313a18d8adc8128ad63478638f358d0c09611d61ef3aaa1ed8cfd15612188618ced0fa40963373518d422fc63330e882160f5632f22e8ab58cac85a25d632730b8885483c7a2431920d8c8c15a070631f2aa890d8c6c8a226b63178978eed8c4c91a443630f3928ddd8c2cb3225c6307026a30330b88918bfc89e85b627b2d08aba27a885e89e62fb08380518bdc0d212960e72eda0e58bccf5e3ada2ef3938f35896ce4289662eb24889bd8b9cc3684162e344991718b7c9c685b62db32c890e2418aaa41f95d98b5c82a0f662d344992223c662cf026888d8b2cb560ba8df228f62c72cb89753d1ce6620a8f458b0c0320c862bf4499005050c0ce05062bb8978b398adcd1a3c562b3023808225b62af02481c18aac9262fc4673397867237762a72bb8f0d24bc92e34c89ad8a8ccbe2fe8c8e3409162464629f00f83218a6c85a25b629722889b18a4e21e8978ef58a3c92a25a628b22789918a1c08e222436305681d10d5c3620d5628321b896d89fc99a8758f1589eca3a325916a2e4513f2d4885e44f8a39477cf9647762730d48051896cea62df625720c83e1892c176014624724889ad88acd1e26662130d482cd87dc1da26447871e1910d872cf8a45561bf83b8665862c0a630d847585cceb63cd616f246898d85ac0a222361338318195837c92226c60d3346881e3c660cb3098885831c0163ed60c3408a0aa068545322888fd43bd0ee514608f04e80860238a5981ec0860238a51819c362818c0ca2ad5aef220a1756a1c8a62fc43570d58051664d9928955573326a1bd285c8462855217891a249481cc1683742ff10582fd003c42600351ff106a0c147ecb8a81851f7390a22947ccf6684c4d773108d75472c45e6bb51c72e2a065112cc1e11251bb2e2a16d469c42a55c502b10590291f7cc0e1f7519f12da079462c0428345183107a0c545ec4be6a14fcf1068fcd438c42a83244fb10984f93c4c41282344831058481199c41e1994663107866119ac41e19a465f107865d122c416) (ReplayFast.packedGroup 6 0xfc94c5167d3a22e18b8a2a8953216790d612684961b78c5a031883e60f50d743586d616795322a893a22e18b8a20f952e64684ba16c859a6829a0e934995954bcb862e285aa5519522644990a1dd96bd1b7c5ba370996d167d5324358aa216793a259a86922e28afe2a086d61c086fe85e88421b7991a685989e66c84b612e8dce0ad97c2682a48a67e807a28c8c1654b966e0fc95d559acb862e2849a1258c5a031883e1b7983d54cd0d61678b1a2bf87021d88efe5d993b353191c710093fd435c7664e88aa217c90d66318b862e291c612a993220f991a16e86dd471d3a22a890d662e97b247150d7435849a1258c5a03193b263a84ce5e853b313184c295750d71d190d663684c61309a0a95497c12a8cb862e28aa21d9883e43599852a8c59e2e08b1a2e18b8a2bf8aa23558daa3bea5724359a1a6808b8e5d94aa32e28b824ec862e08a8aa261aa4ee54c9a0d2a8c59e2a8a54e2e08b86593950b5dd8d225d24aa32e28b824ec862e08a8d62167850a2e18dae542856695c8b8a2e0822a4358b822a78aa22a98a826159a02601898608f9365542e4ee435995a68298562fe94f380e9afe47a53b39448b1a2bf8efa4ec859e2e08b8653c967a59d8d1659a54f32e19776346976d4eccb862e2a57268390d72e18b8a609a52694d4dc33198499197c7e206385df82a90d5167cb822e1859e1778d563b28f6e939950a95d9a52686997a174a535167d4f2197984e660a5761d9859d1cac0d2125459f67386de16a859e644872a65445df53c85de95d97aa54293b260d97d681a8c5a3198dc160fd7c21339a0960dd7b2686995a166a5795ecc5aa94d53b3177a57654297aa53c93a260d97d65ec93b21635837034876612557d763f9836646550b5ea85de4e8872a05aa50e5429a5a5ec8e7e64e57b312d84ba3a497d55eac5de95d94f24e897aa60f872a05a990294397b212f8e92665583f661994660dc77a609cb862e2a53655088265bf57ab53c9929542d50a12a84b65e8550b5ea84c262e45df53c865e95d9842615950a94d85aa177a4da60d550b615983e167a53553cc65e2e08b8a53c862e08a984e3b58ed261c8e7e61e54f3197a4f22e08b863558eca3db863e939987a69499f60a398260ed94f23488d1a53b54f32e08b8653c8d1e54264e73b2a5829398b8695965833b28f4e93964f33b28b863db863e95e987a67d828e60983b6518465f93ca57654c865e3b28b86960862e3dba57a68665832e08b8a54a963e079934993ce57654c99ce1978b822e1a58265685d66838d5636aa4f1960d9ce14286922a78aa22a98a82157856663698063048ed201b9a1a114a51236a90263589a026838f92254963732f8d0154ce5362e2953258ac812209954154ccb862e295662e08b8607d974d197e576960a58a1979532661465f95da582962865e54cc7661b7cb862e2952254c963658a465f95d93a2673865e64684aa96398d9197e576960995a67393a2142a59268391ea41390861978ed6685465f1a4870263687061b784c6130989e66ca55e0ad877e1c7865d964d9ce4e898c6963ced61c09a15962e58a16d85a2656658b66185ce651658395d81da96085de936a58a64685b6640658b17685ae66165871009461960c76e591a57f51884024f5657b2e1a56d95dcb862e2a5731d9883d95bd6463d4965195ad8d266084aa64465673d6976964eced664e6543316a541958c0c6127655f126849631680c65f5655b0318495955e37a189655303199eb316849d668d9a267a8ece67d5a5b69699f63b3870267a5a5b1c099a33b49a5964aced266858c7161a4d293698c695498ba1319929954c4ba12a98e9631d8c666584b2640654f2c68afe3be652b09b8629666c3a693d45df666a52a16e85dd94ae52a661599b61a9a0e16d99991e1c7821e1654b2b19711951c54e0636543127803a2fc653f0fc951594ec822202954194dcb862e2962e54a881659465330eb818d94bc8065bf45df17985de610872a640652b16f85b2615872a646652720388125596523319849d947c5ce05584ed946c40655665172338c8d944cb1a2e18afe3db8e1e3bf53b32e08b8a05693b1943cb822e2a50b02f8231941ccca13b53b30a293b1940c0be08964ff35fa4fb3108c8d93dc0ba178a4e193cced268664ef2e18b8a20e64eb031805158dc80658d64e72e197725db8f525d864e33128489570d76a0fc94c9548cb862e2952156fd5c657089c656f64df0fc95ad936cb822e1a4d73358c6635764d32e08b863358c4e35764cf05a8d59546d5ae56989c6568541b45790354ecc0be08853a31db93b254693a250f53b32e293b2506551b0faa4cd4eccb8a54684024ec64cf0fc93c14e8c3f64e8551354483f250c64cb3b59445931cc6681a64c301b84411cacb822e2872965bcb822e2859e16d996e61a872b05a80d208c47271ca8a7a1c960a72b78ae604e419301c8862829819192fc06280864bb03780d226c64b78258d0192cc06e80864af)) (q (ReplayFast.packedGroup 6 0x9a8ca029a866cf2b5a17d9b0ccb22414def2aea6c132acde637b9155327ccaa3278bf19b2c92a05d66c725c896e249817283c85919b0cde28e566bf9af935e28397199afca06280937143ccfd643c66bb3479f5d9adc92226d61f32e0a1f19acd0ea46466af1de9ec1238c0f623866ab248a3199a9cb6e25c666f280a66d6d6db5a78084ae7a6667399c92199a8c9de5c3664b3ad8f62992669f0fc92599a6c8ae2ad62d3345a2d285b603f80f83c99a5c0a224062fb2d1a2f9943c9f69435603580a1619a4d122885a6359a3c7ba43b62df8b796c99a2cd1652d66873ad8f628545f073ad8f629919f063cd66830b88a3d99fc0260128321485ceb6485617b85e8a5e2b4a0b9396ce5a3ce667b248a3b599dca0227d970999ce1e21e9666f274974599ac09e0cc479f028879d46bd0ce46b66674379035998cb6e06e95dd997c09e119665b2b8831602a665710b84261d766539168d9d993e422841664b88686fa85466473d8a6433ada21998fd7520fc94b998ec62e165663722789c2236663305e83bd98bc3f252c62030cf881a880662b18b90ed989cd0e8bf662320b8f39987d49e986c4024f866170fc94ad984c33e0f2660f27a9711982d176921622b227a22996bcb5696b660721b8969434c0d6434660302f8051631c096058856e63184fd97fc19697ee0ae34065f745390c18f5cc06114607b19a8b9e114487f034821d02ac87e81ea3d68fb80a997cc17a0a962ff270a2fd97bc9d636765eb06e896d979c86e2b4a02e0468901978c86e24165df06e82ad976e0f216265d705682ad477cd9e4778999205c82220565d339a95ed485cf6248565cf228a34d972dfa275286a277d65c738c8e122fc65c32458f7d96fd0323ed65bb82e858596ddfba2559c2996cc73e2ad602f214a02d96bc2ea45065ab2468111969cfa604165a327281f691e62bf27281f60f2a2be91e659f29ba16d87bc096957520f483a1ed966c4a622b8c6626f6597056a58d964c342014658f02f821d8b9c0a68b9658b9088885960c6fe95ec09e11c46db125849a03691e105cc17214142c30b086da1a1657702f813195ccc3215d9879072c56607265673998f412a0ca822ce62fb24689c6348a4763c641cb05881c9081c2068be51538509151957cc3211c654722c89bd950ceb63be65372e088a246563532168a328d4652f1369ee5949c43677965132298c717bfdfd214b9efd943c9c65d164f33a99211939c8a265464db0318135934c4da1e964af30c8efd928e07a0e2647b347a271917c8522888ab58f8c1a606c805157ccada0c295f17fddf9a75086aa7fd42cf0d082cd769df261549da58e1c46a30c8eed8d6db527fe84ca77d62332a1a2318d3c90e240a2d7309a1054e4c0be020813527fc9fe27d89ca4e462cb486a1e21e841132868b523df410f043800204461d73c6a1d689c61bf0d2811e0e261932cc83d583bcb528e160d7109a541834c4ba92b513f2af913d7aac5169285e4b390a0d175dc3520f5491f212891d6a8cb866a8593b2d099391e7cc2e1e75d73058a45d6dac08a1195aff0d7a2d56b6cac28b25ac32e1a191112c412112449310a84911f7c0721f74f3f26e89b622ca3e1396ce62396a18e8588f3d465ca1e465498f274889e2635aa328888522b99a5b3938ab5686ceae91e5a173878ef1450cdf24508a3d660d9826b084be1329d75683df5a35ca009682cb363be59836da9eaa12b9e0d467daa2660919e75c84c26b65a031a59b1d67ec02a011833607459cf10c855290d59b391985850cdc84e2158335665c84e214812e2b88901661c856214a34d660daa26c39dae12b9e4965ecad6294596f4928402498595b4b0885e4b35953081893226c59473d9a2ed64ecaba2e44af73438c7636d479f29288911e6c79e2bd879964cc16a8d949f34db972e27c971558ac76e58a592b006801e08c58033168c2a11b801a12757ef13d9b1a00798c555acb822e281e207a95695f0d7c260085525fb591b3388bf1644c0ba835517b1059179642e0ee19a59030a5a35963fcbce13f58eb8f18c89636c02607458c72ef846d62ec16213d589f30a987b025846d61cc74661acc5a12658573738669610cc2a60f4fb33ec819560fc08a11b57c315597c1609d82640858372549455609cfa603f580704197d73e990215f0c55a63457b328c94f9583c95658357ab0fe94bd111c06a11157a349b83f249856bf951845158ad62a59ed67a52f83f64e9567b0fa96770fc93f559bcc5a129566b0fc976958acb8a54cd55a50884024ed552f94b9565205c8165ae55231b4875d4e8c3ae842480f33084ed167c59e4e8850a1a486f21bd86d21be880e2e290d75188aa359183f254a480f2e28b8620e8aa21c7880e6369a1662799b2306807637382b686f8451203cb8a58a8b862e2956620396fd2a8cb8a2e1883a2a8954654896dd2a8d8da685989e66c8c1a01d8dce0ad84524048f76199847a6468dc212591a668380d265685d661546df) (ReplayFast.packedGroup 6 0x28e68af2da8e1a3bb64d3204a4d1a2ad13a446a2fd9a0cb5a9a0431f0c780a9a29ce2a9b368a300b81c5a27cd223c7689b38a8319450c812486a1e29344b572d58abe45049373348935a25cc263a7681f2b79281979cb46271a81d0c3e8922cc8b0e847a6068a382be9d081aa979830da24cb322c3887606d89699c5cade243657b30ca5797bbcc029c54ba783fa08608b8ba640a5cb37b79e721719ca172bdcae75b84be6d65caf10c84ca6d65a8f72c9a8e2329cad6bddeee2329af5a23c8ca77e688b2d9886e2596887a048db1a20dfe27b985ca79f687f4db8f524de687b180a77117bc60634785ed14ac52a16090eda1ddaa24bc687305781c5a1bc0360108225a1aca261a268670d183d5a18cbde1a3685f092823e699419323281916dfc34a81856bf1558c125af5a7f69f82626df685b0d3834620b4c53314a39a81ca8572b588916b5ccb63959ad5a14e85235b8d667f268537f38d867f5684f0a383d5a12e84a14f85267ae684b767851a7606847369a811a10c3a20f5683f045812e0dea32da0ee1822c89281a0dc37e021829295d4dcb1b6874e3726833304855692c682f16c8d29a0ad11a855a16e29d8f0da09c0860cc65271f1a525579c89e57962cb192a2ca88f64d30e587ba93468233aa87c20e587a1a07cd22246a476927681b3daa74d29bcf7e4498a6e26740eb03aa1c9a05c0de127681347c8ec2651520f3aa864a1ed920d9dde776459680f77985267b9680b876a171a01cf8a415680306b81be01467ff0d783d98cfc8468cf4fbf3ef9029642ce4e3d04b9b2e68bae6428451646cf2a35557732888a262c88b266464f4f5dc97625da8f4e5d967fb30988919fdccc2947608325288c62184dfb28c92f68208df9284cd6e2618a119fcca8e1d39dc581ed04e824908681e67ef1548f11946d0de34a609715c86f211a5f8b33084f1771cc6e12980da2ad5d3b1ae8f11666e096114444f666844d749c1c205783d54cbd32e74997aa4c65d270fb83f24db532f508a51a4cb5d1f00b801e04d5cb772d9f8a74786b21a59d25732c3ae0ec9bb172ddcb67329de21aa9db5732c69a1ad9dc572ddcb672e869e7325d1f7e29d1e1a99d397e2c6ba1ab86a27e2643700b801e04c5bab90d855a14b9ba99facd7258d67e72e3936d9f8cd6e58d5d2f9f8807601f9d2d9f8dcba01e9dd19f7c296020a07523ec38623e813d9f6cdce19967d730686ba01d844d7fec0667fe81059f4d036416848a00284ed0f9cb360f967cf02889698e3cf528e3677f084a77d9f2d166855a2b59f1c0be8f367c30e783d5996c34a08283d58a3c12e2b88b6621ba11e99689020c2a02e06aa28d9efd3f610193019eec52629151ef4d384065a642fb0ad8a3237382fa47b8dfd43cc2fa43c88699edc73619f42f70ad82f59ecc4ae1309e4d0fed5364d383fa5a667af9eba7b2733869a77267b31ab869674a67af7799d3e1a89f8d9eadb3e2329fc59e9c8a624267a300c803e089679f00680320cc9d758b4c9ca8b4679b19fa08a0b183899e5cb422d18b4e536550f0fc950d929c47a7965ffb5f584497d2c16a1415e9330088ca043a4a62185b537d29e9212e84b612a9ffa6d49df69e4c08a9e3cc2a11c678b05a84f59e1ca2a2878331928cada0c5a4a1374cdd21a0678306d82ad9dfc34648283d60aa839e87a677b0e6833e20183c995ec71695e66d72fe8c462338d86323517b300917a21890ea40b646b00782256ebe46a6eb431b2b6831902acad202a42cf0a2815a04c8052963839e0b359c79b599c59ddd11a85589959dcc47a17b676f34f8eb6651676b00b849d9d9d97a38e676315a84f59d7c06a0ee818d9d6c7029575cc3131a4b16edc0ba16b84896e6c0c604e5b8f6e69cc26e3807a6ed5cc301a807273066df0ee945591ac552155853e7005baf9b79bae156a4699b7c5469b7675728c86ba5aa67533369b199d3c7e6685674b2dd8b468c467472da8eb63bb67430af83219cfca1e2898e399cec8329cb4997266899629da2a59cdce661418cda3cd67332ab83d59cbc3460f8672b33285d213a672751e969a0fc95359c8c02200686862f484a59c7c022007856a13f8bde1a2671b0168bfa255a71723288613f3c52e3f3671303380d62ad83822b595259c3c2369af971628297619c2d75e3d597559c1d64e3d696499c0d6d63d696d99bfd6de3d596d54a9c76a4a966fb859a6459bdd75a3d4975d91ed71e3d497216bbce222b59aed8e5c9ca91e61bf2aea39583bcabe83b53930a2939175dcae286f4cdf0e79d7505cccde05c646f2da8eed55ccf6a55c63e73d5a46d344c3528f9484b2128d118b6cade8b66147270a145285c0662855a1b3d59a199bcc92633866ef3868a4d9bad37a3d59371401d06240166e732888a623f66e385793e59b7c54a6ec447702784759b6c85621389759b5ca2a28986855ddd3fe3d693f95dce6d65dd8f5a5dc66d73d58f525db66d33d493fd9a8c8ae26c6547248a54599be6a299b9719)))) (q (q (q (ReplayFast.packedGroup 6 0x36a86359f5e7d6a0c98865fda9a71bda9a5a72e9c2a6f9976a72a9ce3b39962363a9d32e3978da73cde229f8a9665d8e9e8878ca63b38da64b89771a72e9c23788b262c08eed45ec8ca45e69c365c90ee154994ea6f85565fd86faa698b2a2a6a9c2a71932e020a3220f569c75eb98862a68a7e0e2836a9efe7be4e969c32ca8a9a29fa84e0a5838a25669bf650853e43b69bb1a486baa699885a6dce9265969b32339961a6bca3265c69ab287809a9fe88be658828204369a7024a785222cb222878b0225c8889a68c3d64cb66030208a2228a815a980699f154852e62f4a8329f8a8144cc25244c4fcb0918fc9999cb6625c5133252913134acc4a93da66634a5be7a679be614b9c01a67c55a14c9eb9a66e0ba95ea175a65cbba2ef8d4d877cabe87769937179c52800c9528015c5f25289567175fc35c7885e5d65c4f8009fc2254857a713698f84685915f5c06211097d604244eb33285ca13a698b3958e4e20f6987016826a0414fcb02e8fc944ce082231a0a244c8a113f2c5e20528fc984dce5e84d69834fda97f4db83fe52f689723a89658c9c8868c9a895a5ee3368bc68ff23288655afc06e5af53a301a93a145ec06645e5e930199e917c1c3367c1633b01fa33959ec56a59e62933daa291575cc1657568b3202a8fd9fbcac2a2c66fb0cda6f9820cc0e82067bb304a7b9730c53a730486b3078869843c51a84358571aa9855965c28a96566832b0a6819c7c6ae9fb52f730592f56e6c08a6e646e31b8a71da5dc08a9d6697315d989d6bbcb666bb5987661911117ec5fa43b696381a8bce2fa63532b0a35198ec1ba98e66072d9a60521ac07e21a645b367a45a64e48432109dc5a39c34691ca26da1dc0828c8682b330814e439848643ea08646c8fc213c8d061f0819d8cecc1e8ce84499fcc0c6948677702786fe1196383304a021843c5a2055880d153d616153a831585c06e2548246065539f4e7840a0ff94fd4f4d3d2a3996154e7d39e10093257a6c6a21aa9e1d59ec6f211a553354c967a76a84ba780567b12c84aa7d655337a69e461319d6d37ecc1637e5397271939511ac46a1198bbe8e0548f9e284f60e883dd522cc1292f54872a68b394d0cae204a83894cfd3424ce8f524cf511752294863d4948d294c3ae843495b59e95311c5caba45143ab85d871629441138bf911e4458b5e2468b76217a8aa04483aa256674b2aca7f1476cb928b8a16d3c3c0e631d91d9299cb46246a476a0a8f0e4598a662e4511344492b16eacc82476597b2d9997917dc47a17d9e21673e4028b8a2fd65bdee61469f39579cd1e579595b20a92c70d783e10f9c82a4bf835e0f95113444996e4b752c3274a7754aed9ce6ea5113444912b48e92de1019261444d2c6a5c92de21392ba4baa4964b38a1a4988396444911a855912a3d283364b0a74a8bf8ea23ab8d0e8bb92f144ae9762b9a9620d192aa88fa875444d2de27492ce2d0911244e83364b392c2656912a83b638f2cd8eed4aed2de66592ba2b189d28e39261a5dc3f249b697366592b98e3cb4a3aa8ae60fc926ea5883464aaa876202a38d988ce4e98866932178ac2a2aa2fe0daa691a5bc82a581696b2b58e2a29669670d19aa1a58ce562e2835e917695f2c98b1a2ad62632b1a261a56c1260ab695715884f5682cb0e682574f5d38d1e594566b59a95658e4e3923be695315ca8f9a53cb6a85d694b3089ad53f2ccbe3f2470b027870a1196947157983da50cabe3f7a0eda4fe75a3a766376c0a46b0959a81890c332006a469264c89e217891a98da242264693b37ca1bd8a4e292213a4958a4cad68a469371058c4a46363cb8f28471a4cdab212d9d65a4bc08a04e692b0ed83b26e769272dba1f1a48c9de345a7758bec81e8be691f0f58b32860691b48891268bf69173868ef5a44c90e241887680b690f2cc8965063e0c6063690b0d188320f669073908f190e9c3a692f690320aa5658e8ca2a8e868ff3908eae86c90ba3c760432dba041a3ec70e90e68f70ce91f57bbc0667bb634b393990a8d28f39a3cde3e72485c67ae6147217a145a3bcb8637086daa3acb268bb68d711ea8d5a39c40251568e31d18dc1a37c37e41f8909a36e08a78e62939258e1a2daa4228a461e7879872585cc9c67964e631268dc2398a1712f5c49a1ca84962f5801a81768d7192880279568d342f90aa1c968cf90e8ef13f7cfde0db60572ce8eb6815541b309a2cd08bcc46323941a08b4fcb35b8c4a26181fe34a90de3f250f3106815602c8f710beca3230382b60be8cfa43c68cb2b6a175a31c28e18c52f701e92f5a30c0c20de8131a2fc3d620b58570ad985580ac15a80a54132558a3250455d728c807a0ad8dce1aa95d5a2ee0aa06568aba2aa0ed448dafe2cd8f4529adf7a2ad499b22789da2664a3f447912232590aa29a8a3d89fcd2289f68b73ab8f159dde77664e4def3258ded889cae68896223393a2210b3c0be02082cd8a9e4863489166446a1568a9898da2cc2e2) (ReplayFast.packedGroup 6 0x82597f61b5994e65283ba57594a61ef9459113d88605d98be826995e28c844e2a68a7e0e28a9229f844e31d890a5eb995e2328a1e0da9405113c17662f808a2c98a1e2c0a75a65c8302621844e6daa09a1bc86d66578efe653994a28c8ed6575a68e5c0444f05d98be0c09886022a75a65c8b262c88a1e2c0857615c97f66538efe3b583ba53e8a320fed95e0cbc9728b943030228a1e28a86fe0df832d05dc176621a5a611341771609966301844e0fe84322ca8a2228a8a9a01d8bca60e83d605d994216284c60958082a319012409a0fe4578bfe63e842603180528f89d1e4ca88be0f1a4fe655a8e265a41772ca8a9a2f283d61138b222888a2a0c0863e0a597f605d83ae256925a87a430301d85826598c06358830263e84b231198eaa3143031138bca60ea7f2956996a1d199561799956113a7f265a830265c8076160996630183fa142871e1ce994a0ad86a211490123dd915a46086661dd8bae6538d761be99763b887ed2ffcc466ed4bcb2f2995e16099661138b222a48b0229f996223f88c22ff80825fd896a0eb894e5334bff10c83fa1138bfe02f81352f2c4320fe844e0c099722ff80761609966301850a2898a1e28a808e30ba106658893a2f284521a486a21a299492f2c44e0239022409a0aa4578bca109977263e4bcb113937e366430311383fa10c83022f28bff0a4828a1624bcb0c083fa1428076160996630186ba1149022121983a2ff8bca65792f623099612f2c44e0fe8b2a2c88a2228a808e2f298fa10980c68f8a2492ffc30208d83fa1428076160996630186ba114902282a844e0a597f6052a5310c0c3fa1428076160996630186ba1149026457901283f830265798065368bfe63e4d9b11383fa1428a2228a80be98080525fd81460654bcb160996631184b2113808e409915e404a0fe0fe843228799426ed983a2f2889222f8fda36699612f2cbca98085892ffc5826598c4612c977260e9bb6650863e3588bfd5dcc44e023858265980be04d88be3f68d8665854db113842665894da0969771536ca2228a844e0238426031805205183fa14285826598c06114902282a8a1e06597f606ba1062ee94d9601c44e02385826598a1e24ea28684188be2ee8bca6588d8625497f6980983a0968fda63e94db11380c612981321d8934d3f6cc0612c8c4632343030fe850a01d85826598c061ae845240884864078fd61138a323e092f622f893a28783024da458311383fa1428a1e922995e01f8c1e16094da6218e8665c8a324da86ba11490221218fda3e092f624e88be0c0c13e74783660c081828d897f5536c5821138a1e922995e307807e0fe850a28a837e021832e04f869222f84526589022121894a21845831138a1e922995e307807e0fe850a10c823683597f69699886536994e16086ae0a4845260e9962408814a253a8b9536d962113a0d696998865fd8a1e922995e0eb8b222c0894e25a980653686faa6b65a72878a2a0df80860c960d711383fa0a581ba835996153dca323e092f627a94f5835c44e287a48a6578c1e01f83fa1428432161894a640988660186921be845265c90221218f81601c44e287a48a6578e869d599715dcd83a4dfe60209c97f54cdc8be04f444f2c88a922c08a7e5eba9b2658a9be60e825211393363098966657890225288c64df5337a6c97ae4cd84ae63e8c5a109844ea6a9942a6d8da65dc533711399625eba9be60e825202c8a922c889b2018a8c64cd933a40889d2969444f65897aea6f983a09480b2018844e22fa0d6601a8c5835e9b229f8a92113890230983faa6a994218b8b22a6f89b25eb8b262898a9612ba7d663e98728358f3a3558ce1113c3faa6a994218b99625eba9be60e825202c8a922c889b2a6c80621428b262a58e92113995e2319ffa12b98fa61c8f3a355913265a444fa6c8e8665c8c1aa6f983a5eb80622878c269fea1c232d80a263e8c4e62184ae65a86ba11369bf658a9b2a6a99425eb806243d98fa12b80b6a3190223e9a9be08d828e03f81060da88be231988665780a222269bf5eba9b2a6a994243d98fa12b8062a3190263e4902212199620fe850a2c98b222898a222878a9218f8da665a89ae3388c12820a7e2a1b8c9e657893a83269bb1d8a79da6de9aa18f9941a6cd7ae659a9b26599962a6d97ae01884caa3190264578c06094983a361a6d632398fa30fa069a6dd7ae01884caa31902645790223e98c0665888ce04180b202d983a63ea06a9318c3e65a8d7a32369ab5eb996201884c2a319026457a9aaa6d9965a6ad7ae6588062130a8c64088fa612185f20fe84322878a2a2a48a7e162a0826578c26026a9aa224a34e0d981ba0c9a9c5a6dc4c236688ce32468c70fe850a8088c1a30199723a199659f5d7ae132a9b5584ca322559611640ca1e28a86f6a0943fb43ba9caa6f8e926599962361a9cea708b2a2a68552155994e5fda9ba9f584b213298fa5eba8c60a599020f5876e0fe67d730698ea9f569cf310996a)) (q (ReplayFast.packedGroup 6 0x3817610a8cd619886922a58a9a9338a521d7866615084466459882641983201a83ba1dd85de8424447150844616a861d111d852681844612ea5be2ff45ab0ee85aa61187761c8949116ac5aa0ee806a150a10a3eea0aa43390761f58f9a1dd84ba66f466766a99e662599de672984a199990d294ccd610a8a262888c662fc845a90946670ad872212e8bfe420a7d9198ca262888c4e30a8bf1187d82a18798a9111d9ca6268446614461f0908d8a83444e725598a1003c00e1b484e515fc06e01a987d145cbfa34044e7139800f003851613585f2623857e66a83ba66e817a2c88b02163897260d457f01a8516053857e1a486f21be98ca6708c1a114452b1b5987d13cc7461ca44e713585f205e86d614a400f003877e1878516053869213c988213985a616898ae9319829187c51605386920ee943247f86029d785df17787d513cc692145800e1df814e16684e71399052433a111003c516053869213c8792003806e198989662686fa62c8c1a1149012405a08641b82f662ba8e262084aa166861d198c00e01b8516053841a1a482b619882f641390568249086110845213184aa2e78ba230686663e2871e02b8b9a1be8a512e6d90e59b99dd294da4659b9935198c00e294806e145814e1a48b9a01b851605384c612a99263a1866264d4a53003806e13c8792145814e1a48a5267286fa1989a11294c00ea388a512e6c57e9304a5301b8516053869267886fa6928663306845215fc57e408400f145814e1988a522e68cca0bd904e415a0aa145814e106869228786f21c09896679806a0ad800e674a2e624e819609d99d5003cdce42188463058f8a4618c3e0034b9b13c87921bc99caa3899e1294c66213c8792145814e635874620c8a5216985a263ba40e60b4a5361c98e63c187462948dc263b4a5333282f635f8c4241690de349466319898b661f806a145814e294859a145814e203470f12e98e5198c6f213585f205e858e14590ed13cc516053870e13c86621bc8702625990e679859a61592fa139466362d98ce61f859a1be84e663c904e421985513cc516053869210c806e13c82b6198470f1c385160538692198806a0ad84f22e698ce41386fa421985663c4b9b8df982e93182f663b44f32e6a07a13c4663145814e1a4989661f86fa01b98b23068452404a08619882f662b470f1c386f2625470f145814e01a870e0ad806a145814e1a4866a2eb84f2294c57e41547e31bc97b9198e0863dd84f2139a37e2eb859a198866a1c782b660aa40e620470f422857f82a8a51118d90e64d870e62d430305e8b022168b2225d8a1e58497990bdc5a6941417705d98be0bd87e20c086f29e4430305d98be1f882f611399422c88a262878a2a2c09966118995e0c097f6a5d997264086f26218a3225d895657396aa12e86aa63e994a1ce8685118c17662f82f630d8d0a15f846135dcb222c089711f8c2f6113994205d98be5eb86f21f8836635d996613383025fd8266366a0f26574d9b2559e9135dc17662f82f61bc97ae11399422c88a1e2c08c2a3a1a78e65ca0da83ca58200697f66578976621895628c95ce5aa84b61aa98fa652873a59b47e305d98be0bd86f25eb844e6508b222878b021f88c2a3a1a78e65ca0da86da0f296080565fd850a657897662182662558a325048f825aa90fa0b78fc206847e35eb844e650996613383025fd87e21428bfa3628d0a65788ca9c6895612191b24668b963234d0b05d98be2f2cb222878b020cb47e3659830205d98be0bd86f25eb8a9229fa18a657890a232995e5fd844e6508b222c08976152960d0c0c17662f8e020bdc17662f83021bf817662f83026538b022c987023bf99721b5994a0bd9885160c7765be42f70ec844e650994e0bd817662f85463b590ee30283021a48a1e57587e265790da8b98f9224e81ba342932618694450bdc44e650994e5fd85420c0817662f82f60fec45643b42f72878a2a0bd832665397f662183ba2c0830205d98be2c88a1e1c099720fe8a3252e42f7113994265397f615083021a4817662f8a9a29f8366160988601a83ba1b5994a0bd8fd63eea10a60e838a01a844e650817662f84222888a2a02f80520518a51160c30205d86fe62f43032898a2a1a2994a65385822898a2a1a2994a35d97f60c097ae05d98be025844e650a78e65984ce2f243036538582653817662f8b262878b02a5d830283c99723bf98866578ed628c96ad35dc17a2898a2a1a2994a653844e05d98be1608d76163a77535dc44e650994e150817a62183ba163944d2f2d966039817662f8a9229fa0f2657890a2329585113c17662f8a2628a844e1b58689113c17662f844e15c994e15d97f62c88a1e2c0994a2f286fe1c0988665c83ba3b595d60fe4bcb05d98be1138572653994a16085765fd8b222c0a0f26578976255968d160c17662f869a1a7988695e9971113c17662f9b4e65c844e05da77662f444f05d98be2879886826995e28c844e6598c2a627a1b6) (ReplayFast.packedGroup 6 0x15fcf260f6456b17885ca7259f4a7b145436c0853b12f9f2d14ac4ca759444728aa869107d93e63d84ae5f84243304999a340400f1a4800e090857e152841e110901641b844694a44e73aa839697d87a5111c44635c8d9668d446309981a1107c242111841e639854a00398ee35f8c422fe8cbe3e391924588d0225498e1107c24261f83ae17c82421528446107857e00398ee32f8d7211898f643b87e61be98f23b39445118ce7a63c98e23028276254a5fa068441f05e865d090c6f205e8b022c88bca25d800e090989667489560eb9439090c17a2f282420c0c9522559a1d090c17a2c08b222f2897600383b650e400f152800e12d84aa11185f205e8b222878b020c0987e19998ee5e7a48a25d98de303895609091aa8288f8263c86fa165a6de63343030c0854a00384461b5870205e8b022c88bca25d8b261ea8efe105841e62b98a262398b23128cbe2118c0e0908dce848441f0ee841e6929a2a16c8956519441f1058ed63029266538895668999b63128d7232f8dce84943030038416111817a1bc989667886d61c08cbe3128bca66a99e66748dce3028a32211915612187dd003c00e0c0841e15086f2643441f0c0817a2c88a1e2c0832e003830210c988201a844664b991e303895609091aa46ca0a282a8f8211883ba09b81a10c0c00e28798b614e84c613099265e9a48a647830225399210c0c69262d988201a8c1e11490221218f823a19935090cd7232f8956340400f111869228784e601a800e0c090f6152841e130852a9228f1215a90226199a2682a814a0908956065456b287a48a1a48c123c48d7232f9022409a0aa3e48d0225593a2616452b1a497da5e5824216f8f1235c901641b8625107c54a43d98ee60b824216f841e41d8d72189441f090814a01aa0aa10798de14a854a065452b25398e1107cfc616f82420528a1e922979e02c81fe26198e10c0c00e0c0876695643030c084c613097d10c0d79e13398e5003c52a958858200381761c0841e5ee97de15a854a82683025f1441f160870213984ce1bc806a05e99e667786d643d8bca66a984a674841e0ad814a02c884628c8f7243987dd160c00e05d852a139844616087020ee87aa10a8b262c08efe9da85aa5f697de3b5a06a51d85be5e545ab2888a2a022a4e9160c4ce1c083ba150806a05e858269186d643d8bca670986e68a841e0ad814a02ca10a211a0c5160cb022c987aa3bf83ba05e858243d8bca0ee8a1e1b585aa66d8ed65ec45ab09980e60ee806a17c817a287841e0ad85aa28c829a4da45ab150985a3b5814a02ca10a499a0c5160c5f26908d723b58dba541452b139844630f8c5a14a84ce69086d61c086f266f9a46677841e37385420ee99de6918b262c08efe35c8cbe3b58c0a33f9266848452b31684e61118b262c0852a5f697d21f887aa15083ba1b587025ed97de1078dce3bf8ed6499a07d14ac00e05d8bba022846e2888a2a10a80c601491a605a856a2c98b0214a984a1b587021d198463bf986e6148ed6160452b00381762ee808a11b856a31684e611185f214a9a426778d7216f83ba36e947114ac00e05d8bba022846e2888a2a10a80c601491a615a81461428c3e13984462fe871e1a486d61c087626e688be14a99e266a99e632f85be10782b6373a7da423928e463452b2fe8d8a090a75e3ed8fea32144e7111800e05d842a1a48b262888a2a2c098ae139843216a8c5a62a84ce14a979a1c086f2623808a03198b2625841e3738052150816a3bf982a3b585be4a5a07d16ac692139843211198ae2c98b02958979a133852a62a87021bc988e43d98b2625982a16f8efe3b5987258c877662644e7287857e61f853a13184c262a979a43da48a60a98a205282423078452408a0aa1398195111c44616a987e19884aa13098829fc9799198c00e05d844615f85aa61f853a1c3982a1a48442405906e198861e62045ab16a870f003a4ce05d466712a870d16ac5aa111854217c817a199472312e8bfd199c7aa197c59643b45ab111857e28785aa142865e105866660b98ce1b498ca052824202e82b61c884b612e979e639a48a6378846255a1311c8c14a1c88fae4e8472302e841683f8f722ea9bb5199c50a1a484aa110901240790163dd95e241b866261286d21be984661b8c120ad8dce9f6871e1c8985220c8f2a61d8ece37d466316b8f99197c5aa1428446003817617c817a16586fa18798b664d98320529d3a408a0aa5859921187cc669da8d59177cc669daa36516ac00e9098175111c00e05d8cd610a86621b586f2111a8e216a99aa62599de643841e0ad806a12e8c46933984a05285ae02e9bb640b92723de45ab2c086f21c0800e05d842a33586622c985aa17798aa62c84ba3bf8ed60ed9445177c6f21c0842a33586620eea4ce1778b262c08efe93284ba6188ed616b9475177d86e69185ae12e942916ac446a38800e05d8702620a4ce0ee806a15086922948d5a64d983205182423b5865d111c6f21c086d6))) (q (q (ReplayFast.packedGroup 5 0x2b98e4e0d18ab64a9876a4aa8ec21a08eb62cd8b0a88891f231b958e589866684e8ec62c98b863cb86c21f886a21c39d3679c837e12b9b311f8ddde75985e21729c7a7d29d811c3c6a213284b2736837e6b446c37e08d2676d456b3de8a522b98e4e3ad87ee2e6857e2e787c23b08ec63a88b262e1871e1928682201a9660d1898a1c387fe3cba1ce7e187e242f9e52425856a592928a88891f255d8de27e084b21b0498b2b98e4e0d1864a7e3871e2cd8f5a84e8ec62c98b863cb87e236648072e6857e2e787c23b0871e1a08eb61fb8f7a19299ae6698a520e58b622cb8ea23e283f220196228738f2e4309f86402914e9de81da26289b65d04f8b3b086827e38ae63ad8b262c28b86556926a49b8f5a557a22247c95167e08d2676d866795e866514ac52a6b44f7b2948ae63ad87ee2e6857e2e787c23b18b362c98b865a6a72647b83466bfa13a996920a59f8f263cb850656095f6587a88211e95f93dcccee5d84f130bc82de4fc4df7007a29d366d6d2591864a7e1856a7944d7f0d1a65a4f34bff19296d12e7c57e2e696821f38bfe5bd8eb61fb8f665bc840210183f24f88b9e2b9876a2e39596a3b96ba58b847a79b4c232b58c212ffd6822e68bfe342c3f25bc4bff2ff96f1308cbaa3888e9d2ffc57e2e687ce15f8f5a2e684061008b9f3ad8b362c98b861fb95424d693e26bfa65a0d1a13a2b996ba56595f63c99e7e11e962d2e6d47a15f949e1ed8b9a4e992624968eb61fb8ec23b18b262c28b863938ae650d8b9e2ff8c2253091f2888876a525864a7e08d0a2ee8e3a3499db68fba759349c4b23729e51342cbf27718c3279484b276d4c232e78b9a4e9947a15f949e1ed8eb61fb876a525864a7e38c173d694bd2e7cb9a4e9947a15f949e3ad87ee2cd8f262ff876a2e74bff3b0876a1a04b9f525962284e94212e6c366294cb362569afe1dc47d73148cb50bac2ea52e457f15f8eb6531457f2e68bfe0d18b3615f8a523ad96fa1ec87ee2ff8b9e3b08ec63a8a9021a096da1929f8630587fe44b87d65934c172ff870e2e64bff3ad97663ad8baf0fc95612eacc26308a1752e6cb9a3ad93fd2e8c03e00ca33608c4b9f2e68f2e3ad8b364ff8b9e84e95612e7ceb60fc97652e6c4023ad9765294ceb65a84a230088135210c76a25647e347888411f7d59219295991f5c56aa34452b14a9e711dde1ea0e2475f9039e7d1c3cb3684e466783c8c329d94663027a78d16ac5c61759e75160de3e1789f31) (ReplayFast.packedGroup 2 0x7df955e28089f6552a88a553466715a8f262948b9a1da8b365b483f284e953d15acf7a2948eb61fb8b9a15f8b9e1f0856a1da96d219983f254f46674a9876a4aa8ae63938ec23b18eb63a88b262c28b860d18ab619996d69c087165b38c222fc8c562299fde5b08c8256346672c98b86)) (q (ReplayFast.packedGroup 1 0x15acb9a15f8b9e3b08eb62cd87ee2948f7a15a8f26199871e1a096221b0a13a55646c33c987c219296223d98f4a2cd8b2e3a8871684e9556) (ReplayFast.packedGroup 0 0x667200847a879457f06e8971)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,14524141822477),(4,18274608136),(5,7154040715702963204),(19,2995182453471332872),(42,15146926024837),(58,72387552950886658208527911752196),(67,9293627408785417),(68,1127235968512134779421),(79,26883465353),(80,4439367835581750919),(92,104107),(93,55399466),(99,159786306414064146735172612),(100,496772189428932916024329),(114,7189798242556548),(115,27425579149),(117,4511425704497862283),(129,3735817411837107844),(138,27690344591),(139,1034912703362023575055),(144,2021347406174505476),(176,32528492181),(179,3501067281528330889),(186,14575649960469),(189,10492577332614666),(190,1080379354907251059204),(191,2753863320959099885095),(192,28371360269),(195,3844293517493483153),(198,16797136153241),(199,15146926041733),(202,28501422229),(203,7755157552319116),(205,66427587),(213,6838365632402564),(216,14041896262276),(220,26883205769),(233,10386267629963785),(234,7755433906367141),(242,10066995192540174),(245,21381065870),(246,25543128214),(247,25543128206),(248,25543126158),(249,17626459618958),(254,24336730668),(263,4619121350418694185),(272,10277415978813956),(273,55404723),(274,20075359784997),(275,28366427178),(276,10280715588487684),(279,22181617672),(280,2473234527225451385348),(281,24204364420),(282,24204367525),(283,30646815364),(284,30648912516),(285,15692245060245),(288,10347922430381574),(289,207685),(290,10351220965264902),(291,46473329),(292,46487181),(293,47795846),(294,60386471),(295,60378758),(296,32931145362),(297,30917873286),(313,302676207383063020954211357),(314,10492578540574247),(315,10492233332577802),(316,50155151),(317,45176458),(318,31452124839),(319,31452124810),(320,12389946041485),(321,61429386),(325,12814822276372524),(330,2143214871364120891942),(334,2143215216049200057865),(336,2143215221273492738599),(339,1460717145389013514),(346,66975412),(351,15145852557969),(352,2198555455556205698575),(359,58550957),(362,4294052922707957263),(375,32123213479),(379,2787496765994035334158),(381,1626381770624710497321),(382,23098318353),(391,62740135),(407,12942927009836),(408,31320001173),(409,1126334332071099257370),(410,10774259677816338),(412,17212682104501),(415,24474904210),(416,32528492723),(417,16654588274322),(418,32527967890),(419,32528492178),(431,14676013456312340),(433,1071571583011992658964),(438,15284770008231),(439,33855423007),(440,13012050987653),(443,64317077),(450,25412323989),(453,2310249452542388765),(456,20217631886863),(457,21311373730854),(458,47795855),(459,4472477100292630),(471,2365495309866712987686),(477,1021823418201088482419338),(481,3810949247288091113011),(486,11052161512006698),(487,32935873173),(501,1135521116681550765042820),(503,12519843587624),(509,32930621074),(515,20484589639178),(517,24460951071),(528,93854),(530,3728299927794759786018),(536,11406618723912196),(537,11406619797654020),(538,22276404709925),(543,11497396838026),(545,15696548434117),(546,14526704851076),(547,15695473642116),(548,15696547383940),(549,14595017222802),(558,15833181032070),(568,3027142627265470812689),(574,31329689737),(577,31191304328),(580,27030023335),(583,14256965449455114),(587,32408182470),(589,16451657373322),(598,81048),(603,53840012),(606,23801450149),(611,11759152459977801),(612,813190783305485917192),(613,3529349439522477219342),(614,11759150042456590),(615,11759150042745870),(619,31998186694),(620,27836124302),(621,31998186638),(622,31998184590),(623,16383071587470),(636,14045654597713),(639,14175569224269),(644,6056748940984852495),(645,1034822491254899875849),(648,13763663172230),(653,11970670340647492),(654,11969020535539732),(655,3091922545385173437460),(656,11970670339852308),(657,12815646097168427),(659,32805067465),(661,17418832654996),(662,16796599290004),(663,16797136160916),(665,1182883749393692925517),(666,595841864647958121852769412),(667,1029557300732077436670850062),(672,17209454072986),(680,41442333),(701,17624578711145),(702,7786519121491432474),(725,1182847718875460561428),(735,13449243307570735),(740,12393708111573072),(741,25028948957228),(744,1206439822641312350938767),(745,13689750181400079),(746,16042431721685),(747,17338547094045),(749,5858697831980762146),(754,28371667596),(757,13081172067487),(762,31452124815),(767,12519845161523),(773,17346912796),(776,17625263749333),(788,2153215047963650632836),(795,52260007),(804,24754071572520),(805,213845),(807,4367979984651125922),(810,3728498226572526126114),(823,41756302),(834,15220253),(836,3735817413583510660),(842,1035021001272032513551),(853,34154340046),(854,62740106),(861,55417484),(863,1792258112626897789572),(880,62745767),(882,29853066407),(884,32931145907),(887,17212950832818),(891,28688930613780),(893,24199113355),(894,2111700601104509444),(896,49629837),(899,8636282440346274),(918,2365785725739809209506),(920,17626477980839),(950,6849983638758520891),(956,34426185916),(960,221977),(962,49609269),(963,5916930096207273545),(964,14588944071189),(965,13449243308645438),(966,13449243307596862),(967,13449173917031486),(973,17626477227246),(974,17626477227198),(975,4294723363639204996),(976,17626476174526),(977,17557083483807),(979,34157486209),(988,32245071949),(989,199475),(991,7516303143849202714),(992,22280833894933),(993,187205),(996,208749),(997,219983),(1000,203529),(1001,207625),(1004,7082335652313043972),(1007,1913118077396995599),(1009,207631),(1010,7638743784973),(1011,20486606576683),(1012,6561364926692096556),(1015,12003921557465096),(1016,215833),(1017,219929),(1018,203625),(1020,213789),(1022,219933),(1023,221981),(1025,5174006920213449742),(1026,219935),(1027,221983),(1029,201509),(1030,30920238759),(1034,10492233063878159),(1036,203559),(1040,221993),(1041,20426534929),(1042,201515),(1047,211759),(1048,7659993914521963534),(1055,32936921749),(1057,203571),(1060,30789702284),(1062,174901),(1063,222005),(1064,211767),(1065,4472477100292633),(1066,215863),(1068,196407),(1069,211771),(1070,196411),(1073,222011),(1074,162603),(1075,204605),(1076,8670640303840903),(1077,80942),(1080,23130361477),(1082,201541),(1083,88108),(1084,7009926146103710212),(1085,61165199),(1086,208709),(1089,5931248489339068464),(1090,219977),(1091,7444245549811274778),(1092,105667),(1093,8954172011735068),(1094,211791),(1096,34288004767),(1097,217935),(1098,99984),(1100,3911040844435972),(1101,207697),(1103,1876493624525753364),(1104,6903991436094233117),(1105,2310249451334429213),(1107,7732475925962986522),(1108,6147208857128571930),(1110,199535),(1111,208745),(1112,201581),(1117,220001),(1118,3699591022661129),(1120,10770410850248213),(1122,32527967883),(1123,7335878509758284834),(1125,8670639898856598),(1127,8174891275718697),(1129,47797927),(1131,187197),(1133,2273262788112291802255),(1134,8670227179323015),(1137,17337741787677),(1138,6624850709867016),(1140,4402949244878872597),(1141,217969),(1142,605479231371044336736838),(1143,605507136095998096990222),(1144,8142874722520726),(1145,203637),(1146,20493313791503),(1147,24196966429),(1148,8988677403673762),(1149,10915890115400214),(1150,3735819338133609604),(1152,213885),(1153,1145809833996674426884),(1154,21380014731),(1155,605617924223379307260442),(1156,605636479971047367548990),(1157,17557486935697),(1184,8670227180917398),(1185,17626477220583),(1193,42807862),(1198,12942121703469),(1200,1182883326286263783950),(1201,25549422222),(1215,17626477194911),(1227,81040),(1229,20438913609),(1231,8954167179890704),(1232,13833189533829),(1233,10464724849286),(1252,26881104521),(1253,2217325329197302061584),(1255,33860679705),(1260,33862776929),(1267,1792258112351080090756),(1268,14041898588204),(1285,4830535842255608324),(1286,16039071025805),(1300,15971963998916),(1311,187185),(1313,8811378326975639),(1314,20072003291657),(1315,25546544799),(1340,2237733706144962063),(1341,5844132255023511573),(1346,8954175500115503),(1347,6414426430787613),(1348,21231858728),(1350,27702370856),(1351,9024137058431177),(1352,4438240076619926678),(1353,14592728181383),(1355,17475986554423),(1356,8174891275690025),(1358,4620283259329224757),(1361,17475970035247),(1370,8881802865025551),(1372,2337917169771341776034),(1391,7262026288369704),(1392,66649119),(1398,17419109262025),(1399,29582269068),(1401,534366708037426626704406),(1402,2584654957020113546248),(1403,4439684908055106198),(1404,28628559496),(1405,4006810749037784198),(1407,53303467),(1408,2356363878522562372770),(1409,66976446),(1410,1144955796130354849916940),(1413,4830711763307338250),(1414,24474889877),(1418,114357),(1421,12814822946150444),(1434,34132786205),(1437,20409235992),(1438,49632933),(1453,1163919969537734050679446),(1455,1832133731555850),(1491,17482429031023),(1501,8882974875763224),(1512,51199073),(1514,8140817),(1520,15349719308333),(1523,12393570708100),(1525,665021086242160251398),(1531,45176485),(1536,31317905061),(1538,16524812852395),(1545,5279627789579062276),(1551,30646815369),(1552,31317904009),(1557,21043878585877),(1562,61172903),(1564,61177511),(1566,30646815373),(1575,31317904013),(1582,45176461),(1585,44911245),(1590,14041901505162),(1599,31049471626),(1602,34426707134),(1604,1034856863838970322959),(1606,17693180533951),(1610,27690344069),(1612,32123213455),(1614,24206461151824),(1617,34291180270),(1620,27835048587),(1622,34273574542),(1627,4618312797858592813),(1630,28642216084),(1632,4295601049061874729),(1633,66970307),(1636,2272847046814824685606),(1637,27028959889),(1640,17624993724541),(1644,16105636715172),(1649,9021723539210290),(1651,1182631124707533691465),(1658,61165190),(1662,34008291469),(1664,2143034725444812558885),(1666,34426157211),(1667,8389847127740496),(1669,34426157237),(1670,2291811122908271675),(1686,8987299652668566),(1694,4294123577359228424),(1695,3175539957498389006),(1697,4367733277434152098),(1699,4186246367569547790),(1700,4185966406041653301),(1704,34276717206),(1710,18274600968),(1712,17555867407561),(1717,1135521152922279992716950),(1718,23381421615641),(1719,4620283948412502069),(1723,60140237),(1725,3536812811076276778),(1727,34273574554),(1734,61429931),(1735,4185614698131509797),(1747,64313509),(1748,2364612322455541808169),(1750,4185192348241666089),(1754,24204364425),(1759,4439367835569164935),(1763,13491068016645),(1770,3027304756852862243336),(1771,12942927009837),(1785,6626779434344493),(1787,6697972812250157),(1800,3392910653373043239),(1811,2254039838638342441020),(1815,17611010120261),(1835,4185192348235354633),(1836,2143215012239865051183),(1837,8597929985124405),(1840,10281065629633037),(1841,32123213453),(1842,6625950746819093),(1863,26881365641),(1865,3104081186079185540),(1867,6909078241572869),(1870,20081802234389),(1884,27425327757),(1885,27017947271),(1897,3537448886468632621),(1905,4439649723683007655),(1938,13449243306257967),(1958,4620282292405036565),(1962,10492233734966797),(1979,22279223282185),(1983,9020141366976557),(1985,4602590203447962274),(2002,61429391),(2014,6836922120737924),(2018,20486200251914),(2026,1736665005019658205716),(2032,8881057171544645),(2045,2254688814729420373045),(2046,665327331016819347974),(2048,9020685472270349),(2055,14038809516682),(2056,10280714513697284),(2057,14039616135309),(2058,12186470390404),(2059,7085755747341444),(2060,33733826186),(2061,6597218146119605291),(2062,12815647714072619),(2063,13479879285156878),(2064,34011454148),(2065,31998186126),(2066,27836912270),(2067,174877),(2068,181077),(2069,612852041217945619853317274),(2070,32527967893),(2071,6838846670838916),(2072,4439367835568378503),(2073,4439367835577029255),(2074,60378767),(2075,17005985766591),(2076,4439755275991616150),(2077,12186336434820),(2080,22276000190980),(2081,199467),(2082,24474904213),(2083,4403127724816798342),(2084,203557),(2086,51730597),(2087,28506688165),(2088,203589),(2089,29161229444),(2090,207629),(2091,187149),(2092,6577932495658161156),(2093,29581711499),(2094,27432946341),(2095,153357),(2096,5280895802976246276),(2098,16040145817797),(2099,25543126155),(2103,27836910734),(2104,32130567823),(2105,539384709837197412948002),(2106,16524813650120),(2107,23376050819604),(2108,51734693),(2109,11842739051140),(2110,14592727387780),(2111,199463),(2112,33746426508),(2113,15696548432516),(2115,40009750031),(2117,61689481),(2118,17487022116011),(2119,28642218644),(2122,13833995626641),(2123,8918513877615778),(2125,4457805617201508002),(2126,25543128217),(2127,49633429),(2128,215893),(2129,850138490570293909512),(2130,15971963998856),(2131,13449243309403679),(2132,17626208770748),(2133,211839),(2134,605636407631978352910398),(2135,12393710260369481),(2136,4602202831495201954),(2137,8989433856885922),(2138,15695473642133),(2139,11759150178277958),(2140,3212410216867193894),(2142,8600133716494996),(2143,16796599294612),(2144,14252096437905),(2145,2198555448270330287631),(2146,26488166565),(2147,8989294401258658),(2148,27287956622),(2149,17005177570466),(2150,181017),(2151,4512334934207001),(2152,17626204326588),(2153,9024618089248923),(2154,16524276780232),(2155,66431636),(2156,11056628142729757),(2157,31320004773),(2158,17626207213276),(2159,23380216818196),(2160,16524007018663),(2161,14252499091089),(2162,276136600307031751799606276),(2163,5660817893913029149),(2164,9024618892720309),(2165,605636407630808374082574),(2166,8989020060222626),(2167,11970670339856969),(2168,213819),(2170,3500503712831706249),(2171,32930613901),(2172,8811239547181722),(2173,11761417921008710),(2174,196399),(2175,6903389177123720206),(2176,10915271640109599),(2177,17419645328060),(2178,3392557157167953958),(2179,34020383920),(2180,23932512403),(2181,215881),(2182,17626208790733),(2183,17624998465240),(2184,2365785514631966057634),(2185,4602589853535257753),(2186,6020790444393520654),(2187,11839114384521),(2188,26749511816),(2189,2364575797764532493865),(2190,1894291770786889143430),(2191,26268053304887),(2192,3826312854203080847),(2193,31998188230),(2195,34021144731),(2196,66682521),(2197,17479216475278),(2198,13449243309407287),(2199,8918925657080994),(2200,11547633910583816),(2201,25414938773),(2202,1792258112076067443844),(2203,6838846670840452),(2204,11759150178277902),(2205,16524007542949),(2206,4510276845343252),(2207,605636478632801317969422),(2208,28642218636),(2210,11757088458445326),(2211,7508385767961233),(2212,17418430019746),(2213,27836125838),(2214,53811269),(2216,1035020967740962789416),(2217,1182883607762180018735),(2218,4367592540483716258),(2219,11839786261130),(2220,53809797),(2221,13449243306260015),(2222,612804715951486085588665498),(2223,1043666891110413513750),(2224,12389946035844),(2225,17278170400908),(2226,605636477998175472085530),(2227,15695473642125),(2228,1182883608859946290238),(2229,16040145816196),(2230,8918234965551752),(2231,3084323637530350357558),(2232,181071),(2233,28507736741),(2234,16383072373902),(2235,34426713326),(2236,66976494),(2237,30917873295),(2238,1182883607760434654767),(2239,22967089928777),(2240,16864778488452),(2241,16864778488461),(2242,29581719180),(2243,33618519730),(2244,3811453721503374023194),(2245,2365749485080650286242),(2246,31998186697),(2247,17004905992840),(2248,11839114910340),(2249,4620356245875953861),(2250,15145852540997),(2251,1163827537165161588665478),(2252,27824827531),(2253,4602202692574348450),(2254,2678969353654309),(2255,539329297475363698656260),(2256,15692245060237),(2257,2365785584796439774370),(2258,4620674075600714914),(2259,3898583210733932676),(2260,2586730590883932287510),(2261,15696548432521),(2262,2365369278208000687145),(2263,31452124813),(2265,32123213450),(2266,2310320026237037085),(2267,3500820990655270020),(2268,16590437715140),(2269,14327750274881580),(2270,156459),(2272,20072003291652),(2273,4620604874010220709),(2274,14246312750225),(2275,17626207205531),(2276,2365749098051476748450),(2277,11759356201950734),(2278,8213862748890262),(2279,15696548432533),(2280,8811378326978195),(2281,4512334934207005),(2282,185097),(2283,271296174662301883736263684),(2284,49888915),(2285,27836097159),(2286,15969947823752),(2287,33746426564),(2288,605636407174237379394619),(2289,185125),(2290,12531150965380),(2291,14175577119366),(2292,2365785303046307806370),(2293,10281059185871364),(2294,9023784316130954),(2295,13975596903566),(2296,3500891359399975558),(2297,1173570164832963957310),(2298,4403268670215762066),(2299,15147331832453),(2300,27417975433),(2301,14045251968653),(2302,3736101087988231812),(2303,12393708110518857),(2304,12393710260367437),(2305,12393708110520397),(2306,17626208783061),(2308,5118802502559740948),(2309,14592727393421),(2310,2254473557982238286980),(2311,14592727389828),(2312,17626203261628),(2313,62740651),(2314,4617889756733266468),(2315,2365583970761425308180),(2316,24204364429),(2317,20438914697),(2318,32930617509),(2319,3428939450392531495),(2320,28494080651),(2321,7297072978272909),(2322,5372024636390266407),(2323,16860746704530),(2324,14038541081226),(2325,17416687291012),(2326,1182631125189779562544),(2327,16934844335766),(2328,31326309001),(2329,16105636714148),(2330,3391712454533980680),(2331,17626208790741),(2332,14657823253125),(2333,3534861210083680886346),(2334,8954174696112712),(2335,12393711870980176),(2336,12393711870976073),(2337,12393708111568457),(2338,31328406153),(2339,15766344014538),(2340,32407133898),(2341,66431684),(2342,6020791612624887310),(2343,6886012574018337839),(2344,15146913442949),(2345,3212409045407784489),(2346,5857215541300956164),(2347,8918856801286309),(2348,10280714513697293),(2349,10316731856754732),(2350,27836108423),(2351,10280714513697289),(2353,62738063),(2355,62740111),(2356,5660997938939976221),(2357,17486879217319),(2358,13766347526788),(2359,10501661),(2360,10351839440555526),(2361,27835835019),(2363,114367),(2364,605636534014242895994942),(2365,20218434833935),(2366,6489131755068493864),(2368,14175577117833),(2370,14177456166025),(2371,16520348738125),(2372,8671741968487078),(2373,3322435247282680254473),(2374,7335808485148892206),(2375,10492235614279183),(2376,62738054),(2377,2364575727394846167581),(2379,2364575938502021897773),(2381,16933634019990),(2382,21239725623),(2383,21231849501),(2384,17626478000316),(2385,16383072345223),(2386,14595398087252),(2387,34426175164),(2388,61165193),(2389,10527830424705040),(2390,47795849),(2391,32930613892),(2392,60378761),(2393,17626474052791),(2394,4023837646518253609),(2395,34125183534),(2396,32929827469),(2397,10464725373572),(2398,64309909),(2399,39895598),(2400,59853461),(2401,25451545),(2402,4620602260527876796),(2403,10877042234505),(2404,3500503713500957828),(2405,21243959945),(2406,7297070828166278),(2407,11759150581194317),(2408,11759356201950751),(2410,7516303142908893722),(2411,1182847719083229604377),(2412,4439367835580985011),(2413,6909075002530364),(2414,3681987733368167082),(2416,7519155002404807706),(2417,4566279105339288226),(2418,2364612251259747990581),(2419,3898583417295802500),(2420,4169151857939541654),(2421,12114127033992),(2422,6943714475070604),(2423,14111160476296),(2424,15971560821384),(2425,1182883748497923013679),(2426,27566103185),(2427,3396510735978939060784),(2428,23660403725),(2431,529884527634195904992260),(2432,14521590422153),(2433,14664816235148),(2434,15102904762408521),(2435,7472843819360845),(2436,10066998415078414),(2437,26869010463),(2438,20426552349),(2439,39895610),(2440,17626477194398),(2441,22984404015689),(2442,32392946220),(2443,27405883423),(2444,5121056503409947668),(2445,3392909145705292296),(2446,8493546444507281),(2447,55617567),(2448,17626478012621),(2449,17557487739597),(2450,17557486934709),(2451,4620602260527085700),(2452,6363594053566636080),(2453,16930540701334),(2455,24204364437),(2456,17413864512145),(2457,28642219148),(2458,14592731589266),(2459,16520375747153),(2460,6903811391202546714),(2461,14045646471761),(2462,27836883591),(2463,24201998485),(2464,23380213643801),(2465,17557486934716),(2466,14173287538204),(2467,23101470237),(2468,3876132708717081),(2469,7613663600251013),(2470,4439684908055109270),(2471,42779167),(2472,31058662542),(2473,34010928268),(2474,31998188233),(2475,3176520986953807408),(2476,185157),(2477,31998188174),(2478,4293627070803370031),(2479,16519555760721),(2480,32399263880),(2481,7754674632481420),(2482,7224499296082059),(2483,32805067412),(2484,8876924474278424),(2485,12673600379178505),(2486,29581739660),(2488,3250235193510620084248),(2489,31061021380),(2490,8953342546199056),(2491,34013027017),(2492,17211874712234),(2493,8954176306725460),(2494,17557486934690),(2495,8953347646472758),(2496,8882978902295094),(2497,17349554258478),(2498,8953351673004628),(2499,32264725009),(2500,4439367419224727175),(2501,31191305352),(2503,39207586325),(2504,12531150966405),(2505,47266868),(2506,10492579215333419),(2507,25543127694),(2508,26751087758),(2509,9024754713187978),(2510,17479216476814),(2511,17350251357876),(2512,12390349482628),(2513,17626478012629),(2514,15835331120791),(2515,34426153645),(2516,65886379),(2518,64309892),(2520,25412061834),(2521,2328711811237892155540),(2522,60378763),(2523,34291966671),(2524,2787442124183280833038),(2525,45173397),(2527,3735818376060940945),(2528,14111153131653),(2529,28367202948),(2530,45176463),(2531,31320001156),(2532,31320001161),(2533,28507685469),(2534,7612355522146952),(2535,14595554095751),(2536,27687461007),(2537,8178677567555720),(2538,2364720687567690043964),(2539,4618312934497517621),(2540,4617889892538796553),(2541,25682863762),(2542,25030552475173),(2543,39919640),(2544,21380015758),(2545,14175577119369),(2546,12428896515683887),(2547,7754676503386245),(2548,3746602165178009931815),(2551,23801436809),(2552,12814752745297964),(2553,19361210896),(2554,12814752743973420),(2555,11969020128410137),(2556,62738057),(2557,20486871340559),(2558,16040144767620),(2559,25549422234),(2560,3699789372880132742),(2561,5388629661773728772),(2562,2365785831087581267106),(2563,4618312384736426029),(2564,8988608281543842),(2565,60395175),(2566,34020354733),(2567,16933231366806),(2568,11056491107476509),(2569,14592727393417),(2570,2999400030038834027012),(2571,3377775690885187002919),(2572,39202081293),(2573,23795670665),(2574,4439156109654961297),(2575,1163827537165161576342153),(2576,21380013195),(2577,8988607600222882),(2578,6626779440642093),(2579,6238580965450381),(2580,16386423317052),(2581,15697218472580),(2582,50147991),(2583,6202088480580111),(2584,31588968082),(2585,21381067406),(2587,27691655311),(2588,14039614823044),(2589,11839114910345),(2590,2787442124183145030158),(2591,17474108324368),(2592,2365477294646656792623),(2593,9024755130270882),(2594,28642219209),(2595,3536599571182667785),(2596,14114511200901),(2597,7754676517047945),(2598,29583829657),(2599,6885977045511994415),(2600,14038137638532),(2601,28642208404),(2602,3876132708717076),(2603,34426189013),(2604,4475982331013661),(2605,13449243305475131),(2607,13149888130190),(2608,20304695940),(2610,16797136160921),(2611,9024610562562213),(2613,1755653094604706962985),(2614,1681902506316208300070),(2615,2263913103353794081429),(2616,62750375),(2617,3843905729190507153),(2618,34426707155),(2619,17626468281511),(2620,1737170469836129591343),(2621,10915890115400217),(2622,32932976805),(2623,5840366359381545476),(2625,13449243305475127),(2626,17479216477337),(2627,29581740187),(2628,2143720649259030746248),(2629,9024618894568124),(2630,26334344288841),(2631,7296999017226894),(2632,2310319202811289102),(2633,8918854247750298),(2634,8172963624942109),(2635,13766081188486),(2636,1736990112672209195556),(2637,7335878853892539431),(2638,11971289486223892),(2639,9024135441238660),(2640,1533938089839831048),(2641,15691842144905),(2642,1159197603054450474839702),(2643,17418833472196),(2644,32932979365),(2645,25413637770),(2646,13836275226757),(2647,17281662946454),(2648,23130361487),(2650,28639849108),(2651,34291936927),(2652,31319214733),(2653,64309897),(2654,4602589926825755810),(2655,37797913),(2656,39919712),(2657,4758656093816885766),(2658,64847518),(2659,2347068377899075979404),(2660,17618529484877),(2661,34154340069),(2662,3970782161138698901),(2663,14522669627949),(2664,20708925582),(2665,28369562253),(2670,14595554882183),(2676,8882971787452497)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35410,get4 s35410 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35410 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x744e5f02081d12fbc5ae78a467b2fb8e5e014867a37753bf02282994eac02601283314e8c03200683314dfc082a1d9d254cac4f69e2932705b83d52dfceae136881299c8b7d4bec92292452f72da8a5d4a5c01e907528f326a12d49fcc328d052732bf8b1a3bb526f026a7f9499c5f214fa429493d12293183e148cd24e49f840648c51ff00fa451477cb6e3bf5187027a05a2f08471455ce4e3ce512f393856a3ce50df07aa27d425cc0a839508f545a4de50d508b543942d420c88e29650772b8a14940be5ea06ea63a163a09e05ca665407c9ae26c8d0e076a03e3c74fdb9e8a24125acb322c381b6084896a023829d3f5e1662f94fbb3ad8f5e3be4f0b8fb846535dcc0e1138f8634147df1f79589153c5561534be72b78e4e3d9951d253c6ea95748873599635113cc0e01c8861110cd668a8432f05a8225042cade1dc86fa3a740572ad8b222878b020a3844e2538056042832e5fa410b1108d760a382925e480a25f9836a2f9888643d810a12b97f1221d792604890e6058d86233940d042c06228790f630997f222180b622f810a3e7901652293c633d93bd35dc28e0a48b222c089723f544430a382925e480620d9838a028888a22f890e43d97f202d84ae0428f9e40586362878a2a14284421a48331015cab60158be70a38d75148cc06132a021015c94e2ad828e0a48fd6028838a01582921488be60da83ae4e94be725498a5148c9525f240572ad828e25382923f580a20078a1e8b9844e01594b23ee8fda1488175015c28e0a48fd6028805600782363c28be63ed81a23f6c3ae0eda9566254fbb0eb987d2f9cf0a0a382923f580a20e28056287a2e608da0923e8902e40788862ee8c2681a8fba3f68be5407ca1e8b988be24390f63ee80b63f6901d40bd79e5e6a71e0eb97ba15894553f5ca1e8d388893c2c2360a481760a38fd60538a1e8b9902e5e7806e0658fb63f0a0923e48f0940bc2360a48a1e8b981760a38fd6053805a0658fb63f0a0923e88f923c28be643d8c2662d88868e780b622f901f61f836a0404be7638890e63988ce2f94fdb02d84ae041a02222f8bf62214f0b304a7ba3c284513f5ca1e8b9859243b4ccb33285ca13b4fbb5e998820da83ae4ea4beb2e39781253c2922ad894e5f29a1e1138bea0a38b222c0896a2408fd65c288ca68c97320a497ca43d992268780720a38b222c0896a2408fda4079a3635a8e923ee501f02d8236313a27663884ae155a832408a0aa3e981a203fc40203f4fdb43d99220a497ca3f68c4e89d98e212b95d13f6cb2226b9a365de8d1e5974fd72ad844e0c08be93e6e616552494f2ad844e2fa828e2c88b0225a82922408be625383020a497c62339a220a38b222c0896a5cc8d8e3a49a2d253c2920a38b222c0896a25388c623097d25cc82923638e925f84beb0a38b222c0896a0a48902604979260388c62f9d70a5c589f65c6444f2ad8b020a382922c88be6240896a11398125e4980e2528f99113cab62f98292240828e2c88b0225a862e2fa90ee1138b8e0c0972d113c55a14c8556675844e638816a9d84beb0c08fba36b8bea68797ca68c88ca5c24beb2fa97c668888ce5c24fbb0c09a2e5f89a3a3e6c8c65c24beb5c288c623097d12f9cab618ba09a0a3a62a2fa817614c8be52faca1e0a38b222c0897218b82922fa8bbe2218cb22434be75fa852643b483b2e18b82355474b3818ddd107c28e8f342333698be608c8c263698c4e366863632d841e83c859e1d28d5608488391d2cbca3cca0720f4874a20b441f08c8c263698c4e32d88e62b78636366829243d8f9a355a06e6468d522e18cd243583d220aa0724658b0225ca39e0e29646107a7069d38771107c41e68e982225495793e6cd9a08490d53e3e7065914f8b2b58ab53cbc892269cb66577423308c8b8226a964636689a691182123a4a98a3e28f2e3e38e863a68eee2c0882e1d28ab53e3cda69c1a99225b96393e2c23226a8d9a0a48f7a3698c4e86a8d4d3b0cb6e25a4d9b369863d08cd64608c8c4e369991a3548bbe31d8d0e07685f23b0822a0a4828e3668cb62268f7b2b789013b0c2323698d562e1991a81b8c7634381da17c83d23c9896ea6496625968ec2277889a2279a3a2ad8ade5954f273698be508ccda608c8be70a3863d2e8cefa2db81c508cd6463138da63558d522ef896e2f7991a4a4963a3c986369c1823220aa57e0d9850a43d8cb618fa74e22fa12a08d82921a08e869608ef21ea8ba22559bd669c9bba02d84ae7fe4ba31429dfa6d59e967e99c4e02d84ae1a997d508ccc4e3698d522f78be62ef8d5608a8ba20a48cb62b7890222a8232007a4969d3895a0cca2313c9c9f62719665366c96e3668f263b0965d3c9dc5e8004ec3598965a27791dd366c96e7149c5e58e4d27146824e168a10e8de86212e7e3f26cf4b9b161a84a43b4a538fa8329262cb2e2c2a48d201db3a3b39b3d1b0dfb61b09f8d1f8cec23b1a1628f4479319286651c3c01a8b046c31e49ee5) (ReplayFast.packedGroup 6 0x66fce1a3d7a745388cad63888ca63a759bb270a28966bca1e819a08d640ccb26405967347a5ed3dec8a23de594f3869aee65358ab34898a9653d96688646f765386f5651cd3e65159a703589aa0cb59536549115666cd22a46a49d65dc0a624146f73d78eb63938b8a2878ad62da8e1a86ba4969028ef63a7a16a1bda0720d1996165ce4662e6596b4ae90ed659cebe86b8e1a2b58a1e8faa67e0aea25e865a39a3a7596315a995f4bf8771655ccb2978594f3868f5e990594b2938cb5264cabe2708991650cb768c4592f9f09115640c12e9c54c932ada0e236d421b0d18b8a8cc821a6408051043cc928ea810d4b0cd224b0592b7f29dd612c9e6d649ccb2371592332c99172b79451641cb6e8c559036119b7d63ec96e25c88728aa58f32ad91e2a0558ef3098cb541dc12e3a4907563ac3460f58b0e3bb58e734fa045638c6fe164513f22789c244f58df13f801e11b58db084a3de86058d7724a1867ae45831609c9162fcb0633858b70209d1e0715327356a4ce4c958af1da91122b98f663938b8632c8e8647ca222289989a19f58ab07aa879628c5863c4858d626c0320d0a32d621c58687b858d595c82a59558773639f29619e18e8bb58636758d86677585311ea8da73458472ca83d5247cb0e0f5484b247884960ec1ea92658372b78e9d60ce13e18d9ced60bc2129ad5823084a0dd605cc8236756132759611604ce962ad580723394915fdcd1e263421b8cc821a014566324689ca2d78d1a2de83968ad8eae59857f308280e15e9d7a65d457e32b8812e97357db021a0fa04d57d797582a95ebc8a6357579f006a8a1598d21a4888f7e449a59d29bcb7a2468d22927921a29b9221503ce428be4e5b810a42250347e31f88e59596e7528bb5143450a2b54b3d9f22ad4b7f2df876a5984e3318b81ba0ab837e5e74b7f5e996625bb972a2df8e329a383465d590ee101936a5f596424ca92ce13686921fa9ed94b3c76e5a54e332df96ee5e996625ca975659696ce4b383965eb8e315f5ca022779712871973d5ebceb63d7876e398a21a590969656a8dd2192847a79852cf4b392ca0d18b4e5eb975e3aba3a639096968f99712101936a06e920a84a812e0c4830689a829d596d7565b38f4a9c2965a3ada74e88696965908dd21928f4a39895aa11e8e863609e5d2dfd6ee5e996625ca83965b38b7e38cce325f5579f18ba5ea84a979d5f5d75a59095aa1db8eaa1e496952dfd6ce0e597d69a397e243b92ca5908b7e5d78f625f6a6852dfce422df57e33d297d643ba68e4b296ce0d18b8e590932a20084da7ba9eda20c97db38487e95f5c4065f5936a3d881ba9a988322cca1395f5c4065c093695f4cb0a8b157b700785055e7d7b65e757cb02fa5455edc2ae0a9a48a5ece4ce36e57af202975d5e9c3f2555579f82785895e5e5ea9228dc55e4e25e85457731eea52d5c0e5ea06e862e371a48a0ab4e331f09759384e6861f9a6463848e323ad8b860cd8b6e7c18e5a8588a96876a98a249a6f22ce83a213d42a30a885895abc56a65156ab3d59e4959bc9be444528f3daa6a6371a21a249928d599c1aa88e566310093f1597d3f210094b9596d75a3d69755595cf661d9912d588e60a48955fb58895f958dd636776855a6ef5637154855670b56338b08139588e0ba0ea56132b380fa6ea55fb8fba99a957a1793c4c0969e342eb3c482ea4e955e35a096a21f09479561db9614c9cf1545db3e77984ca7f753d370e85327b951175789586084942a5528d3e34e8d32545801a00995d618b8da636aa366127951e57e93d243b92ba02081b658391165d991cb33e972d445cb8e5748402445943672b91c9583e12e3bc55fb6da80960a753d357e829e4ae808e8aca9924f455fb02081b6026890643b9efe57e969a56ba52652f55fb57e89ea4fa840252c55fb52b84024f9557b0d783d5547c092021829d545c2125458aae26c8b320d7954a34f88320f75517084942a547954a34f95e256183d60f88b320c8a18220c957a0aa8daa682842210b929a4b892ee54592d5578c2120d1954a0f88d3e8945587084942a562958654795d618b87e9575c2aa02082a5574d4029b493f5573e6f65d4559b56e8f5256b55938ed8922529558b34f9549561c212561829e0aa857a1fa5587561835e0d18771561c2120f583e22cc8832860957b00980361da8139552c21226d89ba2cca731547c2120148d12864a3b5545cf529eb5513580a809543c386a0f55071ae9f19422c7de544864a42254fb2329491536c06252454a7006802e074549302d8c468eb54772a18a8a31c54677b885be723542b2159429516c85221589ae4445457a129456151852e75f5457154a849513ce863bc4e5f0588e5d511c702a33543364a829950bcb52877453736f8c4e371451f7569d5e1449d65143c51e78a850e78f451f14d851e788542b21489b2444404301098d9504cb7696a42a30a8a4ce36f540f2cba49289754076f98546152851a6fa53c700f8022)) (q (ReplayFast.packedGroup 6 0x1ce80dea529add836c26a7f460b30538cc274f8d0201aa0b1835c2727f45eab0539eaa13b9e7e1688c5a81a9ca9834c26206860c7313a27582dccc27b960af068a0ae9f841932fe8956064608f7f48dc6252a08d825c8ce2319fde823d41a7f154ef26194ed820c4b27f7607f39d9dc581ed6d2591847a56b606f56b97621819645819d72e5d4885e5c560434db976218695ad80fd76a20896d1571d462571949d7ead4b252b94b69a494b97d2c2527f45f1b12b956d502c0ee5025d37020a57574ce68a5325cf352794ca202949573bc4b64c45b63527946220094956a1d46218286064c44cdb3369f492ffcbfe5bc55c713690ed2e7c27609782822e7546b12e84aa12d9fde73b9de5502c0f257141e74c180f650241e307881e651a5a279fc9e7d1d7c59a16885a61d75983518949e20494c94aec67a5d951cb226a16d3dcd8924c04df75538cee5584b9f72a8b9e70e467b3dc972d0b7c2e22d68ff298c99810aed69a19e91ba0ae91ca73c42bb5a6847646e9cf20d9867a1429a860b7832a37d8b6a0aea496386a18a1428efe80c94550aec3660ca8b6a37d850a9258e1a2b5a18a028a3ea9d082ba65e850a3bfa0324ae597ba1389590b7dcf246e84763da97620b79d323618e9274d44775a6867a73c91ba11d91cb0b79d3e14295ae10da776779447711d9699267ce7e9b3447773c82de19e91ba0d997665da8f6e2d88ea6689975265e895a4728df6a6092de4b5850a2d99aee11d9b6205e80929d0a26e7de87fe0f581da084828a5919742655a49e348971648692227c68ff2449899e0ef5b6314292ba57f897165ed97a6d89cb965ecad6142a18a65e8a5a5cb927e7ea5b9772e85566e5602712d9d7946ed1ba19e6003207a2597e1e1fe3c65b6310d95ad66bc2f25d6599b6668cf233d9735666d76e33e9731653c76a54f57035a3885e5a255db05f818a4d851bb14287e919ec67a0fa9cf1424ce4279290b28804a6f18b81ba0a9467b5a690ee29b9cf20d9955a5da9a861dc835e6539752395867a5cb96f2424974246e97162b7a83946ec2122d682de83b9b6245297623ff862e7e150933ab83963958b5a286994244ea68237895da591467b56b8e565d4835e2de8b8a4b792d62db81ba5bc83963ab998244097025c58ade25ca5ea4248b222cb892624a887697491ba84b867a2fc5703998974258497623da9701660cb5a2868c963df9bb6245a329653c3661dc835e2e2976a2878b6a3958ad63868ab68fa96f20e79646372994e5cb95da8e29741576c8123ab966266697625769715653e49683ca1ae1c395ae3868ad63958b6a4b7a6ee998994e66b974222e8e923488c626605f870e582de97c83bd6d8e0ee44ea1568ad96456a1e97e73c5893624933203e935d624c0f203b959d47ddaba6d886a600451174458d1a345963d445d746348964939ad21e42a91f529bdcf20d990ee5d9969a556976a2d88ea60b78b7a68997526a1972e39aa9827e196d20d78e5694d96465bc87ee5d088125988396246a49e5d88a6e486862e0768f7e57583d69d0989139ada865cb969a5d9976a3a99a265d48ad62878b8a4b792d65c583fe4db9f865b4835e395920a2ad96465bc87ee204999a5d0821239a88b20f58b0e0e7a3e244580523db97628fb8d1aa639fe17e1d646207a25a7e0d21e42a9f7fa3d95ad6a1d76a6a197623db969a5d98ea668997520ff936e06e96461fb8d1a7f889a63555f1b226889e60897416a1d69a5d98ea668997526bb8ad64b792d67c68a4e21b8cb2a228e0a23f89266a15f1b0ff936e18b87ee40b5f0720499997bac6069dc5ec734889ce07aa1d57a4e3a64d55e5f3aa9145788c76a5b45dfb65093ed75fd53e8e9956573cdcf2749c76a4fd5cf35a696d25daa3a65bc5cef9e49b3d730ccee4fa55230d7882a39995211d7dfe21d79ca972be09a25b5c977c786a276c4eb3444821250a466f0c1866e8844a170a39ca926fc94a28542fb01e82f9215e12a0c2a02d214cb8a2148856444a45e08489be3cc83e1138ceb213887a55e5e0260f542a35e581ba0a848d78a688d5299c9c62995a473d99a45717cc4aa0b4dfb01e8df968cceae68c4f3f5168f3d714c1aa82d48872fe888544cc06644c5c4f300a8fd153c14a153561715596156faca9a9d2518712fa6d51b9c6e646145230188521113c956113474b39287496f9c28aa1d5bb72d6a7ed6eac0668205b9b3019cc16d5cd3634b8d3e4448bf1692e2f234b8d369db911284b4c532ee8c510e0c382a375a47516a885690cf668885a33202a2c9044c9c204456170529615673cac66734bd71098bd568bc0e672b5a272b0a5ad110cc421105a2374d83ae70b5a1f80b890d1c4e11e1c48a4d684c5d62bc59bb884877539acb8239aa6992bcc91a66e47770d1920a1dd498b2daa21a26285368c5499f2bc899d59bc852215966d681cf6688899e33d98e4e3888e2a382a1625ab59cb1db8ae61a08dd29e6a08a2f0812e420e6ce42047d781c87d5) (ReplayFast.packedGroup 6 0x72a8fca7f4432f0a480be0cba6aa8ac81350e9dde6304893a9f79ee61108c124e488be23d9fd27f1a7e201f8f8621842237798c127f8822270e84620e99e7d118c062072893a12ba4be408a0aa83443a7779806230481ca24e90f672a823a82b9fd1088cc127f881ca0889ee61189e7ea2080b612b8c4a0e98489118cc1224e90f6110dcaa47a905a3e4a7e27f4422300085660889f1a79f4223000856643d9caa61a87467ed85e651240031189f3a072893a23e9fde3629fd2371800270e854a09d82227f8a7f279f84ba51042232fe888682b91b2001a0aa06640037f488fa7f78bfa7ce8d8a0008462072893a088a7f279f84ba3118442142996e64c9caa1c890364578c8e23088f1110d06e3f09caa7b9856e64c422323e8dc67f49f3a7f78d8a1189fe232f8222142996e1109e7e12e85b234a85176f99ca9110dfe27f481caa588515088dfe232f945a23e8dc67f49f3a7f78d8a11880020228422072893a2e78886056828a02f91a23e48052456907a0889e7e12e85b271784422768621088c0be7f8808a24e99f267d813695d88be9aa8ae20d08c9e08895f67f1866e83c4c9f2fe888646aa0a20df941923ec00211881ca30aa79223e896e412a48923ec46200098421428c2a7ce81ca24e81ba15b9ee63309fd2365a97696088fa7f9a17e74f8c0a9228d027f191aa82894f5000df3a072893a779853e7f480027f78c9e70e827601ba0c26e64c9f7799f3a0009fde1318dc67f48d9614f8462072893a3279e7e41b9caa0a28d253f0ccc2166a3769f44d270a19321327dde67ce80023719fd23658462072a2b214f8c9e3498cd666c9cc5327c4620319f3a7f784c67f48d9614f81ca24e9fe22e784420a2859722f8135000df3a7f48d96779853e3048462072893a0009c3a165896e09d806e92281a282b8b663f09fe225c8f9224a8d02330a3667b940037ce9fd23658462072a2b2779853e304893a4059e7e12a80027f8906e72a8c9e7b98cc21668d0246891aa821a09220380068e04c9f327993141bcd9609785ae644862251f8b95327c1ca06e8cd6058842a7ce84aa11899f267d80be669a596a3088fa49494424e4a5762ad8052327837e375a211000c4aa14f8c129f885b246891aa83fa09293880028e050179548461349c5865174b9f7f89fd2072851772aa6b653b44631189b3e7ce81ca24e8b9e70e805a15282660688fb63f08fea3e49fd225b8d960298b9634985167f78bfa133a515145dc3a152805a072893a09981a23f08f923eb8fb63e8a0861459ee60298c364059e7e02d84b604188be827a78e412e582a2950173358c4e9da8505349dfd27f8a7e2302a75a7f945171528cc27aa9fde36285152e7c4627ce8b9e142996e7319fe28269fc63039b3e072893a6279fde13384879ea9eee9ac84852e7df3a7f48d962e7945e371989e1184b9f7ce9b3e7f48282365846207281ba15b93227b98dbe46f9b3e7cea4c673b9e7d118db3e7ce9de61308062072893a14fa382408a0aa2e7846270e4b9f072893a7ce9de6304853e6cf8062130a3824098f929fa9fe27f48d960a08d023309ee673181ba4c448f38269fc5072dfd20729c3a25494b107fc50a11b41cb52f81fe23c828e0a59fd272a9b3e0728576a5c9fde233a09a7f1890625294cd072db3e77981ca14285267b981628d981d27f8809a44c9fc523cc1fe52f81ce15985767b99de623ca3f202081c662d81667f48b9e3499fde12c9a264124d277f494be91888ee7f189b225294d6278931d2e7d31227e943923cc1ce15d850a0729fd107fdf3a07fa3f272a88f208d9fd23658b9e7799d727b9996e41b4b9f7ce8b9e13184aa7f7a55279f4b9f7ce9fd23658b9e37194412e7e4627f1894a50e48f307fa3f272a80827ce81c60589ee61689fd22e7931507fdf3a6cf88f275c9ee665b809607f9fd2365823634984b679f901646fdcaa41be10e168a555405e4c64054d277ce9b3e23c9d727b9996e02581fe7f48d9608d8d2672a90169319e7e02d859a4e3862222f907241a8fa28218106001880d405df3a7f48d967f88dbe169947107fd4be07181460569caa09380b284385a24c790563f181fe2719fd123cdb3e7ce9de6130853e522901641b88f1412cc067f49caa00b99f267d9fe226d8d7a26185d680d91c246f8fea41291ea74784b210d813690d9e7e2b8837a57d825a1d89351747cc4232388be7474d2b2618d29506c86201e9d3d4e5c94a8ce538f82ea0967f1806692a9ba9465d3964e348f37ce9fd2365828218a4487359a4f9072dde66cf99f61219fc602681ca54584ae50688f22399e7e8d38c5a6fa8e7646541cb0268c126cf806252290224098fa63e4915e072a0de2ee8c267f788ce461810679f80ae12760df0269b3e8b3a10622f8ad204180ae02c80b672a9e7e43da14a10741cb08d89fa28381ca82de0b634044877798c126cf806267c99f6231894a6eaa33a121951612b91b24089e7e9f884523169fe26fa8da661a849e))) (q (q (ReplayFast.packedGroup 6 0x8d14ccb1db813d327e47a5c54c8f5cd973a3d4972d2edde7a79a8a327364ba769a89566ca4ba3163940643b4b9f04d813e2b99b7d23ec76618848f352f94c63d494c9221c4ba6b4486b13384b679c40f321a940a03c8f52572486b4f08f524f2480f67999d228c989519bcece6ce465f95b964d18ec27a91a46233168e9a81f452351985a61689ca5122c0023648489145d07a189448b36f94c1112c44a6ac84ce776444b13184c26cc4417a4c84c212a9ad10cbcb8e5d842b3230939508bcc1292d9489087c23608742236eb865d064c19275941cb8978ba1064c53e78f414b0208296a30407f22f8cb5000c22200081ca24e807e7f78bfa0419c3a05281926cf9fd225b8d8630da09aa51a582142a0b27b94193064814a0728002088807e7f7810670e893a01684be79fa4c625ea8e272a9ee67ed8532188a0be9fd419305281ca000822201f9fde0418bfa24e81926cfa7f20229e7e3119fd225b8d8630da09aa51850a7b98cc23ef8d0272a91aa0a480be3fa813622f8c8d064c1ca000822201f9fde0419c3a2fe805a0649e7e7f48d8609a9805064c1ca000822201f9fde0419c3a052a4c6370897a72a9ee6055823a0649fc61d9a0f1052c07e7f78222779814a54584b2689414b0728002088807e7f7810670e806e155893aa0c902282aa0d606841072fe893a1109ee61068cc20529de60258576041a572119a09a7f99fc6211819e6cfa7f279f8c460cb419f8269fc612f9eee79f90e6a38a7761b58f7674f9f8e1b09855041c14a77985761109ee62fe81066cf82969fc9e7e8269fc618e8d627f488c208b8515041c14a779857624e810679f9fd2461919243a9eee23c41070398c66931849e8269caa02b9fc69ea9eee01990fa3ea9f4a041414b1109ee6330893a149814a6cfa7f279f84b29fc9e7e31184427b985263308bfa3ef9caa7f48d8634091aa824a38201da83674f414b2fe893a14890263e48d023619fd101fc22200081ca3698c4e1059e7e0ac9c3a01fa27621a80020888c2a19b9ee614c814e3308c4e369a27622f81ca24e99f267d805a1888fb63eb8e76828a086113902a2039fc672a85c283ca0727ed87660f4882d01fc44a0728002088841679f82b270e8da624e9de615584ae6cf807e7b98592330848a3eba08640a9caa0a4863901fc41679f844a77984ae6cf81ca00082220ac9c3a01b85563138da624e980a1219caa81280ba0528cb60678c263ed807e7f144870a4863d112c1ca00082221059e7e0ac9c3a3138da61129de630aa27619b9ee6121886b6cf88f625b4487072893a02d805a1218fb6188466f1578cd663746230538532067448722f8fa2a619fd1112c1ca00082221059e7e0ac9c3a3138da624e855601ba832408a0aa12281a27b9980a2699fd225b826a9229b3d0ace972779844a12b84866cf407f01f82b1121c296366444ba5c9de61109ee61498c4e3698f2672a8ba6404948a1129b3e7f188f663b44433358319105c222313800236999f267d8dc212780de0369ad6a658e663a698f1104db3e0a586410ace0a282484122118c1e21a80161148a2e0ac82da1a4a82674f42237f88002072893a32f822214284421059ee610685321499c3a779a97295c9b6a60f9fde7f9a09a2fd8c421889fc5105c50a32f893a12198426da983e25ea09a7f78bf630c9e7e7f18c427f98416188c8460cbe7761b5832e74f448777985569f79c39110c2221429fe232f8002072893a6cf84421219ee6106853270e8096a5c9fde2fe8c428269fc69ea80668cfa5721199fe61b58dce7e344876cf8002072893a25e9e7e1889fde2fe84be8268485188c002072a97272b44431109de5121db3e1219fc5110c22214285267b9855662e9c39088dfe200081ca24e82227f7888646891aa821a0a211086226cf866e79f87227b991ea3329caa0539c3a15d9be51c8e9461578c3230d9fe67f18f829dd9d3d19bc08a67c99f625e80c67b991ea72a829281aa57604da55a0d38ae247846231109fe2072893a22191b282a91aa8288fea7bb9fc61889e7e4619fd1188c002072893a25ea09a7b9857670e814e016819d110dfe2072893a22191b282a91aa82491a2821800277985226cf84427b991ea72a848a1189c39122c06e505446302f841e9aa9391110c1ca24e888646aa09277985226cf91b282a91a283f80021109e7e12ca83293d9c3a72a85666f9444377985226cf8002072893a845a55a0c69c3a01ba3d6067814a72a873aa0da7ad0c6c5668d742237f88002072893a088a97230a9c3a1109b3e9e4a9467b9814e9549e7e332905682a819e066806a01c823674f9fc695ea48a23d8b660c6813d110c002a5c9c3a7f881ca24e805a1108c2a32f897a1579e7e11ba1b68268416312809e7f19d3e2118c0e1c086d67f9832f7e38f823738bb5088dfe200081ca24e9de60889b3e0e99c3a01b832e110dee6053819e3eba08647a880e72a90f6a20432f07280027f882226cf83a670ea55279f832e) (ReplayFast.packedGroup 6 0x3ef9fc618ba3f672a40cf0e98da635880ce0a3829618b852a43b938e3018b8e55f40cf0e98da635886321428c5e2e18d3e34d8e4e5e581be033a7c62e5957662d95ca72c814a2e78ade2ad80ca23a93460df87dd2e5d92a052932e2e383d6a608b0e2ca8b322b99b7e2ada89622e40cf18c83a63178da634b8d3e34d979606f81ae03347df2fe9d2e8088b9640940cf14a8e4e6618b8618c850a48ca86e089822a9e880ce03596563e287de7b88e9d1f7e71638384a28c087de44b523314a8e4e4ce8ae64cb92323a7876e0d199e20e283d60e783315e5cd3e369979e8f397960209346a1c876a052876e0f5882e44b57975e7a3ce14a933a2b9932e0d197960e24c5f0e98da631788f2566992a14a8f822e3825aa60876a1db837e81e91ee7219cda0bc93928fc97b621b95cd317c6323698ef26828e167bb81ae06fa1522db9db60cd8b262cb8ebe2b797aea258c5e5e48d5e00d9a864d157af2b7a71685297ad7bbdeaa14a814a8fca9a1516d7928548b6e908a3bd0e9d45aa209e7e7b99de67f8852655d964643b84ae12c862e6cf9fde4d283a67f489fa58e545b516828e18b85aa43b938e2e396457b8cae64ce545b5168db27b896aea11876e4a285ca2e3a9817b8cdb232c944e197959a32785aa4e48f8203d93c17aad436773d5ae101933176de1523bc8e1a2db8b2e8c18965760c0da6b55d1f9c096d173bd5ae3d695b5728d4063138c2632da4e63565c5f3608d6a7f55b9b1d498f16cac296020a4d96c6cd8e63f4cd33138d56353a996334a29683a58ff63f9b2d172de6e7b685ca7f35a870de8e6e4a05a2779d9dde12b9b35668cd8e3609fc965acd8e35a9fcd317cbda317a95e030a59204c5917248a4b94f0daea4f09b3563fddd612b9e6d59cddde1499ee1091db2e69a82466a053234c89e6d079c1e67f59ca21799fb13eacfaa6cd441f034841d56fdede14c9c2d53ed9127ef88ce6ca45c3170967141ed07a519504b35894fa7ee9fbe7099e6a6ca946641254fb358890641e959a34f95be7f2845e79b9c2a300805a53e55bf64495bd41ec90641e970a64498fe7f2591323088c66cc58ff11784be79b58ef933940a4d858078828952536540b50294da0919ca212c9c79536dbb212c9c2d412c05a6014c07412938272c95ca1718c066ba825223394d9637dfca77584ca6cb515f0a5813d2e5cf924578c8a31190162e547df14a8e4e20a98de7759db62e387dd637d33a2b98a6a67599de0ac99d162dc17661285c6643559b56695b5615da821719ae9170d85672185c2723585717685ce78a584f6ac85266ba57b74e499169f156737269e661719ed1572dd8275985c671e55277b48526773423f08f82626a0507b519952641e556b70985327b555275198ba612f895670b533f2b98771079c1e61329b366a085e66c941e77779c7a1799dcd03cc1e64cf80f256d54733118c06322a3c692c452b51c852953ddb821559c79512c496126802e63f543b50e855651254ef9d48f3551fddda1499edd51cd47212c84be6ac538371e85267234fab6ba91ea6a041e70798faa03ea47a4e041e703d80ee91e81e5517daea6cd85d66a053c31729ad14ced47e4ce945e4f0547f4ee840a4cc54737769b3212b9e713e2ca1e3e254677ef9b2a12f9e69517c40a56b4f43a3a8b869598f422a286d9512ddde1789c79510dbce1559d6550edc321789b81506c59265a5417775855670a540b6f38246721540796d89522529c254f2de6e6b4825272145ab16a9e7678a85d672153977f39eda17585ca72790f679b45ab4e585aa1729ca54e5dee21789c8d4e3deda1499dd54c8dfce1789c9d412dd661499e29122c48a412800261d94c13ebcdc278f448b4c88dc61229252456938e3eb8ba14e3cd3634f91123298d2e3e187e23c453530588d594c8c48a000926223c8dc646ccef23878c4e461d18646c53175cd8f5a5cb531356c901211e96d54c3c4ae6c0530b3609f2d412c00236494c24128dc546cd1b23bc530795797b662140470118336071504b5139049494c42210a8b9947cd4be470cf5653251bf387a55d46ccb9a621a8cd461c42a335960d305cc16531504b412800236494c1456cb9a335997143eda865304ddf108a19638386d6377507b2559bcd412d04a122800223c946241e867637147e31b5960119dc4226618ca61f88fae108998634d8ca686391f234b8ba23e18f12627960219c8676370882e8f8820a166507b00088f21228d2e65c504b5189436180931940dd03612a84ba776503775984c679c501779b894a79a50139c196713fac50a6c645fb17e860e55d4fc39d68be53ebcd3e444842232987e23a18d5a580803e1b5a7b53ead30e4c28f524c14f871088e0e87b4a6b2e28a693e0e87e4dd4bef00b84fd166cbee723859a7214bef1688bed3ddd9a255a984d122cdbe12280027cc8d6a5304f2750781e24c54d9b83c8b6e3bc8efa87ba2c5068c0a625d419b06680060684d2b549a0a5349ca862a28c72)) (q (ReplayFast.packedGroup 6 0x30484b27f78e8618f829272a9fd20eb961674f8fb6547837e82484521a497ce6b74413033802a70e9e7e00087de2f29b3e10487de2fac08aa30808a00083ae4cb9d3ea0d86fe0dfa7420f54bcb0008bca70e441318b84112a1c00212b84be2a19de5104e77610444ef3589e7e3698c2a6109fd27f8a9461428c4a32f9ee6a20814e13b934a591905a278a5192f2c4be2a1dfde30aa58210447df79f800277984ae12c9b3e7f78da67f49fe23f29caaa0d84130eb9d3d08fc23e104445f46f8ef1098e0f238da2e500ac0ce00a82621178f4e2a18bea1f78c36108884e0298e4e349a93e8d28bca83c8b8665aa0ea81c88f61db829e0f489591f7c02a11782622fa8c363d3842221380a63938d26a4fa34a2a187de0338c06336a2ed349cad62b7a09d336d4c230d8f4e3938b862f2a0ea81c88f65d8829e0f48c8f0fc955d301cb0a8404beb1f780ce25b4a8700a863d1f8c4065d847df00a845e067826203387e24c5940683c87663e39d1e11e87dd1f8c0ce00a82621179732501a0f21d993121f7e20a79b445f098802a0338ef23878d9a83c845d16ad64a5948f56591445f3a1845b66894065cc4263116802a0988f4e393819e033941a25b845e16a99a20cb992916acc2683a88f62a1445f3cd81722c28971116c02a18f826206780ce11699a264a98065cc445b3d38e4e116941a313980a11785aa5cc445f5069ca24c5445b3d3941a3cd996a3369732404845a50193229189805098c0ce506842a00a8ef209881063ada2f2335927a56ca12e4a199a1098c0ee3bc8e1a3a187e26688bea64a402b00a826215797ed098c26200a845e18ba426596445f7aa826200a845e18b85cb10aa426691445f117826200a80ce317998610aa846691852a8aca4cea30a9a1117c26200a80ce661842aa119a4664a980663b4263117802a03385ca157a09a09845cb11788f2566802a0338c0618b95fe19790ee51087de25c8b663238da68d985ca58d801e00f876e12c83267329cb9323c62e43b94429e294391f7d44223c8c8e1f7818a36994d9301c0ce117959a3e0802a3018da664aa4ce5024c0711780ce5668f82301863225b8db232c8c9e3a18d26922813e2d9876e9b14d2703d866e63f8a065d94c5f2c3a309301c8f232381826f394da36987dd117c02a3bc845e1579445117c45e3bc802a03394363878e1a56095aa0bc9eaa18b95fe43ba6a66e595a241f94051f8d406116a4228d545cb510862e369a36658d929612c9cca6e5445f03385ca11747df16a8db1172cda664a80ee6018b8e5cb45ab501a462116d8fe882845a12b89526ec445b2549a6903be1522cba6a500ac0ce00a941a18ba09a25b90ee55a823610880ee0989986393a84656f8c02691904a501983e6da8e221db972a4fa94b29dd82e2561426325b940632340ef00a862e03387dd00adeaa11680ce506802a022a57602f81362b88cb2a4f8aaa23f876e83c402b033941a108802a03b8da634b8d3666185aa83c8e0e1f840ef00a80ce5068422691402b00a80ce50688f23e080ee3698262172a58230d85ab25b9079098dbce6b4826a79b40ef19793c203b95d21da8262101a07a6f3402b033941a3bca976033941a3bc8c32116842216a8da6387a0f211c8906006801e00aa0e2089892e34e960d172da2212f9a6a170c3ae6a645ab30193c2172827e9f9445b18c80ce5068fbe1168c5e34985aa62d85c23cc8b860228fc22e747e3661842230d87e283c4d272e1808a1089292a118e4e3f0a93e29f8b9d317c0ce18c8fbe116941a19785aa62d85c23698f82022a9763dd88323958b9e2b7a93d116c50a50684223179292197a846591934a1168d3e091963e2789fca12f93c9116c4225ab86d611687023499a413efc63214280ce5068ef2301a976317cd6216a8da672c8c5e6f39e2a4f29ad279b8bfa016814e330895297f4c5f12f9855301d4622f1d64610193492e5cc2a36c47df0e99419104da6a6e0825270a43a75118ef1033c0ce15987dd033c0ce0e98b9679f9ee60a39caa17182966cf8bc6779857695c841243b8ef26664bc712b95752e5c3a60a580ce1f785762a1819e3bc8e8666895b12a1db1a0cb98fd1f7c0ce18d44431db8959104c93a79fa9728269fde7f1917a10443a7033863d067dcee56c410756c95ae3d595b9033c0ce11085660679e7e7f881060a39caa7f495fe178898626d963d067c0ce159844210a819e0a3829650a8db257fa97226d845ea04865e56693220e99a25117d44e36c43a72e3976a3489741067c0ce041c56618c40cf033a97215d809695ca09a119a02a0e99e7e7b99fde7f99fc672a85c6041829636c9fd26cf9576252819d041c576a5c9fde073810636c43a70338576025846e2f1a5723bca02a119a09aa5c84220e982961178e4e1db8e9e9dd86d62568a862a3a21203893cd117c906566865e327946672c9912232845d0e9c0ce15d8631033c3a636980ce79f9ee67799fde7f48cc2311852612c81060ac956e) (ReplayFast.packedGroup 6 0x949c8e011862e0cb9c9d011c02a43d9ca6316842667a9872006979e3d09c9a01185d2197472300a90f636986773708cd2170c76a0f98959094c25218b85c25d88b8e4e5425318f802a43d966e316842667a801a5e7804619b82524e5a846197466fa048f8118ac62a3699762190cb8e6cb462ba5c9ab23049aea33085b243b802a43d8faa517905a3e48d0224e85c25e799e9170c62e59245b3a5c802a14285c218a85b2613462b0a59b2a32c8641170cda618d45b3a5c802a43d93824e3825259c898614290f616c8b8e5d0959267a45b3073a6b64d94543150a635167c3f2100955ea1993f9166c4024c0454f67e9459150c63a0929c9114dc5768d0446f11b9371145deda14c9c2912ec3ae4dc446f10194c1104ceb685443af1f894c108eda6a14c9ae9032d046a6040630189826522406b01a9c2a08e9c9d01ac26a0949b8100ac02a01a9e7e7ce80ca0eb9fde36284ba56c43af00a806a79f80ca7ce83ae56c8d967f443af12a84b651a9de66cf869230aa97696086d67f99d3e7e38dce0eb88be23d8dfa7f140cb3719f3a32c80ca0eb956e1049b3e36f9fd211b9c3a163895241ba4ce72a446f7f49f3a4e49caa41b893a823441332c83ae0328d627f4828218a9072824a0a25229baa7799fc682ea09e83c8e2a1bfa6cd0ebd9f667c84aa12d946a7799b3e1db808a3a68e7605fc13a033c0c281840cb142854a14f9c3a6279de501ac02a01a80ce032817d0e9cd9261d40cf00a80ce371419f166a8f1064c08a957417f56c8d924c240cb01a802a03380ca313819e49e8ef23879185032c0ca56c40cf01a802a05f80ce32c95ae49e959e46c959a34f95a655d89d27ca8676456417f00a8dbd032cd9203240cf7738489011e1a2011979101ac02a01a80ce05f9e3e36483a640da97606443a705f806a0e9417f033806a00a83ae10484ba3649036a5d8ef205f9fd9104df2e360841270843af033806a00a848a0eba79211b876e36484ef4fe84025d8446f03383ae01a802a61d8413a5d8ef205f9f350ebc06a00a83ae12a8d923a18ef27788ecea749dd50ebce863bc9f363b384127ca8d8e5e341c314281c1033c06a00a80ce78f9ad221a83a700a9e3e3648e86064cef279e817f3b3976d033c06a00a805a033854212e84b66cc40cf1228c2a960817e12d9a9a03384b636480969d68ef219b976d05fcc2a960848a73f83a60258f129d6845e1d99f367478ece11e964d033c3ae69a40cb35a9f3101ac02a37184ee00a80ca0338d62494819230aa7921a4a97605fa5821b59e7a2e89bce7369e523b3806a373853636f846e335a46225b8c062138dde2fc419308881920a290ee29b9e6e9188b8e405972d13bc02a0329e3e0339ad2105886a30aa582736802a1228d6205f84ed11bde7a79a8bb6255920505fcc2a96080966278f1215b81ba9d6850a1a486d678a9e7a7948cc23b38c0a3738cfe46a91e637f8a2e8418bb5032c02a371817e11ba9763bc808a00a925230a98429e4a58216786d632c8e9a39d876e04e803a03080ca6908f8a2ada48a20395cd11bc02a033817e14584aa08890360a28dbe775942a2e38e8646c846e77845173718516a5d9f363b38ef21049765145c2220a2841236f942a3a191b27cd846f3b39765104cb8e7ca43a70eb9c0105fc0ce00a805a494848a0e984ba12d9b323a18ef219b817e029809625b8ba65cd417f5d984ba12d9b324b992ea3a182369e3817e1db840257443a71229b0212f9f2e30a8cb23a68e869609f363bc9cfe3b3971e03e93fe1dba0f25a88a5a66b417f6ce8c0a30a8d629e3846e1b5850a6c596023739b3616c8cbea4d8515033c02a12280ce05f84126b4a9763bc83a679e441300a817e78f886a32c8e863bc841279e44ef0eb9bcd05fc0ce00a817e371a79232c8cc90e9cece5d984064dd417f12283a605f9b0212f9f2e32c8e867cd8ef2104cece4dd80f65c743a7025845e0e984ba12d9b323c4876e9d6866e4e793fd0e9db0212f9f2e3c48cb21db98924f980f63dc417f12e84b669a9b3230aa58217040ff2c3a90d033c02a03f9e3e0339e6d03fc02a95a8222708805a02080fe12a997e7cb8e7632c8b9d03fdd9e77580cf2e382864db405b105930e767402b033802a79f9c3a104817e13b854e779823656c95ae0e9850a1579ee655d814e1719caa0a49b3e7f4805a03f89523ec8f9d0e9d0ee0e98cf256d454f01ba8324088fa656b80fe6cf829272a854e7f440ff08d800202d80fd13bc41200a9dce000417f104802a00080ce70e817e18b90ee155818a7799cae568417f358841200a80ce70e9e7e2a19de61f784ee7f78c462fe8c8a464916243a93322fe800205f81821c8a0b52a1cd6215594727f78cb256b93327f48a0656747df70e9b3e8369331104c0ce00a9c3a79f80021048a866cf87de0228bca0a49caa7f483ae3f29d3e7f886fe0dfa5829d087722569afea654bcb70e8a862fa9b3d1f7c02a79f80ce70e84122a19b3e0009de6155806e)))) (q (q (q (ReplayFast.packedGroup 6 0x4f7454f1da9495148c76e4fe414f05396bd13bd5220d7882a49344bb19286c5122daba6a786a2004446f2d4a145117d4b64c689ce52c432f53e832d116d1964e6402b00a89ea271970d112c066713441727389fa5d043e704b89590e9cc1653043870a2a7c5065c14e06543733939835032c2c619f405b01680c90cbdfca6cb88ca7ee413f04fa5762b7808e23f42f73d492e1098e6ea4db4103008867d03cc08658c40df23d808e32d888a0dc8c51016c40aa6040470d1932d00ad7162709741002c05a1059e3d000c02a0028002011861e25e9f3a7f88d72037964a16e85be7ed84f272a40df25e8dbd000c02a002861e000403b1559c39000c0467f8802a002800255d803a3598d1a7f795ba67a986a00ba73500ed5b236c9fe243d99ea72a80de7f489ba26195a5000c0467f8802a67d99f20008d6600e9fdd000c04600a800267d99f203c9516958a55a31a874e63c838636c84ed03cd9f667c803b316986a6fa8101002c00a0119ee600a80f27f88c66127803a006a4c6109a8e272a9fb681785ce08bc3c654a41033a69b9903ccd6e7f4406b01a9869002c0467b9802a03c9f3a65b800a9319caa168a10e821906a189825e7f4400b03c8046000996e43b858e7ce9ee600a9fe2169822e5d8826208d81ba189973241c906a3e8a0860bda10e001800a72a828a7f49b3e10089ea0404263011802a03c996e43b84ba08bd9f667c8db623e98a103cc0467b9802a03c8c66931849a72aa8e21ce9fb61b085ce58b40f303c80467b9802a7f8826272a85d659280467f885d6000822e70e853243b862e2f142637b9872a13c873a7ed86c2174962d08be97236c40f30119ee6330802a779852643b859216180f2319a7f2127849a6cf822e545a8e21ce8da61b096f503cc0467b99de614990ee16185923048cc200a9fe203c8d0224e8262592863e1758a1508bd0ee56c822e18b893a5e742637b99de614990ee161859218b979e67a8db103cdfe214991a282191ea72a828e43d8db218f404701183a6098804600a80f22e8861e642874646940f30cb826200a80f215b861e59640f303c804612282625d8802a112a4c637083e6323444b642964a13c81e50cbc26201182222e68162356a2ee3b19971098c04612280f25d88f4e00a9a0a100859e4fe80d21da8495094cbce2f89865079c52263541cb1129d9e6c084ca7cb40f30118dc603c804600a81ca1878ba1072c02a03c8c6601184260728d2e66199ea61a861e0068b9a9e38c2a8639b563e18671072c0f24d4802a03ca4c6319804695882aa00a99ea00e802e03c8c6695880462e68096329a4c610981ca5668f8232c863a32780f66c040f30118dbd03bc8125da406b31699ea0379d81011c02a011861e01a802a011897a03c8252717863e5d895b203b82920cb40ef71795b200a8046592856625e826207980c69588bba31a80ee2e18f42a3aa7361d698f2007a0a503bcf4e3bc8e1a03ba356116426300a91a6011425301a802a011842631690f695499ea61a966e006802e037a7363d38ef286882523868e828d3a1c103cc63601ac02a011861e01a80f1079c746079406b011856618b806a36c42473958f8901ac02a1098c5a43da55267a966e00680323cf824601a866e868a392094a4565019361091db2e6cd9a8209189864d940f300a804617780f236c423b2ee8bbe2fb849d03cc04600a99ea00b84f5011c02a098a4c637080f201185c23d3404700a80465068262319849e006845d03cc46e08e802a011941a0988c6612780de0068dc2931a7f218b8da611780f111bc23a00a80465068262319849e03680de370a4c69fc97be6ba97ba6a0854e16c9b32360846e59245b330a9ad5153e7f29319a8218b82464d2846f173846d08ec02a011941a098a7f243ba09a60095be08e956a232940625b89065c2426300a8046506854e16c862a717864256c82623d3a2ee393856a115a93e2b98ade4fe80fa5c642635068ef203b82621164643153863516cc54e00a804650685b2717976219080c6022a56231aa0a6a4f45b31538046506862a00a454f153802a011941a18b980236c454f18f8db2011941a00a8c5a18a85b2958854d18ac4263168c2a43d966e6198f4e8e4a25e62f960d16cc02a43d966e011941a30a8c5a10999ea01a801a19ba78e3bca39289798be971454f00a90f6011945e0919349094cb6e8e44047011802a094a7f215399a216c454f00a8252319a06a094802a9fc8c66011842618a862e126849e00680de5299592153867661e84662ef8d5e0f98762256467743b947e613938e23385c29c58c9d18ac252358802a9fc8c660118426126849e18c803a037979e142857624e945a18a80f303c83e64cb40f31daa71603c462b9fc9aea6ac9a823308c1234091a2821a51e11be8e26c942530118252717976218a829611b462b71785b356c976218d85760cbcb8e637425336c804700a8c5a958802a43d8046358867665a404716c90ee18a802a43d8722) (ReplayFast.packedGroup 6 0x12583a650d452301d87e63c188325238eb243b85ba4f592424f893de136a26e00684964ee83a711e9e2d0b9d3fa4f593a63d585a501dc0765d9876e4ec80770e980760b997690e9c76e0e944d32f59e2d0e9c3a60b9a9810e9c95a0b993f61d996d23a98e42591881e0e99f823c743a73438d2255297410b9c76e0e9876e0b993a61d994963d49462207a25a48790aa13442e7986876e25683a60b98599137c62e06ca9590b9c7663d487f20b980761ea8456100949688f921e42a949651884d3a3d9435115c62e3d4924249285ba4e9863a0e5921a878866e135845620ca26d115c45606c85890b9c0760b9976a1db82e65bc82e601d8f4e4fd9762591a2b648790aa1d99f7e5b442e70b994c61db91c50b9c7660b943a701d94ca10094010b9c2e60e9949d11be1565aa94610e9c76e98642e711080763d383a60b985210e9c3a63aa8b4a11b9cf2525a25a39092268f9917652b8cee52c871252e993a2838a1511bc46e100859111bceaa2d28e4288f880a1008cee489a3e645d846e2ae8b7e1db85b111bcb4a8f9876e0f7d3ea13793e50e9d4ca100859d0b9c40253040771db80750b5e69e49a42a32aea54907cd53e11e952907bc40648d418f9838b7d01dc95a13b8075042ca1e2b598f101dc95a01d96f201d93f6393818e3d9813e042a97e56b971603e8f665b4833a5c5975252f82a20b8a9425cb418f01d97661fca9820638ade52f97625b493f656b964620081ee5d481f219e8ac20b8833a06e8c0625ba2ee2169bb644e914a4178f020db80e60a78d0e0769ee907cc1f25d088a2860821226e8b323ca83dd07cd6d256b8a1a591880281e8b624b792d62dd8cee347972e06e81f225b885a6ed913a417872226085ed07cc1ba2e1896e21da26e3ca9a361b69e9d07bc71233b972d063d4be4fd9716044d76256b8c8203e8ace5b4833a591a07a81b8802134903a40f90a23f9910a1cc836e29d82d20b888de5d4885aa5a407739380763d2818e4f7977604f810a25693f228693e64ff8b4a5dd93a63d28b721ea93e24f58eaa0e5880207b93ea101930256293ee044891a50484e64479a1107bc2a29ef418f01d8f4a39383a604f810a2568aca3d287f2142840252b9256497949650d94ba51880fa0ce840a4c6958a52d82a252c8992a50846e07c81ee0b982d6063410b32c81090e9c3a601dc076256413f3d98e4e38a8ad63888be689986d2213407701d813e4f842ef28089de0bb93e504fc8fa01dc07639387aa1fc850a15893fe491923e4f793a64ee8b4a3aa839604f93fa3d9810a17493d64f993f211e8a1a19586fa459865a65086f11bee4861bcc4064fb958a4c0465b2008396459916a42d9202a0884e23b6865a425465730f8c7e1269ead04fc5624e983964ff8eaa2d293ba4f787f201d87aa1be93f22ae8cee4fa8816137916a4808eda37986f289993d611e8802199865604f44df1018b924c089de0bbe1c64fb413f2b78cee4fa8a1a0e58eaa2d293ba2dc916645a905e42d910e32592021e984e22458eda1378c0a0bb93ee81288a2860813e85242ef1818aba48f924617b819607c81ea31ea1ca4c082ee06e8a3a2169b8d205ccee28693ba48f93e632093d6200860605346fb8998951158c7f201d8e4e1ea8aca2058b4a1588f6604285d2100949652e943652b833a03e840a4c6958a52d89d2921889e45a916e480a2163f88eda57a88d9174ce2a2b58e9d158c56210094c250d87aa2b28cee52c949652e8b4a1bc86fa9619b6211e860621294ae0dc85d21028b92285d31a277a1c652d45d32b28cee52c833a49792562d2850a459916a45b90a232592023f887261cc8eda1028dce3918c0a339931a32a918e06ea0aa409a3520668a3a1749d3a3ca9bba6ef8d7a6f0484b03ea15e32084d2410917d158e266a2984025308cee52c445333c93f9065c9de347a459053c3963aa8b4a2dc8a02857916645a917233a8ce642d872248091d6a0887a63b699663678dce137884901dc7f214286923a686f289986d21be8e9205393fe49292424f793ba69093fa33b986a4f5847a1819d7a73a9eb679380763068452158857a18f902278d9be208da0aa0654953a2985c1053c7f21b486fa1bc8e9a1a4814e100925a4989a41213e8a6296884e2238026690414f3a4986a961840252594c250d860611e9d7a793856215e863e78d9be208d814d23ec40252743a710083a5222cad263c486b0dba19a2e4481710094c5166c05a16693191f8ca0627e97091f7e4264ca8ab253b475b1b495111c8ceaa0e5910d1b1c2d286b82e91b0c4b26b8467721782e26eda04e904439b0e6949d0a8c7f218ba5ea82782a119cdd32530466f3ab87a5190d66625b463b4f8a23e4f7462b320910658446270e49541187ceae7c1426f09ba85e69f426f09e825609b9a5d177d1165d345d37108d8670f45c373093fd16ed3e220293dd168c5a254b96dd168c81616845b34fa87124f945a73ab9141168e53a54f459f1db9401164c76e)) (q (ReplayFast.packedGroup 6 0x5a9a23e390880a3ab92268f991765a287ee5a48817084a91d1fbda1a277891a64e968e9bb96951c5d2aa4bca3a64a7414f05c83461b487d60008ae61da863a053964e5b695b61db847a5a8864a794a08a19fa12a172414f05c83963aa814e49d92a64a28792199c76e4a6414f3aa81720d18f6e1da8ae618e8e4e21486d20e5876e3a487ee1c588161ff8f2a053864a2548666a1495b1254e852592414f05c83464828b8a4a896d656396265b3860691c8f8a21596c23208cee676814d205e3b2a39867e5b39642a3595a91fbd67e5a79582587880211e990e7999e723ca8c8279d968a34792825a447d71f087b21db96a11e9d93a814a1bd1d7c3b671b471b3599f5d18ecb8a1ca98461b645ff95ea0f2027a419172c3462e2839e88483d61a082122f48dd617d430f39495ed05cc172166424734e8d32583417305c824615a830e3d2995d0c3c1721dc84024f88b8a0d7824639985caa5b93fe3aa87164fc8f8a05c856a4bf8f664fe924a3d18cee4fa882a0d78e669959afe0f8830e83845cb05c85c9091c1720918771172c4024f642471008245170d0ee1bc87c604f44db1b4813e57887ce134c7b25be42471348e5657481724f686c6500924a4908f4a0918b4e4f883963ab87b204f86f218b99264f984da4fc8a1a16393ea83b913a0f79df9163c62e06e8c064a344db18b9926386a1ae9258336388a169134c40205c93da4f887b25008eae0e582460f793ee4f58d222048f16299921a4faa1e21fb84d243b84d618b81ba976a5e90f7c3de2ab835265443df084920a64b424710084da50081724f682464f7a3a64f84247091a61e0d793d64fe84da5008b4e8ad8e5648991760f7a15e2ae93e64fca6ee94d93ea59893ed091c35e50084da05c93da2e293fe3a987164fc824605c93da4ff87ce3db93fa50093d634684da2d393e21b4a2b67f8922635589a245da1829b844e7390881ea27417310081710bdc2f64bb431f5cc82e73d5973905cc1720b9807604f8f4a4f887c29d393fd05cc4021d981720b9a81a2d3924249293fa13984060f7a15e4c08aba4f993f22da831e89b85fe20c44e7459a15618e94023d7a74d115cc261f5417310081710bbcd1e5ba41734ff876605c93e24f793d620087c20b980762d38b72166862e16393ea0bb8f6656299ee7ce93ee1d7891a13942ef16687c20b9845650041734fe859a1d993fe17093e24f793d62008eaa0e587c20b98b4e06e82ee17284d605c87a64309176857993a4f9a6064fc45cb0b981ba01d85ca4fc98e2a2945cb0bb93d64f787c201d8b8a4ee881611e8ade79b99d61b6458f18b85ba29b81ba1638cb25ec43df85783dd0b9d0ee01d82e604f87ba98642e701d90ee0b9871a3d985ca10093e25dc93d523eceb248e484b3da9a151c6c40243b80764f593e250087ba1fb8eae204813e878921a3c5a49e34393ee5528599184cb0e86944db4fe8f5650044531f488490b9c4da114807610082e517fceb63d787190b9c63643b93fa4ee93d64f793e20b9861211e87ba3eba2f1136d0ee136882a10082e70b993e1136c63601d840243b93fa4f593e217f84d9212c7ba5be44db1ee84da7ae884a9099f31114c40243b84524ff48df0ed9bd1212c84a9e29eb9213c13e1f490ed212df221799c91177cd621774657195a1510bec6aa0be47fb50a8d111fcd42a47e47ef3aba4d11facf56a48405b08d805917ec50a17e47e701d91b91d6cade9b9474b0a29d351c8caa66fa471b01da1d11c4c0761c646fb01d87f91bcc0761fa46d301d87ed19eceba1d2467732698ad19bc69242243370cd8989196e6da63e44e71f084e5195c33639645f728a989917bc4be52445bb18b902d16cc532a0a451f20798a9143c50e14745a72558d75167e1fa7ba413f3d2800101dc07604f94bd13bc9228eda1f20e8839e25a8051134c81219b40771db8075044cab2a168f3901dc4d201d813e5bc83961f990ee4b592de1ea93f60448f62384972e13b975219d8fd65c544ef01d8f623ad813e4b592de38d8b6a902a1ba1d6411301d813e5d887e643b811205bccf65cb4113044807604f84d225693f61f9816e1c497520b890ee5bc9646136976217f9831044c4d225684ee04f97164fd813e04496f1134c76e1d9895a01d813e1f9976a5bc96d220290ee591883281e948e13684d1164cf5655942e70b99401158c56228096e1158c9de27d96ea87196e5148cb0e8e343df90083dd04fc76e04f43a724895de8ed966505bceb62e295fe1f7932a13d816e3b9948504fc3a61d98076166895a14884025329262496a2f23438562485a64a3f5813e7ea456301d83a6256859a1d9852210094ca1f98f5e1f795c6525946243b8e6218d85f650d452301d87e643b94024f593e24f78f5e1f784da148921699293ee4fa8e624ee89c611e9e31148c0764f887e643b93d61368f5e4f793d643b8e6218d85f64ee43a701d87e625687663c18832523859a3ac8522100925a6609462571949689b801a) (ReplayFast.packedGroup 6 0x6384da0e581720d18b4e44ba2f21ff8e62343831e84a88160c482d204fa1521ec95825a7969659f961e11e860628684e644ea1be3788ef10c7d36a4dc934e4d5934a4cc863e18182f219298510c4c03605384da05c8f4a0638262393856a4bf8e622b8810a0d18b8a84a812e822867a0c183125d596965b38b7e59095aa27d864a929431300d8f4a136856a8bc81720d1920a205893684a82d204b87aa343912e1ff92fe2b883962e28b4e2868aba0c48de23ba8e8641fa1be242a7a644e889a2a4a056446839e0f3a4160a685f20c7847e139847a12e9581139d0a2417872617a864a1e5968e650969111fe2de5b1431f58784ba589431300d8f4a15a92fe82282d2136a2f205c83464c98e6244b88be042850a0dc8eee32b8b0e960a39e0f58312560951a563957619280127969fa676f847e7fe43130768a1a34387fe0e58b4e0c4831e139847a147969e5d1864a85c451f11e8b7227d9eea78c9e9679690661e5893e45344e72ae8b4e5b596ca8e5911e3fc8c960ef895628e431f592961e589823227d864a3649f110c4d7325a396c65c9963a19289de92943072db81ba977829e19688a6015426305c818e2b8803605383462e282621daa12a041a90a9bfa79e2c38b2a2cc839e57da4160cc8972028831e16a8832200847a6f489567a0418f00d8f4a063814e15a92fe13681720d18b8a0c4830604fa15296287b25a5929e5c0967e5878ae6393a2f23989582214847a6478ab50c4c0363d2818e053856a4bf84da05c936a4dc934e4d793562b9912e393a2f21ff934a0c4a21aa3893628c9933218f885e181847a79043138bc8d0e0bc923a3788e16381a1bea5e913a4d990b6446898e2bba1cd0c1c0363d2814e136817207bc56a4bf83462e28ae63939aa28bc85ca214837e2ad8b2aa6983d601582ad063c03605384da05c876aa428b362ca8b0e9bf81060d18ae63d28b8a3bb8e6e2ad8c6e16a88322e3880211e9e85042c6f29a3813d018c51e87e84e500dc40600d806205c83462e2818e4da87161db8109063c0361c58aba48d923a063806205c876e4d385fe7978fd64dd418f00d81ee053803601881720d18b8a0638716101810b4d393561eca3a64de8f6666f8e4e4d2810a4cc86d288d418f0538036018871617f84060a8934e4d7936a79782f24dda27a9be9361043e0ce94083e100dc1720188036043876e0d1a47204ba12a482990232c9956215890641f92a64a68be68e992ed043c17200d810e01840b704ba12a2b8834648283120c1876218e80b5043c12e84a999622f823635883661da876e32c93aa24180a283ca26e20c8fd63d986d21f59b3e7f79516043403705c8062063876e0f791120d1a4722b68b8a1da99ca00da26e681883100dc0362f692a64a688ba8e98f8a39392ed063c71605387921ec817201883de44482a22d38ae61fb896a260818e5b397122df973e2e4a3a6459975e446a6265ab498305c8ae601883de4449e5e26085ca822898a89e96c25c7a3a68899721262d6c65cda3a68899739172c5ca1dd49834ada27a4af496b0b482f217292ca1dd47ef05c8ae60f791120d18b8a24e8e322df86f20bc87ee4ea896a39396ae3d988524b3496b4eaa90a20c8b0e2cc839e89ba4169f347ef2b991120d18b8a1729d3e0e298961dd8e722f6950d1e4c172018814e0f787160d18b8a2d3929e4a6967e5a28ae65a495829219166855a23e5a98e4e5ab8f66a3b961e214847a64f8ab5018c0621fb814e1c581720d18ae6101879247b49533a4919d1e4d3321ec93564dc83962f1863a18f86061e4847a7938eaa3d793751fbc06205385fe1c5c76a05c45ff10191ee7a49379053c76e05c40b7014a02e5fc406305385fe05c8b4e2b98e4e1dba96e3d7a2f266fa8ee1c587b200086f201892a64a292764b293aa11e82f273a40632d381722b98e4e1dba96e0d18f5e8bc99bea3b87163439aa208d83662e287ee84a812e0b4a08a018864a25496d5018c50a6719e626c8830e4a080b63548bbe9609dca12b8061254ce4e482958e58996ce1818aba25483d608496ca27781962e48c7645a8dee0dc49532e28b2a0e78ab64a0a02e22696caa2489de47696c51fbcd0e05c83462e28b4e2148ab6671864a1fb96d5214c346482a0e20f5839e87a8776905829d1fbd58e58996c218186651c5cd0e0d18b8a59f969e58795825a5847a181993e2ad8c62199968a84a812e4a09ae25a48d520658bbe132a58275e46678578a02320a65117fc17217f92ee4a9a3a619945ff05381720d1920a2e28b4e2b9876e1da87161fba90a2c38b2a0e7867e87a877617f88528e9864a56e89526c89dca12b8dca798495339c8e922ad8c6e6c79dc275884be6ab48532d381721db876aa42839e2cc87160d1920a87a8b2a2b98b8a5b796d621496c20c3a18225496ca3a18e9232b9a1a641891a5b149532e2a14a5b29a1a245891a5b1890ea4489062a488a60e788728ae48535b78b4e8579166855a2b658947ef59f969e))) (ReplayFast.packedGroup 5 0x2a30cf8e6a85342631f38475085c54a7ca41ef21b8a4e1d68e0a63e417300c8a21053c61a182957500dc406053803605c81ee2878ae60d192ae4ac935a5bf920a91ca8e61da876e393863a6728a6a5ae99be1369682565962e66e96fa1b487ce11e830a79f80523d98f2a22c96f60bb9e7507bc21605c8ae6053834600d8b8a2d392ae5bb935a5bf876a1db8f5e39396068bca8ee5ae968256583ce1ff8d0e58b82f211e96f615881ee04ba12a205a79a5ba867a7a985c20c196e60988de23a1838228f91c9098cf5e0dc8cae9609e5a7a886a675b41ef00d814e5bf81724ab876e3d792b28bc8ae639383462e288522ad8b0207b8fb9085c17200d8ae60d196fa5bb86d21da876e18e96ba1369682565962e37c87ce11e9e7a39f9e7d053c1723c1814e08582623d2847d098c40605c8f0608580360538f564ab8261085c14e3c182f608541cf14281cd053c40600d92ae3c181720538a2e0a842633d292b24d696f62b9876a1dba90a5a0839e17087760cc84de09844bb1679e49053c1722b9814e08580360d192b24d696ee5a0876a0bca90a5ae8b0e2ca8b360e787760cca41612e881613b96e289e96e512ecb325ba84ba5b8a8925b9940e58b44bb89ea6a65b94217085814e1364217101803608596fd103c9ea9204217053817200d82160a8c8fa4d696ee1da8832a39421700d8aba5bea36a5a0418f2b98cb2852812a047805208589328a54037063842610b803605c92a61db84da4a6864a0a899be4b293aa4a282f2735847a49d42a305c818e4a980361db929a19287b2136876a042850a3d283964bb8f563aba1b2a2c90be43090c68508ffa1038e1a2da82a1103d29a48b840e109842e2d38b724b293aa2868aba0bca1be28e8afa73583be37a89423318c4a425418f12e803605384da66f818d12ec17206380363d2876e136847f2da8e1a1da82a33bb8b36a42418f101803605384da3d2817206382a20f3cae66928e4e9db86763a7431fa2a8af644f42a300d810a053818e3d281720a88cb21da83124de934e4d5a8b23438db10c4c62e64942a300d810a05384da0638f4a0e581722d38b720a882624da937a4d3935e2868eae1ec82f21da935686c90be430a1423fe914e28ea0ee0ef8916216936205e8ec1098cae60d18b8a18b83de1da9112a4285ca2c38b2a2cd839e0df8eee9058e8639b8c920a6418f00d8f4a098814e15a92fe)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,67205180),(2,3392910798750775337),(10,27701322317),(13,41730589),(14,4618310318302452261),(16,27425588877),(17,40185488),(21,2272956330990003364495),(22,77841),(24,2292126540332028433),(26,8460291599344807),(29,96949),(31,16524007557193),(45,3627732328601432721),(50,24474904215),(51,8670640303837831),(55,2217814681016895608969),(59,17467648538159),(60,13768094460553),(63,53840027),(64,24474904197),(65,34154283560),(66,23119296029),(67,7261058730893449),(68,17626477179543),(79,49349180),(82,23796193929),(83,29647377),(91,27410087981),(92,26882154633),(95,2272956331817724613252),(99,2226568726785617113746),(100,32930613897),(101,1182630913600898490415),(102,9434640312967181),(103,3392911073898690607),(104,7754676507580549),(112,9914565593133),(114,4185967232827815977),(115,27418237485),(120,14160380305935),(121,4294053624691587119),(123,3970676057862390924),(124,12528161934878),(127,30644963373),(133,6626767333775885),(134,595813447149213152348541572),(135,10876906703889),(136,25279154316),(139,21222939663),(140,8425102249369134),(142,30781036199),(143,6624438944561169),(145,2365749380143183919266),(148,9024754726848674),(152,2347282467785373936157),(155,12113723592721),(168,2310320021797884447),(172,3699934619521061),(174,8949217221441565),(181,42810465),(183,1009284947177169407230358553),(185,8950866627576396),(186,28494031381),(190,4121320035201045),(195,8142874722538134),(196,17624585296529),(198,31453435533),(199,2365530909776874344980),(203,8176268610671164),(205,2365749485834547323042),(225,27686410889),(230,8140827),(233,3970464950681937041),(235,62971921),(243,4620675451731395737),(247,16589224230545),(249,27019256457),(259,12393711870974537),(260,17626477992636),(261,27670125073),(263,14180012596877),(272,92830),(274,22279225379337),(275,43505453581),(276,33838881309),(277,2273281189951208500356),(278,4330717661055984144),(279,14183630414364),(280,8387991843969673),(283,14539888238292508),(289,32258727561),(290,10188757166600),(302,605636317557575646990862),(308,17333967153693),(312,5660290128466959898),(323,3392911073904450086),(325,6626363075229741),(328,34426185883),(330,4185966545633048617),(333,15692246370957),(336,6626775675205649),(339,40135708),(352,2198555455567214698543),(355,4566136370148754577),(356,8947705531646494),(357,9914027673673),(358,39919713),(360,34139094079),(361,4370156085336077),(362,34154283566),(364,5858203183669320196),(366,8493548059056785),(368,23119292957),(372,17625264532149),(375,34145362543),(379,1034912703361480397316),(381,2273100658525167760019),(382,12868113),(388,17626207189147),(391,2310316863661569583),(392,16041489558695),(393,21221620251),(394,605507135251503636304409),(398,14867878461078),(400,3699861184733323910),(405,4620604253796661410),(407,34157429294),(409,1182631124708068974633),(411,12528165086760),(412,17487013404188),(414,66447026),(432,2364178425472197347848),(433,33996958229),(436,129213),(441,47008405),(444,96940),(445,34291952287),(446,66157228),(451,24199113351),(452,16791892478100),(454,8385990379216944),(456,60378775),(466,20438653577),(471,4620069536920009245),(477,1995748864086720455825),(489,4511584128114708),(503,17626456741535),(504,14045642269201),(505,8949835696732189),(506,4476193597595150),(508,7296243507993732),(510,7294318957894788),(513,4620283942765099016),(515,4402950633113561660),(517,14251951205521),(526,63037151),(530,34020358325),(531,12942380956189),(538,605359237321278036125704),(545,1736989125379486929416),(546,4439367629423333014),(565,3028963912753560457798),(567,3428585951632575517),(572,34157429276),(583,29703875726),(595,32930351748),(596,9054500577939497),(615,34549897876),(617,28642744972),(623,2021137678230364169),(660,4403268665779235474),(665,2310319823034555981),(666,1163698193149439382459524),(667,16588953952910),(700,22962928652814),(735,14581570246685),(741,17624595024549),(744,25279157388),(757,25549164191),(761,34289607369),(767,24452819507),(769,65903244),(791,53819020),(807,17488622453320),(820,17487022117518),(842,3916595953386459780),(893,17344730030622),(919,14041903602313),(940,51199633),(944,17413595302028),(962,7755433902168229),(964,31320001165),(969,7258857667049487),(971,4114580139572271236),(975,8388127270444164),(990,27835861128),(994,16934843550870),(998,26885014088),(1006,34291955900),(1013,8989433309529250),(1014,7473267293364367),(1018,61429293),(1031,501451035869788665234076694),(1053,17688741360273),(1056,4403550145197713540),(1059,80936),(1060,2310319197164163615),(1079,605636478632801317969425),(1086,32250028572),(1100,7638751649289),(1109,34426713278),(1111,13767691803273),(1125,2217327442460668109328),(1136,17472090849820),(1143,17419646114492),(1148,34125177372),(1149,16785826933256),(1151,27419025549),(1177,9018488072987181),(1179,16040144767629),(1180,34426185951),(1183,16860476164749),(1189,28501420683),(1198,33885886560),(1200,1182882868063986015758),(1213,17418832677012),(1214,32407133901),(1217,4421773721358916261),(1225,32122945174),(1226,23130357398),(1231,56978612),(1247,6062658566560393),(1248,3392699552106568206),(1251,6626366296455213),(1256,28501420679),(1263,6203807700162693),(1265,27425580685),(1268,4618312381515200557),(1283,2310318100881632815),(1285,6625950758369325),(1286,25277581452),(1291,23380213668425),(1292,3717169419616587909),(1298,24472802983),(1301,12942928594989),(1309,16386434642598),(1311,4185966820502566957),(1321,27425577607),(1339,9024755801348267),(1341,3392486933777111566),(1345,2253715536025596480021),(1347,2273100658112838574729),(1353,3429362083093313581),(1362,31998164625),(1374,24603604110),(1378,17555867385489),(1397,23660403845),(1398,14038112418317),(1400,33870084660),(1406,7755433908474021),(1411,4620603775844448418),(1412,11548249968366105),(1416,13484423646322249),(1421,8175715634696237),(1429,34288791199),(1431,28494053972),(1433,3699788614818142854),(1436,4294053211561031725),(1513,28495620125),(1522,16383072342663),(1524,33742489740),(1525,23660402312),(1526,7472854976503945),(1528,3826349694823768708),(1533,6020791612624900655),(1540,9059318469594262),(1541,3396510735975716249641),(1544,14252498304657),(1547,16383072353937),(1550,6020791612624887313),(1553,28361698446),(1555,3392699551301261832),(1560,15971287884348),(1569,8633114628807338),(1590,7297003180338321),(1593,17555867406990),(1594,4620604877225931406),(1596,8670640303853206),(1600,16588423639697),(1601,2365749485080646354082),(1605,27836894855),(1608,32400839364),(1609,34423018160),(1617,34291180239),(1618,4403973528182958797),(1619,21246536734),(1624,17626458832536),(1629,15969939689605),(1630,6238237099631245),(1632,66616860),(1638,33885886509),(1641,16450709168271),(1646,1995749427243638925457),(1647,66976469),(1651,2309826415442041417),(1656,8988883556861090),(1671,2143720505839333216388),(1675,8174203790447113),(1676,2310315555570870810),(1680,4602273197143450786),(1681,34288819362),(1682,17557488001698),(1752,47742492),(1770,43507812873),(1773,23376048437785),(1785,23123008137),(1812,29581714059),(1829,2364396008106186006549),(1852,34139045404),(1865,48021528),(1887,2346020685824654588957),(1928,40157238),(1969,1182883606523211701777),(2017,605636407629567254875150),(2048,13449243309403695),(2057,2364179410627099641865),(2063,17479199915551),(2064,32250052657),(2073,14595961962565),(2075,62963761),(2078,47759399),(2080,2365369205355131981349),(2097,16524813635749)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29bd4ba00d9751215c64282788563db48fb22d9079215ce1a9b38c36960471b1c68d8a21542f700d88fa0bd4643417864229b507b3498f8941cd49653293a651ea19e52750632db8e0a07f8e022bda4ad190d062382864241c80fea135073382896d190ce0a108835a0d4864141bc1aa0e8a6c9418d05e41881aa0a95063108905e4188c920f58e0a03f506302593bd417d05e38290620828422300864141ac0365d950634178eea3fc896d417c20208284223d080a6014904b300a0f1411d4ba52f94ae51894b64b094c9410d49e1ef94c5068cb8a8e884220148d76068503f0148c031bf86d688445ef30088ca17b503b7079ba21aa9c7140ddd1a7c786aa7dd502f98b954d409d54e98b972d2ebd76600d8bad408ce523118efd405c76a8224de7142955e0fc9761142cde653043ab14283a9404c50a6d34ffb142a35d2f8c50a2f84bcb1428bc92a1c50a2a14ff3142a431172c5ca43b41ef07b90ed1e4c50a1e4410b1428109366cd9a43b457f15f90ed0c4c31243b45c314285c1213c50a213458f16390ed1f7c50a1f74fe7142a22d11ac50a11a423b1428239397c50a3974fe314294ed3f5c50a61e4fcb14294493f0c50a9974fbf142a2ad29bca6e43b4fb762190ed0d8c50a0d84fb314293c5010c50a0104faf14294a53eac50a49f4fa714293293e8c50a6f94f9f99890ed16ec5ba43b4f8f142948d3e1c50a4df4f8314298b93ddc50aa584f73142a7893d1c50a9dd470b14287093d0e5ea43b4f3b142a8f93ccc50aa334f27142a0293c2c50a60f4eeb142a1893b9c50a86d4ecf142a4393b1c50a9d44eb314295fd3aae74e43b4e8b98e90ed3a0e5ba43b4c7f31f90ed39ac50a6104e5b142989d391c50a9094e37142a36538cc50a64c4e2f142a321388c50a6da4e13142a3d9383c50a7314e0b142a09937fc50a43844fb14284f937ec50a80c457315c90ed15bc56e43b457715d90ed15ec57a43b41bf06f90ed157c55e43b456715990ed06bc1ae43b4467142846518cc50a18c4637142863513dc50a13d41d314281d113fc50a13f458b16290ed1bec50a1be46f314286f1069c1a643b41b306c90ed37bc35e97441bb06e90ed37ad76253083f2530955e379c0365d84a777d89d0a1ae9da9273c9ce7b18a764374ddfa1080510eac3aa3c24dd752a864a5264dcf14b9ebd2f8e09a90c8be1372ddd614f9f29288ccd62fc4613288861107bca2207b4d9f28899b935fca2235f4d9b288a801063ca2206340b728880b5091ca2209143a728883a5163ca221634a6b2888a691ddca221dd4d7b28899e1086ca220864d772889665354ca225834d27288a195344ca223f54ceb288a8e5336ca2284d4ccb288a77d331ca2264142072888205324ca227de4c8f2889a41322ca22a1142cf28882cd31fca228f84357288835531aca228fe4c5b288a26d314ca228174c4b288a335311ca228974c3f2888e0d30eca2255c4c1b288a12d2fcca222fc40532888051305c55214b9d8d2fbcbee5054c137f2855a7154bef154855a6ee4beb0a5896d2f8d7d28e14bdb2f69dda14f9f2d2f6c5521519dad190ca2219043230c8832a028a94d1f2c7ca5314bcb8d994192f1e66e5c597422759761166c59aa604bb79afa70e4db4bab66291d262249ff15da09900ec03a779855a6f1403b1548039116c9fe2ea845a27389e25e0445b11689ff27f8bb627789e64e24bb727f938628397792ead78646589fa5df4ba7288830e84b4b9f021a6952e6ce4e3958831130c64a11e837e75887266b384c241890ad0b5d2d60b58b9300d92590b5c2d64b54a5f9d98a5d2ddc38e68c4b537a6a42e7334afb9eb8e7e72d4587161945643b4af72c2a3bd2b3ca2210aa36d2a9d69a00da7252a1c4660258ba11bbc6ee8168dda3bf4a3f04f9fb5288d2de44a8eb25e84a172b1a3fd26ee81a43b49a32309b49264c55276c498b3ad8f5ea4549532548475260cb4a93c416f05b976125ae80e154852e76549435cb89ca5d048832da8e2e2ea888230e49376db84ae7ab48fb5a687b25bc47af1f187ae527486b06a892a9a9471b1c69f5a35b9f691c6cd861c648573659a0d013da2e6d6804e6ae485312f9ba5209c0360ae47ef51894ca20994211f9c52e71d47d7154855a6de47973a98a651e4dbae83d94551d6daee6524717857a40253341ef06e8b6607b46772b2a47d196c606605462f0e4a611078cf2607881ea50946132c98b1a8e6a25d17fcada83ca3ee957a8c917acd867cb45cb4c199b10c3cade0c344bb2078d1a12e459f1ea87e5158cb4a2b28869036c4961ca80da0f5863a3a28611040c1028f2451f50f950253f949a51b82ee4eb44ef0bd84ee5c187b25ac44ef1f387c25a144e726c89b622ba11911fc6fe85e447711f84769eca025137d3a20e244db126986a1b68bba394a73e3a7447f11d9ac612a9ae111ddb129ec9db10e7c09611c438337582c10dcc49a1258bd200c86850c1e8c281881310bdc13e0ae42efa3d881e42ca259) (ReplayFast.packedGroup 6 0x5e9400f47980764748b262878b023bf800e0ee85b25d697360c0920516cca1e1138ed62039729003ca1e00394b9113c44e2559a2a3b599d1113d7fe3b5981d003cb262c091e601d8efe474880e22f818a0038ed653140731db8599003c0762039a2a60780721138c0e255800e16c8baa1578175062c18a485880e482855a607521728794b9062cb262c08efe28783ba482818a5ca520b203855a481d7e628c980d062ca1e062975a1f497fd479d1e647e43bb62c981e0ee99e547eca7e2a4890147bd4c2181946147ad7e660786aa5fe51e72a48a7e9e488fd43ee04200d90f9476dd761bfa79d474cb222c08965068cb2a2c98b222a68b02166895a48283d608281a1472c09e9e151c704f9fe5470d78a21394e91c4c71272d8aa51cfce9a2ad873e03251bf0ac932d46ec8ce2319c4946cdb3214b9af9465c55278040e32a68a9228a80e1458d16254947e74e085521f951934e3852e1549d89463c52e6a9518714b855a6fd517f305947d075ceb23b181d613d47d71f594f545ec52e756516314b8552761515b000855a70546576488cb22b7a14a023a292195a64d455cf6a19551533438f3d2a9caa651e4d3b34e8d32306514f34f9a45450cf5e1045083884805122ecad622e4f532b59081260cf5226041e308d81e143ae46616145ef01985ed1f2c7c61f24c8f275a229262c42643a47bb10a87b91d0cb6a26243831d083810f3ceb63d891566928c8e3bc80761cd83ce1dc462b275862944fd13a3b5942d19bc85e19b512f4548a3944ac17614b851a65f43270c98711445c7d21f196a1098c69209840e3038805114fc53e6308546633453f154853e65f4527a67817614998cd201c8063b58ed26dd510b445910a6aa511714f85466ac51131549da9442c5526c051071519c0943bc03650d50eb05680d20144a231469bf9270e3ba4d047bb3138a2119bc9c280145ab1eb96821ee9479137d6d200d94950acd36e00d9319037cc2603741231da8ae61b48e1a3b88e8620b81220ac86d258185a213785aa15c908e19b9b4a77b84ae7a2466f360a35916acd6216880764239b5216a86063609f41137cdea371a62a4cb42b301d84960d284dd048c76a1b4882e58185a2956837e01d81923a186d23b88e1a1da8dd21faa5ca4cb812e048a30219b9e567e49dba7e684b20ac9f9519bd32e1fa866e43a9d6a77ba43e360a62a37a50eb1a89d4212c9cdd438c76a437d33e3a743731d5837104ec8be04e50c7467837e1dc4def2e28ded1a9df561a99f0d066e0aa06650c343084b274386a27c550c378e86a273450bf50394b51e5d4ca53194b252f879652d50b3558955a3d49565410d04273e86a674550431a895053c5d0423c550af1ce8371429cae60e2509715a92fd422c7ea01d99c663d86a6695507f27b9715129d9161294b7f2df97510b2c0760b2867d364dc967464b532d49dca3649fad41bc5a220d9ffe77d86a67e850434109df21aa9db9410c6ba1a89f9d3c5dd2272f86a67514eab7ff9df61ae9d49373de0a80586ba7534d931ae9d2935ed6d25bc87ea52f93f64299769333c3f255449432508be33588be12e9cba62508be394389de5c94ba75d8a50e5cc4a475569552277955d249cd8e79147eb01d87ea5a6491f6b08b2e65148bb35e8c8d1fac07622e87ea00d947922ec3c201da7251fac07654d475f1d78546373475f7b4851a7c846fb5318f5a53046737d88d867db44e711490410c3c13e042d4be5bc87c25d940b719080b6042821224898228ed8aae22b84e6353906e333891e068410b1908d5602dc30e1908dea02d80365da86720428f4e16789267f887d206e875d19ccd0e345982e5d040b719080b6343982e19c40b753289261908dea0c3810a3d3842202d94be1be8d561fa94b51bed4be37a8f4e084a6b624884e686088ba52b81ba28086fa7bf40b73d394be2d98dea02d93a65188a6e291916645aa156325a0026b694961d99479291cb3e2c1a15e19d94ae277a18252d40b72d98b3e2c38ea637a834684e83d61ff81da0848f16355921a4898c9645da15e02d94e61fac9de80440b71fa94d284a80b60b4a93a5204927042891741a94c522ed5de35548573038a45042c10a22e94be16788560bd48bb2158b6e0c38be221580361908b6e06e8f9e83c8976245a49642b485701d830e685410b1908dea0428036470410b0c394be21582f63aa810a5bc48571908dea5da94be0c380765a686f25bc8f9e15c9742345a8b25b4835e1da8e561b188563558775215c4220ca9aee3868ad6a2b86123a747773649d110c3c6420c380a60228f4218da78115fcae61dd430f1908f6e215830e38290890c3cb6e19084222e28f4206e8f9e15f886a30d8c0637a8b222498c923498ba60c3a0724778d4a15c8719215c8562db909606e8f9e41f89762c88b3224a84223248b8a11c8bba417820a22e8c5a2e6981142bcdea29b949e52f94ca52d8b426865097215908b119907f2db80763878af63bf505f32483d5)) (q (ReplayFast.packedGroup 6 0x6ff9c121aa9b911b2c9f641f40ef59180ee5bc468b98f9555194cdba37a464f2a8941d189c5aa04f443b4e980364fd42bf90582be807a9263f6439b113a07a00d84390e5c39a0e586250e6c39a50846131fa87aa1b2909a86f45c330996b516cd0ba1e643530d4834629445938ec89590dac36a0be44e356b9436113a53d10fe07a10e83f207c443b525847a51843ff499854a288854670e8f3a1fa8076119870a1b8903903ac0ea0ae43eb44587ca51e43bf1a285b10dbc71a37a42e73ce8faa2e841539c4a32d041c1063d580ea532410752f80eb1648d623d382de38783ea55682f61648d623d382de386975237882e64fda6824528ffe44ea15642d8e1e5a682f22d68a1a5da8b7a1ea96f20e58eae0ef910e05496462048d1a13887a23c786521938a7a38f85923588f4e0b78e1a5d48de29a0914a3c0909e2b08e1e5a682f24b692d21b3836e041843e10e80e90b9c76a1648d623d382de5da96d238782e50b7c5925da82de1da876e5b482e75a696f2a2c8d1a59142df1648f4a3588f4e0fa955a4b582de17097520ff93f62b082e20b98b5e5da8b7a5bc83963ab8a1a255894644b45c32878ad69258b6a86b872e028888e3bc8d7a3bb8dee31143ff16493f60b782e65da8d623d38f4a0b88a1a2d78b7a3bc87aa5bc83963ab83be3fb8ff6443a14224f42df16482de5c58ade3c992d65da83ea5568d623d38f4a8868a2e2c98d7a3958dee3a78cae31142df3c987ea1ea8d623d38b6e164976a2de92d60fa955a3d285c288696f23a8839628b93f635e86c60d7964634686122b597520b791020ff82b23e797425848105184ce563d2a21a3af8b2e01d8d62a578e9e3158612353875a3098ec20ca857a1dd4a2f5bc87ea1da96d235aa8b1170cf2617087e9164c3ea00d85910fac3f20fa472f2daa496308a4223958d790fac72e0fa93f51cbcd623d38a2e5d4876a5b4833e1cb9769290cf9e4cb472f1da96d22daa89a1cb969928bc3ea0fc93f65da8a420b98f462988a2e5d08d16272a16e3d0911d28bc3ea0fc93f63d18abe5c58a421da96d280f8a2e5da8ff24008f438788f413fcc3c218b932e076812e5f88f7a026829d3d1c3f25da83ea4fd8f4644e90b63d0c76a5b4876e3d096993d1c3ea0fc93f63d1876e5a64f4729082e60fc83ea4fd976a1da96d22d682f283b8a3a0fb971621691be04b8f7a5d08d16a2c96f1290c3f23588f4e3d183ea5da93f67888e1e5a68a4242d8f4386c96f1290c2f23788b5a0e483c23fb913a290885a25b817a0ef932e1f18f413d1c3ea3c987ea0fc976a4fd876a5b4833e1cbc72e5bc4f273588f4e3d28ef10b9c2e65cb43275f4a151009c42e009804a0c94dcb18691bd335c42210a85852ead4c252c89ca52d4a7f3728546444493f24f9bb529bc08a65d49f32a98f321f2498b59c852e1549d91117d84e154918d105c45e0ac8036105972d061d5da4c6818652c49771d98aa5242dc6a6f184b26f8480f20d880d240cae268744bf15484be46348572b78e9e9448c3d1c1c7063a744bf12f9179203c5a26fb47e302590611edc7e227c46a37859d7a12f9ac51a2c53240e45b37b39cf61aa9f01144c2d634990e1113d0ee56b444b05881d10eec3ba112988e1ab98c9112c69a1a5987d111d0ea33585850eed9aa63386a2625425f1ed87ce527424f02f8051068c76a166418b3358db505dd0ca1f6407b06285760258f26062857602581fe2ef8e023fc86d63fe81763d1a572a5c8a1e003a09e14b880e67999aa62599de61282b667482fa01e836645797b901ec84601e844a43c90e5062c1a20628572a548fc21fa8a2628a868a59e91ea14c8175062c1a22878a2a093a66a062424f2c98b0230ca73e39f8ef9062c1a21118189068c0761bf86d61c0818b2c08a1e003a09e2c98b2225d8efe062855e05d81a211385b267983ba670877e52841a3287800e82797365d696fa7f0880e1df99b5003c00e83c876e287800e068a2e5003d1e61bf91e61c0800e215825e093800e47e999e479807668a884662c807a02585125f786d605d99e628a99c21df82b6240986e262993612d9595240c41a055a10e02ca805144c25e093800e47e817666791e601d99e6108a60261b86d667082561df9359097c00e4748a9229fa97215d890a0a581cd093d1e60938baa01d997e2c98a1e2c08efe3b59759093c00e47e817602591e601d84222c98b0209399d21448efe3028ed6482890280e91a2821a10e0979859240d37618695b5097ca2a980898a5f19216647424f00391e601d824e203825e215c42228a8a9229f890223f8e6a481425f47980761088a1e2a48a7e4da8902675a6020979849093c00e47e817602591e601d84222c98b021448a6e3bf8a323b5920a093a60260aa10e4168f92215894a629424f28a979a4dd824e60a898a620921712d95b5482ca2a2a48a7e481890147ed1d275c4a6f00384222878a2a47e92064da8a6e2a48a7e8dc52070468c7d29bd5aa18697550c0ca6e) (ReplayFast.packedGroup 6 0x3a1876a3788ae60b587ea8bc9606a38882e36782d295e837e113815208c949e0b7864a13742df06c9b1e77286127708d825d542331fa96d25918dd611e8121054c0360e6854e048db1e758410300686f204840cb0aa91bd006c6d201d80ca06c876a040867a054a0f2380801a3b28ae60b587ea1bc85720b78e4e8bc96063ad8e9e8868c4e30a86628318bf2312823222f882e32e86ce36785a61169f4d041c10637a41530db960601d80ca83ca49606c876a59e8102054857249c85220dd83be11dc2ca16843bf06c87ea7ff9fa21aa9d490ddcae606c80760dd91ca4e8a13a57d85a26d4859e50d436f01d80ca06c876a0db86622e690dd0dbc1b2032967a01d876a040815215c87ea40d883208cc0ca06c876a0068ae6393a2f23a7836e831415338081b21fa80763f083bd044d4ca525882250840cb00681b21da8ae601d80ca0548e4e8bc96063ad8e9e34387fea38811220b98ea076848608ca79a0e287ea11384765bc84c25b4447711387ea00d949e1309495054c15200682dd032c15200680ca0b7c2de37a40cb006876a58180ca20ba06e00d91ee113436f20ba12a43e40cb06c8eb63bb8b028bc8ae63938e9e886801a1da87ea01d836e11d90421a080ca2f0a0ea4a08ba629d44770db86f206c8eb63bb8b028bc8ae63938e9e313a21a581a8e21da807666f852249c815200687ea0dd837e40592961708ab619e86a6307847632b87ba162882e80782360e699926b289262e389bd11dd60611da2f10dbe2f2581a8e21da836e7574477838a8bd0dbc39a20b41531bc81b21da908a0068ae61fa807649c85f605483462d4867e1a08dda2f08bde392a21a1448cb64a0a12a1168dcd054c47617d81b214892721da908a0068ae601d8376405867e84e83d61a28b9a0548e9e32b836d17dc76a17d882e581468b0dd83d6084863d0dbc57a06c82d61fa8c463318eee2daa39e32d928254ea9925cb902600d836d19fcae606c80762ee8bce8e6851111dc1b214892721da908a2b987ea11d8b520dd837e138895247881b21da908a2b9a2f677183d639385f511dc1b249c876a422801a2b987ea01d868237690162f08bd22f78e4a88685121cf9dc632d88a223b847637395ae2f895b1006c76a2b982d60f386f200645f706c876a20d85a21fa807641b90163aa401b20c81b2006852284e42cb73c8036137976a20296f1006d32e06c927201d82d62b983ce887876a1faa62a0068bc2289867a3928eba77182ca040901619f8eee91ba90a008a456168883642385f67689f461ae9d0117dc5f612a868a7a09e8e28c9cdd17dddf277a9cbe28c8689006c1b298a8dc606c876a01d86820c4a62a49c82d62b983ce8878e7630e8ca62c08b0e2da8bf2a4285a220d877617d950e0068c7e0ab401b1fa807600693a29e38f151ddcd3288342df0b791f11b7cac6260430f0c396065db96f65d886d204f87c21be430f581830e3d686de558803653146df3d686dd0c3d6061b496060c3475b1d69b467fa88ca7fc475b1d69b422339fed1d6c8c6268472f7cd854a70d4717151855a699470b7b0852e7ca45eb1c28d9617a470b7f28d8a7ca46c739089811afc32a29380f118bc2ae94282a518adaf214c9a6d06cc1b21b445b3137946242f94c9153cbfe1fa44335b4955a2a8a07a81b81f6206900618b421b24c805106cc7ea01d87aa3d286f206c821a3da8f5e20994ca52784d61da8431135c7aa01d882652794be37a94ca17c843a2b2943613594628ad8d1a489917690094b23e794b6277862a64e94ae9bb94b9135c43a10282b10dbcbe253594de278a62a4c7421b1fa87aa3d283963d7895a1da821a1af949d086c6c625641b33d781b225681b208687ea1ea8f4a52794ca0e59a3215342bb3da8de906ccf4a06c84d60868f5e0ae9cf21fa87aa52784de532864a16ca23d0aec1b20d793263a48f6a0db421b01d87ea1ea8f4a086895a3d782ba0fc9542559a3a6653421b01d87aa3d28f5e20941b306c821a1b1cf4a1da8f5e167421b52781b21fa87aa3d2821a0e58f5e1da86bf5329a3252542f3137949e1fa87aa0bc94c9086d49e06c87ea1ea8f4a3d794ca086843313782f32dda909086c76a06cc21a1bc80760b587aa3d2859a25681a606c81ba316843a32487fe3d7882652f949e53294b22b28eae2d1946297994b60f7881637aa7ca1c5421b08686f216282f23d784323d2876a167c0761ea82ba20987ea0fc9d7e550443310c87ea1ea8f4a5278f5e532876a525864a88f86be48642f308686f216282f23d780762568f6a16780760caa0f250d859a02d91ee52c9b922559d05167e0f292542f33d282f21008f5e16742f310e96764ed421b1fa86c63b882d22958f4a3d7876a08694ba1fa96ce5d7a3a65bb421b1fa82f23d786f273c80763da8dea3b882d21628e92040870a08688351c2c2d27fd8d8a7d186aa7c2421b01d8f6a37a8ae63d782d63a48346884838a39c808a11c821a2ee8bbe35287191b8c03652e46cf))) (q (q (ReplayFast.packedGroup 6 0xb2c01a0b28529163c58e162459f0069419163c01a01291923a48d8645f458b006896a012457b0068585140c01a1618632012442f006863216143db14e932d012c01a15ea24e140804a50681be06b81ba1c4842e0f6457b39f801a682850250681be06b81ba0b583db4cb8c920f645735918036518456f55087b25084503006941a06e801a2db8fba89485990d2d1ae1f6433336a9919012c01a506804a140801a0b58d9a06f8332386834a477454f00d87a652e453b2e492d5140c76e006941a06e85990d2cebe2c683321408ada220834a23e8c45148d47a00d9699012c01a50681ba4cb801a012803250681ba1618cde8f3863e0069155145c01a3a18e923bc4513922a8a691844cf6d88036137964620096f112dc51200684b6133888512dc01a14584b679f8da279c45170069b3e3689b31144c01a7ce9e3e6c08da214e44d73d98001134c01a8209de512fc01a7089f2e12a9dd9002c01a00242df00682dd127c07615d441322f879d0ffce5a15b43f7006872d0f7c01a2e391910e3ce320aa430f006896a3838039097c25e57841230a5a9723828905036c01a041813e0c38e1e0f78122036882e50883f61da93a5048c01a0418e1e04f830e0f7949e0e383961e0878a20a8dd2041830e20a8f4a3ada2ee1dc8346a199326931839a78940db38781060c3882a1dc801a04f81061d0830e38782d63d28eb68bb8e063858c4a104a7960f794b251e94c2527946252d882a37484de192891a52e8a1a0d18ae64c983fe367a5820df80da3a194360e681210ffcb7246f983a7b2911e1e38f7d0f7c0360fc95421ec95350efc01a04f810a1be83f21be80365578f5a55843530068ef2139813d0cdc7d241a432313d8fea00fa8610c7c55215697e90b2c01a12f917d0afc01a18c82be161831e0588fbe0b2431f00682be18c85863838db90b2ccb232983363a68a5a0268f510afc01a0ef42333a48e5a39d8cb20c78232369828e0af8fe20b2431f0068e920008e5a25a81620c88e360c74323006896a3bc8d0e36f828e3ac8d0e26d85527879e0a7208ed60c8400300680010cdc01a3a48cb208c8da618c82960a3833604f9b3e72a9fe27f4913249b9fc50cdce9239d82323698e5a32c86320a382be3f882ca0cd85523b59e1d0cdc01a3a48e5a08c8da632c86320a382be39d8fe20b2831e3ac89b63bc85527829c820c8c9865d2431f1549e190b2c01a0af8eb226d8ef2327865e0b2974a5d9950a27483fd0b2c01a3bc884e23c42bf0068ef225a919204f8b8e093ced25d942330068e9239685860588e1106cc01a5068ee62e8842206c8c8a1d9883220382ca6fb41b300686362e8415314b855a6fe40870218231043e2fe040e2e228540f3020815a09340eba1ca3f2a1940770a58631006c01a25681b201d80ea4258076006877103ac01a166810203a80360548ad62e2801a01d86d286b8e1a2da835203c810641c8e5604340f31b481b23868b6a3bb8eba0b58c3a0c840eb0548ad604080760b5801a06c87aa52f80ea5d886f2113a62a64986d286b8e1a2daa4960cd870e03ca21e57ea16a1278ca64674153040801a1fa815204182ea13480365d4859a0af803601d82d606c86f21b4858e649972e5c5831e0f79741134c01a166815204187ea00681020af94ba23c82ea01d82d606c86f20f7858e0c494b652c831e52b415301d87aa0408826006907206c801a01d832a134810216687aa209998275286f2518815274684c21d183de0c49cea16b9045134c01a0ba87e90c8cad601d801a06ca1ae38683223a78b9a8ec44c347b9435097c25e13494c5121cbd22f08c46477445b2a2a31d115ce9278243ff7f3855278143bf18c82210ddce5696c418b0628ba10dbc3fe45642f3145855a14b9bf10b7cf623bc42cfa239ab90afc07600681521dc42332b58d29068e81e2c8a295054c01a25686f2068a62a1b4801a06c80764258106135410f00681b201d832a2878ad69258e1a3a780a21154103256801b1da81020068076374410300681020548ae601d819295e80460e241031b4810e006876a0b59a4a04088320d1a72e0f681020d18b8a04381520068e8639b8ae60b581b22ca83a22ad80d60898d3a36c410f054863e04386f2054801a39b81b216282be08c86d23b781020d182ce4c98f350b3c1b21fa810637a8dca36442bf04386f2162801a3a1876a0df91a646782331138101043c10e054932d043c6f215e876a01d87aa08c810e04188260bc410f0068e8606c8db60d181521da801a2b980760b586d23868ede34e883284e810e0f8a0ce2ca82be0e2423300682d61b49a4a1bc857a054801a3a18e6e1da8ae61b4a2f237090fa1138b8a01d82d61fa919e43180820b3a212430a86663083a20338051054c6d20068e861da80760b5815269288320b7a57a1bc810298a8bd6431844d054c01a2b982d6054a57a08c4153006876a05488323a181b20b7837e040810611382ca8d642df2b982d608ccd9e04041530068e1a) (ReplayFast.packedGroup 6 0xac958a33a856204f810616e94b2246867643f913e89894ba31d85d119dd0a21cc872629c8785158c626140831619b89162d28036496882610e84c213784e20ce840a0ac958a33a89d222780fa0e68b561338ac619d8562459916a45b90a2480a2161c988da19188ba597885e28c8d4e3b684e616e462713884c20c5866e140810a04f88263d9843a0e686251bdc3ce0c545af16b880d130c9a20c5444f34f91210c5c572130850a1bd84c2113850a036866e14084e218f8c820c5995a0e6a55a1978e9226446f714084e232086061bd431714284e232089160008e7e3a483161e846ab1aa85e228844c3140866e245844e2d587c204280da1428a022b1a47e45c91d645ba21613884c21968aea33b8d0e33a8d4e60ba2ea0ac889a234444f19b850a11382120ac860a323810a097840a1db8439323c50208484e21428c8218f86f70008e921e6444f07680da14285022f18cea3478c8e44691ce196844d19bcf5e1bd866d1b8e06621786e119bceb634b82d68bb8d0e34e8bfe19b4d3715c8eb64bf84e2398839a1819e4d19bccea14280da1408ad635399ce19b975134bc2d60b74ceb01294b52d5d6f200d949d189c0fa197a55a18946f311e84e1192c64a1bc4aeb34789d219686664738aea44697f5268c7660f348e307684ba13845035c585023e642473daa62a091a20d234cc8228288e1209c76e0f345ff3a480010c5c44e03e843a34b85fe3a4831517fc0fa10e834604f88ce2348f663a5876a1db838a13782d62a988260b494be5328b4a3a98e422d5921252e87fe33a431704f844e1e389a20d18b8a3d98e9639c876a1db838a2ad82d62a9882631b8df252e852a17f83160c28b0e35f4d2f0d1844e000850a2b9876a3208e920e6863a264480b020808a08847ab1ee8b8a1b6839a1e044c712f87821318a211aece7e1c4456b1ea86ba35e42bf15a84d908cc22208c82bd15ac6b21ab9d55136de1e20286b673343cf0b58d2e0f38f6634d8b86136856a097a62204f839a1974d371da8d9134bcae63d9996225642df69282dd30fcbe634d8d2e30f434f0d383421a14d4f52c80365cb47cb3da87c9124c7e632e898626243bf041849225a4107139813d036c3be0368b6e3d28d4e04140db03683be52f8f4a04f96f21ec8d6a5a640db36094c252c89f60ef8f4a0364d830fc83be3d28d6a00d8d8254d4d478bc8bff3508d462ff4d9b1569bd5364d0962564d833d28d822e380db03688ed362c7b200d83f25504d831a4825e04f43f770485460fd41cf3b18a5607345a71698001121c55a6e1401b0068485160c01a160432f006832d17ac01a17a436f006836d1c2c01a1c2418b006818927cc01a27c4d7b00691c535ac01a6854cd70068cd50eec01a0ee452b0068529111c01a111453f006853d0bcc01a0bc4d5300691c11bbc01a1bb432700683251c4c01a1c44d4f006a541149c01a1494d4b006912934ec01a4504657006865534cc01a46c445f006845d201c01a20147d700687d5262c01a2624d2b0069109331c01a45f4cbb0069191329c01a4584a7f0068a7d0bdc01a0bd4c9f006902116ec01a16e475f006875d322c01a4774c4b0068e8900ec01a00e4bcb0068bc9304c01a3044bdb0068bd92fbc01a2fb4a870068a852bec01a2be4a3f0068a3d25ac01a25a45cb00685c91e4c01a1e444ef00684ed091c01a091413f006813d072c01a07241e700681e5150c01a150423f006823d311c01a8934c3b0068fb5308c01a6184c1f00696352ffc01a354450f006850d2f7c01a3ee4ba30068ba12f5c01a6824ba7006a291067c01a0674b930068f312ddc01a72d4b53006a8512b6c01a9eb422300682212b5c01a9624abf0068e811f9c01a1f94a8b0069da529ec01a5f04a77006a54d296c01a6b74a57006a151294c01a8814a2f0069a91288c01a7594a1b00698d126fc01a70b49a300699dd264c01a79c49830069e79255c01a3bd49530069e65251c01a709493f0069ed524cc01a7c949270068efd23bc01a3bc48870068ef9220c01a727484f0069fcd212c01a7cc482f0069c31208c01a7f848130069ca5203c01a79d480b0069de5200c01a77747eb0069dd11eec01a65f47ab0069d3d1e9c01a7f247a30069b311e6c01a7cb478f0069fd91e2c01a7cd47830069e3d1ddc01a76747730069f291d0c01a79b473f0069c291cbc01a69a470f0069b2d1bec01a72146f30069e511b4c01a70046cf0069b011aac01a71e46a70069ed91a2c01a7b7467f0069c9119ec01a7f446630069fdd197c01a79f46270069b3d184c01a72a45f70069f39170c52e1519ae5085c01a170821670a45c31569105169c546264415300681524f4458714b9c89140d71600d94ad012c0365d0402700680262488586506858e387a24e1408442a138aae91140270068b6e1638e1e3bfa24e161941a169804a4648af6026844218c81aa0a3a84ea198c922f1a6ee00945a7006884a163c01a01286260ae458b248a6a10aec58a16382b9)) (q (ReplayFast.packedGroup 6 0x15785766fd8cc210884a269d81de11b902a7e29b8a05180be40fa58d077c576157842e6fd40d318c857626f86266fd80d2710877a0779c1a0d2848e0fe96810d2dc1a26f86920d29c661ad9b9e1cea5822f096090d2c692253873a9c841df6fd89be710877a10996821a7869a719a57a6e740d318c85761899bf633089be10891be18f8d620dc9c1a1df834a15f9c66413a57a3f39f8a6e78146077869a6e28aa6034887e0fe90810dcc6320dc86920fe848d15fd0861068cc226f834a719a57a6e7869a0ad918219a871e2eca55a1ca849669d9b8a02b805e0558015109c9be1df869214f9052433842514fe72a9fd9c629319b89123c63215d89be1899bf62539c663b58c0a14f9c421de87da4368f92123a03914fc632406875618f8c661ca8d6271894f26e244f71df86d670644a318c857646f827e71542ff18c857626f86266fd84729578bc22fd9c663b5863e3588aa680e86b61a791a25829c1a83fa0861ce871e1cd9bda0bf9c4111bd05243389be1a4842710987d910bc9be1df9c1a1b9894e6e7a92a71986d61ad9479107ccc226f808a4168f92107819211c9c662fd8fd1107c9be10784273b58702719441f1a49052433905a3e48cc226f8d061f68c0a1df9c661ba9c190efc8ca140438b2b9a85a2ad437b22885010d2c69e3028ed60d28cfd0d3c0fa37a83ce14e825332c8f662f98e4e2b7a8ee30f8e2609488550c4c28e107892218fa49281a42c315e8296167418b0cb82f246188c22338629009c026317815e382818a36e8e9236f418b3838579057ce0a00982c2057809a070831236b80260b0815e02682961388b1e2ca8b0e39c8e9606281d60b243130b080262f583bd0b0cc5e00942470b284e1009c02638282460888a520b08dae1678eb225c8b660d383122ef8fe90d3c4e28ac832737f83210c4c4e23828dae3078bee1678daa18c823624e8d6222488be0c48aa60fa84362008bfa3108c86466913628487d60a48f7614a43131db859e0c484f50c8c52a154852a307855a2149a610c4e4421ae87660c842c30918a5238280260418039091c02630141732928e39038cadea154027258809a25780e205c9c52382802637e8579009cb1a2c9828e37e802632e824636b8da625a849226d8b8e354424732e829611784e20b28cc62338502116818a2a38ae265e418b10986da0d598f105cce0a0268792026a07610b40e305c800e14f863205c800e14f8a9a25789622a0a84e038400f287800e82740e32589c522c48a1e28a8a922a58a9a026853e14980560a5842a13f80e235d8bbe3f2895aa6e889105cc95e2588b3a58a8aa63ba84e210d87ae2864063018859a98a8f6a23b89ba145818a17240633da88ee38589ba0b5806298a8246088a57a11c8192008857e50c406326e91be1388ae63da88ee3818aa629d8312167806214080f605c82c2145876a0d383ba1b683250d3c34e0e2432714a9a026ab869a6a542c30c4859e018817213889ba46f850203d8f6a23b8e1a3818aa61e793a20c985161da82c2125852a6809ab611b932d05ccf6a23b8e1a26e81725f68f6a26e8aa629d8ae63da88ee2f58e6e145876a0de84a20ee932e2ad83d66698db1018d1be3da80610c4c9ba3da88ee385a57a11c8192145831283c89c10c4cf6a23ba57a26e819213891be3868aa6140a09e0c987b603d8489018c0624cb430f0c38d6a2a9430f1a4831232c8db22e4830e1eb813d018c062105c76a016406314e865633a857207a8236344878634884de20784e2018a87a3a890662948f96353841689c446f35386e2140440f588a49d044c44213894224cb895a1bd840e044994d103cbae1d784e24cb87323d2955a256882611b8502103916685595661da953e800864d1d7cdf637a446f1cc876a3d2846e52f94ca508949641d8cea503946111bc76a3d2846e5b4955a1db81121b2c916098852111bc7321da8f4a00d956654f9076554940e19341133d7875e044966a1cc8f6a37a86ca1d7a53a11b46cb1b289f627290765d0446f39087320448b5e1c78f6a37a8f4a1d7846e2468d163c6a47610c446f044875e11b95520fc974111bce421cc81122d78f6a37a8f4a1d79076140846e5568ac68568d1a193446f3d290922a841131c78f6a37a8f5e1d7873252f94ca0448e4211b89f63d2a4062858a62140a2d241d94b51d7c76a1db875e3d7a90a39f8c451e1d4ca00d97691d7c76a0d187322b986f61d7812e84a88168b68baa036839a18e9ea51d7d4be1da84de14080fa532875e03694c2285846f11b91651d7d4be14089ea0b5876a0d18ae62e98ad652e839a18e885e7a547335cb8727353902d1bdcaa600087b21bd96f110ccde62a88d1e10c46f72a98d8a000467704b850119bca02140462718c855d174c906140456316888361d744c33d28bd5102cc1a255431763980f902acb9e02a42b3248a31a14040fb189803619b89162d28b721bd84c213784e20c58b561408e4e2098f6610e84ce0e6833a03e840a) (ReplayFast.packedGroup 6 0x1dc8a7e1469d721a9408703180860028dbd021c0860e38579021c08603140eb0028001034ce5a15e40c70ab91be03180d21dc826a1b440d30a082661cf40c71b3870e09d872d02ec70211f40b30a6826e46f40470118d9635b8849011c77235c884d002c136011800a0a5a62a36b805e0098155002c04602c813633584e205f800a0a2811602490d603180d2368a52202e98c606740d336e884a20499ea16b40c73438dba07999ea0ff85821aa84aa16f86f9024c346015400b01184e202c800a3a4809257c80c606ea2e601740c7382805d024c046138817e00280b2024876e119409301184e205f800a3a498c633580b206e81a62408abe017400b00281c9021ce0a396805d011c0b204d8046020932e02180ea0d18daa2e280820f68ae6118a8660158c522ca8b9a033408702c932e01184e246f813602193922b8809232c87a60a18799024d39233580f231d8dba9318386131904a514408746f80920218771024c286096867d011c0b2031809201190a5031c4e246f80b204d932e0f6834603181c607080d20278dae15d831214a40d346f85423148dae15d852a135874620c40c700b815a01540b30318599027c09e02c40c705184e2055817e05d8cd604d8f4a031895a36e8c5a03484b613c82a9034ce723a580d1031c14603184e2055817e05d8cd63c481920aa895a0828c0231f419305184e2055817e05d81a633581923248959064c146031815604d84e205f81763358cb2256874a30a8da275c8c520f580fa20c8b322cd8ce23368e8e03440c706484e2051815605f81760698cd607280ba256874a0318c9201541931388146055817e05d800a3a38cd62568e72034400b00290f60aa417f2028096072800a43d95d505dc14605581763eb8cd60748362058857a2a18d4a396962a25680562a38aae2ac97d623f817d05dce0a026844a15e415713881360a5a62a0a38daa36b80423eb8fb201789fe026852a0748f3e12587460588c5a32987e612483c6554414704d859a06e81aa06d895a00980fe19081460a58dae01741471388cd615e8c920f58fa23dd800904dce9204d91be0eb863e17a413737a8e9213885ea04d8b52308805e27f852a39c8e96319872220e98f104dc29617a40d30a28cde0208b8a0698c7e324984603340bb12f84c626440b31dc827e1b3409f0a1827a1c340870958881019c7721e688c224c405f241832e14040573378ddd008d46218f863613894c217c81ba01585020088c8203694be3438d1e2808ac652d8f9e89194c6226a48245ba216235405734e863618f81ba52f805e036823651884e2530925a495925e17c94c601594b601981ee52e40572e1863e496a04a22882920848e4e2b78f7a01588760818342256407b9aa8d4281282922288b863938ade85280563138f223de8e7a32b8bf221da30e0b18205019caba24e89de065993a31e916a3258ce625b885a28d8ed632a819a1cf405f2d0a28252e4023530850203694be2ba866652d8b4a3e794c5005d4b627794bd001c00618c8e0a005829624185020cb802201788c614b98c67bc405f0018e0a18c80160a58906140832e14b98c67bd4023001863200582966318d31005c006382863226f9c4a0059bf60089a76a518bea3888c323049c662528ed67199c4a26f805e1bf9b9d017c2d20ec8a3253892f65ca402300189be0088fc23b39b9e71986b6a4a9479008c6d60018e0a7129c1a1bf87026e7836a719401726f852e001c5761579bf6330805e83c9c4a0019b8a0059a7602284727158bba252a5626f6841e40a401715785766fd80066e28156017a0f2712884610689be02c80660089c1a1df9f8a413905200590ce0ad9b9e95e9c663b5869e1f6402315d80066e280b201e82361579bf6055805e33089be19180860d280226f6a55e11c85c640a9c662f090561ad8fc658281fa1cd83c671040870178aa5008c09e6e7802226f86b61fd9c6501ec55e15d9bf60019b8a055805e83c9c4a3038846330841a26f91be0349bda05185c602e902a4139032828807a69d82fe019802202780166e782da1ad869a2199c6670680f6913871e120407b15d80d26f6814601789be606807a0228192719869e1ad9c1a6e783820df80860c14007017a0f215d817618f85763589c5615d805e83c81767128c0e1579bf6330894a34091a246aa0868289baa69d808a02f81de04d9f8a22f800621841770a49c562419a7646e8501017c5760dc9bda034a62a0179b8a9319c5671880af35b8de9017c5760dc9bda1a4855e6fd841a26f815605d9c1a1df9f8a413905242190ce1f68ed6719a57a6e782b6460866a1c78bb2956849669d80ae017801505dc5760dc9bda0fe869226f855e6fd894e7198ed61099c421de817614f442740687562f4849600c868d0dcc55e15d9bf626f84f61a4814698a855e15d9bf6330846e40a84ea9129b8a7189c4271583721099c6a3638de9109d91a08489590dccdea3639c6a6468f2a1d8821220f41472a983fa)))) (q (q (q (ReplayFast.packedGroup 6 0x15e40c7036807200180423d2806223b8d6a3b3822101cc0c601084c203680720f3859a1daa909031c0722a991be04f856e5ea87b2342409f5709565022c2364cb40772b88501010c0da01083ce1d98076358834e25640870f3825203e40770368826010c042093813d010c04242c803623c40430fc88f100ac57a0888162335802a34a880a3978fa23f9804205d80fe4178441010c57a37a80423918719010c0da3a485a500ac22200a857a058809a074879205d8dea01d8086010407715e82223838719010c22200a857a058809a0748a7e1e4817637a80423618bd9010ce920d485a500ac07601080da1698e92039801e00a8bda24183bd010c0e6007802a08ca6c201040870368e7a1694077039801e00a80763a1890501dc5022328e862f640470fc8111010c5022328bd900ac5462a2400798a80460228dae0108076001859e06684423884007011895a0228daa98a8eb2001801e0a489b6021897a010807625b804604b8502435802a220884e1788741001c08625ea62a01d80420228dae36a804635882360018d9a0278292121855a71685e2435409f24185021568105001c0760228dae011800614083e62414007021a62a0228dae027855a001409f98a8eb2010808a01d896e36a804623388c2045829226d802b40988be00a408798a8042022807636b80462fb8c1e021895a04b85022308f6a051876e0fa40873078bee007890614088ce230811501dc0420228dae98a8e0a16780760a48f7603a4077022a62a3828042021831e29e859e0098dae138807604883223f280c60274123010a62a0228e0a36a859e3ac89b62fb8026011895a04b802a1cc40870228daa98a8042382859e3ac89b61f58bee011808626195525d083f252d4077382859e0238325010c08a36b8daa98a828e002812200981660a3808a36aa62a36b80760028122382802605e8502116809a14980428418ad22438aae2a798f20914043022a62a36a8dae0a3800a0488e0a01d80422ee82461d1849905ec09a22f888e2ef831a1178cba2338c15048c07605e8906140819606498c60488005065c076241850205e8196631800614b9af5065c906140919615482cd064c19223388c21549ab5064c55277f9e0e6af913271f412323388c214b9af1010c08a0a3a62a01d817a36b8daa0118122010890614081960648006067822e1799a7a17388ce7be419f24185026a388ce2309a89065cf8298a4043022828e36aa62a38280260268041064c7e626283c61799529010cfb201081d23cf816212487e626285e658f412398a80760228dae0488e0a3298176059c09a11241231d685d1045c55a69b4107001810669c85ee711410746e88c269b408b98a81160418046044a62a011808a05981221f184422a9418b0fc96d1048c08a011812220f9462525881a011895a98a811604194b2496808a05984e22e9830e1db94ba1408ad62a989f2217843677a412349682de045c046045812105fd5621f49421059c4e2007813e956843e197412302284e2011a62a20f8122007813e28f829295686120f181f21974123022804698a845213894ca5319422518949623c82a1045c826256408b1da8089041c0262bd8a55022c95a011c046138a62a022810636a8dae55281220598bee04583220a4808605f87d5059e62a3e08089048cfca0d78fa5045e62a011810636b8c1e36a954a13883220a4819233a4107022a62a1f78fa63e3835e20c408b011a62a16782c20a3845e32e808a25a83de04185022338cc6369954a1249741041c04698a808a25a830e041408b011a62a167828e1f98cba0b0845e1388daa36b954a262849233182ca58f84ca23385d6179850276189061d181763eb8495011e62a10886420118096127828e3f581223eb81d201580920078bba2ef80fa059835e31a8d5e2e58f4a3da833614785b252c404798a8e0a0118e2211a8ee60664047011829298a8e0a9b085023dc81b20624047108a62a1c0829e3c2808a39a8bbe01180560248196a4b404798a8e0a00b835a13f83d631184e6007811a01181160bc88c2140419b241818a14041972ab8a8e3828e6a23f41932fb87d6261819212c855a6f04193261855a6f7417f2618ce905dc026312415f7d388ca7d641570a791bd051c94615587e9007c01e17f805d045c94614c893d011c68a14c89bd007c0460078631034c16237e401f011801e0578e0a04f80d2026800a1128969034c13e011801e382815e167803a36b80d202780eb0c884e1034c4e228780460078e0a04f803a36b8a7a167815e14a8fca37f80c708e87521d3888a223409f37f823a841401f03a809e0318e0a23b8dea3d780d2322892605b8b062da81163078d660218bca007a99691541178b5a0ca0078bee2398bca26b8be1034c59e3af84fa1388e920c840c737a999a382859e2fb8d8635b8c1e0218c263138bca602801e9398f2d027ce7e000408720b85562004047011809e46f40470218dea17a80460e380d203140f3) (ReplayFast.packedGroup 6 0x209883e5519566390940e8a9954e140812e640807a24481ba0454073012804200080aa556812202a8826000404b0e4818a010800202a83f2011881a07d833e0f2900e48a804a2099769012cd22a4140030008de5011c00237a8046140804a04180aa01c83c2044407302a813e01c811322899024cb407302a84e211e88a20108ae214e87860448e4220791be1808072353818232c99229c5818e023a55a00f8a2a47f8a6a39c9be101cc0429aa80723439f85012c046140891e012413f137953d012c0025d0804a0514047011813e02a800205d88265d84177011813e22f8136000814737983f2554926a453413f22f966a04dc0fa1e140470118105048c03a1db86c9011cf060118036010812203a82622a9876e02a41230008151044c006332404722f8122556811201180ae290411354f881e3c1883e0008dea044932e24885ba924817e12986f225441230008dea02a83f20108f0600e80ea0988199041d7420128ccd02ac04202a895a000834e1e140ab0008dea02a80f300e80e9039c8321fc40ab25684de02a8439036ccfa35380b600a40ab0bb84e101cc1da07aa04a33a4003000803601080f201c8786792921e42a95aea3d84ba10e81da9ce407301c91be182800203e8ade00d8d6218f87aa04280423d78d3501cc00203e8ade00d80f201c834604b876e18e96f29e6839a14887b2192407300080fa2b7853a2e28d6201c8a1e66f839a1b680aa07b8b6621b863604d81d614340ab00d8d624ae407300080364fd97520b88b5a03c833a02a974234780fa0e680da01c986a04140732b7a71623f80e62168071036c39a00d8d6281b93f65d482e203e8ade393804231b80da0ca84ce04187063d7810a1ea89520cc880d041c0423a4865e1458109036c0da7398d8673840ab03e8ade393803614e804208488a2860a0460688b060e68dc20d187fa02a93f60498b9e5d482e285280db3a49ce9000c0020fc810603c8002206833e0e480da4b5972e8af97420488f5e351412335892ba041c0f200080da358893a0418b7e0fc932e2568d3a03a804281e84325d0a67a125876e5a68df21f3898239f865d045c8de254410734e80ea04183f238a8de22d8881a0e480425a6920e5bc4107206833e29383f2041895a4b5a6ce2d9830a0e9932d041c5020e48d625d08bc6579407b02b8105000c11255680da03c8d624cb8d3a138860611e84024ed800218d817e041a55a1e0400306e955a000829e0a9a55a01e83b6048407b0a7874204b866d000d26a5568d621ca811604883b61d08a02291850201e8001048d26a0108d626f59be22808a4601e8501045c7820ed9bc9041c17e00740db03c80da5598112010955a792922645d84024ed840646f8b4e857850249a8d6224ea28e2df993a29188e281240db20f804203c8d620e4833e20680da5709e4a489900a0fc932e0f281da07d9742248a04a8ed89b6140858a966a99632d95ae81e8c827a240db57080427928d1a488912647583f2409895a4cba5a25d08042041850205180d9041d0761db86f503cc4de062953d02ec0a630da2e691580ba83c40d31778de902bc13e02b80d208880f230d8f0903cc13e034822202b880a04880f25f4892630c81fd03cc0ae04f80d20888f0a04f80d22e881220888c322498dfa04580ae03c91be05e84e290d860e0d98176061810505ec13e03480ae388822105dc3f61568789034c0ae04f880a03c87920488bde04f80ae03c817a24980d205d876a15883463e1417703c859902bc0ae04f801e00a85a902bc17600e801e03c91be04f8ba21c5819238c821609a828202b9c0d064c17603c91be04f826d05dc19204f801e17080f246f827a064813e00785c202580f246f824a38b858505bc042169415f241850205b81760579b0905dc8c22339b0505bc9061409f5a6c388c67d441372b483a903cc17604f816e15e809604d81d203c8152051a4e6250416f048816e05d413704f813600a87e205d413705d81aa0678dfa04d419f04f812215e82e63ba8af6249413705d812222181362a987ca0024137048817622185aa04d417704f8ba206781223b18175067c13e088419b1db8aa5065c45612b8e927a941931f89d7105ece1e3b3416f0588dfa05b4177404892505bc88639f8925059d4b227e94bd045c116059854a24c41671568115054c03a37a4147140a67627b972d04fc13e18c40f303c8a7e75c85461c2413f0018635048cb6e00e8dea05b8cf61c94117701854625141071b586fe6ff82fa6e440eb2eb94c5036c65a13840c7766869e1dd40732b08fde28e406301084da0af856900ec0c63da851636d803a0188072387a1ee11140c73da803a01880723878aa638680061598576163804247fa4161fd8ad900ecf6a01c8e1e01080c600180da054846a00e40db3ea81ce25a40c701085a63ea836d01ccf6a23b404303180da01c80060108f4a23b8d6a03a81a60418d5a88341070108f4a35a80c601c80da00188ee30e80eb3e08faa)) (q (ReplayFast.packedGroup 6 0x8b8cba06f90ae138947600c41730318aa60178bba05085362f4803a048814a38e806236a871200192fa25981a62c88b1606f84e242b9476074822e00cc032071804d00ccbd200c88b60dd8685052cbd22ee803a2d98a5d017c122031800601781b6052405f00e825e017414b01c81270128125048c1420318bba026814a048832a04b807601c837e04a412305080c605284e200192fa2a98122292822e03d91f60df86bd052c4e202680064be8aa62f38bba00e82d605c812208b80f606a848a05288fa071417383c8aa62f48bce2ee82d638e812e018871201c8daa42b8d2631c414303180064be8aa62ee896e83c817236c8e520788142138899e42b8c7201c812e08ba2b201341e325ba0f21678bce141803f25b803e24aa6662254173031896e83c80422a9803a36a81e22f48bba2b6817229641e325ba0f21678bd24628d59031c0c62ee8c9a0818c664be839e000820615e8e0e06484e254c94be27894b5031c0c625b403b00e801906ac0022e281aa078985d08bc9da08b40c783c8221006c01a08d8246000801a08d84e251e804237a8b6e02b8192186823a32286ee2bda0f20ae85663a4867217a86b2031423b0068e7e08dc0ae0b58a5623b8ebe3018af63868e1630681be90584120ca80e2349834208e401b000947a01080ae0b5a1ae0068a5623b8ebe3018af6385a1ee30681ae06f80e23498ada08d812e08e401b091800251e824a02b81920b58e7e00684161a0424b39f8c8a2dda0f22bd42479a98e7e04f41b70df81b508ec072a5742370b582c60d5a44d08cca2e1e39d521ab9e1104fcb062cb8925000c00215c813d08bca065d0422b313807d089d64600094bd084c07e3158c4e891420f06080c9037c0de144420b3718de9081c71a19442030448de907fc92207241d737a811207541fb0f38de907dd49e000962d007c13600741f302b81929a941ef060805507ac17e01541e730b812d077c82637a41d70de8125074c07204941cf012837a04a41cb0de89b1071c23616541c308d81c104cc23604c41bb08d822506dc2364cd41b308d863d06ac23608a41a708d8631068c2ae46f419f0a991bd046c11a46f40db03691bd065c67646f419306e91bd063c29646f418b08291bd061c20e46f418308491bd05fc20246f417b0a491bd001c00646f417793b8389051c19668b41430108af9021d656021413f0008aa104dc0ae139412f22f889104ac90e140412723f8501048c86e140411f21d8501046c126140411723a8501044ccb2140410721e850103ec87214040f3328850103bc8f614040db046850102dc11e14040ab04a850101ec8aa14040732298501012cade14040371a8893613286c1000c0021da895a0008036a5b80da000403700080ea01c80365d080420d7804a148826203e882a63680aa00d810a0008e5601e850a01c97420d791be02d860a2b787ba4a040ab00d810a02a40b701080fa2ed8f6e19e40ab0008e5601e850a01c80365d080420d784e218f8212068850203e81363208f6e3468662334882101ec0ea01c80365d08042000844e0414073000897e01c80b601e80aa08a803600e876613b40ab03b87fe03c807a02d807246f81ea01080aa00d878634896f23ab89ce3538116044881200e8109045c042295810a184411302d80aa03b87fe01e878601c91be010803600096f23ab89ce35381ea348a8b6488912626685024868c960d7897e0cc8da21118a6e14e80360f580562cc80fea22885a5d491da6ed93f503bc0724cb80ee4b1800103bc07a01c897e08a87863488036000835e46f81ea010a7fe8338b325bc80ee0898eaea2d89ce48692223538c96449899a140a88a04580fd03ccb362cb8ea22c2807a01c91be07a804225f800203c87fe044822a00d8786348a49e273921a4888d4e3259126266850225ca88a2bda3ce045d7522169bb6a6e93f5044c00255e80a903cc072000a7fe4cb407b01e80b701c80b646f805a4cb876e0bd40b702d807246f80023ad80f204492fe0fb9559044cf5e02dc0724cb807225f80022e2835e00d850a347810a02d8e6603e882a6bfa0ce0f88b2a2b78142089407301c80f300d80a901cd2d601c8dea347897e00080aa03c80ea0428cee02d972e03e882a6bfa89231640f300080aaa5b80db1d982f502dc0423558f6e20840ab210800101cc07201ec9a2000407301c80b62d3807a14080429219166855911a274800625f8d22265898e2bb80aa10340b70008842001804203c972e04480b603a826231280da2a940f35da807a140804218796f101ec07a03c411302b800625f81ba312886a02d862d02ac5b617385da7d79ec29359e4501ec07a027c786027407b02a83023b28042000807a041c26225d407b3a98d2201080360fc8a6649a807a8a3895902ac00201c80aa2b08aba74940ab3a98042000914625d407b353954d01cc78659a404b1d98001011c9d68024003138807200d932e012813e11e8002012807200d8b4e04f804201180aa) (ReplayFast.packedGroup 6 0x47801e00880c20f54023000800600e810a08f401f2788141003c002007800e0ac401f002800603b859e05a8062000822e02981ba035803d006c00202e800a00180dd003ca06089400700380020078062001820a016801a3caa251003c002022805a0028006006844600380fe84e401f00e800200980320118022022805a2b9814e0d180067cf998e007805210a800a0068c6206f803602340531dca6ae07d403726a87f1008c03a00c804639380fa00281ae06f80620008a0a28381b60de81fe01281ce4b5a6020084033001812e0538001009c002053800600e804201880260119f723619f65009c01a0018f2a04b401b00180620814007000805a002802613885760188002001806a1da876e00c849a0068462013822628189e20178141006c0261da800601f80029ce8089001c00a0098576018805200583462e284e201080620778ae61da8dc200d801a066837e001a2560af838639b91b5009c0ba000400b00081a60198096009806217480be02d800200282d602280923e8896d019c09a025802601880d201987be07d40d317e8001026c03a03a409700086160268a0a0388a7e02581621c2409b0388002049809a05880e20498002185870a06d809a00080d207f402329a8021049c002185803a04c870a27981260de8cf25d241330008616018815e8ac816203841270188125038c06200082060858ba22828e3207f81b5018c0be03884e200e80ea0008e860808e9201880f620140e31388042000861a018876a3a4813268f9f6668e9b66038862205140630df876e3a1819a9e4806104cc002283822504bc03a01080027d985f6283810903ecb8601140e3000a97206980ed034c15a07040bf0168001021c08637a405f0178de902ecd6206c40270098de902bc31637a40ab4538de9028c92e37a408f358980901fcf6637a406b36a8de9014cdb237a40473588f6d00ec002016876e00e401f2e19a59005c08a000400b02a8059001ca2628a837e1db819a1da86860ee4003005801e00180520028dea1388c8200080b20508d56011400b002896e309801e001801601f803258a80ba0078006005800a18d80ee08a806a014c0520078006005800a25b8c260844053002896e24880e2007800637a8016002805202380a2138813a32089a6079837e08c8199028ce0a00340530028156060801657789a62cf80ae04b80a2014a24688c8959014c00a5778b3e010801e0018dea17c8016343805213840af0028156010801e0018dea17c80162ee8c36138a06a0138d6e014c666089402b02f817e8ec8051007c00a00780dd005c00a00a80de00180ae05e81fe0058002355401b134865d005c0ae010817a07f800637a8002034801a005a01103bc00e25b40af02b82b200a84e2001804203b85d200380fa00080d27869b72132a01903ec006000801b3db81f20068e1e04f40ef00a80ae0ac800a25b800e03e806b3a48042138800600080d26949a4e01a9e1a7ac84ae6dc40af138800637a80c60008d5602781fe248818207681f23d384ba256876a048402b007800618d401f002896e3828221002c0ae002819200780ca39a8029007c1923e8801d02bc192063801d002c19202b80ea0028cf237a400b0648006371813600240df037896d00ac02a16a800a05b40e322c818626c40df0038221033de0a7a984b280340c3030834604c40bb30980de03ba46200c807d02cc0c63478141029c16a02f81b9003e0f21db800e03c895a02e80c61cc804203a84e2108876613782ee027808633b8de900bc00637a400f1db895a02c855e074819202984220038c920e8817e9b2400f07481920338422029802e58a80a630d800e108a58230080e2a2980522ad812e01e40cf02984222ac802e033818a40f40cf10880a62ac802e317905d00bc02e07a40b31db895a07481920298422078819e05f8c92003962a06480a630d80e202c842207a903d02cc0ce06280b1078c95a0648ab23938e562e88b9a89585920628acd074c76e01641b728389e65d0416305881c1008d0d208740030008021005c0020054167000816506ac0021e5417300087ed052c002660414300094b5048c002525411300094b903cc0024e940c7000946101cc002508405f04481cd00fc04a04a4033000803237a8bd2017896e83c859e51e84e2394803e03180f22dd82324628c8201c8d5a42b8c7103cc03a017896e83c859e2f48bce2ee8e3a2d9897224a8505031c05e078403f017896e2ee82d603c80c600f80a2038812e9e18b6625c8b168e6835658640c7000947a017896e83c8e86018ce92018405f00c8dea00e805e33c80e9017c00200c8dea2ee819206f8472138861a01780c63138c6654c8a0e52f40c7000803237a820603c8c56282a246518a6ba52d405f06481b200ccc9a0318aa62f48bba00e81420488536017814a38e80621c48daa00c81d242b947500cc1722c08afe0318aa60178bba05085362f4803a048814a38e806236a87122f3831a00192fa))) (q (q (ReplayFast.packedGroup 5 0x2ae81122da8e1a9258f8a0418c9d005c03203c8346031800e07d82260078142001837a2e0800a010801a48991763958f8a64e8111001c00e07d80420898b460059166855a23e0018121007c00e2d1891a007400700180330038042089800a2b2a406459a156031804200681f500bc0ea00ac012003400302c8001009e40200040239688001007da1a000401b8ad8001005e15e000401333b8001002c9f6000c00200240071da80f1000c0020598005002c002005809e01080c60028142348815206a400b00080c60048016027873201082260028a16459a156006400b00080420898732004800602283460de80a2002a406459a1560318016027801b054876a03aa002048400b0de82262e082d62ae8112002810641e401707780130168005003c0021cc4007000801e1cc812201082260038142001801602740070778005003c002001822600781220b58732004815202a800e03a809e16889ea2b186c5004c006007834606080128954007256800208980f22b2804200182d61cc801e00b80260088142060801a00480820394023285916e885916644689ea008a2fe0768d0e0328f0e081402700b802600080420b58152021820206a8d0e194402700182d6060801a0728cde02080da0864007000800600781221cc802e08981a2067815203a81fa0278e420098142060817200c89ea1b74027000809e08980420488732005d40e031400700b801600082261cc81a2067821600189ea0608031005c0020098036089804205083fa0b5873200b81a206781da008803200a83d2005403700b819e060844100cc196256402700b8221008c1022bc401f21080021cc82d608981f6010802e0d7808602780162859166855801e0508182006814a0678cdea2d8082454401f000873218780c5006c02e083401700082d6021809e0108152006805e005401b000809e01082d6036811a07b801705081aa34880c5001c002001401306080ad003c196017400b01281d5001c7322718141000c01602f800a006800603784e2003806a03b8c5e0108062000a86693180ce09c8909003c00e0068002138808a016801e03d80128ac81c65f28021004c00a001893a6ae9a721c39b5e004806e32f869609040230d1800a00180ee1678c5e0088001007c002003808a002806201683462e2800613880ee1678c5e0ac8076007812a008c0a60f5401f002800603b896e0188aaa2a4811663c804d003c0020228006317896e000800e9ad822e) (ReplayFast.packedGroup 3 0x102802d000c00e004889a089800a0508002246a1f5004c00e089800a0108006027911a459993a04499be00480e9000c00e050889a2ab822600280420b583d62c3800285b810e446807a459805664e80260448aca92880f1006e2f200b40170038072001809e0b58042089800a00a80ea66f8f5e8bc8112031993a459911a0088bfe05040070038b7a3c1803207d8eae03c80420898b46002801e05080060de801601c81720e5876a0488836390a23e0cf99fe486a5c2407401700381f6089801e05080060de8b820028b46010802e0b5803203c8f060d180160488476390a3c2)) (ReplayFast.packedGroup 2 0xb80020898042005800e00280060278e4e3d799be5818bde35a88ee2c08aa637881760ba854d000c016001809e2aa800200489aa0068eb600b401b001809e3cd802e0018f5e02740130058002001809e2ab88ae0b583e20f58b0e2cd801a3508f2a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z830:=m.sepC 16 (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2635:=zu 51 0 [50,55,19] (by decide)
  have Z2638:=zu 51 0 [50,35,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2794:=zu 54 0 [55,50,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  intro h16 h32 h54 h78 h84 h87 h92 h93 h96 h104 h112 h118 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35410 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 14 1 (by decide)),(R (zp false [33,39,57] [] 0 0 (by decide)) u104 104),bk1.1.1.1.1.2.1⟩,⟨(R u16 Z790 16),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1583,(zp false [5,29] [46] 0 1 (by decide)),Z1583,Z1583⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,23,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z163,(zb 35 1 (by decide)),Z163,Z163⟩,⟨(R Z1093 u93 93),(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z1885 u104 104),(zp false [18,23] [46] 0 1 (by decide)),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u54 Z2757 54),(zp false [9,23,30] [] 0 0 (by decide)),(R u54 Z2757 54),(R u54 Z2757 54)⟩⟩,⟨⟨Z328,(zb 61 1 (by decide)),Z328,Z328⟩,⟨Z1207,(R (R (zp true [21,31,55] [] 0 0 (by decide)) u32 32) u96 96),Z1207,Z1207⟩,⟨Z2066,(R (zp false [30,39] [46] 0 1 (by decide)) u104 104),Z2066,Z2066⟩,⟨(R Z2972 u60 60),(R (zp false [17,39,51] [] 0 0 (by decide)) u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z485,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u32 32) u96 96),Z485,Z485⟩,⟨(R u92 Z1348 92),(R (zp true [28,41,61] [] 0 0 (by decide)) u93 93),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,23,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R Z3210 u118 118),(zp false [20,57,63] [] 0 0 (by decide)),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 19 5 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z904,(R (R (zp true [13,19,55] [] 0 0 (by decide)) u78 78) u84 84),Z904,Z904⟩,⟨(R (R Z1624 u87 87) u93 93),(zp false [6,23] [46] 0 1 (by decide)),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,30,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z193 u84 84),(zb 41 2 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1109,(R (R (R (zp true [14,28,31] [] 0 0 (by decide)) u32 32) u93 93) u96 96),Z1109,Z1109⟩,⟨Z1950,(zp false [20,23] [40] 1 0 (by decide)),Z1950,Z1950⟩,⟨Z2827,(zp false [9,30,51] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z356,(R (R (zp true [11,31] [16] 1 0 (by decide)) u32 32) u96 96),Z356,Z356⟩,⟨(R (R Z1253 u84 84) u96 96),(R (R (R (zp true [22,31,41] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z2180,(zp false [51,54] [40] 1 0 (by decide)),Z2180,Z2180⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,23,33] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 Z1390 92),(R (R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3262,(zp false [23,30,51] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 24 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z957,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z957,Z957⟩,⟨Z1774,(zp false [9,18] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨Z2647,(zp false [6,17,63] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z262,(zb 48 0 (by decide)),Z262,Z262⟩,⟨Z1142,(R (R (R (zp true [19,25,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1142,Z1142⟩,⟨Z2000,(zp false [23,29] [46] 0 1 (by decide)),Z2000,Z2000⟩,⟨(R u54 Z2851 54),(zp false [17,20,29] [] 0 0 (by decide)),(R u54 Z2851 54),(R u54 Z2851 54)⟩⟩,⟨⟨Z372,(R (R (zp true [21,31] [16] 1 0 (by decide)) u32 32) u96 96),Z372,Z372⟩,⟨(R Z1302 u93 93),(R (R (R (zp true [25,28,31] [] 0 0 (by decide)) u32 32) u93 93) u96 96),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,6,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u124 Z3092 124),(zp false [18,30,33] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u92 Z607 92),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1472,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z1472,Z1472⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,6,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3322,(zp false [24,29,51] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 28 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1001,(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z1001,Z1001⟩,⟨Z1849,(zp false [17,23] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨(R u54 bk49.2.1.2.2.2.2 54),(zp false [9,17,33] [] 0 0 (by decide)),(R u54 bk49.2.1.2.2.2.2 54),(R u54 bk49.2.1.2.2.2.2 54)⟩⟩,⟨⟨(R Z294 u78 78),(zb 54 2 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1159,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1159,Z1159⟩,⟨Z2050,(zp false [24,57] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨(R Z2891 u104 104),(zp false [17,24,51] [] 0 0 (by decide)),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [31,37] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1329 u28 28),(R (R (zp true [26,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨bk43.2.1.2.1.1,(zp false [3,17,54] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [20,23,39] [] 0 0 (by decide)) u104 104),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z724,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u84 84) u112 112),Z724,Z724⟩,⟨Z1529,(zp false [3,30] [46] 0 1 (by decide)),Z1529,Z1529⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,17,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3380,(zp false [29,33,57] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 17 0 (by decide)),(R (zp false [39,54,63] [] 0 0 (by decide)) u104 104),bk1.1.1.2.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,37,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1587,(R (zp false [5,39] [40] 1 0 (by decide)) u104 104),Z1587,Z1587⟩,⟨(R u54 bk49.1.2.2.1.2.1 54),(zp false [5,23,57] [] 0 0 (by decide)),(R u54 bk49.1.2.2.1.2.1 54),(R u54 bk49.1.2.2.1.2.1 54)⟩⟩,⟨⟨Z167,(zb 37 0 (by decide)),Z167,Z167⟩,⟨Z1097,(R (R (zp true [14,19,28] [] 0 0 (by decide)) u84 84) u93 93),Z1097,Z1097⟩,⟨(R Z1889 u104 104),(zp false [18,29] [46] 0 1 (by decide)),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2794,(zp false [9,23,54] [] 0 0 (by decide)),Z2794,Z2794⟩⟩,⟨⟨Z335,(zb 62 0 (by decide)),Z335,Z335⟩,⟨Z1214,(zp true [21,37,41] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨Z2072,(zp false [30,57] [40] 1 0 (by decide)),Z2072,Z2072⟩,⟨Z2979,(zp false [17,51,57] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨Z499,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z499,Z499⟩,⟨Z1352,(R (R (zp true [31,35,41] [] 0 0 (by decide)) u32 32) u96 96),Z1352,Z1352⟩,⟨bk109.2.1.1.2.2.1,(zp false [3,23,63] [] 0 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨Z3234,(R (zp false [23,24,39] [] 0 0 (by decide)) u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 20 3 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z908,Z908⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [6,30] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.2.1,(zp false [5,33,63] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 44 1 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨(R u54 Z1113 54),(R (R (zp true [14,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u54 Z1959 54),(zp false [20,29] [46] 0 1 (by decide)),(R u54 Z1959 54),(R u54 Z1959 54)⟩,⟨(R Z2836 u87 87),(zp false [9,51,57] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z360,(R (R (zp true [13,19] [32] 0 1 (by decide)) u78 78) u84 84),Z360,Z360⟩,⟨Z1261,(R (R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z1261,Z1261⟩,⟨Z2203,(zp false [54,63] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [18,24,29] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,25,38] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u92 Z1395 92),(R (R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk45.2.1.2.2.1,(zp false [3,30,63] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3267,(zp false [23,33,51] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 25 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z962,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),Z962,Z962⟩,⟨Z1781,(zp false [9,29] [40] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R Z2653 u60 60),(zp false [6,23,29] [] 0 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z269,(zb 51 1 (by decide)),Z269,Z269⟩,⟨(R Z1146 u118 118),(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2018,(R (zp false [23,39] [46] 0 1 (by decide)) u104 104),Z2018,Z2018⟩,⟨(R u54 Z2855 54),(zp false [17,20,54] [] 0 0 (by decide)),(R u54 Z2855 54),(R u54 Z2855 54)⟩⟩,⟨⟨Z385,(R (R (R (zp true [22,31] [32] 0 1 (by decide)) u32 32) u87 87) u96 96),Z385,Z385⟩,⟨Z1307,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1307,Z1307⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,6,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u124 (R u92 Z3096 92) 124),(zp false [18,30,63] [] 0 0 (by decide)),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1477,(zp false [3,5] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨Z2456,(zp false [5,9,23] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3328,(zp false [24,30,33] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 29 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1014 u28 28),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1857,(zp false [17,29] [46] 0 1 (by decide)),Z1857,Z1857⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,18,23] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z298 u78 78),(zb 55 2 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1163,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u112 112),Z1163,Z1163⟩,⟨Z2054,(zp false [29,33] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z459,(R (R (R (zp true [31,47] [16] 0 0 (by decide)) u32 32) u96 96) u112 112),Z459,Z459⟩,⟨(R u92 Z1334 92),(R (R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u54 Z3173 54),(zp false [20,29,30] [] 0 0 (by decide)),(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩,⟨⟨Z767,(zp true [11,21,37] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1539,(zp false [3,51] [40] 1 0 (by decide)),Z1539,Z1539⟩,⟨bk113.1.1.2.2.1,(zp false [5,18,30] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3415,(R (zp false [29,39,63] [] 0 0 (by decide)) u104 104),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 17 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1591,(zp false [5,63] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,29,30] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z178,(zb 38 2 (by decide)),Z178,Z178⟩,⟨Z1101,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1101,Z1101⟩,⟨bk109.1.1.2.1.1,(R (zp false [18,39] [40] 1 0 (by decide)) u104 104),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2807,(zp false [9,24,30] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z348,(zb 62 3 (by decide)),Z348,Z348⟩,⟨Z1224,(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),Z1224,Z1224⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [33,51] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u124 Z2986 124),(zp false [18,20,23] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1371,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u32 32) u96 96),Z1371,Z1371⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,24,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3239,(zp false [23,29,30] [] 0 0 (by decide)),Z3239,Z3239⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 22 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z929,(R (R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78) u87 87) u96 96),Z929,Z929⟩,⟨Z1754,(zp false [6,51] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.1.2.1,(zp false [5,51,54] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(m.conC 4 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1123,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1123,Z1123⟩,⟨Z1987,(R (zp false [20,39] [40] 1 0 (by decide)) u104 104),Z1987,Z1987⟩,⟨Z2840,(zp false [17,18,24] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z364 16),(R (R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78) u96 96),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1276,(R (zp true [22,37,55] [] 0 0 (by decide)) u87 87),Z1276,Z1276⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,5,17] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk107.2.2.2.2.2.2,(zp false [18,24,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u92 Z1442 92),(R (R (R (zp true [31,47,55] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk45.2.2.1.2.1,(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3292,(R (zp false [23,39,57] [] 0 0 (by decide)) u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 26 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z986 u84 84),(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u93 93),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨bk107.1.1.2.1.2.2,(zp false [9,33] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u124 Z2662 124),(zp false [6,29,51] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z273,(zb 53 0 (by decide)),Z273,Z273⟩,⟨Z1151,(R (R (R (zp true [19,31,37] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1151,Z1151⟩,⟨Z2034,(zp false [23,63] [46] 0 1 (by decide)),Z2034,Z2034⟩,⟨Z2871,(zp false [17,23,30] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨(R Z402 u104 104),(R (R (zp true [26,31] [16] 0 0 (by decide)) u32 32) u96 96),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1315,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1315,Z1315⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3105,(R (zp false [18,39,57] [] 0 0 (by decide)) u104 104),Z3105,Z3105⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1489,(zp false [3,17] [46] 0 1 (by decide)),Z1489,Z1489⟩,⟨bk49.1.1.1.1.2.1,(zp false [5,9,63] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨Z3353,(zp false [24,30,63] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z139,(m.conC 11 (by decide)),Z139,Z139⟩,⟨Z1057,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),Z1057,Z1057⟩,⟨Z1862,(R (zp false [17,39] [40] 1 0 (by decide)) u104 104),Z1862,Z1862⟩,⟨(R Z2731 u118 118),(R (zp false [9,18,39] [] 0 0 (by decide)) u104 104),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z308,(zb 57 0 (by decide)),Z308,Z308⟩,⟨Z1167,(zp true [21,25,37] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2058,(zp false [29,54] [40] 1 0 (by decide)),Z2058,Z2058⟩,⟨Z2946,(zp false [17,29,57] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z472,(R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u96 96),Z472,Z472⟩,⟨Z1338,(R (R (R (zp true [28,31,35] [] 0 0 (by decide)) u32 32) u93 93) u96 96),Z1338,Z1338⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,18,63] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3197,(zp false [20,29,54] [] 0 0 (by decide)),Z3197,Z3197⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R (zp true [11,28,31] [] 0 0 (by decide)) u32 32) u93 93) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1545 u32 32),(zp false [3,63] [40] 1 0 (by decide)),(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,18,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3434,(zp false [29,54,63] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 18 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z883,(R (R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84) u93 93),Z883,Z883⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(zp false [6,18] [40] 1 0 (by decide)),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,29,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z188 u84 84),(zb 39 2 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u54 Z1105 54),(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨bk109.1.1.2.2.2.1,(zp false [18,54] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2816,(R (zp false [9,29,39] [] 0 0 (by decide)) u104 104),Z2816,Z2816⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [7,19] [16] 1 0 (by decide)) u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (zp true [22,28,61] [] 0 0 (by decide)) u87 87) u93 93),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨Z2175,(R (zp false [39,51] [40] 1 0 (by decide)) u104 104),Z2175,Z2175⟩,⟨Z2990,(R (zp false [18,20,39] [] 0 0 (by decide)) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1385 u28 28),(R (R (zp true [31,37,55] [] 0 0 (by decide)) u32 32) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk109.1.2.1.1.2,(zp false [3,29,51] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3255,(zp false [23,29,54] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 23 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z933 u84 84),(R (R (zp true [13,22,55] [] 0 0 (by decide)) u78 78) u87 87),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1769,(zp false [6,57] [46] 0 1 (by decide)),Z1769,Z1769⟩,⟨Z2626,(zp false [5,57,63] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 47 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1132,(R (zp true [19,21,37] [] 0 0 (by decide)) u84 84),Z1132,Z1132⟩,⟨(R (R Z1993 u104 104) u118 118),(zp false [20,57] [40] 1 0 (by decide)),(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,⟨(R u54 Z2844 54),(zp false [17,18,51] [] 0 0 (by decide)),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [19,22] [32] 0 0 (by decide)) u84 84) u87 87),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1284,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u87 87) u112 112),Z1284,Z1284⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨(R u124 (R u92 Z3085 92) 124),(zp false [18,29,51] [] 0 0 (by decide)),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z593,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u32 32) u96 96),Z593,Z593⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R (zp true [31,55,62] [] 0 0 (by decide)) u32 32) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,54,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3317,(zp false [23,51,63] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 26 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z993,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z993,Z993⟩,⟨bk107.1.1.2.2.2.1,(zp false [9,57] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u124 Z2671 124),(R (zp false [6,39,51] [] 0 0 (by decide)) u104 104),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z285,(zb 53 4 (by decide)),Z285,Z285⟩,⟨Z1155,(R (R (R (zp true [19,31,55] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1155,Z1155⟩,⟨(R Z2044 u104 104),(zp false [24,30] [46] 0 1 (by decide)),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R (R Z2887 u104 104) u118 118),(zp false [17,23,63] [] 0 0 (by decide)),(R (R Z2887 u104 104) u118 118),(R (R Z2887 u104 104) u118 118)⟩⟩,⟨⟨Z406,(R (R (R (zp true [28,31] [32] 0 1 (by decide)) u32 32) u93 93) u96 96),Z406,Z406⟩,⟨Z1325,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1325,Z1325⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,17,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk45.2.2.1.2.2.1,(zp false [18,54,63] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z683 16),(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1525,(zp false [3,23] [46] 0 1 (by decide)),Z1525,Z1525⟩,⟨bk49.1.2.1.1.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3373,(zp false [29,30,51] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z159,(zb 33 3 (by decide)),Z159,Z159⟩,⟨Z1067,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1067,Z1067⟩,⟨Z1877,(zp false [17,57] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨(R u54 Z2749 54),(zp false [9,20,29] [] 0 0 (by decide)),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z319,(m.conC 2 (by decide)),Z319,Z319⟩,⟨Z1201,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1201,Z1201⟩,⟨Z2062,(zp false [29,63] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨Z2965,(zp false [17,30,57] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z478,(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u96 96),Z478,Z478⟩,⟨(R u92 Z1344 92),(R (R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u93 93) u96 96) u112 112),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk45.1.2.1.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R Z3206 u118 118),(zp false [20,33,51] [] 0 0 (by decide)),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u16 Z781 16),(R (R (zp true [11,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(zp false [5,18] [40] 1 0 (by decide)),(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨(R u113 Z2521 113),(R (zp false [5,20,39] [] 0 0 (by decide)) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,(R (zp false [30,39,51] [] 0 0 (by decide)) u104 104),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 14 3 (by decide)),(R (zp false [33,39,63] [] 0 0 (by decide)) u104 104),bk1.1.1.1.2.1⟩,⟨(R u16 Z792 16),(zp true [11,35,41] [] 0 0 (by decide)),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1584,(zp false [5,30] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.2.1.2.1,(zp false [5,23,33] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z164,(zb 35 2 (by decide)),Z164,Z164⟩,⟨(R (R Z1094 u87 87) u93 93),(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R Z1886 u104 104),(zp false [18,24] [40] 1 0 (by decide)),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u54 Z2759 54),(zp false [9,23,33] [] 0 0 (by decide)),(R u54 Z2759 54),(R u54 Z2759 54)⟩⟩,⟨⟨Z330,(m.conC 7 (by decide)),Z330,Z330⟩,⟨Z1208,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1208,Z1208⟩,⟨Z2067,(zp false [30,51] [40] 1 0 (by decide)),Z2067,Z2067⟩,⟨(R u124 Z2973 124),(R (zp false [17,39,54] [] 0 0 (by decide)) u104 104),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z488,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z488,Z488⟩,⟨(R u92 Z1349 92),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u112 112),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk109.1.2.2.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3211,(zp false [23,24,29] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 20 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z905,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),Z905,Z905⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [6,24] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,33,39] [] 0 0 (by decide)) u104 104),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z194,(zb 41 4 (by decide)),Z194,Z194⟩,⟨(R u54 Z1110 54),(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u54 Z1953 54),(zp false [20,23] [46] 0 1 (by decide)),(R u54 Z1953 54),(R u54 Z1953 54)⟩,⟨Z2830,(zp false [9,30,57] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z357,(R (R (zp true [11,31] [32] 0 0 (by decide)) u32 32) u96 96),Z357,Z357⟩,⟨Z1254,(R (R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u87 87) u96 96) u112 112),Z1254,Z1254⟩,⟨Z2199,(zp false [51,57] [40] 1 0 (by decide)),Z2199,Z2199⟩,⟨bk43.2.2.1.2.2.1,(R (zp false [18,23,39] [] 0 0 (by decide)) u104 104),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 Z1391 92),(R (R (zp true [31,38,55] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3263,(zp false [23,30,57] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 24 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z958,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),Z958,Z958⟩,⟨Z1778,(zp false [9,20] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨(R Z2649 u60 60),(zp false [6,18,29] [] 0 0 (by decide)),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z263,(zb 48 2 (by decide)),Z263,Z263⟩,⟨(R Z1143 u118 118),(R (zp true [19,25,35] [] 0 0 (by decide)) u84 84),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2006,(zp false [23,30] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨(R u54 Z2852 54),(zp false [17,20,30] [] 0 0 (by decide)),(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨(R u16 Z373 16),(R (R (zp true [21,31] [32] 0 1 (by decide)) u32 32) u96 96),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1304,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1304,Z1304⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,6,30] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u124 (R u92 Z3093 92) 124),(R (zp false [18,30,39] [] 0 0 (by decide)) u104 104),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u92 Z611 92),(zp true [7,37,38] [] 0 0 (by decide)),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1473,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z1473,Z1473⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [5,6,39] [] 0 0 (by decide)) u104 104),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3324,(zp false [24,29,54] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 28 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1002,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z1002,Z1002⟩,⟨Z1850,(zp false [17,23] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨bk49.2.2.1.2.2.1,(zp false [9,17,51] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨(R Z295 u78 78),(m.conC 3 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1160,(R (R (zp true [19,35,47] [] 0 0 (by decide)) u84 84) u112 112),Z1160,Z1160⟩,⟨Z2051,(zp false [24,63] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨(R (R Z2892 u104 104) u118 118),(zp false [17,24,57] [] 0 0 (by decide)),(R (R Z2892 u104 104) u118 118),(R (R Z2892 u104 104) u118 118)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [31,38] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1330 u28 28),(R (R (zp true [26,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,17,63] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [20,24,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [11,19,55] [] 0 0 (by decide)) u84 84),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1536,(zp false [3,33] [40] 1 0 (by decide)),Z1536,Z1536⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,17,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3388,(zp false [29,33,63] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 17 1 (by decide)),(R (zp false [39,57,63] [] 0 0 (by decide)) u104 104),(R u1 Z18 1)⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,37,55] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1588,(zp false [5,51] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,23,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z172,(zb 37 1 (by decide)),Z172,Z172⟩,⟨Z1098,(R (R (R (zp true [14,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1098,Z1098⟩,⟨Z1890,(zp false [18,30] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨Z2795,(zp false [9,23,57] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨Z341,(m.conC 6 (by decide)),Z341,Z341⟩,⟨Z1217,(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),Z1217,Z1217⟩,⟨Z2075,(zp false [30,57] [46] 0 1 (by decide)),Z2075,Z2075⟩,⟨(R u124 Z2983 124),(zp false [17,51,63] [] 0 0 (by decide)),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z500,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z500,Z500⟩,⟨Z1353,(R (R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1353,Z1353⟩,⟨bk109.2.1.1.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3235,(zp false [23,24,51] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z35,(zb 20 4 (by decide)),Z35,Z35⟩,⟨Z926,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z926,Z926⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [6,30] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [5,39,51] [] 0 0 (by decide)) u104 104),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 44 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u54 Z1114 54),(R (R (zp true [14,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u54 Z1962 54),(zp false [20,30] [40] 1 0 (by decide)),(R u54 Z1962 54),(R u54 Z1962 54)⟩,⟨(R Z2837 u87 87),(zp false [9,57,63] [] 0 0 (by decide)),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u16 Z361 16),(R (R (R (zp true [13,31] [16] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1266,(R (zp true [22,35,37] [] 0 0 (by decide)) u87 87),Z1266,Z1266⟩,⟨Z2204,(zp false [57,63] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [18,24,30] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1397,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u32 32) u96 96),Z1397,Z1397⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3272,(zp false [23,33,57] [] 0 0 (by decide)),Z3272,Z3272⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 25 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R (R Z983 u84 84) u87 87),(R (R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1782,(zp false [9,29] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨(R Z2654 u60 60),(zp false [6,24,29] [] 0 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z270,(zb 51 2 (by decide)),Z270,Z270⟩,⟨(R Z1147 u118 118),(R (R (R (R (zp true [19,28,31] [] 0 0 (by decide)) u32 32) u84 84) u93 93) u96 96),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2020,(zp false [23,51] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨(R u54 Z2856 54),(zp false [17,20,63] [] 0 0 (by decide)),(R u54 Z2856 54),(R u54 Z2856 54)⟩⟩,⟨⟨Z391,(R (zp true [22,61] [32] 0 0 (by decide)) u87 87),Z391,Z391⟩,⟨Z1312,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1312,Z1312⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,9,17] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u124 (R u92 Z3097 92) 124),(R (zp false [18,33,39] [] 0 0 (by decide)) u104 104),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,38,55] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1484,(zp false [3,6] [40] 1 0 (by decide)),Z1484,Z1484⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,9,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3337,(R (zp false [24,30,39] [] 0 0 (by decide)) u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 29 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1042,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1858,(zp false [17,30] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.2.1.2.2.1,(zp false [9,18,24] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z299 u78 78),(zb 55 3 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1164,(R (zp true [19,55,61] [] 0 0 (by decide)) u84 84),Z1164,Z1164⟩,⟨Z2055,(R (zp false [29,39] [40] 1 0 (by decide)) u104 104),Z2055,Z2055⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [17,29,39] [] 0 0 (by decide)) u104 104),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z463,(R (R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u96 96) u112 112),Z463,Z463⟩,⟨(R u92 Z1335 92),(R (R (zp true [26,31,55] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨(R u54 Z3176 54),(zp false [20,29,33] [] 0 0 (by decide)),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1540 u32 32),(zp false [3,51] [46] 0 1 (by decide)),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,18,39] [] 0 0 (by decide)) u104 104),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3417,(zp false [29,51,54] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 17 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1592,(zp false [5,63] [46] 0 1 (by decide)),Z1592,Z1592⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z180,(zb 38 3 (by decide)),Z180,Z180⟩,⟨(R u54 Z1102 54),(R (R (zp true [14,22,28] [] 0 0 (by decide)) u87 87) u93 93),(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨bk109.1.1.2.2.1,(zp false [18,51] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2809,(zp false [9,24,57] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R Z349 u87 87),(zb 62 4 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1225 u32 32),(R (R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [33,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u124 Z2987 124),(zp false [18,20,24] [] 0 0 (by decide)),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1381 u28 28),(R (R (zp true [31,37,38] [] 0 0 (by decide)) u32 32) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk109.1.2.2.1.1,(zp false [3,29,30] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3241,(zp false [23,29,33] [] 0 0 (by decide)),Z3241,Z3241⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 22 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z930 u84 84),(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1755,(zp false [6,54] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,51,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 47 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1124,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1124,Z1124⟩,⟨(R (R Z1990 u104 104) u118 118),(zp false [20,51] [40] 1 0 (by decide)),(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,⟨(R u54 Z2841 54),(zp false [17,18,29] [] 0 0 (by decide)),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z365,(R (zp true [13,61] [32] 0 0 (by decide)) u78 78),Z365,Z365⟩,⟨Z1278,(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),Z1278,Z1278⟩,⟨bk43.2.1.1.1.1,(zp false [3,5,23] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [18,29,30] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z565,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z565,Z565⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨bk109.2.1.2.2.1,(R (zp false [3,39,63] [] 0 0 (by decide)) u104 104),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R u124 Z3295 124),(R (zp false [23,39,63] [] 0 0 (by decide)) u104 104),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 26 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z988 u87 87),(R (R (zp true [13,28,41] [] 0 0 (by decide)) u78 78) u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [9,39] [40] 1 0 (by decide)) u104 104),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u124 Z2665 124),(zp false [6,29,54] [] 0 0 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z276,(zb 53 1 (by decide)),Z276,Z276⟩,⟨Z1152,(R (R (R (zp true [19,31,38] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1152,Z1152⟩,⟨Z2038,(zp false [24,29] [40] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2873,(zp false [17,23,33] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R (zp true [26,31] [16] 1 0 (by decide)) u32 32) u96 96),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1316,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1316,Z1316⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [18,39,63] [] 0 0 (by decide)) u104 104),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1490,(zp false [3,18] [40] 1 0 (by decide)),Z1490,Z1490⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,17,18] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3357,(R (zp false [24,33,39] [] 0 0 (by decide)) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,(zb 33 0 (by decide)),Z141,Z141⟩,⟨Z1063,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1063,Z1063⟩,⟨Z1866,(zp false [17,51] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨(R u54 Z2736 54),(zp false [9,18,51] [] 0 0 (by decide)),(R u54 Z2736 54),(R u54 Z2736 54)⟩⟩,⟨⟨Z309,(zb 57 2 (by decide)),Z309,Z309⟩,⟨Z1168,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z1168,Z1168⟩,⟨Z2059,(zp false [29,57] [40] 1 0 (by decide)),Z2059,Z2059⟩,⟨Z2952,(zp false [17,29,63] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨Z474,(R (R (zp true [31,61] [32] 0 0 (by decide)) u32 32) u96 96),Z474,Z474⟩,⟨Z1341,(R (R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u93 93) u96 96),Z1341,Z1341⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [3,20,23] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨Z3200,(zp false [20,29,63] [] 0 0 (by decide)),Z3200,Z3200⟩⟩,⟨⟨Z776,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z776,Z776⟩,⟨Z1563,(zp false [5,9] [40] 1 0 (by decide)),Z1563,Z1563⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3437,(zp false [29,57,63] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 18 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z894,(R (R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78) u84 84) u96 96),Z894,Z894⟩,⟨(R (R Z1621 u93 93) u96 96),(zp false [6,18] [46] 0 1 (by decide)),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨bk113.1.2.1.2.1,(zp false [5,29,57] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 39 4 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1106,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z1106,Z1106⟩,⟨Z1939,(zp false [18,57] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2818,(zp false [9,29,51] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z353,(R (R (zp true [7,31] [16] 1 0 (by decide)) u32 32) u96 96),Z353,Z353⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u93 93),(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨Z2176,(R (zp false [39,54] [40] 1 0 (by decide)) u104 104),Z2176,Z2176⟩,⟨Z2991,(zp false [18,20,63] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1387 92),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk109.2.1.2.1.1,(zp false [3,29,54] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3258,(zp false [23,29,57] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 23 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z934,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u87 87),Z934,Z934⟩,⟨Z1770,(zp false [6,63] [40] 1 0 (by decide)),Z1770,Z1770⟩,⟨Z2628,(zp false [6,17,20] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z244,(zb 47 4 (by decide)),Z244,Z244⟩,⟨Z1133,(R (R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u84 84) u87 87) u96 96),Z1133,Z1133⟩,⟨(R Z1994 u118 118),(zp false [20,63] [40] 1 0 (by decide)),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2845,(zp false [17,18,54] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨Z369,(R (R (R (zp true [19,31] [16] 1 0 (by decide)) u32 32) u84 84) u96 96),Z369,Z369⟩,⟨Z1290,(R (zp true [22,55,61] [] 0 0 (by decide)) u87 87),Z1290,Z1290⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,5,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u124 (R u92 Z3087 92) 124),(zp false [18,29,54] [] 0 0 (by decide)),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1467,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u96 96),Z1467,Z1467⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,57,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3318,(zp false [23,57,63] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 28 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z995,(R (R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z995,Z995⟩,⟨bk107.1.2.1.1.1,(zp false [17,18] [40] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R Z2677 u84 84),(zp false [9,17,24] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z286,(zb 53 5 (by decide)),Z286,Z286⟩,⟨Z1156,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1156,Z1156⟩,⟨(R Z2046 u104 104),(zp false [24,33] [40] 1 0 (by decide)),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R Z2888 u118 118),(zp false [17,24,29] [] 0 0 (by decide)),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [31,35] [16] 1 0 (by decide)) u32 32) u96 96),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1326,(zp true [25,55,61] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨(R u107 Z2241 107),(zp false [3,17,33] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk109.2.2.2.1.2.2,(zp false [18,57,63] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z685 16),(R (R (zp true [11,14,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1526,(zp false [3,24] [40] 1 0 (by decide)),Z1526,Z1526⟩,⟨(R u49 Z2505 49),(zp false [5,17,33] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3375,(zp false [29,30,63] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z160,(zb 33 4 (by decide)),Z160,Z160⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1879,(zp false [17,63] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R u54 Z2750 54),(zp false [9,20,63] [] 0 0 (by decide)),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z320,(m.conC 8 (by decide)),Z320,Z320⟩,⟨Z1202,(R (R (zp true [21,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1202,Z1202⟩,⟨Z2063,(zp false [29,63] [46] 0 1 (by decide)),Z2063,Z2063⟩,⟨(R Z2968 u60 60),(zp false [17,30,63] [] 0 0 (by decide)),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z480,(zp true [55,61] [16] 0 0 (by decide)),Z480,Z480⟩,⟨(R u92 Z1345 92),(R (R (R (zp true [28,31,55] [] 0 0 (by decide)) u32 32) u93 93) u96 96),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3207,(R (zp false [20,39,51] [] 0 0 (by decide)) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1570 u78 78) u93 93),(zp false [5,20] [40] 1 0 (by decide)),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨Z2522,(zp false [5,20,51] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3454,(zp false [30,51,57] [] 0 0 (by decide)),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 14 4 (by decide)),(R (zp false [39,51,54] [] 0 0 (by decide)) u104 104),bk1.1.1.2.1.2.1⟩,⟨(R u16 Z795 16),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1585,(zp false [5,30] [46] 0 1 (by decide)),Z1585,Z1585⟩,⟨(R u54 bk49.1.2.2.2.1 54),(R (zp false [5,23,39] [] 0 0 (by decide)) u104 104),(R u54 bk49.1.2.2.2.1 54),(R u54 bk49.1.2.2.2.1 54)⟩⟩,⟨⟨Z165,(zb 35 4 (by decide)),Z165,Z165⟩,⟨Z1095,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨Z1887,(zp false [18,24] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨(R u54 Z2760 54),(R (zp false [9,23,39] [] 0 0 (by decide)) u104 104),(R u54 Z2760 54),(R u54 Z2760 54)⟩⟩,⟨⟨Z331,(zb 61 2 (by decide)),Z331,Z331⟩,⟨Z1211,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1211,Z1211⟩,⟨Z2068,(zp false [30,51] [46] 0 1 (by decide)),Z2068,Z2068⟩,⟨(R u124 Z2975 124),(R (zp false [17,39,63] [] 0 0 (by decide)) u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z489,(zp true [7,11,61] [] 0 0 (by decide)),Z489,Z489⟩,⟨Z1350,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u32 32) u96 96),Z1350,Z1350⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u104 104),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3220,(zp false [23,24,30] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 20 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z906,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),Z906,Z906⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp false [6,29] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,33,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 41 5 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u54 Z1111 54),(R (R (zp true [14,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u54 Z1955 54),(zp false [20,24] [40] 1 0 (by decide)),(R u54 Z1955 54),(R u54 Z1955 54)⟩,⟨Z2834,(zp false [9,30,63] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [11,31] [32] 0 1 (by decide)) u32 32) u96 96),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1255,(R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z1255,Z1255⟩,⟨Z2201,(zp false [54,57] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [18,23,51] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [7,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 Z1392 92),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3264,(zp false [23,30,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 24 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z959,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨Z1779,(zp false [9,23] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨(R Z2650 u60 60),(zp false [6,20,23] [] 0 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z267,(zb 48 4 (by decide)),Z267,Z267⟩,⟨(R Z1144 u118 118),(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u112 112),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2012,(zp false [23,33] [40] 1 0 (by decide)),Z2012,Z2012⟩,⟨(R u54 Z2853 54),(R (zp false [17,20,39] [] 0 0 (by decide)) u104 104),(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z380,(R (R (R (zp true [22,31] [16] 1 0 (by decide)) u32 32) u87 87) u96 96),Z380,Z380⟩,⟨(R Z1305 u93 93),(R (R (zp true [25,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨bk107.2.1.1.1.1,(zp false [3,6,33] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u124 (R u92 Z3094 92) 124),(zp false [18,30,51] [] 0 0 (by decide)),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1474,(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),Z1474,Z1474⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,6,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3325,(zp false [24,29,57] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 29 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1005,(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z1005,Z1005⟩,⟨Z1853,(zp false [17,24] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨bk49.2.2.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z296,(zb 54 5 (by decide)),Z296,Z296⟩,⟨Z1161,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),Z1161,Z1161⟩,⟨Z2052,(zp false [29,30] [40] 1 0 (by decide)),Z2052,Z2052⟩,⟨Z2893,(zp false [17,24,63] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [31,41] [16] 1 0 (by decide)) u32 32) u96 96),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1332,(R (R (zp true [26,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1332,Z1332⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,18,23] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3158,(R (zp false [20,24,39] [] 0 0 (by decide)) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z750,(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),Z750,Z750⟩,⟨Z1537,(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),Z1537,Z1537⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,18,23] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3390,(R (zp false [29,39,51] [] 0 0 (by decide)) u104 104),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 17 2 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1589,(zp false [5,51] [46] 0 1 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,24,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z174,(zb 38 0 (by decide)),Z174,Z174⟩,⟨(R u54 Z1099 54),(R (R (zp true [14,19,47] [] 0 0 (by decide)) u84 84) u112 112),(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨bk45.1.1.2.2.1,(zp false [18,30] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2796,(zp false [9,23,63] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨Z344,(zb 62 1 (by decide)),Z344,Z344⟩,⟨Z1220,(zp true [21,55,61] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [30,63] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u124 Z2984 124),(zp false [17,54,63] [] 0 0 (by decide)),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z501,(R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z501,Z501⟩,⟨Z1358,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u32 32) u96 96),Z1358,Z1358⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3236,(zp false [23,24,57] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 20 5 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z927,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z927,Z927⟩,⟨Z1731,(zp false [6,33] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,39,54] [] 0 0 (by decide)) u104 104),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 44 4 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u54 Z1115 54),(R (R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1965,(zp false [20,30] [46] 0 1 (by decide)),Z1965,Z1965⟩,⟨(R Z2838 u87 87),(zp false [17,18,20] [] 0 0 (by decide)),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u16 Z362 16),(R (R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78) u96 96),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1267,(R (zp true [22,37,38] [] 0 0 (by decide)) u87 87),Z1267,Z1267⟩,⟨Z2205,(zp false [57,63] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨bk107.2.2.2.1.1,(R (zp false [18,24,39] [] 0 0 (by decide)) u104 104),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (R (zp true [7,28,31] [] 0 0 (by decide)) u32 32) u93 93) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1403,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u96 96),Z1403,Z1403⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3278,(R (zp false [23,39,51] [] 0 0 (by decide)) u104 104),Z3278,Z3278⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 25 4 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R (R Z984 u84 84) u87 87),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1784,(zp false [9,30] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨(R u124 Z2659 124),(zp false [6,29,30] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z271,(zb 51 4 (by decide)),Z271,Z271⟩,⟨Z1149,(R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u84 84) u93 93) u112 112),Z1149,Z1149⟩,⟨Z2021,(zp false [23,54] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨Z2859,(zp false [17,23,24] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R Z400 u80 80),(R (R (zp true [25,31] [16] 1 0 (by decide)) u32 32) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1313,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1313,Z1313⟩,⟨bk107.1.2.2.1.1,(zp false [3,9,29] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u124 (R u92 Z3098 92) 124),(R (zp false [18,39,51] [] 0 0 (by decide)) u104 104),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1487,(zp false [3,9] [40] 1 0 (by decide)),Z1487,Z1487⟩,⟨bk49.1.1.1.2.1,(zp false [5,9,33] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3339,(zp false [24,30,51] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 29 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1044,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1044,Z1044⟩,⟨Z1859,(zp false [17,30] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,18,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z300,(m.conC 9 (by decide)),Z300,Z300⟩,⟨Z1165,(R (R (R (zp true [21,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z1165,Z1165⟩,⟨Z2056,(zp false [29,51] [40] 0 0 (by decide)),Z2056,Z2056⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,29,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z469,(R (R (R (zp true [31,47] [32] 0 0 (by decide)) u32 32) u96 96) u112 112),Z469,Z469⟩,⟨(R u92 Z1336 92),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk107.2.1.2.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3181,(R (zp false [20,29,39] [] 0 0 (by decide)) u104 104),Z3181,Z3181⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [11,25,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1541 u32 32),(zp false [3,54] [40] 1 0 (by decide)),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨bk113.1.1.2.1.1,(zp false [5,18,51] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3418,(zp false [29,51,57] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 18 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84) u87 87),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1617,(zp false [6,9] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u104 104),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z182,(zb 38 4 (by decide)),Z182,Z182⟩,⟨Z1103,(R (R (R (zp true [14,22,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z1103,Z1103⟩,⟨bk109.1.1.2.1.2,(zp false [18,51] [46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2810,(zp false [9,24,63] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R Z350 u87 87),(zb 62 5 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1227 u32 32),(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [33,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u124 Z2988 124),(zp false [18,20,29] [] 0 0 (by decide)),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1382 u28 28),(R (R (zp true [31,37,41] [] 0 0 (by decide)) u32 32) u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3246,(R (zp false [23,29,39] [] 0 0 (by decide)) u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 23 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z931 u84 84),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1756,(zp false [6,54] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,51,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 47 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1126,(zp true [14,38,61] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨(R Z1991 u104 104),(zp false [20,54] [40] 1 0 (by decide)),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u54 Z2842 54),(zp false [17,18,30] [] 0 0 (by decide)),(R u54 Z2842 54),(R u54 Z2842 54)⟩⟩,⟨⟨Z366,(R (R (zp true [14,31] [16] 1 0 (by decide)) u32 32) u96 96),Z366,Z366⟩,⟨Z1279,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Z1279,Z1279⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,5,29] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨(R u124 Z3301 124),(zp false [23,51,54] [] 0 0 (by decide)),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨Z87,(zb 26 2 (by decide)),Z87,Z87⟩,⟨Z990,(R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u93 93) u112 112),Z990,Z990⟩,⟨bk107.1.1.2.2.1.1,(zp false [9,51] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2666,(zp false [6,29,63] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨Z277,(zb 53 2 (by decide)),Z277,Z277⟩,⟨Z1153,(R (R (R (zp true [19,31,41] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1153,Z1153⟩,⟨Z2041,(zp false [24,29] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨Z2875,(R (zp false [17,23,39] [] 0 0 (by decide)) u104 104),Z2875,Z2875⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R (zp true [26,31] [32] 0 1 (by decide)) u32 32) u96 96),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1317,(zp true [25,37,41] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk45.2.2.2.1.1,(zp false [18,51,54] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z676,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z676,Z676⟩,⟨Z1519,(zp false [3,18] [46] 0 1 (by decide)),Z1519,Z1519⟩,⟨bk49.1.1.2.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨Z3359,(R (zp false [24,39,63] [] 0 0 (by decide)) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z149,(zb 33 1 (by decide)),Z149,Z149⟩,⟨Z1064,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),Z1064,Z1064⟩,⟨Z1867,(zp false [17,51] [46] 0 1 (by decide)),Z1867,Z1867⟩,⟨(R u54 Z2745 54),(zp false [9,18,63] [] 0 0 (by decide)),(R u54 Z2745 54),(R u54 Z2745 54)⟩⟩,⟨⟨Z310,(zb 57 3 (by decide)),Z310,Z310⟩,⟨Z1170,(R (R (R (zp true [21,28,31] [] 0 0 (by decide)) u32 32) u93 93) u96 96),Z1170,Z1170⟩,⟨Z2060,(zp false [29,57] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨Z2956,(zp false [17,30,33] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨Z475,(R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u96 96),Z475,Z475⟩,⟨Z1342,(R (R (R (zp true [28,31,38] [] 0 0 (by decide)) u32 32) u93 93) u96 96),Z1342,Z1342⟩,⟨bk45.1.2.2.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3203,(R (zp false [20,30,39] [] 0 0 (by decide)) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u16 Z778 16),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),(zp false [5,17] [40] 1 0 (by decide)),(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,20,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3439,(R (zp false [30,33,39] [] 0 0 (by decide)) u104 104),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 19 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z897,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),Z897,Z897⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(zp false [6,20] [40] 1 0 (by decide)),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R Z2574 u118 118),(zp false [5,29,63] [] 0 0 (by decide)),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R Z191 u84 84),(zb 41 0 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1107,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1107,Z1107⟩,⟨Z1943,(zp false [18,57] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨Z2819,(zp false [9,29,57] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z354,(R (R (zp true [7,31] [32] 0 1 (by decide)) u32 32) u96 96),Z354,Z354⟩,⟨(R (R Z1250 u84 84) u87 87),(R (R (R (zp true [22,31,37] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2177,(R (zp false [39,63] [40] 1 0 (by decide)) u104 104),Z2177,Z2177⟩,⟨Z2997,(zp false [18,23,24] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u84 84) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 Z1388 92),(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2328 109),(zp false [3,29,57] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3260,(zp false [23,29,63] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 23 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z941,(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z941,Z941⟩,⟨Z1771,(zp false [6,63] [46] 0 1 (by decide)),Z1771,Z1771⟩,⟨Z2635,(zp false [6,17,29] [] 0 0 (by decide)),Z2635,Z2635⟩⟩,⟨⟨Z247,(m.conC 10 (by decide)),Z247,Z247⟩,⟨Z1135,(R (R (zp true [19,22,37] [] 0 0 (by decide)) u84 84) u87 87),Z1135,Z1135⟩,⟨(R (R Z1995 u104 104) u118 118),(zp false [20,63] [46] 0 1 (by decide)),(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,⟨Z2846,(zp false [17,18,63] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u16 Z370 16),(R (R (R (zp true [19,31] [32] 0 1 (by decide)) u32 32) u84 84) u96 96),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1296,(R (zp true [22,61,62] [] 0 0 (by decide)) u87 87),Z1296,Z1296⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,6,20] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u124 Z3089 124),(zp false [18,29,57] [] 0 0 (by decide)),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u92 Z599 92),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1468,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1468,Z1468⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [5,6,17] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3319,(zp false [24,29,30] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 28 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z996,(R (R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z996,Z996⟩,⟨Z1833,(zp false [17,18] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨Z2681,(zp false [9,17,29] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z289,(zb 54 0 (by decide)),Z289,Z289⟩,⟨Z1157,(R (R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1157,Z1157⟩,⟨(R Z2047 u104 104),(R (zp false [24,39] [40] 1 0 (by decide)) u104 104),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R (R Z2889 u104 104) u118 118),(zp false [17,24,30] [] 0 0 (by decide)),(R (R Z2889 u104 104) u118 118),(R (R Z2889 u104 104) u118 118)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [31,35] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1327,(R (R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u93 93) u96 96),Z1327,Z1327⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [3,17,39] [] 0 0 (by decide)) u104 104),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk109.2.2.2.1.2.1,(zp false [20,23,29] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z688,(R (R (R (zp true [11,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z688,Z688⟩,⟨Z1527,(zp false [3,29] [40] 1 0 (by decide)),Z1527,Z1527⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,17,39] [] 0 0 (by decide)) u104 104),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3376,(R (zp false [29,33,39] [] 0 0 (by decide)) u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z161,(zb 33 5 (by decide)),Z161,Z161⟩,⟨(R (R Z1090 u87 87) u93 93),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1883,(zp false [18,20] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨(R u54 Z2754 54),(zp false [9,23,24] [] 0 0 (by decide)),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z321,(m.conC 0 (by decide)),Z321,Z321⟩,⟨Z1204,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1204,Z1204⟩,⟨Z2064,(zp false [30,33] [46] 0 1 (by decide)),Z2064,Z2064⟩,⟨(R Z2970 u60 60),(R (zp false [17,33,39] [] 0 0 (by decide)) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z483,(zp true [55,61] [32] 0 0 (by decide)),Z483,Z483⟩,⟨(R u92 Z1346 92),(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u93 93) u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 Z2312 45),(zp false [3,20,51] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3208 u118 118),(R (zp false [20,39,54] [] 0 0 (by decide)) u104 104),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1571 u78 78) u96 96),(zp false [5,24] [40] 1 0 (by decide)),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u54 bk49.1.2.1.2.2.2 54),(zp false [5,20,63] [] 0 0 (by decide)),(R u54 bk49.1.2.1.2.2.2 54),(R u54 bk49.1.2.1.2.2.2 54)⟩,⟨Z3456,(zp false [30,51,63] [] 0 0 (by decide)),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 14 5 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u104 104),bk1.1.1.2.1.2.2⟩,⟨Z830,(zp true [11,35,55] [] 0 0 (by decide)),Z830,Z830⟩,⟨Z1586,(zp false [5,33] [40] 1 0 (by decide)),Z1586,Z1586⟩,⟨(R u54 bk49.1.2.2.1.2.2 54),(zp false [5,23,54] [] 0 0 (by decide)),(R u54 bk49.1.2.2.1.2.2 54),(R u54 bk49.1.2.2.1.2.2 54)⟩⟩,⟨⟨Z166,(zb 36 4 (by decide)),Z166,Z166⟩,⟨Z1096,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1096,Z1096⟩,⟨(R Z1888 u104 104),(zp false [18,29] [40] 1 0 (by decide)),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2787,(zp false [9,23,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z333,(zb 61 5 (by decide)),Z333,Z333⟩,⟨Z1213,(zp true [21,35,37] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2069,(zp false [30,54] [46] 0 1 (by decide)),Z2069,Z2069⟩,⟨(R u124 Z2976 124),(zp false [17,51,54] [] 0 0 (by decide)),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z495,(zp true [7,11,62] [] 0 0 (by decide)),Z495,Z495⟩,⟨Z1351,(R (R (zp true [31,35,38] [] 0 0 (by decide)) u32 32) u96 96),Z1351,Z1351⟩,⟨bk109.1.2.2.1.2,(zp false [3,23,51] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3232,(zp false [23,24,33] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 20 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z907,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [6,29] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,33,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 44 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1112,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1112,Z1112⟩,⟨Z1956,(zp false [20,29] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨(R Z2835 u87 87),(R (zp false [9,39,63] [] 0 0 (by decide)) u104 104),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z359,(R (R (zp true [13,19] [16] 1 0 (by decide)) u78 78) u84 84),Z359,Z359⟩,⟨Z1260,(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u87 87) u96 96),Z1260,Z1260⟩,⟨Z2202,(zp false [54,63] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [18,23,63] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u92 Z1394 92),(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk45.2.1.2.2.2.2,(zp false [3,30,54] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3266,(R (zp false [23,33,39] [] 0 0 (by decide)) u104 104),Z3266,Z3266⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 24 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z960,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1780,(zp false [9,24] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨Z2651,(zp false [6,20,29] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z268,(zb 48 5 (by decide)),Z268,Z268⟩,⟨(R Z1145 u118 118),(R (R (R (zp true [19,26,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2017,(R (zp false [23,39] [40] 1 0 (by decide)) u104 104),Z2017,Z2017⟩,⟨(R u54 Z2854 54),(zp false [17,20,51] [] 0 0 (by decide)),(R u54 Z2854 54),(R u54 Z2854 54)⟩⟩,⟨⟨Z382,(R (R (R (zp true [22,31] [32] 0 0 (by decide)) u32 32) u87 87) u96 96),Z382,Z382⟩,⟨(R Z1306 u93 93),(R (R (zp true [25,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u124 Z3095 124),(zp false [18,30,57] [] 0 0 (by decide)),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z618,(zp true [7,37,55] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1475,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),Z1475,Z1475⟩,⟨(R u16 Z2455 16),(zp false [5,9,17] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3326,(zp false [24,29,63] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 29 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1008,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨Z1856,(zp false [17,29] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.2.1.1,(zp false [9,17,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 55 0 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1162,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1162,Z1162⟩,⟨Z2053,(zp false [29,30] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨bk49.2.2.2.1.1,(zp false [17,29,30] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z455,(R (R (zp true [31,41] [32] 0 1 (by decide)) u32 32) u96 96),Z455,Z455⟩,⟨(R Z1333 u28 28),(R (R (zp true [26,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,18,24] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u54 Z3169 54),(zp false [20,24,63] [] 0 0 (by decide)),(R u54 Z3169 54),(R u54 Z3169 54)⟩⟩,⟨⟨Z764,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u32 32) u96 96),Z764,Z764⟩,⟨Z1538,(R (zp false [3,39] [46] 0 1 (by decide)) u104 104),Z1538,Z1538⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3412,(R (zp false [29,39,54] [] 0 0 (by decide)) u104 104),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 17 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1590,(zp false [5,57] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,24,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z176,(zb 38 1 (by decide)),Z176,Z176⟩,⟨Z1100,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u32 32) u96 96),Z1100,Z1100⟩,⟨Z1913,(zp false [18,33] [40] 1 0 (by decide)),Z1913,Z1913⟩,⟨Z2797,(zp false [9,24,29] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R Z347 u87 87),(zb 62 2 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1222 u32 32),(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [33,39] [40] 1 0 (by decide)) u104 104),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u124 Z2985 124),(zp false [17,57,63] [] 0 0 (by decide)),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z505,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z505,Z505⟩,⟨Z1360,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u32 32) u96 96),Z1360,Z1360⟩,⟨bk109.2.1.1.1.2,(zp false [3,24,51] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3237,(zp false [23,24,63] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 22 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z928,(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),Z928,Z928⟩,⟨Z1742,(R (zp false [6,39] [46] 0 1 (by decide)) u104 104),Z1742,Z1742⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [5,39,63] [] 0 0 (by decide)) u104 104),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 44 5 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1122,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u32 32) u96 96),Z1122,Z1122⟩,⟨Z1976,(zp false [20,33] [40] 1 0 (by decide)),Z1976,Z1976⟩,⟨(R Z2839 u87 87),(zp false [17,18,23] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z363,(R (R (R (zp true [13,31] [32] 0 0 (by decide)) u32 32) u78 78) u96 96),Z363,Z363⟩,⟨Z1275,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u87 87) u112 112),Z1275,Z1275⟩,⟨Z2206,(zp false [3,5,6] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨bk107.2.2.1.2.2.2,(zp false [18,24,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1412,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u96 96),Z1412,Z1412⟩,⟨bk45.2.1.2.1.1,(R (zp false [3,39,54] [] 0 0 (by decide)) u104 104),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨(R u124 Z3291 124),(R (zp false [23,39,54] [] 0 0 (by decide)) u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 25 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R (R Z985 u84 84) u87 87),(R (R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78) u93 93) u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨bk43.1.1.2.1.2.2,(zp false [9,30] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2660,(R (zp false [6,29,39] [] 0 0 (by decide)) u104 104),Z2660,Z2660⟩⟩,⟨⟨Z272,(zb 51 5 (by decide)),Z272,Z272⟩,⟨Z1150,(R (R (R (zp true [19,31,35] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1150,Z1150⟩,⟨Z2022,(zp false [23,57] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨Z2865,(zp false [17,23,29] [] 0 0 (by decide)),Z2865,Z2865⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (zp true [25,31] [32] 0 1 (by decide)) u32 32) u96 96),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1314,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u32 32) u96 96),Z1314,Z1314⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u124 Z3099 124),(R (zp false [18,39,54] [] 0 0 (by decide)) u104 104),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1488,(zp false [3,17] [40] 1 0 (by decide)),Z1488,Z1488⟩,⟨bk49.1.1.1.2.2.1,(zp false [5,9,51] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3352,(zp false [24,30,57] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1056,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1056,Z1056⟩,⟨Z1861,(zp false [17,33] [40] 1 0 (by decide)),Z1861,Z1861⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,18,30] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z303,(zb 55 4 (by decide)),Z303,Z303⟩,⟨Z1166,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z1166,Z1166⟩,⟨Z2057,(zp false [29,51] [40] 1 0 (by decide)),Z2057,Z2057⟩,⟨Z2942,(zp false [17,29,54] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z471,(R (R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u96 96) u112 112),Z471,Z471⟩,⟨(R u92 Z1337 92),(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [3,18,54] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨Z3191,(zp false [20,29,51] [] 0 0 (by decide)),Z3191,Z3191⟩⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [11,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1544,(zp false [3,57] [40] 1 0 (by decide)),Z1544,Z1544⟩,⟨bk113.1.2.1.1.1,(zp false [5,18,54] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3433,(zp false [29,51,63] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 18 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(zp false [6,17] [40] 1 0 (by decide)),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨bk113.2.1.1.1.1,(zp false [5,29,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z185,(zb 39 1 (by decide)),Z185,Z185⟩,⟨(R u54 Z1104 54),(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨bk109.1.1.2.2.2.2,(zp false [18,54] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2815,(zp false [9,29,33] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨(R Z351 u87 87),(R (R (zp true [31] [16,32] 1 0 (by decide)) u32 32) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1243,(R (R (R (R (zp true [22,28,31] [] 0 0 (by decide)) u32 32) u87 87) u93 93) u96 96),Z1243,Z1243⟩,⟨Z2155,(zp false [33,63] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨Z2989,(zp false [18,20,30] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨Z509,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u32 32) u96 96),Z509,Z509⟩,⟨(R Z1383 u28 28),(R (R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u104 104),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3252,(zp false [23,29,51] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 23 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z932 u84 84),(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87) u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1768,(zp false [6,57] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,54,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 47 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1127,(R (R (R (zp true [19,21,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1127,Z1127⟩,⟨(R (R Z1992 u104 104) u118 118),(zp false [20,54] [46] 0 1 (by decide)),(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,⟨(R u54 Z2843 54),(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R u16 Z367 16),(R (R (zp true [14,31] [32] 0 1 (by decide)) u32 32) u96 96),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1283,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u87 87) u112 112),Z1283,Z1283⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,5,33] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u124 (R u92 Z3082 92) 124),(R (zp false [18,29,39] [] 0 0 (by decide)) u104 104),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R Z589 u28 28),(R (R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R (zp true [31,55,61] [] 0 0 (by decide)) u32 32) u96 96),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨bk109.2.1.2.1.2,(zp false [3,51,63] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨(R (R Z3314 u96 96) u112 112),(zp false [23,51,57] [] 0 0 (by decide)),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨Z88,(zb 26 3 (by decide)),Z88,Z88⟩,⟨Z992,(R (R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z992,Z992⟩,⟨bk107.1.1.2.2.2.2,(zp false [9,54] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u124 Z2668 124),(R (zp false [6,33,39] [] 0 0 (by decide)) u104 104),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z283,(zb 53 3 (by decide)),Z283,Z283⟩,⟨Z1154,(R (R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u84 84) u96 96) u112 112),Z1154,Z1154⟩,⟨(R Z2043 u104 104),(zp false [24,29] [46] 0 0 (by decide)),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2884,(zp false [17,23,51] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R (R (zp true [28,31] [16] 1 0 (by decide)) u32 32) u93 93) u96 96),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1324,(zp true [25,41,61] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,17,24] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [18,51,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z682 16),(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1524,(zp false [3,20] [40] 1 0 (by decide)),Z1524,Z1524⟩,⟨bk49.1.1.2.2.2.2,(zp false [5,17,23] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3372,(zp false [24,57,63] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z158,(zb 33 2 (by decide)),Z158,Z158⟩,⟨Z1065,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨Z1873,(zp false [17,54] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨(R u54 Z2748 54),(zp false [9,20,23] [] 0 0 (by decide)),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z316,(zb 57 4 (by decide)),Z316,Z316⟩,⟨Z1173,(R (R (zp true [21,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1173,Z1173⟩,⟨Z2061,(zp false [29,63] [40] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2963,(zp false [17,30,51] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨Z477,(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u96 96),Z477,Z477⟩,⟨Z1343,(R (R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u93 93) u96 96),Z1343,Z1343⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R Z3205 u118 118),(R (zp false [20,33,39] [] 0 0 (by decide)) u104 104),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u16 Z779 16),(R (R (zp true [11,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(zp false [5,17] [46] 0 1 (by decide)),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨bk113.1.2.1.1.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3451,(zp false [30,33,51] [] 0 0 (by decide)),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 19 4 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z898,(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84) u112 112),Z898,Z898⟩,⟨(R (R Z1623 u87 87) u96 96),(zp false [6,20] [46] 0 1 (by decide)),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨Z2575,(R (zp false [5,30,39] [] 0 0 (by decide)) u104 104),Z2575,Z2575⟩⟩,⟨⟨(R Z192 u84 84),(zb 41 1 (by decide)),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u54 Z1108 54),(R (R (zp true [14,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u54 Z1949 54),(zp false [18,63] [40] 1 0 (by decide)),(R u54 Z1949 54),(R u54 Z1949 54)⟩,⟨Z2821,(zp false [9,29,63] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [11,31] [16] 0 0 (by decide)) u32 32) u96 96),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96)⟩,⟨Z2178,(R (zp false [39,63] [46] 0 1 (by decide)) u104 104),Z2178,Z2178⟩,⟨bk43.2.2.2.2.2.2,(zp false [18,23,29] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 Z1389 92),(R (R (zp true [31,38,41] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2329,(zp false [3,29,63] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3261,(R (zp false [23,30,39] [] 0 0 (by decide)) u104 104),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 24 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z953,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z953,Z953⟩,⟨Z1772,(zp false [9,17] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨Z2638,(zp false [6,17,51] [] 0 0 (by decide)),Z2638,Z2638⟩⟩,⟨⟨Z261,(zb 47 5 (by decide)),Z261,Z261⟩,⟨Z1138,(R (R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87) u112 112),Z1138,Z1138⟩,⟨Z1996,(zp false [23,29] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2847,(zp false [17,20,23] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R u16 Z371 16),(R (R (zp true [19,47] [16] 1 0 (by decide)) u84 84) u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1301 u93 93),(R (R (zp true [25,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,6,23] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u124 (R u92 Z3091 92) 124),(zp false [18,29,63] [] 0 0 (by decide)),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u92 Z605 92),(zp true [7,35,37] [] 0 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1471,(zp true [37,38,55] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,6,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3321,(R (zp false [24,29,39] [] 0 0 (by decide)) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 28 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z999,(R (R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u96 96) u112 112),Z999,Z999⟩,⟨Z1837,(zp false [17,20] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨(R u54 bk49.2.2.1.1.2.2 54),(zp false [9,17,30] [] 0 0 (by decide)),(R u54 bk49.2.2.1.1.2.2 54),(R u54 bk49.2.2.1.1.2.2 54)⟩⟩,⟨⟨Z292,(zb 54 1 (by decide)),Z292,Z292⟩,⟨Z1158,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1158,Z1158⟩,⟨Z2048,(zp false [24,51] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨(R (R Z2890 u104 104) u118 118),(R (zp false [17,24,39] [] 0 0 (by decide)) u104 104),(R (R Z2890 u104 104) u118 118),(R (R Z2890 u104 104) u118 118)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [31,37] [16] 1 0 (by decide)) u32 32) u96 96),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1328 u28 28),(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk109.2.2.2.1.1,(zp false [20,23,30] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨Z696,(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),Z696,Z696⟩,⟨Z1528,(zp false [3,29] [46] 0 1 (by decide)),Z1528,Z1528⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3378,(zp false [29,33,51] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z162,(zb 35 0 (by decide)),Z162,Z162⟩,⟨(R Z1091 u87 87),(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1884 u104 104),(zp false [18,20] [46] 0 1 (by decide)),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u54 Z2756 54),(zp false [9,23,29] [] 0 0 (by decide)),(R u54 Z2756 54),(R u54 Z2756 54)⟩⟩,⟨⟨Z323,(m.conC 1 (by decide)),Z323,Z323⟩,⟨Z1205,(R (R (R (zp true [21,31,47] [] 0 0 (by decide)) u32 32) u96 96) u112 112),Z1205,Z1205⟩,⟨Z2065,(R (zp false [30,39] [40] 0 0 (by decide)) u104 104),Z2065,Z2065⟩,⟨Z2971,(zp false [17,33,51] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z484,(zp true [55,61] [32] 0 1 (by decide)),Z484,Z484⟩,⟨(R u92 Z1347 92),(R (R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u93 93) u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,20,54] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R Z3209 u118 118),(R (zp false [20,39,63] [] 0 0 (by decide)) u104 104),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u16 Z788 16),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1572,(zp false [5,29] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.2.2.1.1,(zp false [5,23,24] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3458,(zp false [30,57,63] [] 0 0 (by decide)),Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
