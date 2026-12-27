import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s39320 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727329169461) (lf 9002893904764476096550) (lf 57349)) (node (lf 10478164980977407000588) (lf 286748) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717040857240) (lf 138549069316126) (lf 101717040857240) (lf 101717040857240)) (node (lf 134704470204565) (lf 1071972720797663268) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 9740205143287027277830) (lf 140204310388927) (lf 9003083079038570184784) (lf 9740205143287027277830)) (node (lf 12416491657) (lf 83572547584016) (lf 12416491657) (lf 12416491657)) (node (lf 69823216672799) (lf 12214337590) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056403) (lf 114356457726032) (lf 2056403) (lf 2056403))) (node (node (lf 87420906365067) (lf 3211559) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449436199) (lf 100065759117336) (lf 7449436199) (lf 7449436199)) (node (lf 114912455598217) (lf 7600977402648716738632) (lf 114912455598217) (lf 114912455598217)) (node (lf 8929278100447367282850) (lf 6789041407241773760524) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 46732801122309) (lf 3473749) (lf 46732801122309) (lf 46732801122309)) (node (lf 7852171301) (lf 116553870213148) (lf 7852171301) (lf 7852171301)) (node (lf 8781650092566125265038) (lf 950352989259120652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623630630956) (lf 8560027921910960783380) (lf 110016824881924623630630956) (lf 110016824881924623630630956)))) (node (node (node (lf 1204363) (lf 1135041811574325428) (lf 1098971775352274986) (lf 1204363)) (node (lf 15100797073) (lf 107214463828020) (lf 15100797073) (lf 15100797073)) (node (lf 1126004372998078634) (lf 7600959372857044434988) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 103367511432038938879508502) (lf 950357389318963242) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 13490135177) (lf 3260675) (lf 13490135177) (lf 13490135177)) (node (lf 129205167038635) (lf 7379472327789397770256) (lf 129205167038635) (lf 129205167038635)) (node (lf 1441187619047669808) (lf 954865381221597242) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369885) (lf 6493884492663606050824) (lf 8389369885) (lf 8389369885))) (node (node (lf 44531361898509) (lf 3244337) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288702993) (lf 116558433779736) (lf 3288702993) (lf 3288702993)) (node (lf 13758980235) (lf 9298239989218691383372) (lf 13758980235) (lf 13758980235)) (node (lf 16443547813) (lf 765688909715030028) (lf 16443547813) (lf 16443547813))) (node (node (lf 954862087250813060) (lf 3162467) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098977826827436180) (lf 1135019264605519900) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 62128917192781) (lf 950340894765252622) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 7010591491709087449108) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 4630814725) (lf 8523833403) (lf 8781587024572645507120) (lf 4630814725)) (node (lf 10773348927599370608674) (lf 113260637044800) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362510365) (lf 100067638165556) (lf 4362510365) (lf 4362510365)) (node (lf 1777753) (lf 950367285326413872) (lf 1777753) (lf 1777753))) (node (node (lf 1155085) (lf 3375377) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 1134986279256588304) (lf 59926403964941) (lf 59926403964941)) (node (lf 125908377247941) (lf 131953878499386) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 7010510420318724866056) (lf 1843297) (lf 1843297))) (node (node (lf 114908697059469) (lf 3244349) (lf 114908697059469) (lf 114908697059469)) (node (lf 92484965266054652776169490) (lf 810742494416699420) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100344827885064449117683724) (lf 139652204838996) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15503777959) (lf 882782500026875916) (lf 15503777959) (lf 15503777959))) (node (node (lf 6715326495144419672198) (lf 3342701) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 17046683676) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573265) (lf 1044957718626762766) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856913457) (lf 792723701618835492) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 9597689991) (lf 16980599029) (lf 7674728344649111994430) (lf 9597689991)) (node (lf 15503515783) (lf 13825761358) (lf 15503515783) (lf 15503515783)) (node (lf 35738356244511) (lf 112162266251316) (lf 35738356244511) (lf 35738356244511)) (node (lf 761883) (lf 1044951124375568440) (lf 761883) (lf 761883))) (node (node (lf 112711552835717) (lf 3440925) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 9298239956233342550032) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8486430125394151096454) (lf 1144026463994478656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942147) (lf 9002812823478508863496) (lf 942147) (lf 942147))) (node (node (lf 3422773267) (lf 3408201) (lf 3422773267) (lf 3422773267)) (node (lf 8929061900174174208146) (lf 1135006070465789980) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 100948774286038799349235726) (lf 950360685572194312) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925227) (lf 7674611224670521081870) (lf 1925227) (lf 1925227))) (node (node (lf 14563877001) (lf 3375485) (lf 14563877001) (lf 14563877001)) (node (lf 9076653869361651826838) (lf 927828389891932190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8855446076609772716176) (lf 1044951121959649300) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175145169) (lf 9002866882067200196644) (lf 16175145169) (lf 16175145169))))) (node (node (node (node (lf 155655) (lf 139104664576213) (lf 792727000153718826) (lf 155655)) (node (lf 10551960982613777399822) (lf 139648916504604) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8254906427) (lf 98967589650476) (lf 8254906427) (lf 8254906427)) (node (lf 9002984002601856041108) (lf 950356289538883622) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 10268778631) (lf 17114734817) (lf 10268778631) (lf 10268778631)) (node (lf 15637881009) (lf 900799095143366672) (lf 15637881009) (lf 15637881009)) (node (lf 140200551866527) (lf 9298059833138968330294) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056347) (lf 1071979320820219984) (lf 2056347) (lf 2056347))) (node (node (lf 113810124972175) (lf 3326247) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228177935) (lf 102264782405656) (lf 4228177935) (lf 4228177935)) (node (lf 8560262142083443769540) (lf 8855365006862502707272) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258181) (lf 9002677717688710758412) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516071190675) (lf 3539287) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740181) (lf 138546787123228) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750412365) (lf 950360685840629772) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623227781164) (lf 8560036929110215540756) (lf 110016824881924623227781164) (lf 110016824881924623227781164)))) (node (node (node (lf 1597587) (lf 8523800631) (lf 7674647272159237783600) (lf 1597587)) (node (lf 15033680016) (lf 12080144436) (lf 15033680016) (lf 15033680016)) (node (lf 9224227823600260169882) (lf 8855355984270085161004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023641) (lf 950367284923760682) (lf 2023641) (lf 2023641))) (node (node (lf 2885787659) (lf 3350935) (lf 2885787659) (lf 2885787659)) (node (lf 1053944578930204834) (lf 6715425569931664982032) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1630403) (lf 1144016568389730362) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 6493893499862860808200) (lf 14832804045) (lf 14832804045))) (node (node (lf 26939175837705) (lf 3277107) (lf 26939175837705) (lf 26939175837705)) (node (lf 7583703057) (lf 139648178307096) (lf 7583703057) (lf 7583703057)) (node (lf 8634004080183119200394) (lf 8855392031758801862734) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449944167) (lf 7231916387398939181068) (lf 7449944167) (lf 7449944167))) (node (node (lf 2080563219) (lf 3309923) (lf 2080563219) (lf 2080563219)) (node (lf 31339772796967) (lf 1135020364117164060) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750363153) (lf 1004393985898496014) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452495) (lf 8781505944386189901844) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 13221568645) (lf 16980598971) (lf 7674701316454277955634) (lf 13221568645)) (node (lf 12148121765) (lf 524323) (lf 12148121765) (lf 12148121765)) (node (lf 8389140509) (lf 9297996781644673400884) (lf 8389140509) (lf 8389140509)) (node (lf 6510288969) (lf 122607358541872) (lf 6510288969) (lf 6510288969))) (node (node (lf 42334217707533) (lf 3490065) (lf 42334217707533) (lf 42334217707533)) (node (lf 7315267629) (lf 8855337954478412857360) (lf 7315267629) (lf 7315267629)) (node (lf 7822338331541218279556) (lf 927851479636181056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457315920) (lf 6494019600652427411464) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 14026940559) (lf 3375425) (lf 14026940559) (lf 14026940559)) (node (lf 102816619602099) (lf 900814488306286620) (lf 102816619602099) (lf 102816619602099)) (node (lf 112713566560397) (lf 139653010145376) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960349040712) (lf 9003056020057410568204) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10330573011789929414664) (lf 3457393) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802505339063) (lf 94568603549726) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912724066449) (lf 1071979316391034894) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129722499121) (lf 7674647265562168016932) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 10134610055) (lf 14093884496544902529118) (lf 8781587032269226901566) (lf 10134610055)) (node (lf 12416508069) (lf 14227767363) (lf 12416508069) (lf 12416508069)) (node (lf 69823350956087) (lf 9298113875234985246772) (lf 69823350956087) (lf 69823350956087)) (node (lf 614427) (lf 1098994319904112696) (lf 614427) (lf 614427))) (node (node (lf 918828891648401546) (lf 3408159) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288686631) (lf 810731499300290584) (lf 3288686631) (lf 3288686631)) (node (lf 57729796874309) (lf 1135020364117164096) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 7231979435594699227144) (lf 1990885) (lf 1990885))) (node (node (lf 12013756563) (lf 3457357) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579237) (lf 918834384642424860) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405666967755) (lf 936823495659749384) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449960491) (lf 7010591488410552565774) (lf 7449960491) (lf 7449960491))) (node (node (lf 1946378259) (lf 3383707) (lf 1946378259) (lf 1946378259)) (node (lf 31339772813337) (lf 1134993975837982750) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990867) (lf 1098994317488193556) (lf 1990867) (lf 1990867)) (node (lf 1990771) (lf 8781587017975575740452) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1138821) (lf 139104664461493) (lf 8560145027595900534826) (lf 1138821)) (node (lf 10671546511) (lf 13087522846) (lf 10671546511) (lf 10671546511)) (node (lf 105015911276715) (lf 100067101294636) (lf 105015911276715) (lf 105015911276715)) (node (lf 729111) (lf 1004417077253636134) (lf 729111) (lf 729111))) (node (node (lf 9731907717) (lf 17047716064) (lf 9731907717) (lf 9731907717)) (node (lf 1044936280432230564) (lf 1080943082922541072) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1144019321196298398) (lf 116560447045686) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6510321741) (lf 1071984268823871592) (lf 6510321741) (lf 6510321741))) (node (node (lf 7600770206283894702214) (lf 3309867) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11142112670088564097038) (lf 954846689523925016) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 8560262142083443769480) (lf 9298239987019668127816) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693605) (lf 7674584201973245181964) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108257235077) (lf 3318163) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573461) (lf 13422362652) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843434569) (lf 1004410478438940684) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523751535) (lf 6789194534027151147028) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 1409359877) (lf 17114783927) (lf 7231979457584931782704) (lf 1409359877)) (node (lf 352291) (lf 12215148598) (lf 352291) (lf 352291)) (node (lf 8389140539) (lf 113261241024556) (lf 8389140539) (lf 8389140539)) (node (lf 1728663) (lf 1071972721200316458) (lf 1728663) (lf 1728663))) (node (node (lf 11476770955) (lf 3178761) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 837748699823554576) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 7600977394952135344186) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794719) (lf 7674512142180183867400) (lf 794719) (lf 794719))) (node (node (lf 10035244958226898321416) (lf 3424567) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11216124835161333661712) (lf 900806791724777500) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 59928551710733) (lf 131955220676686) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040927463) (lf 9002803818478277361676) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671562903) (lf 3260777) (lf 10671562903) (lf 10671562903)) (node (lf 34638307680295) (lf 1135023662652096540) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858317001) (lf 950357387439915022) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144046262788374734) (lf 6567788577942053109796) (lf 1144046262788374734) (lf 1144046262788374734)))) (node (node (node (lf 11074183301) (lf 16846315707) (lf 7674701319752812838968) (lf 11074183301)) (node (lf 15369412773) (lf 139648916504640) (lf 15369412773) (lf 15369412773)) (node (lf 8388976669) (lf 954862082686713908) (lf 8388976669) (lf 8388976669)) (node (lf 14564368585) (lf 950367285460631602) (lf 14564368585) (lf 14564368585))) (node (node (lf 81000834017453136196747268) (lf 3277077) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926403915789) (lf 112159850332176) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 1135017065582231616) (lf 1630279) (lf 1630279)) (node (lf 1843417) (lf 8781415865796572561416) (lf 1843417) (lf 1843417))) (node (node (lf 11879456909) (lf 3522881) (lf 11879456909) (lf 11879456909)) (node (lf 133603213615283) (lf 1080958476085461020) (lf 133603213615283) (lf 133603213615283)) (node (lf 990906280989769924) (lf 950336496316022792) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132506789404873) (lf 7674512145478718750734) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10268893333) (lf 3178869) (lf 10268893333) (lf 10268893333)) (node (lf 100617327796375) (lf 819741997895434270) (lf 100617327796375) (lf 100617327796375)) (node (lf 132506252353737) (lf 950352989795991572) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488242360368) (lf 7674674287159932289060) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 13356032135) (lf 115457101795695841518534718) (lf 1071961172301676606) (lf 13356032135)) (node (lf 11879637129) (lf 16107462768) (lf 11879637129) (lf 11879637129)) (node (lf 4228341815) (lf 139650057355316) (lf 4228341815) (lf 4228341815)) (node (lf 1810643) (lf 122608298065982) (lf 1810643) (lf 1810643))) (node (node (lf 1140973579) (lf 3522847) (lf 1140973579) (lf 1140973579)) (node (lf 4228259879) (lf 10200776728) (lf 4228259879) (lf 4228259879)) (node (lf 57729796874249) (lf 1135023662652096576) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990887) (lf 9002866866674037407752) (lf 1990887) (lf 1990887))) (node (node (lf 46731190509587) (lf 3408207) (lf 46731190509587) (lf 46731190509587)) (node (lf 7852171315) (lf 927843783054671900) (lf 7852171315) (lf 7852171315)) (node (lf 131405666967695) (lf 1071972718918615048) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250155) (lf 855762001774231566) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671579283) (lf 3506559) (lf 10671579283) (lf 10671579283)) (node (lf 1405158271937331252) (lf 112160789856286) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 102762974726248130400632900) (lf 950356289404665892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 7674638259462424887334) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1138823) (lf 1135041812513980596) (lf 936842188229836842) (lf 1138823)) (node (lf 105014031999119) (lf 11543085091) (lf 105014031999119) (lf 105014031999119)) (node (lf 138001528610987) (lf 918828887084367916) (lf 138001528610987) (lf 138001528610987)) (node (lf 778263) (lf 1071972720931880998) (lf 778263) (lf 778263))) (node (node (lf 13490004101) (lf 3187075) (lf 13490004101) (lf 13490004101)) (node (lf 1044936280432214152) (lf 711647910256951312) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 4362592313) (lf 139650191573046) (lf 4362592313) (lf 4362592313)) (node (lf 8389369941) (lf 134154579509356) (lf 8389369941) (lf 8389369941))) (node (node (lf 927828394254614662) (lf 3506479) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11142328850567661928462) (lf 7822320290746845429784) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 7181279307) (lf 116561923440716) (lf 7181279307) (lf 7181279307)) (node (lf 16443580645) (lf 9002758782482003574796) (lf 16443580645) (lf 16443580645))) (node (node (lf 954846693886673028) (lf 3473761) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322458773) (lf 954875276826345500) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843434513) (lf 116007872856076) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735119) (lf 6789203541226405904404) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 2483134469) (lf 8523849851) (lf 7674728336952530599984) (lf 2483134469)) (node (lf 1400995) (lf 12482723875) (lf 1400995) (lf 1400995)) (node (lf 3959791645) (lf 138550008840236) (lf 3959791645) (lf 3959791645)) (node (lf 2023623) (lf 950360688256548912) (lf 2023623) (lf 2023623))) (node (node (lf 13624270987) (lf 3178765) (lf 13624270987) (lf 13624270987)) (node (lf 3020251173) (lf 927820693310537744) (lf 3020251173) (lf 3020251173)) (node (lf 125907840344261) (lf 113262180548666) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843423) (lf 7674584199774221926408) (lf 1843423) (lf 1843423))) (node (node (lf 10035389090457605734408) (lf 3211577) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16174686353) (lf 1080950779503951900) (lf 16174686353) (lf 16174686353)) (node (lf 59928551661581) (lf 131955623329876) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 8781478918390379118604) (lf 16577847527) (lf 16577847527))) (node (node (lf 12282159251) (lf 3195245) (lf 12282159251) (lf 12282159251)) (node (lf 93696104703966975552176150) (lf 16107044892) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085573321) (lf 1004407180038225934) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 7674611236765148987428) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1105927) (lf 8389615733) (lf 1044936275868319800) (lf 1105927)) (node (lf 1368103) (lf 927853686511222860) (lf 1368103) (lf 1368103)) (node (lf 11658900736126092673052) (lf 1135006070465888308) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 14564270233) (lf 1098994319501459506) (lf 14564270233) (lf 14564270233))) (node (node (lf 112711552835723) (lf 3473689) (lf 112711552835723) (lf 112711552835723)) (node (lf 95119232770189) (lf 116557896908816) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512007) (lf 1008918473160097856) (lf 13490512007) (lf 13490512007)) (node (lf 942181) (lf 7674638242969750470664) (lf 942181) (lf 942181))) (node (node (lf 14027202705) (lf 3227973) (lf 14027202705) (lf 14027202705)) (node (lf 133603213598867) (lf 98960341893148) (lf 133603213598867) (lf 133603213598867)) (node (lf 990904631520952460) (lf 1004393985495842824) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175145189) (lf 7674584203072756809742) (lf 16175145189) (lf 16175145189))) (node (node (lf 10268876937) (lf 3252619) (lf 10268876937) (lf 10268876937)) (node (lf 7010591510958326464662) (lf 102265185058846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8265082710607389065360) (lf 950363984912433172) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192074417) (lf 7674701308757696561188) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 40133852274697) (lf 17114783983) (lf 1044949470007853136) (lf 40133852274697)) (node (lf 15637733513) (lf 16912449603) (lf 15637733513) (lf 15637733513)) (node (lf 8523341883) (lf 9371783759039157452854) (lf 8523341883) (lf 8523341883)) (node (lf 1827019) (lf 116011630952516) (lf 1827019) (lf 1827019))) (node (node (lf 5301739535) (lf 3260709) (lf 5301739535) (lf 5301739535)) (node (lf 7449600049) (lf 810731500105793560) (lf 7449600049) (lf 7449600049)) (node (lf 114912455614661) (lf 1144046255204073536) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925315) (lf 936823496532164616) (lf 1925315) (lf 1925315))) (node (node (lf 46730922074117) (lf 3211601) (lf 46730922074117) (lf 46730922074117)) (node (lf 7852204085) (lf 1144016568389681180) (lf 7852204085) (lf 7852204085)) (node (lf 131405532684431) (lf 950340894631034892) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930637) (lf 6567779561946705330196) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12550627467) (lf 13087473688) (lf 12550627467) (lf 12550627467)) (node (lf 12416639157) (lf 9298113863140357341214) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 950363985986175012) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 7674701309857208188966) (lf 9224480056519836713138) (lf 9224480056519836713138)))))) (node (node (node (node (node (lf 90117) (lf 13724936101522781798452) (lf 8781587019075087368230) (lf 90117)) (node (lf 1302559) (lf 1335324) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 139648580960286) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406084) (lf 1071979317867429924) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 9740205143287027277828) (lf 9408965512754617893054) (lf 1099009158747635820) (lf 9740205143287027277828)) (node (lf 15637880997) (lf 774698303697944592) (lf 15637880997) (lf 15637880997)) (node (lf 8523341855) (lf 1135007169977516086) (lf 8523341855) (lf 8523341855)) (node (lf 1728667) (lf 116012436258896) (lf 1728667) (lf 1728667))) (node (node (lf 113809185431691) (lf 3227943) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228210703) (lf 9297978751853001097240) (lf 4228210703) (lf 4228210703)) (node (lf 128107668906181) (lf 8855355999663247949896) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876069) (lf 7674485122781442850828) (lf 1876069) (lf 1876069))) (node (node (lf 83417800140907063963435012) (lf 3539285) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7852171285) (lf 123151745286172) (lf 7852171285) (lf 7852171285)) (node (lf 8781650092016033906830) (lf 950356287794053132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016382146554406048989228) (lf 9002749779680795328532) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 1335435) (lf 2023543) (lf 9003083058147849257002) (lf 1335435)) (node (lf 15100747921) (lf 918841538447507508) (lf 15100747921) (lf 15100747921)) (node (lf 1126004372998078618) (lf 8265042159511796252716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777875) (lf 950360687853895722) (lf 1777875) (lf 1777875))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204227498123) (lf 7600833256674315042832) (lf 129204227498123) (lf 129204227498123)) (node (lf 565315) (lf 1008908577555349562) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 6789032397843495747592) (lf 15101305045) (lf 15101305045))) (node (node (lf 26939175854089) (lf 3162419) (lf 26939175854089) (lf 26939175854089)) (node (lf 7583703085) (lf 123155503644696) (lf 7583703085) (lf 7583703085)) (node (lf 15772278987) (lf 138552156323916) (lf 15772278987) (lf 15772278987)) (node (lf 15369543845) (lf 9002776796880513089548) (lf 15369543845) (lf 15369543845))) (node (node (lf 1237015) (lf 3195235) (lf 1237015) (lf 1237015)) (node (lf 1098979476296204436) (lf 1144026463994478620) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53331750395921) (lf 950349690858405902) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192058063) (lf 9002839851673342902292) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 9463472261) (lf 17114833147) (lf 1098975073887158320) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 116553870213155) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8389140533) (lf 837768491032854580) (lf 8389140533) (lf 8389140533)) (node (lf 6510288981) (lf 950373882396278832) (lf 6510288981) (lf 6510288981))) (node (node (lf 15944059559941) (lf 3408145) (lf 15944059559941) (lf 15944059559941)) (node (lf 3288703013) (lf 1143993478645547024) (lf 3288703013) (lf 3288703013)) (node (lf 117111747289221) (lf 138550948364346) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 7674593206973476683784) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9731956873) (lf 3277117) (lf 9731956873) (lf 9731956873)) (node (lf 92487031319406406334308386) (lf 819749693805658140) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100344827939109294114947084) (lf 9372081013107238862932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266164902) (lf 936825695555420172) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1253401) (lf 3162479) (lf 1253401) (lf 1253401)) (node (lf 135802102669491) (lf 1144052852273938460) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178595473) (lf 116008007073806) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856716849) (lf 9002803831672416895012) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 10134560903) (lf 16980549853) (lf 8560172060188781084734) (lf 10134560903)) (node (lf 127005875298439) (lf 13826023502) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823350956091) (lf 7822347327737772490804) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007699) (lf 116010825646136) (lf 1007699) (lf 1007699))) (node (node (lf 774698310208405636) (lf 3490077) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96768634470540) (lf 138548129792016) (lf 96768634470540) (lf 96768634470540)) (node (lf 1646665) (lf 1008919572671742016) (lf 1646665) (lf 1646665)) (node (lf 106994141370981130044981282) (lf 7010591485112017682440) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10134659219) (lf 3424585) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 837769590141796380) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100949364644900102929465358) (lf 950363984107126792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976939) (lf 6789194530728616263694) (lf 7449976939) (lf 7449976939))) (node (node (lf 7969822186296669536392) (lf 3416479) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653868811560468630) (lf 954849988058808350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696403) (lf 116008409726996) (lf 696403) (lf 696403)) (node (lf 16175145137) (lf 7674728330355460833316) (lf 16175145137) (lf 16175145137))))) (node (node (node (node (lf 155659) (lf 139104664576181) (lf 9002803834970951778346) (lf 155659)) (node (lf 10551960982613777367054) (lf 10603487262) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 3959840811) (lf 9297969755648862617644) (lf 3959840811) (lf 3959840811)) (node (lf 9003002017000365523092) (lf 950357389050527782) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 110511187370119) (lf 16980517089) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637815433) (lf 918813493921284112) (lf 15637815433) (lf 15637815433)) (node (lf 140200551833759) (lf 112162400469046) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224371956932425629850) (lf 1098994321514725456) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 113810124955787) (lf 3162411) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449600039) (lf 900803493190172696) (lf 7449600039) (lf 7449600039)) (node (lf 7969930299079227113608) (lf 116561655005256) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258149) (lf 6272631652368769122316) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108257235091) (lf 3359067) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025331) (lf 139646432968732) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843434573) (lf 950363984375562252) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 6494019607249497178132) (lf 1957999) (lf 1957999)))) (node (node (node (lf 7158066364012550996100) (lf 17114783987) (lf 7010591507102250238000) (lf 7158066364012550996100)) (node (lf 15033630864) (lf 13087703092) (lf 15033630864) (lf 15033630864)) (node (lf 4362559541) (lf 112161729380396) (lf 4362559541) (lf 4362559541)) (node (lf 1777815) (lf 950373881993625642) (lf 1777815) (lf 1777815))) (node (node (lf 2885804043) (lf 3514795) (lf 2885804043) (lf 2885804043)) (node (lf 1053936882281627786) (lf 810727102059282448) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1663171) (lf 7527172404258653405242) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 6789041405042750504968) (lf 16980353237) (lf 16980353237))) (node (node (lf 44531361882121) (lf 3309875) (lf 44531361882121) (lf 44531361882121)) (node (lf 62126769446957) (lf 774706000279355420) (lf 62126769446957) (lf 62126769446957)) (node (lf 1679437) (lf 116562057658446) (lf 1679437) (lf 1679437)) (node (lf 7047274535) (lf 7674638245168773726220) (lf 7047274535) (lf 7047274535))) (node (node (lf 3691175955) (lf 3342691) (lf 3691175955) (lf 3691175955)) (node (lf 34638441930791) (lf 1144027563506122780) (lf 34638441930791) (lf 34638441930791)) (node (lf 62127843385361) (lf 950352989393338382) (lf 62127843385361) (lf 62127843385361)) (node (lf 9372026984762366017742) (lf 9002866873271107174420) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 10000375941) (lf 17114816755) (lf 7674728338052042227762) (lf 10000375941)) (node (lf 11611185285) (lf 1335360) (lf 11611185285) (lf 11611185285)) (node (lf 3557138461) (lf 900818886352961588) (lf 3557138461) (lf 3557138461)) (node (lf 6510288921) (lf 1071972721602969648) (lf 6510288921) (lf 6510288921))) (node (node (lf 42334217805837) (lf 3522833) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416781) (lf 9298059812248247402512) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412634141899923931268) (lf 954873077803057216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101305049) (lf 6789167505832317108232) (lf 15101305049) (lf 15101305049))) (node (node (lf 9731940489) (lf 3440961) (lf 9731940489) (lf 9731940489)) (node (lf 100617462112403) (lf 918828887084204060) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912724033677) (lf 138554572243056) (lf 114912724033677) (lf 114912724033677)) (node (lf 1621353597059760200) (lf 1098955282677858316) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10330573028832560988180) (lf 3482023) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015642841255) (lf 810734798640676894) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353741) (lf 1098994317085540366) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 801730900873592868) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 11208351879) (lf 14093884496544902398014) (lf 1044939574403203134) (lf 11208351879)) (node (lf 11208532105) (lf 14228676692) (lf 11208532105) (lf 11208532105)) (node (lf 4362592287) (lf 123157382692916) (lf 4362592287) (lf 4362592287)) (node (lf 1007643) (lf 950367286265937982) (lf 1007643) (lf 1007643))) (node (node (lf 918828891447050372) (lf 3440927) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228259883) (lf 819738698689249304) (lf 4228259883) (lf 4228259883)) (node (lf 44535120437257) (lf 1144027563506122816) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 7674701293364533772296) (lf 1876163) (lf 1876163))) (node (node (lf 7748434236364146507923) (lf 3490125) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 12214255644) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912858300559) (lf 1004417075240370184) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846282987) (lf 7674674275065304383502) (lf 16846282987) (lf 16846282987))) (node (node (lf 3959660571) (lf 3408255) (lf 3959660571) (lf 3959660571)) (node (lf 35737953558553) (lf 1144001175226941470) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728659) (lf 1004393987374891044) (lf 1728659) (lf 1728659)) (node (lf 7852679219) (lf 9002947946860493013028) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1204357) (lf 139104664330421) (lf 855777394937020458) (lf 1204357)) (node (lf 12819095703) (lf 107213926957100) (lf 12819095703) (lf 12819095703)) (node (lf 105015911276699) (lf 837764092986343468) (lf 105015911276699) (lf 105015911276699)) (node (lf 680007) (lf 1044957720237375526) (lf 680007) (lf 680007))) (node (node (lf 110510650499205) (lf 17047617760) (lf 110510650499205) (lf 110510650499205)) (node (lf 1044931881714614408) (lf 9663905808) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 139650796044446) (lf 123157516910646) (lf 139650796044446) (lf 139650796044446)) (node (lf 8389402717) (lf 1071984269629177960) (lf 8389402717) (lf 8389402717))) (node (node (lf 927820697673220230) (lf 3326251) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11142328850567661961254) (lf 1008889885857677336) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 8560262142083443753096) (lf 138551887888456) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564549) (lf 738667311950757900) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136316053) (lf 3375457) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 1135017065582231580) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535523123217) (lf 950373879980359692) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584211023) (lf 7674638249566820237332) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 2483101701) (lf 16577781943) (lf 7674701315354766327856) (lf 2483101701)) (node (lf 417827) (lf 12214362166) (lf 417827) (lf 417827)) (node (lf 3959857197) (lf 116559775957036) (lf 3959857197) (lf 3959857197)) (node (lf 1827015) (lf 1098994318964588586) (lf 1827015) (lf 1827015))) (node (node (lf 13624254603) (lf 3211529) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131685) (lf 102264245534736) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681115941660810297348) (lf 8855355991966666555450) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778319) (lf 9002677715489687502856) (lf 778319) (lf 778319))) (node (node (lf 10035389073414974177288) (lf 3506487) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11879686289) (lf 918821190502694940) (lf 11879686289) (lf 11879686289)) (node (lf 59928820162629) (lf 138552290541646) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 7674674273965792755724) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268893319) (lf 3309929) (lf 10268893319) (lf 10268893319)) (node (lf 93694038668630720082395158) (lf 1144030862041055260) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085573325) (lf 1004400582968360974) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144046262788341966) (lf 7674593222366639472676) (lf 1144046262788341966) (lf 1144046262788341966)))) (node (node (node (lf 13221666949) (lf 16846250171) (lf 7674728341350577111096) (lf 13221666949)) (node (lf 99517413499013) (lf 918844288233209928) (lf 99517413499013) (lf 99517413499013)) (node (lf 11658630516849915559964) (lf 1008905279020466228) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 14564368537) (lf 950373882530496562) (lf 14564368537) (lf 14564368537))) (node (node (lf 81000834017453136398098436) (lf 3375385) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7315234829) (lf 9298077826646756917264) (lf 7315234829) (lf 7315234829)) (node (lf 5302198343) (lf 1144024264971190336) (lf 5302198343) (lf 5302198343)) (node (lf 1843409) (lf 9002776794681489833992) (lf 1843409) (lf 1843409))) (node (node (lf 14026940557) (lf 3547567) (lf 14026940557) (lf 14026940557)) (node (lf 133602810945683) (lf 11543085084) (lf 133602810945683) (lf 133602810945683)) (node (lf 8117504253868195217548) (lf 1004379691844468744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145191) (lf 8559955861018387841038) (lf 16175145191) (lf 16175145191))) (node (node (lf 84122774184073) (lf 3195253) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968418983) (lf 100066161770526) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709085524113) (lf 950356288330924052) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577312604388730732592) (lf 828752498637864996) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 7305658333200028598407) (lf 17114816759) (lf 936856481880997956) (lf 7305658333200028598407)) (node (lf 15637815463) (lf 16107724912) (lf 15637815463) (lf 15637815463)) (node (lf 34638576148511) (lf 837769590544482358) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810635) (lf 1071972722542493758) (lf 1810635) (lf 1810635))) (node (node (lf 1140973575) (lf 3178789) (lf 1140973575) (lf 1140973575)) (node (lf 3288653839) (lf 86871619387416) (lf 3288653839) (lf 3288653839)) (node (lf 99135754527527676485877828) (lf 15033172032) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892547) (lf 7674728314962298044424) (lf 1892547) (lf 1892547))) (node (node (lf 15944596496389) (lf 3457359) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987412501) (lf 1008908577555300380) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405532717255) (lf 1071979315988381704) (lf 131405532717255) (lf 131405532717255)) (node (lf 15772246187) (lf 8781505941087655018510) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671579275) (lf 3539327) (lf 10671579275) (lf 10671579275)) (node (lf 11511056563710617616408) (lf 9298077834343338311710) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 102762089264516544363790356) (lf 1004399484933111844) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846348531) (lf 8560081975002093977638) (lf 16846348531) (lf 16846348531))))) (node (node (node (node (lf 1204359) (lf 1135041812513849524) (lf 8781587021274110623786) (lf 1204359)) (node (lf 8191210140077751713934) (lf 11543273516) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 102816351084699) (lf 1080958476085624876) (lf 102816351084699) (lf 102816351084699)) (node (lf 974919) (lf 1071979318001647654) (lf 974919) (lf 974919))) (node (node (lf 10268844169) (lf 3195139) (lf 10268844169) (lf 10268844169)) (node (lf 1400875) (lf 86871082516496) (lf 1400875) (lf 1400875)) (node (lf 4362592305) (lf 900822184887844922) (lf 4362592305) (lf 4362592305)) (node (lf 6241820701) (lf 134155384815724) (lf 6241820701) (lf 6241820701))) (node (node (lf 1187857) (lf 3522863) (lf 1187857) (lf 1187857)) (node (lf 11142328850567259275278) (lf 109961363914776) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 5167996939) (lf 9298113888429124780108) (lf 5167996939) (lf 5167996939)) (node (lf 15638241477) (lf 6494019602851450667020) (lf 15638241477) (lf 15638241477))) (node (node (lf 954862087250813074) (lf 3490145) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 828761849185206420) (lf 1008918473160097820) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53331750395977) (lf 122604942622732) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332567834702) (lf 7010564470111323176980) (lf 110621361578709332567834702) (lf 110621361578709332567834702)))) (node (node (node (lf 4630618117) (lf 8389615675) (lf 882802291236175920) (lf 4630618117)) (node (lf 1466531) (lf 12483584058) (lf 1466531) (lf 1466531)) (node (lf 8389091373) (lf 139649520484396) (lf 8389091373) (lf 8389091373)) (node (lf 1630359) (lf 1004403883784994864) (lf 1630359) (lf 1630359))) (node (node (lf 11476885643) (lf 3244301) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964965) (lf 1008885487811166224) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713432342661) (lf 116560715481146) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827023) (lf 738665112927502344) (lf 1827023) (lf 1827023))) (node (node (lf 79724190736521) (lf 3227961) (lf 79724190736521) (lf 79724190736521)) (node (lf 131953275011216) (lf 10603446300) (lf 131953275011216) (lf 131953275011216)) (node (lf 59929625468941) (lf 9298239993616737894484) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911047) (lf 7674701295563557027852) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671546503) (lf 3244397) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123407757334) (lf 1135039055815114780) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178595529) (lf 950367283044712462) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946257) (lf 765702103854563364) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1006706695) (lf 8389615725) (lf 8781695115361749106744) (lf 1006706695)) (node (lf 10847144912192639614982) (lf 13690830883) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1564735) (lf 1144013269854847028) (lf 1564735) (lf 1564735)) (node (lf 1008925627771322520) (lf 950363987328352312) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 95117487743109) (lf 3522841) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390243469) (lf 9298113855443775946768) (lf 97318390243469) (lf 97318390243469)) (node (lf 15503843527) (lf 1080976068271767616) (lf 15503843527) (lf 15503843527)) (node (lf 876647) (lf 8781442887394336833544) (lf 876647) (lf 876647))) (node (node (lf 7674638247921714299016) (lf 3260741) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 6863008549520194945170) (lf 918833285130780700) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 990906280989720716) (lf 950352988990685192) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 15638241481) (lf 8781388847497343172622) (lf 15638241481) (lf 15638241481))) (node (node (lf 12416393365) (lf 3449251) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925158) (lf 9371783745845017919518) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8855378520966094717072) (lf 1004407180440879124) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194321) (lf 8560145024297365651492) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 9739988966106397196292) (lf 17114783935) (lf 8781695128555888640080) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 16913031292) (lf 12416589989) (lf 12416589989)) (node (lf 69823216705567) (lf 918834384642506806) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056415) (lf 122608700719172) (lf 2056415) (lf 2056415))) (node (node (lf 2080497675) (lf 3309861) (lf 2080497675) (lf 2080497675)) (node (lf 7449485327) (lf 98966247473176) (lf 7449485327) (lf 7449485327)) (node (lf 128106595147973) (lf 16912449600) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925283) (lf 8781587002582412951560) (lf 1925283) (lf 1925283))) (node (node (lf 46732801155093) (lf 3375445) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 109955995140124) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125297862) (lf 1004392886252634124) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722466349) (lf 6789140490831622602772) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 837756402512576650) (lf 89620801110044) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 101717107974297) (lf 123155906297886) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311307415701) (lf 950373881590972452) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 855775195913764902) (lf 2007157) (lf 2007157)))))) (node (node (node (node (node (lf 155653) (lf 112434676543674628493180980) (lf 1098969576329019430) (lf 155653)) (node (lf 10551960965571011592206) (lf 548892) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228341811) (lf 810742495222071340) (lf 4228341811) (lf 4228341811)) (node (lf 8117540287063797563540) (lf 950352991003951142) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 84122371432583) (lf 17114833137) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637717129) (lf 837748699420655632) (lf 15637717129) (lf 15637717129)) (node (lf 105015911309471) (lf 1144014369366474806) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056395) (lf 122609506025552) (lf 2056395) (lf 2056395))) (node (node (lf 87420906365063) (lf 3260711) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449600043) (lf 837753097870065688) (lf 7449600043) (lf 7449600043)) (node (lf 128106595131529) (lf 112163608428616) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 6493920523659648335884) (lf 7315726437) (lf 7315726437))) (node (node (lf 83418980840614172431630340) (lf 3359063) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 131948912050204) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 1004399483322499084) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630434348) (lf 6494001592850987663380) (lf 110016824881924623630434348) (lf 110016824881924623630434348)))) (node (node (node (lf 1597579) (lf 8523800691) (lf 6789203556619568693296) (lf 1597579)) (node (lf 10604445840) (lf 12080021539) (lf 10604445840) (lf 10604445840)) (node (lf 1126004372998013082) (lf 109962706092076) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827033) (lf 950363986388828202) (lf 1827033) (lf 1827033))) (node (node (lf 1138699) (lf 3293443) (lf 1138699) (lf 1138699)) (node (lf 129205167022219) (lf 8264916043329066860560) (lf 129205167022219) (lf 129205167022219)) (node (lf 614467) (lf 12482773050) (lf 614467) (lf 614467)) (node (lf 15101305037) (lf 7674476113383164837896) (lf 15101305037) (lf 15101305037))) (node (node (lf 44531361898505) (lf 3195187) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477585) (lf 131951596797976) (lf 4362477585) (lf 4362477585)) (node (lf 13893197963) (lf 139651667968076) (lf 13893197963) (lf 13893197963)) (node (lf 1099005867796758692) (lf 6789194529629104635916) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 2080579607) (lf 3228003) (lf 2080579607) (lf 2080579607)) (node (lf 1499191) (lf 1008919572671741980) (lf 1499191) (lf 1499191)) (node (lf 62127843418129) (lf 1004392886386851854) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735759) (lf 7674701299961603538964) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 10000343173) (lf 16980599027) (lf 8781478939281100046386) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 116553870237760) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362444829) (lf 7379535397975390371892) (lf 4362444829) (lf 4362444829)) (node (lf 5973385289) (lf 1004417077924724784) (lf 5973385289) (lf 5973385289))) (node (node (lf 24740957921293) (lf 3440913) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 7527172381168909221904) (lf 26941055082509) (lf 26941055082509)) (node (lf 125907840311429) (lf 139650460008506) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457348696) (lf 747672312182259720) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 97316511015049) (lf 3309885) (lf 97316511015049) (lf 97316511015049)) (node (lf 92487031301390908245950482) (lf 837764092583575580) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939109294114897932) (lf 131956428636256) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908841) (lf 8781587004781436207116) (lf 1908841) (lf 1908841))) (node (node (lf 31337759285257) (lf 3285391) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015777091751) (lf 774706001621647390) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556937) (lf 122605076840462) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 6789203550022498926628) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 11208302727) (lf 139105000128732) (lf 8560226103384309628990) (lf 11208302727)) (node (lf 1035927981061849222) (lf 14227767331) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362592311) (lf 113261777895476) (lf 4362592311) (lf 4362592311)) (node (lf 679963) (lf 1071972722139840568) (lf 679963) (lf 679963))) (node (node (lf 918813498284261508) (lf 3522845) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 95119165653132) (lf 139647641436176) (lf 95119165653132) (lf 95119165653132)) (node (lf 57729259987013) (lf 1080977167783411776) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892581) (lf 7674674271766769500168) (lf 1892581) (lf 1892581))) (node (node (lf 10403094675) (lf 3375437) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 100059853537308) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929432590) (lf 936823494854443016) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742763) (lf 7010555459613533536270) (lf 7315742763) (lf 7315742763))) (node (node (lf 1269787) (lf 3441021) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 1080950779504230430) (lf 1515577) (lf 1515577)) (node (lf 1745107) (lf 122605479493652) (lf 1745107) (lf 1745107)) (node (lf 16174948529) (lf 8560226089090658467876) (lf 16174948529) (lf 16174948529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 134706483601589) (lf 7674674290458467172394) (lf 77978150488493595035746308)) (node (lf 10671579279) (lf 10940039198) (lf 10671579279) (lf 10671579279)) (node (lf 3959775259) (lf 819749694476828716) (lf 3959775259) (lf 3959775259)) (node (lf 729159) (lf 950360687585460262) (lf 729159) (lf 729159))) (node (node (lf 13490004103) (lf 139654890127584) (lf 13490004103) (lf 13490004103)) (node (lf 15637880969) (lf 927820693310242832) (lf 15637880969) (lf 15637880969)) (node (lf 105015844192414) (lf 9298077847537477845046) (lf 105015844192414) (lf 105015844192414)) (node (lf 1810525) (lf 127557509677160) (lf 1810525) (lf 1810525))) (node (node (lf 113810124955783) (lf 3244331) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449403407) (lf 918817891968090136) (lf 7449403407) (lf 7449403407)) (node (lf 8560226109437932765320) (lf 9298113886230101524552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852630117) (lf 6493992581253686394892) (lf 7852630117) (lf 7852630117))) (node (node (lf 117110136283283) (lf 3391835) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 918844280247222300) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523155985) (lf 1004407179904008204) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584211051) (lf 8560054943508725055508) (lf 7584211051) (lf 7584211051)))) (node (node (node (lf 1089541) (lf 16577880247) (lf 7674674293757002055728) (lf 1089541)) (node (lf 303139) (lf 100059853537315) (lf 303139) (lf 303139)) (node (lf 4362559533) (lf 9371864818334892130348) (lf 4362559533) (lf 4362559533)) (node (lf 1728711) (lf 1044951123436044330) (lf 1728711) (lf 1728711))) (node (node (lf 9597722763) (lf 3547567) (lf 9597722763) (lf 9597722763)) (node (lf 8633913990596238000266) (lf 98965710602256) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1613893) (lf 109963645616186) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 7674485120582419595272) (lf 16980353229) (lf 16980353229))) (node (node (lf 44533509398541) (lf 3326259) (lf 44533509398541) (lf 44533509398541)) (node (lf 62125695672337) (lf 837756396002066460) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535388921869) (lf 9371900865823608832078) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927719) (lf 792710507479302156) (lf 7449927719) (lf 7449927719))) (node (node (lf 3691241495) (lf 3178857) (lf 3691241495) (lf 3691241495)) (node (lf 31339772698647) (lf 1080980466318344220) (lf 31339772698647) (lf 31339772698647)) (node (lf 62128917192721) (lf 1004396184921784334) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788374758) (lf 8781532965983954173972) (lf 1144046262788374758) (lf 1144046262788374758)))) (node (node (node (lf 11074117765) (lf 17114816747) (lf 936846586276347954) (lf 11074117765)) (node (lf 15369347237) (lf 548928) (lf 15369347237) (lf 15369347237)) (node (lf 8389042221) (lf 918833285130879028) (lf 8389042221) (lf 8389042221)) (node (lf 5973286937) (lf 1098994319367241776) (lf 5973286937) (lf 5973286937))) (node (node (lf 80999653353768227677749252) (lf 3178773) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 7600977371862391160848) (lf 3020201997) (lf 3020201997)) (node (lf 8412670170696942895236) (lf 1080973869248479296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101305041) (lf 7010528434717234380808) (lf 15101305041) (lf 15101305041))) (node (node (lf 97316510998665) (lf 3473729) (lf 97316510998665) (lf 97316510998665)) (node (lf 133602945179827) (lf 954857684640038940) (lf 133602945179827) (lf 133602945179827)) (node (lf 121510062301325) (lf 139654083887216) (lf 121510062301325) (lf 121510062301325)) (node (lf 1621357445551800392) (lf 9003083041655174840332) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 10330573028832560988168) (lf 3506545) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015642841239) (lf 98966650126366) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556881) (lf 950349691261059092) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992432) (lf 8781451909986754379812) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 13355835527) (lf 14093884496544365527102) (lf 8781695118660283990078) (lf 13355835527)) (node (lf 15637733541) (lf 15033720928) (lf 15637733541) (lf 15637733541)) (node (lf 8523358271) (lf 131953475846196) (lf 8523358271) (lf 8523358271)) (node (lf 104576584825608356753915930) (lf 950373883335802942) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 918828891648401540) (lf 3473695) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288686607) (lf 837753097467166744) (lf 3288686607) (lf 3288686607)) (node (lf 57730333745221) (lf 1080980466318344256) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876131) (lf 8560145008904202862600) (lf 1876131) (lf 1876131))) (node (node (lf 1220629) (lf 3539277) (lf 1220629) (lf 1220629)) (node (lf 3557187621) (lf 102258876825628) (lf 3557187621) (lf 3557187621)) (node (lf 131405666967751) (lf 116007604420616) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943819) (lf 828740404009959438) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080595987) (lf 3441023) (lf 2080595987) (lf 2080595987)) (node (lf 35737953542169) (lf 109961766567966) (lf 35737953542169) (lf 35737953542169)) (node (lf 1744981) (lf 950352990869733412) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 1071946878650515492) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1335429) (lf 134705544077493) (lf 8781505956480817807402) (lf 1335429)) (node (lf 12819095695) (lf 918828887084204067) (lf 12819095695) (lf 12819095695)) (node (lf 138001528610995) (lf 8264979109117012951084) (lf 138001528610995) (lf 138001528610995)) (node (lf 974931) (lf 116009617686566) (lf 974931) (lf 974931))) (node (node (lf 10268778629) (lf 16913400032) (lf 10268778629) (lf 10268778629)) (node (lf 1044936279761125512) (lf 1134986279256293392) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 139650796011678) (lf 131953610063926) (lf 139650796011678) (lf 139650796011678)) (node (lf 6510321693) (lf 130856044576876) (lf 6510321693) (lf 6510321693))) (node (node (lf 927828394321764490) (lf 3359023) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11142328842870677880846) (lf 10201071640) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 1663051) (lf 139651399532616) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 9002749775282748817420) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136283269) (lf 3408225) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025317) (lf 1144024264971190300) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192783) (lf 1004417075508805644) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735147) (lf 792714905525813268) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 4630585349) (lf 1144050111280365750) (lf 855780693471903792) (lf 4630585349)) (node (lf 1351843) (lf 13087719478) (lf 1351843) (lf 1351843)) (node (lf 3959857181) (lf 123156845821996) (lf 3959857181) (lf 3959857181)) (node (lf 2023647) (lf 950357389721616432) (lf 2023647) (lf 2023647))) (node (node (lf 10403045515) (lf 3227913) (lf 10403045515) (lf 10403045515)) (node (lf 3288703019) (lf 900799095143661584) (lf 3288703019) (lf 3288703019)) (node (lf 97926681115943859833552900) (lf 112162668904506) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1040479) (lf 6125057697579801018376) (lf 1040479) (lf 1040479))) (node (node (lf 10035389090457605750796) (lf 3522871) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16174686381) (lf 927828389891653660) (lf 16174686381) (lf 16174686381)) (node (lf 44535388872717) (lf 139651802185806) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 8560117989505461846028) (lf 15638257863) (lf 15638257863))) (node (node (lf 12282175639) (lf 3342697) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407855654) (lf 15033171996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132505178595533) (lf 950360685974847502) (lf 132505178595533) (lf 132505178595533)) (node (lf 1144045712696983758) (lf 6494019616045590200356) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 13221798021) (lf 9372081034555501134010) (lf 8560226100085774745656) (lf 13221798021)) (node (lf 125906229502117) (lf 927851487487967304) (lf 125906229502117) (lf 125906229502117)) (node (lf 11658900736126495391788) (lf 1080962874132135988) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 15101272265) (lf 116010422992946) (lf 15101272265) (lf 15101272265))) (node (node (lf 95117487743115) (lf 3408153) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292645) (lf 8855364976076177129488) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893181639) (lf 927853678659469376) (lf 13893181639) (lf 13893181639)) (node (lf 843877) (lf 6789194527430081380360) (lf 843877) (lf 843877))) (node (node (lf 11879456905) (lf 3178821) (lf 11879456905) (lf 11879456905)) (node (lf 102816619585683) (lf 819754091852234780) (lf 102816619585683) (lf 102816619585683)) (node (lf 936861435992506508) (lf 1004380791356112904) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15638257865) (lf 8781316789903305113614) (lf 15638257865) (lf 15638257865))) (node (node (lf 10268893321) (lf 3228021) (lf 10268893321) (lf 10268893321)) (node (lf 105015642742935) (lf 9371765731446508404766) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178546321) (lf 950357387842568212) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194345) (lf 8781478931584518651940) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 1122313) (lf 17114816751) (lf 8781587035567761784900) (lf 1122313)) (node (lf 12416508041) (lf 16912449571) (lf 12416508041) (lf 12416508041)) (node (lf 69823216705591) (lf 102266795671606) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056413) (lf 1071979319612260414) (lf 2056413) (lf 2056413))) (node (node (lf 2080514063) (lf 3195173) (lf 2080514063) (lf 2080514063)) (node (lf 7449485351) (lf 6862963498122637312024) (lf 7449485351) (lf 7449485351)) (node (lf 99135164195684672269221896) (lf 1135030259721961536) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892515) (lf 9002893888271801679880) (lf 1892515) (lf 1892515))) (node (node (lf 29139004497941) (lf 3490127) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639461) (lf 12482723868) (lf 3825639461) (lf 3825639461)) (node (lf 113813078204559) (lf 1098994316682887176) (lf 113813078204559) (lf 113813078204559)) (node (lf 1126030764498567338) (lf 936826795067047950) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 12550660251) (lf 13087408144) (lf 12550660251) (lf 12550660251)) (node (lf 1405154423445291032) (lf 113260301500446) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 102762974726248130400632852) (lf 950357388916310052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 792724801130463270) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1335431) (lf 1103514964915290292) (lf 9002947950159027896362) (lf 1335431)) (node (lf 10671562897) (lf 13087637548) (lf 10671562897) (lf 10671562897)) (node (lf 138001260109995) (lf 11543248940) (lf 138001260109995) (lf 138001260109995)) (node (lf 581655) (lf 1098994318696153126) (lf 581655) (lf 581655))) (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (node (lf 90068884532266470469812234) (lf 9297870661063897497616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 35738356228145) (lf 918836583665762362) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389369933) (lf 1099009165123027054) (lf 8389369933) (lf 8389369933))) (node (node (lf 9346855575561) (lf 3178801) (lf 9346855575561) (lf 9346855575561)) (node (lf 1450033) (lf 112160387203096) (lf 1450033) (lf 1450033)) (node (lf 13893214411) (lf 123158993305676) (lf 13893214411) (lf 13893214411)) (node (lf 15638241445) (lf 7010528436916257636364) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230218758660702340) (lf 3514795) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296319140) (lf 1080976068271767580) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 62127843418185) (lf 1071979316256817164) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 7674647256766074994708) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 2483200005) (lf 8523833459) (lf 8560226095687728234544) (lf 2483200005)) (node (lf 1351717) (lf 12482797626) (lf 1351717) (lf 1351717)) (node (lf 8389091357) (lf 6863008549512073887796) (lf 8389091357) (lf 8389091357)) (node (lf 2023575) (lf 950363986791481392) (lf 2023575) (lf 2023575))) (node (node (lf 13624500363) (lf 3293453) (lf 13624500363) (lf 13624500363)) (node (lf 3020251149) (lf 1080943082922835984) (lf 3020251149) (lf 3020251149)) (node (lf 125908377215173) (lf 9298113878533520130106) (lf 125908377215173) (lf 125908377215173)) (node (lf 2089183) (lf 6494001586253917896712) (lf 2089183) (lf 2089183))) (node (node (lf 9731956877) (lf 3277113) (lf 9731956877) (lf 9731956877)) (node (lf 1466419) (lf 1134993975837704220) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947140) (lf 9372026969911710318676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 855760902262603788) (lf 16040911015) (lf 16040911015))) (node (node (lf 12282224791) (lf 3260781) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091763) (lf 1144046255204073500) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858284177) (lf 936826793389326350) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856946225) (lf 8781415881189735350308) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 2617319431) (lf 8389566573) (lf 1071957873766793272) (lf 2617319431)) (node (lf 12282290311) (lf 13690830915) (lf 12282290311) (lf 12282290311)) (node (lf 35738356244535) (lf 109963242962996) (lf 35738356244535) (lf 35738356244535)) (node (lf 761931) (lf 1004407182856798264) (lf 761931) (lf 761931))) (node (node (lf 112709673787525) (lf 3375389) (lf 112709673787525) (lf 112709673787525)) (node (lf 792728653582860428) (lf 123154966773776) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893165191) (lf 13690830912) (lf 13893165191) (lf 13893165191)) (node (lf 942183) (lf 7674647250169005228040) (lf 942183) (lf 942183))) (node (node (lf 1204243) (lf 3293509) (lf 1204243) (lf 1204243)) (node (lf 8929061901273753084066) (lf 954862082686615580) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1695823) (lf 950356287525617672) (lf 1695823) (lf 1695823)) (node (lf 16175145161) (lf 7674593210272011567118) (lf 16175145161) (lf 16175145161))) (node (node (lf 14563877013) (lf 3187075) (lf 14563877013) (lf 14563877013)) (node (lf 9076653869361651925142) (lf 900806791725056030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8855446076609906966672) (lf 950367283447365652) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194289) (lf 855774096402137124) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 9740205138888510980100) (lf 17114718399) (lf 9003056057440805912656) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 17046986878) (lf 11879620745) (lf 11879620745)) (node (lf 4228309023) (lf 954863182198341686) (lf 4228309023) (lf 4228309023)) (node (lf 1826971) (lf 1071972722945146948) (lf 1826971) (lf 1826971))) (node (node (lf 2080497671) (lf 3326245) (lf 2080497671) (lf 2080497671)) (node (lf 4228210727) (lf 7379517368183718068248) (lf 4228210727) (lf 4228210727)) (node (lf 110514274869385) (lf 17046683712) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990851) (lf 9002947931467330224136) (lf 1990851) (lf 1990851))) (node (node (lf 46731190509573) (lf 3391829) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864357) (lf 112155286831132) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191291231262545068174) (lf 950350790235832332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792429645) (lf 7010501419716539875348) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1946378261) (lf 113260637044764) (lf 1946378261) (lf 1946378261)) (node (lf 12416639129) (lf 131951999451166) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771093) (lf 116009483468836) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329415253) (lf 8781505954281794551846) (lf 68727329415253) (lf 68727329415253)))))) (node (node (node (node (node (lf 90119) (lf 13724936101521842143284) (lf 7010555475006696325162) (lf 90119)) (node (lf 10551960982613777399830) (lf 1597468) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228341803) (lf 7527082324569524437036) (lf 4228341803) (lf 4228341803)) (node (lf 9003002018649834406036) (lf 1004396186532397094) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 9731907719) (lf 17114833121) (lf 9731907719) (lf 9731907719)) (node (lf 12416589961) (lf 79169132396560) (lf 12416589961) (lf 12416589961)) (node (lf 140200551866551) (lf 109963377180726) (lf 140200551866551) (lf 140200551866551)) (node (lf 1663131) (lf 1071972723750453328) (lf 1663131) (lf 1663131))) (node (node (lf 113809185431687) (lf 3309863) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449436175) (lf 7379535382582227583000) (lf 7449436175) (lf 7449436175)) (node (lf 128107132035209) (lf 9298077857433082495048) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852597349) (lf 666609717912698892) (lf 7852597349) (lf 7852597349))) (node (node (lf 83418980840616371454885892) (lf 3424599) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973740197) (lf 524316) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523156041) (lf 950357387305697292) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824868412175078228012) (lf 6789149498030877360148) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 1335443) (lf 8523800679) (lf 7010564485504485965872) (lf 1335443)) (node (lf 15033680024) (lf 12080930868) (lf 15033680024) (lf 15033680024)) (node (lf 1126002723126591642) (lf 7600977387255553949740) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1777863) (lf 1004407181917274154) (lf 1777863) (lf 1777863))) (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 837764100167843978) (lf 94567664025616) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1614019) (lf 1135009369000771642) (lf 1614019) (lf 1614019)) (node (lf 16980386013) (lf 9002641686692668473352) (lf 16980386013) (lf 16980386013))) (node (node (lf 44533509398543) (lf 3227955) (lf 44533509398543) (lf 44533509398543)) (node (lf 7583834161) (lf 138548666662936) (lf 7583834161) (lf 7583834161)) (node (lf 15772246155) (lf 9372081008709192351820) (lf 15772246155) (lf 15772246155)) (node (lf 1892455) (lf 7010555458514021908492) (lf 1892455) (lf 1892455))) (node (node (lf 3691192343) (lf 3260771) (lf 3691192343) (lf 3691192343)) (node (lf 34638441930803) (lf 13825064988) (lf 34638441930803) (lf 34638441930803)) (node (lf 62128917192777) (lf 950350790370050062) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485263) (lf 8560145015501272629268) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 11074084997) (lf 16980599019) (lf 9002839868166017318962) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 131952334995520) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389140525) (lf 102266661453876) (lf 8389140525) (lf 8389140525)) (node (lf 5973385241) (lf 116010288775216) (lf 5973385241) (lf 5973385241))) (node (node (lf 42333143965709) (lf 3457297) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288702989) (lf 7600959357463881646096) (lf 3288702989) (lf 3288702989)) (node (lf 8412670172896167502018) (lf 918844280247222336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457348688) (lf 8781397851398063046664) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11879456911) (lf 3350935) (lf 11879456911) (lf 11879456911)) (node (lf 92487031319405306755432466) (lf 94562295316508) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912724082829) (lf 138553498501216) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621357445551800420) (lf 9002947933666353479692) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10330428896601853558792) (lf 3375473) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015777091735) (lf 7527046288075924013086) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178579145) (lf 1071972719321268238) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695729) (lf 7010564478907416199204) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 13355786375) (lf 2089087) (lf 936853183346114622) (lf 13355786375)) (node (lf 11879637157) (lf 14228414548) (lf 11879637157) (lf 11879637157)) (node (lf 35738356211743) (lf 116560312827956) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007691) (lf 1071979319209607224) (lf 1007691) (lf 1007691))) (node (node (lf 7527046280383705464964) (lf 3359007) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96768634421388) (lf 774702701744455704) (lf 96768634421388) (lf 96768634421388)) (node (lf 40136939708425) (lf 13825065024) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 828737105475076104) (lf 1925349) (lf 1925349))) (node (node (lf 12013707411) (lf 3391821) (lf 12013707411) (lf 12013707411)) (node (lf 3825639475) (lf 900819985864507420) (lf 3825639475) (lf 3825639475)) (node (lf 100949364644899552838074382) (lf 950373879711924232) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960523) (lf 7674638246268285353998) (lf 7449960523) (lf 7449960523))) (node (node (lf 2080612379) (lf 3359103) (lf 2080612379) (lf 2080612379)) (node (lf 35737953558581) (lf 10603724830) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728707) (lf 1071972719723921428) (lf 1728707) (lf 1728707)) (node (lf 1085498367650955440) (lf 936838889694953508) (lf 1085498367650955440) (lf 1085498367650955440))))) (node (node (node (node (lf 1106053) (lf 139104664461525) (lf 828755797172748330) (lf 1106053)) (node (lf 12819095707) (lf 10603749406) (lf 12819095707) (lf 12819095707)) (node (lf 8254873643) (lf 7527091331768779194412) (lf 8254873643) (lf 8254873643)) (node (lf 974937) (lf 950367284655325222) (lf 974937) (lf 974937))) (node (node (lf 84122371432581) (lf 17047716080) (lf 84122371432581) (lf 84122371432581)) (node (lf 828759099600830600) (lf 1008885487810871312) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 139650796044470) (lf 113261912113206) (lf 139650796044470) (lf 139650796044470)) (node (lf 6510321749) (lf 127558314983528) (lf 6510321749) (lf 6510321749))) (node (node (lf 711647915559436422) (lf 3260715) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449600015) (lf 927825091357048856) (lf 7449600015) (lf 7449600015)) (node (lf 8560262138234951729288) (lf 131954818023496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693637) (lf 6789140486433576091660) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516071190661) (lf 3440987) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573477) (lf 1080973869248479260) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412361) (lf 950367282910494732) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 6567833605142233874452) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 872488965) (lf 17114783975) (lf 828759095707631664) (lf 872488965)) (node (lf 319523) (lf 12214255651) (lf 319523) (lf 319523)) (node (lf 4362559517) (lf 8265069181109560524844) (lf 4362559517) (lf 4362559517)) (node (lf 2023635) (lf 116009886122026) (lf 2023635) (lf 2023635))) (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578863022218) (lf 100065222246416) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 46734412161093) (lf 9298059835337991585850) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135030266232471756) (lf 8781289765007005958152) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 44533509398537) (lf 3359031) (lf 44533509398537) (lf 44533509398537)) (node (lf 62126769446929) (lf 86865713807388) (lf 62126769446929) (lf 62126769446929)) (node (lf 42336231399437) (lf 123159127523406) (lf 42336231399437) (lf 42336231399437)) (node (lf 6912794663) (lf 8781442889593360089100) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268893331) (lf 3211625) (lf 10268893331) (lf 10268893331)) (node (lf 65424767508519) (lf 14227767324) (lf 65424767508519) (lf 65424767508519)) (node (lf 101553901350691461164236816) (lf 1004399483456716814) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1080995317913796814) (lf 9002947938064399990804) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 13221601413) (lf 17114816699) (lf 1071954575231909938) (lf 13221601413)) (node (lf 12148056197) (lf 1597504) (lf 12148056197) (lf 12148056197)) (node (lf 8389042205) (lf 927840484519837748) (lf 8389042205) (lf 8389042205)) (node (lf 15101272277) (lf 950363986925699122) (lf 15101272277) (lf 15101272277))) (node (node (lf 81000834017446539126980612) (lf 3195157) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7315234853) (lf 8855355968876922372112) (lf 7315234853) (lf 7315234853)) (node (lf 8412670172895966150788) (lf 13422362688) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843421) (lf 7674611221371986198536) (lf 1843421) (lf 1843421))) (node (node (lf 114908697043081) (lf 3506497) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816485367955) (lf 1008900880973791260) (lf 102816485367955) (lf 102816485367955)) (node (lf 121509793800333) (lf 139654889193596) (lf 121509793800333) (lf 121509793800333)) (node (lf 1621357445551784008) (lf 6493920524759159963662) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 10330573028832560971784) (lf 3539313) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802505322675) (lf 6863008537417445982238) (lf 135802505322675) (lf 135802505322675)) (node (lf 132505178579089) (lf 950350790772703252) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510795824) (lf 9002812838871671652388) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 11208417415) (lf 14093884494345342271550) (lf 9003056047545201262654) (lf 11208417415)) (node (lf 12416589991) (lf 15033983072) (lf 12416589991) (lf 12416589991)) (node (lf 69823350956063) (lf 138550545711156) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827037) (lf 116011228299326) (lf 1827037) (lf 1827037))) (node (node (lf 1171471) (lf 3490079) (lf 1171471) (lf 1171471)) (node (lf 7449485355) (lf 83567178907672) (lf 7449485355) (lf 7449485355)) (node (lf 57729259970569) (lf 14227767360) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 8781505937789120135176) (lf 1925351) (lf 1925351))) (node (node (lf 15944596496403) (lf 3359055) (lf 15944596496403) (lf 15944596496403)) (node (lf 3557187605) (lf 918836583665713180) (lf 3557187605) (lf 3557187605)) (node (lf 114912858267791) (lf 122604674187272) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943787) (lf 7674701296663068655630) (lf 16040943787) (lf 16040943787))) (node (node (lf 3959676955) (lf 3473791) (lf 3959676955) (lf 3959676955)) (node (lf 11511056563710617616408) (lf 9298059819944828796958) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 64327135043605) (lf 1004396186398179364) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 1098968476817391652) (lf 16846332147) (lf 16846332147))))) (node (node (node (node (lf 1597573) (lf 1135041812513980628) (lf 9002893906963499352106) (lf 1597573)) (node (lf 105014032031887) (lf 918828892922937388) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911211163) (lf 102266124582956) (lf 105015911211163) (lf 105015911211163)) (node (lf 679959) (lf 122606687453222) (lf 679959) (lf 679959))) (node (node (lf 110511187370117) (lf 3162371) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044936280432230536) (lf 1143993478645252112) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1144019321196298398) (lf 138550679928886) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6241820749) (lf 130856849883244) (lf 6241820749) (lf 6241820749))) (node (node (lf 927828394321764486) (lf 3457327) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11142328850567661961230) (lf 1134990677303099416) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 5302231115) (lf 8855365009061525962828) (lf 5302231115) (lf 5302231115)) (node (lf 6778560549) (lf 6494001588452941152268) (lf 6778560549) (lf 6778560549))) (node (node (lf 810731505810817156) (lf 3440993) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 927853678659469340) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412305) (lf 1044957718492545036) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735143) (lf 9002803822876323872788) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1409392645) (lf 2056315) (lf 8781505959779352690736) (lf 1409392645)) (node (lf 1368227) (lf 102265520652346) (lf 1368227) (lf 1368227)) (node (lf 8389091381) (lf 131952938975276) (lf 8389091381) (lf 8389091381)) (node (lf 1826967) (lf 1004400585250062384) (lf 1826967) (lf 1826967))) (node (node (lf 11476787339) (lf 3293449) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131661) (lf 918813493921579024) (lf 26941055131661) (lf 26941055131661)) (node (lf 117111747322053) (lf 9298077849736501100602) (lf 117111747322053) (lf 117111747322053)) (node (lf 778271) (lf 6567779555349635563528) (lf 778271) (lf 778271))) (node (node (lf 10035389090457605750792) (lf 3178809) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 132503030833297) (lf 954849988058529820) (lf 132503030833297) (lf 132503030833297)) (node (lf 59928820162573) (lf 123159530176596) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257831) (lf 828739304498331660) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671546515) (lf 3178861) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407855638) (lf 1135030259721961500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858316945) (lf 1004403881503293454) (lf 114912858316945) (lf 114912858316945)) (node (lf 1974385) (lf 7010528450110397169700) (lf 1974385) (lf 1974385)))) (node (node (node (lf 7231862348606289805445) (lf 2072701) (lf 8781587028970692018232) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 13423370312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11658900732827557789724) (lf 12080119860) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 15101272217) (lf 1071972721737187378) (lf 15101272217) (lf 15101272217))) (node (node (lf 112709673787531) (lf 3424537) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390292621) (lf 113259361976336) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503794375) (lf 954875276826345536) (lf 15503794375) (lf 15503794375)) (node (lf 876645) (lf 7010555456314998652936) (lf 876645) (lf 876645))) (node (node (lf 14026940553) (lf 3195205) (lf 14026940553) (lf 14026940553)) (node (lf 133603213631667) (lf 837768490630152220) (lf 133603213631667) (lf 133603213631667)) (node (lf 990906280989769868) (lf 950340894362599432) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132506789388489) (lf 9002677718788222386190) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12416393367) (lf 3277173) (lf 12416393367) (lf 12416393367)) (node (lf 135802505322663) (lf 837756396404949022) (lf 135802505322663) (lf 135802505322663)) (node (lf 132506252353681) (lf 950360686377500692) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 9002839860469435924516) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 40133852209157) (lf 17114816703) (lf 9003083072441500418116) (lf 40133852209157)) (node (lf 15637880999) (lf 16912769148) (lf 15637880999) (lf 15637880999)) (node (lf 4228341791) (lf 9297996782744185028662) (lf 4228341791) (lf 4228341791)) (node (lf 1810587) (lf 950373883738456132) (lf 1810587) (lf 1810587))) (node (node (lf 43432789811215) (lf 3227941) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228259855) (lf 94568200896536) (lf 4228259855) (lf 4228259855)) (node (lf 99135754527527676485877768) (lf 16107044928) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990891) (lf 8560226073697495678984) (lf 1990891) (lf 1990891))) (node (node (lf 46731190542357) (lf 3539279) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639445) (lf 1135009369000722460) (lf 3825639445) (lf 3825639445)) (node (lf 131405532717199) (lf 1004380791624548364) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930667) (lf 8781587005880947834894) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12550627475) (lf 10939990040) (lf 12550627475) (lf 12550627475)) (node (lf 1405158271937314840) (lf 116558836432926) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 102762974726246480931749908) (lf 950360687451242532) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16846315699) (lf 7674674288259443916838) (lf 16846315699) (lf 16846315699))))) (node (node (node (node (lf 1597575) (lf 9298262528114529304756) (lf 1071950177185398826) (lf 1597575)) (node (lf 15100797081) (lf 819754099167117364) (lf 15100797081) (lf 15100797081)) (node (lf 855786745484361882) (lf 1144008871808335916) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 974871) (lf 950356289807319082) (lf 974871) (lf 974871))) (node (node (lf 13490069641) (lf 3252619) (lf 13490069641) (lf 13490069641)) (node (lf 102815948431499) (lf 774698305040252944) (lf 102815948431499) (lf 102815948431499)) (node (lf 4362543153) (lf 927843783054721082) (lf 4362543153) (lf 4362543153)) (node (lf 6241755165) (lf 5239505895649074839560) (lf 6241755165) (lf 6241755165))) (node (node (lf 26939175854093) (lf 3211569) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477613) (lf 113259898847256) (lf 4362477613) (lf 4362477613)) (node (lf 15772262603) (lf 131955086458956) (lf 15772262603) (lf 15772262603)) (node (lf 16443547845) (lf 7674611223571009454092) (lf 16443547845) (lf 16443547845))) (node (node (lf 954862087049461892) (lf 3539297) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098979476296319124) (lf 13690830876) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 44535388905489) (lf 1098994316951322636) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192090831) (lf 9002812830075578630164) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 4630683653) (lf 8523833451) (lf 936845486764720176) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 13087752250) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362510381) (lf 819754092523339828) (lf 4362510381) (lf 4362510381)) (node (lf 9076798002143725928598) (lf 1004407182319927344) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 7453250302387237781643) (lf 3326221) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315234859) (lf 9664200720) (lf 7315234859) (lf 7315234859)) (node (lf 117111478853765) (lf 123157785346106) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826975) (lf 6567788562548890320904) (lf 1826975) (lf 1826975))) (node (node (lf 97316511015053) (lf 3178813) (lf 97316511015053) (lf 97316511015053)) (node (lf 32439284441139) (lf 1144001175226662940) (lf 32439284441139) (lf 32439284441139)) (node (lf 100344237589254090412032012) (lf 138552693194836) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781927) (lf 7674728317161321299980) (lf 16577781927) (lf 16577781927))) (node (node (lf 12282159239) (lf 3309933) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957927) (lf 16912449564) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353743) (lf 1004417075643023374) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913489) (lf 7010555471708161441828) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 2617368583) (lf 14020088513050675347548) (lf 1098979471933669432) (lf 2617368583)) (node (lf 15503646887) (lf 13691805772) (lf 15503646887) (lf 15503646887)) (node (lf 4362592315) (lf 9298059832039456702516) (lf 4362592315) (lf 4362592315)) (node (lf 1007709) (lf 950367285863284792) (lf 1007709) (lf 1007709))) (node (node (lf 112711552868493) (lf 3391773) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768634470564) (lf 131951059927056) (lf 96768634470564) (lf 96768634470564)) (node (lf 15503777927) (lf 1135019264605519936) (lf 15503777927) (lf 15503777927)) (node (lf 942187) (lf 801715507710803976) (lf 942187) (lf 942187))) (node (node (lf 3422724115) (lf 3342661) (lf 3422724115) (lf 3422724115)) (node (lf 8929043885775664726162) (lf 12080021532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929465414) (lf 1004399483054063624) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080992019110461640) (lf 8781397854696597929998) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12416393353) (lf 3219847) (lf 12416393353) (lf 12416393353)) (node (lf 9076626847213796245654) (lf 918821190502973470) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855446076609906933904) (lf 950373880517230612) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507191877809) (lf 8781505953182282924068) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 9740205143286557491204) (lf 140204578824383) (lf 1071971067906326608) (lf 9740205143286557491204)) (node (lf 15637815461) (lf 17047249022) (lf 15637815461) (lf 15637815461)) (node (lf 8523341879) (lf 1008906378532094006) (lf 8523341879) (lf 8523341879)) (node (lf 1728715) (lf 1098994320709419076) (lf 1728715) (lf 1728715))) (node (node (lf 5301854223) (lf 3162407) (lf 5301854223) (lf 5301854223)) (node (lf 2886000655) (lf 7527091320773662916632) (lf 2886000655) (lf 2886000655)) (node (lf 128107132035269) (lf 1144052852273938496) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990819) (lf 6493893502061884063756) (lf 1990819) (lf 1990819))) (node (node (lf 46732801187861) (lf 3424597) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557072917) (lf 113254932676636) (lf 3557072917) (lf 3557072917)) (node (lf 8781650092566125297806) (lf 1004393985764278284) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623630630988) (lf 7674584206371291693076) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1946329101) (lf 131952334995484) (lf 1946329101) (lf 1946329101)) (node (lf 12416622745) (lf 9298239963929923944478) (lf 12416622745) (lf 12416622745)) (node (lf 134705007206549) (lf 122606553235492) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329300565) (lf 9002866883166711824422) (lf 68727329300565) (lf 68727329300565)))))))
set_option maxRecDepth 524288 in
private def p39320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x285e05690f0942b103411a908b13aa3a9405882aa93ab014420682350182156c12b90f50e463bcc207853918c1156e13d8ee506ca0e341cc8edd1dfa217411987eb0e1a099c13f8ec31dee0ea440189d1113223fc491851300120d122aac0190555103e2ad86730aa9103615882db05aa3be47528ecf0eca02a450a8a171de61c8c206826704f609fc1998ec31dca3bdc395840f1d62303c0cf8705094e17b43008efd10ba0de440389d313aa227444f89af13761d2c3c384e30a56132a607c23102ba059c76e840b07520a7448689d906ce249c1a04bb78a42155a45ec01b09b20674453c6590a21103e77b87051dca129c75282b102da07fc01b8377081e14ac26584cf0ca2144431d90c305fe0bf47568eeb0a630854112440f81521d9411880d1117222f444c88a7121626fc14e878708622d62206ca171de61c8c77c82db1d4a0b547678a1501521d941588365181e3ac46138edd071e3bf43868efd10ba3ac401b81ff01521d9411882b11ad235946b38f811132242c14e840f081a14c43c380d1137e14ee4c888bc8a6307fc253852b0a7614c426584cf0cda19444c58607115e1aac35189930d8e2eda7c0c03703fe129c45c89d101a214ac2678c2d8bda201a613c03703fe129c05482310816057c14e890b113222e446680d1030e14ac2f684ce981f0d943b28231071a0e6476e8efd08161c3442e87eb053a242c44c89d11005285e16d8ea505aa3b3c0548ef90eca08c4158870f0a7200ec50b8bc71dba102c14e890b113222e44db80d10f0e07fc42e8eb107323bf25e3c03b09460e341c78eb11dfa07fc2f780d1096a2d6e45d89d912b1285e16d8ea500763be429c870f09460b547678a1501521d94158823504ce09ec13f83331d863b9477b872b142e226445c893712aa26dc06884b50f0e07fc2f68449089e3ac41fb81c30341285e77c8ea50a721c3c25684a301521d94118890b13420bfc14e86e31d5a0c04201840b0fd23bec76e8361003600840b381131d6215dc0ff83770aaa2d6a50ac0a90eca08c41588235002600b402a825300a23bcc75884a30e1e14e40ff80d1117222ec44c889f1216256414e84b50806102c2f78edd1dfa270e3f883608f370c0477d87dd01523a9416d80ab1d5a04fc19d42a5942e0c041868ecf1d5a0a9405b82a6854b1dbc77d8ef90ee61d846b582a5178e1e6c7618f8106163b6477584111dba28546078487138630b403687990af6309a50aca1507523b9413d82891d723bdc388836d0f721e0c12090fd937630664ec88f6938712140a3810e8f371dbc3b98bc7054a3bec77c87610dde285c035826521fa3bac17c8ed904ce09cc75c8ef70e221ee43948783185226dc19c8899022630644e1855d08da1e6a87ec06b078a12147728c19021e127c0a38ed8978f3bec6b58ead0afe0c3c6138eeb0f3203fc6168489178d43ee388803d048d43e63b980bd055943d687a8eb106ee09ec77250f78e420e0c77e50f580a2095c13d87211dca43ce1bc8efca1e30bfc75649a5913e26943714f819d86285c18e90e505e60bd477acead1df6345e05b8d098ede0aaa681c783121627744db4d019182045e4f488e6822b045400c811695ab1fc4567c38f10392b261c583bd08012b1e75c837f1d612b165638acf158a16742c38ad4958f34045628ac90b162b1a680cd011a0616346844d018b4a16646804acf8b56167c2c98d16959b2ab457d807918b92b165668acf0b222b12768c38107063e02766c4a3008212d42588ecd09d217bc7584ecd9dfa13a477a4ec99d923b3476b83051db53b3617782eb1ddd3b267648ed105f23b32877c297051e1c743af50ed84fe0b92875c0bd0d1543a63f88719102d439e05c868aa1cb3b0c76c82e91d9d438e00f800f0e3e1332870c6b90bca193c31f50df8d7216cc28e857ca1bb03943528228a15b1aec856450381620b5c07144fb8a0613ec31f50db8ede1eba6c5cd8b1b1a18fa86cc41106c61bdc15750d7847610441b086f7055143563b882aaa1a718fc34587f30e02213441a50d1884e433e42988510e01433684f821b219707cc01550c989ae136413245138e56096a286c5130c4e1432863c4a70c021c7c26750c58eda1dac34550c38cb2078a860c9950e9f278c4be474d8e9e1b543a650bf8d3617cc10090bd92fe276c47050bb8d2a080436188df13c6265285cc5170a7d42de292858292eb08d411b829490e71af431f88730d1522ae4558974a16b19542dc84d5215642bc28885230e621d743d650b387fe064c0f146198c3e186443550b18d76135428e85b10af942be35c85b9215b13542c050ab89aa1ae42dc857ca153212443250a78a3a15423d9c76f055d1ec63d986ef0f61429647389e911a5428e435897991de26744f845af8ee61a2a210c4eb096216bc4ab89df12f1107e2108689083d42863b28780a13f06dc0f8821aa13b1e9c0894c158e321d7a5a7cc1516e610b45a74c15885e111460a509b865e16940638134a12f1adc0f39096a13328ac5138700a12f119c847509587fe078a849c6b10c861a3c3625091a126424464083e918ad424e58a8b0107ce2bea848c3ed07d63102847c1ad040d423634885a30a7d02ce35885ad0c961b22057c0af01661a2a75ec30b05f23af2845c6fb0dce014412b508982ce0d7a843c22d0485421638787171fd9) (ReplayFast.packedGroup 6 0x1441cc825b0e42095c47f82d911323be475289b70f8e2f1a1e3c2691d86086476c892904d23b0c1418ef7124a2274480822f04323b646b38d6b119a0e941fe83c70792144c45482f305ea016420c8417090a3ab477d80b7023215dc2bc868b0c7e1b2c11348cd84d23b0c49188990ab6086476c823505e60bd47568efb016e1dbc15582d904923a944668d691d612336466815f03fe00dc887c183221b070c200510b8f821d1a884c9d91375441e10c8ed905923be246dc9dd124522b645688daa20b3bec881c87d091d44063428556a1e714ac87950ff8ec61ca43c090f78dc626dc4ee89a0a1e717b42f790d7899e3bca845c06d0c7d3e0625384ce9deb01c431f49c18a560392454c2191db208d417a82f30bff3bec75680b70f65156e2ad85fe914722a44e0455b8ab6100c1b282191db208d477a81671d620e0c1bb8efd1dca1fc413488a306b93bd62ad840306ca086476c823513860d6c77e83791dca09a44514d0393ba23fa481c0a90a72340c14e48a3877a228c775489f913e240a4d5c6e3115226aa2adc55b0bff17fc76e4bc78f0614ac29c90c71de517fe1b283671dca0dbc1b88eb11dfa35a42ff8eeb06ca086476c8d671ad60d9c1b78ee51d6209a414183fd078e0f240288ec305ea0bcc77d8ead034217f62fe86010c7e1434370c4a900da15e439d84e08bff086476c82f11d8609a41b38ee48ab70d9410c8ed9046a1b84758805102ce156c84582570dd2422446782ab21ae02dc77582f71d59156e2ff8bc70ab63b926b4c1db0801359643e87ac978f1b847588365046a2f1c84487f121e52f1e2ff8219119f3b3c76c90e505d60f2c77545ff8dc23ac40b3805106ca08d42ff89c3178e0d6a2ffc24d04323b64208841d08360a7c1508eeb0bfe1fc477e8379119e3b922ffc16700a20d9411a90890bfe2f1e77e83791dca0ff40cb45ff846a4224775816700a2359c6b58bc7181e12ac34585ff033d303e380802b04c61c040158833180f06fc1f04bc784323b64467c26911470bc476146e186ca086476c86e11d9e228c16c8ea506ee07fc1c18ee51dfa09a476188cf12b71044494c2f11dd5233e3f882191db208d41ae83bd1dd6126c5b648af80420a7c1b048a3a1ee0d9411a82570022004c45183610dee0ab2451c23506ca095c451804d1d4a086476c84111dd607fc24d8b46914701347528219058e3b6244dc2350e421fc412b801306bd201e42b88188dc31b841bb8ee48dc30a6c2adc21904d2439210cc27b1dca156c758837704ce0862272c2d31df110360af8340854b0bf42728ece843310347618219054a1b84767479b914624a2370c2351dd6139618583091de90a9610c8eeb05fa3b0a10ccec3045e156c758840d04f63b9477c82191d9e0afc152802d009a01547528ef3081e07fc054870f0a72301c5e380d11dba22e40af83a9081622644918340854b139477e8ef904323b3c15f87650e423b0c117855b1d62103413d8ee5046a095c1c78edd02be0ea42058341124e227c486879b053908662728efd0e423b0c117855b1d62103413d8ee5046a0a9412b827f071e3bdc76e815f0752086405280b701623ab4752805f006e144c480889d1136249400686e1068908667588edd02be08bc6b38d6b05560a9c37c87730ede100c20b8efb0682249444e89010a260c3402c8ead005605ac31d82190af60462152cef9046a0044026805505563a94779840f0ede14e416982a51df5139676188cf09ca09fc77b44e589ca1dfe42e8ef889cb09ec77287070ab63ac4395877f0e96138c607880713ae228c4ad8747075e0eb43fd8f8109da139477944ed894e015439184ca89cb156c75884e3181e1c1c3fd8d691aca359c25184ad007e13b427284b50c422614457899321fe1034619877b1df143fe305868d0d561a8c3618d469f03156c758852b1f023bcc251803f09693e0613d8ee507563bac2ad8d67094e015439184cd0d52181c3278ef90f6e1ee477d887d1125303e2f685ef1de6274e25380550e4613323bfc27b1dca1c1c1d58eeb181e3b742ad8eb1046a26bc44e89b913a6201c40185ed0bde1b7c77984a700aa1c8c267852b1df21e1c3bf82d3057e1ee47528ecf1df602c450bc4110f65233e761822f0ab63ac4206827f1dee1c1c39588cf0bda17bc77984a700aa1c8c26784cd0a56138c3a589ad135e226444e88ff1372144c02f8ead142a1edc3ee8ef91df621743b1877e919f3b0c13f8ef70e5609ec77287070ff6156c7588d67142e3bcc25380550e46233c3a3874b0f6e138c26684cb0d52181c3278f8107e224e444e89d3100e43d642b88949f031edc77287fb093222544498eeb10ee2192467c707045e26b44d789b11132227445188ff119e274c49e8513100e0fc40008f80942f09fc77b872b04f63b94383822f0ab63ac401f8a170f6e1d1c4d689af1362226444e88a311fe233c4e9893d0a26201c1f88f81801211240c34a178ab63ac401f827f1dee1cac206822f1f02226447f851300be285a7c0c4a30e0e25544d689d1096a1d1c40387791df1309e4ee890a981f103413d8ee5075208bc3f5855b1d62057c1a28925113a24044918899135a09fc77b87070e56144c3a3805f0f6e285e7568a15828e0cea2adc55b1df127564ef89248ab7156c4ea8ea500a210341338ec3142a3b3c50b815101c5)) (q (ReplayFast.packedGroup 6 0x23dc4ec89bb11e627744858ef904323ae428991251dfa1c541568403153e08b43b2829d01563ab409f833b10ba1edc8505127801e043a892c23b07161fc41af4ecd8a563bcc7668ef6a24726444ae512183fe3ac41c481db033522a611d82191d720d941c088a906bd447668188f2a21b086475c870b210d144e48e85131df1153e26b85108a27059c10c8ac71d62004c01082ad08062a7c75c822d0e2243ec47b89d9137625042a78efd10ba115c0ff85131d49153e0b38219158e3ac41568359069e05740098021153e44342a7510f854a3b0a2a7c2191d7208b487d88f9138a234447b89d913761c4401e8185030617b40ff881b1d4a215c289c1510a060394767852b22290e1617e826f1d850ab654f82191d72153c11d851306ba1fc477e835b02ce3ac41c2891d045a1c5401e824711f22714468816902ba443c20081ff03863a9415681848a270efc76183bd1dd6153c11d85131dfa44744e1511f85123bda289c2191d720efc76183bd1dd60e9448e854f153e08ec511851306c244760109118a237012c0cb511985fa0c2c76787b31df528862a4868a8a271bdc10c8eb9045a23cc4ee88ff05123bdc289805f05fa3ab45108ecea21f24742a7823b04323ae4116835d06b61fc40ae81671dfa3ac438a803d070a091c47c89c511a2443a48ec2190efe3ae22a7c2191d72153c3bfc2cf1df1153e1c58efd07123ac454f823b0efe24742a78363077a0efc7758ec305fa3b3c16b911781620a9a2a7c2191d7208b438a8365007a091c47b89d91376008400981510a06039488b8ece855b00a4009802104323ae41168715007a091c47b89d91376359c6b585ed0bde3bcc1568ecf1df221743b2815113821e1a156c2d7055a43e43738771099e153c34551178a563be442e91158eca1e1a48ec91d1d49444e3998700923b0e2475881ff0efe086475c822d07163bf438a8365007a091c47c89c511a223d44ef89af153e08ec144826f07f23bdc76183630e56004c014815d030e17b42f78ef3123a1b9c88884cc923b17bc77985ed0e5607fc10c8eb9045a1c5401e824711ee276445d88f513be26bc48e80d10a561324888c4e30e95247605280a912390ab616b82ac924b1ee449250d184323ae438a87b70fba43423bfc36507123ac41c5877f1df943fe3dc90fea20f1364015477f8fd2086475c822d0e2a00f412388f9138a275c3bf8802a1a33bec77c885d12492a7e76c8a17153e0efc11d90d104ca1cf477d82ef1d9e104417c8eeaa1a301ac75682ed1d9e104417b8eea953f285c1df8a9f1db1431e11d86ef0dee099400d8362978f08ec5e34c1b83fe248a54fc23b153e2f1e00c802104ca1bc41b14a9f84762a7c132801b00d60d8c75686f705da247254fc6ef0e7a0abc77d82ef1d9d285e76c823b1d860bcc87282f505e23ab477d8eeb016e285a511c22d0e2a0e041204a21816e0aba492c7630f01248e053811f019924761578ece9133194431f489780a618040cf455b8eca1c443c043b180a6431a10cc3b11d9e086451188cf1dba102c5e382190762288c4678edd112e3b3c1d282691dca08c42ad891d0dbe0d0c4918899126e0fc248ecbc7153e09242ad8c43178e225c511825d04be08641d888cf1d9e3b641768ead153e0924125824d0ab608d4510891d015a306c868491d87623b3c10c8ed9112e09b477b8ef90e0a2f1c4928a9f049208c4883855b1d4a02a414e8b591216226448e89b70662031c3c14bc784323b6444b8269093e3b9254fc897178e444454f8eea9447225c1d88ecf04323b6411a8a22a2230ec4767821905d63b625e3cbc704323b6444b82691dca127c1d88ecf1dba102c128824f112e0ec4767910704323b6411a82ef05da3bec756873d00d644446094925924a225a888ca1321a235a60fc8c1b83ee00aa5e3c2191db2225c1348ee5093e441c2ad8c04953f0ec476782191db208d41e58a2385de0bb477d895b9d5a1cf4494c06b04c9225e1d8821921c921fe43f87ac87ab1bdc3d643c7912e00321d8c2191db20ec4772849f07aa441c10c8ed9078e02c405b8ea502b63ab408f8a9e878f0f1c761826d07aa441c10c8235124a0aac3b787e7183524961368ef704323b643e38ef88bfb01ac15586ef04c90f561d88ee50ab6086476c82d904923a9424f83d5016e17f21eac2191db20ec4772849f05b23a94124855b07aa17f6756815b023e2aaa1eac235078e3b0c2ad824904323b641d88ee5093e3be41368ef70f8e35ac6b3824d04960b6446683d50fce31521eac06b0e7a1dbc3d9826507aa1c041ab85fc919b3a9477c84a71de6103c29c8a228bfb1bf4428802b07af07dc21143d580d61cf413287b30ede104420c841707aa0f5c2428a2102321c0401585790ff205ac31f85fd03ba06821e3c2191db20ec412c8297078e1dbc1788eeb113b1cc43ea8d64881b08bc1d48342878f08642068ed8876308d41d88403113a1dbc15782691d8602dc1e348a98fe23bf21d8c89d07623b741348ec3078e09a476182191db208d405b895b0f650ec61348ec3113a0ec41e3489d84323b641348ec3081b0bd477d43c784323b641798eac876309a476183c707623bac1d2840c8d9727644a0440d90fa085424a43c7878e0a0c77b82691d861cac11791070ab6086476c8235068610341a086d90dbe1fac75880091dfa) (q (ReplayFast.packedGroup 6 0x3b9410c8eb906ea0ac411d845908aa07fc2018eb1055e0e44457438987a63b0c1808efb06660a9410c83d31d860e2417f8ead0536359c6b5887d11760b9405682150926043c209800f21ba43121e9c2b106660f4c39e88ff1df60c1c75643d38546070c15882a51dca086475c8375117a23d44ef893907a623cc4ee890b066a08ec116826500d63ab405583031dd60c1c77d910308060a743b08d6487a70a9477282191d720dd41d283cb07de126477542a38476133c76188cd00d614c41518ecf05620a9477282191d72359c6b58375117a23dc4ec894106660cd447f826507960f441e98eeb0932101c18284551df6215c3d788950af21b4431f48ff80d60a9477282191d720dd445e88f313ba242c378825f0e7a3bec3b483051dd623fc01090a091ff08ec10c8eb9045a0d8c201829d014a4282466c4cf1d8614c41518ecf1d5a0c0c1838eeb1df61cf419a8d64917b086475c822d1179133e1518ecf0712133c87848bd84821c4477c48bb913a0a52454c0b90aea201608780690c7d1fa64e289428eff059c1c889c28a630a8c76785311d4a1dfc76182fd1dd60c0477d880505fe3ab409f87e9090a08923f4c2150fd2124a402c2a31d9e1dfc76183011df60bf4775833305fe3ab410a84950fd31e9c08a477f854a3b9410c8eb90a623a941ba8ef90e220a8c76782b1045a09043b082b104323ae411688f313ba242c3f4829d08061dfa3f4c8f713b225041528ee504323ae41ba86ef056208ec05280ab1d5a01ac09f8265066a0f2c7758499060a101c22a8efb10ae4274447477f8ec2086475c822d053a101c77583cb218d14c615182190a27030417244cf828e14c21c2c21509190c26351860685470ac41528ee50476086475c822d05ae3be475283750e2200e412388f711f227644e289bb11a20c241c28eb103fe0a8c003836306ba0084009802902ba0e8c15781870dce1d842f684b50f0e215c40b44b58a5614e486b42a383fe086475c822d0e2200e41528ee506ea091c47c89c513ae23dc4ec88bb04761ba437b86fd0fd21fc41578efd0022029442e880521e60342003c2d71d4a3ac40ff82191d7208b41588ef90e2200e41528ee506ea091c47b89d9117608ec6b38d6b000e004401280a5054622bc06883a30a5614e4779871f099e132c38085f91066135c288863f0e6e1cc41e68ec31df60c2c775400785ae3a9475881ff054a3b9410c8eb9045a0ac477c871100720dd412388f313ba23fc47b89d9117608ec6b582af0f661b9c37787610ee23bec25a8857000e3bac2898ec307a6220c19a888e8a2708ec88c4007874a086475c8039045a0f2c761872d04b60c3402c80071d5a033408d90a0896b086475c822d0e2200e41528ee506ea091c47b89d9128226ec6b38d6b08b21e1c3c08925093214e43db8ef71dd63bcc1e683cf09f61d7a1c2c2a51dca086475c822d05623be438882d71d4a00e41ba8247061223dc4ec89bb04760e141c88efd10ba12d428945fb84760f2c1b190d90de20064132451390ba059c10c8eb9045a1c4401c82a51dca0dd412388f9138a275c6168198896b086475c87110022014c77985390f0e1d84157438582ce0ac477c82d71d4a0c2410c8eb9045a1c4401c82a51dca0dd412388f9138a275c11d836113861bdc3f48efd10ba20142f6819d00220aba184c2191d7208b43888039054a3b941ba824711f626444ae88f713b2250420184111dd6126422a845310ba07fc77e8eb10722059c0cb819b00a6144a156c0b705550a961c283bf1d860ef477582ad06aa0d5c1a483a5153e08ec10c8eb906121dfc17e8ecf04322b1c7588403096a23cc47b89dd13b223fc4a085fb1dfa0a94403c2d71df23a9442e81ff08ad17ee758840304323ae411682891dee1cac12d82a500b20b5c14f8ea5119a00ac0ff805708ae1c7c40344b584323ae4758803d221a447a1c4c2fd1dd50c261c283bf1d860ef4775823b054a086475c823b055a0e141a483c1077a0d541df8ec31df222a41c48ea500723bac17e8ecf11f626444ae87110786359c6b5829f06123ab445e85ed096a3bcc25380530bf6422c01548bd84323ae41c283a5059e22a447989dd077e3b0c1de8eeb11fe0bf476782ad053e08ec54f834906aa0e2475288f713b222ec8908c0b0a5614e477984a700a6133c264802b0e3622f2605c2191d7200e411680d1000e096c395911e9153086475c8385055a0d541a488a900720e2475248a984323ae41678711210d144e77985ed096b128c29c84b48713012c0ed8196870b086475c8ef9059e086475c83851d4a00e477c8513224a3bf438a82ad080608ec11688a910ba091c47b88f913b227144a089d708ae07fc8908eb10bda0e2484487e910090e1677c82191d72144c8928efd0e2a0ab42018a9f045a302c16b8ecf115221743b28ecd048e23cc47b89dd13b2242c4dd829d0f0e0e1405280ab0a563bac756813f01ca44a600790a1842a043a766cef9153e302c16b8ecf0eca144c8928efd1152086475c8715055a100c1168003053a24344ec88f70481302e77c8513224a3bf411d82191d723b340168041007a3bcc75884a70712422437487f71152217460588650d5a1aac2674ecd8a2622a410c8eb90a26449477e8715153e08b412388fb132225748508ecf0162054428180e90512013c0258ecca143) (ReplayFast.packedGroup 6 0xd24211497f8f3a1e84380495d8d6a25724bec9e913251d0635a874092c3239c103495d8d8a264c4f4874191ce279c3a0477f8c8e178c3bf493592a624d24adc99b133a253a4a1c16d073524a64c9892593d2279a48ec34907b9242e35a882908d221aa47fc993212523de35a8829090221aa477c64b0d89237e3c8886c919f135428848cd8d6e11840f78206917b25f44f189609177276c4bf489d8bc6190c2fa8807a182424a3bfc5f503961da64be89e311a91d06103861f10d51cfe4be89e311d11b7e4ce88ee8d97116c10345ff93c6237a2fdc075026d156e473855593d22522272c1b510620f7225ac5270d15090e0208242893b1aa425b8604880f149485543f7816234221e8c7410e7e18fa1c4c76f0f590c0e37b86fb02d20d82159c0b101c50a9646d88f281db08b41a08005048d029609f80e2800f001c50b80a5000e0a9411d821901da3bac1e590c7178e0acc1578ead1d9e0c1c77d889d05310ace151829881db001c76c80ed05d63b3a076c0a5000e3b6411d82f905ee17fa052c2a51dca086475c80071db208ec0528eeb093a0dd416180ed11ea277c49c82f105f20bdc7618efb1d5a1cf40358265074a0fc2151c737125103b61528ee504323ae41ba88bc814b100c0038ed908223b3c05282ef1df502961528ee504323ae41ba80071db23b3c15988bd11e6277448582a3000e3b6410c8eb91d9e0acc11d822d053a02ac87288cf12b5001e1528ee504323ae41ba82191d720294752803901da08b4003840308221394767823f015223cc4ee890b053a0a8e3b28ef8800f001c1518ece800f03b4003823b054e0aa401080b70ede17ec7568efb061a3b0a151c91d117a23dc4ec89bb11e6277448580a51d4a001c10c8eb9045a02a418190d10fba0a8c77e8efb0a621da4758829d03fe10c45a3430381da001c19d81471d5a0bfc1838ec31df60f2c863887d0e7a1eb2151c2191d721edc2ad8ef8814b247411d8007014a445c7678ef901da08ec1518019015a0e22151c007054603b41e880a501da0bfc761830707964412151c76504323ae438880a5054622f447b89d9137623cc4ee890b000e08b429587870f061edc50a8ead01560a74218843d168d02960768007054a3b9410c8eb9045a100c2088ecf06ea0ae445e88f311ee27744ec890b13763be43888765053a02940558ead027e0c0c29587830f6e0cea1e8c3031d590e26756830705fe3bec761873d07960992181c13f2252039a076c91d060503a6074801101d90c1636588f686070e247678eeb000e0c0c1828ead1df6051c3ee833a87130f447758007054a3b9411d82191d7235ac20e8375093230141a48c0d07563b0c23f8c1f07a63bec441830f0e7e0e221e9c73d0ede155413243d19dd6001c1528ee5047608646b583d3052a126448e8c131426101c76782a9054e431c00c8011016e11dc1e890cd17890f4e003823b04e6443a1c4c9291d590a8e1528ee504323ae41bd837d1d6214c477e400785460ac41528ee50476086475c822d1ace35ac1ba83891d9e0b5c77c8ea50e2200e412388f713b226ec4a083d31df61d8c0038efd10ba24943c38ef70a5614e477984a70e361b7c201880708b207fc758816700a6074425a877f03260fda403c2a51dca359c6b584991dd61ddc3bf81b1079a12323bfc71b094e13ec26384cb0ca6014c0f147778e661fd41e7887b10691b7e10c8eb907123b3c77c871107a63bec11682b1054a3b941ba82d71d4a00e412388f713b226ec0038efd10ba249477b87630f0e14e4779871b094e14ac4a082a30476359c6b5880708aa3ac424c816700a63bac25a84cb082207440c984fb07ef1fd41b04007800e100c1fb40078fe2086475c822d05620a94772837507123b3c77c871105ae3a9401c824711f2271446882a3038608ec2988eb1000e07fc36f43f78eee086475c822d05620a94772837507123b3c77c871105ae3a9401c824711ee27644a083f708ae12640ff8eeb1d62104429847778fe2086475c822d05620a94772837507123b3c77c871105ae3a9401c824711f2271446882a3038608ec3bf83f70932112477584110eed1dfe3f882191d7208b415882a51dca0dd41c48ecf1df21c4416b8ea50072091c47c89c511a20a8c0e1823b080610f43bbc5311d62001c36fc18302ba0d8a298c23b0efd0fde3f882a51dca0e2476782191d7208b415883751df21c4416b8ea50072091c47b89d9128223d44ef89390546070c11d845303fe3ac40b3839106be0e941f743d3854a3b941c48ecf04323ae411682b106ea3be438882d71d4a00e412388f713b2250415181c30ede1b7c1fb8efd0fe214c420184111dd612641e9845310ae07fc75887dd072231543bc8c4d081e133e38f881887ef086475c822d054a3b941ba87110072091c47b89d9137623d44ef893910ba1e043db82a51dca086475c83751ad6133c775849907ed1b7e1c48ecf0ede0a9477282191d7208b415883751df21c4416b8ea50072091c47c89c513ae35ac36f87dd099e3bac24c87771dfa2174401477785620e247678ef905ae3a941528ee504323ae411683750e2200e412388f713b225041e987770a62100c22981ff1d620e4462a45318fe20e24767823b055e008445783630722001a267c76f0476104443e82af0f5a1ec405b80bd0e7615f21e9c7f1054a)))) (q (q (ReplayFast.packedGroup 6 0x45c4c986c8a167145c2af50a18d2a45f2767c34907b13ab602984ca9ad714742be49e98f2211fc43749e384a2093c7c049df89aa14224eec045009218124edc4d50a1527660dc802a92071c3c4814421894610824e5c6b11d9d27163588eac93371ac44cd49b98d7e43324dac5e3217d26a635890ba92c3192c4b0489d8d1e22724d3c5bb1ad5268e35d90a084871c5c12145fd847217f21e9c23907a522be01188ae934308b487d499d8ca642ca104c6b704111b2635886c8868b08cc1a2434384660d0a1a3c233068d0d061198340853b08c414e44b1894612c2259c4a3096509061168240848f08b412345618d6615822fac5e30be917c62f185f08bef178c2fb46c78d621b1a435c6b510d5081635b820484171adc105486d8d6a21b2434c6b510d121c635a88708acf1acc2b345658d6615922afc6b30abd158e3598562848b08b4122423f845a08fa464c99d1191238e4ce88e2916b276445a493b93b224ea4c5c9df1315255e4ef895691eb277c47a499193be26e24b4c9cb12d1231e4e588c69143276c450498793c6261a4b3c9e312cd26264f48988922b27a448a4947928e26d24afc94712bd22de4c888b6927b271449e48d1938a23424c7c9dd131d0f1e4ee83c68dc7269c371498f93421b8a4c6c9a90dc5262e4d186e28cdb263c3364989931619b24c3c98d0cd918864c486209143261c310400d914200328c0c72b04b708bc12d517f835a081e35b8206a2fb192c361c6b10d8545ee20882a90dee0a9c0108360981719443548c0a90df1ad443746038d56180a151c23705450ab611c82ac87ef08e41fb4ad58e422b524e1c23b1385226e1c7889aa19308dc86450d58e7a436a85bc23921a93b7635d90b68f6708e43d94257846a095a263c4a7098d133625384cc8ff317a43fc416b8bd605aa132c23704c90a9e11c82a68c17179430546058bca1812304c5e50c1114a625585288993129c26444cb894e132a2bec6bb0af9138625484e0855f08e415742a984720aa2155c239055515fe35d857e8af71aec2bd45818d7616022c1c6bb0b05220e35e88829d73086475c4007800e3b721b0c23b06c10d8e11d836286bf08ec1af435b84760d6a1aec23b06b9422611d9088a26312148984c4d9056313287cc23921f1427e35f909e84371afc10d517989ae18fa8bbc4d50b7a14428bac51d0aad180e2f2880f0c0545ce35d84d50c7d45c623f83daa2df12140de83dca21314540608556a1e317bc7264959a212256250bc1e7142d25ae4ce896a917b22f427948ef8d6223ba473c9e911ce43c2362c6b10d8945b60f390f0a2d714748b4c6a50b6615428b3c71f102d45963608890a2c71adc0d28206a2c31554250515f908e211438049638cee1a24432495393b6258a472c95311c945762178c1693cf27a435a89e710d5249e4ec8926a2b7210423c88df8d6a237a8acc8410d6a11d4414886a92bb2574308860f2145432e0f890ca983f1afc26a85bd183d436632990d8a25f210435a912ea2af037401545f38bc617ca3bfc1770efd448635b9120a2ab25bc460512b8d3e44aa8a9c4af09e5454633b8864914b00344c888a489cb121c2724efd8d2a079c35b8efca1b3204c86c514f883e07e4684c2391a1145360d281ca8c0f179435586068d971adc411861f0d960f72847c6b70902423a8a5c5e302da17d2878c6b721e135ae26a8d6a9197254c465496f93d225ba8a4c84913ad073e02180e2838f073c30881c6a28f24bc4a4514591ae252a605c5e51815450e063858d026912762f2849ca283013c07149c993962722272c34909c9180e25e86029a2f20c468b8c2ca27f252425050f38c8e43ca86cc5e50d56436248dc953123544f62dd90ac922f272c48b513b8d5a2192272c3fb09c944e62f290d8a26f1ee43df90669a2f213c24381f51a2e44c2851c6b5214544d6899839f101a20543805133832a063401551318d7e06f40fa821aa25f11e4435512d8d562192895c0c70401439628e868a87b71ac4349883921c90f661ec863d07b5428e8518206a25319d433b8422a24b221c2495121840e24762ad84a0811f121c48e4085811e0214015511f8bc612bc2f8492f93d224ba4c2c9e9130a188288cc82b105e1c0222bc93f08ad445e4ad84a0a21f19ac47b46078ca6181a4a8c95312a144364f78973939625ca882c079039943ce0bb81ca942f1adc2408a16a1e311f484750e590d624a43624d179a2e109286cc1930c0d435e35a848311bd43461a483dea18f17a434550a5815e00aa850c5c30b01427641c88f69df301e40e44ec38d6a20a477c4a1790723b0c84748ef8d2a23ba4cdc949129e27a44ce88e71336285c103508b8f221f42184c5e506113bf647781a5133e081c478c95311e13be623f886a9de70edc498c9db12613b3e34a864b11de072c766c99711af276c46b474193d21d02761c97911ed3ac631088d313d22612756c949129e27a44ce88e71336081c33086c48aab15544f34d6b8f4a15ea4b0c6b103de1b0c4c989e9034a11dc4b0497d92fa239a62ac84d10961c02626c5e910961fe2616c6bd109e12244414c1f821215f2609c5e50d52181a606c5e50c0d302e25b8602980b14742a94bc78bca180a5e2c99d13352d1e85281ca958f0fac2504a9f8d6e03d41054a178c221b1250ac3270941284e1a4841e93af) (q (ReplayFast.packedGroup 6 0x154302533384ca20bc39e8882a55312dc97443b9a5521b12117c22f04660ee222cc4591329488e91188e8a66323a4063869f24454cbe333855ea657193c35193290fe24224995532d8c9e1a8c94ccbc725323032995c8190e3e1812994cc0d178e059c94cc053032d423e2409299211d4c9e2ea875d0a214c961e88264a647031c2cf8132a643427c98f821b13721a1c26e857ca63f18ec0dd857d263b1494015531b906a1ccc288449d8ca2127298cc1ff1e4d4c5e025804f0c094c56048808700554c4e05681129d9b3b3487953118c961b12987c749261b251c47e530b8d0a1542984c62b0c76143a983d29b22fd4c1626e81070af94c0e37b881ca5d3027c974530190520f6a97fc801113946ce34791b2a4eb49d4258518f83e2463a97ec8b713654bee0f8868aa5f315c42ee49cb834e272a97bc04301c94bd62c492f38a2e158a933c65524cd4bc64248422a5df1e3c43752c981ea0ca409a51b1834e4b228d3c1bb234d460e2ce8517230646c25a3c1770c8e079c5a352ed86da3e6a696c7931a591dfe34d81a70efd4bae0f391629f5720047d54b47835a2d1c8bf52e98eba175428652e7a5ce0b0c15c82cd1e354b9e9738f0d057a3ed2973c2b5058e3c2a0e0c16303814b96378881ca5c70144970c72104ad4b7e96e848308f22f3a96ec47d08e211fc5ed52db834a2d1c8b152d98cbe1b1296bc86f12521b0a96ac1ad034e2bca969c65b0e6b1cd4399863ea5a31a3c2fa52cf9642192c69b445992ce150a182c30508b1279e4f386c2892f1afc35e8496a59b069c0e552cb895e17ca964c1a517a54b1e1508700a58b26ac47e4ef390523bcc4f652c389aa16ec28852c18b5a1b1a952d2a50a114aae0ba92aaa51f06b494749e793ce264a0d0c6ad0aa1066e0d08013033526a62d180c713514afe0bb89caa57b48bc2b252bb8e6e09928c4c48323114ae64e3908aa56f0134071508b8652422a95ac0b700554ace046802a8bfb02dc2fe52b18e8a0c743e952af861e1f32956c4e71309239e4738992a5570fa40e552a9a3da264a953c5b50afd4a960248f80a54712ac34552a181fe081254fc483153d4a7e34786c2a53b1e942bd529b92fa424a94cc97910dd4a5e19480f5026d45c64149170a52b20e476152938c7a086a948c7310e321c02947c47d153d4a363b980bd05554a2e0f7928988ee0822887c93312621b7c4f6910ea29307d48a4528783de11ec420895ca50b013412b5283811a026401552818eaa1d6c380527f834e304293ec98d224612c293dc34924f3213c211522781ee489c2b1527783de11dc8b1527592be23f2939c7a90f4e1c02847c1e7211d49c60f38206a4df138431f5197835a465a4f0c9e110bd48b69168204a4db3ccc1be8f109e7f12bc79f526b81ea0822934c0a10ba21d7432b92670a1a0ec491a52678eba17442885265978a1b12931c7ef1031498605680e2a4bf213c441525d8c72144292dc7351829496626a857aa4af06d486152558cce150a929cbc50d8d494628b8988a49f013c264524d8d0e155a925c04f24931c7c266524789a642ca922c68f0c86166c25791aaa487041c01551b3a36617d2920c06b04c948fe07c8560a42b4854432523d8b6a429a91dc487110548e64be86c2a1ef43dc3c3523786ae1fe291ac6270c76078a919c829234920862698820a4631c8c7c050e9873643a41d1522f92e62662916c61d0ac148ae2c490b2a4531724285815b0976035c01552278cd20812912c0650521488e2ff82009d9b3b3485052218d0a219290fc4ad0a7d487602784caa437137c87051e1a3c227ba90cc9eb0e9e17d290bc5bb239d43ee87d85f4a42b1a142ac52138da608aa908c0490145483e418848b1105465e0f79196a41b0184051520b8146482600d8196a40f27b40d388a0a40b25cc4765203a2be1a2a900c7fb229547fe0248043081d47f62a8804f099945062a880ad228147ee34f85ff12ce0804334853ea3f3147c2a8434d905a0d343fc51f78cce21a28fac66b10d547ce05780e6a3e302648f7c4bf0a1547b608b8925221f443c84751eb8e0247a6291879f0af5479e0fa83492262108c20f8853055947963b187050e921e0c8f1c991135d47864b98562a3bf107434551dd83ea086a8edc021032d47660218552a33f1bc440b41b98372467a8ebc96f0ac9475605b8d08a37f12048df88f6a3a71e6443751d1a18a15dc29451cf89aa15f28e6c8431125472e0d383e90399470e3fd91c2a39314842a951c789a615824c5c747131626ba8e2c329026d470e25685f0a383147c34549d9837e27628dfc9f1237b1b7c10551bb89063bf28dcc1a503ce0812860d0c10be146de34a86c503ce46d64c98117040946ce3a789950d8946c625785f30a7a25a44c051af81de158a8d6c565221a21b28d5c5f30e9e265436148bd8d2e12bc45e85f2a35322ac4e651a7836e00aa8d2c83910d5468e3bc87cea343192c364519f869605aa8cec71f0995001e1b38006a33714742bd51998f1603bc269856490431e4c2b2481b90421ba440d5197908211cc85151958a2e15828c9c6690ac1464636190c10be9463e0db816aa31b1cf4132518b914a26328c4d1630dbe27c48c3c79110dd461638d84caa3071ee42af517d8eba143287dc769039143360a180911371301e12e8c06a17f01543918256a177) (ReplayFast.packedGroup 6 0x11bc2348463179d357e19b8be09ab319f433d86350d7a18dc35f8d5588460f7c24a49218cf619bc43293b6923f20e44ae426384c60f7a33cc189044d1766347928688eb120423a8bd68a0f124c1ee447388e632a21d8c6bd0d7e11b4235845f17b50cc612483b1063a0b9c1d885d90a0e1aec35e86bf0662046c0918d91022a4eec6e443318762141c124867900ea0c7419893bf277a0a4a446c05d04b50cc615883b10bb2141c1b28d7b006608fc47a891f049219e447e88a311f21fa418e8e970e22248419887b70f923a2474b83650d761af435c888d10ae115420193770ec21e1c29581530bb92f8635e86b91125248635e86b90d7e126c24f8e751cce1c9e6f584948cf30c7416f450787620c7412482df0bb20ec418e8d7b04920ac41b286bb0d720b9c0588d6f11e623f447a8d0311b6251c48f87271ae63a5c33c8dc905e60bdc70d8e7512422f843db87c70f923a4c7448507029e177a5f0c6bb0d7e0cc407a89c181f22f82490c6bd0d7e127c24a83c51ccd1c9e05886bb0d7e4efc3938d5905e64ebc6aa47278f661dbc35d86bd0f6a1c9c3d887b7277e4ef433c89211c2e384c38887469243100c1b282f305e236e42088db31242096c004834092431af435f8dee8cf31aec35f811980c204622ecc3b11af60ac41b286791242357c2ec89c09adf08b4121823f0482288c01e870b1add2706058836505ea0bec17c8d951b1a35546e280430f7a1c443b183310482046c47e88a313821e0a6c6c6bb0d7e04549d1813b1ab117661b2892105621aec35f82f505f60be46ca85d9022a046c0a08d8d06611766019823f11fa228c35d86b91b8a1ef4388876306621e0c08d8d910a5617642ee84e30fc235fc6e04d958d7a1afc9d48da91b72127c24a83c51b6d364635d86bf023604bc6df4d8d8f861ef47424d5f8762357c33c4d7f8e161f04394930f048135de3e087290e91357e35d86bf05de0bd417d8e071b5a01ac0568118924308b415889211832379233cc3b1063a092416e82f505f635fc9d18d76876335ec12482b106ca18cc31a86bd0d7218dc35f86251d1e357c73d88f311fa340c4518d8d05ae366c6c587111b2e35fc9df8d9d0ec612541e583c507360e744498d9b0cf219bc3db87e50f0636542ab8533076236426cbc2d70d7a1afc6d28d7700be0c346ce93bd1b2e46046f7c3a50929369616b86bb0d7a1afc05b811502320cdc02c84950f620e946ce872d04b536366af8e8f0d761afc6c28d8d1c4e4b7c73a83071bde36e26c2c6bd0d7e369424a4d5f84920b7c7478d851af60ac41b28e490e22090447d88b711e6236c71f83650d7a1ae435f849509260e9420184111c6e0d0400280090452089c08d814b038601ec6af4e9b8d7a1afc2494e8f8cfa19ec22d8e8f08460d2435e8e9b275a120c2358c84a75b3a6c35e86bf17aa11b45e84e9b8d7a1afc23f847d08ca2faa747c6bd1d1e3a6c9d6846b19514eb62418e9b9d1e1af435f8bdb08da2f5a747c4790d7a11dc35f845f17d539ee11682b11bcb090c11f8241006600f438587151adf1c447478d6f1bca3a6c73d86010a094b7e35d86bd0fba1ec26f7c13f022937ae1fd82269b4b4eb42494d7b849237ac6bd8def0d721afc1148151027a37cc1768da49c071af435f92de9bd709246bd82d71be637ac9d18da5277e0bec70153bf8d761af49d54deb85ae1aec35f8deb275e36926f5cdeb05e637ca9d5c76f27554ef635d86bd0ede1cc43da53bb8fb61ec29dcc0b70f654ede35e86b911214ed635e86bf09294e9631b862503c64e929d9c3992763078c11353af827a04529d6c67d0cf64eb26dfc1151b7d4a7e321929ea75b0d2421353ab8e7a1ed29d4c6b90d7e04f411453a78d721afc11449098e92251c48453a58d721afc11353a38d761afc7d5c0b700d604621dac17f1f550ece1da861f076507060e981c0a7430e74300839aa73f00cc843539d8e224e6487e8782a7371ca4385930f273300e484353978daa1b6c3c14f99a72e3e641bf8fc4a72f0dbc1b68f7aa72b1e64436539389a6163c2b053918f2616542b1538f8fe20d7a99dc04302764cea9c6c7a309b615ea9c5c6a90a3a16d49c4c4c10aa1480e35692028a0b141438d804909994e1e324858f0d854e160b280b500553fc617d830d1fe14e0e32486c8a1ff1c1487f53818b860cdc3f3537f80d64cca9bec60d0c3a1b0c4be8206a6f748bc2af537993de27c44b98bc50abe1834361537785520abc05882e6881b1fac206537585b201340755363946a27e45358a5f14e6281c9b18a6ea6e727244cc5371802a008c0715127a24e03929b7c721072a20729b6c01301c94dae15e82b91e213c7e78f82cd1f714da61d1936782ce0d8a9b2d365057a0b347dd53659e420ae478953638b42069c7665361802200840cc535f801e006c0cc535d8d163cf610680b5021d3c7678e9013057a3cf278ec2bf05a63c729adc25110220e729acc01d003e44629abc003053946463219190a6ab232c4cf5353818e04e29a8c76f05514d3e044802a867f2d7c5ba833f16d54d36057931701c54d2e025819ea4831cf492047338e6620d29a4c509051a142a9a3c5630cba1b0a961c75d25854d1634886c2a687218434553418d221684361533f821a042c015533d809e4cee05680e4a67302c40725337846e08d4149533580a2))) (q (ReplayFast.packedGroup 6 0x1df63be885ea79b094c1735225a44a028a9e5c79926f14f2626a8d8ca183166c25790c10d854f1e26a91731b1a27629e2c721103143ae35e884f21d610929e1c5e10af501960328264a6071b9c98153c1846a0e6a6b7c4ef027131e6335820897b7119c2308c7888c735bc2318bdaa3531e4c9df91a90f9d4efe3c992f2a77b003c008810ea77719542dc88ce923b03d4235891d04154ede9028560a76b05b43fd83a2a28f12848a383b6a07f1b4c81f52558cbe49529d9c83309b64382959c6550b721354284851100924aca9d8c6d3205925ae4b589cca5630a3c9588294a75f3f0415c90088f83391c74687c11d294eb61fc8249051d4ea625485e70c7d4e963bd87cea7471af42f286ab108602ba9cec0d501b600aa4f1c9e305314dd614184ff00ad4dae1a7932e9e633cc42f78f04a65f06bc0b5531d836601ca987c23b046e0f7a971c62f0bd20d841ef5031a06640d42999030a5bf1364039446388c2118a96ec5110a161c6c7c04db79b6e36d431f40838bc61a5c4c340818102000404152cb90de443497952ab87460e6c3f88362a39f16f48e7527b906220ac1af4bd58d2e4b2a231c45d08c62f52168c2d1273947c634a83b8a3a7069c9554e978ce63a5a8dfc1ad237d11d62348474881b0dac20649e9905227a28c8c68f2321474632891f0a357121c93d4aa58e3e2a928d1c8391215070603181c0a32f02c49ba5149816e0a9a4d3c4852291090e35e89a6845b08b412151838fea1bdc37887af0fee220a8b4c6430d1e46aa610c64f1841417e1cc92e28c071944301504586a231327eac78f265e21b27e6c83908de257244cc5810afe137498e483b8bca226230bc1170d6e20ec46681ef0c2e262278fc68b1d2f02e48e8408f9062023a749c06709fa1382490c9210745380e2d185451c064a7a747c1f50d7e2124356868a9d0b01e48e24e7b9cf60de41c08fd29cf7417c1ba8fee9ceb129c25591689ce3193c3518bc69c9312ac37c84a90de6170472445d3894e12a432a85d3013e142a733c5c91bfd397625386fd0dd6194c3028bc703262062724c7ad0af538fe3d685829c774dac78f447b88f638de4358e278c3e081a0d0c5cf0341386e07a8efe9c2f08f41679364882f105c3454e13906a18fa703d37705bd37ae35e85e7095229664188dea94ab16d40d04a5394a616242cd8a5494a729642c78a528343129c25581a088b31a442c4851708b24a7a701c969133137fe25384a9013a19642854df38b8612ac254929c9bd706d431f4de5837a0f826d9cdb306ce0db47ea4db39f9a0dd48224d9184920e726c6c1030a4a15f245ec4d30d3e193425781770be622f44bd896f230530be2d291a293bf16ec4ef4c218d461812552c60109992a8e398876b0e0124a6477892922b12a8635d86b915422a8c617859318452a8e2cb85a918412a8635d86b9154a2a8c2c78aa0923f079c48f4d858d8e25f41044d7b91e227cc8e9492187361fc440b449189220b0c6c244919af637ca198cdb30662046460e8491124237cc6c2c2cf1c9124861988119183a12444908d7b859237fa490c33102320b0c60e44918d721afc6bd892109224e92490c399124119f66188799187519e61c6842284f333f43cc8ce68233046433c86f91b220cc433e867b04f20aac21342799b1a09e46f28d910d7a1afc6f741199b1a09e46f281190162361233cc6791b1a09e46f28d911bd6046435c86370d7e18949d3814b027a380c015804b2761380e31986bd0c6e1afc039825d092919e66c8867d0d7218dc35f834f0cf205aa6f5c67d0cf6376e11d8239084d37263ba87009b8b0d3c0b54dafa61a1d1a6d6c4a10aaa21ba6cac9c50941364635e86bf0926364213cc2790231364635c86bf1af6046435c86bf1bca362e0a882288e4f02c4153427982a24e9a08cc7271b1a09e46d98d8b1b5a4e946e4867d0cf61af435f8119071a3a6c21393a31b22125208cc1191b09362e6db849f1b5d1c9e6c682791b2a4e9c0a384991b6d19be1e284948c6b051c08a43b18fd60d1a13cc6bd0d72224413c8727066219f433d86b90d7e19bc11383fb03b60ec4211838b10c90ec631986350c6e18941d88d8b1bb607fc5a982d31ce11c9e35e86b90d7e1c9a6cdc8b5121935660f7916289231ae435f8dc5045109e66d98deb01de09e45f093a71ab212443f0828502b512465f093a70c6a1af435c86370d7e1894490838f07320f7c24882271c26366a6accbe1274e1ae431b86bf0c4a4ed41e5826d1ab21f9c0ab93b31241356635e86bf1c26124a13cc6bd0d7e380c9d38be11c0e055c35e86bf09262f8470987e704f23562709c67b0cfa109c9df8d589c0f056c3f082989c073a6c6f7c349092937ae6d98de59b2a36cc6e4ce3f093e39726e2c09b044d36fe6df88fa9b8314dc5a54db39b664e9a6dfc8b700f536e645b88fa9b670ce45f04c1b806e306a6d6c143274d0ec635e86bf076111ce2398bea9b5311ec63943b1a5ba380c1d88c849b2318d431b83e107be36446c24da58682249c4dd42a586820a941234d9d870e108a6cdc7e702ae078a08cc0b70231365e08e805b00f5357e414919682331aec35f93a302320a3a198c249066203046af82e69b2b126c24c8e3a9b231af435f84110925357e6af93a69b1b1ae435f8d7b87fe089a665c649199535ce1fc83dc9adf) (q (ReplayFast.packedGroup 6 0x188c2f595450055141e0da83fd0a0d5516044945caa87171c2a855418bd22072a9fc73d21aa1c0428e88650e3e1562997c355265d4f0611d93c0aa7b022c861553b8b6e488628e857e8c03103c2ab8601244154e634785f0aa6f17ac2f48362aa6b1474a408582aa6714742da8556aa630284861552f80ea078aa96cbc50d9154ae3ae8508a54f147495354478bca1aec28e85b5271a511a872c6bb21c954a62618604aa4f255c4d7522781ee489aa92c51d0b62155a913d2270c3a1592944c1ef2511548e28e85b124b1548603c8136aa3f1aec9c690c6aa3b082418b891711d9511e9c59446a18f1c0486790c6aa371984361522d8a2e03dc916534791da045c4b98993268d4a7628e85b525394a2607a9288aa33147412155178b864a72a8ac4db1345239e47386c2a9ef169ca7b55138872328aa88c5951991429631881b32149543e26d863eaa1b014c28553798d224de2627cc4f086a327aa85d22f0d85542621c8c1caa0f05dc2fa550588ee31caa81c0df296d540600a8027032d53fe0b68200a9fb14bc04154fb8d5a172404f8c0b096e202428691f92501228633188a08c173034305865109d953e62d385a1198d53de2c78ce4a9eb50444ba54f380a2067aa78c711048148ee418923a954b014c55254ef84ba01caa76c94f178a4e0a8a7c831229d53ae2578b68a9d3169c36454e78d5a42a222bc8db08ad26f63f489bca9cb1b0444954e38c0a4674606522b89a64e0c4c9896f24554996932894ea9c31ab406f948ca6d706249b554df835a119c10554dd8b7a142aa6dc659032212faa6cc1b51062121ca6b925f0d7a21242f286ab0ca637ac31f8d690e7613842b9868aa9af08ec11b83e297b711bc5ed54d5a6e61f42a69c813061153461998d08a99f0fe492054cd83ce05d496d54cb901248daa64c25d25bd531e11d8239083d44b6409912ca98b079ca3b54c388d62852a38c1a528e1530619b82e6a97f1aec28e938b271a433c34593051ad152f62418208a97720c4243925f07c6435421454b980960662a41c4872905453e24391ab0692453c92f54b784920ccc17354b58c7218a43ae941ca9671b0444a4d6b8b6e35aaa58c5d50a2152be4188487295d487e28b921ea95f25fc92f54ada23218faa55c793062d52a6261855293c7027c3ae92e90672278aa53c80d0699529628a8556997b01840154b03834a06b45814cb7818e12bc4da4caf995e32f465b4adb95b62b2c2578ad2a9471fec6c8536b83ee4daaa50c299051e06cc95d549f8a96493aa4ec467035a44824c7c98f13a1526e6808136a85b50b4104549990ce2242a4bc5cf081d52562728890a9270c9409b54918fba220a42dc85b130d523e40687f8a91b14742db8556a9170a7c2134ae784922b9aa44c2490675023e1fc808ea90f01ac0875485a62e039225fc4bf13ba4c5c99a8056a48f161c9235483869246ac20f82391ad15206316868aa7a719a49e9547f9ad21a2aa3ec4c11ce151ee33086c4a4c7206c34286752712498aa3cc6930d894dee33384d30b1e4dea5bbc44116ed51de23583272241133e30284cf181951d62358208a8e71b8431f547183ce11ac10351958b124652a37c7a528bd36a62408da8a8db232c4c1546b87fe4feaa34c75d05314fb60d993eca8cf5134345546581424b0aa31c83322f1039e16c80e6a8c327740f1545f9062121c92f545d836a0ff40f1545ba4be0fdc2125459a20e18faa2bc4d50b7a4b72a2ac1b501420ff486154539022202c38054518a464462a27c4d50b72195495285090e3e2192195c32b2749513642790eb084a512e3b98528a173163485c5449864a04d2a23d0cf0d1551161a48d90a8871b943d743098c9e0c22a20c65509aa16e428551078952441aa1fc59f027125b6465896ca87b230409b543b81ea0ca4a1cc8c1026950de1fc8c06a86b193c98b93f0a54b16e426a8655254a4eea65ec4af197950ce4a584a0a8631d1414a542f8ef6150aa16cd01026950ae3698ea4a853170498254278eba1f9a006c00d11a2060a9f5c3f904920ccc9f54def884e37bc2125425901e303248ec3251239508e4078864a84316f4856541f8b1603fc9df541d813e1442a0dc7a527a1506600d825d037e270c1f1541786fe3f5aa0ac73d052d504e37986fd106a4ea2a08c6ed0dea1d7aa07c6eb0de61d7aa06c7350ebd0a8e14782a3053138fe37984a90df212ac71f540b8b061f6c2be5409815a5012a03c1b507c15016030810ea8070f841ec882d06c15006492886ea463015491853ffa21e12041db53fd82da4fee12483a2a6d34da41ce53f98dce1ba442a53f782ce0d829fad05f09da39c29f9d04305863fba9f8c64f0612467461053ef817a0aba9f6c4d910754fae043825d051d1cde14c92810e6d151611d8355181d15062a0865d0a8940961b790248e6f0a6414787371829461627f91848fdf1fbc42a53e989b2023428753e78dce1bdc40c53e581ee15829f1c6e70dee205a9f0c3cb06c50196148806505314f7e38f804f1f010f361e783cd0c7d1896312868aa7bb1fc49e253db8f1630ba9bcc5170b121e649bc886ea7b3136428852438b124d12073c0b101cd040e0819242a7af0a7c21253d5980e00aa9e9c61d0acd4f462e1857ea79f1aec26a883aa44b489414c53c790363e8a309c6130ac11bfe41686ff278d) (ReplayFast.packedGroup 6 0x586e11d8239085158662f4836089e714f43dc84f2ac2f12bc6565615957e0ca467b5613864a2b7ab07d60f1799584605c8112ac1f30044008bf6979f11ac232845f179d15a62b4868a94b31af452c560d90f618fab05ccfb19de200462b55498c7e4314aa450a5835e42922b4d0c50ad214a2a0bc7e506753dee7bd8383282d3f161c08fc4ac130dc47eb56078116025c9ebc02b1ad24f5aa93c79f24b147862cc95388967085431a42a580621c1c27785ef0966549c3a540ed81da243414e800300160a92076cc19124e03b288ec033111a44748434fe3a3c23f9c3878fe2a3c31c5c388907290d31e6407c91e110d1557e04a818f049e557ab02c5a10d8d580e0cf81e291bf20e446f56018c36159aaffce27129157f61a494a2a383470438055fb8b6648828fad5b7132527164a489c51336249430791f4abf31e447135293a526220a488c8a5122142563188623212957de4ee94e2abeb1a8c4ee93f0a68b0364070802aa4a316249a29251132557cea63884f106210946038d68a4fb128c93e5509885e5422af8c87d0f6157be29387750d1202fa6e4c5e70bd219fc3408dc8abdb1c6c26655eb8a6613ac25855e989fe131a9b2c2cf13413f3e3b2829c9f3f3f3c1bf838106da3e7a7e7d36506de0e0c7e753659ef20dc47c14f0ba6ca0b4c15f8f0aabcf1fb43fa83a0abcb1c2c12255e387520d1299dd33d2676142aaf0c6d320d1577e0de95a30d12086a966c3eb259957760d6820aa20b193488255db8cb2441c015808b0a1546a63bc8327235157660309312a9b703dca9c9438a45b25bc08b81e724594ede07f846b04124df49db51c9813a196435484b7093a1724a6d850b0316441c06b91c8abaf11bc54f8325227d4ffe41493fe85770aec88a521d8e3e4872aeac3912111206638c8818aba7006c0108112886f10dc5ba55d182ca07eaae7c78f2b6d573634786910d2a2e628dac1e7236a1b1aae5c1e7260d36160f38d84ab93079c241951cab8f168c06495c5ab5e4d569aa8134ab87213c872851d0c5e155c2b8925e868b340c46d888d0dba0d12ae0c5eb0bca067aadfc7f106b956f6382872b09e21f143a455bb816e0abaa33d13306113c4e008811285f30bc417c90029e1b3c4c786537f891207d442786bd28cd13de308861d09ed4cce0fa884f185a47542125139a6664dfc0dd821aa08f194c89c44bf8ca212fa0c3c1ff030d3f5e7eb8fcf06ea411a7ebc36706da3f5aadcc4e5044956de4b7892523ed56d6237883910da25e48b140cf8af615fc26e810e819b00dc0ff80cc814f029c0674f1385860b3c1668f2c9e1b3c4c16482d31e193c4e7e082c71e2556ce1e8926eab6320a41dd55af8d22168c36355ad938e27344b78bc50d8e1b2432e860d0abd4946359869124a156ae28b858d01f2158c8aa9142ab5311b48c34e858b563a12ad3c0a1277554862d49520942b119450a55a58b8e12ec2a855a39062220a8fbc5650ac6186c8fb43bf86aa0efc015824b052536b63cc846d064a36b2886c20b0412187430f86690cd6159c8868870ab4300bc38285392b3f13bc258559d88221eca7bdcfa307023deaacdc17725b5566634a86c488c307bc23082088c3311bc49281170c31546e10582090c22546aa9cc96f022e489a9a3c8ed268e25cc3068564a7cb165c8c9899327c94efe00e8023021d42ee85d8d5897b7162c9df446397b6118a74bc6871d2d4b4632192d0a65f07dc99754b58c8654e29f7c5d5296948de416923697ab19145ea534d8ee64fba98fc5e526993f363498fcca1f706dc98f49038c8e43ea118c2311205108601a8420917b162c45e558d8a3e1dd254fc483153d11ee0f78925022e210423d557788de1e3c71354818a3a21246ed85b5290248f4432871f2a3d31e60d69576953f045c63c8a9ea7cb03dc2cb958d0d92198432e860d041248149f25597816e521aacac48321ae31e607a8c78ab2711ac19280f5063156468f695868e8311bc3a046198412082c3358618ab1f16a49c1558d8b2e1b1c8c98992ab17171c2ab558989ae1422003c0071dc9389e08b892510da21bc3358e26938b11bc4a4894f138a24945e292d90c312a7e49281170906186454f558793261b1aac2d28f12fa1b1a2a2c3570a893c0e78181291ecd560e2f585e906bd5606316857c931f263c4014fd590de186c7ea557f81fe3192ab1c0ff2ac546f69ca89f101fe46f2abec83910d955ee9178560aa2343143d654f7aa2253dc66655118b4e5442abccbc50dbe4c443309162aaef20a4851557580ea056a929d25313e101de03b817903912636387918a8fff13442c147fd8ffa1ffc4c655738e3e1542ab8c48327295206429879f2901464e4b7811701ee082c104861d232555be0d2820aaadb192ca3c54818d7614742da9481233555ae3fe87ff231555a612c83e0aacf03d41928316aa630ffca9855658e7220d2a24c0f528914f262de93c8aab31d5caac40e7809a039a984c6592612078aab1c46b041555862e18898aabf43a414c555d87f20a62aadc29b04b20c42aacc7510e0154fe0d29476a47720c49878843090e48ec211842506ae0f843b7953eaaaf148405f55558aae147c9f7833505c5554e432880b0e02204443252a38bce4a8aaa8c7a5254d54b6a9689f0aa9f076414b554d8b5a1b22aa5d4011325552639d87aeaa8f))))) (q (q (q (ReplayFast.packedGroup 6 0x171452b5301a602087c5375301adba28fc0d881f5004a007c9808a7f09125b4a980ca6313ea165cb6e8a3f149e06c435f84ab0bce219cb728a35282611a432086590ca61b249808a5714d6265453d89671d1e281cb6f8a5eadcb5b7451f8025003e044c898522b80f23a92014c6ab094e005c014922b0c095b3e32c8a5888bb1174b67522badc22f1a279c595253e265c4a9899512ce1a3c32484d30a2e12bc279922aa0fb1b4c83e56e3894e005c0148c211ce25b864098196adbf12bcb2656d5894e12acb6a56dd949e10bc50356db8b9e037c20756d98bce12a43298a58adaf171cb1255df8916577ab6ac6a50b961542a95c4a7095219542e8952a9ebb3d847ae83011eed5b4e089821aa183190c8604fd79326490a7b9cf731ffa0bfc80a4f0b8c92163c4734e179c2e3c2a7e2cfd71f8a0de47eb56d1a4a6456291cd23924e15b3e0f79306ad9b21249d456cb90ba14f2b64c6530c094ea635f81f5254539763518e5c9bff1afc0de93a8923f120c48f4a538b0a37fc529533183ce4cc493856c78d0219ec31f56c58ec61c443c090fd273d4d569aa86c299d71e4c67556c38d562f1a4b5cc2f12d6150ab60c21528093c4e0cf800f1e2525a64b4853ead7f05dc4da56b7a3060d7a95dc28f25760a62b39c6ad21c93f569c384d3257930c61f58a148c43188411088f791ee188461c8b53183a087c44588870da62a9c6188c3a9297252c50a4c31a06e45142348c372d6e0cbc7ea8c25094230c44a4894d09aa249446396732d7d44fe0d3913ead6f451457b8c371876069c1978469220945161f58af6a06f20a461d48f7a06e3042310cbc9206e30e460e91450236089460896b7110e1b4c5a98467035a1adc84b844111da23c461d8c09118e27cc41491f721b223dc4378c311866198c3c596bf09a21354310864518495afe8cd85812cb630aaa9fc5a52d31451655396bf206e2f248a28c11183a0faca9f8b52a28b30dc4458c38a20b12848a29104a27f01e432683eb286607327eac32f08d23f5489f5037987240dcb60553f83ce54fab60c88718751436288850d0976441ab2dc0ef2135564e405965aaa2325e4b235037987240dcb608af7036a30742368aa716a60ff44458c370f22544410f8bc903ce591c22088ed11e2302448b89f30692564c437825910460f7ab60d0372d7f088c57b50379872307481b846d18721a9c5e48a1914362d4c0d281e724e223a422095090e9e302460b888b186e588c8c4865f107a20fc30788272d7630ccb5ec81321515aeea839659131f1c4c4c756b98da640ca81bd0372d6f222c61b5037983a40dc8989511982e10bc5a950378f221edc0de88670d4e1ae4b5b8c1d08da0c9cb5c8c25044208541068655067638f481b94632a215ae62d58221154d5ade3c887b710ce307423683270442085419d95e12c5a40cab5ac6870aa15ace414937891ff59d447f56b1a6664772887c1ad221e56c2b57c46923da0fac89f51f78b3247dab56c59f018e58f27eac92512de1e3c2cc8fd4a3ef11bc3c791f701ee4432b55c7b7111d566e237959aac77079cb1d912a9df3193477c56a988d6566ab53c6390af54b8699a92e0ad4b085408a55b39dea56cab51c3eb0efd51b60bb807917aa51b49a9569983ce03d4b4c52fb8bd64bea2d7c5af08515a8605680cead3f1ab491e55d58fe25752b4ec27f0739482e022920aad3712bc5a548e78d2a079c4734709806a1c22b4cc329018e50b28aac09b0451159603c84d301f2164c09b91550ac95a5e32285f4ad2b08144c986110d85566e0f386472b355a4e32591d2a88f1aa4a2356918f165a3e2dd9258a5b7079c96d568d864a1e64ad54217842e02d4b45c0cf022946162a59184ad1315f43da51f3809e28848f9568788060d8ab42c653178d578e0af95e2ad07006407143b182be0ec2052c0ad01494bf63a592fd00fd5a06b4080c501922e7ab40cad101962a4ab3fc2b101d159f6935855b298559ee0f3926aacf3269c448567783260c22abac0c12ae959d62378e26a3ef23c44f988ed12e603dc3c791f6a1af591c4bc90d6ace71e2c437559593d623a4aca567180d6044ab37c9ef10d959b61158229036247725a3c46707d62d1ab35c0790b2604cab34d1a70c7d13de2d5929701ea2304462811712a613dc1055667953e230494b566589a6164c2b251ad8f3246b2b31c84110d947d68fa929eacc3199cb00565f80ea524aa76d4ed0941382671c8e3507523822748c7bd0f8e3a42b2ec85d1c99596e422834cac730c84b1c565982ee17cab2bc46f1df9552eaa588eea3bf106c8ef55078d36541ab2ac195097d594e40488492112108ab28c85d0a81593e34d81770401593634f80c72171592e355868a9f9b079c7e655358d5a54d2b24c09503c5591e07a94bcac8b107c21281f7271d590e0b6912aac834d54363563f895a1feca5a563da4d63404a24563ba45a2372b1cc0c5027158de04d81e2a4d711ac935537988da4de2b1ac76d0a5150ce46b9432ac671844a3c56318bba4b7290ac6ad242958be28e90b109aa154c09d850aac5b15c43d855c981ea5722acfc23b046e0f62384c7092b3d58ae0fa884f09121092b14c6dd04b5589e80d82ff200557fe3c895ff2985589635484b70aa1588e24190d712f249c2b10d2e705ba3072b0fc1e7293958762188447182d) (ReplayFast.packedGroup 6 0xddc1ba83791f05002e35d960c8007051c13f828905160cec10a82250452195c00181e300d25b02001c14704fe0cecb598147042a08940e896d30452195c1448273096630540c980030c5e5b748688494800708540a3810f00da5b4c11282290cae070c19d93bd09661aec31f8735000619cc36690dd0af622041c490ec8007208c1b2810f00da016400f801d080609fc144828b06760ac413993bd063a116c077856b10f6223c3bb849510ae4d6cac983a52dbe1d7c380887f0af6138c96e876103ca1e2c295834500065472002c033047e36e403f400381da1b6400283410016243414e800300fe22c44598d0311ea223411f8fb08017227c45a888d00fe00cc7d84005800a002c03f8d9b05391b66495879b116e243c9ab807e81db1b744898ebb1d8a03b412d86d9120227541a14913ad2a240412d8eb50e2203b236ecedf1d7e3adc388878704b6227c4dd43458daa1b741a2951d12263b7c75b878721fa0902489c0ed06863aec49688a30f0d0d16a8e89130daa0a741a283191232245c36f89ef04125b8a489c6dd0daa24344898c19124e228c9cf83431f950d16001800b00fe22c4459834511ea26449cf8fcb8f0e3f2aa8ed51d062e245c4f796e390de300a60ac10f00da006c14593bd0d76067cae090e10d461cd460a887b2152223a60acc15112e5102b6fc01f003a1a1429187010e3221922b5c6bb0ad616cc20b80e521d95b7633f862d028e085411496dd09655b4e0a38215044a08a432b827f067612cc24684932da618b433f96dd90fa1b4c2bd56d394b201b4b60c10f2d6702b405b82e4ad2b27544c883430db21e1a43fc6bb019e1cc434590c510fd105e20c8416ad0f04ac03e5113905a444a798c16703313ca67988f28a4f307d493c567188de57faa1ec325153e03d4a1e522b865a48aa182c305048d59661f88455074a5a1aafac0ad028215c4b3849c588de2712999c4892665061e01b818694ab1ab452a5275808249d26cbc02f1b2d42ce32190b2abd702dcb60559f8c8e5962a93c64f2be94b8e38795ea85771c4415d50c18d2243021d8c5eb25c508c6160823086e70dcc1d8540982765022a83c6472a0d4d961bf9364a997148ca9348198fda2062a64c8512995512e0df94c89c7f38fc00b4e499c92005a74bc67f1d2d02f605e944a9be737cc00b4e759cea005aaa9c3250642307291dc8852475516e427945aaa8f1ab4aa94c0fab3e303aa26c6732899513e353944e8dff17a437f46018d561802a40c5e72a8d295652a9480a977213ca5d5375851a4dd2701c6911c0501de3238076a7ff06b49ff50eb83f243aa971c63125c508c63b28230ac6f037ca6055438d5a550aa74c64929d14c9e04f9326a99720b4a6554c9811a5322a1ac6a32869508e35594229b5311bc6d4562d8522077c1494ef5892e09940378ef4a4731a5491c55c58b465712a4ec32f293a1284330894f2b0f2f149605237808649824dfc851246d257e0e2807e92ab1d9405489552246257c61389bf117e0a743c3843d01a149d638b9275045955de43e962caa73318463685a5155954a63549528aa571eec64a54758e224e7a928c1f3054d26f63868781137a11526c2c6951b09237e23688de8c27162428b861324a1030e34d80c302fa0802a15c24907fe0a3a9dbc0ff28e94dfe1ff9636a6230d246c882aaa60320e48dec483237943a612490e8a5430694b1152478a2e16249db522b818a04d28dac69501fe11ac6c251b398420e5c7385143978e0e6430250b382ee46ca850c6ab2d993f5e3cc846d10dd3b360f382089ccf192c618895b26812b1eadb958694c71624348860f0c361b0c91790b294bf02748614a578c92491c4b78fd694a7119456348bd81fe52f237cc4831c4d1bae24c92be83430fac95f411182ee4b3200bd6dd0956179c51f8111002e28447478a7b140e11245274017834227e4088801714c6281c3758a6f0bb71a542ed85d28dd7129c25585cd0d4a154c52780df088a28722edc11713264c420d0c111002e5b7451f8a630446399c5378a570c92163c5278a070d2a1b0c4c981170bb629fcabb8fcd14e6068453d45db8df21bf437986eb212e28d427284412131044608885db14de088c00b45db940e005c088821d1422079c531801714be044410e8a110d22294c28b93b7149d174e0d281e7254104464fc8a5f14c65b7451f80170ba629bc2c48a072142264c4b785e7149e089c2ed8a35034e0fac7668a6b2d6629fc9bf86ab0221176e89880ef25e61e2ca9c45d3940e293c2e98a73111604422e9c9f914be174c52b88bd14d65b8c088c44914f5005e53196dd147e04448a191b50956179c11280171d1e1a949d4884f111d005e08889f5149e298c8a191b514e60cbc2cc8a07002e009452f80e5018e176c32a86d3094e12a4795850b051614222edca0713ea297c0638017004a03945318111228646d4539859913f2007c52b80a30bb648aa8dac9f513f2281c00b8025003e5b54a958a5f01ca295c05180c70b1a01e4a15514384560446b6e8a3f14c64c040888a1114de281c34a89f50b2e03dc8da89f5140e450c3c581ad146a54e6a2f879914fd450e34a81e70b2e03dc9a395392d2904464fa93011422298c07b801f004a044437c86f3149e281c19281e724d623b44b988c72286297cb6a8a730f5e16643c98f772cca)) (q (ReplayFast.packedGroup 6 0x7146ae42bd8c461892118c03306f607146df824481cb1aa42ab4023abc622c200fc01f05a60afc78d401f9e5a0af4804400b858a0b2c6fe4003842a051c25993bd0006089411486570d9e1b4c467800b092612540da83a5003e0ac419d80a50fba222c1fe917500461c9440d93e306920ab407281e3280a09c405c96a707bd0396158905f1c2d008e15880a5028e08a411293f103b203949fa9487016e385a00fc2150016124c20182310046007a072c33527ea0a5200fc5e5042a002c24a8493028e12cc001822504521b4c46786cf0cae007c28e888f1092439485485511e7a2a94aa2401f842a002c24a8147044a0ff400184b304521b4c46793bd27e207644ba8193036a4ecc2f284930d9e195c00f86bb08b603bc4478849299242a440787010a460c045ee868b0f16208c0f280e50db211041b5886f17810dae4f886df04122cea072cb8708b6039443789f10dbe3b345f340e58926100c22d8ab715a5008e10a800b028e089425982290926100c11885e500061b4c46786cf0cae4ef43ee888b06d603948ba93f103b6064c9f380230d0a22a455a87ed278a085e0ec82948047039400f86bb019e085c20b80232a3e1c841728c39183a110c2248b4081cb4ef405680cf0a3a03921b5c147042a08a444587dd001608942598493080608c400186d3119e1b3c0e183091ce2411c0ec81db06d602b499e851d019d0dae8ba93bd099613b438187b711ee1a641b586dd06fa14dc73d437d86fa0de478a437d90be0df475346dd8dba31ba42fd39f11f223f449e894707ea0df47a68f490e5213c43a5436b8f6e0dac7a38f431e8a3a94788926d10bd0dae3db849506d641f483d90791dee3f941be885fad8a1b7662b844916bd0dae3db836b0e5242047f4837d066a30221b5c747135a26bc4d88d0311ea24f49cc83f51fd63ae41b5888d1f920f2c7d946998d323ccc82b8ee51fa2415401787291b5e421a34cc6991e6e3ce47518f0f1e6a13c4b628b910892333a34cc53720ba3b9c82c8fd309e24e6a118c2150016125424981470966000c11282290da6233c36786c10cae007c9de831d08b603bc34c885f111e1edc3ee872507ca0f141e483fb03be22a4067938d0602008c05680b7219e155c38184c90462582cb0784a11292045c76686dd16bd23de5998b9e916b09541ce47258fba06d446793bd066a02943928639079e47a42bd82ad0d0a1a1c2134725803e4ef4454930f271a155c18090cf09921054392826707bd217e85484928d33085400584950926051c11482250cae000c34c88571116212447b83fd17fe02b405b80b5121e2b542134699842a051c2598003044a08a436988cf0ff6002c24a8657063a116c077869910be22d44898ad919de031c5fb81e7089250b42cf8d0c9227244c4f08a95889230024f0c69f08923b34474874f124e344a489c69f17ce3b344748a9d199d22d65e088b5066a2d3245acbbf116a045c49291a50c3e082c59d48b58d2e25ec4938b9090bf4ef492487fb063a03bc19d8bff015a244c54b89e110be22d45c449e195b22ec459b8bad0d3a20e44f048b58a561a5c42f88b5152a2cf45c99595153b1d3c493485f8d2e20e442f892716622a245c789e1953e1de44f0485f907225ec45d8117124a27948d2885f0c3e1de41058b38952f2a5c5ca8bb317862ef42d284af0ef241ca489c913156e112454e8d42956f2fac561953f19f1244e34f852b156e244c565892715b233b4a9f8be2959725ec4c0811713923b345f28a9917d21e446174ab7956e112454ec52b116a2b2c7668a9d17de031c2d28f3e95971a7c29588e911da1d3c463909b15962b6c32285f0956f14ac56c8449116a54fc5fc4699842a051c9de84b30006089411486d3119e49243fd800b092a1b3c32b869916920cec5ff80ad0172155c5b48ab71a36112466b4b6995a61124693400b828e085411486d30d9e089432b84b310f622a40054ad398f632742438ce0956f2b4c5ef8cdf19b62adc0f3883921ad2b4e34d8449116a2fcc5698d070b5656540f386450e9e58f40ff85f4969348f4599ccdd0892348a34cc4b3042a051c9de82290d9e1b4c0018225119e305492487fb0cae2d2419a90a716de2ccc5cc8a8b16d22e845be8b9d090e191434c85ab174650f4aca80750e9e452ca2e4c15814a45d45a54bff87fa1b349de9405290e517414a8249033d2d265c68b67169214742ab83fd015a502416d9487052917863f285e097bb18fc345806d1e7922a635d867f1151108629c8e76860315ec10b88b28017051c43e8217096621dc459887d028e0854369857b0cfe002a118cbdd084208c48028301204108c6118901706024002210cf1906023c8a118c53904623b4c80e812b08412f7683b90231e9a08c48414bbb8dca1b9c3d64ae18a6e39e255ac14700d6521c79e80b9116615ea4eacd01252d007e00f8025021d249e322911e921f051c19d821505ca565c4874913998e33345bd8bdd2a7e2ad2467c6590142233a487c1470676000c17295eb052922d65dd8d2117fe2b8468881e72d5922ce35d862d0aea1a2a44fc0b7021d2206250855510d9000e3f1800290ff33442578cf08dbb2efc4008bae8db32d7ca9c8c6d18c22ab4b4c8bcc8d9b006c010810e8017002c292810e8ad758247e2400b80d201b4368800a868b1c6440e40ed9ef6) (q (ReplayFast.packedGroup 6 0xda2029c31d008208f41708d5b0066060c47d88b700a636ac0c3814107e238b41f783690fae4be21b4ce2d0002388c1b48e3087df010415883ee87e300cc0c188fb116e014c6d588fd128e1c2c6bb8e312bea381402e872b00fa0ca43a4437b808208f404082e0830f061c1bd8d5a87df14ac2a592751c510dee70f86d306f50da617a836886f700cc0c188fd128e19fc2f286711c560d14716837b09c613ac714871b2bda131c027855686f70004711812f0066060c47d88b700fa01741b4c2771c090d163e584f10e99061e6ad80330002388c144826f030638b470288fd128e1b4c71595bd1c5d060e02082b1210e08fc38a870b06ca38cc0af8e2c810317940404041830601043fd86810ce221920c1ce2f008221741bd8c3880830dec020415f8bd217941a240419c5e38cc1b480011c461a0c3408c1d00820e5c1c58dd1084e00f49b288f911a2057c310843108922d120afc31d1c4630741b28e33072e0e2c71086810d06109c0c38dd102be0fbc1b281832a120ffc57a43ef8386054411541879ba2057c6c081ff030e2d1421884050c422d3c88b9092808338bc38885e90bca206c40e88570e321c7c3108e29008238b41b480011c4630743168623210e0a1c13788fb11fa356c2878e05224622dc4a384ef0e56017488e8709184601fc733874886d3387c16186810ce20da4719886518720e1642e8e2e86d30b0c2f280011c460da47168c1d093638943858385048223f44a388a30d061a041f78c39103610c41c58427182d0fbe42b8e2f0f8e1e0436d8746870b000471185eb06ca0db41c08e211c660ef49c74369858608c47028c1d093638941b482f51c610da63ea887d111e224c42b862086870bcc1c24231800209dc71140018002387c161849f047a0b7c60e400186860da4718867f0c5a000424c8e2500061f7443e885e8003000470283691c6209c46ad803306ea0dec11f88f9127a1fa41188455080617a42f583f12cb20e9488180a6846318b411e837b183a0b940008e0506d238c41388d5b0fba09cc716803306ea08fc47e88a311f6448c71785e50c46217471983ef04624e5c29593df1c52143c2778ccc87df17943e287791c561c24714854b27bd0d0e0008e0506d238c41388d5b00660dd411e86830d0217a42f587dd0f6221f4712842506f6126411f88f9127a029c60e836305ca0e941f781c3038a0d0a1b4c0011c0a09cc71682710e5208c4166c7b91c5d08c61ba8d5b0066579447e89470e161d1a053ce2509320f9431786311c420f7420283a718e5020627184ef09e238a4a4f8e2a80a7016c091807c805b179402795ed230a138c715812f0101002602595c080030dd401680010012000c0538d81059a0ea4710823b001222a412c83e5047a0a3a004c0a71b0200240a58dab00a60bcc70f4053801236ac36e82b11c5e132c1458e2c801300240298e29008236ac1868e3100be00040538d8111f622dc6ad8231024a048c7158e1f0fbe21f4392423184620da403d42cd814e360400488f9127a23cc68182cd07de070c1b58dd1096607146ad88a91b56017c8c08e2d05e60a2c70f42cd801223cc68180010cfe18b424f8e1f000636ac02f830d230238c471687d91119029e11e8001014e0b340608699093e387c00181551b560b9436e4699847a0b9460e4625808a57021c2c3851b550eae2f285eb008a1892053c00900a638a402088fb116e14ec000825907ca356c02e84c900fa356c2758e2b0992010411e85e5059a0a3c0ac800315b236ac25780a6868319fc2f286710755091642e8c3880a723ec45b82451b02014c47e8947000217941a086991ab614142808e2d099a1cac37286e71c5e1d1c3db87b91aca38c234cc039000217942f5805d099208c403d8dd103860662264c11d0991014e000804900a6356c6e8805d038a08c46cb84c9825236ac0018e1e868309146c080391c560d0402480531ab6374402e812b04610d067158d8111fa251c47d88b70cfe179433883411c5a1cac3a584e30757155c26443418bca1414af68d5b09c60174b43424591fa251c47d88b70bca013c1a08e2b048a38b428295ed1ab6138c019805d00fe257c1b4c1c306870dac6e84341809e17948c2854b1c5a13243959110848b38bc39587c50e8d0026016800880030004016c7111c5d0006000890111ea18bc1f2863104b20f841a08009848a00b4019803d1ab61a646e840018c5e0f94318825907c20d0471283ab0bca002446d88f30002460412d8e2d0daa091402080331c5214146ad40018bca000402e82452bca356c38b8e2d0a0a38a21a0c36506d2560c71040099c4a0eac31783e50c6209641f086830d0217a42f58375084a0d8c710840506820d0c0049628899709641f286830d0217a42f5862f0c62132c001842507c238941b18499075638842028c7289970dd4388824111e6340c2f486711b56132c02f830d1ba2460471883a507560ea47128e2126ce575485488f78fba21f444748a98086179c2f580ad1979132e01e8375047e23cc681867f0c5a36ac02f830d0996460471883ab1c4a223643e87b110bf15f4392c6d311251b76265833a8d3317942f5862583b20662265c30d0fba38c2259c3e50c5e18c411d823727824c3c7108e050752287a1bec37b1bfa0afc6f6437b859e0ae4717436b8bca17aca5c42c59ba6) (ReplayFast.packedGroup 6 0x30433f86711caa0b8c0cec5571b81033601a802305d6393c1768db10ae21f6caf840539cd217bc72f402380460bbc0ce402d8da62252011c03500a600b401181ff0936127c12c82b705360c7406082ef1ce639941e5838705ba2d0c1d982ed1266371c36f821529be2caa029c035005a0bac066840300a503360ff8037056e02a41b28453128224fc4a282ef1832309c29d829d019a1b5c09482471ae209ac70040538bd217ac1778e5727c239ca01ac40b0d060304340829b067a109c11880531bae127c15b831d0069014e20586830d020a6c19e84270462014a122cdcf05de0bb46f394cf1b4108c615b829b063a03040ff8b4504920b720c3c215030d014e1778de700a60ba46e74053a99e014a0cec2e91c31061e0a1822483070bb46d141458e7a1c02029c2ed1b4100b61778de680470bbc72b4001805a008c70f80011bda014c0a2849f1c460e541c28e32828b014c42b80011bda00b40118e1f0bd2179471782c910ba30747198255102d014e01680231c3e00046f68e2f0592014c0118e1f1c5e0b240008ded005a1a04338839510ca092461c40a788a23072040c1ff16a501fe0e28ae680a7388c01ec49f0492307201ac2e3183900b60008ded0bca17aca7985eb0bd21a04341802d084e0d7c21283bd0796381401a8d810046387c711849f1ba20ddc0ff8b58806b008c70f80011bda08d401a88a905e636aa01ac0011bda01340118e1f1c46127c2f285eb1ab600cc0ce8dd1038a0ddc57c40338bca17ac31886232c0500b60118e1f0bd217ac317863106c238840168e2509361014019803d006a388c1ee8367074e30f201acd5b000237b41418e2d00fa020464d40338bd600046f685e529e636042f485eb06c238840168e25080a37440ff836f16ad00b62f485eb06c200cc1d2803500a6388c1e28e051b02008c70f80011bda0a0c1408e2d1ab604a4017802c80a7360471080011bda18bc31883e506ce0f7c029826b1ab500d671080011bda18bc318803d1ab600d471183df06ce09b40118e1f093e01fa01ac0011bda38bc1d280231c3e0a0c1e28e2d1c0a1f1c382808100ba1cac4849180806717a42f583611c4200046f685e500660d9c1b880351c4500ce2f485eb06c238840198d81007a356c0008ded0d02179433880a71c460a0c716807d0102311403f843118be4dbc43240a78046387c24f803d000237b403f826d1c0a0ea461f407f9ab600046f68e2d0102312c03ec5e50c5a188c28785110a9648c201ec0231c3e00046f68235115236ac13582f31c0900ce2f485eb06c238840008ded0066356c13582811c0a388c1d483670c4a37440ff8b54806717a42f583611c4200046f680331c0a00f4134805380ea00046f686310c46388c0208dd103c607fc0e28ae8808317942f594f2807b00046f6836704d2388a01ad36f1c6500ce01183431c3d00b602e80011bda17948c08907116e01f427184ef13a638a2011c0011bda17a42f5802d1ab6008c16d8d8104ce09ec19982491c0a388c0198361076238840538367075213245544033805a356c0008ded04ce381402e827f1c5a008c12482db1b0200bc71786830d0217a42f285eb084a109c264835f074a4604480890712ae22dcad0807d1c52138c4e94023805a356c0008ded0066417c6e8803104ce09ec13f8e051c4638b402e872b004638a4277895f1162340c12d83a50752226c710402380ba00046f6905f1ba200c42f289d3217e138c1b2838f12be008c7104033805a00046f686810bca18b433886231c6600cc133827b04fe38147118e2d0e0e00d491889d30a22152c71788651b020b4c12240359c5a1cac6ad805d000237b431686231c52143c01a84ef0e9626b44d98d03116e096c03f83e9075231741c68e20806700046f6803304f6388a019c02d1ab6374401880011bda17940e2826704fe3814716805d0e561c1c1528e2913a6138c97e402d800209f46f640018002014c6e84001805a000471182870002388c01680331b56387c1798274806700f40198e2d0e1600b402080011c4608f43168623028a08c40ef828d1c3e060c47e894705ba010c454920d046e138c9a48e051aee0fbc0c38e310f6e1b4c97c428d8002388c143802c84630004711802d007a0a1c01680011c46060c118827584ea38120a2c14502760b72118c0331c5a00b402488fd128e010411e85e51c3e0bcc6d58231099a138c28081870f9638aa118c6ed11520b820c3c70b0e561d22029c3ab005900ce0168001051a388a016c033005a387c00082891c4500ce6ad8041047a38b41a28e2d1ab600cc0c188fd128e1c2c0298e2b030e38c439482cd0e91014e6ad8033030623f44a3802d1c3e00047118e2f2b7a014a0c3ce2d0462046c6ad8033030623ec45b818706d236ac02d807f038608aa1b4c02d1c3e1f7c71682310236061c020823d25f20fbc17242318002388c6ad8033005a387c0c188fb116e010411e8231068b0204172423180fa0174029c26f1c0900b66ad80531c5600cc0c188fd128e00b41a28e2c805b356c0298e2b0066060c47d88b722460c740c38041047a179431686231c5e0b849718e290e36013c01684cd25ba070c06f822a80a7356c18e805306f638b41b48dab05e608c470243699ab60c74029837b1c5a0da43eb84e3030e15c40a485de86d3356c18e805306f6)))) (q (q (ReplayFast.packedGroup 6 0x1d963a795068e9b19648bb474badb6037c2e7963705c6274c9a680e48e93574c7894747910a124a394c1e3036208a2392c84f08511c5e1928465228d1c2e387845312b21e1a376c6ed0e1311042158b748ddb2d7c36ec42f188d1b6e2178b6a8dab324c8498c908d3332fc8498cba8c4b066c798839c8bcf0aac94682a903f21a2a29dcbcf0a7611c423e8bd68a7754145e844cfa28a3042265c2a921d60aaa264cf1f043512ce355942489630ffcb24449b9ce23ab4184445787d64b3446b894a88ab122493c44538e1e00ec2584437816e044a210cde30a6e377a202c6ad0aad0fc61a987f887df1aa487243e98d5245d21e9c6ad0aa50f1640a8c0c87634b3c321864716450eae342867527110e9e07693f70ad50e16327929886f74984007931286e7003c904437196462c6c58f8a5716390da606f8556868b097c1f0434382fe05d458842ef8022476a15bc1b52b660f8a0cec2b7033a10f4177430587a20f8a174c2e90ad50bbe4278c47033a113c15b42e983b63e7a0bdc17b17010ade5af819d109e10da0cec2b703390b8621a8ca685a31c6c38c8bc6856f0adc421884f086a330a166c4772a7d0ade4218c6e854b0f4477a428d9a6e087c5fb427590862252134c73b09c1091e32784ce848b194c267423f80d64c9211ec2dd25ce30e2118c24d05bd06764218bbe830f10ac5bb4145889210c45ab40818bd6586203fc5b30a3a47f48ba405386f20ddc44e403d84621084741403987f6078a01ac0350f7a1f2474340359d2a1f0c74140238c5e18c46b9400b86ca01fc01c800b010208fc47e88a311f614ec01a831d018219fc33882e7004600f40c381450ab2014c61487590339014e29b853900a639dc0ff87e116a105162f2871b033a14ac29b8145098e377c3ae81ff16a1067638885e90bca0b443c4876310ae205c11e4187818219c433f85e50f7a1f246f38e8703fe09145a580d30ab204a42828d70807b0c7406082e7007217946f18e9503fe00f45a887c31d06061c28281451ada14ac09480d2830f17945a685e91cf2060c38b8719102e215c1938304807b030433f85e50ce21f843ac875d1d06155c26382311695008e005831d00fe0304173867106ca00e4040823f11f614ec01a8023000208e433f85e70bca17ac01e8de31d2a3a3460d81ff1afe370c5a680b7048e018401580490ab25a6c73c403d80160c7403f80c105ce0d9401c8081047e23f445188fb0a7600d40118001030e00f460e418798360bec6f3403d9d221c4418e849f093600f46e38e65033a39ca01ec31d0bd217943b1803d0f02215c42e81871b76459c6e541878472179c2f580b7048e01840158049012a061c735424785260a641fc85fc848b179429585391cfa051638d95e88103020403f8144810301fc01a8e010102002c011800105f6368c18e8c1d093e126c6fb8df9033b0fe41ff85fd030e0a4a040c31d00fe002c01a8e011bfa1ef46fe8dcd018219fc33882e703fe2d443f0819d1bf5002e005807f858e01fc01a831d01023a443e04081849200d4040824516a50206124807f01023782122c1ff1bce378c12287290e0a00f48f1910a848b17946f38de31bba1ca491889d30a56138c8f2423d9d2a217474e41839bc63a642f78e7880ff030401b8035047a0b1c0c1805303fe091412382851ada0a0c84a807f1cc5091e29c87bd1cf909161248b50847b030401b8183046208f43f08e76847b030401b82310a721f847414183858e0304338867f006e156401a818303fe379c17a826d1b9d060e1248b4a819b0ea464a403d8f7a1d8c29c8782806f19fc2f286712462274c27f8556806b008c0008037019a00d46eb81831b420c7406082f3007a373a0c1c037004600048ea8145863a030417340cd83fe033201ec2e70079033601b831d01820b9c1638b52807b0fe41e94037807a008c0008037030605140664183858e0e5411c876f063a179c2f285eb0c5a188c0ff8145030609245a682ab05e617bc00c8dbb2462274caa9828124522a0a0c1c2f31b95051612491d4806f0b1c01e8269004600041ca838706ca38746e78e0b03fe00dc9dc84031c2a0dcc42e8456806f07fc1638183080600dc70e8e0b1b4e0dcc491853b125500f601a803d1cb6008c00082c70936307411c876f0bd2179c12a87010e7a0bc4706403d8046000401a82490ede08e42f485e723aa4d446da841105e60e7c7068721028900d6163803d0069060e1249350819b0bcc6d04035863a0304173803480a7378c29c8ddc806b0f9401180010ede08e418e839b07464d441a483d3052217a42f392908047030414d831d05c6008c15b849f1839008e066803500460adc14d823d048a014c06081ff048e0c74171405385360c7406082e3056e1edc01a823d048a033401185e5030637dc17581ff071e396c5a6957700a636d491889d3023e172454141838f6e0e1c1758df92aee060a122cdcd070e375a11ec245047a0a6c18e80c1064e5882122c23d019a008c14d831d01820b743ed82b716a20ba40ff82451bad091e3ed8b50807300e401b8dcc819b008c0668ddf018219c415b80a905360c7433f82e31bc6155c3b285370f922d2c61487d51bc21c143c189b7184e54247e740cd83fe0332118c53515c1033615b80c105360c741718b52806b00d415b829b063a37540ff80cd1ca6) (q (ReplayFast.packedGroup 6 0xa7c06c82e498c703e42cc8319026e1f4412c80752861317e23595ca989714e48254c4982fe4bfa622c0f92721310e232913e987b1bdc3d74c29821254ea611c1091ad5306e3578f1e8343069c0d046eb834a1bac77e4bf9864e16843e84b578ef21f3242dc6a110b52ce6a2990a89643043401546cb83f233bc59c8b2117ee1b2c2358efd111234da365ccef167207e45ab86ca96732ce40fc8cef0892221469f4b3983f233bc5fc8b2116ae34dc6a0846d13662cf459c8c9096af11245ab4b9d8b96155a5abc88b1a7d2ba6234913e94d31b4c3f346cb964234dc5fb96571a8107e669c8ae90d96087c0fc4a658f2603e4b3241f999de0c9c32b86b914ce29945348bf703ce11ac5ab8d410f221124b3a842f088a110469f89c7197630cc63386a710924dac1118ad92c8e47dca9f95c911e234ac68c829b13e616cc6f7886f13d21c148ba868303f2208c64885ab01c206d4a2c8d0a96af11244438d3e8d9733bc5748d3716ae1a542d086c71326267c08b892511961b2c648909717ee06c45ce842f197608740fa848915b2596c10d46cb9a6e1a546778b570b421b1c4cf88cb1326249408b8ae9036a10bc65d8c1b17ee079c599846b07f613941a48d410d96461a60dc21d2262596c56c4bff81de59b25b4c1e709062da25f7c4892cd92d2e421848b17de483a574cd3916422ffc5748cef16960fac50a8949124a27a44438d40982b1664af04bff964233bc5a58c91085e32ec59c8cef16962ba42178cbb110e35045358a6710ae2fdc0f381a508de49c447488eb0bfe235c2228621298a0f941f68c672b260d241248d9107362dbcb11816d0c1e197c0e4820100ea030439b833304491cde16e82a10e6d2d863698f9295d334e45908ae919de2d847338d36975b0ccc5884ae996422fe46778b611696324469b822b11de264c08b8ae9134e44c4077810917fe1e2ca2f8bac97ff23bc4c9896f25ea11046314bf999de2fce2178cba8fb30ca43ec4bef8f521e9c10d945322a12f963c9859901f2158c884813495c3507c90285d28e4b43543d787250a3e2b825f1c5230ee92f7e32c809d28ad2f7699c82de978f120ca9f4bad975a1e643c88d28976711f4a9f4bad9a5a34f25d1c6fb0f5d2e8606395c4973b27a46a04b998d0a1a1c2114b95819650ba5c7c34b26292dde6a08a1719212dbe0f3918896d354448c34b619a6e2d5e46f8bae96ab16b4ac24b498d2a4b0246fcb4911bd2d4602180a2969310bc67748df91be2eba565d28f12fa553246fcacb19751c16193846d0f22461c46f844510da1f443e78825104e20fc38290f6968703fc4104acb959634645a18b48969b03849e64b4996921b045a68cef292a2cca5a6ccef1666269c5fb4b4996921b0444a8cef29ca324423286ad0d2a1b045fb8d3903ea0874244962b064e59b456c829b01de16b496096411326030448a83172b861e4c6954b4999de2d245a5cb3d19dd2d264428bf703ea295410e8ad919221a546a08d2b10523f5c2cb9252968b0ffc1248335285658b40ec90e8968734646778b331686540c2228c329687080c3608228966f1cec3da4b31818a590257ac5c7284d2b2e5d78cbb16422b2c3608b3115ea06f459b808f11212cf62248d3e8683213c418945f2c3625fca4b84b9098a196c37083410c7d2cc65658b3119de2ce64d38b32966f33bc599c44118cd2cc65908af591de264c08b8cef15d351c45fb4ae19ad203742ab491f8d2a247a565cae115962c8468c8c9115ea2ec45c0864b28f2267c4a883eb08ca30c42508bad088e0c945748b4c9657035c8ab4af595ea11246774b11852e36741494af599e20fac477899f12a211942228c31094230e469d832515d32b64124963695972ebc5908acb19212b865708bae956b11a41f5864b15692b865908c9111de267c4a88ae119de30c469c4ae78c624772570c8851a8233bc56dc46913652b4e360886711252b2e477899711ae5a4c6334ac38b2e4f2a55bc4832bf12ad654b84a11553197c9324a9d83ce591a3a6c09d0e992a5e48583eb22c12a0e3938f0c94af13b48a14a1f9fda0db482749e18d4a43924dbc06d0c5a1a2c4599610936305144d849b391de267c4a88993125e0fac0d388292b62128417a954a86871e8ca8a41878886061a0a2c14516c210bc624417b868605ec57749b19886316421e8b58935f166c9c149adab9a1b124bac0170d764a8a4afc7ed1069256631386290e85255e7828ea1038a3c924a5c849084d241e2558906928f12a4255857b002d25164a28947056a0b247dd49479f820afc7da494585860b3c9d7494192823c941648f3692830b4c163902e87af0d3c1eb493f8af624f68ea928d0af924ce3a98700925721241a8880b2bce1fe2491c697124d241e2548907002d244e65d8b752a0e2c2239fd5070e7e4baa487c913121e3e42489d025121f0ddc1b38f8e803f007c15a82c9058e3c82484c5e52c95241e2e1857c920344f462e48fb8036003c0cf48f58ca623d247cc10927a123d635590bf25c25b0a479c0210026038a45bc6ab097d226e3909284911b0c7409781231e05217e372919e902f069432592388fd30a6c18b47df8f622eec95247d98f2656aa3ebc02126d91f2e0858edc87ab1bc41ea47c78d0e07dc44b85588f8723c44f989e88f8306cca9e47bd8b92103a3c1c0f92359) (ReplayFast.packedGroup 6 0x3e8489c82f11f0d0be617c8cf899b730045a38c9685f30be40758ce119b6341c65d4cdb9062122c0de94910d12336c10d4d0781d60be4670865a9a0326a46454ce18fba338217cc2f9044d06de0db8c9299f303ac4428449037521362178cc285f30be4244848b109933b62248b26997710bc58442f985f203ac2248c07910a2c9a17cc0eb05f222144bfc6790fc310bc2248cc28cf306f404742f982ee03ac2f683b10d36196c42781f52c3644e436d86c5216626544cb87fb0e9e235c822959f180e072496692bf00ea28d41f282970eba1d641478c8712fe19e427587e11f4a0be47c94c07834e22145d1c449192d1b6e22488851a8d196e36d81a707d6196a36dc6db18e92e3e2178bd881d703ac113465ba57e340a0d1c1a308d611945e941bb9a8e2c9c3758c00836f2d1c5fd41a38bda0ec40db81772362068c96d92bf17f506de5918af32b962c020d1c3eb19261bac5e940eb8bda06dc07581a30cb652240a38b8e834708ac0d1814701d5068e0db81bd0916212c07581a3043608ac0a886770d1207cc19987b3112a385c4328c3515ee1fec85940eb836e122c41885ed01d606ec32d4b8f837a122c10d86770d1222545c7839510c92e3e0de848b10620f7456a8864837706ec115465b83461bb20ddc1bd29ae093c1fc83dd180e0d2c0dd81010212005c01541bb837a535c10d89b90d0e005c6ff8c1f0cb503ae11581b7037a122c41881a301d606ec0808109002e1bb4a6b83f907ba2e3c14c41bb836e06f4245883129ae068c07585ed213e086c0f981bb05320fe437641bb813e4c5432d8dfe836f21340d1c1b7174606dc6708489036e58ac3b781bb07ca068c115476988ca53b2267c69b21e61da4acf41a386660ab48ee81a3197506ee11581b72c561dbc24481f5109e44e407581bb05aa0ab48ee81a3197611142674cbb888a32ea0ddc155052906de0fa8489109e586c07581b7037a44c41158101021204140a18017297606ec1b8c3bf1a2d06ee0fa8489109e06dc11591310212517c54190d5084906de0fa8489109e03ac0db8401227208ac0dd8cf904ed06ee0db80eb045617b4b15848903ea213c89c961b0ede10041489091052e011c043837103760a7c00b91a721990dc602381bb2886095a0dbc1f50912213c0759139036e33b41b88277045633e60a1829699db0a045884371845603acb1581b7112a11541a8876f0f1612240fa884f2272586c2f683b11622093c128824900ea027c0a581570286133494682ab23ba0f4c01281a324e60dc40bb81c911ae265c8498cbd888a30d20dbc48903ea213c0759139162206dc115814304ed06de075848903ea213c89c829116220f94b15961b0bda08ac04380910376005c86681b70bda021c04881bb002e4c5414f90cd034633e20ddc10923ba18ec0ab8c2326c643ea075c0eb037632f25d1ccdb226106ee075962b091208ac0a382770e62436c08491dd0c7605646c694d081d703ac0dd86ec8ebf05dc57d41bb81d6067424481f52c3606ec425827504ee100489c86290c7220ac417822b027a05240a190ef051e142c4a39281217e0a8417141bb8e6207d424480eb033a586c2f6822b1746436c08491dd0c5618ec61181bb050a1c7491894dd0ebd06ee39890db0ede06ea5d1c0eb091207d40ce842481d703ac5d1884b109a338613b8cdb828e08aa5d1c0eb174632f6426828904e62a0a5d1c731091208ac0a3833302b2477431d962b21b6363468440eb81d608aa541c83109163792426c42f18ea2c240d08cbe909720c4245827484ef338461640eb81d62a0c42581092842503c4268a83109603ac0849421281e09dc66d4a838bda0ec411b823514da27dca088177013e424c147899707f2235c9668a3084eb09d4441484b802e212c541810502022e8c124824f229242dc8d3802b091207d433c8dc4974703ac5d1813d05cd2e8e0829149185a1224a2f863d027a433495d83e51e1a32f493f8af69507212c00b80eb04ee2136124826d049e0a145d1427781d6577c2f6889510862134a8182e701b602c413b8489085e31d45848cc1197e399c65a4277a34e577c441909f23ba26e431c882b06c652e498a807304ee0e6a426c89501d621342448a8322b92136421929303ea4942425c01701d61af42f68cdb05060944124826d049e0a145d181050202469c01585eb19da21344258c5525024b4a676c5ed042a220c3148639105e44640a490ef2b1a4b725d1c89510862e8c2448cd69747220c31e863900e626e2075c5ed174604240758237002a009c11c89f714e206640bb832719d903ae3988ba3021203ac6808cda9a0710bc65f4d018f4e21f40ddc109213e17b49bb913123ba18ac0d1863b0376308c67c82e701b64e740a59457281d33e61fb8f0d099e32f2075c2510492093c142875f0b7a42c49e480eb02b53386244863d23b9336eb158cda97471cc45d18ce099db3d3c7c582ff1f0910a624481f50851338643a887910fa225400b87310f5e436c37386f72c561d7c04f8cdb05060924136824f1bca58ac35e85ed22ba007c09e909f03320d8c1cf886319c200ac4dc8631015d33860dd92de99b7251416f915c99af10bc2228c16997b3c341738cbb986a4afc57b454d9ed63fdc17f900c8a8f151c2a6868a98f7006c0d7926e987b1bc461e4c67a1fa0aea0d9c1b30056))) (q (ReplayFast.packedGroup 6 0x209441f96ba81d71104075888712f90eb66808aae81d727d41148441075a1b7420189f5075a2f3423581e71462276c07581c30d361a64849899b260e264c4cc8c41022e24544e481b510622214243945f1d9a31b43c580fb064e1114a618c0907ca53841f08c6104b2168418987cf1f9e243449d83f494630eb4515c44118d527d622089f4898b1ab4262855093eb0eb434d80eb13b631ac51581b12126267c46589f5110a31b4193842f188e087489881f5155a03bc2d6909b2c82318406086ad07fa48ea4fac3ad18d6424c4cf88cb12a2264c48a80eb13b606c46208465180e2ab4192842f0942311c1f28bef08aa58ac077829b062e1e2c4428c2d18da18a441585ad211254bca4949db888225f61d688ab889231ba34cc44103ce0eb46358c65212625f49db43ad875a221c45543ad885e22ac4fa89db075a03ac27285ed0d3232d44cf88cb146222146604a3189ca32fc2d180c7147e06d41fd8831261e426c07792c901f22f645a58cb893eb10bc4ed89f5212626644e4899f119626543a7899312de045c32188ab10860eb4ac986ad01d62214272869b198216b41978445182e21943fd8811232217c40b684ad146259ec5ec4a3189ca330451f811b036a0fec418930f1506122c42583dd0f1649cc1c787d11972435416f874517ca09c498485de93eb03ac1d684e51a05276e07583ad13b6139438549db915628c421789da80f701ec27a49db93ea03ac1d684e50bda32fc34c8cb51326267c08b8951110a03ac1d684e5147a28e40f383a506ca070c66085a108d64edca618ecd24e232e407e80fb0352276c0be8bcf878e24dc1fa49dba48a45a465684ad0cb202742de89da946322ac07583ad0bda27d421781e709ca1a644c98117276e32e422294e1182d27d607583ad09ca08745c7497f8f4a44f2455c0eb075a13943f0470b885e2aca1d6c3ad110e1c2c1d680eb0892325c10f8c01212e23a447685ff12e6231c124822315c60c9445583ff043e30040f385ed1766348c35289f517ca34cc28e897f02da0e8cab9892092ff1a6c10080c112fd27d62d985c51a662d0c689497f97ca45d469948ab9112352a426c645196d1c2e1d68621888a112431046d580ca24821d6c3ad085e1b545e78c75197e572c5ec46d588921c2c1d680eb0d3617b44558a31146a1b545e98c97132626540f381170bfe49ac4268aae9157112438583ad01d61a6c45586430d8a264c4ca81170bfe1d3c84b8c0111932324114494385ce0b7c060841112860802464ca11141a190c34d83ff04922134199809b2a0607f4a1592bb17e217cc9228071095a2fb432c850b02a60b9a455c0eb08921c2c1d6869b14da29bc5fd8d4703ce425c47485ff045221361ff82490666026ca1592bb04c20b9c16f80c105420804a2993fc8f1b202c822470b875a11146088bc918be30d21d7cc11212e2f221d6c8ab197a21341d68885180e12c442186430d361b144cf88cb12a226543a785ff01d606c448c84a1085e0f945598cc10b5a09241d78cb5018e426c07780f919721c2c3c6816d27f654c43fd90c119591e369688bd50ff621ec65693690cb217a48b9470ba13e086c95581e529fd0ebe34d86ad10ca1fec44e816d03fe4aacb2085eb03e203e48728cb8875b32f442688431156190c34d86c51326245422480eb0362087424481f523ba58aca63913901de0a6c150829f110a246446483ad14e6325423283170f16497c417945329ce2e8468f43ad8c861a6c36289991392267c4658951132a1d3c4c989150d620ac42f185ad2136590409b81ff00ea4b448b487fb29ce322c2328a15062e0c441f2878d075e0eb412492b1255a1c2a464c1b109124774077821d26d62abc4fa8adf08ca0c5c3c5879324be232456b4919864e584a426ccbd089203ac2f6884d109e12240fa9139168a2252455cc93197a11246a380eb1a0611945378a6d03624dac10e848923ba58ac56e897f110a03bc14d829f1a8a22ac68e909b118224544b7831717b61e2c697925f1193043431482f9005522ae5368a6f091222146a2962b05420a6c0d891dd01de087456e84550d5a539c40883910716514c88c8c2d0f161ea418b8d2f086e24643e088ab1192177c5f24cbd889203ac34d8cbd0c86335c362899f119606c410e848923ba03bc222962b266630e4553928d0c5e22147478c37213630aa676c465192d0196372875900c9301e10e80ea92ff0c9410e8adc8963117c2328c7486173c9c797830b1e2d0be60c784b081d7301c17c80eb110e1086224844118dd0be6075888901d61124210844912fe0be4075848728be221c3c58c011a960c9cb54947108d60f944768ecf1426245c12c829b062525fe17c80eb110e25fa60dc5ed10ae20049e342f985f2301e60380ea968716445a14c07910e33b222bc0ef0f1609da17cc0eb11120be2210c88710990be6075888705f10d0635285b322e90be60bb86470892352c22b8c9681d703ac17c834116462bec6248c06868333e40bb80eb05f2067468385ed0336221440d86ed241e1e9400b87db0faa22140de848b0d7a07d489889bf0456050c09e83411836188c3168de11af2377c6ab851109e210846824d0785f2341c686c44115f5341e17c80eb044e341c67086ec9a0f17b417c819b080242440bb8f910cb617b40cd84012122089c0ce848903ea) (q (ReplayFast.packedGroup 6 0x209c412883f116a094c1ef890d04c609640be81711bde0c641898d6901560a7402c8910875f068422481b702a611b41d682268377068422481b702a611b41d68b4b0692424c4ca874f1326045c32183650d36276c53a8a7914ee29ec60081bb03fa23fc30c8a9f276e0fec9b5878b01de2b8c699866d0b86094c44c43ad8692424c4ca874f1326249432186b506ca1a6c2f189a7090a07d453a8a79084607f441b898710d621b43b38823104e20948b796bb07f62c9a0d1c46d134e12148988d4b142603bc19387910fd1054e0db81a12126264c492864308921114217811906ca1a6c36a81530cb631d451e8a39182e2c24414846923e2242c4378bd9106e20fc41e8b4b0f2e2434124833507fe05b416f92ab27f64d3443192fa82a706dc0d090931326045c224836501d61a6c23683af02a612540d194c726d60eb44648a35146628bc5e981fd11fe18643a08a9f276e1e2c3ca879701de0bec41e8aaf191e268c486833709ba4e7498c48c9834206dc0a981a3075e1b5484989950e9e17fc32191f111910eb68498993124a190c1d68c9512062f4a1d6d1f113d22ff20a9c1a1036e0ebc23686d52126267c4a889950bfe112408c836501d61a6c0a98b4b043a0eb45578a33145e0c940fe84a103c30f940f043b38b2e48fa1d6c6d5075e424c4ca85ff1326249408c80eb0d36242c33583ff03c306c49b5884903ea376c124833512860b7c173821b053e0a8c0f0804300c2504c0154153834206dc36a884903ea376c1d7846d2126267c4a889950bfe264c492892f08920d945a5815307ca1284124833505ce03041d68a33145e2c040fe964e875b0304192846d0d3620a4088890b10de3f5c4fc8a810cd61e2c17a8b1f01b608041d981090b8605b419e918f1131054e0d081b7075e1b545a5846d212626543a7864308920d942f68153146628bc58081fd02ee42cc3fd94e719160eb45ea89e3190d054e0d0846d036e424c4ca874f13262494321844906ca1a6c414811110de3f5c4fc878b163e09244018335069e0b9c115813d02a62f6a1d7c46d0daa424c4ca89671326249408b8449088a0d94075869b18220ebc81b8a1b1432044448589e903ea21bc57b8667107e20f461b87970cfa06c4486821d14aa05b40ff8aa7185654c484684af184929b6234846f17a51b568498993124a11241b2869b0bda276c64b8a7514f220a42348111121621bc593883f107a27a43cb8d4b121a0ffc124833502da1b520dbc4491a8e10bc65f81b714da269c1144513a6d606d41a4839b02da063c10082630a25250e1248335128529b622481a106ca324c0888b2307fe06dc1148b4b085e32fc22481a106ca324c0888b2326d606dc56e846d1a8e111461a8a6d14de07d45fd894b05420a7c12483351b220e6ca29818f0ea600ac044829897f70c945368a6f02320d440d881f504920cd403282df054210443808e3d04361d4c151962d03c20f4252fc1d9054506de07581b7112519b6336839c836f111461a842f197e06dc52f8b2326d629b45378bfa84c70a8414f8701005620cc13148b5902222d25fdc33727d609249ce82e694bf10bc65f81b70692297c5fd81a108da111461a8c07ad521cfc1f294a2836f297c0d08445186a10bc65f81b716464dac649882917f6425c47889f32b52351419b8a6d14de27347eb878b07fe092404d8d2f05ce0a8c2e18bdb81b6226252fc1a10892351c2178cbf06ca269c6498111043a2c8a4bec31f10062f2246dc1e703d62f62375c97d218104462178110834303ac6a481a1085e11142248cc51876353c4d38c0303ce1bac572929b24d51bae07589a718060d240f380eb0d36424c3758993132a2ca408b874f036a0fec9db8d3529c2349446d816d14be0e7c68a898f8ff6249a0d0c0eb1a922d2c64c842f198a111461d844903422ca45ed8ae50f6e190c34d9093132626544cf89150e9e232c232832507fe0cd4124880305be0b9c208898f018259b47df903501de5b140984bff8cb251925edc0eb193235245ed8b29212603ac4c98117212e08746014bdb81d606846a448dba12626543a785ed113a2f543fd8d1511b62f7a5a5c0eb112528fe0b6822e94634554a2e49f5831e094c1cd48d58e8a133e2cd9152845f026ca2e41fda126264c492869b0cd607f4436886b0f2a1e5c412890c82c320a47eb41118d6a191c2f196a3034e04441f5882908d2133c46988d511ae26142518713125e24943a795b1045e05841db49d188da1e644e88fd693b711142248c3882ab0becb3a408582aa052c042829f05c52746b30886c939b20a484748e3a116271c4e6892511c621b44cdc66b2255263e14d841117fe0c5a397c0df2429024604892ba82c31cbc0b048db831e094c1d1487182ee11043c8846d0c8e1a6cad4886d0c3e209c412866b107e5aec4c08983139222b44728705039204acb27407f8d4a01fa401c2491b2219b6900839a868f16cc8cd41618fd6191c35a869b0bc65aec401883f13a221c446d8767068e0584336497da76a2f5249dc11107d650ca486d093132a1d3c321889d131e17ca481c79111fd081e3c881e70806081cb1188ed106e20fc48b890307be096418c831301fa03ec488829c920706fc4ec8d6929151b7623786110c1e081c4bc95a88d33187c3358903040201d406087368223191c08843f5904e) (ReplayFast.packedGroup 6 0x238443695a911760fd234cc1a305ae144c21780f102a605dc1928a39147a02ac42b846d0c4217dc3c8867d10da266c438467d84920fe4323869b0bda27ac4f7874f118e245c4e495072b3e19b463187fb095a0d2c65c93fb0c4a52e402292152882585c65a465b911633022fbc42f18e9144e0d1836501e2044465d42d78fc2068e0d182d70a262bcc4d38b008a270b5c0a984490156046c0d1888b1092144c4d382248a2705dc0a9811b123203c405585ed192a28cc517846d0f220eb4645968d0b4a323ca368c87289e1d1447143ad8c8e05dc34d852b227621c43fd921885af054c05586210236068c445891910920d9407880eb0d3611a408889f713f22bcc592824903ea1e444f489eb13de27cc3a788c7122e27244a88a1507ca318c58f83ad02da0e6c1d1834f0ff60ecc58e85a52136249c16b9352876714744f085b3080a18b407080d9164215f21d6c0ab01d61a6c0f48b1d018e169484d8bd502720b5e0778b1b00ea42d20f4c6a70a3a44ec2d987fb0aa212b42fb41a382a611240558621088a100c1b280f118022c9c53b8a7b075a07d424281770c8e04441a4846d064a108c5098b992252214c0d181e91a465a3469985bf2a3e0a7c0fe83350e3e40c20f4c7b70a56172c5ce855101820b5c16c84ad204e40d47df89b50e2207a46d28788834707d41a48485084620dc2368d4b03461e441d7c9172cdd0eb65938111192d07f61fc931082a7054c0fe829d88822ab20fec0ab0446054c07880ab0d3617b40cd81bb0882112431086ed15f631bc4248221179a079c237959b25d61cfc24f88e90ff60ccc2ff874f22762d84b27959f0a6a31820ddc17f0ebd06862208bcc82a703c4055869b085e1124310815315662b8c4458adf03422a042368791043e2a6c0f386dd2bfe2734b3a83e5155e25ec0dbc349100506860a9842f15661124571836501e2044455789a703762a6a0a9c0ab044603c40a9846f03ce080c0558621085e03ac34d81a11612124cacd9471093e23a42ff874f0666540cb27959f196a14d4b5c41a181e2054c23780ab0c4211240db888b034106ee05586a701e211bc39f87fb215106de1b28153036e03c423781e70156188434d8333049206ec1a483f9288a1fec39f8b250dba1e44401967512f506ee078846f040611140758b01146628bc64a849516de069439f83271f7e209c412962314461c5441f92c4836f03c408889cd0f222c920d0c203164e336c39f83f92bf9054e055822301561884224842f02a608845ec41538156054c44581a082a702ac0758e4906ca03c434d83330492054c0bb8647022206840db822107f20d24ac9944508da28345fe88030ff61e444bd8983124a239443686992b5106de1108bd283430884600415384422bca088c449022103c60758a7d14fe02ac35c869b0bda03c460181e7085e11042248621198a31c46a786a71092222c6a681531652088c572832f08d649acb3e953f11d223b41f28d250bfe25cc46394e71022202c0d085c517ca34d48589175277a429426a936b0cae1ae41248513092a581cad382a30e660b5c31f86831bdd068668a807f168634d20a9c0eb168e32641a4846b180d03c605580eb085e11042248cc518e2353c44589a71a9a326419384651276087c59440ab81561bb405580f10c86054c0d0846d2126264c4cb811712a611042228c09179a23fc54f861924e21e2c3c88aad01de55fc30e942118da0cdc95385c318ba318446a87e6834302ac0758161888231c20a9c0f1015603ac0fa8441089231c4637846d212621244c9891502a605842429131043a10940778aad05360c9418b87910f3231b46328a55174231820b0d093132a259c4c9892501d61104638846d089231bc5148a2503ea1a6c62080f31052242c4f4821d10de199c41f883d18da2ab43c5879714aa0c944868c6103fe4234ae284af01de24020a9c0f1015603ac2209093132a1d3c2ff8c7114521124512846d03fa31bc34d85ed03362bec0bb89b32166567cb278c410ff6121489894e7045631840a485351f4903ce6328161188103c60558a2a818731048f88bcc815703ac1b281a1085e111422481b72126264c08b80ab147a28e460b846d03fa030c5ec8493169623fc30c8a9f276e1e2c07782fb156632e4a1092a7066e170c6568cb50b3640ca061c365034210bc22481b701561f8451e8a3908da07f40dd81c302a60e94849899f119625444ca85ff01d6224c14e878b0f3232e410e8ab3064a030c25083ad196a44ac06395c502e203c40798bce875b1ab42da9523244245d465680ef018216a409a429d885e11243f08a3d147211b40fe81bb212626543a78967132624944b7869b10de21b430d8827104a199c41b883f121a05f40b881ff043a2acc19283b319720a7465a85a32b8a423492a80f101e6263214ed13b2c7e5a7a0ddc46d147228f484989950e9e17fc4c986430d6a1a6c2f685e312262c243fd964f2b3e03042569215196a14bc4c4883f107a5aec41387972a9502ae0a981b70342424c4ca874f0c861124222842f0d360d245a5846d075a06ec1d781b507f64dac33680ab10061e2c11a9093132603ac50e8bc90cfa093c30c8a9f01de558455340ab8d36424c4ca874f0692190c33682351092564c2368993124a24541b280eb11fe21bc4368a111416283c5e4897d1046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6e36d8d48875b56ac68e4207844e081c65d82071156238c6864207840e1bb4217820711c222ac05586cb075a239423688ef132624941b8912d106e1a1443693950f1632e447c822a91cb10bc66243ad9a06081e10386bf11c202ac36585e503ea44c411580ef02120eb4477899312de249445586ab134e2124345851502c22394481c44118c923963cc96011fad22ae4708890875b081c2248d47134e28aa103c8e1040e340c21783ac840f22ac470820711c611046208adb18e1238e05581730d95081e05582070d9522ae47088ab0892353c56d8c9691c3089c1b888e306e223944704901937e17e431f48e5910a19e421048e1844e08ac1b888e111c722143f048e186e23384244884f03ea221489c89db08422326244884f03ea586c6f9962b08aa0a7c150834f06a24c5446448d5964e0fac64b4467992e119c60048c9ac362c443ac89328db71b6c1b848ab8892351a1b8c371112521c605581f90882112463690d91a951d061fe83dc86e31d0405581f906e22254431d0d90dd91d063a08863015607e444a88710e820dc432988ab036a20c4243945f1bd65324a6b88c9096649cc2208c6b179a55fc632846b0b2a3612464c0ab03f20dc43a08871112a22aca2f85e50ca6296439d8487036a20c4a6b8deb0d561af40c888c90f5e43146b4807103b60f82464c5e50ca6296441881b522e61374a6c48ab9456110434a8bcd144e310484b8b55022e2ab44c986c729d2168462e91c918c121c6244884f03ea586c1b881b123ba08743a086bd015607e432985e5112a1aac850868b136e296431f882b08aa49ec84483f509665142435d37f0492026ca50437186e2089a3b3c81328891cfe40790a8875b1d9c63a43718456224c3a086ed0e8202ac0fc819d112a1aac85083711a1a1d0439f83ad10c7110463643ad875a1fa21b8c48903ea586c35f85e5037a44c44258105020204240a38143218a52ec3d7873d0e620dc454147e9888231023a0c74111251d9e5848adb19891d7e421912c8e8302ac0fc87410fc2210c055912d03f11d060b988948e7f340c05581f9112a081e51581738d565af20b7cc210c420ccc23781a50f220c9c22288670bca1ae40ff817302de081c1aa873f01be4e7490e813d28951cfe1aa931912ae3cbc1e6841308224c540a187b10ae602fa0aed2eb11d6235c47485ff034a588c32f81e702da065c0e4820102ba059c01782068e6f4c5c4ee93350e6d1c560df825d07bd16be86785af0e011c4608194208dab119ca4e4699818e168cb1e467d8b9e0da20aac1550c31161e2c391c68cb70644a9445f79ad243122aac469152d144e8b089e887eb574c84f43ad91de256c61843038606431218cd0cf238104462c4811125e907a61928ba0834727a42aa8a1482a71e645319378822348bc36340f18b1646a2075c57d002d02ae07586ed088203c4088846f03ce080c0758153023602ac34d844918de1a9c4458c6d23ee319436c8a9f0dba539c2d9851d12f6470c2a84111834603ac05581110882087c5e64111888203ac0d081f5037617b40cd81e9109202ac353885702a603c435c8a2514522bec088846d18821214898888b1bb231b43458791075a3a5c7d441e9888203ac45541a38dda03ae05581e90fc210bc32d80ab02a6046c1fa80f103d21f84289846f153e252425083e503ce49ac47889f311da245c07a80eb0406124c0d189e90f2256a42fb8319104606d4ab44513911624620f4c3f50156188410181a30cae03ac0f483fb0692144c424888b2b2622d433e8a7314e21c4233ec3f502a603c45e380eb01e2054c0d180ab0cae0fd4310832503d2144c424959307f60d2445a91f70cfa17b434c81b503ce080c52d8a5d24d62a7c3c895c911e2271c14d89f30e0a37bcad485ab0d06208c8b98d048cfb005c33e469987f60d2445a95931092080c32b811b1cea19f403f8711277e42c233ec20314c21c42289c1a30156054c1fa80f108921884192846f03ce17b493580f511da245c2898d4b04920cd45a2955b05bd144e07596aa83d31a6c1fa80ab02a603c4310846f0406068c0758495298e19f44458513146a325454f91f72a7e25ec64781e91915144e1fa80ab02a603c4310888b064a11bc101811b0bda27348f681ad2c3e1e2c46083e50f2203d43cc82491a62144c68f80c726625124098816d0b3e01d41d18d0f2882204485793bd1f0119f607583f504061254055815301e21124310832508de068c2f68c9701ea2734b0f879107ca352c124833500ca3d9452f892087eb0fd436a8b8e87eb02ac0d1865701d61a6422483f507f60d2410f867d116a284450688492b261c460da834907f64dac12482f904c637bc5098d690112097414783df000618e498e43f58156054c34c8449064a0fd40d180f101d61a6c36a8a11141a30045e986a711162ff43c889e913d627bc4f9874f118e245c4e48951142a0f941248c6317ea07a45f880c70b4a426c09c80ef00ea42d4854898f17d907a642486a70d7217b4a73851d0b6607a4408840502da01fc07090a52a611b56055821f03451a6631080aa8cfb087c6004513a9ce548c408807e87eb11b407842d78d4a2e720d1c1a302a6046c10182248347068c65d851305ae215c0d1836502a603c4055869b0c8e17dc2368621085e28f451c8325111633043c886990cfa) (ReplayFast.packedGroup 6 0x10843f0834914f629dc0618621066e088c59381a502ba44841f293eb04920e6c0c69133273a0a7c11e415da8e223ac46b84210fc20d2406186210892127c12483f927420e6c974816d1a2619348a641038052030c0de84490fc218842108a7714f6348c110848503ea44c41a48ae30846284cb46885310a20a7c69993b3021a1c0440a9466810b0d248b74029818602ac014888b03f100a601480c30d4e10bc1b88813110e42a46624029810a040c0ae846d0186222c21784410c4200a4409912d29ce20dc5ec8cc125422c22014c0c30c9e222c2958029179a31b45138afb144a28a40f3916311da23c44e489f30e0a0894a7094fb18ca164462e415d8186193c081888b044224640de808500521794236842f088218840ae8813134e44b4a3e8ab3198228ec41b915f0f2221b444093b313de0f9465c8249118e245c4e48c6282bb11b443386a70dda2ab46368485109207d43c890e50da61ec4632859920d1040e0618085040e222c236864f00521a9c2b4842f0882188436c815d1026534c0c6819502da42a43c880c311b62f6451d8cb51612069436e8e270d3e2b8446988dd1972072410085c102060cccaba415d8186193c0428029040e222c21784410c421b643c88327088a15a423686a70dda2f345138afb144a28a463094c903ce1b74aff8e2716de1a7c57083e511ba208c63283330b820e140ae830902de3e4c10085371f290e1632780130e6e0e1236cccc102e631b22b4c085040e129c061888b08da2b7c54d95ff0e16110431083e50ece1b62253c11b0449081e2b480c3040e534c0d085e50236030c35386b908da11043768c6d2a72121442484a6840f081c2b4c0c30882088438589a71559081e04281a10236246408d81bd0186193c01485e50d7210bc22082070c06518c2b489a7147619068af912c8ad311b435386b92a021bb4636953922be1214253c1f522621e4478f95e0840f030c0b68441085e046c2f282071026269c7388cc1196a32b458484ad018e169403c91fb11864d4a103c46d0d4e1ae490582ef0dda31b4a9c8acd090a21240fa87911dd615a4af04085a1b20dc40618207043e308425390d9036a193c23684410dda18845e68a27265e222c43887912bfe389c1f288c103c601d40428aad0db24a5c24e85ab18b9081e86c820706e3030c220888718e1098e4438c02840f081c06181a102da43642f286a704c6088c22086ed10e22f34556884929ce079caca91f721ae17fc632865f0402278406087c684c711b4061844104461b62103c21f0185068644580c282c316a4b6840c3818602ac5f980c30fc2081c06188628233173c5db40f3823608a2061c0f30c821a5410380c3036a098c32985e502320dc40d081e7120651bc1d6816108da257441b84212992110422294232132302434cc79f05422f8a1d6c6bb1066543a079c64101e6068411481e70d2a081c1318119075a110434c43ad88820eb234cd24718c10eb651391b52392163c62e41a181e606820f4c701101e1304b4240f3818644c407781190c820eb407981e90d3103ce13186a901e607d42f2811912064394424842081e70eb4320869501e6030c89880ef0db7165c3cc8ac6875b081c10e8119053903ce10380c30232098c07983710d2a0eb4220913101de08740fa86bf0ca6179463881e9109e296463086a9136d0eb689880ef043a07d435f86530bca2b94427945f14b21e2c3d289b715ae1aa40888ad081e7030c8988207043a07d435f82630ca617941b88d4915ba213ca2f8a590f161e944db8d2f064a1aa41d640c38db603cc455811914561fa414e84410d2a29b45e680c3139a56449f286490f16168c6328c5d2a461a62079c1190fd21b6c10382630ca61afc0d881f5115604641b886410882179421088490d561a2c28a88570d2a11a44148a2514522ab419284452846302419a90a9101203cc872852318c242642d195af03d2031c3a983d1132626544928967121621bc2a1883d061a43fc7f940f381e62b0c63248ab82321fa4455811914561a5436d820704c6194c1b881a107722734220864918ba1e6404e92c318c922ae10e820690d7148424e84b70b8e062caed46db823205841b88885023210820d0c11903411a662208c608c83046451545878a2e161a131c11901562cca08cc2070db6219c4708119015634dc5fb88df03ce098c34c8ad884c7081c055837102321b6c69b8bf711be1a543208c9107f60d240da8fcd1a7e11bc0f3886712ba20dc5338a6b26d6491c6958445186627d41a488b50b86564c13181031bde22641a186770f3e2ce2320d1ed0c811b6e36d886b040e43642248d4e90d7081c36d811909ca08a4455820706e20cdc0c9865307fe21aa455c20721b2276a36dc119040e0dc40558d3717ee350446f869509ca324484b81170c83264c29589ad0d8e56bc32086490b122b646858d2b03c302749614119840e1b6c43388e10db622ac34a8867040e04641b880ab11be087456c95af132626544cf89250bfe25442228c33089234fc4d38c9108da0c9448584a10cd60782455c207015634dc86c94990db71b6c10380ab089222ac6a090d91a9d22ae22481f5040e06c408c83710156213c244821d2c56586c8ee888501de276c69f8a7b15c60a84329819311560c943548ba11a45238686c8890915717944db83c52959)) (q (ReplayFast.packedGroup 6 0x3d407f8a8c94472ef43c98baa943b2db423c8b8a943721b44208ca4943300a46774a1185620cea021c0432449283e32990bf25c25a12506c4831af622f2505c223162927e60148cfa848b194c12249f7a5ee0a62122c2451819278e2408c78851b179414649db83b2549a4e8c52f19b926ce1118abe935b00a4667499b926233ec50b8c80931f1e443cc8ce4931b1474b12497d805232024b8c02919491c9686787248123003c125809092bb20b41ab916e92af00a455f41a18b7606849e749438f32163407c92ca927700a462b493399ee1de466e4931805233f2497c02916290d164198344924f18c431796b0923327649e744c98d7e1322489c7b305c524461248335052501961268064921b1e2c2e18186920f194c51845f78bee1eba481c09d29612396389927c91c71ab4b4f95232a66492c43248e1802e04244838e3e91bb06241a5918e91b71fec89d40e981d21aa498f48d5866a50aa469c1db2a9d22ae60984ec9133173c3f3487180ba0012431c7b711291fa657e84af15fd1f8623492ee8f8f12b42b447bda5021714941850c8f4317448be476782da50d20c6c18d11d91cde90f8c208e4b4b1c21247178a3a0eb4901470ba416549a382c58d2c751bfe240910e8dfb2464b0a442f8d0e10ba210c6fd0841061e4a388988233035c08c4145830e051236ec0df0f791b662c6922c8853213c21444538a72114a32dc13b246d18861c793dc8ad31a6cacf44b18ca6196a253c5bb2995127e3d0879d0f4a005c38043bfa66e0efa24ed4c72c0d119e409965288930ffcaaf4445890e57ca220c637214910be33f944c884316f437f43bb8b7a58ba1d7c6bb2a690e16351864f05ce0b7c1b8c0b129090c1641981a0853b441c28842458fe20912146c0af2909098e419921a832b07d4351864f0d7217941a481bd090a531c0ca81b390a2529a0d0c639105a47aa0cac5af10660c120c6c9730b0d00e60da8038818743941fa40ab83ea213c8988f1f28bd00a60c680ab018600a436581f90d82222c4448d3f16ee0a320c6c1b3032a218c0d0818d0236030c0ca888b123200a40d984b1085e1bb463a8b09198a2a5c41b912c836706840ca8849018600a44458441225a31046368c7113d21e444f989cd12a22f3450a821f212106861b881958fc206540d0818d018600a42248d23018e06cc10f8029192e353c414846903ea2c9c46a81a7064a5a3438b8ae9152e1284699833d1a2620dc4a48423124a223c10a886f0f1644f20d9cd2302361a8c32785e5091243ac44486d319da52146a585a51e7506560d0818d018600a422487e1064a087c67681f5192e046c35185e5032a2c9c46a8d4f10522a5c6d6883721ca34ca0cac1f50d461794427848921ca0fd40ca932b08a9065635c86a30bca07d4427868b0a3e1484244961b2752193c0ca91a70056477403690e126b2068e40a947c8343063406186a30052068c0d08449084230042338d23208e079c06383ff2a7e58f4438859f24d2344a0d0c1a10346030c35185e500521ae40d982630892188443884211802119c444819303ce353c6108c79106e0cd41ff824905ce4e8416f854908361a2a131c1b30342030c1318889152a0a746a78d5f19850a7650b843d1989098e6a5843d198106ce061864f0346196c0d08e5d031a112431087e10842300453b819326d6425c24e88ed1a26231c2d58249252e01d40d9899c8347129c0c641a180522e8a0c6c0c3031a098c0d0821f15010686131838515ca00a4557829d07d606840d18ade870b0a741b8c8870185098e131818c853b06341b882638442030a11ec34f231d0636061818d047a4364111829c847b00a4061818d047a11ac445826325aa425c4758931110e0e146a68b25105227341f583bb05ea587a1c2c0c30052063411e8263110e425c47889f325aa079ca3b89e907d62ca2131c02903ce030c44586a3192a2c048d89477212210bc40990a918e908f64458bd317fa2bcc1f58a15129224944f48262831b08f40c6837188922b8a11ec029018608f44448449192e33b460088d51a9e443cb0f82f5139908f654a802903ce11246a588d5160651da0cac1952a51040e0c5932e805302ac01481031679063611180c282bb23a44b892268207030c0ae8221037a1a8c01486b9020611242178cc303ea44c44478831109e26dc87041038186040c0ae822100522224b6a844914ee2b8c6a7832508da1f8424281f52262511c0778d330f32108450983490536108c18b8837075d0576014844902ba06343f084212b72223a0c6c02914f629dc08180c3111e1f840c68420840f278426e8d68831b213c0b785cd0d46023c0df834928be121c1fc8ecf04be1c920b7c5cd0d46179428e89e1285207dc59594a91ad1057608180c30d46193c01488890892353c600846d03ce10840ae8ae3044a0c9407a926b153e06d40c983fb11da23c446081e312e627cc03a89d1026234cc06095328207040c06186a30bca00a422487e10c42108453b8a7b1a46353c243945f0cf213941a491ab111243ac5098c01164e2e640f28d4b054211ac57081a52a7e34cca3b8ae30f5250a41f291348207040c43380290892348c4478029089230040f3846d02ba2b8c19280c701ea2a7cb1e8949118223742cf84a1026244ac68983e500ea05b492b822482bb00a42248c0103ce) (q (ReplayFast.packedGroup 6 0x337c21e8c9c814f00a4639843d1905020e360822b0106102422c80a7125e07d44248489110a2e14a7381730d9658ac15089a722721e3430581a71bb623bc4cb88d70c9600a40bb8541248a07245278ccf00ea4a045d6460b8812020c4d3897c88b3020c0538409134e24bc477899711ae192c01494e502e61b2c85981770ff6539c2a0924512fa069c4e581c9199e0f9403a8249066a51a2204c6c104561b048b2808329663384053884f0cf207d424491391191020e014808319490d3612483a0810707ac1a6892f07ba020c4218029157e2c3447789950bfe42cc0bb87fb225644ec2a04083869a0f74421892f0106029c89680291902069c477899711ae192c36590b302ee4afc3fd81c907ca01d49fd824906664d7c95d43dd887a27e21a6c6c1045645940538083125e0f741a683370d9644b442382491c0d0f76014891319f9020e4b883dd0d82020c204822a81071d7c0414409925e23bc4ca85ff01060f744428b85091606f4418884303d6029c365964f0182258c22c43dd8d8208ac04194e5125e23bc4c98925014e06f401488e1066e2d4c1a686cb10261aac8968409106e1a144238e07046a182c3208393071a20cc1ee83df08b61cf447c8cfd0a5f09e4436434d91de26543a785ff132607ac34a86b10052178c859964f0ad21fec256872f19fa21044e88988810700a465281eb125e23bc4c9896f132a192c05386c100524594a59843d010608ac41881bd0916535c19b8b530812337c1a6880d093e483caef883701de04243098ce8869b20c40de848b29ae0cdc5a9852f10ea0d3424f452fa41e577c09e8a2688135b6c25b874a810707ac3a785ff014e1b0435880290d96593c2b4822b095a122cb6d8cdf0a7221fc29785350baa020c2049066924f13b4173491391de264c492892922b6325222cc21b110604040a38912814f249c22c888513f200a4053492796ee150c49791651092249c586d12d0d95249e47789950bfe264c0148c1d21661feca7385410196593c3358cfd124a3b0c6404543890a479a22cca9129662ddc42481f50052307435f86950d825394b15928d045624240fc9093132a17fc4b389271d1e11642a085a10ef6032c2a186692c9d15060148cdc88b300a458685a10ef6032c2a08459095e2c3c60f8b0a924f12244934b858ff6204c85981f896c300a42288b6096ef00a460e843919492d8621c8ca696a71b9c12a8e06944f289c1714b2386522d4a258c653164511d63db8474895712ac258490381d64c8247ac2b12aa506fe0df94ee8d33214c34c486b8cb2240a254d0d911e9125e1948be4840f12a41034087810e4332152c49705490c06180857e896312c44354b5b8bd631ea4aac36518351d2e19b874a85830b044aa40ab8d7e02aa181c081060504463488110936f18cc4db42478d46091a2fdc0ef0bf60a8a5aac0e116510aa635690f905511c9e28e85b1216245048ba42a985520a9c39380bb0ab21b9c00889090999025e32c809696a703e4a554b4b910a33f22b2c7990ac919862378660968f037c2e78a6c968b00a45e04b3f967e00a45f549c580522dd2330c949138a045c49286610cbe38da5a1ccff00522f0a59ec91f17cd2ce6ad78b9e96673e5481d85ef208528de3218cca885308ec11c8429146d2ca611c92b513712c9e328809f264e1d748648910964b16a42d18cc692db1b94972409787f606d40c7809703c525a64c0866912d10326064877b026a25b42a04b2383b257da590c079287d2c7e0f78b6c963b1b2c5d749f993f22efa239cba9005233a2231c46308e52c6e19487930ac92c4690891d896073374667892319dd2c0603390de93bb193c4ee8afd8146018e031806721c12bee548888b19f52ac63238177039120ee4438bbe89fb1ae4610952709fa20ea542cab100522a1257bcb2b081d2bce4b78ccf14ca339a4c7c1e717ad11d64c78cea88e711d42398c8488eb36a423a4919a792246223ac47517a12b96a2f91310f1646ba571c02915e1156ea61855b2ac528be0148a2e95bf16648c94adb80522efa56cc5992b9d068625e81a095af148406c82d695a304b476a4acd82da0f12563c6b51052481c8d1412ba0663c9c0958ed69587049c0968e9e957b04ac77f4ab38d962e02557cabf199e167c66e4aad97821e645d34aa780522e4254dc02916a52a661838fb8952f069432591b6952b0454a4380b90af52a4667b8029177104ee09d95d8950333cc53fc029176903ae25484ab01d529f60148ce294f718c40f14a798fda4f123c4c00f2d051e1615882aa8daf1e1436b878894ef02c416c92b694eb51d498695bc94e72a440148abc81c70ac40714a718cee5ad2537c675220129b633b924c94d706c410d4a678ed61eb2402ca3b1009298e9b4835c94c31c8c02a833504ad217e9f1885f0f69297e352923c94bb1fcc41a4a338e620e22514ca291465296e35482d08fdf21543f793f90fee0e7c9424a3d85620aa251dc6bf2cd128e68d3821a946b1ce43da4129a7721dbc9a696888087010c14c40d38252034a519ca91064a2e12068c0a905820342165c06b086d034e01d82cb0a72114c5ad80d294631cac88e4a2b94562db42388b64943b2874517c45f08da2de2515c45f08ca2d8a514c329064e2a1a511c7911445289e3b895ba9383270407a80ff157127064e08a98944b) (ReplayFast.packedGroup 6 0x616a6a86c482eb1a0c8b94161a1622f7a041d53710560a9202bc69907dd00fe01f8057110a020c0148cfb026f113c62b4083826e12ac04190d922ca1b0410e8bef2c5602dc9b58161005210a40d88a4f0ca6267417c934e807f00fc4984137805200fc02b8b4b026e00a46778cfb1892315a09bc4ab0d82020c8b2821d17de06c44278161005210a40fa805726d604dc3d28c2d0c5218e494e86af12ea0be499f413789564594b158083125e1b0410e8bef0052339c2cb82cb010603bc02b843700c2235436b40578106015c32994e50d8212ac10e8bef0362058401484292966213c0fa86bf12121aac2f289b72c5618fc3b9882f1056130202bc02919ee1b0449785ad03f2190c34a86c3133e232c02b889529ca020c49786c1095608745f780ef091207d437e81ab026a1ab406095c280af015ca7286c1010612ac10e8bef091204dc3a4845528aa05d209bc029125e16b40c281f880af00a4a7286c1010612ac10e8bef01de06c449785ad03f2190c34a86c3133e232c9158c1d26d658ac02b819d112a04dc0d5c92f29ca1b0404184ab043a2fbc07780290dfa2e8466e419d8cb21154b15884f26d608742448017086e127400784d9112a063ca739630831f0e441c587c0826f043424481f50d5a5b345aa95c280af53943608083095608745f781f9033a043422a8351005203bc0d8892f0b5a190c34a86c3133e232c9158c1d2c56213c9b5848903ea293c37e8b29174204d409b818f04a633740608075212a51ac02b967322cd0676014892f0b5a061632186950d862bcc4c9405b833a1374865403f810600fc36d8bff15a500fe25581f5010606c435f8695005224bc36d803f0bca194c02d8b250d8e26544b385b51092428435589090a2a148c2928929018e14bc29f880f101212b4302818b0322376c380802b267e136c1e884b100e5016e2f288670a3a3a3c8b2403f8956020c49781c303621a543588029146e1b144c98995133e259c46585b510ae1e3456987b7164a150489891dd08b626b449480c700b629145218c7d1052279c96b866b0cc6199c41f883d24aa1e5c4d4853f0e1e00fc4d286e3137623443c096390896139c0c281ab1309016e06386950d8a267c465899512ce058401490c1248a12bc46f817d02e2423470182b12c72199c25285190a361c3436b805b13ce209c4128829145a462a494c0290f1a33722a0c029125e1e345928ad30f6e16d442b8695146e1b144ca896702c203bc4d686d70562150467788df818e00a446d90c1095e423470185191379236e0bf92448f1b12ac36d85b503ea295456946db925e1a5424b88e08daf1a540148c1d2aa62cc22dac86722c914be32986072d8605b425691fa895705844b8449781f21b6a1eec4ab2dad05862da816107ba020a0b0c497087a058444289f882c30584014849703d61a543588cef19fa178c8498841132624944c4851519fa2104201847914365a4429745b58052236a0b0c02911b6020c0b083dda1b20f720b0c02919de00a451b86950d8a265421c8c1d0e9e020c0b08ccf19ba2c0c92287fb02da51aa0b0c161092e22141ee41618f1a05840148a370d2a1b144c989250a56237c24b8403125216d422d8215254e1e2c50d8cfc8b6b125c014892f087216d404183fb074a14ac1b287b7038626b42d48cfd08f20f74828906710ae0fcc36b8991127124be3c6895692531e34014892882c31a540148abf199e33f40b08c8092532afc6678cfd19ce09e42d480f923e9244e2d085951482472466a4901865203e409b48ef87fe122c41888dd27a9125e014849711b710d462b449791de00a43c68abf19ee2d244ca85ff0b5a07ac041849702da064c21e912b11b5125e0418497036254c224bc8ef00521e3455f8cf70b5a07ac0418ccf0c92125c0b68193087a26a446dccef13f233748c8884311b5125e0148ccf11de1e3455f8cf71692267c46589950e9e264c4b78439183a100c04186c1296643644218cef12020ffc124946b07364aac3fd953703e22c0c35690e519ce177c24b490180522afc67b8b49133227244cf88cb132a1d3c2d680830d82212c3c586fd0fa251ac3fd92d1296a07fc6b748ef80521e3455f8cf71692264c492915b19f921fe5ee82e68f1b0874041c6c1010608aa39fd09f06c1130685086ab0e7e1c021f7c24d0e0106762f283ee82eb0fd4b5b40838f1a020c014819d212224bc0ba89cb190106760418913033a1afc01481bd091620c490794d710fe07d489881010292042409e8017125e23bc4c9896f1252130444289090a2a58d4a7d94f715ca339a260c01701de1e2c3608029112a23840888cdd0bca20c420792a909821b8448094ae9253020c489819d241e1e2c43f8029226203bc084892f11de26543a7899312de04f40a486cb216615a4b058ce7095a22140888cf719ba4e4428a83d29227244c014892f0c9623bc4cb88d70f1a474c6404913a9ca020c35f8029125e21fc0fa913101de0524084813d1276244c67e884911de264c4b7802911c224a436589090a2a4e4c3cc856709a2333c4bec651264d24a647789950e9e00a42b48279095a04442078cdc9227113c4fc48e18052339a43fc0290ebe1e36041893a8ebf10d465246138d5a308c305c62d21c911660148b05087a2c5a204c02907ba32920e4c029193610f466841738052)))) (q (q (ReplayFast.packedGroup 6 0xc0e824836720a10bce6508c9b095e3272172c2e50bbd0ade1fc83d8854f190c34786c5133e25441978053094109760b6851883d3045cab7416b8dfe0bcc8df4097812e058205dd1ff0a1902e6ab88979221902d62cb846d092e197c32e87830c3621a204ac095106206d41fe930e812b02540f48487091602e405a95d128a902d605c81e910fa122c41881b5012a4f3cb6c809b110e09749d180b5017614a4605816b054e08a20b5c1e90916221c11485e50ca6296404a86ab2db2026c05c80bb03d221f405a93a30a525a1427c8831036a4f3c74986bd09f6181c24390d902b6076c0b58c4d07be0ccc1338e3b074e30740148b4082d70f2c15b40b983d221f42458487106206d404a93cf0c06194cb6c809b110e210c41586ab0bca296435e8909269a05ac88393a30172149c29487012d0a1fe427d8e9309f20ef41e5822902b60ade19984a905290a9e15382b70b1629f45d242b799b200a45cd42a78b2a244c2d08029172d05ae04d86ab036a194c0c5816b0c0a0ef474981e283d320c435e809527da06d49e796d901362214421882b0d561794ad185f7106202540da93cf110a210cad1809b21b21aac35e87af060615ba04ac6532db2221c44288431056436435585e514b21af40da809509ba536415b82a710fa15b42b9868b0ade12cc0b481e889671af42f288430d561a2c86c818b2ba24e8c4e193f72d0a1ba42598eac8adf20c40da874089671aac2ab42a78d565b6404d8095036a17943298a591056221444384dd056e0a9c259818b00564e8c35e88430a4a1a2c05d88650a53203c40495ef0e0112ce04a81b52db217943298a591056221444384dd056e241a153c82b0bca194c52c84dd29b2210c04d86ab2db215e42b7857511664e1405a80cf0c0e12cca71880929c21c041538774856f212c24586e11371025604d90d90bca194c52c88310d7a06d45ad84e12b6601b404a913109162a0c15b81db03d3270c303409583d20ff404a41e98bca194c52c809b09c2006435e883116b65b6442186ab03f62424379852903d2210c355880910c91bce35e88310ca6179404d81b52b662d6c86c86f706c222ba12ec8851521025641881b5261e1aac2f28103090e0f84875825d012919ee4e28ca48c6700a43af444580522a4a19dc029140508be117802913fa27fc3c78a08845f2944520878f148d085e2cc8593199902fe11c92c6813702fc04d84d70de21bcc37786f52ab221ac2f28653036a4e9ca3140bf8bca194c0da88df013708bc04d8217036a111486c86f107fa0d14419825f07be02fc19d8089066a20ac48393f729b2224a222c09b07fa097c05f8217066a2a0c449433b8ca651749fb8003226208a205fc09b042e0cd41fe8833036a097c1ef8345045e194c2f283ad0dea1bcc378882b21b2438439d84df06760b5416d827d043e48d4001818b27ee00ac4438413017e1b4c2908ac51eba270401487492c4e288c539433b8ca617940da82171066438426f86b90e6a0ff412f83450d560a54258892907fa20cc0da825f07be0d1437a86f3020610449a282e4842f026c117833b0ea60ff441981b504be0f7c1a290d922f6085c22286070952194c43080e90bbf385c248ca9b1839085e04d822f0676097c25483fd0ea6085a222c6330fba1d0a117c09b10661bcc378882b036a194c86c833306720ff412f8345045e088c1ef93f722f611144494433889610cc21f8b6c851b035c2908404813706d432985e5051a12a41fe825f01361cd4148409b836a1794329825f075a1ae42488291051e1d4c398875501362a842ef8e891c8a0bd4708428d90661bc40da865321b21aac2f2828d2152181c43293f70cf60f44457c3fd07bd0a361fe825f051a2f843a9828d17c21afc14b809b11a10a362f28653036a20cc31f84df07a21cd437a86f30de2436435583fd07be0a5c04d88af125e062c9fb934510920a32497c1b50bca194c419863f09be518c37a86f310561aac30294e30a924d140b493429253087c89248af8ca606d42f283d107fa20cc1ef83450de21bbc86c82e3082222bc157411f9252047c0938f3292533dac0968f0091bf2f84a3145e182b21b4c2f048d1911608a2417c82f005222ae2258c56905f2d7c21f8b8690571aac0da83fd0f8103ae0ab814301d64c523e0c6530f81200605b928d216e1a2a3e1c5e50d520374a3f42b39e1a0acc4a243ef871e0fba3e0c19128c11e363a785ff2c9e53f42b4471183ce488c97544e789ce4baa00bc711002e16f44a343759f320dd41bb83671ef11e067cd83671f411d2607a80f916691b8e340867b0e6a457a1ecc34b07b11516126824b0a891b6e99a931705cd1b5e549803f15b916c62d8898c8d5f1f0c9474663a93655ba304c9d5251d16d64e985508b0702349ec453fa19e35a429f802a8a8305dc7aa453f88460d6439240958bca5b64329802b14b202540c8923482ff1a840bf88012d2d14be2d691c48a37146c31d84dd1371146e76e85830d0e28e228cc7fb073d139e0d288eb11ae2ac2255c68122be1cec51d433f977e0cfc2558bc089b308d411c82de898315f42bf84db071112ae59d8b6b090306b42408ef32139129624194cc804b009400c8011004210a224ec5950b5a2a32214d4c727ad0fbe1c688ab0c110a964069044835716f426a91d11231067632884b70775) (q (ReplayFast.packedGroup 6 0x52c08c8a590e46221415e868910d621244ce875311320efc18fc3f9091d0af6072811914b222142e780870672011c2a484ad046a0a340a580c1043a222c3568553225a006c1d889d328961d7414e807d057a3a3c0f2831f005200fc36596bf16250c7e5c3842d13a22de45768b63063e2ad208cc5cf01ca052c35685510a52147c4328339046a226c1ca89890ea60efc44c40e58672039206bc5cf046a006401080d7023219d40ad86a906b1041606b81f32aad039611080e51121011e026804702b5039604380e504ee201a072c0e501ae1e743c2962b11122002072c0870b9e056c08280e5292e0d6604f89d281cb2914072410584422942043c0870d52041409e8147292e007c4e98a0915e90d4e014803f19e9041604386a90d5a1a940808105046a0cdc53e80df00aa1c8c4e9802b04922bd410e819b231e224411a849f0f3a0d64add801e810f040408285cf046a021c01580550ce9021e11a83390b9e021c3f387530e3a0d4c08081050026095c06f821516050d4e08281010492093c11a802b03e21afc2f582b1067204f400f4251ab1a0fc437a40878672042408081050b9e08d43b58087049209441278a090056007c1c3865b077e1ed437a878d0eea22141a98af70ff10efe3a99414810f173c19c8101020a08d43b6824b01be261458687530e7a1ce410a8087043a0a5c20083e3077e2902586c76d049a092c11a85cf0ed604243da8101020a037c43e8b038a7e29023b6c5cf14b204f4207476b820204143b6876b0aa52946b15880194a2200257bc3990c42463a528c029132300fc67945538d7e4bec11a802b132201542a9438787260e1c8c7480796c220064fc8a51170d1f0e40394b48de71aa49c585c30a3a4c149c686bb0e821bcc3e194a8892320cc870441b88361242158c2b110010da61b484908db71b6c2484091812212422a2c545092102fe05f849085670ac4159453f8a7e1242032c0650921136626c849080af015c24849b993721242579cb4d092119f633e849090ff21fc24848d591aa1242012c025092110a62148490869b0d342484927924e1242393c2b10e4d150e158854295bb52dc24842a985620aa256bcb4709212b4e5938490839f0ac40e74ac595ae1242554c2b126e11e261588788941f0ac450747ef85621fba074c2b101d11a6634c84909223244424847258e4a12424fac9f5092106de0db8490954751ac2484385870a1242464c8c909211cbe3978490916b22d424843b38766124249ec2b1127924fe158893e91370ac444d4aa185624ada2f3c2b10bcd196e158865a95375384248474b8e96124236ec6dd092123ce15888f289970ac42654231846212421bdc2b106f52a36a15849094fb5b6c24840a585620292539c2b123e5296615890be94a30ac4b0e42df85be1242527c2b12509292e1589416948f0ac499943bf877e1242522c2b12519290e158945a948355542484a3baa06124251cc2b1229d28de9f58490945b4eb4248492f925e1242513cd910921286e158935094130ac48ea4a07856234224ffd381092127f6158926093f70ac48a449e78562417a4ecc2b11a2d17f615885fc855b0ac415643f785620fda4eac2b1216d092e125849084a7094c24842578562095a16cc2d909210b6e16d849081c3038424842d585aa1242150c2a1092127461588b4e81b3036424842498492124219bc33709210cd619a8490849b0934248425584aa124216ec2dd09210cce199849081ab035424840db81b6124214fc29f0921200e40184908d6b1ad441481a71d623be24e5c1bd28c5250e78682e785ce124206fc0df09211e0e2c689430c361e0a0fcc1f9175d271615f9006937b26f416382c91e823d2c2f78f06937b2ccc1698f28883709241fc839a86b705a420d92ab06b51b8e3b786f4895312a437147c389521f0a2a2c4a90a8902fe25480be8a7f12a429f451b8952146a255c4a90955015e254805680b712a402d48ef895223ba4dcc4a9268926b6254933e835712a40d54429895210a24d4c4a9165124662548918834312a40d04805895220124d2c4a9147526762548a388e4b12a4392431989520c62182c4a9060916be25485ae8c8312a432047bd89521ef238bc4a90e2d05be254816e832b12a40ca43b389520eca4c8c4a91655021e2548086931b12a488949898952514a4c2c4a9234d11062548440877f12a41df49798952576a4bac4a928cd25c6254955892af12a4aa349478952431a4a2c4a92a3d24ee2549446927312a4a41493189524aca497c4a9273924a625489d8922712a455149078952480a46fc4a91ad122ce2549280915f12a4939486b8952457a434c4a922651e3e25491348f1b12a488c4775895231523afc4a9181d1d0625490ce8e0312a486946ff895226e237ac4a90e0100ae254802a8de712a42e786a90bca52fa33ac4a915ed198e7f782c91f850aae17294c105551136226843f171118de25486370c6201a46b490e70055197684f9131271d181e72090f11ba50116022950c8bef00a44fd45df906208dc11d848b037a0f8a2c5c33b149515ce16f8945092115be5298aa90aa915b6b19820a8a5319d498545278a624fdc3fb88648a33315c27cc02916bd12ce5b58b7522b22f02254ca070052293a24bc78d11d10f6607a846b0cc50e9e2748eec803f007c171c2e30921) (ReplayFast.packedGroup 6 0x1dc05b831103da041ca029597111207bc14b83e5049d04ae192812a849f00a45e08a932bae2cea0f7c5bf00ee02dc18881ed020e043c03691e90f0a0cd20f6c1790a3a0b5a083c88b0052041c5df81e988862d7a083c17915ba07a43f185bf148a24fc316807713f607a408381790d7208e4786828304461b3c4a082b108e2237c12784f883d301dc0838179016e16fc11c81e903da1a8c327888b0c0a39c40a388690cee4f9c3c282ab13fe1b6c390857711be25120f6c0770b7e07b450481470fcd07b644483110b5e01dc077829b04720cdc0f689ff0f164ee43d1888b0286088c571871f2ade23b448b831b04b2244414b8057103626fc20041ed82f207ba0f4c1e902f201dc27681ed03df0cdc17341ed89da051c78641e980ee041c0bc80b7062208e425387852b76050c19b84a70caa22249dd94410e3625c43a881e900aa0b9a0f4c53f084212520dbc7d52a4505e603b8311281202dc2df81790d4a14742a8804f027a565c53b80cf0a061f54149417980ee0c4405b813d224d052e0148bae80ef222c56d8447005222245e082e906220cd40a584d5005216fc59d8b9f17221074549822311120c442d7888b13f200a41748b9f0d3a052c26a8b9116760cd426d84dd09a216fc11c8af10c9a06dcb57843116d62dd414f82a108862d7c0f781e901fa03ec0148af108622dd4b578b6b172219340d28b9f083a2a4c34e8839140a280431c863b03de045c492967522c646943ca879703da209403b84fd175d01de34e8179130622ec45689e500ee22948c587fd0ef905e6257864d0d3a2f542f881792ad507be1a4894912f612841f2878f10062c720dbc029047219bc17d95b52cea19940f7897b158e2dd42218b6b053e2d7c1fc849f036e21a45d7466f907200a411c956f237e23a44788b6b0e9e27cc221886d16be1e2c1fc857f0ee64d3435481b703662eba27ec869286a13f40ad42bd857a3aa220ec3250cdd0ba6188814b09aa137431680290b7e08e495386a50a3a19f456282d70aa21dbc11282af14ee26e4070820711be24ec9b5841d24920ba45af466f81ea167c7b343518fba15fa125c24b05cd052e44485bf0622222c2be934d0b021e2c3d186d10fba1f54014829b0b5e27e45e08b3b107221b44f789172ace2a4c2218b5f0cfe1ae456e82490296244414c955d0cde09945cc806f06a2384a38fc029167516be235846d167d0c46445821f15b60c441acc4310cf50c460148889178220e41108af115260c942aa8b6b037a16fc35c823903ea44c424280b706220f94238895d16be0d242a18249144e008c1a29129084616bc19a82e70e321c7c29489f6862300a44448bc1107208845788a93064a15545b59131016e03bc0de846d053608e42508949122a249418891a504b2208c30f8359220a0d545c8875d12611e764ba881503291dd64cd8be68edb18ec91a87c10291094e75581271da9048e09281232761040608082528ed73c34159967f009e297a392c80d2ced1b8e014833e8d531bd43ac87e68d1341a47fc82f5206519de11c934d0f660abc2bf857b27c64f9c0368869184119d6056806b0055197646f84268aa7154c44682188cb700a41f38b6a8c5726445c3460d948a1a2a300cd511aa61a2a2fcc62314f5154e4468ac289971cc4371449f8692106a23fcc7f007e2d92238c02907da2bc222cc4591622028a22cc061160110ce01f8b8687e3045c4c988ed12e6490c3069194870f1fdc42a4359890a0f8a19cc6bf13950b8e238847f195101c60389324857b049c0908ea08203049408042539e0604bc55e415982b2338c2cc8aba82b316b42ca8ab88293062c015411d8c9642ea082c45915dd04064468f03023a3caa06bcca300522dca023c14901ae21f40238101020a58ac2198518820b282450d833908a9040606b887d0292056436080470202282412986ad1129040611a80d710fa093c08089852c5621e40a48159007e0e1c37f943714563c740a88105206a0ad4809410585922712080c10102090526199815902921b041ac4149829221f406b4149808e0af461e814901ae210c35680df046a0b8c1f8849e8293035c24494e710f205221d8c64b15e10d7e81a8ff505fa402219cd13123ba427c31d835f184630f2146c46508e2328a0acc0d7008e0a3461e83390d5a21e443e888707620562129c76f14362b9c265415981ae210c3568235227605241f8849f020a094c10d868702b1094e39082350c56261412993351039127e35f87b3269a006400881f30d1618c437f43f1a7720e1a0a4c72101be035c11a86bf03ea1154392838f15aa1cec32e85e50422052431f85f9081d0ec61d8962b148e47743b7863109950ec64e8951317050e1e09e8147003d0d6602388948673011c110889482b3037c17181590aad0a3606b85b70212147461193050c7621d443e821b0cee0a3215ec51d0b6e4c1406b86ad1086184c146c1f30aa506e638791148233252c2128485271d039611e81b9091d035e02382211125021e377851f120d011e11a85cf010e039419b8ad701be011c110815b0232035c142899d113221f4448411981ca2b5c11a80870b9e0cdc023828d133a037c0ad8a7d01d6027c14289d31132180400f959d231d039604385cf01ca0ce408c815b292e29bc52c912d06b104660728339046a173c1468087008e))) (q (ReplayFast.packedGroup 6 0xcd43f387590ea6046c26c8ac511162224025821f0d4a01ac178801f0ae63724070824905060b84171801b00da269440c932d2bda14a48fc8425131a029a171c11b022614fc28e857b0c720f84053d09105ea28bc50e82e3014d0bd6344812f20550b8608d82e085e3012c08d86a50b961ae41778113001e01b41788551099a179487087010d161dc44c642f18cfe147c9a689a50dea1fd45cc406b8eb209b4035857305de044a170cec905c20b2c177c00700fd0b861708ebd1db60bc476342e19dae3bbc17a8ec0858708645688ea2857b222c15e844713f10af64458245970e114467d41df970e07560bb8b14836f007c550857283172dfc2c98b7a825b00a40964127a4c64cb2025c1d5036e147408d88890d4a172c445822500960af456282d701c20b0c26c923d0ae60bec06789d30faa0bbc86f863909ba26e40c58309048a498c32e84930a0e118c17081df13621e04181890f06ee049c7b442e18eda0f9437189b1067e113c17042ef8bca195c35c85790d9a201433a8a7911a60c2215ec5cb0d4a45d428e85cb036e012c15e85cb0a3a4e34352879f0fba48f42ab857315521c8c4e982ef141d0bee0db85cb0a3a4e343528ac5058648f42b980cf0e46274c3cf82ef8e4a1bd2174caa7199d0b0e28e85cb158a1f7406741b78b96195485884d5036e1444a048340857b5a8495342658a3a1a9422c423d8052113c62d41ef8142499a0f6cb93005233420eac1ed1116075467d41ed91162b6c0eac88903aa00a42d7874917822ab459d8ba7107202e20eac88919fa339c5f38b871072079c8de861f1419061e039802a82f302bc550412d88a2112c62c412b81da15ac0cd8167265904a619285648243574c33a411f823e37c41648dfc823f0b0c1678e46820f154408380b1009e038a083ca4505ad0086445802080932dec2278cd080431b4403b8107000e582c40d804b0b7e087c0cd80490042315c0bd8faf1e1204b47cb4021800e206c03b960b020e0124025821f033600842df86b914ee315c0bd80ed1f3e37a47d78f9708020f04097863f22e63acc26e8b5080931b3c2df86b90fba0cd4522893f0afe18b426e8f3d05610086367862f00ee041c003960b1036012c2df86b90472087c559819b004229dc62b817b1f5e3c24090812d1eae3e5c0868f3d05620b52010c5bf11120084182909108023e8c07681bb16b1008637286e9106a315c07683c31f3d001e02585bf0d7208e42f2864f1116087c095800723d2008402481bd0c7e0c14416824705de1e1408f83350709047e53c87231ce1012644480771116012c2df86a30042041c00391e90c9e04ac1b8821f0bca1ae484884012656047c0868f3d2b76084410a80490c7e108c3d18a5c823f16043ee811e820f041c54340498af6160410a8b98804316fc00391e90c9e1a8c025812b06e2179444486b90472008405b810d1e7a56ec158821110d225d43ce863f047a30844069325135a1ccc0248910804316fc44485810f4604a489885bf111208e40bc893d0492008208fc11f1e4a3d8c090902c82f3193c2f286b90b021f2c108863f12be04344ba4021927a1f7417340078c9e1a8c025812b06e216fc10f888b00ee08e431d863909ba135426d80210d0a29143b985750a4a4d348ee9131082209940038869291e0f1437a40078e16100419a8297000e0a3a010c4db09ba18ec32786a3009616fc2f286b9047200840bc81f5082e1a2c10d874113aa15e4168833514d105e615787b30ee24d742bf402189aa137431d804b025616fc10f86a31116193c2f286b90472004401080b729c626a40c382ef11ee105c50d8a5710fd04ae2df86a3047214742a8938b271a130c095805b0ee21d0451e8ac5055d04ae2df851d271a08e486f91e9127e02dc08695bb042a14fa025c077170e222c03b8cfb00ee2f9c0258077111233f40f3851d0b7e120c41c8abf2c8e23c422889f3158a21b43c580ce809701dc5c38cdd009608940958179111601dc444865719fa2afc5f38cef03ce1a8c258964711d21dd42ff964328b905e632b80770b7e222411c93bb13be07540ec808b19de0c2444f84bd279e42b418287ed2ac904ae1128bff00ee337403b888919fa01dc55f807717ce04ac03b8b87090603d403b80c71d9a23a44b3874f199e167c2579651124504ae445807719f5015e5228a07019d012e3f180570ed6012c9de887e809716fc02587d50b01012e3ea84db0c7218ec313888b00ae1dac43f801105ce4bdc025838500ee16fc44482390afe1a143b982250eb2078c1f286f505f2517440d84950ff20cf467e8be702564ffc641412b8902120c5b28c3f076a31f202bc88b00ee16fc0738057148a0a1449f84dd113e04045608451150d015e09580b7021e01a402b412b81ce222c03b85bf000f1d7414282830492001c080810782562aaa080c101020d04ae2278ac0820f08642a982bc800f2df45bd8a8716b204042cf800680af222c2df8239016e043ca02806d23d256ec93387530506092402b81070bd2043c03693bd280a1c7435c880514f2126c47d81e30449041e32b822480ef01dc0f681070b7e02dc18881ef0faa5a2c3438685021e01b48f48785277a1f8c43f871d2b7601a4acb888b280a05e4444812b0ea602fa095c5af00520a0c12482e9137e12540958a9285d3188453c8d5483df) (q (ReplayFast.packedGroup 6 0x4c00a822117ce069406f834119ce0084445930113f1008600a888919f9005644589f9088e00442228889168a004c44582210e3e069435280df291a00a44fc9301174d004e0098029002200541118a92802b2b8c009c01113662c52008c88b13f2004400984470669004e0088021002a004c025888b1112087c021833508a22e1a021c31d08e62d0c0f68565162d00562e5851d06a1004600980210096222c444821f0d4a172c0088015158a13644c280430092016c0fa91dd0832019c031860b21bd019e08082e680c7010c00a888b0b961a94444804b043e00840098ac500921b4402d84d90022261416c806314d24eac1494063a3ba0a8489881f5043e1a9435c80630cfe152439a806700d61b2c0148c8103aa178c1748645162a33f467384d30d69019e52d8e710dea1fb440690e101761382031c551082e1794af6405b8f664d3495385570182016c014806a80b70724035805b00cd0126031801500920b9c06085cb0236004c444804b043e099403a806700d72e1c1748af1178204a45d340678052339c014806b19fa1e64033406b80522304099806b0b262c2a035c8c12cd60ba2033c96f2cca0ba2031c5cb0236004c025821f04ca0bac01480f919cd016e0148063087a016a031c0f9193d016e07c847280930054126805a808700542b9804b00260084445821f0b9608c412480490086016c10c82e32262100484881231ed5016e00a82490da2046c02584d900222b144c280131116222410f85cb01460a14033920b14d2091c57e8a790611012608d804b002a136400880130042222c444821f0b96147413290df0afe240c03f805b0f161e7c22d820f127620dc931838705c626c40a28309020a05b4024886d13da235c05381c680932d0c11e8b8a808700542b9824900260084025888b043e010c200913113620514024818b0b26113c2394043802a15cc44585cb0096087c010801300222b1426c8231008609244c2806b213e1bfc8ee932d14f250640319091058501ae00a85731116172c025821f0042004c008811b09b208c402185e504921b4400f86a50d72083c05d806b01461bbc37b93e706324ca417189b104a6029e1bc83671dc101ae44585cb1112012c10f8015003e15cc124820f017617940088ac5023608c400984d90da2261435c806b014e1f9c39a86f509c243843bb882d0fe6197424740bb8bca1a9435c801b06e6049c5108c20814f0efc3da406b850a2bf451a8a688087005412486d10236012c26c8011158a261400980211116222410f86a50b9616d440d819b0cfe1a1c28f899d008601ac051828500ce091c534406b80d644c48488253025e029a035c2e31362094c1bc83771d65010e444821f08020a0c1e48a69166e269200ac5cb0096222c4448013100e07d4008811b0d4a1ae400a82b30aae154411a89d314ee1e243918a590bca193c07483ef12761d04429841f0ea6084c534826900d5004608d86a50b9600441708015020e06da009c75d0caa172c02180110025010e0258021008602ec08d85cb0eba19542c186a5024a09441478aa91116087c35c80e30a4207cc2a8962509724d8415e837d14e60b5c2268b5e85d703e45d342d79112222c490828707f2499c31d84d70dfe1d0424742bd8096222c021811b004202ec2e5875d0caa160c352812504a2038c2908551097207cc55486b904fa499c03e84d714e61d0440342518fba172c4458a6d081e29bc1729557097212ec11a827d14c200ac9338af70c72135c128428f8eba010c32a811b0b9623cc14785210026038a147c0bb0fba010c01090b10096222c444821f0d4a172cad2962503321b2c228802908e62d0c58b80f90f321502092ca450aae569428140bb8eba010c01090b10096222c444821f02361a942e586b9002a29a42ab85512b4a58941fb878911e612e407182b3033207cc527885f01764634090868b218a1ed409284d70502499a092c39f0fde105409288f52012402c42e89f8824b0ad415f835e8243000415a82bf1c8d02ee2a18806802b148452281b68027005400980ba814f3d8c76a81252059010e56280212162195402588890d4a172c35c83350eba160c26c82e115ea00ac4c285eb03e243143da8a3522f10086025888902361a942e58211041a0af4562833509b20b8401086550eba160c57a802b0bd6574c3d1923d22e6439425c830514b9008615e833505c2012c10a820d0422087c08d920d008600841fc86d1014e1f5492089108043012c108820d042a0af410f811b066a0b8490684d9158a0a3c17385730042048414987530eb21b44178428f8096222410f8211041a085415e804308020cd42e5824d050629a436886e1048e124416b42478d4a1ae403f85b50cfe147c035ca350c7d010e0218249048d010e025821f02360cd4170920d158a0b9c147806b0085091e445804b043e046c19a82e1241a136435285cb049a091c52082c321220d1416b807f2ba60484a0142d79112012c10f811b066a0b8490684d90d4a172c35c85e50c9e029c86286e10f6a0c1487042c385c60b0a123c24d066a0b84562888b0096087c08d85cb048e0bbc16c95d305ae103c5cc84cd0c424cb2123c6a5084a107c342885110a6151484482470b690b0e1618ee31daa0b641758eca85c705140e442e181c2092a0e4c10500f207245bd40a78b96) (ReplayFast.packedGroup 6 0x9f40a0812114ee155a126c21300121c8c2f485e50492207a11ec2130bca002491885c50b9214041188631049a0e6411e424d801208c42f588970012179491885c50b921404318823da18608aa118c5e50bd24dba109c6810ce221944fc41fd80222a420a0c62d0c461724a0e40cd8436089201ac2c900120c7402a85e524621c8c11a85e90bd618bc3118e631caa04840a08d990a9602c401587150b061d7413680b91c2a00d4066400b801201542f292310e4608d42f485eb0c5e188c09081411b06152c0588e4300561c542c1875d04da02e4704952b1c950026004800b0491053e42e8d74829b3944707840b075231da045cd8903fa397a005c00900160e4c1cc838d01165a7431686230461022e04581411b320b246c14141858e094a045c00b00a2022c11a862d0c46053409080e7016209a40a0814f030e09b4287414d811618b4311827f0a1e14240a7967e8017002434186810c5a18c4311814d071e0e5400582510a1e430c109824d04fe00042138e391c6a0b142058b08842708f400582131b06094e1698e468427188c316821304a3002c11e827d1c8e0484169824d1b0508f6124800883fb00ec38785390582114a005c0090016094c1268d99059209220a6c14d047a07f4126800104a239320a6c1fd011618b4311827f05b6143c0a6967e847b095c30386810bca19c4432823d1c8d09a631686230a160a14284425783fa0934129c00104a3002415a8248849b022c8cb42478e86372211ec85d176200a467842399b3207fc6f141fd80120106020824882bf051429c815790ba39fa0a2c85d1b3d0106340867110ca01040a2818302ae0b4c6cf41458bca2ec42238b8080831a043388865008205140abc18305a635e42f78d8e828b1794014845119e100b606984f880130024050802c808337a40ff8d9e805b18b43118009050a14240ab9212801300b4311862d0a1e1c742858041047200242f485e50c62095c9ba90c3103a26f43658ab3087e2d72069c0d31bd20ddc73440d386f20e0c6eb402d8c4618b4287815f0a16010411c800909c61a042f28671003e21940fe802d01a60514b0540d39bd235d473f8d9f1d3207fc069402d8bd21c7405f8751005908e631686230471084e13f850e801318b43118009042608e613f823184fa143a109c62d0c46084c287850b0eba1c742f285e9103a1a0433888650059084e04582350bd217943168623050a22a4284814f01ce0004b3f824d01420a04135881d0d021794316862f0c6219c4311886503fa084cb0584f908e236dc17f8e0c83fb1a0433888650bca374c723965d0c0e07f2109c2ed1b9507f6726838318d1022e33f86710ab2022c0fe85c9042609fc53b81208427013404582350bd618b4311850f04fa048405893e90055081e2e28206811719fc338808b0ab1081e2e38894811708d42f5862d0c62188c4dc82070116143c10982832185084e2f285eb04924d2a103c1fd0b8a172411541fd8cfe19c42a841f38bca55020f7c4f915f107b6191830a83d32f0401f8d4883af0c8470d41d583aa2e342d48a8a83ab168c2cd8a88839b249425941cb874603b428c41c98afa15fc26d87dd0f59071eac9875e836f06dc24e8599174906de24e8a8e830f18c431685eb030d068680f82b91fd9065627c8b588327064c15f82b91fb9064e7db82cf202506360f3849725d5062e23484a11292253c4928bc525b2242a0b5c5170b1211ac07f83f10416546c30e957a829720a43f0412f894e179432893cf075a20b40d0897113bd04a625b8c0b2a86180c404851f0de9049e3489604824b163ca96939482471a8c4ee41078c92133a043c6e7010d0246199809080cb0cd403241058b322402033c32d00cd0406a1b941881934ddc2b940bd8b22208205dc5df13b102e611c84ca814f4b9c16e40a384761fc437a40778d761c5a035c6550f79019e2d280c880c718b4103404994462a42021c0ff0f3202e200ad231249e131c37382aa80270634ab7400f91160cec007835915b5003e00a80130092018c35185e50cae004435c800f266a4c5c021844703ae0b944fa8077017a477a021c65705f1003e009804900c61ae400888670cae1a8c392804326d6003c0c983c50bca538c46f802b00ce135c0f740678e8212d437a40198e6a153a007c193001e0064a71910701164fb401c931a80c7222c4fc80130092222c008844704920cd4111844910fd016e19a887e80971a8c610943527e213b478686da8093012400a401391162b6c0098049805207a2009c02900262bc2021c64f0d4600442eb85d10fca295c2b9838506e23c32009c01506b2004c0248043032a44c42428a130dce205405b81fc809300a400980150e3e06940218839237a111c5d38077044a0cdc0148a03086219ec124849f146e0b7406a88688087005441c802900861c7c5b583eb02d61552021c221002a20e40148b6b15260c942aa4015911627e2009c88b13f2004c0a58697002a11b4433802910720fe4578864706b2111c1a483350492200c4bd892510da2ab403b8572802b00a45d7888b13f2111c236802916d62bc441483eb034e48cc4f98935076e0cf44f688d713d61d3c32385e3158e134400981cb039a05b403a834d0ff6499c4918b90802700a45cf8011802a00440098abe804308845f34013802a2e1c44589f908a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1224318862f148e477213ec029189d09ee228835280bf15ac02f426bad16147408a42698cb618aa133c1db045507ee366811503f6439212dc3330531095e37886e910d644ea129c62924b909460018f76849b3a3c112424b86ae1a9c35c85e50c9e4ca487082b1101e20cc05f424791562e1a11cc67b087210b45c342358ec6406a119c67f239d08c679e86fe842f085c775906109de419210bc2171dd213c4831421789d60e9a109c809101e1bd2103d3f3059e198a0fccf531f120bfc7c641ef866a225206dc0db20b61eec82a40db8f8a1ee482b40d5827a035406d899c839b21e4a39417985960a4a005c00b02f107160e287c50f7e3fb20e2cfe70f723fa2094c651025212dc3a8958883731b0436b802916d61c2432d8a91037216b4197876905d106e60fa86c11126122454888950cb619640dc81c502be119415341c58d565b0c23396c883731b0436b8465065e00a425082a7129e057c5e284b7167106460c881eb131d064658f8b2e829306440a4407180e218fa0dbc471170d068632d8b86830707344a44173a2621cfa0afca19175d056606d824a82af33740148b9e82a305447ce837f1f9105461b7836d1efd053e625904c814b1634052414d836e00a40ac4145994a11e467e409b901e202404d86f4828324a41f1413f818e1a7c4268bd5095e25a2073d507217a593a069cfff20de3f845188ef081a33dc4838830d1ff5032e55f8ce70b322a42064c21719ca16ac66440438906010a054c2490529029634f80c70e0a1b640b689650e6d02360d082bf059e3ef2045c09b103901f64fc8447048901ce807905d060e3db202fc39d0a31015602a8dd506fe37d202ac36f06da3732028c19503de13e4628877f187d013601e80c8808325cc2b3403d8ede15ca019c9c100522892016c8891421002e13e803d05b6013413d86810ce2002c2fc803313ce0e34432802d100d002e2f2803d02a20b6c00489d30cfe19c400582bf0002039c5258550801700f41b5827f001609ec2f2800913a639e47318e8d1ada378c27781c5163100f600585e50012274c0fc85e50cfe19c42ac8d190fca00f46c78d990a66364a01dc151142100de0e28af0801717942f5800b006e002c2f2800913a601441c78041007608d402682db057e000413380b104fa061c09f8a7680a3179413d80510e425502028c0d30a3100ee00585e50012274c2f4803b03061c84567403b8bca17ac01bc051071a067a005c0371caa09ec73185e50012274c73c867f0ce2002c2ac862f0c6200ec000826707be38541d48055047253ac5b3405584ce3854039827b1cc60ea416a82330bca00244e98e790946279c0a087130fd60154201840d125a1e6c48289ab00be1d841568dc280e717a4396872b1d2a3a3438e80b880bf385402f825a80ab286c4fd8e95061a370a01dce5504f6398c6cc85e50012274c73c867f0ce2156434186810c5a0a6c205842705e6126473785e1000600f42be8e83195632c427485911d1a1f8c659403784ce09f403e867f0ce2179400489d3001615643418681006e0b54000842700aa219401d8d8f1b0e05142058cae80ab01442f285eb0732067a01dc6810d060b5421380010c5e18c413d83df0cfe19c42f2800913a6156443280550076053472f403b807614e404540558bca00244e9867f0ce215640af814f02ae00bc340867110ca1a0c16a84270116000201bc07d0c5e18c413d83df0cfe19c42f2800913a6002c2ac8681006e015403989e70752219416985e50012274c6c78145191a12bc644408b815205cc06888b9117e309c4518fcf0372102c42e8e5880fb09f4005867f0ce2179400489d30ab201f413d85f90c5e18c41ef82d5000209ec2f2800913a6092413f90911cbe358473084ef011501f613d85f90c5e18c41ef86830d0219fc338803700aa01cc1d4807d05a635e40e2860080fb179400489d315d62bfc3f480cb1b1d01ce1698d8880ab0b4c6c3403785a635f2005c00b005b0b6c02682350d061a042f5862d0c62109c13380b1005609f4052807280170b6c01b89e700aa0b6c016800a80ab1a043388865005a000416d8e550816330c2238ca4806f00b4000827f04f6179400489d304fa17e401b8e791cc6378c72a8e8d1ada13bc0e2840b160d00de15f82da805b0b6c026823504ce02c44fd827d030d002e15f800080130024016800b0bca48c433f862d0ce2188c141828100fa1444ac585c521e900d6316862f048d00b6005885700121794918862d0c4600b413f827d040e1442016c035001201542f29231046a19fc2f58671005a048401b82970a0202342ab80b1005500de004802d024200d4005885700aa17949188723046a1a0c2f4862f0a0a1d7405c80372a4602c421d8447030e223c09e96a514863292016c0350016215c00480550bca48c439182350bd217ac124881f04260a5c27f8033033200b4b058e4d1d323a2c3e4875d19ed084e33f85eb0ce2140404689b90aad05066cf82d31d3100d62f28009246218b4311826d04d614442e285c721ea002e1098141049a00241188a59071e09fc01a800b1c8d093600485e50e4617a411ec2491039050600485e5246208d433f85eb0c4608f41268141080a160c4dc41418c5a188c28880090bca48c433f8671028109363168623047a144400485e5246219fc338824d0283) (q (ReplayFast.packedGroup 6 0xdd4430808121ca008c10381b70092415c82d87c520b9009e00d80110e8e009c376862a804f221400d848f0022006417280df006a0e6c1fd822a803b563400e8026806b221400d8573091e3a6c3f187dd00320b9411d834b077a0f2c1e789b903962184408958d004f255c01a8959004d006e2b982e50036017c19a806e80bf539c409884901c2037c1eb841f08521094341868703ea093402f818f249229c2037d4e70036204400c892b109215cc18e82e501b2037c037823b069e0d2420989b900e608ac11288870da60ecc54880232b1a01ac0518261019203360148a9317822e445b58ae915e1032655f84750192589c128407380e658ac044c21f112501ce00d82e500de212420985731b16221c6f7406f8036006417280df0736252c341868707fe093202ccc6726c9009e26f863f00de1d0a011c7dd2be1006e172802303ee21242b984250b16038400d865d06aa009c02c962b043e06ea02cc849004607dc212858b05ca038400d865d06aa539c3f886ad0bd6439400c80df159208ac112824d042a004444386d30a922a443d890911842207438c80db00e5008ea7382e501be008c11294e700460b942c589b90032037c02c95450cae08a202fc6d31b150166a73802305ca21242b980272c8900ce1ba8518804f12544438d8a804721240fa811880330b94070802700321afc011858b033e446cae0803329ce07d4043894b01365752019c573066a008c00c82e5004e00cc01f80e1033e446c06f862b112602540dc842b01ad00ce10f911a8047006435f802705ca038406c80df0ae6008c00888871522162c4c289b900660e5c89d94e704ae1a0410f81992366068c32784b70c82152c25484df07a24384419956523360a1c2478059157e11d4064900320360bf4af04059805228bc0248ffd20e23f7caf0906d14ea3bba019c9b901b203844c2821f019a0664a73839d04ae068c320826314c5008e01183350ae5008e00c816d00461fec409862b023e29fa011d1cd2275006617280df0452009c17280e101be15cc35c8011110e008ca7380cd0386195c02c854b112e2a941b2839109c607440ec894b083e1a0c00180192162017c37d87ab046e08bc0198f5b1d5e21c47af4033938200cc2fb405f81b226e4286827325bd016617280e1004e008ca7380cd10921ab4369855114e2147c4a58ddb2baa0e4404d819e804700444438a91004e0b9406f86ad0926008c08a87b100b208940ed81d900be149c0eb8519005211d46d9405f908a017c4308a2680bf08ec9b389b9286e18e40df405985ca038406f913b0a62009c0668011110e008c3d8811515221b4c0ed805903a6075a02cc2e501c2009c89d80cd03b614c406c80df0022221c01187b12b1a045424988b5038e202c231808900d608dc1178f728047037c008888709260364ae880e10b6614748b580cf044a0f545dd81c303b6076402f913b2ce6225c552853100460d9427190ab08c6043c6b18df900b2001202fc84710c21d7c531805e804f0b9407080d901be03042b9801b004e17ac0b281671296058c35c8887010e044c2d9851d13c221840cd810f0391066e443821f002221148b584ad0b661474548816d063a1b440e480ef02f20d1c26d86f50756066c31283e507f2548c0eec1dd143a2e1c0c1c1830941077601486cb157e077446189eb026a16ac669915b1935077634d80290bfe1d3c100856903d62c120bccbbb0f5a1ce4255411383ba059401385eb02c61ae40438011110e059c4a5801b05ca036406f8573022607b411283f504be0b9407080d907f205e4513425f80222a443d88207032a2dd42158b86840f00a413e8abf08ea166407c86d304a107b63d88a9102ce06240ed821f03ae1b4c0e941dd82c600444438a9102ca059c4a582e501be1ec424783f5044a118c0c481db03ae00a413e8abf08ea30520ebc7b1009236cc0ca41d3805209f455f8475138216647bb416382ca17ac17280d901be06ec35e8885108659cc2a382290d7a058c2f5801b02260fd42458267045607749928a91031205340e9803f832a13e401f8c5283a709a42a641bb8ae60cd444940cdadc20662044c8871022204c03f87b101c2036406f88610d5a0e5c1c881bb0b162624044935f2972044c32e8165091e0332044c0d901be06244dc84df01120984369821f04d64c720ddc163033211040e994f482f305e42c5892882f304ec1ef88330b16262209dc23704be2622096c3eb08d2144a090c7fb1026047e44e815e81d328ac014803f051a11fa071c4891339031609d817881630abc3c68c2c815f0ffc11540578fb64be2027c04f13f900b60148b8c801700b4005827b03da06ec0148451025a1394641801f00522fa40f38ac1018a03d4190847d03ae3c9ca1696a5016e161402b402d805a0a02005c2812cfe004450886bd109e0a04b3f86a50016047c35e884f037607b414080af0162038c32b80e92cfe1a9400580290242081c9f185e682431124b0540afacfe1a942b9800b801629dc5508121015d0a06114827b83da06ec10f827a83db221c0f682292cfe1ab442781f517de0a04872837a83db2214443802905062afc2448bef2c5602ec54880c50bfa282450881ec8507221c11441bb8456213c35e822503ea58ac36782810c1901460148ab313f2582c84881bb080201440cd89548503) (ReplayFast.packedGroup 6 0x53a41938b9f13262654a76801b12de1d3c1f283eb05522bc451d913b21b21b5c0908baf14ca05b4347866d174e0d6ca9b9672815f1a44324859b0d86267c4a889950e9e00a45488c31142a2bc41f290d90dd62eba00cc45f1086100c3608029110a212c548878b0b4e53a419394ed132626541f289150e9e2a0c21682590dda0c4c124912d053600645d786eb173d008e316867f1cda008c721408d8d6e4bac046818c814705dc32386b70d4245b423e88e9031a1d3c42c85f4811b23a442c87648117092412d40898c9e0fbc3518309078a0e2c05180b10f1a1cc40918294810351bc44a4077956e50ea037c99300de2a442ea8029176a162ca3c90930d8a27e40af869102522e7a037c029176a4d045cf86c921261b142ca815f0d1a06745d3403f80522a4c0378a91065e01cc86c819507ce00fa039c029076215bc578406f80522a4c03783b115e20fac192818a80df20a42348029152643640ca83e7085619ec0378dad174d01be0fa802915262ffc52a82e903aa0c94a76405f86ca162c355843f0dda42a434c821280b306b432583eb1b2901560bb813e809f29bc4db404988de1984250403f865e11b43c884a11102253c32f9586807706bc0c481e2805b53e42d085a7005900d63d387a9131100ce0f391b911d217fc3a7964f004f14d40ff85f28047000c2be401d8c56089a00dc01b0ae60b9401d80188037007400c857300361f740468885109244b44718aad005209e200ec0190ae61f7404682e5110a008c014842d145e2de40c987990e8e00745b84023803215cc3ee808d05ca22146528439143a2e2c0c987990e8e2dfc00ed69f254e30a4027401b905e0066172857301be03640708019003600740008887110a210c89d8d8b045606c4011858b004e568c418809500be4c0c3d79481020208c4b394027807e56fc074806e8047210c356802307fe0e6c955953702d2030a011c5df11dd0006000913b108a20dc00d801905ca037c2b983351522008c11282e501be006400d801d0002258c89d8837108a15cc19a8a9100460c7407080d90182009c1d183a111260f9414483f9050e08ec1848363133a574c077916b277612b40ee803303be2aca019c573063a0332013c963227620dc42283351522008c42386810b1626744c2822b0da21b4c28c817901da3e7c1378289050e10041b083a52ba601dc381802701a628bc02440278702071476840239546008c27c8aab18b6009c10f803e804f064486b8bca804703b47cf83fd06b9000600d801905ca036406f85730d5a218419a80230002224c369821f04d650140fd8bbb212a07ca000c03310260cc41b280230ff6006c00c82e50182009c55981450002106c1cd83e5162a2e1c073877f03d631ca000c23b10c2007400d82e501c2036406f852b10ae0002013c03306620d94011857310c2007400d8019063a0b9407080d901be14ac42b8a2f006a162c1cd8001800201540138c6729e1009e3568e6f004e089202ac6ad1bf20152000c6ad000201560fd8027841a439404383f5004d00d601483e507f2060a019c02310c2007400d801905ca036406f86ad0a320124517806f0102270c0fd95d303e259ca011c573003a006417280e101b2037c011803500aa00cc2c5826f050e10040a089290c7206fc37f822480ab00d40118573066a007400c82e501c2036406f88130736224c1448287044a427c36886d30b1626744dc829d00a900d60118573066a007400d801905ca037c11d803510260e2c449822501c2036484f899d13724aac369944b00ab438c53840358fe256fc0b98224804715cc19a8a9110c2007400d8019063a0b9406f80c100e61fc401180812b7e270c0b981691126278436987b10a32012401a81d30856015459640238d5a0b9407088610ae6006400d801d00e608ec220833515220364295885710260e2ca98924b112645ac10f86570f62078cac686d3051609c401382b70a7601640e2913701a2008c80a407380e60ffc1cd4073866a022401983fd0a7601bc28c40278fe2009a02ccfdb202241ac02c8fa680df01bc7be836f1f8d01be1bf92ec80bf1b94378808a806b1464024802908d610ac596402786c6270c408838b038d008e15d89bb18324d941168fac803b006c00c82e501be1ab42958857004e00d41b2833100be00744438843091621f4011839b255654dc0f896730d16151cae98549152205340378f511eea3d847ac8c67134101be7f1806f15323fa2037c24111fa228c0379019060e41fa037c2bb046a1e1a011c01d110e0b9406f80af0069007601a801b063e017c2b982e50032006c01380351126083c00183310b160e6c1d1881110c2123c07283cb079e0ecc4dc80232896007492d828b037d017e00d82e501be0a0c2494055950a2dc42cc80f715be50e201ac01b0ae60b9401a91251b1501263198b86806b1afc013801b00320b9406f85730006083c01a88871086122c43e803f227656fc1d78a9100aa05342a38150806b083c2b9800305ca0364070858b130a1afc013801b0032037c4498a91043e1b4c3688519006a1004144828704de0f241de8187134a463c7cf8151010e26e426e84df0046084c103804916ea287c21587c502f607e201ac8930da2087c10786bf0b1604ac1ba803501021cd438c8087014500d644986d3043e2a4410786ad0256))) (q (ReplayFast.packedGroup 6 0x2ecc9648cfd0cf63204465888728be273c9ed89f880c7046c02a82250cae2f9c004800715222e1c2c586a50b6602b467e888713f201a4afd90df10ea18ec204844f00c60be462b406980aa2f9c07a8009000e2a445c3811b044a16cc35280ad19fa221c4fc84510b161bf404482e90a3a079c3668341018203644dc92c9285a10f4067806900da230c23e867b10f243843a78c8109ca057c0bf8c56815b01dc0609174811316cc3528be7023642c4a9193bd0d9a00e467e80770182549202ac009000e2a4408d858b043e2c540448cfd0f2201542d980a52162548c02dc20d00b5029628e85b302360ba413280791ace3bec10c888f049a006c9dc84c080ab001c548808919fa1e445c3821f162a002408d86fd02ae031c05282e900aa2c840af88c111961a8c49289cf22b627a4617867b190233ec0fa8849134e121421181bd226226dc1258424814b2e1c0ab80c7000e2a440448cfd0f22002408d858b0caa16e426a86cf111e026499d8215041a08446c98f3b1e8a13244248144813313542dc8655215642b4203867f0a461eb439c8731134a1f7c02288b68113002408d80070dfa2a445c3858b001616e404c81570d3e031c04490ab215a221c28a878b13f224cc4b540898b16002c04c84d50b72195499d808912663d0a04cc4d50caa1a9428e90b12a46021e106821102161e9c43985eb0bd201aa004c0071522046c2c585850b4a16ac065815705d21a9428e80e30caa42c426a8009041a084402d88730bd626b425d916a80b742c408586550a3a1a9435c888f00b612ec1e99441039e038202dc10b0a3a26b42f5868b010e05e2004c007152216940ab85ab05d2046c071878b019642c432a85850dfa2e1c2c58be7044a4ef4366803919fa223c5b489cd2b92208c640829b036a006c00491728073135485886550d4a1ae43d487a710f200e40569174807320144bc85e909721bd2003c11b0022055c0038225007216345578bff01cd00e6003811b170e2f9c05288d113f2089432b80f503ce00440ab80c70d3e222467e9647090623a4476942d0bfe231c18e8321040204cc0b6844f00ea315c01c83ff049212541518f6e800f222400380e7043e035458a40078132087c58a80e91902069c008815702362e1c4448cfd00b60ba402a888b02be01f44fc8007089e4a5462b89ed0492235c17287671df1016e5c380110236016a04ccb870022055c08d858d155e039c02dc655111627e42278c5708a24b0c124809900b503a6444821f162a2e1c00881570236162c06a80e701d20ba455786d10d9e222c4fc844f18ae01540af800714ae0b9498b87d7135a44c420440e9843e2c5444480d501ce16fc0de8b870022046c2c586551116135425389f9089e315c07486852d8e502cb4787f3060a4cec3ee88551286150c12a40e981d203b621e867a81d307d424289d681ab00440ab858d01f215745c380c719fa09e4adb88c112ca0354099964d05d201d425687a081cf23845d340e58052162c5a48127212653a455f815702be472417440d180522f042ec8b3a814b004466e869f0b7e174467382e9014a034467740e39522161455f80cb0b56147492c82e881b716849d29373024d035e014858b03ce45fc08b899329d2049c77e930705d2337458a91c902bd034e01484431075034606386d9095e259485c400b8032002c5c340cd90fa21dc180400b819a006467d843d0015033644380190c5502de535822a808f30a454d80471436006a005c019001618ac044c88713f1002e33d80d1019a034c00c821f0912531c22a962b03ea213c1748abf016e30b4444876f170e2c5467b800b00f216ac1948b1b053e339c06b808911b2231c9a9813919ba03041a040d78cf204da044cb87157e2c5417480790c9a44e464081a7011102de244863d2c56477405b80ef106218bc3148abf043e531c22a86bd05d208fc5c38b151902002c3268079034e0a8406a88c511ae022677c91cb156205b462b80891565035603c8b8726463a140fe8cdc81a7006467940d1819a00641108cf2819b006421940c3891207d45f7833701aa250a00cc01905d2030c0148bb510ae10c422384430cf6065442781f5091219e45b59139019a0874578956d07d6267c4a88a53142a0c744648a90819b00a433c8b6b08ca2ed436b8bef0b52563c19294ed133e0f94465824903de17ea061c01900520ba41108a93111228a4218867b043e2bc422181950cf2310c5b54019805200645df888717690066360802905d2006433d858b177e58ac4428a9129d2267c4a880c301922e7c06686730cfe29140558b6b142a06840ca8249015d033601486c10b160ba444280c301922e7c54894e9133227244cf88cb132624540668277185a042431c93c2819b07d419385a72c560a6c244884f0b161b043c5832b004a21e40668bef01c60ccc0ac40cd8d8200a40778109062a0c5c36b825908ca54845b58af107fa501a064c48903ea213c30996730a3a2fbc31785eb0bd209d44d688af0ae21312061c6c10912221454894e9132625bc2d381f5109e1af45d384d301861ab4064868b0a2a157c22b8560819318c4317821b233209d2061cba7110a2a4442786bd173e10bc2798909175d00660148bbf003210ac27c401985d2006422f884308061af4442842d049200a45b582e90c921b0454880af0b4e) (q (ReplayFast.packedGroup 6 0xba42de805515220144540806d0d2a1b1c640899300962adc67e406d800e2afc5c3847d01ad01460038abf00220ba42de806d02bd012e2de84d5006620c448c40338ca2024c8f7401182be005c0358be7000e2afc5c38011162a088c540864911ce3204019809513f202040764033800e2afc0088b1504462a043248017170e1a543618993022e01ac5f388e71902079c2c58cfd0906247ca5e8cfb01de20ac23d867b02062adc713890d1521004600b806b17ce2e1c0198cfd0906205c9758a8111e227cc008867b22b610f457d4011800e2afc0358be7002e2e1c0198cfd0906205c54085c125d623c44f988e912ce1a8c327864d0386138c2c5801111162124548816f2542055c32f8667172a0ccca11849b10261b6c0258c57233a05b40cb8167094a0d9c0a787108023001c55f8a810b821a8c327806b17ce33f42418b8703ce1adc4fc888f0d42113c41c957d234a004462b878b0c2a295c4c384510a2a0cdc2bf813d128500ce326801700d62f9c5c380330d1a1a8c3558a8112c2239c33d8081190100ce326801700d62f9c5c3858b00662a0434a896111ce19ec640884f0102517c3d487a704262192019cb8700d62f9c00b81e70d6e001c55f858b0b82222444389f90d4210f433d884f02de055c4998451006614543438e81089e315c8d58c8122da23a44b3898724aa030456e40338c9e179435d94290d1607dc46f892f266a0ccc4a1401780d62f9c0038abf170e162c00b82e9006601444448a910b3a055c28e94290112057c44389f9087a19ec427816e8113001c55f8223162a16145c3808908ee11f433d8c81110e27e42278c57127246ac06e8a6c81134bac27388e909d60222028c033002e0ba40358be7000e2afc5c3858b19fa120c02881570022088c5488b15156e4a844bd8837108219ec0b7815f09ce13ac2b4405199fa00cc00b82e9170e001c55f859d1522222c4fc844f18ae282c00b82e90b3a2a44019806b17ce1614241888b13f220e45c3869f03ce1adc2c581a525d6023450b8451214623a40af8c810c2a10f432786a3130e19ec28a852d0d3206cc9c68711159a1bd2019c01705d21614540859b0c92169c0ab8a91005f2e1c0358be703ce001c55f95991326045c8b68c81005e03bc94594bd0cf651bc67e402f8a3a4884a0d878b0df233f2013cb8722da320454081e7152e4a2ca5e8b150cf6139467e40178b0a01ac5f38007157e2e1c2c584d500aa2a4400b8a810d2a16840ab90b101de2a5c58a80e50cb202748e48993132a142c0af81170e9e12b4321916d0be628fc64040178b0a01ac5f380551522001c55f8b8700da057c34d802f004e005c33986a5239e055c5ef80ef162a191c01940179046057c32a806b17ce001c55f8b870b16088c58a8b6f19fa221c4188051002e27e429d80ac805f1614036815f0caa01ac5f38055152213545c381e7000e2afc04991770a161d1425684bb02ae088c58a81a502ee191c2b489b512f6260429b8117139246e493882f7255d009e2c2806d02be19540038abf279201ac5f38b870b16009c33886a70d4a45cc4fc815717be24a458a80a31901009e5c3858500da057c34d806b17ce015454884e3000e2afc5248223162a05dc32380c719fa2adc5b78483254225ec413882509ce1c4441f95070ad2009c01788e4818f001c55f8223162a01ac32a93c9170e2f9c2c5888713f2113c62b80ad08ee11f433d8c81125205d48d540ad80d62f9c0038abf170e4bac04688e902ae1d3c3e383ba80db19540358be700aa2a4426a8007157e4f245c3858b0bca1a8c1118b15008a02b4640916d08fa23c403689f313d233f444389f9087a19ec42782a5002e45cc063887d115e0f5c1e282d103820a72063c655215e49640a18523116645da00bc84f10f621e41eb8016815b2464411883116de33f2022c045097d01b61118b1518ae4bac22788f119f627cc4438cfd16de27a441181ab190101ae0038abf00c708843154055970e0154540888b13f201ac227806318ad01ae02a8a81111233f4241888b13f220e400881570d6e001c55f8b8702be06345054063911233f444589f910722e1c0f38007157e4f242c586a32caa278c6408929025d01565c381e70406129c26a86bb000e2afc2c580552a2e1e944bf86730cfe1a14077888513f22a5c58a86592d9e02743a68c810a161d5c23e878d260e220c27d87e308a2057c24681af0db618da02accfd170e46ec5ff8b1480131f0c0af4007800e18ac079400782362e1c0038a910dfa002402a80e701f21e4c3ec815700c633f43d88ad91182271c0828135211601d40608745009e0ba458d9665162a25dc10f88f1153a2f9a027c6a50caa17142888f7714da013a031cb87000e2a4402a80e70fb2055c3c980f90012046c2c5806317ce002c2e2888700da3ddcb5295d308120914427962b08aa0094150918300d501b65c380071522015407387d902ae018c5f3800b110e171432a821f162a01b4398873b0a22142403a84ad096e04140af88c301131d3c2b4406da1b658ac2044069837a1cc439d873d067214441f082871c85018e5c380071522015407387d902ae1e4c07c86b30012046c37e820303ce47840ae94db022a271c060888713f21a9436987cf1b7a529442d40558012046c00386fd15222e1c02a8be700c6055c0638bc7059a) (ReplayFast.packedGroup 6 0xa459d80130012009c0208a90804f01442c280271502001c01480610b92055c0a98bc1009e001c33d845f064e049c06d95ad133e1f444a8874509421bb41f2809f011501860038029064e1edc0288585004e2a042ae86d70bba03e435680b51782210c43287fb00c2264c4ca899f12de1d3c4658c45026a14540608559095a12dca5a815e80c3001c3db80290166424c578815f012a43640dc819480a301044318a908083009c54085d50b8e1b5c03181568013004c0038029167601045488893112a2a042ca802700a200240ab80610dae018e07c811080c3001c014867b08be0c9c10e8af11cce2dac06d848b066640ca004c0070052210c0308a930d5a19ec43287fb085a1bb436e912d095a0022030c007064e165407c913b0dda1fec896815f0c861a3c3e19355095a030420740519086001c1938a810b2a009c2ae81f5091258ac02781570d5a0144b3689b7086e0184ad687d1045601563a288a680a316540038029043a2bc48d08993133e25bc4a88c3116d602ec572851506d1013e24481f51086165435f855d000e00a42958517085e24240af929f1326267c4b7895115ca31145b58a93043a30c45784041800e00a459d801300821574013804b800e22144fc858b088613e4025867b03ea1224b15884f0cf244e422383350eba092406188c9018a250a025c431000d010600380291676004c01384e315021574500858b03d211b40a98157009601047eb957d272a598c413882510522efc41b883f0cf62dac094913b03ea269c242815f0ff64c0c4b6819525e222743e187b503022b54842927c8097001c014858b0d261a3c5df812902bd01064f88bc5124a001c540802903d2054c0ab80410b2e2a4c02583b10d89012e54080070b160f740af864300dd010600380290b164a7c361802f82be0f741d840279502001c17480190b1e19240f4846d024a4dec3644013800e00a459d86d3002600860038029001f003c4448bc08027088454886bf0aba001c0148a9301f21664013897712de004c46589c7005e0064010402f8d4a166407c83270aba19543e88105026a1d1403a80c10a22094c536804f0c7618b4aa440279522001c0148a930b3203e4193855d2cca158c97982e90a2a055c32a86a50042221c4fc802708b6117c232867b16d658ac418945f00d2436a013c6bf000e10c433d81f50912213c736868a8043001c0148a91064e1ec45e0904108da09448344013800e00a45498a9102ae001c01480f901e22efc4b989ef12ee246c4438bc108da456c0a58783164619ec5b58837053600460fa84850849001e0038abf0022018c5f340118022039c07f80130b0a001c55f8b8700421e4c54885d70baa173c54082e902ae1a54324950b0b0d008600880e701fe2e1c0098585000e2afc0108a810bae1734548815715c2282a010c1e70d2a4d1c10286110c3a4af436140138022039c5c3801319fa09e4010862b004e2f9a010c007157e0084008801304f233f40738b87004f079c00bc0ff008622f4506866711da186c02040138026221c0098a810c562f9c00b8c81110a01b454840178022039c3158be701fe2a040098b87110a2a442ca8793002e2a5c0af80951629005e3219093236e264c30e91d68027005c4fc8007157e004c67e8223170e2a043158b3c802727e45c380ed0026005c4fc8b8709ca04da00bc01313f200440738007157e2e1c58a8027002e2224548822117ce03fc2e98ae111da055c4b9844f017a315c174809f003a10ec51c867a803b0ccc06f8249145a056c7d580a6802f009c4fc801101ce001c55f8cfd1072010c0104013800e2afc00b801d004227e46408b150022039c0038abf170e03fc23e844f18ae00bc0ab8ae10146004c2288a9102be2b4c174402f800e2afc5c389f9089e315c03e8a3a804f00440738b87150218ac2ed8be6802f320400880e7000e2afc5c3858b044608745408be701fe11f48b683f102ae572c0af91c91e160ba2008c007157e005c5058007157e005c2e08011170e01ac5f381e7034a009c8b692eb237249dc640848301de19ec67e888713f2113c62b91ab0d0e15f431d808e804f05dc47488eb0bfe1d3c46b964f0ad22ac406084ad00ea51041748bd502ae1a946024017802e2a04008929f132a1d3c4c9811700d62f9c5c3864311ce32040038abf1492293402585c300aa00bc1748157248a236c257817702fa05c462b8b1507f6009c37580fb01fa13b41e39053126e0fca025c8951502005c0358be7170e00443218a9100960ba4028929f011219ec23b92390352264c08b928b01fa03ec0f3869b26fa265c4a98007157e2924526808d02fa0f1c458809302ae12bc03d409388722a6a046cb870022005c54080890cf610d462b804b05d2001c55f924522d204840ab8439095a1cba044cb8700d62f9c00b801115022a4402582e900a22c5494f8993156e33f432188e71902001c55f808109ca315c12388db1536055a028d29f132e235c4ca874f0c861a6c0d28817152e15a455882f7061e13bc0c2404b9502005c0358be7170e004432188e719024a7c4c98a91156e33f44188007157e162c025845b08ee09d433d87a90f4e089c26a85bd0d76196404e874d2d9e142c338867f0d061c6c4a3404b89aa205c6c28b1501de08ccb674011802e01ac5f38007157e2e1c2c5815f0022)))) (q (q (ReplayFast.packedGroup 6 0x2a04017909312b6009a017c00901ce001c014846d08ca2f04a378b6a804f001c014801516760024073801702121b5c192810b0026057c540858b09420f9402984f9004e002c3d288852c5651bc253807d00ca02c2013c3e5000e00a400a8b3b03ea2a04009815f0c86002407381e9004e055c52a89f907b645c4411808516d5009e0038029002a2cec0f483e51502004c0af9093132a1d3c00480e7002e042436b832501de571c00e82e92cf20024073800700522dac5ff8072803b092437540179502004c0af868f000e00a400a8b3b0f6e00240738a05140200740f4846d2126264c4ca8997124a259c4a980170cf607d48988b6b1216468c4148667107a20fc5df886f14aa1e2c3cb8157227a0ba425790c10b3614f43fd870d2152262c33987ff020d005e849899712a6264c4928007005211b43db800901ce28145009663225e1e2c3ca87970c36209489e92a705d2055c86081070e0e262a009c0070052005459d8a81004e1b5c00981e9002e00cc01782e92b1e264c492803f2262010201fc00700522dac8d1803f177d01060038029004e19ec3768431177e4364115402f800e11b42f2800901ce162c26a85bb242e42b432890b10ce614943c58157008a56bc4d289931046500200bc00708da002407389f3133e005cac795af0f1600ba019c00901ce001c01480151676043408580ef002607a423680270dae0c945408951119612841f2804100660ba2020c00700520c94540858b0b525484a498af100ea194c0a487288067002407380ef000e0c942dd803300ea524c09885a301820fa40ab40338ca24b0a009c58b000e00a400a8b3b004e1b5c2f28a810012039c35d800b0f4a007426a9519048616ec32887cb01de055c33985a32b5e01144cf88051196004a013c0070052005459d800901ce042400e81e908da170c54086b1004e0ba432480330c4e13440208993132e2494021867b2cc610b43c5874b066e23e4339934d05be295c37640438012039c0848007005208748988af116d6242c41481a711410106324800901ce001c014858b28f226bc5df81570de6011a019c649000e00a4236800901ce0424611858102ae1e2c34889af0b36264c96b89251052598c5b591310cf5009e00380290012039c084801d03d211b42e185e51502162c26a821d28424f24328803307621e2c4d28823280201ba00ec97f00150056540800901ce1aec0038029002a1e2c00e815f0bca009c44289f90d26010454985c300920ba432486c51326045c02180ef2aa2268c21881570c4e18ec26e807d0cf6166c19b946f264a3fc2024c00901ce13544be40419502002407380f50086045c4c9958f2b5e00be174952302ad009e00e815f002a1e2c1018a81000e00a45e08229000e00a401780410c920ec401382e8805f002407380070052162c3498691005d010600480e70b86001c014858b250e0ee4362867b16d6264c30c815501de01241a189a30afe0f9426e85250a4601040ca844300be2efa020c3490f1d007600a878b04062a0400480e7000e00a4321868f2126264c00e8bc101a20ee454f861902aa19ec5b58a9301de01242e1913d24420f9402982e902ae13e492290c10692097200eca81212626544b38993022e1a3c00380290012039c44289f9008603bc07a955112fe2a4c0ab82e92836166c25790c10a2a5b2a00ac00700522a0400480e7003a2f043d2801512fe548c0778157110a27e402181171326424ca3c95af02be0ec40138a92802b001c0148a81003a2f0410180150082089a00ac00700522a0400e8bc102be424c4c98117002a2214021401582be0ba400480e70f4a001c01480ef01ea554454981570b86506c2cd84af0a4a005483a404195020ba43248007005222144fc94791326045c02180ef01ea010454940438012039c003802908c2537c33d808116d5010600480e70b86001c1748649110a27e4a3c89930d26194c2f287a50d76162ca0d95510b0219cc28a86850a4a18ec31c84dd0c2e220c0a4867b090e57dc03e844300e2235427c401d800e00a4235800901ce162c47f967502be264c00b89f10dbe55e4578801d01ea2a4c01382e90c9226bca3c802f82ae2efc54d86f3085a19ea013c00901ce194c0f0401d84160824308947a802f21bc436860f25b1002600380290aba002400e8a81005e2a440138016805f11ac07f85950f264d1c10593b72a361874334957a804f001c014801d1502002407f888513f21a4c013878b086219eca2f8b6b29be045c4c99387005e0ba2013c007001203fc235801d15020104349802705d200bc4c9811704164f4c9db402f800e00a400e8a81001205ac0ab858b212600bca3c404192ee25bc47889930ad9009e2c78fd4803b1b4c00380290012157400e8017955a2f04021866b002d007601380070052002407f82030aba162c444888710ea21f454889f9064e03c40ab80410b322a4c11180d315e213e40d284310ab6111c33d83eb07ae00945b580eb00390106003800908d603fc101855d1ede18d48194027800e002423580ff11122a443c98327110e27e40138007005200242cc8a9304462bc40d284310ab619ec1f5945f16d5009e8348251208100262ae8007005200245568793152222240038029167600242ae8aad00161e4c0258a9080271d7400393ef04a6597c36b4009800e) (q (ReplayFast.packedGroup 6 0x3432b800901ce0054508801b0002569c0028019167611ac07a888713f210c433d884f003a000c7b7802508865014a4380a909f1000e003802900322cec2358a9301ea000c006888713f210c433d83250012039c01186bb10fa21ec2438b6b0342182427c807504920a54038863b152a1602001d05100063daa00ec00700520f941fe891d035a2daa002c88f0036001c0148a93064a00240738bc108da008c548800d0002569c17480151422195c35d858b0d4e087c59d824f0d5e2adca1e807707ca2dac4bd89c700ea03040da83ad28ba422c0b684ef0682055c5ea815f21b21f040ca86ed06ce212485494c92846026c8ce80bf17c6431410b84132095000600d80151522001c0148a93064a00343a2828904e6087c59d80f50002055c0108007005211ac006888713f21de421887d30cf6271c08b95dd16d6121c41894068003006c003802915260c9400480e7001a00541458a11043e2cec235802301ea09cc13f865703861aec2c586a50a3a000406688871ede3fe47758fd913f24ef436680d300ba10c4002867b09c6213c8758637039a09aa000c27f1522003400380291782223c000879114660944af0401b802a2844548800700522a4c006800901ce162c2d585a505d2055c8589523119e02843aa944104fe12ec10f86cd0072223c1c48000802b2a4400380291526003400480e70b1600543a2801d0d4a147410f8b3b004e16ac17490b12a4602843ad9441277a1b3401c83d5122602e425b888f22761c9c11e801a804f001c014846b15260c9400480e720660334010cbc1156e4ae200ec0151522001c0148a93064a003432b800901ce1aec0ab85a51c86087c59d80f51ece4ef401082e9003a12bc0af86a305a24fc40e8940c8043001c0148a93064a2a4400a874502ae1694006821f167611ac010807501ea3d9c81986570012039c35d84d526763cacb408027151a06542218bbf005a221c127402d9c86196c1b383cd2051009e1369597014d008627b8ed901420ba200aca91000e00a45498325001a002407395a705d216ac81e821f167603d400a8157003a12bc277815f13b63b6200ec2e90b563d9c0339039267a249a00ac00700522a4c1928b3b08d640cc7218a91001a002407386bb0d4a14740668bc1092601dc20b80c1003d004e010800d9502002407380070052004c548800d002a2cec0138127212600740ab815f177e14742f28e8e804f001c0148015167600340098a91064e267c4a8802d004e2252016c00901ce001c0148109043a44c4578802b94a62daa013c00901ce009c17484d5133227244cf88cb001a001c0148015167607d40098a911502162c36b85ad0056116c2368465016e2f045b580ef0192212ca49815700ae1e2c115807500aa2fe2015c02705d2267c4a88993124a001c0148015167600340098a91064e0024073858b094200ac5b581a1186227a427c8af1178206c49b5865917de0be44d6402b800e00a400a8b3b0dae00340fa801315222a0400480e70b1644c424289a725e208ac0ca8355054e26b4415815e804f001c01480151676004c27180191125005600980151129007634980070052162c09394e9212651e4960815705d2057c1d891c915250056006801315222a0400480e7000e00a400a815f003a43640ca843f004e2dac0d086d529862a4c4a78a9b178a049c0ab4027812a224a00ec849000e00a4235832707622bc40d28d9508e244b427c4015800e00a42358a91064e424c4c9899f022e2adc4a88bc12986014c27c801515e2458c02c801783ca46ac5b540159522001c0149093133e2544a6183e513262adc5e081170c862124235800901ce13945b58acb260e537c54981e50cd203bc00a81570a3a59cc2db9580802b424c4cc89c9132a259c34785ed1522002407380070b420054195877b0f1614f4a1084af05d10056003802916d600240738249012202bc0b082e8801b004c5488a810012039c0038029140a280433d845f002e005459d842d0dda10ac00e815f0c86424c22e8993132e2dac08b895325124a2c6ac88cd152603bc07d80fd15e218740d48a9b012e055c174802d095e491427a8031001900760038029003a4a1c5e0884308be43644098af1227604742d08156803b001c014842d08be0024073868f0d22057c0ab90d915362bc454985ad0239005e0098894802b19ec0098a9115020024073801703d2456c4f88bc5024e53a48498157002a0ba200bc0071502004c548867b0dda08e4014845f064e0024073858b0016135400b8995133e26643a789511196272425083e5003a055c348802710961f2c5b58e6704922bc40d886590142436401d953105f2057c4d6802b0c8619b428d92df01064d9a013ca8100262a440ab85a10012039c00584d51086001c193858b0f161ea43d387d113121d1443289630ce621f460f80b70dae03bc97c852f00ea229c115401d9086548c01a913a802f002407381272126055c00ac5b102bd004e0038029004e19ec22f801516760024073801702121b5c19280ef1502004c0af858b212610c44c98995133e2efc11c86ed124a1d3c4a888cb09420f9444281e90966598c89781bd0f16208c01782e92a420074578815711ba0cd457989ac805f002407380070052548cb4781570ce619fc34285a310ca45cca4981210cb200da013c01302be) (ReplayFast.packedGroup 4 0x1e4400290b12a46016c112400585d216ac0524003801a00240738003000a42c409e8340800b055c001800700520024073800d04422cec23585c115220c9c0008af10b16027c9dd875b000a1e2c3c890af24b22f0407786850a4655bc3c68117028e04f400f888312924d34243802a800b000c006800901ce027c9dd8745000e00a41108b3b08d62a44193800115e2001444389f908622d5c33d8443138e273c27c811712a2458c5298016800b000c006800901ce027c9dd8745000e00a41108b3b08d62a44193800115e22f0485a96711c4e0fb44e3813d09f21f343bd8adc8007001c014800901ce00341108b3b08d61704548832700022bc4174800317821e44b388e27025a0f941f689c716d613e444786a7000a055c2ce832b0fa20ccc124874520820a4401e804d027642a2002c88f000e00a40008af10012039c006822116762a445e0967107da13e4193812d16d60f942c58a9b047221241a4816f26b601fa001c00715220024073800d05d2170444389f9088e000c2ce81570d4a14741b44003800e00a400480e7001a088459d846b00022bc40d28a91110e27e42238327066610c433d884f0b82008c819848716d60faca3b81e513c227e40038a91064e00340ab8779207d0006006822300260004369800c80032a4400380291526))) (q (ReplayFast.packedGroup 3 0x2bc40968b6b0f2211b474288c1122a249418b915b10da0a6c33d88370021002e003802900062a4c548800502ae1694193800115e2004c174800b00f20f6459d4013801a195400480e70b7200140ab8a91110e27e43bc80070052000c54985a5064e000457882250026008c00a8b6b14a6253421889c90cf630bc3e98489226d005641881bd22e5004e00686cf0002000c112800502ae2a4444389f90ef2001c0148a930b4a117c232867b16d63a0c055400580060004006800901ce162c002801300160892009c51d0d4a135432a90b12a46021c1124005801a002407385b3000e00a40018a9315220004578858b1782) (q (ReplayFast.packedGroup 2 0x1e4409686a716d600442dc86550046089419c81bd0132083410a906914ce1322008c00700520c9c0008af1025a2dac3c881570b4a002407382e90c9a01e4b338b3b002203bc898867b22b627b44f782390dda254c46389c916421f3c12480c10a7213d4172894309a24d342f0857c8023001c01483270002) (ReplayFast.packedGroup 1 0x38029001a003c003802915220c9c0008af1001a0024073858b00062a4c00281570b4a002c5e0888f08da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39320 : (runProg 6 (evenMask 217) (s39320,get4 s39320 0) p39320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h64 h78 h80 h84 h87 h94 h96 h118 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39320 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2965,Z7550,(R u1 Z3 1)⟩,⟨(R Z693 u16 16),(R (R (R Z4177 u60 60) u78 78) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z5310 u60 60) u124 124),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2201,Z6338,Z2201,Z2201⟩⟩,⟨⟨(R Z166 u20 20),Z3255,Z7840,(R Z166 u20 20)⟩,⟨(R u84 Z1029 84),(R (R Z4748 u60 60) u124 124),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1591,(R (R (R Z5669 u60 60) u96 96) u124 124),Z1591,Z1591⟩,⟨(R u109 Z2323 109),(R Z6657 u118 118),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z328,Z3500,Z328,Z328⟩,⟨(R u23 Z1161 23),(R (R Z4999 u60 60) u124 124),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1876,Z5789,Z1876,Z1876⟩,⟨(R u113 Z2521 113),Z6891,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z479,Z3712,Z479,Z479⟩,⟨(R u30 Z1325 30),(R (R Z5151 u78 78) u96 96),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2047,Z6050,Z2047,Z2047⟩,⟨Z2756,Z7197,Z2756,Z2756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2998 u124 124),(R Z7628 u118 118),(R u65 Z28 65)⟩,⟨(R u80 Z812 80),(R Z4432 u96 96),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R Z1514 u94 94),Z5474,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2225 43),Z6406,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u84 Z187 84),Z3323,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1077,Z4804,Z1077,Z1077⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5711 u96 96),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2339 45),Z6719,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z357,Z3547,Z357,Z357⟩,⟨(R u23 Z1204 23),(R (R Z5044 u60 60) u124 124),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u109 Z1925 109),Z5833,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2557 113),(R Z6967 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3765,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1358 u94 94),(R Z5170 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2063,Z6102,Z2063,Z2063⟩,⟨Z2818,Z7249,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u45 Z3121 45),Z7675,(R u1 Z45 1)⟩,⟨(R Z905 u20 20),(R Z4562 u96 96),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u30 Z1531 30),(R (R Z5595 u60 60) u124 124),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨Z2242,Z6466,Z2242,Z2242⟩⟩,⟨⟨Z247,Z3392,Z247,Z247⟩,⟨Z1105,(R Z4866 u96 96),Z1105,Z1105⟩,⟨Z1774,(R (R Z5747 u60 60) u124 124),Z1774,Z1774⟩,⟨Z2435,Z6798,Z2435,Z2435⟩⟩,⟨⟨Z383,Z3601,Z383,Z383⟩,⟨Z1275,(R Z5089 u78 78),Z1275,Z1275⟩,⟨Z1966,(R (R Z5861 u60 60) u124 124),Z1966,Z1966⟩,⟨(R u113 Z2617 113),(R Z7018 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z559,Z3817,Z559,Z559⟩,⟨Z1389,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1389,Z1389⟩,⟨Z2084,Z6152,Z2084,Z2084⟩,⟨Z2847,(R Z7430 u118 118),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 Z3185 128),Z7797,(R u65 Z115 65)⟩,⟨(R u84 Z972 84),(R (R Z4662 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1575,(R (R Z5629 u60 60) u124 124),Z1575,Z1575⟩,⟨(R u45 Z2301 45),Z6550,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z292,Z3454,Z292,Z292⟩,⟨(R Z1144 u118 118),Z4899,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1833,(R Z5767 u96 96),Z1833,Z1833⟩,⟨(R u49 Z2502 49),Z6837,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3653,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1305,(R Z5125 u78 78),Z1305,Z1305⟩,⟨Z2018,Z5990,Z2018,Z2018⟩,⟨Z2681,Z7101,Z2681,Z2681⟩⟩,⟨⟨(R u80 Z609 80),Z3873,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1411,(R Z5270 u96 96),Z1411,Z1411⟩,⟨Z2101,Z6214,Z2101,Z2101⟩,⟨(R u128 Z2883 128),Z7466,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2978,(R Z7574 u118 118),(R u1 Z9 1)⟩,⟨(R Z748 u16 16),(R Z4186 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1470 30),(R (R Z5440 u60 60) u124 124),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨Z2205,Z6354,Z2205,Z2205⟩⟩,⟨⟨(R u84 Z175 84),(R u128 Z3298 128),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1033 84),(R Z4759 u78 78),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1614,Z5678,Z1614,Z1614⟩,⟨(R u109 Z2327 109),Z6664,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z335,Z3506,Z335,Z335⟩,⟨(R u23 Z1165 23),(R (R Z5009 u60 60) u124 124),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1884,Z5798,Z1884,Z1884⟩,⟨(R u49 Z2525 49),Z6915,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z488,Z3724,Z488,Z488⟩,⟨Z1336,(R (R Z5155 u78 78) u96 96),Z1336,Z1336⟩,⟨Z2051,Z6062,Z2051,Z2051⟩,⟨Z2760,Z7210,Z2760,Z2760⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u43 Z3018 43),Z7637,(R u65 Z32 65)⟩,⟨(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R Z4459 u60 60) u124 124),(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨Z1518,Z5484,Z1518,Z1518⟩,⟨(R u107 Z2229 107),Z6422,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3328,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1090 u87 87),Z4826,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5716 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2360 109),Z6736,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z365,Z3559,Z365,Z365⟩,⟨(R u23 Z1211 23),(R (R Z5055 u60 60) u124 124),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z1939,Z5839,Z1939,Z1939⟩,⟨(R u49 Z2576 49),Z6975,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u43 Z525 43),Z3773,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1362,(R Z5176 u78 78),Z1362,Z1362⟩,⟨Z2067,Z6116,Z2067,Z2067⟩,⟨Z2830,Z7269,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 Z3141 109),Z7706,(R u65 Z65 65)⟩,⟨(R u84 Z920 84),(R (R (R Z4577 u60 60) u96 96) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u30 Z1535 30),Z5606,(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u43 Z2247 43),(R Z6480 u118 118),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z263,Z3397,Z263,Z263⟩,⟨(R u30 Z1110 30),Z4872,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1779,(R Z5754 u96 96),Z1779,Z1779⟩,⟨(R (R Z2460 u16 16) u64 64),Z6806,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u80 Z388 80),Z3614,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1281,(R Z5093 u78 78),Z1281,Z1281⟩,⟨Z1976,(R (R Z5867 u60 60) u124 124),Z1976,Z1976⟩,⟨(R Z2651 u20 20),Z7029,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z587 u16 16),Z3829,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1393,(R (R Z5219 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2088,Z6160,Z2088,Z2088⟩,⟨Z2856,Z7438,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3232 u64 64),Z7805,(R u65 Z125 65)⟩,⟨(R u84 Z1017 84),(R (R Z4683 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1579,Z5641,Z1579,Z1579⟩,⟨(R u45 Z2310 45),Z6562,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3462,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1149 23),(R Z4908 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1849,(R Z5772 u96 96),Z1849,Z1849⟩,⟨(R u113 Z2508 113),Z6856,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3675,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1309,(R Z5130 u78 78),Z1309,Z1309⟩,⟨Z2025,Z6007,Z2025,Z2025⟩,⟨(R u49 Z2694 49),Z7129,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u45 Z625 45),Z3881,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1416,(R Z5275 u96 96),Z1416,Z1416⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6226,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2893,Z7476,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2990,Z7607,(R u65 Z20 65)⟩,⟨(R u80 Z755 80),(R (R Z4244 u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1503,(R (R Z5451 u60 60) u124 124),Z1503,Z1503⟩,⟨(R u43 Z2214 43),Z6380,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u84 Z179 84),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1037 84),(R Z4764 u78 78),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1621 u96 96),(R (R Z5695 u60 60) u124 124),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u45 Z2331 45),Z6678,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z348,Z3524,Z348,Z348⟩,⟨(R u23 Z1169 23),(R Z5015 u96 96),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1888,Z5812,Z1888,Z1888⟩,⟨(R u49 Z2529 49),Z6940,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z500,Z3756,Z500,Z500⟩,⟨Z1343,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1343,Z1343⟩,⟨Z2055,Z6076,Z2055,Z2055⟩,⟨(R u23 Z2796 23),Z7228,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u107 Z3044 107),Z7660,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4502 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u30 Z1523 30),(R (R Z5491 u60 60) u124 124),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u107 Z2234 107),Z6438,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3351,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,(R Z4849 u96 96),Z1095,Z1095⟩,⟨Z1754,Z5725,Z1754,Z1754⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6758,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z374 u16 16),Z3575,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1227 u20 20),(R Z5064 u78 78),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1953,(R (R Z5847 u60 60) u124 124),Z1953,Z1953⟩,⟨(R u113 Z2602 113),Z6980,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3797,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1371,(R Z5181 u78 78),Z1371,Z1371⟩,⟨Z2076,Z6126,Z2076,Z2076⟩,⟨(R Z2837 u87 87),Z7400,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 Z3150 109),Z7742,(R u65 Z69 65)⟩,⟨(R u84 Z924 84),(R Z4586 u96 96),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u30 Z1539 30),(R Z5611 u96 96),(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u107 Z2270 107),Z6506,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z272,Z3417,Z272,Z272⟩,⟨Z1114,(R (R Z4880 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1784,(R Z5759 u96 96),Z1784,Z1784⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6815,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R u80 Z393 80),Z3619,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1287,(R Z5098 u78 78),Z1287,Z1287⟩,⟨(R Z1990 u118 118),Z5954,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2660,Z7047,Z2660,Z2660⟩⟩,⟨⟨(R u80 Z592 80),Z3842,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1400,(R Z5248 u96 96),Z1400,Z1400⟩,⟨Z2092,Z6182,Z2092,Z2092⟩,⟨(R Z2865 u64 64),Z7447,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3237,(R Z7812 u118 118),(R u65 Z130 65)⟩,⟨(R u84 Z1021 84),(R (R Z4710 u60 60) u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u23 Z1583 23),(R (R Z5651 u60 60) u124 124),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2314 109),(R Z6616 u118 118),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u23 Z303 23),Z3467,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u23 Z1153 23),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1856,(R Z5777 u96 96),Z1856,Z1856⟩,⟨(R u113 Z2512 113),Z6861,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z466,Z3682,Z466,Z466⟩,⟨(R u30 Z1314 30),(R Z5141 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2032,Z6018,Z2032,Z2032⟩,⟨(R u113 Z2725 113),(R Z7148 u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 Z657 109),Z3885,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5289 u60 60) u124 124),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2176,Z6302,Z2176,Z2176⟩,⟨(R u113 Z2928 113),Z7506,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2994 u124 124),(R Z7619 u118 118),(R u65 Z24 65)⟩,⟨Z767,(R (R Z4357 u60 60) u124 124),Z767,Z767⟩,⟨Z1507,(R Z5465 u96 96),Z1507,Z1507⟩,⟨(R u43 Z2221 43),Z6390,(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨(R u84 Z183 84),Z3318,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1041 84),(R Z4774 u96 96),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u30 Z1626 30),(R (R Z5706 u60 60) u124 124),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2335 45),(R Z6694 u118 118),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z352 u87 87),Z3542,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1173 23),Z5023,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u45 Z1898 45),(R (R Z5825 u60 60) u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2550 113),Z6957,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3761,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1353,(R Z5166 u78 78),Z1353,Z1353⟩,⟨Z2059,(R Z6086 u118 118),Z2059,Z2059⟩,⟨(R u23 Z2807 23),Z7238,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u45 Z3108 45),Z7667,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4541 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u30 Z1527 30),(R (R Z5506 u60 60) u124 124),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u107 Z2238 107),Z6454,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3372,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1100 30),(R Z4861 u96 96),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1769,(R (R Z5735 u60 60) u124 124),Z1769,Z1769⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6787,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z379 u16 16),Z3582,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u84 Z1246 84),(R Z5069 u78 78),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z1962,(R (R Z5857 u60 60) u124 124),Z1962,Z1962⟩,⟨(R u113 Z2612 113),Z6998,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3811,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1384,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1384,Z1384⟩,⟨Z2080,Z6140,Z2080,Z2080⟩,⟨Z2841,Z7417,Z2841,Z2841⟩⟩⟩,⟨⟨⟨Z88,(R u30 Z3165 30),(R Z7759 u118 118),Z88⟩,⟨Z936,Z4624,Z936,Z936⟩,⟨(R u30 Z1545 30),(R Z5615 u96 96),(R u30 Z1545 30),(R u30 Z1545 30)⟩,⟨(R u107 Z2277 107),Z6526,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z283,Z3436,Z283,Z283⟩,⟨Z1127,(R (R Z4891 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u107 Z1819 107),(R Z5763 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2492 49),Z6823,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u80 Z399 80),Z3635,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1299,(R (R Z5117 u78 78) u96 96),Z1299,Z1299⟩,⟨(R Z1994 u118 118),Z5976,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R u84 Z2667 84),Z7076,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u80 Z602 80),Z3854,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1407,(R (R Z5265 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2097,Z6202,Z2097,Z2097⟩,⟨Z2873,Z7462,Z2873,Z2873⟩⟩⟩,⟨⟨⟨Z159,(R u128 Z3242 128),(R Z7833 u118 118),Z159⟩,⟨(R u84 Z1025 84),(R (R Z4723 u60 60) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u23 Z1587 23),Z5662,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 Z2319 109),(R Z6638 u118 118),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u23 Z310 23),Z3493,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1157 23),(R Z4981 u96 96),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1864,(R Z5785 u96 96),Z1864,Z1864⟩,⟨(R u113 Z2516 113),(R Z6870 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z474,Z3690,Z474,Z474⟩,⟨(R u30 Z1320 30),(R Z5147 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2041,Z6034,Z2041,Z2041⟩,⟨Z2748,Z7191,Z2748,Z2748⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4112 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u84 Z1441 84),Z5301,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2195,Z6318,Z2195,Z2195⟩,⟨Z2942,Z7540,Z2942,Z2942⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2968 u60 60),Z7554,(R u1 Z4 1)⟩,⟨Z724,(R (R (R Z4178 u60 60) u78 78) u124 124),Z724,Z724⟩,⟨Z1466,(R (R Z5311 u60 60) u124 124),Z1466,Z1466⟩,⟨Z2202,Z6340,Z2202,Z2202⟩⟩,⟨⟨(R Z167 u20 20),Z3263,(R Z7849 u118 118),(R Z167 u20 20)⟩,⟨(R u84 Z1030 84),(R Z4753 u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u23 Z1592 23),(R Z5670 u96 96),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2324 109),(R Z6658 u118 118),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z330,Z3501,Z330,Z330⟩,⟨(R u23 Z1162 23),Z5000,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1877,Z5792,Z1877,Z1877⟩,⟨Z2522,Z6895,Z2522,Z2522⟩⟩,⟨⟨Z480,Z3715,Z480,Z480⟩,⟨(R u30 Z1326 30),(R (R Z5152 u78 78) u96 96),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2048,Z6054,Z2048,Z2048⟩,⟨Z2757,Z7200,Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2999,Z7630,(R u65 Z29 65)⟩,⟨(R u80 Z821 80),Z4440,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R Z1515 u94 94),Z5476,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2226 107),Z6410,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z189,Z3324,Z189,Z189⟩,⟨Z1078,Z4806,Z1078,Z1078⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5712 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2356 109),Z6721,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z359,Z3553,Z359,Z359⟩,⟨(R u23 Z1205 23),(R (R Z5048 u60 60) u124 124),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u109 Z1930 109),(R (R Z5835 u60 60) u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2558 113),Z6969,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z512,Z3767,Z512,Z512⟩,⟨(R Z1359 u94 94),(R Z5171 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2064,Z6110,Z2064,Z2064⟩,⟨Z2819,Z7255,Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 Z3134 109),(R Z7683 u118 118),(R u65 Z62 65)⟩,⟨(R Z906 u20 20),(R Z4565 u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u30 Z1532 30),(R Z5598 u96 96),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u43 Z2243 43),Z6470,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z258,Z3393,Z258,Z258⟩,⟨(R u30 Z1106 30),(R Z4867 u96 96),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1775,(R (R Z5750 u60 60) u124 124),Z1775,Z1775⟩,⟨(R Z2457 u16 16),Z6800,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u80 Z384 80),Z3602,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1276,(R Z5090 u78 78),Z1276,Z1276⟩,⟨Z1967,Z5862,Z1967,Z1967⟩,⟨Z2626,(R Z7023 u118 118),Z2626,Z2626⟩⟩,⟨⟨Z565,Z3818,Z565,Z565⟩,⟨Z1390,(R Z5192 u78 78),Z1390,Z1390⟩,⟨Z2085,(R Z6154 u118 118),Z2085,Z2085⟩,⟨Z2850,Z7432,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 Z3196 128),Z7798,(R u65 Z116 65)⟩,⟨Z982,(R (R Z4664 u60 60) u124 124),Z982,Z982⟩,⟨Z1576,Z5632,Z1576,Z1576⟩,⟨(R u45 Z2307 45),(R Z6554 u118 118),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3456,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1145 u94 94) u118 118),(R (R Z4901 u60 60) u124 124),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1837,(R Z5769 u96 96),Z1837,Z1837⟩,⟨(R u49 Z2505 49),Z6840,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3654,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1306,(R Z5127 u78 78),Z1306,Z1306⟩,⟨Z2020,Z5998,Z2020,Z2020⟩,⟨(R u49 Z2682 49),Z7108,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z615,Z3875,Z615,Z615⟩,⟨Z1412,(R Z5271 u96 96),Z1412,Z1412⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6218 u118 118),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2884 128),Z7468,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2979,Z7576,(R u1 Z12 1)⟩,⟨(R Z749 u16 16),(R (R Z4241 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 Z1471 30),Z5441,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨Z2206,Z6358,Z2206,Z2206⟩⟩,⟨⟨Z176,(R u128 Z3304 128),Z176,Z176⟩,⟨(R u84 Z1034 84),(R Z4760 u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1617,(R (R Z5684 u60 60) u124 124),Z1617,Z1617⟩,⟨(R u109 Z2328 109),Z6666,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z341,Z3517,Z341,Z341⟩,⟨(R u23 Z1166 23),(R Z5012 u96 96),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1885,(R (R Z5804 u60 60) u124 124),Z1885,Z1885⟩,⟨(R u49 Z2526 49),Z6933,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z489,Z3733,Z489,Z489⟩,⟨Z1337,(R (R Z5156 u78 78) u96 96),Z1337,Z1337⟩,⟨Z2052,Z6070,Z2052,Z2052⟩,⟨Z2787,Z7215,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u107 Z3037 107),Z7644,(R u65 Z34 65)⟩,⟨(R (R u80 (R Z829 u78 78) 80) u96 96),(R (R Z4460 u60 60) u124 124),(R (R u80 (R Z829 u78 78) 80) u96 96),(R (R u80 (R Z829 u78 78) 80) u96 96)⟩,⟨(R u30 Z1520 30),(R (R Z5485 u60 60) u124 124),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2230 107),Z6426,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3337,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1091 u87 87),(R Z4828 u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5717,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2361 109),Z6738,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z366,Z3560,Z366,Z366⟩,⟨Z1216,(R Z5058 u78 78),Z1216,Z1216⟩,⟨Z1943,(R (R Z5840 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u49 Z2579 49),Z6976,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u43 Z528 43),Z3774,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1365,(R Z5177 u78 78),Z1365,Z1365⟩,⟨Z2068,Z6118,Z2068,Z2068⟩,⟨Z2834,Z7270,Z2834,Z2834⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 Z3143 109),Z7712,(R u65 Z66 65)⟩,⟨(R u84 Z921 84),(R (R (R Z4578 u60 60) u96 96) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u30 Z1536 30),(R Z5608 u96 96),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u43 Z2249 43),Z6482,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z267,Z3399,Z267,Z267⟩,⟨Z1111,Z4874,Z1111,Z1111⟩,⟨Z1780,(R Z5755 u96 96),Z1780,Z1780⟩,⟨(R u80 Z2474 80),Z6808,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u80 Z390 80),Z3616,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1283,(R Z5094 u78 78),Z1283,Z1283⟩,⟨Z1982,(R (R Z5869 u60 60) u124 124),Z1982,Z1982⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7032 u118 118),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z588 u16 16),Z3830,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1397,(R Z5237 u96 96),Z1397,Z1397⟩,⟨Z2089,Z6162,Z2089,Z2089⟩,⟨Z2859,(R Z7440 u118 118),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3234 u64 64),(R Z7808 u118 118),(R u65 Z126 65)⟩,⟨(R u84 Z1018 84),(R (R Z4684 u60 60) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u23 Z1580 23),(R (R Z5644 u60 60) u124 124),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2311 45),Z6602,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3463,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1150 23),(R Z4909 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1850,(R Z5773 u96 96),Z1850,Z1850⟩,⟨(R u113 Z2509 113),Z6857,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z455,Z3677,Z455,Z455⟩,⟨Z1311,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1311,Z1311⟩,⟨Z2026,Z6008,Z2026,Z2026⟩,⟨(R u113 Z2718 113),Z7131,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u45 Z628 45),Z3882,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1419,(R Z5276 u96 96),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6296,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2902 49),Z7477,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2991,(R Z7608 u118 118),(R u65 Z21 65)⟩,⟨(R u80 Z756 80),(R Z4332 u96 96),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1504,(R Z5454 u96 96),Z1504,Z1504⟩,⟨(R u43 Z2216 43),Z6384,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z180,(R u128 (R (R Z3315 u96 96) u124 124) 128),Z180,Z180⟩,⟨(R u84 Z1038 84),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R (R Z1622 u87 87) u96 96),(R (R Z5699 u60 60) u124 124),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u45 Z2332 45),Z6680,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z349 u87 87),Z3525,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1170 23),(R Z5016 u96 96),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1889,(R (R Z5814 u60 60) u124 124),Z1889,Z1889⟩,⟨(R u49 Z2530 49),(R Z6942 u118 118),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z501,Z3758,Z501,Z501⟩,⟨Z1347,(R Z5163 u78 78),Z1347,Z1347⟩,⟨Z2056,Z6078,Z2056,Z2056⟩,⟨(R u23 Z2797 23),Z7232,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u107 Z3045 107),Z7661,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4503 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u30 Z1524 30),(R (R Z5496 u60 60) u124 124),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u107 Z2235 107),Z6442,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3352,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,(R (R Z4856 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1755,Z5728,Z1755,Z1755⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6762,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3578,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u84 Z1239 84),(R Z5065 u78 78),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1955,(R (R Z5850 u60 60) u124 124),Z1955,Z1955⟩,⟨(R u113 Z2603 113),Z6995,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3799,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1381,(R Z5182 u78 78),Z1381,Z1381⟩,⟨Z2077,Z6128,Z2077,Z2077⟩,⟨(R Z2838 u87 87),Z7405,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 Z3151 109),Z7748,(R u65 Z70 65)⟩,⟨Z926,Z4592,Z926,Z926⟩,⟨(R u30 Z1540 30),(R Z5612 u96 96),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u107 Z2272 107),Z6510,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z273,Z3432,Z273,Z273⟩,⟨(R u30 Z1115 30),Z4881,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u43 Z1789 43),(R Z5760 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6816,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R u80 Z394 80),Z3620,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1290,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1290,Z1290⟩,⟨Z1991,Z5956,Z1991,Z1991⟩,⟨(R u84 Z2661 84),Z7048,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z593,Z3843,Z593,Z593⟩,⟨Z1401,(R (R Z5255 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2093,Z6186,Z2093,Z2093⟩,⟨(R Z2866 u64 64),(R Z7449 u118 118),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨Z139,(R u128 Z3238 128),(R Z7819 u118 118),Z139⟩,⟨(R u84 Z1022 84),(R (R Z4712 u60 60) u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1584,(R Z5653 u96 96),Z1584,Z1584⟩,⟨(R u109 Z2315 109),Z6618,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u23 Z306 23),Z3488,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u23 Z1154 23),(R (R Z4934 u60 60) u124 124),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1858,(R (R (R Z5780 u60 60) u96 96) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2513 113),Z6863,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z470,Z3684,Z470,Z470⟩,⟨Z1317,(R Z5143 u78 78),Z1317,Z1317⟩,⟨Z2034,Z6020,Z2034,Z2034⟩,⟨(R u113 Z2726 113),Z7149,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 Z659 109),Z3886,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1436 u60 60),Z5290,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2177,Z6304,Z2177,Z2177⟩,⟨(R u113 Z2930 113),Z7507,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2995 u124 124),Z7620,(R u65 Z25 65)⟩,⟨Z776,(R (R Z4359 u60 60) u124 124),Z776,Z776⟩,⟨Z1509,(R Z5469 u96 96),Z1509,Z1509⟩,⟨(R u43 Z2222 43),Z6392,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u84 Z184 84),Z3319,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1042,(R (R Z4781 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u30 Z1627 30),(R Z5708 u96 96),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2336 45),(R Z6696 u118 118),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z353,Z3543,Z353,Z353⟩,⟨(R u23 Z1174 23),(R (R Z5026 u60 60) u124 124),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨(R u45 Z1899 45),Z5826,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2551 113),Z6959,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3762,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1354 u94 94),(R Z5167 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2060,(R Z6088 u118 118),Z2060,Z2060⟩,⟨Z2808,Z7240,Z2808,Z2808⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u45 Z3115 45),(R Z7669 u118 118),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4542 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u30 Z1528 30),(R (R Z5507 u60 60) u124 124),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u107 Z2239 107),Z6456,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3375,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1102,(R Z4863 u96 96),Z1102,Z1102⟩,⟨Z1770,(R (R Z5740 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6789 u118 118),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z380,Z3583,Z380,Z380⟩,⟨(R (R Z1251 u87 87) u96 96),(R (R (R Z5070 u60 60) u78 78) u124 124),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨Z1963,Z5858,Z1963,Z1963⟩,⟨(R u113 Z2613 113),Z7010,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3813,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1385,(R Z5188 u78 78),Z1385,Z1385⟩,⟨Z2081,Z6142,Z2081,Z2081⟩,⟨Z2843,(R Z7419 u118 118),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u30 Z3167 30),Z7760,(R u1 Z89 1)⟩,⟨(R Z960 u20 20),(R (R Z4637 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1572,(R Z5616 u96 96),Z1572,Z1572⟩,⟨(R Z2294 u124 124),Z6538,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z285,Z3439,Z285,Z285⟩,⟨Z1133,Z4892,Z1133,Z1133⟩,⟨(R u107 Z1827 107),(R Z5764 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2495 49),Z6826,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z402,Z3637,Z402,Z402⟩,⟨Z1301,(R Z5119 u78 78),Z1301,Z1301⟩,⟨(R Z1995 u118 118),Z5978,(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨(R u84 Z2670 84),Z7079,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u80 Z603 80),Z3861,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1408,Z5267,Z1408,Z1408⟩,⟨Z2098,Z6204,Z2098,Z2098⟩,⟨(R u128 Z2874 128),Z7463,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u128 Z3244 128),Z7834,(R Z162 u20 20)⟩,⟨(R u84 Z1026 84),(R (R Z4724 u60 60) u124 124),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1588,(R Z5664 u96 96),Z1588,Z1588⟩,⟨(R u109 Z2320 109),(R Z6640 u118 118),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u23 Z314 23),Z3495,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1158 23),(R (R Z4988 u60 60) u124 124),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1866,(R (R (R Z5786 u60 60) u96 96) u124 124),Z1866,Z1866⟩,⟨(R u113 Z2517 113),Z6871,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z475,Z3707,Z475,Z475⟩,⟨Z1321,(R (R Z5148 u78 78) u96 96),Z1321,Z1321⟩,⟨Z2043,Z6044,Z2043,Z2043⟩,⟨Z2750,Z7192,Z2750,Z2750⟩⟩,⟨⟨(R Z665 u78 78),(R Z4122 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1442,(R (R Z5304 u60 60) u124 124),Z1442,Z1442⟩,⟨Z2196,Z6326,Z2196,Z2196⟩,⟨Z2946,(R Z7542 u118 118),Z2946,Z2946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2971,(R Z7562 u118 118),(R u1 Z5 1)⟩,⟨(R Z746 u16 16),(R (R (R Z4179 u60 60) u78 78) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1467 30),(R Z5433 u96 96),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨Z2203,Z6350,Z2203,Z2203⟩⟩,⟨⟨Z172,(R u128 Z3292 128),Z172,Z172⟩,⟨(R u84 Z1031 84),(R Z4757 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1610,(R Z5671 u96 96),Z1610,Z1610⟩,⟨(R u109 Z2325 109),(R Z6660 u118 118),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z331,Z3503,Z331,Z331⟩,⟨(R u23 Z1163 23),(R Z5002 u96 96),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1879,(R (R Z5793 u60 60) u124 124),Z1879,Z1879⟩,⟨(R u49 Z2523 49),Z6905,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z483,Z3716,Z483,Z483⟩,⟨Z1327,(R (R Z5153 u78 78) u96 96),Z1327,Z1327⟩,⟨Z2049,Z6056,Z2049,Z2049⟩,⟨Z2758,Z7203,Z2758,Z2758⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u43 Z3011 43),Z7633,(R u65 Z30 65)⟩,⟨(R (R u80 (R Z824 u78 78) 80) u96 96),(R (R Z4457 u60 60) u124 124),(R (R u80 (R Z824 u78 78) 80) u96 96),(R (R u80 (R Z824 u78 78) 80) u96 96)⟩,⟨(R Z1516 u94 94),(R (R Z5478 u60 60) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2227 107),Z6418,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z194,Z3325,Z194,Z194⟩,⟨Z1088,Z4808,Z1088,Z1088⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2357 109),Z6725,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z360,Z3555,Z360,Z360⟩,⟨(R u23 Z1209 23),(R (R Z5051 u60 60) u124 124),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u109 Z1931 109),(R (R Z5836 u60 60) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2574 u118 118),Z6972,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u43 Z519 43),Z3769,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1360,(R Z5173 u78 78),Z1360,Z1360⟩,⟨Z2065,Z6112,Z2065,Z2065⟩,⟨Z2821,Z7266,Z2821,Z2821⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z3137 109),Z7694,(R u65 Z63 65)⟩,⟨(R Z907 u20 20),(R Z4567 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u30 Z1533 30),Z5599,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u43 Z2244 43),Z6472,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z261,Z3394,Z261,Z261⟩,⟨Z1107,Z4868,Z1107,Z1107⟩,⟨Z1776,(R (R Z5751 u60 60) u124 124),Z1776,Z1776⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6802 u118 118),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z385,Z3603,Z385,Z385⟩,⟨Z1278,(R Z5091 u78 78),Z1278,Z1278⟩,⟨Z1969,(R (R Z5863 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2628,Z7024,Z2628,Z2628⟩⟩,⟨⟨Z579,Z3823,Z579,Z579⟩,⟨Z1391,(R Z5212 u96 96),Z1391,Z1391⟩,⟨Z2086,(R Z6156 u118 118),Z2086,Z2086⟩,⟨Z2852,Z7434,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3209 u94 94) u118 118),Z7803,(R u65 Z117 65)⟩,⟨(R Z988 u87 87),(R (R Z4681 u60 60) u124 124),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u23 Z1577 23),(R (R Z5635 u60 60) u124 124),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2308 45),Z6558,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3458,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1146 u94 94) u118 118),(R (R Z4902 u60 60) u124 124),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1840,(R Z5770 u96 96),Z1840,Z1840⟩,⟨(R u113 Z2506 113),Z6842,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3671,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1307,(R (R Z5128 u78 78) u96 96),Z1307,Z1307⟩,⟨Z2021,Z6005,Z2021,Z2021⟩,⟨(R u49 Z2688 49),Z7110,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,⟨Z1413,(R Z5273 u96 96),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6220 u118 118),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 Z2886 128),Z7474,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2982,Z7591,(R u1 Z18 1)⟩,⟨(R u80 Z752 80),(R (R Z4242 u60 60) u124 124),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u30 Z1474 30),(R Z5444 u96 96),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u43 Z2212 43),Z6362,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u84 Z177 84),(R u128 (R Z3311 u124 124) 128),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1035 84),(R Z4761 u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R (R Z1619 u87 87) u96 96),Z5685,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨Z2329,(R Z6674 u118 118),Z2329,Z2329⟩⟩,⟨⟨Z344,Z3521,Z344,Z344⟩,⟨(R u23 Z1167 23),(R Z5013 u96 96),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1886,Z5805,Z1886,Z1886⟩,⟨(R u49 Z2527 49),Z6934,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z495,Z3735,Z495,Z495⟩,⟨Z1341,(R Z5157 u78 78),Z1341,Z1341⟩,⟨Z2053,Z6072,Z2053,Z2053⟩,⟨(R u23 Z2791 23),Z7222,(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩⟩,⟨⟨⟨Z35,(R u107 Z3041 107),Z7646,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4473 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u30 Z1521 30),Z5487,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u107 Z2232 107),Z6430,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3339,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1093,(R (R Z4835 u60 60) u124 124),Z1093,Z1093⟩,⟨Z1731,(R (R Z5722 u60 60) u124 124),Z1731,Z1731⟩,⟨(R u109 Z2363 109),Z6742,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z369,Z3561,Z369,Z369⟩,⟨Z1217,(R Z5062 u78 78),Z1217,Z1217⟩,⟨Z1947,Z5842,Z1947,Z1947⟩,⟨(R u49 Z2588 49),(R Z6978 u118 118),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3793,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1368,(R Z5179 u78 78),Z1368,Z1368⟩,⟨Z2069,Z6120,Z2069,Z2069⟩,⟨(R Z2835 u87 87),Z7275,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 Z3145 109),(R Z7719 u118 118),(R u65 Z67 65)⟩,⟨(R u84 Z922 84),(R (R (R Z4579 u60 60) u96 96) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u30 Z1537 30),(R Z5609 u96 96),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u43 Z2251 43),Z6486,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z268,Z3412,Z268,Z268⟩,⟨(R u30 Z1112 30),Z4876,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1781,(R Z5757 u96 96),Z1781,Z1781⟩,⟨(R u80 Z2476 80),Z6810,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z391,Z3617,Z391,Z391⟩,⟨Z1284,(R Z5096 u78 78),Z1284,Z1284⟩,⟨Z1984,(R (R Z5870 u60 60) u124 124),Z1984,Z1984⟩,⟨(R (R Z2653 u20 20) u60 60),Z7034,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R Z590 u16 16),Z3831,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1398,(R (R Z5244 u60 60) u124 124),Z1398,Z1398⟩,⟨Z2090,Z6174,Z2090,Z2090⟩,⟨(R Z2862 u64 64),Z7441,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3235 u64 64),Z7809,(R u65 Z127 65)⟩,⟨(R u84 Z1019 84),(R (R Z4698 u60 60) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u23 Z1581 23),(R (R Z5647 u60 60) u124 124),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2312 45),Z6606,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3464,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1151 23),(R Z4910 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1851,(R Z5775 u96 96),Z1851,Z1851⟩,⟨(R u113 Z2510 113),Z6858,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z459,Z3679,Z459,Z459⟩,⟨(R u30 Z1312 30),(R (R Z5138 u78 78) u96 96),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2028,(R Z6014 u118 118),Z2028,Z2028⟩,⟨(R u113 Z2719 113),(R Z7133 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u45 Z631 45),Z3883,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1425,(R (R Z5282 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2155,Z6298,Z2155,Z2155⟩,⟨(R u113 Z2921 113),(R Z7483 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2992,Z7609,(R u65 Z22 65)⟩,⟨(R u80 Z758 80),Z4337,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1505,Z5459,Z1505,Z1505⟩,⟨(R u43 Z2217 43),(R Z6386 u118 118),(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨(R u84 Z181 84),(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1039 84),(R Z4766 u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R Z5702 u60 60) u124 124),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u45 Z2333 45),(R Z6690 u118 118),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z350 u87 87),Z3536,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1171 23),(R (R (R Z5018 u60 60) u96 96) u124 124),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1890,(R (R Z5815 u60 60) u124 124),Z1890,Z1890⟩,⟨(R u49 Z2531 49),Z6944,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z505,Z3759,Z505,Z505⟩,⟨Z1348,(R Z5164 u78 78),Z1348,Z1348⟩,⟨Z2057,Z6080,Z2057,Z2057⟩,⟨(R u23 Z2802 23),(R Z7234 u118 118),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3047 u124 124),(R Z7663 u118 118),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4504 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u30 Z1525 30),(R (R Z5500 u60 60) u124 124),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2236 107),Z6450,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3353,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1097 30),(R Z4859 u96 96),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1756,(R (R Z5729 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6779,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3579,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u84 Z1240 84),(R Z5066 u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1956,(R (R Z5851 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u113 Z2604 113),Z6996,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3800,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1382,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1382,Z1382⟩,⟨Z2078,Z6130,Z2078,Z2078⟩,⟨(R Z2839 u87 87),Z7411,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3153,Z7754,(R u65 Z71 65)⟩,⟨Z927,Z4596,Z927,Z927⟩,⟨(R u30 Z1541 30),(R Z5613 u96 96),(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u107 Z2273 107),(R Z6518 u118 118),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z276,Z3433,Z276,Z276⟩,⟨Z1122,Z4885,Z1122,Z1122⟩,⟨(R u107 Z1815 107),(R Z5761 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2490 49),Z6819,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u80 Z396 80),Z3632,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1292,(R Z5115 u78 78),Z1292,Z1292⟩,⟨(R Z1992 u118 118),Z5960,(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨(R u84 Z2664 84),Z7050,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u80 Z596 80),Z3845,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1403,Z5257,Z1403,Z1403⟩,⟨Z2094,Z6190,Z2094,Z2094⟩,⟨(R u128 Z2871 128),Z7450,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩,⟨⟨⟨Z141,(R u128 Z3239 128),Z7820,Z141⟩,⟨(R u84 Z1023 84),(R (R Z4721 u60 60) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1585,(R (R Z5660 u60 60) u124 124),Z1585,Z1585⟩,⟨(R u109 Z2316 109),Z6620,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u23 Z308 23),Z3489,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1155 23),Z4955,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1859,(R Z5781 u96 96),Z1859,Z1859⟩,⟨(R u113 Z2514 113),Z6867,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z471,Z3686,Z471,Z471⟩,⟨(R u30 Z1318 30),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2035,Z6022,Z2035,Z2035⟩,⟨(R Z2731 u118 118),(R Z7159 u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4040 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5295 u60 60) u124 124),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2178,Z6306,Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R Z7508 u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2996 u124 124),Z7621,(R u65 Z26 65)⟩,⟨(R u80 Z808 80),(R (R Z4360 u60 60) u124 124),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1510,(R (R (R Z5470 u60 60) u96 96) u124 124),Z1510,Z1510⟩,⟨(R u43 Z2223 43),Z6394,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z185,Z3320,Z185,Z185⟩,⟨Z1067,Z4782,Z1067,Z1067⟩,⟨Z1630,(R Z5709 u96 96),Z1630,Z1630⟩,⟨(R u45 Z2337 45),Z6702,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z354,Z3545,Z354,Z354⟩,⟨Z1201,(R (R Z5033 u60 60) u124 124),Z1201,Z1201⟩,⟨(R u109 Z1918 109),(R (R Z5829 u60 60) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2552 113),Z6963,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z509,Z3763,Z509,Z509⟩,⟨(R Z1355 u94 94),(R Z5168 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2061,Z6092,Z2061,Z2061⟩,⟨Z2815,Z7242,Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u45 Z3117 45),Z7673,(R u1 Z43 1)⟩,⟨Z883,(R (R Z4543 u60 60) u124 124),Z883,Z883⟩,⟨(R u30 Z1529 30),Z5587,(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u107 Z2240 107),Z6462,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3378,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1103 30),(R Z4864 u96 96),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1771,Z5741,Z1771,Z1771⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6794,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u80 Z381 80),Z3585,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1254,(R Z5071 u78 78),Z1254,Z1254⟩,⟨Z1964,Z5859,Z1964,Z1964⟩,⟨(R u113 Z2614 113),(R Z7012 u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3814,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1387,(R Z5189 u78 78),Z1387,Z1387⟩,⟨Z2082,Z6145,Z2082,Z2082⟩,⟨Z2844,Z7420,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u30 Z3176 30),(R Z7763 u118 118),(R u1 Z91 1)⟩,⟨(R u84 Z970 84),(R (R Z4639 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1573,(R (R Z5622 u60 60) u124 124),Z1573,Z1573⟩,⟨(R u45 Z2299 45),Z6540,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z286,Z3451,Z286,Z286⟩,⟨(R Z1142 u94 94),(R (R Z4895 u60 60) u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u107 Z1828 107),(R (R (R Z5765 u60 60) u96 96) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2496 49),Z6833,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z406,Z3639,Z406,Z406⟩,⟨Z1302,(R Z5121 u78 78),Z1302,Z1302⟩,⟨Z1996,Z5982,Z1996,Z1996⟩,⟨(R u84 Z2673 84),Z7089,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u80 Z604 80),Z3866,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1409,(R Z5268 u96 96),Z1409,Z1409⟩,⟨Z2099,Z6206,Z2099,Z2099⟩,⟨(R u128 Z2875 128),(R Z7464 u118 118),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u128 Z3246 128),Z7835,(R Z164 u20 20)⟩,⟨(R u84 Z1027 84),(R (R Z4726 u60 60) u124 124),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u23 Z1589 23),(R Z5666 u96 96),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2321 109),Z6642,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u23 Z317 23),Z3496,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1159 23),Z4993,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1867,(R (R (R Z5787 u60 60) u96 96) u124 124),Z1867,Z1867⟩,⟨(R u113 Z2518 113),Z6872,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z477,Z3708,Z477,Z477⟩,⟨Z1322,(R (R Z5149 u78 78) u96 96),Z1322,Z1322⟩,⟨Z2044,Z6046,Z2044,Z2044⟩,⟨Z2751,Z7194,Z2751,Z2751⟩⟩,⟨⟨(R u30 Z677 30),(R Z4162 u78 78),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u84 Z1447 84),(R (R Z5307 u60 60) u124 124),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2197,(R Z6334 u118 118),Z2197,Z2197⟩,⟨Z2952,Z7543,Z2952,Z2952⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z2972 u60 60),Z7570,(R u1 Z8 1)⟩,⟨(R Z747 u16 16),(R (R (R Z4180 u60 60) u78 78) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1468 30),Z5435,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨Z2204,Z6352,Z2204,Z2204⟩⟩,⟨⟨(R u84 Z173 84),(R u128 Z3293 128),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1032 84),(R (R Z4758 u78 78) u96 96),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1611,(R (R Z5677 u60 60) u124 124),Z1611,Z1611⟩,⟨(R u109 Z2326 109),Z6662,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z333,Z3505,Z333,Z333⟩,⟨(R u23 Z1164 23),Z5003,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1882,Z5794,Z1882,Z1882⟩,⟨(R u49 Z2524 49),(R Z6913 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z484,Z3719,Z484,Z484⟩,⟨Z1335,(R (R (R (R Z5154 u60 60) u78 78) u96 96) u124 124),Z1335,Z1335⟩,⟨Z2050,Z6058,Z2050,Z2050⟩,⟨Z2759,Z7205,Z2759,Z2759⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u43 Z3016 43),Z7635,(R u65 Z31 65)⟩,⟨(R (R u80 (R Z826 u78 78) 80) u96 96),(R (R Z4458 u60 60) u124 124),(R (R u80 (R Z826 u78 78) 80) u96 96),(R (R u80 (R Z826 u78 78) 80) u96 96)⟩,⟨(R Z1517 u94 94),Z5481,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2228 107),Z6420,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3326,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1089 u87 87),(R (R Z4810 u60 60) u124 124),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5715 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2358 109),Z6729,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z363,Z3557,Z363,Z363⟩,⟨(R u23 Z1210 23),(R (R Z5054 u60 60) u124 124),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u109 Z1936 109),Z5837,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2575,Z6974,Z2575,Z2575⟩⟩,⟨⟨(R u43 Z522 43),Z3771,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1361,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1361,Z1361⟩,⟨Z2066,Z6114,Z2066,Z2066⟩,⟨Z2827,Z7267,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u109 Z3139 109),Z7695,(R u65 Z64 65)⟩,⟨Z908,(R Z4574 u96 96),Z908,Z908⟩,⟨(R u30 Z1534 30),(R (R Z5605 u60 60) u124 124),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u43 Z2246 43),(R Z6478 u118 118),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z262,Z3395,Z262,Z262⟩,⟨(R u30 Z1109 30),Z4869,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1778,(R Z5753 u96 96),Z1778,Z1778⟩,⟨(R (R Z2459 u16 16) u64 64),Z6803,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u80 Z387 80),Z3613,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1279,(R (R Z5092 u78 78) u96 96),Z1279,Z1279⟩,⟨Z1973,(R (R Z5866 u60 60) u124 124),Z1973,Z1973⟩,⟨(R (R Z2650 u20 20) u60 60),Z7025,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z586 u16 16),Z3826,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1392,Z5214,Z1392,Z1392⟩,⟨Z2087,Z6158,Z2087,Z2087⟩,⟨Z2853,Z7436,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3211,(R Z7804 u118 118),(R u65 Z118 65)⟩,⟨(R u84 Z1016 84),(R (R Z4682 u60 60) u124 124),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1578,(R (R Z5640 u60 60) u124 124),Z1578,Z1578⟩,⟨(R u45 Z2309 45),Z6560,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z296,Z3460,Z296,Z296⟩,⟨(R (R Z1147 u94 94) u118 118),(R Z4906 u78 78),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1841,(R (R (R Z5771 u60 60) u96 96) u124 124),Z1841,Z1841⟩,⟨(R u113 Z2507 113),(R Z6844 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3672,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1308 30),(R Z5129 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2022,Z6006,Z2022,Z2022⟩,⟨(R u49 Z2693 49),Z7112,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u45 Z622 45),Z3880,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1414,(R (R (R Z5274 u60 60) u96 96) u124 124),Z1414,Z1414⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6222,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2889 u118 118),(R Z7475 u118 118),(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2989,(R Z7593 u118 118),(R u65 Z19 65)⟩,⟨(R u80 Z753 80),(R (R Z4243 u60 60) u124 124),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u30 Z1475 30),Z5446,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u43 Z2213 43),Z6374,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z178,(R u128 (R (R Z3312 u96 96) u124 124) 128),Z178,Z178⟩,⟨(R u84 Z1036 84),(R Z4763 u78 78),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R (R Z1620 u87 87) u96 96),(R (R Z5690 u60 60) u124 124),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u45 Z2330 45),(R Z6676 u118 118),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z347 u87 87),Z3522,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1168 23),(R Z5014 u96 96),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1887,(R (R Z5811 u60 60) u124 124),Z1887,Z1887⟩,⟨(R u49 Z2528 49),Z6936,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z499,Z3737,Z499,Z499⟩,⟨Z1342,(R Z5161 u78 78),Z1342,Z1342⟩,⟨Z2054,Z6074,Z2054,Z2054⟩,⟨Z2795,Z7227,Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u107 Z3042 107),(R Z7648 u118 118),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4501 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u30 Z1522 30),Z5489,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2233 107),(R Z6434 u118 118),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3341,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1094 u87 87),(R (R Z4846 u60 60) u124 124),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1742,Z5723,Z1742,Z1742⟩,⟨(R Z2381 u78 78),Z6745,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z372,Z3572,Z372,Z372⟩,⟨Z1221,(R (R Z5063 u78 78) u96 96),Z1221,Z1221⟩,⟨Z1950,(R (R Z5844 u60 60) u124 124),Z1950,Z1950⟩,⟨(R u49 Z2591 49),Z6979,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3794,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1369,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1369,Z1369⟩,⟨Z2075,Z6124,Z2075,Z2075⟩,⟨(R Z2836 u87 87),Z7281,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u109 Z3147 109),(R Z7727 u118 118),(R u65 Z68 65)⟩,⟨(R u84 Z923 84),(R (R (R Z4580 u60 60) u96 96) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u30 Z1538 30),(R Z5610 u96 96),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u107 Z2269 107),Z6502,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z270,Z3413,Z270,Z270⟩,⟨(R u30 Z1113 30),Z4879,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1782,(R (R (R Z5758 u60 60) u96 96) u124 124),Z1782,Z1782⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6812,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z392,Z3618,Z392,Z392⟩,⟨Z1286,(R Z5097 u78 78),Z1286,Z1286⟩,⟨Z1987,(R (R Z5872 u60 60) u124 124),Z1987,Z1987⟩,⟨(R (R Z2654 u20 20) u60 60),Z7041,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R Z591 u16 16),Z3832,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1399,Z5247,Z1399,Z1399⟩,⟨Z2091,Z6178,Z2091,Z2091⟩,⟨(R Z2864 u64 64),Z7442,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3236 u64 64),Z7810,(R u65 Z128 65)⟩,⟨(R u84 Z1020 84),(R (R Z4700 u60 60) u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1582,(R (R Z5650 u60 60) u124 124),Z1582,Z1582⟩,⟨(R u109 Z2313 109),(R Z6614 u118 118),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z300,Z3465,Z300,Z300⟩,⟨(R u23 Z1152 23),(R (R Z4911 u78 78) u96 96),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1853,(R (R (R Z5776 u60 60) u96 96) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2511 113),Z6860,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z460,Z3680,Z460,Z460⟩,⟨(R u30 Z1313 30),(R Z5140 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2029,(R Z6016 u118 118),Z2029,Z2029⟩,⟨(R u113 Z2720 113),Z7146,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u45 Z634 45),Z3884,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1434 u20 20),Z5283,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2175,Z6300,Z2175,Z2175⟩,⟨(R u113 Z2924 113),(R Z7484 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2993 u124 124),Z7616,(R u65 Z23 65)⟩,⟨Z764,Z4338,Z764,Z764⟩,⟨Z1506,(R (R Z5461 u60 60) u124 124),Z1506,Z1506⟩,⟨(R u43 Z2218 43),(R Z6388 u118 118),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z182,Z3317,Z182,Z182⟩,⟨(R u84 Z1040 84),(R Z4767 u78 78),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1624 u87 87),(R (R Z5705 u60 60) u124 124),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 Z2334 45),(R Z6692 u118 118),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z351 u87 87),Z3540,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1172 23),(R Z5019 u96 96),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u45 Z1892 45),Z5819,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2532 49),Z6947,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3760,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1349,(R Z5165 u78 78),Z1349,Z1349⟩,⟨Z2058,Z6084,Z2058,Z2058⟩,⟨(R u23 Z2805 23),Z7236,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3105,Z7664,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4514 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u30 Z1526 30),(R (R Z5503 u60 60) u124 124),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u107 Z2237 107),Z6452,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3357,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1098,(R Z4860 u96 96),Z1098,Z1098⟩,⟨Z1768,Z5730,Z1768,Z1768⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6782,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3581,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1243,(R Z5067 u78 78),Z1243,Z1243⟩,⟨Z1959,(R (R Z5854 u60 60) u124 124),Z1959,Z1959⟩,⟨(R u113 Z2605 113),(R Z6997 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3810,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1383,(R Z5185 u78 78),Z1383,Z1383⟩,⟨Z2079,Z6132,Z2079,Z2079⟩,⟨Z2840,Z7415,Z2840,Z2840⟩⟩⟩,⟨⟨⟨Z87,Z3158,Z7756,Z87⟩,⟨Z934,(R (R Z4612 u60 60) u124 124),Z934,Z934⟩,⟨(R u30 Z1544 30),(R (R (R Z5614 u60 60) u96 96) u124 124),(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨(R u107 Z2275 107),Z6522,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z277,Z3434,Z277,Z277⟩,⟨Z1124,(R (R Z4886 u60 60) u124 124),Z1124,Z1124⟩,⟨(R u107 Z1818 107),(R Z5762 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2491 49),Z6821,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u80 Z397 80),Z3633,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1293,(R Z5116 u78 78),Z1293,Z1293⟩,⟨(R Z1993 u118 118),Z5962,(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨Z2666,Z7051,Z2666,Z2666⟩⟩,⟨⟨(R u80 Z597 80),Z3847,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1404,(R Z5258 u96 96),Z1404,Z1404⟩,⟨Z2095,Z6194,Z2095,Z2095⟩,⟨Z2872,Z7451,Z2872,Z2872⟩⟩⟩,⟨⟨⟨Z156,(R u128 Z3241 128),Z7830,Z156⟩,⟨(R u84 Z1024 84),(R (R Z4722 u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u23 Z1586 23),Z5661,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2317 109),Z6630,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z309,Z3491,Z309,Z309⟩,⟨(R u23 Z1156 23),(R (R Z4963 u60 60) u124 124),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1862,(R (R (R Z5783 u60 60) u96 96) u124 124),Z1862,Z1862⟩,⟨(R u113 Z2515 113),Z6869,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z472,Z3688,Z472,Z472⟩,⟨(R u30 Z1319 30),(R Z5146 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2038,Z6032,Z2038,Z2038⟩,⟨Z2736,Z7160,Z2736,Z2736⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4110 u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5300 u60 60) u124 124),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2180,Z6310,Z2180,Z2180⟩,⟨(R u113 Z2937 113),Z7525,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2997,(R Z7627 u118 118),(R u65 Z27 65)⟩,⟨(R u80 Z810 80),Z4422,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1513 u94 94),(R Z5472 u96 96),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2224 43),Z6402,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u84 Z186 84),Z3322,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1076,(R Z4803 u96 96),Z1076,Z1076⟩,⟨(R u30 Z1636 30),(R Z5710 u96 96),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 Z2338 45),Z6713,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z356,Z3546,Z356,Z356⟩,⟨(R u23 Z1203 23),(R (R Z5039 u60 60) u124 124),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u109 Z1924 109),(R (R Z5832 u60 60) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2556 113),Z6965,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3764,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1356 u94 94),(R (R (R Z5169 u60 60) u78 78) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2062,Z6094,Z2062,Z2062⟩,⟨Z2816,Z7246,Z2816,Z2816⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u45 Z3119 45),(R Z7674 u118 118),(R u1 Z44 1)⟩,⟨(R Z904 u20 20),(R (R Z4544 u60 60) u124 124),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u30 Z1530 30),(R Z5588 u96 96),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u107 Z2241 107),Z6464,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z244,Z3380,Z244,Z244⟩,⟨(R u30 Z1104 30),(R (R (R Z4865 u60 60) u96 96) u124 124),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1772,(R (R Z5744 u60 60) u124 124),Z1772,Z1772⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6795,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z382,Z3598,Z382,Z382⟩,⟨Z1255,(R Z5072 u78 78),Z1255,Z1255⟩,⟨Z1965,(R (R Z5860 u60 60) u124 124),Z1965,Z1965⟩,⟨(R u113 Z2616 113),Z7016,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3816,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1388,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1388,Z1388⟩,⟨Z2083,Z6148,Z2083,Z2083⟩,⟨Z2846,Z7426,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3179 u64 64),(R Z7764 u118 118),(R u1 Z100 1)⟩,⟨(R u84 Z971 84),(R (R Z4640 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u23 Z1574 23),Z5623,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2300 45),Z6542,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z289,Z3452,Z289,Z289⟩,⟨(R (R Z1143 u94 94) u118 118),(R (R Z4898 u60 60) u124 124),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨(R u107 Z1830 107),(R Z5766 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2499 49),(R Z6835 u118 118),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3641,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1304,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1304,Z1304⟩,⟨Z2017,Z5984,Z2017,Z2017⟩,⟨(R Z2675 u124 124),Z7092,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u80 Z608 80),Z3868,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1410,(R Z5269 u96 96),Z1410,Z1410⟩,⟨Z2100,Z6210,Z2100,Z2100⟩,⟨Z2876,Z7465,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3252,(R Z7837 u118 118),(R Z165 u20 20)⟩,⟨(R u84 Z1028 84),(R (R Z4728 u60 60) u124 124),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u23 Z1590 23),(R Z5667 u96 96),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2322 109),Z6646,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u23 Z320 23),Z3498,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1160 23),Z4994,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1875,(R Z5788 u96 96),Z1875,Z1875⟩,⟨(R u113 Z2519 113),Z6889,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z478,Z3710,Z478,Z478⟩,⟨(R u30 Z1324 30),(R (R Z5150 u78 78) u96 96),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2046,Z6048,Z2046,Z2046⟩,⟨Z2755,Z7196,Z2755,Z2755⟩⟩,⟨⟨(R u30 Z688 30),(R Z4174 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u84 Z1453 84),Z5308,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2200,(R Z6336 u118 118),Z2200,Z2200⟩,⟨Z2963,Z7544,Z2963,Z2963⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39320 ok39320)
