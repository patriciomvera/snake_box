import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s35674 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 747687701855387684) (lf 57349)) (node (lf 125906229469349) (lf 8264898033328603856920) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 11543347244) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 846770197561163784) (lf 15638257863) (lf 15638257863))) (node (node (lf 11342520453) (lf 3490145) (lf 846773498377797674) (lf 11342520453)) (node (lf 59926403964965) (lf 954849988058529820) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 15033172044) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598572) (lf 8560054939110678544396) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11879587981) (lf 105564055535644) (lf 8781695112063214223410) (lf 11879587981)) (node (lf 11879686313) (lf 1135020364117164060) (lf 11879686313) (lf 11879686313)) (node (lf 1630359) (lf 8855446078252865290324) (lf 1630359) (lf 1630359)) (node (lf 139104664576181) (lf 846766899831537684) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88520954929301) (lf 15033983072) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362543129) (lf 1134993975838081054) (lf 4362543129) (lf 4362543129)) (node (lf 2089183) (lf 1062965522482430002) (lf 2089183) (lf 2089183)) (node (lf 115457101795695841518534718) (lf 103365234393126) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335443) (lf 3408193) (lf 8707655926492527198244) (lf 1335443)) (node (lf 22542605918217) (lf 9297969744653746339864) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 109963242962996) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 7674728314962298044424) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624254603) (lf 3162479) (lf 1044938479052324906) (lf 13624254603)) (node (lf 103915728511117) (lf 11543085084) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101206735) (lf 138554572243056) (lf 15101206735) (lf 15101206735)) (node (lf 17114718439) (lf 936825693676175372) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403094675) (lf 878296495940796446) (lf 1062977062656868408) (lf 10403094675)) (node (lf 12953460905) (lf 7822176178857304195102) (lf 12953460905) (lf 12953460905)) (node (lf 15101272217) (lf 1004392886252634124) (lf 15101272217) (lf 15101272217)) (node (lf 974951) (lf 8707655917696434176020) (lf 974951) (lf 974951))) (node (node (lf 2080595979) (lf 1144019869408149568) (lf 2080595979) (lf 2080595979)) (node (lf 1564735) (lf 98967321215016) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 1728700) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 801737501433020464) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3539273) (lf 936852087592583204) (lf 13221568645)) (node (lf 57727649128457) (lf 8855301930079440338968) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302231115) (lf 8855337974269622157364) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 747685508469276684) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988683) (lf 3416479) (lf 103365904629808) (lf 11610988683)) (node (lf 11879637135) (lf 13422362652) (lf 11879637135) (lf 11879637135)) (node (lf 102762089264516544363790356) (lf 8265069192104676802624) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488242360368) (lf 134149814779916) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117108257235091) (lf 1135014319085289502) (lf 1071971073140834384) (lf 117108257235091)) (node (lf 64324987412501) (lf 7822230222052832739358) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810635) (lf 116009483894820) (lf 1810635) (lf 1810635)) (node (lf 8523833459) (lf 936852086518841364) (lf 8523833459) (lf 8523833459))) (node (node (lf 105014166282395) (lf 1080987066810892384) (lf 105014166282395) (lf 105014166282395)) (node (lf 1441187619047669808) (lf 864783492532666408) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925283) (lf 6493884492663606050824) (lf 1925283) (lf 1925283)) (node (lf 3391763) (lf 1098976176351641650) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13356032135) (lf 3539285) (lf 8707628905994274553894) (lf 13356032135)) (node (lf 1044931881915941000) (lf 9298113859841822457880) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100344827939109294114947084) (lf 9372026952319524274228) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 846766899294666764) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480967) (lf 10201096216) (lf 8707746005082144538672) (lf 10671480967)) (node (lf 1071961176731369638) (lf 109956263641116) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 974919) (lf 1135017065582264392) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 104463134605326) (lf 7852679219) (lf 7852679219))) (node (node (lf 253975) (lf 13087703092) (lf 114362363281476) (lf 253975)) (node (lf 1098981675319574676) (lf 7600923336363444011038) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510321693) (lf 14966620196) (lf 6510321693) (lf 6510321693)) (node (lf 139105067180221) (lf 765702107344224292) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15101075617) (lf 6198817661073102192664) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 9298086847040151207976) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1062937482117349384) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 1540256) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 6494019616045590200356) (lf 1106053)) (node (lf 8412526040113757855906) (lf 6641602569237720039448) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5302181895) (lf 131952938975276) (lf 5302181895) (lf 5302181895)) (node (lf 15503777959) (lf 8560081958509419560968) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490135177) (lf 3309923) (lf 9002803834970951778346) (lf 13490135177)) (node (lf 59926672416781) (lf 1144001175226662940) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412361) (lf 116562057658446) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 6567833600744187363340) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14027071625) (lf 10939367452) (lf 134152364916786) (lf 14027071625)) (node (lf 12953460905) (lf 1144030862041055260) (lf 12953460905) (lf 12953460905)) (node (lf 6510288981) (lf 9372081013107238862932) (lf 6510288981) (lf 6510288981)) (node (lf 16443547861) (lf 90169885884436) (lf 16443547861) (lf 16443547861))) (node (node (lf 119307280490633) (lf 16107724912) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339638497305) (lf 8855364983772758523934) (lf 31339638497305) (lf 31339638497305)) (node (lf 12986944728738600517712) (lf 122608297689144) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555359906676926) (lf 1098969579281874982) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 872488965) (lf 3547567) (lf 7010564478907416199204) (lf 872488965)) (node (lf 57727649128487) (lf 10201169944) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485861384) (lf 131953475846196) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388489) (lf 130851011411976) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476885643) (lf 3457393) (lf 8707718980185845383210) (lf 11476885643)) (node (lf 130303739076749) (lf 954857684640038940) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948553) (lf 7600959383852160712768) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 882808890453426188) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944596496403) (lf 10603749406) (lf 15838576696) (lf 15944596496403)) (node (lf 11289920812058490978322) (lf 94568603549726) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 761939) (lf 122608164110348) (lf 761939) (lf 761939)) (node (lf 17114783987) (lf 801722101290909716) (lf 17114783987) (lf 17114783987))) (node (node (lf 15944730714125) (lf 1144024267454660680) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341855) (lf 8264952085320225423400) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 14966833214) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 936845490254381104) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 12617809956) (lf 11074183301)) (node (lf 128104447402149) (lf 8265042148516679974936) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893197963) (lf 954862082686812212) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 87970325921804) (lf 16846282987) (lf 16846282987))) (node (node (lf 1215988393071165446) (lf 3359103) (lf 1098975073886732336) (lf 1215988393071165446)) (node (lf 16040468623) (lf 15033171996) (lf 16040468623) (lf 16040468623)) (node (lf 134704470204565) (lf 8265096213702441074752) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107185) (lf 792721504877281294) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136316053) (lf 864783498371137576) (lf 1071984267280367720) (lf 117110136316053)) (node (lf 64324987297813) (lf 9371756724247253647390) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056415) (lf 122608298491966) (lf 2056415) (lf 2056415)) (node (lf 16980599019) (lf 8707718968091217477652) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627843104910) (lf 1144052856904466556) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557105825) (lf 8855301938875533361192) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315726437) (lf 720654014831771656) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 114359947362360) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926082057) (lf 3473751) (lf 96768163708966) (lf 40134926082057)) (node (lf 10994736873683535806474) (lf 9371954879332323426328) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 61028331806735) (lf 113262583201856) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016382146554406048989228) (lf 9002749775282748817420) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10805698701) (lf 927831143637172248) (lf 129754184122416) (lf 10805698701)) (node (lf 1071961176328683662) (lf 1080973869248479260) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1777875) (lf 8855392028460266979400) (lf 1777875) (lf 1777875)) (node (lf 2007157) (lf 792721505279934484) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 12885450816) (lf 130855843250256) (lf 10268893319)) (node (lf 3825623079) (lf 9298023791147809767454) (lf 3825623079) (lf 3825623079)) (node (lf 8389369933) (lf 14966669354) (lf 8389369933) (lf 8389369933)) (node (lf 139104127525053) (lf 103365100175396) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 352291) (lf 7084261376612771282968) (lf 352291) (lf 352291)) (node (lf 46734412128261) (lf 9298167911833444024360) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 6493992579054663139336) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 1062957274937262148) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3195187) (lf 7010528450110397169700) (lf 1597573)) (node (lf 1368103) (lf 9371720692151699734552) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 8855337969871575646252) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960349040712) (lf 1044909887320424456) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1006739467) (lf 3260777) (lf 9002812842170206535722) (lf 1006739467)) (node (lf 103915460059301) (lf 900812289282998300) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843418185) (lf 139651802185806) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 8560081960708442816524) (lf 16175194347) (lf 16175194347))) (node (node (lf 936836692953890952) (lf 116561319460892) (lf 129754989428792) (lf 936836692953890952)) (node (lf 16174817457) (lf 1144046255204073500) (lf 16174817457) (lf 16174817457)) (node (lf 6510288921) (lf 9372081028500401651824) (lf 6510288921) (lf 6510288921)) (node (lf 139104664461493) (lf 6567806583544469602324) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 972861642219094152) (lf 17047249022) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 139101174472885) (lf 9298113863140357341214) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709890896033) (lf 129757338239032) (lf 123709890896033) (lf 123709890896033)) (node (lf 3187075) (lf 93469226237994) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 103365099323428) (lf 1409392645)) (node (lf 31339370061861) (lf 131951596797976) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595131529) (lf 7600923348458071916596) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 6272559594774731063308) (lf 16175145161) (lf 16175145161))) (node (node (lf 42333143932939) (lf 3277173) (lf 9003074050948594499626) (lf 42333143932939)) (node (lf 8707709976289488486540) (lf 864790088797028380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 679955) (lf 9298059838636526469184) (lf 679955) (lf 679955)) (node (lf 62129856913457) (lf 1071960074803331084) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004497941) (lf 900809546275553310) (lf 1098982775300456510) (lf 29139004497941)) (node (lf 1089970077883973778) (lf 7822194193255813709854) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 680011) (lf 1004407180038225934) (lf 680011) (lf 680011)) (node (lf 16510779624) (lf 97866467393556) (lf 16510779624) (lf 16510779624))) (node (node (lf 1279072873654468620) (lf 138551552344140) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 17114325151) (lf 105564391079976) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 15571083368) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 1098975076840013872) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 114360215797796) (lf 2617319431)) (node (lf 97318121808009) (lf 1008889885857775640) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551710733) (lf 7822347327737772490804) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 1044923083876270092) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171595) (lf 3473791) (lf 1044938479454978096) (lf 1171595)) (node (lf 12819193999) (lf 900825483422728220) (lf 12819193999) (lf 12819193999)) (node (lf 9002984002601856041108) (lf 8855446067257749012544) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057660081) (lf 90169483231246) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 954862087250813074) (lf 1008913530189774888) (lf 15973449838) (lf 954862087250813074)) (node (lf 134702322573477) (lf 113260301500446) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056395) (lf 950356289404665892) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347548) (lf 8707908119275567382548) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 106113677910169) (lf 864774695634042904) (lf 106113677910169) (lf 106113677910169)) (node (lf 869299194305052832) (lf 7600959370658021179432) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7852630117) (lf 747685508200841224) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 1310776) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79791760605869319544422404) (lf 3391835) (lf 882808892198256678) (lf 79791760605869319544422404)) (node (lf 15772000427) (lf 756691601501437980) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929432590) (lf 138551351017536) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091621) (lf 8560036924712169029644) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11879440521) (lf 89620801110044) (lf 855781789896474674) (lf 11879440521)) (node (lf 62126769446957) (lf 116553870311452) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777815) (lf 1080977167783411788) (lf 1777815) (lf 1777815)) (node (lf 13724936101522781798452) (lf 1044923084413141012) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1253401) (lf 1597516) (lf 130857722298476) (lf 1253401)) (node (lf 11437512784544570687526) (lf 8265042151815214858270) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 16980386013) (lf 116011094638640) (lf 16980386013) (lf 16980386013)) (node (lf 1139548160517701820) (lf 1062939682751217700) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1400995) (lf 8855148807692109463576) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 7379508371979579588652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 8560027915313891016712) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 1062977066146562152) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 6567833613938326896676) (lf 1597575)) (node (lf 1035920284480454790) (lf 810731500911099928) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 40136939708425) (lf 8855392013067104190508) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960348811304) (lf 936852085713534984) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 5033287691) (lf 3195245) (lf 11408965674) (lf 5033287691)) (node (lf 130303739125901) (lf 1008898681950502940) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396716465226540220488) (lf 139652204838996) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 17114734831) (lf 8707664920497642422284) (lf 17114734831) (lf 17114734831))) (node (node (lf 936845490254872712) (lf 138549404860444) (lf 1062957271447273528) (lf 936845490254872712)) (node (lf 132503030833321) (lf 7084306415907579953182) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777877) (lf 1004407179635572744) (lf 1777877) (lf 1777877)) (node (lf 2023543) (lf 792714902036152340) (lf 2023543) (lf 2023543))) (node (node (lf 2080612379) (lf 954870336271843392) (lf 2080612379) (lf 2080612379)) (node (lf 138551351550132) (lf 9298239963929923944478) (lf 138551351550132) (lf 138551351550132)) (node (lf 1013431976714764448) (lf 127557510332520) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293443) (lf 1044928582776586282) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3375433) (lf 1098968476816965668) (lf 4630814725)) (node (lf 57728185999397) (lf 864774696439644184) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560226109437932765320) (lf 9298023803242437673012) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8855486620552901755048) (lf 8707529812508821061644) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887797112474035109892) (lf 3187075) (lf 8707664940288851722288) (lf 9887797112474035109892)) (node (lf 12819243179) (lf 1008905279020367900) (lf 12819243179) (lf 12819243179)) (node (lf 1728659) (lf 1080969471202000960) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 104463000387596) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46731190509573) (lf 1008913529518686238) (lf 1062957276816310340) (lf 46731190509573)) (node (lf 31339638579221) (lf 7084360459103108497438) (lf 31339638579221) (lf 31339638579221)) (node (lf 614427) (lf 116008409301012) (lf 614427) (lf 614427)) (node (lf 16376463576) (lf 1098959680723943444) (lf 16376463576) (lf 16376463576))) (node (node (lf 34636696870927) (lf 1008922877850550356) (lf 34636696870927) (lf 34636696870927)) (node (lf 1441187619047669808) (lf 131952670539816) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892547) (lf 16376389748) (lf 1892547) (lf 1892547)) (node (lf 3211535) (lf 855781796473192498) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 130852890460196) (lf 9597689991)) (node (lf 1044931881915957412) (lf 8265069170114444247064) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 59928551661581) (lf 9371900851529957670964) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930661) (lf 6272631652368769122316) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1302671) (lf 878288798956634136) (lf 8707718983484380266544) (lf 1302671)) (node (lf 16040583335) (lf 1008911876090232860) (lf 16040583335) (lf 16040583335)) (node (lf 974937) (lf 9372026958916594040896) (lf 974937) (lf 974937)) (node (lf 1085498367919390896) (lf 882808890587643918) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1237015) (lf 13087637548) (lf 127556100358206) (lf 1237015)) (node (lf 134702859460757) (lf 138549069316126) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810525) (lf 950363985986175012) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347548) (lf 129752305074196) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 123708011454623) (lf 954846689523630104) (lf 123708011454623) (lf 123708011454623)) (node (lf 581699) (lf 9298059825442386935848) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 87970057486344) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 127555966599272) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11342520455) (lf 3375457) (lf 129753513033766) (lf 11342520455)) (node (lf 26941055131685) (lf 864777994168942620) (lf 26941055131685) (lf 26941055131685)) (node (lf 8191291231262545068174) (lf 123158724870216) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399416036) (lf 765688906225369100) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14027202703) (lf 286748) (lf 12617924658) (lf 14027202703)) (node (lf 1369155862660481064) (lf 139646433067036) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1827015) (lf 1144052852273938508) (lf 1827015) (lf 1827015)) (node (lf 16980549875) (lf 6272631656766815633428) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330573011789929414664) (lf 14228676692) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543157) (lf 927828389892030494) (lf 4362543157) (lf 4362543157)) (node (lf 1040479) (lf 116011094655026) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902529118) (lf 765703206855852070) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274378863047984037892) (lf 92369177608216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 954873085387358340) (lf 9297969755648862617644) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986798631) (lf 846767998537875464) (lf 7986798631) (lf 7986798631)) (node (lf 3227943) (lf 1071986464424575084) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 846768000416923684) (lf 90117)) (node (lf 99517413499013) (lf 8855193843688383250456) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302198343) (lf 113261241024556) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 8707628889501600137224) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490004101) (lf 3514795) (lf 7231916403891613597738) (lf 13490004101)) (node (lf 59926403964941) (lf 1008893184392282140) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523156041) (lf 16107044940) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135039063399366828) (lf 8707628891700623392780) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 14027071629) (lf 107215269134364) (lf 8781713126461723738162) (lf 14027071629)) (node (lf 12953460909) (lf 1144027563506122780) (lf 12953460909) (lf 12953460909)) (node (lf 2023575) (lf 9298167936022699835476) (lf 2023575) (lf 2023575)) (node (lf 16980549861) (lf 7010501419716539875348) (lf 16980549861) (lf 16980549861))) (node (node (lf 84122774184073) (lf 16107044899) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825541145) (lf 1144001175227039774) (lf 3825541145) (lf 3825541145)) (node (lf 1826975) (lf 1062972119552196658) (lf 1826975) (lf 1826975)) (node (lf 140204578824383) (lf 936839992696242214) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1597587) (lf 3440961) (lf 9002803831672416895012) (lf 1597587)) (node (lf 57727112241189) (lf 9371756720948718764056) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 12080218164) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257865) (lf 107761266884616) (lf 15638257865) (lf 15638257865))) (node (node (lf 10403045515) (lf 3285391) (lf 1062952877561839658) (lf 10403045515)) (node (lf 130304007577741) (lf 900814488306286620) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948559) (lf 139654083887216) (lf 16174948559) (lf 16174948559)) (node (lf 17114718415) (lf 1062926485121597452) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 810737553727979550) (lf 1071984262045827128) (lf 12013707411)) (node (lf 132504104607913) (lf 8855193846986918133790) (lf 132504104607913) (lf 132504104607913)) (node (lf 1777865) (lf 950357387305697292) (lf 1777865) (lf 1777865)) (node (lf 2023667) (lf 8781442893991406600212) (lf 2023667) (lf 2023667))) (node (node (lf 10671579283) (lf 1144021520621748288) (lf 10671579283) (lf 10671579283)) (node (lf 4362592287) (lf 7084360464600666636328) (lf 4362592287) (lf 4362592287)) (node (lf 876647) (lf 1540191) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 96767761121328) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3375437) (lf 1044938478649671716) (lf 10000375941)) (node (lf 57728185999369) (lf 9298023787849274884120) (lf 57728185999369) (lf 57728185999369)) (node (lf 7181295691) (lf 9298059832039456702516) (lf 7181295691) (lf 7181295691)) (node (lf 16846266603) (lf 765699906978791436) (lf 16846266603) (lf 16846266603))) (node (node (lf 11610988677) (lf 3441021) (lf 1044931877552980016) (lf 11610988677)) (node (lf 16040468647) (lf 622620) (lf 16040468647) (lf 16040468647)) (node (lf 102762974726248130400632852) (lf 8855365002464456196160) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312604388730732592) (lf 738678309348737038) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117110136283283) (lf 1144003926154002462) (lf 1098992670905106512) (lf 117110136283283)) (node (lf 31339638464533) (lf 8264952079822667284510) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056413) (lf 122606553661476) (lf 2056413) (lf 2056413)) (node (lf 8523833451) (lf 1044938477575929876) (lf 8523833451) (lf 8523833451))) (node (node (lf 105014166282391) (lf 1080987068958376032) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926222979120) (lf 7600923341861002149928) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990851) (lf 846753704886501384) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 11946688562) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 792724797640802342) (lf 7305658333200028598407)) (node (lf 1400875) (lf 9371900836136794882072) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 9372080995515052818484) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792429645) (lf 7010501415318493364236) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13892706439) (lf 13087473688) (lf 114361021104176) (lf 13892706439)) (node (lf 1071953479747289230) (lf 927851479636181020) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 581655) (lf 1144024264971223112) (lf 581655) (lf 581655)) (node (lf 16443662515) (lf 738678309751390228) (lf 16443662515) (lf 16443662515))) (node (node (lf 188423) (lf 1008913530995081268) (lf 129755526299716) (lf 188423)) (node (lf 1098977826827436180) (lf 7822284265248361283614) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241820749) (lf 116011094556710) (lf 6241820749) (lf 6241820749)) (node (lf 139104664527069) (lf 792723705108496420) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1008911880453079192) (lf 6346391613663047041048) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 46734412161093) (lf 8265096200508301541416) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 1098966279136378888) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 1098982773421408318) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 6567806592340562624548) (lf 1138821)) (node (lf 8412490009117514285188) (lf 94568200896536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 138550008840236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 96766150443016) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13490266249) (lf 3178857) (lf 96768432144426) (lf 13490266249)) (node (lf 59926403915789) (lf 810740295393411100) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843434569) (lf 123159127523406) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438324303) (lf 792710503989641228) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14027202697) (lf 5100822556) (lf 104466221613112) (lf 14027202697)) (node (lf 1450153) (lf 1080987063388209180) (lf 1450153) (lf 1450153)) (node (lf 5973385289) (lf 9298240000213807661152) (lf 5973385289) (lf 5973385289)) (node (lf 16443547829) (lf 747678905762365460) (lf 16443547829) (lf 16443547829))) (node (node (lf 720660063086346376) (lf 16912769148) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35737953443865) (lf 9298086841542593069086) (lf 35737953443865) (lf 35737953443865)) (node (lf 1585320401457348696) (lf 116011630624824) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1148553160883421374) (lf 11141382182) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 8707664933691781955620) (lf 1409359877)) (node (lf 31338833174537) (lf 113259898847256) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147973) (lf 138550545711156) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388457) (lf 846754804666581004) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624500363) (lf 3482023) (lf 104465013653546) (lf 13624500363)) (node (lf 6936768500368374268044) (lf 1080958476085461020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16175079633) (lf 7822320312737077985344) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946257) (lf 936852085981970444) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46730922074131) (lf 13087522846) (lf 16375513144) (lf 46730922074131)) (node (lf 98968060313746) (lf 7379472335485979164702) (lf 98968060313746) (lf 98968060313746)) (node (lf 761931) (lf 1098994316951322636) (lf 761931) (lf 761931)) (node (lf 17114783975) (lf 7010564470111323176980) (lf 17114783975) (lf 17114783975))) (node (node (lf 1279038238836817932) (lf 123158389325900) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575583) (lf 8855247895680004816936) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 1099000917779185732) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 1044931881311469616) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 8707718976887310499876) (lf 13221666949)) (node (lf 97318121824393) (lf 8855337958876459368472) (lf 97318121824393) (lf 97318121824393)) (node (lf 1053955576127045770) (lf 1080962874132234292) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 103364831576076) (lf 16040943819) (lf 16040943819))) (node (node (lf 1216014781350232070) (lf 3383707) (lf 11811618864) (lf 1216014781350232070)) (node (lf 12819194023) (lf 16107044892) (lf 12819194023) (lf 12819194023)) (node (lf 9003002018649834406084) (lf 8855392024062220468288) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 103364831592462) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117110136283269) (lf 878307491728326696) (lf 15570796648) (lf 117110136283269)) (node (lf 103915996995749) (lf 105563719991326) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728715) (lf 116012436684880) (lf 1728715) (lf 1728715)) (node (lf 17114816755) (lf 9002866873271107174420) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191210140627843072142) (lf 711652306021744664) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 869299194305052832) (lf 9298023796645367906344) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7852597349) (lf 720657313366704136) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 127554087092280) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740061028098481635332) (lf 3490135) (lf 801731996895559718) (lf 9740061028098481635332)) (node (lf 10994736873683535806474) (lf 9298239960631389061144) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644900102929465414) (lf 116561118134336) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091627) (lf 90169349013516) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11879440525) (lf 1008895936929988632) (lf 130853695766576) (lf 11879440525)) (node (lf 1450033) (lf 1135017065582231580) (lf 1450033) (lf 1450033)) (node (lf 1827033) (lf 9298113886230101524552) (lf 1827033) (lf 1827033)) (node (lf 68727329415221) (lf 801728704534691860) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10671546515) (lf 13087801408) (lf 134154378182736) (lf 10671546515)) (node (lf 4228325415) (lf 9371810767442782191646) (lf 4228325415) (lf 4228325415)) (node (lf 6241755165) (lf 1004400585250062384) (lf 6241755165) (lf 6241755165)) (node (lf 1139548161054703836) (lf 855774099891798052) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 417827) (lf 7379409281792660979736) (lf 417827) (lf 417827)) (node (lf 97926090784102505085681668) (lf 9371954888128416448552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 738665109437841416) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 13154648132) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 8707628904894762926116) (lf 1138823)) (node (lf 10847144904496058220550) (lf 98966247473176) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893165191) (lf 9298059827641410191404) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960349040680) (lf 9127264264) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 2885787659) (lf 3309929) (lf 97867943788586) (lf 2885787659)) (node (lf 95119232770189) (lf 92364077334556) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 123159530176596) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 8707655913298387664908) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 936845489046913160) (lf 123156241842204) (lf 1540152) (lf 936845489046913160)) (node (lf 1974449) (lf 1144052852273938460) (lf 1974449) (lf 1974449)) (node (lf 5973286937) (lf 950357387037261832) (lf 5973286937) (lf 5973286937)) (node (lf 139104664330421) (lf 8707628896098669903892) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 972865490711134344) (lf 900825489529700416) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 139101174472877) (lf 9371900839435329765406) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709622460577) (lf 1826872) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227907) (lf 103365502828586) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 855774093315080228) (lf 2483134469)) (node (lf 26940786647049) (lf 138548666662936) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035209) (lf 7822284277342989189172) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145129) (lf 6493920523659648335884) (lf 16175145129) (lf 16175145129))) (node (node (lf 42333143932933) (lf 3309941) (lf 129753781469226) (lf 42333143932933)) (node (lf 8707709974640019669132) (lf 900818886352863260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1745107) (lf 9371846814931498893376) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 12617613324) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190542357) (lf 927831144039825438) (lf 12752224318) (lf 46731190542357)) (node (lf 133052920774802) (lf 8855211861385427648542) (lf 133052920774802) (lf 133052920774802)) (node (lf 1007699) (lf 14966439950) (lf 1007699) (lf 1007699)) (node (lf 16510779608) (lf 103364025581588) (lf 16510779608) (lf 16510779608))) (node (node (lf 10478164980977407000588) (lf 139651063988300) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139650863194270) (lf 11274911784) (lf 139650863194270) (lf 139650863194270)) (node (lf 1876131) (lf 1099008065611399276) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 11812470832) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3244369) (lf 127554355527716) (lf 2617368583)) (node (lf 128104984289445) (lf 1080947480969445400) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162629) (lf 9298086853637220974644) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 1062937482385784844) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 3506559) (lf 1062952877964492848) (lf 13892706443)) (node (lf 16040583339) (lf 105558217064476) (lf 16040583339) (lf 16040583339)) (node (lf 9003002017000365523092) (lf 9298167925027583557696) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506789224625) (lf 846767998940528654) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7822230218758660702340) (lf 1134999476013858856) (lf 16376103028) (lf 7822230218758660702340)) (node (lf 134702322573461) (lf 116558836432926) (lf 134702322573461) (lf 134702322573461)) (node (lf 1663131) (lf 1004399484933111844) (lf 1663131) (lf 1663131)) (node (lf 1711436586065756268) (lf 8781695095570539806740) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 123705863954585) (lf 900803493189877784) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115624206496) (lf 7822320299542938452008) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315693637) (lf 765699906710355976) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 104466222415934) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205152083657170950) (lf 3440987) (lf 1044938478783889446) (lf 9740205152083657170950)) (node (lf 15771984011) (lf 774706000279355420) (lf 15771984011) (lf 15771984011)) (node (lf 131405666967695) (lf 139650862661696) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 91268860657676) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14026924169) (lf 92369915805724) (lf 1062947375842525234) (lf 14026924169)) (node (lf 62126769446953) (lf 123151745384476) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728711) (lf 1135030259721961548) (lf 1728711) (lf 1728711)) (node (lf 13724904574675183108148) (lf 1062937482922655764) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31337759285257) (lf 13825761358) (lf 134156257230956) (lf 31337759285257)) (node (lf 11437512784544570687510) (lf 8855337962174994251806) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 16980353237) (lf 122608164405296) (lf 16980353237) (lf 16980353237)) (node (lf 9335178535360133824700) (lf 1071946882005975076) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1466531) (lf 9297870665461944008728) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 810742496027377708) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 90169080578056) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 1071984265401319528) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 792723698129174564) (lf 1204363)) (node (lf 1384489) (lf 7600869289869380583448) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 9371954890327439704108) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960214593576) (lf 1044938476770623496) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9597722763) (lf 3244397) (lf 855787294702420010) (lf 9597722763)) (node (lf 103915728511141) (lf 1134999473395925020) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085573321) (lf 131956428636256) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194319) (lf 97865930522636) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 138551552344092) (lf 13153894456) (lf 3422724115)) (node (lf 12953460909) (lf 7379454321087469649950) (lf 12953460909) (lf 12953460909)) (node (lf 14564368537) (lf 14966390792) (lf 14564368537) (lf 14564368537)) (node (lf 974963) (lf 846773496901402644) (lf 974963) (lf 974963))) (node (node (lf 1946378259) (lf 1080969474624847936) (lf 1946378259) (lf 1946378259)) (node (lf 138551351550124) (lf 9372026940224896368670) (lf 138551351550124) (lf 138551351550124)) (node (lf 1013431976714698912) (lf 129756533588076) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3318163) (lf 1062942981286101034) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3408201) (lf 11006312484) (lf 9463472261)) (node (lf 57727112224777) (lf 7600923333064909127704) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 9371810779537410097204) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 9002677717688710758412) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797121270128132100) (lf 3219847) (lf 8781451916583824146480) (lf 9887797121270128132100)) (node (lf 11879669903) (lf 1080962874132037660) (lf 11879669903) (lf 11879669903)) (node (lf 1744981) (lf 1135012667535753280) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 114358605185036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801187861) (lf 1080950779503992862) (lf 13154877508) (lf 46732801187861)) (node (lf 64325255864371) (lf 7379508364282998194206) (lf 64325255864371) (lf 64325255864371)) (node (lf 1007643) (lf 116011094409236) (lf 1007643) (lf 1007643)) (node (lf 2056315) (lf 9932570644) (lf 2056315) (lf 2056315))) (node (node (lf 10551960965571011592206) (lf 1135023667417153620) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047669808) (lf 138549740404776) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892515) (lf 720652915320127496) (lf 1892515) (lf 1892515)) (node (lf 3244303) (lf 936846589766008882) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 134151425392676) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 9298086838244058185752) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939109294114947140) (lf 9298167918430513791028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722662989) (lf 6493992581253686394892) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13892837519) (lf 878296495538143256) (lf 8781505959779352690736) (lf 13892837519)) (node (lf 16040386703) (lf 1080969471201902620) (lf 16040386703) (lf 16040386703)) (node (lf 729111) (lf 9372081002112122585152) (lf 729111) (lf 729111)) (node (lf 1085498367650955440) (lf 1044938477173276686) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2080579607) (lf 107213927055404) (lf 129755123646526) (lf 2080579607)) (node (lf 134702322458773) (lf 139648580960286) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321749) (lf 1004407181514620964) (lf 6510321749) (lf 6510321749)) (node (lf 1711436585663037532) (lf 130851816718356) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 12953329817) (lf 1080947480969052184) (lf 12953329817) (lf 12953329817)) (node (lf 1614019) (lf 9371846801737359360040) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 103364831543304) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 129754989854828) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13490004103) (lf 3408225) (lf 130853024677926) (lf 13490004103)) (node (lf 26941055131661) (lf 900806791724777500) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297806) (lf 138551887888456) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368016167084) (lf 846770197829599244) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10805682313) (lf 1335324) (lf 8707718984583891894322) (lf 10805682313)) (node (lf 1369155863667154988) (lf 954876376337989660) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 2023647) (lf 8265096221399022469198) (lf 2023647) (lf 2023647)) (node (lf 16443662549) (lf 6493992585651732906004) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330573028832560988180) (lf 15033172003) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639465) (lf 954849988058906654) (lf 3825639465) (lf 3825639465)) (node (lf 778271) (lf 950363986925699122) (lf 778271) (lf 778271)) (node (lf 14093884496544902398014) (lf 792724804620124198) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274414891845003001860) (lf 7084306412609045069848) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 9371756731943835041836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 7010510420318724866056) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 15839002732) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90119) (lf 3309867) (lf 8560036937906308562980) (lf 90119)) (node (lf 125906229502117) (lf 9297915701458217795608) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528711) (lf 116559775957036) (lf 4899528711) (lf 4899528711)) (node (lf 16040911015) (lf 792708304966385672) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001325701) (lf 3539297) (lf 8560081977201117233194) (lf 92919001325701)) (node (lf 26941055082509) (lf 1080950779503951900) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 16912449612) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 9002776796880513089548) (lf 1957999) (lf 1957999))) (node (node (lf 14027202701) (lf 109962102112284) (lf 9003074055346641010738) (lf 14027202701)) (node (lf 1450157) (lf 1080980466318344220) (lf 1450157) (lf 1450157)) (node (lf 9076798002143725928598) (lf 9298239993616737894484) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549845) (lf 8707601874500905631764) (lf 16980549845) (lf 16980549845))) (node (node (lf 88520954929289) (lf 16107462768) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737953542185) (lf 7822347315643144585246) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843297) (lf 14161510456) (lf 1843297) (lf 1843297)) (node (lf 1148555360443678942) (lf 1044926383753330726) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 96768029491236) (lf 7158066364012550996100)) (node (lf 31339370061863) (lf 105563317338136) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135164195684672269221896) (lf 116560312827956) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257833) (lf 114358336749576) (lf 15638257833) (lf 15638257833))) (node (node (lf 11476787339) (lf 3342703) (lf 1071960076816597034) (lf 11476787339)) (node (lf 103915460010125) (lf 94563100622876) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353737) (lf 139654889193596) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762366017742) (lf 1098955282677432332) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7748434236364146507923) (lf 10603487262) (lf 15570108472) (lf 7748434236364146507923)) (node (lf 16174686377) (lf 9297915704756752678942) (lf 16174686377) (lf 16174686377)) (node (lf 14564270233) (lf 116007872430092) (lf 14564270233) (lf 14564270233)) (node (lf 2089207) (lf 9002803822876323872788) (lf 2089207) (lf 2089207))) (node (node (lf 10671579275) (lf 1008916280780783688) (lf 10671579275) (lf 10671579275)) (node (lf 8523358271) (lf 810740297004122152) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 1827004) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 103365905481776) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 1062952877159186468) (lf 11074117765)) (node (lf 97318121824421) (lf 9371810764144247308312) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302214667) (lf 9371846808334429126708) (lf 5302214667) (lf 5302214667)) (node (lf 15906726091) (lf 792721504743063564) (lf 15906726091) (lf 15906726091))) (node (node (lf 94567463469188) (lf 3506557) (lf 1062946276330897456) (lf 94567463469188)) (node (lf 12819243151) (lf 13825064988) (lf 12819243151) (lf 12819243151)) (node (lf 102762974726246480931749908) (lf 9298086860234290741312) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107241) (lf 747685508603494414) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516071190661) (lf 11275624488) (lf 13960183888) (lf 99516071190661)) (node (lf 64325255864357) (lf 8855247890182446678046) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810587) (lf 122607358967856) (lf 1810587) (lf 1810587)) (node (lf 17114833147) (lf 1062952876085444628) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191075032088930599054) (lf 1135030262339436640) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691421873) (lf 7822284270745919422504) (lf 106115691421873) (lf 106115691421873)) (node (lf 8929278100447367282850) (lf 7231754255613330292744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293461) (lf 12617777208) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3408215) (lf 846773498109362214) (lf 1122313)) (node (lf 1342096881098178570) (lf 8855446045267516456984) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 100344827939109294114897932) (lf 109964048269376) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 7231862344203410636812) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13892837519) (lf 900809545872900120) (lf 127555160834096) (lf 13892837519)) (node (lf 1071961176731369614) (lf 954873077803057180) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 974871) (lf 8855365006862502707272) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 747685509006147604) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893331) (lf 12885426211) (lf 127557308317776) (lf 10268893331)) (node (lf 1098981675319459988) (lf 8265006123018195828766) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8389369941) (lf 122608164356138) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527037) (lf 801730904363253796) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 303139) (lf 6641539518842936737816) (lf 303139) (lf 303139)) (node (lf 55530505183301) (lf 9371900844932887904296) (lf 55530505183301) (lf 55530505183301)) (node (lf 16443613413) (lf 10738532360) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 12751994942) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 765702100364902436) (lf 1204357)) (node (lf 8412526037914533249156) (lf 774702703892070424) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893181639) (lf 139649520484396) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 7010564463514253410312) (lf 1908841) (lf 1908841))) (node (node (lf 110512261243017) (lf 3211625) (lf 846774597889441834) (lf 110512261243017)) (node (lf 97318390292645) (lf 11274616860) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 131955220676686) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143666995278) (lf 846773496364531724) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14027202721) (lf 113260637044764) (lf 107764756545592) (lf 14027202721)) (node (lf 16174686377) (lf 1144037459110920220) (lf 16174686377) (lf 16174686377)) (node (lf 5973385241) (lf 9372026976508780085344) (lf 5973385241) (lf 5973385241)) (node (lf 16443416757) (lf 7010510426915794632724) (lf 16443416757) (lf 16443416757))) (node (node (lf 7969714099905612644488) (lf 16913031292) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11511056563710483300376) (lf 8265096195010743402526) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1585320401457348688) (lf 127557509644344) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9408965512754617893054) (lf 792727003643379754) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 9002812838871671652388) (lf 2483101701)) (node (lf 57728185999399) (lf 116558433779736) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035269) (lf 139650057355316) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 720657313635139596) (lf 15638241481) (lf 15638241481))) (node (node (lf 7453250302387237781643) (lf 3195253) (lf 8707746001783609655338) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 1144008871808172060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1080987069898670280) (lf 8265042170506912530496) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946225) (lf 1044938477039058956) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46731190509587) (lf 864780749256523806) (lf 882809993186279486) (lf 46731190509587)) (node (lf 133052988022946) (lf 774706002426953758) (lf 133052988022946) (lf 133052988022946)) (node (lf 1007709) (lf 14161117196) (lf 1007709) (lf 1007709)) (node (lf 16577896681) (lf 8707664924895688933396) (lf 16577896681) (lf 16577896681))) (node (node (lf 10478164980977407000588) (lf 131954482479180) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114341567) (lf 9297969753449839362088) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 14161576004) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 1062946279820984368) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3408207) (lf 104464611000356) (lf 13221798021)) (node (lf 128104984289447) (lf 9298059816646293913624) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388921869) (lf 1135006070465986612) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943787) (lf 882793497290637324) (lf 16040943787) (lf 16040943787))) (node (node (lf 1216014782356905990) (lf 3408255) (lf 882808892869345328) (lf 1216014782356905990)) (node (lf 11476983951) (lf 16912449564) (lf 11476983951) (lf 11476983951)) (node (lf 8117540287063797563540) (lf 9298113881832055013440) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 10738581518) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 810731505810817156) (lf 107213658619944) (lf 1071986466303623276) (lf 810731505810817156)) (node (lf 103915996995733) (lf 109961766567966) (lf 103915996995733) (lf 103915996995733)) (node (lf 2056403) (lf 129757338665068) (lf 2056403) (lf 2056403)) (node (lf 17114816747) (lf 104463537258516) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140077751713934) (lf 810731499300290584) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624304816) (lf 9371810772940340330536) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047258181) (lf 81372987424776) (lf 7047258181) (lf 7047258181)) (node (lf 3473689) (lf 129753110380600) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9740205143286557491204) (lf 3539287) (lf 1044926379994841126) (lf 9740205143286557491204)) (node (lf 1342130965958639626) (lf 9372026936926361485336) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100948774286038799349235726) (lf 123158187999296) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 6272640659568023879692) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14026924173) (lf 1008913529116033048) (lf 134152230699056) (lf 14026924173)) (node (lf 35737416605737) (lf 1144024264971190300) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777863) (lf 9371900862525073948744) (lf 1777863) (lf 1777863)) (node (lf 68727329300533) (lf 87970862792724) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10671546503) (lf 13423370312) (lf 129757942218856) (lf 10671546503)) (node (lf 4228276263) (lf 900806791993557022) (lf 4228276263) (lf 4228276263)) (node (lf 8389369885) (lf 116010288349232) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054703804) (lf 936838893184614436) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1351843) (lf 7822131139562495524888) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 9372080988917983051816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 846766899026231304) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 1062963872007028816) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 9002776810074652622884) (lf 1204359)) (node (lf 11342766215) (lf 7084360455804573614104) (lf 11342766215) (lf 11342766215)) (node (lf 8486430125394151096454) (lf 927836086473424940) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807456308923179341512744) (lf 855787292420718600) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5033271307) (lf 3342697) (lf 103365501976618) (lf 5033271307)) (node (lf 130303739125925) (lf 927833887449874460) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192777) (lf 131955623329876) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 9002803818478277361676) (lf 16175194343) (lf 16175194343))) (node (node (lf 936845490254889100) (lf 123158389325852) (lf 12751192120) (lf 936845490254889100)) (node (lf 106114751766697) (lf 6641584558137745408030) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101272277) (lf 116007603994632) (lf 15101272277) (lf 15101272277)) (node (lf 134705544077493) (lf 9002776801278559600660) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 972865490711117960) (lf 105564055633984) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 139100905971885) (lf 9298167906335885885470) (lf 139100905971885) (lf 139100905971885)) (node (lf 1013431976714764496) (lf 122608298721342) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3252619) (lf 882798996190953514) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 1044925280483213348) (lf 4630618117)) (node (lf 57727649128485) (lf 139648178307096) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769540) (lf 8265006135112823734324) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 846758103201513484) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 42334217805837) (lf 3252619) (lf 801737494453698608) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 98961147199516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728707) (lf 927847081589702720) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 7231979437793722482700) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46730922074117) (lf 954852741804097566) (lf 936856487249707076) (lf 46730922074117)) (node (lf 1482805) (lf 9371720695450234617886) (lf 1482805) (lf 1482805)) (node (lf 679963) (lf 1004392886789505044) (lf 679963) (lf 679963)) (node (lf 135256306680024) (lf 855765297222058004) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1279072873654419468) (lf 1135020366734786638) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1581121) (lf 116559507521576) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 15839420524) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 97867272749106) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764852231) (lf 3342673) (lf 9003074047650059616292) (lf 4764852231)) (node (lf 128104447385737) (lf 1134990677303197720) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 8265096207105371308084) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1098966279404814348) (lf 1941613) (lf 1941613))) (node (node (lf 10671480967) (lf 3539327) (lf 12617908272) (lf 10671480967)) (node (lf 16040419471) (lf 927847081589604380) (lf 16040419471) (lf 16040419471)) (node (lf 729171) (lf 9371954901322555981888) (lf 729171) (lf 729171)) (node (lf 1085498367919587504) (lf 846770197963816974) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 954862087049461892) (lf 810742501865848876) (lf 7674728344649111994430) (lf 954862087049461892)) (node (lf 103915996881045) (lf 123155906297886) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056347) (lf 116011094540324) (lf 2056347) (lf 2056347)) (node (lf 1711436586065756252) (lf 8781713109969049321492) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12953329823) (lf 83567984214040) (lf 12953329823) (lf 12953329823)) (node (lf 106115489988768) (lf 8265042157312772997160) (lf 106115489988768) (lf 106115489988768)) (node (lf 7315693605) (lf 792721504474628104) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 107764757299268) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205152083657170948) (lf 3539291) (lf 12617826342) (lf 9740205152083657170948)) (node (lf 1053936882281627786) (lf 810734797835190300) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405532717199) (lf 113263120072776) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091565) (lf 6494019602851450667020) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11879587983) (lf 107213926793244) (lf 1098976173398360114) (lf 11879587983)) (node (lf 1369129474381414440) (lf 131948912148508) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 2023635) (lf 1144037459110920268) (lf 2023635) (lf 2023635)) (node (lf 112434676543674628493180980) (lf 1098966279941685268) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 48932092846089) (lf 13826023502) (lf 48932092846089) (lf 48932092846089)) (node (lf 11437512781245633052694) (lf 9298059819944828796958) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 794719) (lf 1004407182319927344) (lf 794719) (lf 794719)) (node (lf 1139544861982818492) (lf 1098968479770247204) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 29140078370853) (lf 9371657641756916432920) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853765) (lf 7822230229749414133804) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 6494001586253917896712) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 1099005863165591656) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 846773497975144484) (lf 1335435)) (node (lf 26940786663461) (lf 7822230218754297856024) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 9372026947921477763116) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145191) (lf 12617580552) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403029131) (lf 3309933) (lf 882808892466692138) (lf 10403029131)) (node (lf 97318390243469) (lf 1144006672784883740) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448521) (lf 138553498501216) (lf 14027448521) (lf 14027448521)) (node (lf 17114718443) (lf 103363488710668) (lf 17114718443) (lf 17114718443))) (node (node (lf 82814444134824463330082835) (lf 139648916504604) (lf 1062963868517138488) (lf 82814444134824463330082835)) (node (lf 132504104607917) (lf 756691603917439006) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272265) (lf 950340894631034892) (lf 15101272265) (lf 15101272265)) (node (lf 8523800679) (lf 7010555462912068419604) (lf 8523800679) (lf 8523800679))) (node (node (lf 1946378251) (lf 1080971125838446656) (lf 1946378251) (lf 1946378251)) (node (lf 138551150149804) (lf 9372080983420424912926) (lf 138551150149804) (lf 138551150149804)) (node (lf 1013431976446263456) (lf 134154580099188) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326211) (lf 1098971778305130538) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3424585) (lf 855787294299766820) (lf 10000343173)) (node (lf 31339370061833) (lf 7822284261949826400280) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262142083443769480) (lf 900818886621462580) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 81373255860236) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797121271134789642) (lf 3375485) (lf 9002812845468741419056) (lf 9887797121271134789642)) (node (lf 16040468651) (lf 1144013269854748700) (lf 16040468651) (lf 16040468651)) (node (lf 64327135043605) (lf 1144019866924712000) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 9003074034455920082956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83418980840614172431630340) (lf 1080950779504255006) (lf 1044949475376562256) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 810734799445983262) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608356753915930) (lf 950367283447365652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523849851) (lf 855787293226024980) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551960982613777399830) (lf 1144030864524427348) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028280) (lf 139649252048936) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990891) (lf 6124949611188743929864) (lf 1990891) (lf 1990891)) (node (lf 3293455) (lf 1044932980823097394) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208351879) (lf 3473749) (lf 6494019617145101828134) (lf 11208351879)) (node (lf 1044928033423917192) (lf 8265096191712208519192) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344237589254090412032012) (lf 9371954894725486215220) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 6567779557548658819084) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1695887) (lf 10200834072) (lf 104465416306736) (lf 1695887)) (node (lf 16040583311) (lf 1135012667535654940) (lf 16040583311) (lf 16040583311)) (node (lf 680007) (lf 927851479636213832) (lf 680007) (lf 680007)) (node (lf 1085497268139327664) (lf 1062952875682791438) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1677910023) (lf 1008913530458210348) (lf 130854635290686) (lf 1677910023)) (node (lf 846776247694688404) (lf 7379562407478526738462) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510321741) (lf 1062965521542905892) (lf 6510321741) (lf 6510321741)) (node (lf 139105067245805) (lf 134150351650836) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15100813465) (lf 1134990677302804504) (lf 15100813465) (lf 15100813465)) (node (lf 1630403) (lf 1144006672785178664) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 936836692550746120) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 130854501482606) (lf 3522845) (lf 3522845)))) (node (node (node (lf 92919001325703) (lf 3440993) (lf 6567833617236861780010) (lf 92919001325703)) (node (lf 59926672416811) (lf 86866519113756) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125265038) (lf 139651399532616) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218402152620) (lf 7010528436916257636364) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11879424137) (lf 548892) (lf 104465550524466) (lf 11879424137)) (node (lf 1369155863667154984) (lf 1008919572671741980) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1826967) (lf 8855392031758801862734) (lf 1826967) (lf 1826967)) (node (lf 16443662517) (lf 6567779561946705330196) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330573028832560988168) (lf 15033720928) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825639449) (lf 1008893184392658974) (lf 3825639449) (lf 3825639449)) (node (lf 1843423) (lf 950367285460631602) (lf 1843423) (lf 1843423)) (node (lf 14093884496544365527102) (lf 801732003874881574) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 99517413531813) (lf 7379454317788934766616) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 105564659515436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 8560036922513145774088) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 16375873652) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 91270471270436) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 9371702677753190219800) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6912860231) (lf 123156845821996) (lf 6912860231) (lf 6912860231)) (node (lf 16577781927) (lf 846773496096096264) (lf 16577781927) (lf 16577781927))) (node (node (lf 11342651529) (lf 3195235) (lf 8707655929791062081578) (lf 11342651529)) (node (lf 59926672416805) (lf 1134993975837704220) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843434573) (lf 17046683724) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574823) (lf 93467883945996) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879587977) (lf 5100560412) (lf 129754318340146) (lf 11879587977)) (node (lf 16174686381) (lf 1135023662652096540) (lf 16174686381) (lf 16174686381)) (node (lf 1777753) (lf 9372026969911710318676) (lf 1777753) (lf 1777753)) (node (lf 16980549813) (lf 9002749779680795328532) (lf 16980549813) (lf 16980549813))) (node (node (lf 88520954912905) (lf 16107044931) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953542169) (lf 8265069173412979130398) (lf 35737953542169) (lf 35737953542169)) (node (lf 12986944728738600517712) (lf 116011227922488) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443547838) (lf 1062940782262845478) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1089541) (lf 3522881) (lf 801730897383931940) (lf 1089541)) (node (lf 26940786663433) (lf 109961363914776) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877768) (lf 123157382692916) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175145189) (lf 127552476479496) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624270987) (lf 3375473) (lf 12617859114) (lf 13624270987)) (node (lf 130304812884133) (lf 927836086473162780) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206729) (lf 900825483691229248) (lf 15101206729) (lf 15101206729)) (node (lf 1974385) (lf 9395699724) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 10940039198) (lf 1071986461069115448) (lf 1220629)) (node (lf 16174817457) (lf 6641602572536254922782) (lf 16174817457) (lf 16174817457)) (node (lf 1777817) (lf 116011094343692) (lf 1777817) (lf 1777817)) (node (lf 2023655) (lf 96766955749396) (lf 2023655) (lf 2023655))) (node (node (lf 86871821664394) (lf 1135017068199903304) (lf 86871821664394) (lf 86871821664394)) (node (lf 69823350956063) (lf 7822230227550390878248) (lf 69823350956063) (lf 69823350956063)) (node (lf 843843) (lf 14161526846) (lf 843843) (lf 843843)) (node (lf 3227913) (lf 882802294725836848) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 1071960076413943844) (lf 13221601413)) (node (lf 92919941079177) (lf 900803493458673688) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772278987) (lf 927840484519936052) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 801728703997820940) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3539325) (lf 1071953475719856176) (lf 1171471)) (node (lf 16040583345) (lf 14227767324) (lf 16040583345) (lf 16040583345)) (node (lf 121510330671253) (lf 9371873836529263165504) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107217) (lf 765699907113009166) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108257235077) (lf 13087604776) (lf 1062977068025610344) (lf 117108257235077)) (node (lf 64325255864341) (lf 9297969747952281223198) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827019) (lf 14161510560) (lf 1827019) (lf 1827019)) (node (lf 16980599027) (lf 12617678868) (lf 16980599027) (lf 16980599027))) (node (node (lf 8191210140627843104918) (lf 1135030264486920288) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691421857) (lf 8265006128515753967656) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 8559919828922833928200) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 104464342564920) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133852209159) (lf 3424599) (lf 8560081975002093977638) (lf 40133852209159)) (node (lf 1342130966025822242) (lf 9298167903037351002136) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1695823) (lf 12885524544) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 8707601870102859120652) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9597722761) (lf 107212584878104) (lf 9003074054247129382960) (lf 9597722761)) (node (lf 1071961176731336846) (lf 1008916274136809500) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 103367511432038938879508502) (lf 8265096218100487585864) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315699) (lf 765699907515662356) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671562903) (lf 12886237248) (lf 129756331606096) (lf 10671562903)) (node (lf 4228325427) (lf 8855301933377975222302) (lf 4228325427) (lf 4228325427)) (node (lf 6241820701) (lf 14161362986) (lf 6241820701) (lf 6241820701)) (node (lf 139104664395965) (lf 90170691354660) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 319523) (lf 86871619387416) (lf 319523) (lf 319523)) (node (lf 55531042086981) (lf 8855446054063609479208) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 6125057697579801018376) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 936856485370658884) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 846770199440212004) (lf 1335429)) (node (lf 8412526040113556504708) (lf 8264916047727113371672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 900814488574951468) (lf 15503794375) (lf 15503794375)) (node (lf 62129453998121) (lf 103363220275208) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379454317793297612932) (lf 3228009) (lf 8707664936990316838954) (lf 7379454317793297612932)) (node (lf 130304007577771) (lf 864783491727163420) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750395977) (lf 138552290541646) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 7231916387398939181068) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 792721504878035080) (lf 116559171977244) (lf 114361826410552) (lf 792721504878035080)) (node (lf 1581233) (lf 1135039055815114780) (lf 1581233) (lf 1581233)) (node (lf 6510288969) (lf 9372081019704308629600) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461525) (lf 6494019607249497178132) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972865490711134356) (lf 17046986878) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115557138605) (lf 8855392005370522796062) (lf 106115557138605) (lf 106115557138605)) (node (lf 1585320401457315920) (lf 129756532932664) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162371) (lf 801734202898137130) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 97867541135396) (lf 4630585349)) (node (lf 57727112241161) (lf 123155503644696) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 864790089602433076) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241449) (lf 6051198665889813790732) (lf 15638241449) (lf 15638241449))) (node (node (lf 1155085) (lf 3228021) (lf 8707908131370195288106) (lf 1155085)) (node (lf 8707655931444491223180) (lf 12080021532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 696403) (lf 8855337980866691924032) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 1062952875548573708) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15944596496389) (lf 878307491057238046) (lf 1044939579771912254) (lf 15944596496389)) (node (lf 1089970077883973778) (lf 7600833264370896437278) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 761883) (lf 14966423564) (lf 761883) (lf 761883)) (node (lf 135256306680024) (lf 9002812830075578630164) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1279072873654468628) (lf 138549404860492) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 140200686117023) (lf 9371756729744811786280) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990885) (lf 13959323728) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 1071953479075741744) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3440975) (lf 107763145932836) (lf 1006706695)) (node (lf 128104447402121) (lf 9371846792941266337816) (lf 128104447402121) (lf 128104447402121)) (node (lf 42336231399437) (lf 1144013269854945332) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250155) (lf 936836692819181580) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671480971) (lf 3441023) (lf 936852088397889584) (lf 10671480971)) (node (lf 16040419495) (lf 17046683676) (lf 16040419495) (lf 16040419495)) (node (lf 9003002018649834406036) (lf 9371900858127027437632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856689) (lf 846766899428884494) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 954846693886673028) (lf 1008898686447255592) (lf 15839232108) (lf 954846693886673028)) (node (lf 99517816152213) (lf 10603823134) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728667) (lf 1826976) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 114359142055956) (lf 2072701) (lf 2072701))) (node (node (lf 10805829785) (lf 10200776728) (lf 10805829785) (lf 10805829785)) (node (lf 106115624304800) (lf 900812289551695912) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047258149) (lf 738678308946083848) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 134151156957240) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740205152082650513412) (lf 3359067) (lf 11140530214) (lf 9740205152082650513412)) (node (lf 11611234443) (lf 9372080980121890029592) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465358) (lf 131954281152576) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 6494001588452941152268) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10805698697) (lf 1134996726496591896) (lf 103366038847538) (lf 10805698697)) (node (lf 62125695672361) (lf 113254932774940) (lf 62125695672361) (lf 62125695672361)) (node (lf 2023641) (lf 9372081006510169096264) (lf 2023641) (lf 2023641)) (node (lf 68727329169461) (lf 103364831641620) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 711652314142883974) (lf 1335372) (lf 130857453863016) (lf 711652314142883974)) (node (lf 11437260579666500304918) (lf 7822320294045380313118) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 15101305045) (lf 122607358115888) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054572732) (lf 1044925284241702948) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1368227) (lf 8264852997332330070040) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 98967589650476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 7231862342004387381256) (lf 15369543845) (lf 15369543845)) (node (lf 3227941) (lf 13959954512) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 93469494558756) (lf 1335431)) (node (lf 15503532199) (lf 7379508360984463310872) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 8265096202707324796972) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 882808890184990728) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885804043) (lf 3178861) (lf 1062942977796014122) (lf 2885804043)) (node (lf 103915460059277) (lf 954855485616750620) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632502292552) (lf 138552693194836) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140203907735759) (lf 96766418878476) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 936845490254889096) (lf 131952334995484) (lf 936856480001851448) (lf 936845490254889096)) (node (lf 11879686313) (lf 92369580261406) (lf 11879686313) (lf 11879686313)) (node (lf 14564368585) (lf 116011094310920) (lf 14564368585) (lf 14564368585)) (node (lf 9298262528114529304756) (lf 6567833605142233874452) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269787) (lf 954868685058244672) (lf 1269787) (lf 1269787)) (node (lf 105565801316524) (lf 9371954882630858309662) (lf 105565801316524) (lf 105565801316524)) (node (lf 8302034753247350751392) (lf 116011631607876) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3285391) (lf 936842191719497770) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 1062939679261130788) (lf 4630683653)) (node (lf 31338833158153) (lf 7379562404179991855128) (lf 31338833158153) (lf 31338833158153)) (node (lf 7969930299079227113608) (lf 8855301945472603127860) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638012073) (lf 7010429357724455305228) (lf 15638012073) (lf 15638012073))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 8560090987698906873904) (lf 9887652997285959254020)) (node (lf 11879669927) (lf 927840484519739420) (lf 11879669927) (lf 11879669927)) (node (lf 1990867) (lf 1008911876090331200) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 8707718963693170966540) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46732801155093) (lf 954870333990141982) (lf 1044942878306795588) (lf 46732801155093)) (node (lf 31339638579237) (lf 98966650126366) (lf 31339638579237) (lf 31339638579237)) (node (lf 1007691) (lf 950350790772703252) (lf 1007691) (lf 1007691)) (node (lf 16510681304) (lf 1062930883168108564) (lf 16510681304) (lf 16510681304))) (node (node (lf 1302559) (lf 1008922875703066708) (lf 1302559) (lf 1302559)) (node (lf 35738356228145) (lf 123156577386536) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990887) (lf 15839518828) (lf 1990887) (lf 1990887)) (node (lf 3162383) (lf 103366039699506) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 129753378816036) (lf 4765048839)) (node (lf 792726454291169416) (lf 1143997876692156440) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 59928820162573) (lf 8855392017465150701620) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478797) (lf 10738565132) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1171591) (lf 89620398440472) (lf 8560145030894435418160) (lf 1171591)) (node (lf 12819161231) (lf 954868679756480540) (lf 12819161231) (lf 12819161231)) (node (lf 729159) (lf 9298239982621621616704) (lf 729159) (lf 729159)) (node (lf 8892402629997261095088) (lf 846773496498749454) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 954862087250813060) (lf 11544059948) (lf 114361960628286) (lf 954862087250813060)) (node (lf 134702859460773) (lf 131951999451166) (lf 134702859460773) (lf 134702859460773)) (node (lf 9224371956932425629850) (lf 122608164306980) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1711436586065690716) (lf 9003074038853966594068) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 15100813471) (lf 927825091356753944) (lf 15100813471) (lf 15100813471)) (node (lf 565315) (lf 8855337967672552390696) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 801728703729385480) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 114361827065936) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10268778631) (lf 3318163) (lf 127554489745446) (lf 10268778631)) (node (lf 1417261) (lf 10603446300) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 116561655005256) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590573) (lf 6567806579146423091212) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14027071631) (lf 98966985670684) (lf 11945836594) (lf 14027071631)) (node (lf 11216124835161333661736) (lf 138546787221532) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1728663) (lf 1144046255204073548) (lf 1728663) (lf 1728663)) (node (lf 13724936101521842143284) (lf 10738630676) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10330428896601853558792) (lf 14228414548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11437512784544570589206) (lf 9371846796239801221150) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 778319) (lf 14966718512) (lf 778319) (lf 778319)) (node (lf 2089087) (lf 11007164452) (lf 2089087) (lf 2089087))) (node (node (lf 88253503491431971867082756) (lf 6641584554839210524696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276696404162) (lf 8264952087519248678956) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449927719) (lf 747672308692598792) (lf 7449927719) (lf 7449927719)) (node (lf 3211559) (lf 15570567272) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597579) (lf 3375425) (lf 8560081973902582349860) (lf 1597579)) (node (lf 31338833174565) (lf 8264952076524132401176) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 105565196386356) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 104462731952136) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476770955) (lf 3342701) (lf 936852087995236394) (lf 11476770955)) (node (lf 130304007577765) (lf 810742494416699420) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353743) (lf 139653010145376) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040943823) (lf 882782497342423052) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 139651063988252) (lf 13959299128) (lf 10134659219)) (node (lf 16174686381) (lf 7600815249972386922526) (lf 16174686381) (lf 16174686381)) (node (lf 1843417) (lf 950349690724188172) (lf 1843417) (lf 1843417)) (node (lf 1040503) (lf 8560081965106489327636) (lf 1040503) (lf 1040503))) (node (node (lf 2080595987) (lf 1135012670153392192) (lf 2080595987) (lf 2080595987)) (node (lf 1135012671898681516) (lf 94569274638376) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 843877) (lf 1540179) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 11409817642) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 882808892064038948) (lf 11074084997)) (node (lf 57728186064937) (lf 8265006119719660945432) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262142083443753096) (lf 7822320306140008218676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 738678309214519308) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887797121271134789636) (lf 3391869) (lf 97868346441776) (lf 9887797121271134789636)) (node (lf 12819243175) (lf 12885426204) (lf 12819243175) (lf 12819243175)) (node (lf 102762974726248130400632900) (lf 7822347334334842257472) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510795824) (lf 129751768203276) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 99516071190675) (lf 1134996726899245086) (lf 1062963873886077008) (lf 99516071190675)) (node (lf 64324987412517) (lf 7600869293167915466782) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810643) (lf 1062965520469164052) (lf 1810643) (lf 1810643)) (node (lf 8389615731) (lf 882808890990297108) (lf 8389615731) (lf 8389615731))) (node (node (lf 10551960982613777367054) (lf 1144030866671910996) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223028272) (lf 7379562412976084877352) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925315) (lf 6272523563778688778248) (lf 1925315) (lf 1925315)) (node (lf 3326223) (lf 1062947379332612146) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208417415) (lf 3490133) (lf 846770199574429734) (lf 11208417415)) (node (lf 1044931881915957384) (lf 8855392002071987912728) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100344827885064449117683724) (lf 9298239976024551850036) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930605) (lf 738667308461096972) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892706443) (lf 10939990040) (lf 7674728336952530599984) (lf 13892706443)) (node (lf 855780697633505422) (lf 1144019866924613660) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 778263) (lf 1080973869248512072) (lf 778263) (lf 778263)) (node (lf 1990771) (lf 12617629710) (lf 1990771) (lf 1990771))) (node (node (lf 204823) (lf 12080930868) (lf 8707800059272789360708) (lf 204823)) (node (lf 1098981675319574692) (lf 864777994974527518) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8389402717) (lf 1062972118612672548) (lf 8389402717) (lf 8389402717)) (node (lf 139105067245757) (lf 747687708834709540) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 123708011454617) (lf 1143997876691763224) (lf 123708011454617) (lf 123708011454617)) (node (lf 1663171) (lf 8855364989270316662824) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1044923083607834632) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 134153036365940) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10268778629) (lf 3473761) (lf 792726996664057898) (lf 10268778629)) (node (lf 24741897609229) (lf 927828389891653660) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 14227767372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399415980) (lf 7231889365801174908940) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 14026907785) (lf 1597468) (lf 8707908135768241799218) (lf 14026907785)) (node (lf 11216124835161333661736) (lf 1080977167783411740) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 2023623) (lf 9372081009808703979598) (lf 2023623) (lf 2023623)) (node (lf 139104664576213) (lf 738671706507608084) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10330573028832560971784) (lf 15033172035) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543145) (lf 1080950779504328734) (lf 4362543145) (lf 4362543145)) (node (lf 1827023) (lf 1044951123972915250) (lf 1827023) (lf 1827023)) (node (lf 14093884494345342271550) (lf 91270202982438) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 95119098552453) (lf 7822176175558769311768) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276495052932) (lf 109962706092076) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 6494019600652427411464) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 6494001601647080685604) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p35674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1584288927702f64bae43e92e9916e1f2a973c7270e461712972c19524f14b8e46088bf0ead4b8639e9270a5bf207c41288cb11061f7c44081bd0a5e162a917d22f037949c61d2927124f948ae91588c8a5bb207c1dd48af916a22ba960c5790ac24b0296dc581075e071c2aa8786a52b4a543ef52d98e9a1d2c2e252d78086053496ac01b01891f1625987c4a5a7232c3ef9182a5a3036c23c52cf8966133a966c55f0aea207c43c88bd077e163435c8756a59702bc0d852c98966132a963c88311014b1632086c5242d4b0e091832aa5831444946858aa57f057c0bd52bd835e4aee91b87c8a44706640ad92230379463e8c7817aa5730e841df52b78b020ec434c878aa56b05b42088504a56716041d88786a56315c43b752af87020ef291ec62724794ab63ef92ab9196207c1df51a78bfa17748d352a989b6162a953d0f920920cdc88952a58df61c24951c69d0d421712950c6fd0e16171294fc6990f094a6e39285810df21c0c3a2929aa53b04cc923c4af248d4a6e3c2868f8d1e1a4c2e252998aea45ec43c88cb0fbe45e294bc527031d49362bc924ca52b232c43c52938e321cda926c58b10f2232c3ef88c9249949562bc9254a4eb15f493a5291834a033c0e24859870e2162928c50d095e4942947d17b251b0ef4945c8811106209242cc4af0a1a056c09b817b0f8e1f2446588c10fbe21640de852f098549ee2ad927aa513148c3188736a50f21e4942c8cb11914a0e39e917b10f24a0646588c924f149fe39e927d8af21c7c1d2877aa4f704dc92b52798af21c7c1d4877aa4ef14442c552758a3215bc2cc52738ef649c646488cb24df207c1de526d874e15ec92ac55f244e495445f84d9118221ec2c5526b8e3e0e9492a52698afa4922933c40d0879499646088bea4c7230c42d84c2a4c3217c44188c50ea9497e214925d90b220ee460883aa4b71d548cb917aa487149c921485b916e216a92cc56724af12bc28484c3234245ea92ac5790e7a489c3bd9253917e23044665251898605ec927c85911821f22926c1bd09ca1dea925c7df119621e42c552498a3e48d2923c4c3248b216c45b87d7035d490e0e88167031d49062fe8784a47f1d542c59197a32e22fa91ec7250b0218742e2874d0d1e1e1291dc4b30e12192c2e252398df21c0c2e247e791061f9a91bc8c10fa948d62b88598a467140c39952318746460c917c3bd245b1f7c915c8cb103d48a62c087250f0d489e39e8754a44b06648c19223835e48863ef88cb0fa51a0e2be8682a43f1c9490ec70d0feb146439941f9807207e2304c06f0fea22e43d146078c12181c282406183de1824030521b8086031290cc2710b891f3e44187cea42f177433e5215876a0e6a909c1f1013e0a5c13a52118c8e027c14c8274913f0bd444f87eca41f1d942f28680a41b140c0c8435383e60d4a905c63f04d1164e27684ef0b250d4e0918353066109a604b8268a41315bc26752078a4618dc39a520587ae11641f85203a2ea0312419c877106548060918043029947fe2088024a3fb0f5c25e83eea3f71fb444f82f69ccb07cc73251f9812202da8fbc5df0c71469e362863880c3018410c47398096469a398c73109de1ce28fac80b111f22d444747af91761eba3c7c78f000d47ce3fa88b923e3201c17a51ef8bd219ea8f6c5f30d62184a8f5c8ad117622328f4d1d305f9479e1eb85d7097a0fc2407c1ed00920d5410747d19172203a3d0c17d0f371e843e847758f3622ca3b6c76d0a861dd21ffc3db07fd47960308504a3c717f431c51e1906222c645188b0a3bf227c44c51dd8dc21e5e418879711621bca8edc1ed008a0a9410347918c7a07a43c847ff8ffe22e441551b98f5e227e45d88088f23024c22c8790912f07b48dc47918cd2225c3c887ff04d11e7e3cf889ea3b322e43fa47f983da01342f7820c8f2b1e543fc51d78c8619142ab51d585ee474e3fa88b9100d4746049827b04c946ee0f691baa39f1fdc400c8bb100147363b2867aa39747143d651c987b601342f783faa38f0f6c02685ef07f91f1628c84d08f371e6c3e251c591721ffa8e1c6470cf9204645d8810a38322743d9c8770f6546fe3d8882f916a20ba44dc1ed009a17bc10547ef9136194645a87ee815719440558274a37b048c198c6e3066146ee2f686e30662003410751b986560cb400685af041d1a0e2b785150b2d19fe33f85ad0d0546de0f48053042546d646587dea367139c3f188b710cd46c602885f50425164e2be85930f0a154423b483f915620fa8d7c57d0a3a129c2cb4df1845208746f851ad8afa147c2cc51ab8afe464a8d4d185039a10fe0d28024887310fc2768438a34f0f6c26485eb07fd192e32586490aad46962928190a34714940c951a190f6186e46088588c33186c2cf8618a33f159c26081ad233b216c45b87d6a33715840d6858923331f548cbc8c110f54656220845c89bf139426f877aa327103423e51919bea38141168e08a31f1f7c46587c6a31b1dec0cac7e71106234a0c5c19509e2062a8c5c0a904e9462631e8666a30f17cc31f868ca30b05ac0d181cca30715ec0cc917ea30319bc33b85c4a2ff0e8c8bc517d8d5e1aac8a3517b8aea14242ad858aa2f305840de51778a22161a8bac09d0142155a732c123065d37be0f281f89b8b37bc019802d1b8937be73280291bdd) (ReplayFast.packedGroup 6 0x161a9e2c161037b15ec0de53c38a2216262ba8588a783059c0e3477f8af21dfa8bfc57b22fd1cae2c0872aa58707cc96151e7806e479a905c1e924150cc60f98330a3770d448dd420f83da083a106c1ed04190fde1ed83f687fb0f6c1fe518b83e2462a092c4b9024908260f68208841707b4105420783da081a10cc1ef0431166e2be859a8b3315f42cc45978afa165a2cac57d0b29134e25984d2899b12cc26644d189661342225c3df08950fe61ed83f887f70f6c1fd44798afe11e22cec57d0b3910561ee841484eb07c413a447b8afe11ea23bc57f08ed11f62bf847c88ff15fc23f478d8b021e323c2c5810f091e262c08788866707cc199432f83e60cba195c1f306550cb60f9832c8397160c0e541c58b0607120e3c583038d07262c181c88f0f16043c3478b8b021e2a9dfc745245148460f89210815707c405551858b064612980c7330e624d0c3919300a77b1d343a58693247a4a8439841cd8b0607329ddc40f0a094ee6206849d08794ede32e8ffaa76b110422d4153807a023c00a8152a767057c8bbc5110aea05f49759176a76314448bd93af8f4222129d6c523248318c4397472b8e5649029d5c18f0326050499152918b064a429d4c38302be4942931c6ef24c54e9e09993418aea0e0c9a052f78dde4bda9d2c19925c94e8e462884991062122931c4af0ada498a9d0c85f118920ee41d8844a73f06640d7539d8bc618e29ccc73d0ada1d5291fc575247d498e3aa813b24c54d7639287330e6e1bf491e5339a4ba108a93bc57524ed4be606780d500494bde2b6935c8b1715d42c548bf918222fc3aa4bff8af6056c0de488183da4be2414c7450b021c943c2869d0d4248e439947cb8e0e1cca0bbcbfd173e22049cc8bfd11022e7c41493391812282c60382f3071615f42b885950786208c45b87cb25ee05dc03484a717fd4ce62ba8c0914160bcc1c5933924ed48d609392ce9103149c4408c070afa077491a52aba4560eea440cbfd173e0dfc44048c991920bcc955539b8e921d1c2e2488197fa20a45cf85610aea302417983c3104a220c440858d09263002414cbfd173e20a429393998a32147c2919399180d20f645b883ca7334e641c58a0aa73315d45058bff180a01a4099927725d605da414d38f10514e5e2e292390e461cba9c1c671272d20a64148bfd173e18c49c2839717de0e14889482997fa20a45cf93832732301a9c1c57514162ffc1c5806924ee21f445b87cb02ee4bde093813325ee3012414cb9f17fa20a460392498afa077492448298ac215d46068bff0a1e162c4408883104a0dfc4ac8957077a0e9c9c18b288fbb20a43ee53998ae24de29cbc66b0b894e560cc9178a727232c2bc88c90ef54e462be9234a53f160494f538f8e8a4e362c08725253d4e2e320867ca713149c399524da49a136c26c918ca70f15e42c388791196232438f877aa70b1c1c3985383839e059c2c1831301b207140d181a52646063490d810ea703073c0b385830626036408b81c500ee01fc0d1843ea6ff073c0b385830a8a03640e252d18b06103424e92d0899f146c267537d82fe20e28c9c58301ca464a260c4af09814dee2c185710a42074c2cc44cb89960fcc33e53798afa12ac2ca53778266494296ec3a325a64b729bad2371041109e2018426a6e707748d75371824e4dbe28c92f6a6db0e8c9ac52478ace491a9b5c37f05e60f029b4c1ed06bd4d9e39b86010a094d963928732a6c70f8c211524b8af6492c8bf5361827606ba9afd32703214d361af934d06c14d7609d92468f33001c43b8798a6b70dfc1e053598ac2066497ac57b25e9133e38984cea6af056c0bd5355874e0ef29a9d2d310f145e62bd83a922f14d461218df2a69f12bc09384c28fab21ec46087d503614d36024820a90bf220c42f484b8f8e05fe465884a82ef05fc26d8176a68b16049a2534b8a7614b40d7534982f64ba441152f789664bda9a3c4db09b20dda9a2c6990f1122a645588a8a46713c491953438e4e1874397534182be4bb299fc127032e06ba99ec7070eda4cf439952f78e0a4bda989c50d2625133e2598573099d4cee0b38583039e07140c9818f019e4cea8c8d0670486464299ec6710cd64b9a99dc13f26454ce64408883104a0f0a99bc133035d48be2bd922ea66b12cc2675333a4ca2082998c56d02624bfc95d817aa31b15e48c652738af249ca997c14b028600923b9c5730ee54c362ba855f0e7a4c32996c7db11062312995c15b24a146368c681bca653146c0c75327824e06ba992c08923454c2e2be930aa64701fc03b8024a6430c9c1ea531f895e0f8c25f48159196205298ec69d0e51218e465886309cd1ca6394872b0b894c6e29d9278a63315f4252851d0b29209e4148826a62f2344428c8ab10a14c5638985730edd4c4e099817aa5cb15ec1d492e4a6230e441ea530f8d121af2986c77b250e162a985c4ab0b35133e0a484cea6130d1c0bc45878a1e12542c353078c0618e2982c4a308f94c0e39e9278a603189c97d85c4a5ff04c40d752fd87c63f9a97dc66b0e921daa97cc5e304114b9639e92e522f14bde2b984cea553232c464927ca4ef158493b47df903e209446588830fbe220495481bca41312cc90452f5a4ee056c44281bd0fd320a43f452f39f8a3f7c1a28f68a5e315543b752ef86e6205e45b8816a5db)) (q (ReplayFast.packedGroup 6 0x4e4e5fe81e129c94a569c9887882af4a54a66415182ae00340a854f782662302a7ac5230c6210d2928c15f0dde49429dec7250f0e4ef43c554f3a47a1cc2a70c56729c245eaa78c50b281553be0998567075222e2a76c6e9117d53ae2ee876c8d87183417586c2a9d3039423f54e78e7a498aa11d4230c2d5396a728bfd03aa2ca28f7c64723dd53966028aa11416301ca71c1330ace49dca70c87b246e4e7aa6fc49f29bb1a6c36d525186fa4942a6dc13729b30df40bd54d7a85621e2a6ac04107fd534e1ef8556a9a31a643c554cf87420f32a66c55b0b11532e34b8476a9934a548bd54c7832a1dfaa62c3ad0d461e2aa61c5fd25b153063c3878b26ca1cdc3a6874b0bfa177c2e254bfa36a4f1240bc819102e1f9c467931aa97b011410754bb842a095aa5cc5e50c821712a5bc3ad0f0d52d68df83eca96718dc39b54b186120f32a57c65d154952b63018009043152ae11990caa95320d43f954a7a59e4b243b581472475529609d9338a94706640de4415882a1412a50c3e322c5527e09d8f46a81312fca048464a93b158c8ca9409097d212642488d2a9370584981871f106e233a271d1b502fe138c0dd54998bd60fdaa4bd39f292b46642c55493a58e162aa48c67107f5523e2068476a7ff21ec91b926527fd523629b8460a9174b1c2c654898d2e1e12a43c4411039521602383f8a907140c0c754818c664e12a3fc527260151f62f583fca8f7100c9e854798a4e51de3198736a80f156c284848f07c6501aa06d40d098551d63928736a8e71a6c44c5471a52a1622a37c087031551b63a2946b8e4a1e12a34c4ed0a020642a00c71f280146f634491bca8cf18bc2e254658a4e0642a31c5ef07fd51862818192a8bf214443f545d82ce064a271c4e308d9516e24293d0a8b30e843c354578d0a1e32a2ac6a10d3a48e2a29c5dd2715514691b81aca89f4bac9e6544d89fe11faa25c85111a21dfa92fc3e30ac6497c2605449808e0fea3e0c57902be1c7c3e088d30ef1511e34d8476a62f11ac98b8778a88b1e6c46354438a06071aa20c6330e614f7e9ef84c2a87f159409b86ef098550f638292c8a877211c3ec52b38e8a4acaa1cc6370c5e0feaa1bc8cf02be20da9a7c6e9269d50d639e8778a86713fc39b54318a721172a17c5370ef150b629d877aa85746d4942931ba63645e2231c53908c550a600d814ca4bb497425f541b8752506c93c52358dd248d223ac64b08ea112aa13c40d08f14d0e9a1939b0edd5096201846ca84721b4446542180820fe2a0fc5e50e69507604d80c4a83315c4a0c541b91a61f9c0df54198a3e1652a0bc0dd08f5505606e8116a827056c0cc81baa343468425f54118ac2162c0cc8879236a06eaa07c08b0a4618dc9dc540d8c3621ec2c5540b87c6130422d9409908e2172a03c4c10c3621ec2c453398ac60f8c99c84c09077108c41d845aa80b04840e2540382d60092a00c73d0ef54ffe9a58754a7fb036408753fb87624efa9e5c5230c6e4f2c21d53f980ca05e29fbc7190c1a1cd29fac5eb07f54fce28f859ca7e347ec6f753ef8b9e37ba9f6c5892342130a092c16b02494fae4318856a7d3134c8e48364a7cf15ac099931307c64c129f2c7990b514f8e2f083faa7c31aa423553dfa49e05e2456c0ef010222b29eec09f01894f6e32e86bca7b3203417a53d78c9a09d29eac04d0bde083a9e9c7450f094f46220846aa79f48dc45053cd8ac24f0a9e5c4ff0e694f2696492cf02960fea9e3c45b0a6e1d5a9d9d2c92757012c1fd5305a49e130297fc68908d54bb631b8438a5bf17841fb52b587424efa94ec7930f61474628c91d0a4b70e0c9d95257808248ee2f383faa44700f402084cca40b049c26851dd8bca179c39784ff086947462b78594a37b1c7c3bc51b1890e19748d4c45b08d605fc421519f8df648ea8cdc51b2755132e25984ca9be3149c9ae48cb8abe496a460c57525d922ee2ba92de917315ec91148b78ace4a723efc5750fbd22d619d91dc915b160c8d448ab895e467a452c5752335228e2ad925690b315ec42c48a18ada4bfa3c8c2830f2122662bf930483f3176c0fc48958b064ad2134c1e704d122262e99204910f089c6f8434d869a46f2441c22f236121de0f491d08b1f15d42c7432983d60ca2109c1e7042509960f4826484d707a4135426783d2099a136c1e904d90fb61eb83ec87df0f5c1f743eb87ae0faa1f8c3d707e111b62bb846c898712bc26144bf895e12fa262c4af098916362ba858c8ef715e43bd41bb8af606ea0dfc57b037d1df62bc877c8ef315e43bc47818af21e02238c57708e111ae2bb846a88df15dc23741fb83ca07ea0fbc1e503ed1f0644187c08fb7220c3ed4793916a1e4a3d3c8b50f4d21b645d886c90eb22ec456482d917620b23f6c8bb0fd921a645d8898908f22ac4234837916e20da433c8c110cd0476460811c908b2304422481d919621a2205c81d081521ce40e88a490e3207444a4855903a215241ac81d10691ef643b87bc8f5321dc3d4481b9146206a3e1c8a30f851e3e45c878e90df22e445047b791721eda2d4c8890b5121b644385a88a7b21d429e486b90e614f2434c86f0a79219e438853c89cf21a4273486590da139a41bc86709cd1f0643584e68f3b2194273440b906e102a08ec7c10239001e3ce80068f271e4c00345878aea) (q (ReplayFast.packedGroup 6 0x59660838d48acaf18ec334518788d2461ab2ad4ff05f5594e027806eaca3042436d564f809e01aa0cac1950f0159360f982152b96170c012564b8a1e32aab24c3a50b02160c1d18b5aac8f54ac05b56458ac2143cac956438f6602dab20cda92c7f16042c183b2ac7b0ea45a5563b82e2078ab17c0512c5d58e604b826aac6f18fc13556358d6217cc30a563380a658bab18c053042558be2fb8212ac5b18fcb01562b8c7e5862b14c0530bea084ab13c1990ac206b2b12c3550322078ab11c7370e66187495054cd8a125332b10c71f0a124c32b0fcbc7178612145e0561d8c2a586e43887fcac33025cb01d60305e9585e01981f6ac2b14842cc43718a4e1cda1b7c37109ca0dbab09c03507da46fc05c561184f2583e0168deeaad717ccab5560d81265812ab5c5cf2ad6582e0198deeac1347241fd804104c1581e21791c8ac0b18fc17c9603a9fe09aab00c0532c0146e617c91b9017558062fa91d385f2474c10955ff8b3e168c33455fd80de57ee41a87aaabf3024c135554b8756552a460c13107122302afbc59d02160f52afac403091211b2aa5c1d52a9557ce18781db07953396281878505b21e1a66fcce519be122467855f186860ce480c55efabde0d0c19c902aabdf40dc19e90f299bb124c246849519b93396242848f19c9447e32086789e9f3d3c8288343223d50f628c8573287950262859408a83f1774a0f55ed8a1e12242c455eb8242028c012558d8a1e5632af4c50f0b1d579e24686892bca1de426c84e10b12517c23555e591a2234c42892c708d6135c2c4544b8d124bfc38f944aabc7146c03f814703195786946858aabbf3a3480e828b21a5577631787349ff301042f0843107f53fce32385e9052a19f27d7cff91f5e1adc7f955db8526576602280c4abaf0a54acf55d5915221fa00ec00f003a0312ad2c5e70bd61db26facdf5046a08a41208de69beb569411d82231be9574eae990d4ab4b56946f455d3a0920a1475955d1a142410c13c90d0ab9f410c756828521a156feadf90489d57410413f8eaaab9b0d94ae5c123066556e6ae595b91cf60a0473055b9850656e2ae5ceaf208a09fc85155c981d6041423c55c7844608a480e55c5803e004406255c38bd2082a18ac31507994fb628493ecab8307440e341578a12055aadfceb304fe429aadec1df272156ee2f68208ab730a2c80750ed8c9a484a85fd0bf21960cec19c833721da3c9ca8e9024ab6f48dc0d555b58faa1622ad9c1ed03e2405a82ace6920aa0a2481155b1867e3d72ad7d0251cd60a2482b55ad9fa256ae19b8f76ab53462c2ab55a786da41baad2c22f1ffd3dae7e383371ed543d612882069e5f3cbc87a90b904f240aa87ac27d05024062816c01b02a93cbe847907d050e402a77ed0f51e5e40b41a38efc9e5f0d141a18f2ea1eb43d47948349204d568ead18e5d04f23a22ad1c27f04f64062ad0ce7720fa0a14805559f8bd20822acec04302a906d62b580b5036506ae0d5852f0369566e2b986710e1e1daaaccc55d0b11565e2ae84930b115656024804d0999564ea6b858aab23438c0818e9686eb079c0f5837497f32fe432f865d17e52fe6626866117f1542ea85887aab1f188434a86daab1b157c2c4558b87424f12a28d4510fc156260e585530a0211fa424c4410d1211844248778ab074b24ac192ceab0f3f643588fdcab0b4b3c96481232b07012c0a654c78752531c9ca5581895218d421e557f8fce4e52abec50102da11e4abdc449004955e628b843caaef010c02384ccaae3558cab85575a7361dc2ab9c85109cd55c697c9563039607240b6843e8e531ca43c5556f81a2035c0125507808a541aa27d44f26254c7696c87898f0e4c743c4556d8a22162aab5c6152ad321c43f9554783aa551aa64c16103320ea4a6481bcaacf13c4280843aaa4f022ca9355658e3e4c32ab1c1a302d6071aab0c6ef114550362ad940caabf52a41f6412583460492aaec15b29f1556e30a955980de555e3d48892aaab057ca7c55538346155aaa8c44108dd553e33a8770aa9b15443c4540b8d121dfaa01c16d28054bfe248844108064bfa9f0c49108824f84a05554b81b20722aa4c1330a1a06648c755478756551606c81caa887510c2cc84ef09e24b6aa21c5450a860ebca219543875e1e1aaa0c1311ded54fe1d581caaa7b1474253859caa7704cc77b53778ace057c9bb553983322ffaa9bc0e5039154d61f18feaa7d7100c9f55251826e4942a99c5bd0cf954c62258556aa5f0eb43c554098ac60f8ca045261a4c2130aa96c74d0f1954ae32887b0aa5319943ab55278c6a12a421c5521aa4254a4a939080aa5309e41428e7aaa4f09fc7465521a03a5484807552584f20a1c85155238502434aa90c27b1cc1547e08f816eaa3b0124a8dc5ed041d4cae2ad932aaa3319d4156518f82b6463c5ff551780960ffaa8ac52d0b154a1e3bf92870b11180630085ff0a095436a868478aa27156c26155118922497aa87c5090a1a142c524550d85ba11daa85c84508c153ae2ef94eaaa13454c87c833f20914a5694a8588aa0f17a4154820eaa0b0f8c26052518aca4942a81c09704c9540624f859aa5df107c7f548cf8e3e4bbc46754ff900220229cfc561273d53f61d1816111760ef2a7dc37d266153e609888c0a9cb1c443b652b78e4a4adaa6cc13129b1) (ReplayFast.packedGroup 6 0x11960f681f10555117e22f852b08c95c4e1d48c9eae23085c2e2570f81ae0854171570d83fa0aaa9f4c71327d14f8e21693e2ae1717a410657058c8e19e218ec31d07a930763328c1c9f9b5c147e65709855219fab83c5ed053a35a2b82cef302e63782893c29f0cfd448686291210d62449a796c3371e595c0e2758556ae0316bc2de8678adff0c0c1e556fd81ba55eab7dc4852b315be62f4820ea31f0ea48c756f781ba46aab7ac7f908715bce2f6820cade3104c23f56ef8e8a1dc2b76c4a30d36505ab75c0a505cd038e0718024add322f49429302adcf07d482456e5863a0f32b71c66d0b895b861d694d0837706ec063847eaa2f179ca8b40d3881a034ab6fc3e322c1468624783e323421622a96d11f2a5a19e2b6ec30307995b6e3328752a7d34b3c28b93e8adb307b41ae52fd891e4bf2265c51709955b5e911818cadab0e945ad5281874e48bc29d9272a31f057c0bd918f0f8e14ec94056d38eae5236296948cada319743a956cf84ea16b410756cd87ba12d428250e1a1c2121457156cb8182030c01250e18906123c57e50ad89d213dc0c65083a1060a2413d90aca10743841419082ad9313a427b818ea90713bca4156c782d2018a898c3130946505279ecf3d225a12f489856c5887a10dcb61c5e107fd4976257856310cd244648789110049196e92e842280eb0524a37407380e6000403a43e58922196c1f2845aad830d941ae86e306654ace9c884ef25655afe06e9427893a509ab5ec65d0cca2cca23ec0dd0d4611f2b5dc689090e1afab5cc4a10b2e13b427884790aa60712a82c5632a0958061149600ac7b1584ac954d982be5362a88c50b2a21029e2a080a6a8370584a0d525f8a16497a99cc50b267147762ee91dc851f191c1475611874a58f266fc27b2bf1337666e8cde862b0e3c18a53ed8ab64fb2a91c2332c2112c613c9522823b12c408e440b87b2102ab57c5812d5d5ade1c896aa87fb17ac1fe55c182ce5702aedc09f2bb543d601f90f4a87f147c9b241f98a1a50fa0f2c1e503f1222601a8888869b07cc1a655c38a2a570aadec5212b79510e0ec9442aa3b0d6ca8e54e182765382926c73d074e4932abdc47d08f6104cabd56b583be49d223ac489080611aa053c0a708e946a622091a8a36311042b491b0ad674bdc29d9262ad63073c0b3819325224c8aafac4412be95abe25a83dd0a4e1c9428256ad875a4efab55c7070ed95aa60438638a4c31bbc93056a7a742130a424c48710915a9628a856f25915a8e1ef83dd09425a8606e8478ad3f0c6c1c783d4ad3b0e841e9569b8e4a0dc2b4cc3ad07a53ce639e898c9e0f3bf479c83371e0d5a06128820a9beb15543b848879bea5a044439005046637f2b4bc3db07ba149421d5695aace468a755ceab213d5a4e3bd969189ca06f2b47c3932d1b0c6c1ea568b866e5a26b439097050e41fab43c27905024312b42c55d090a1104a8594cca997128ca6556839d163a8c13e8e78a9970f7c1ee94caad0337d4704901f0442419aa7ac3db07ba53d23eac55b0faa5332b3fc253269959f61298d74ace31464266415782ae06f2b36c0b503550a3e147867caccb04ec2b39224acbf1c1cb2cc52726c911260fe835e81a7034c2248478ac93447c33c86430f09590691b926526961d629f0c4030ad6144c1f1813309824ce442b817f27c158fe342860d0da9570e2b784cc87fb13241fe551faa3e047c004814ca8cf1894a3348b78a1a22da324c5fd0c921712a6bc51f0eb71c94a6047538ea614b43ad52f58cbe1afa8e9cc0d25ca302a6dcc08d0c6e09826d5d4d70b193656296853b25e9364e1d095649a3735cc68d8d649b13011c2f383fe9ab701e4a5d4d578d2a1a442e2495d84a6082a490c2d904bd236e47a88db12424d644ae4d4d80a6474a441c1e711053526915877e9a8b22ec1e04951876a16042c183b312a134c60f882750b7e009268dc2791aad346602295c292a3365468d83352c92364c0b88d4506aa0d640a48db91b12356c6a68dab1a9203ec0748d191a6200b44a84dab8b8e176c2ec8dab008e0ffa6a6d6711a99364e1da857d0b06078cb204d758bc635a6022820a9a9b356c6ba82372cb234626a2c4fd09d659b40c74d439a8635341438d449a37346c1da963f1b2534ce6b782891b21346e6a783b51a66346c07a963f1a6134ce68d8d4f1ad203d469956419b720ed4b328d489b2b0ed46ca563b8dc20ca28e6cd29239a355ab12c235050a2e7a6cad6651b2947361428d729ac30d643994d1b876a353cb1f8d1a92a335840fd494f92a2253c9914db78bc636da6dcc5830b020ed41d94db784aa36c601f820a9a5f093cb2f4d1b9a5e346c6c9cda91ad335dc1db8d929ac3013cb1287f09a37041c6d28d611b2600cc1da9641066a346c11b804f2c7601ac3d287ed2c2e07ec145827f0b8e173c2ec8db71ad236c46dc86470d9e4732b1dc57d0b0658eab12c7a900d535866b083b50afa13f42c184eb2c4959ee3d487f0acf318e4b3bc5b50cf959d63db80caac1b09ecb0656738c0a0862af3c4410e7a579ab38cd890462356ab37c3832a9159b607d8190acd7180c10c566980b6016417156419b4a0e3cb329640accf2d8c1f18b5caccb16042c196492cc758f46395641871e5902b30c7eb238a482a3c8c5d30f21597e301965d80b60862b2dc63d04d5)))) (q (q (ReplayFast.packedGroup 6 0x6124aef82851d5d612614582871d19603e822980f2bbd611ec23823504623f2ac23cfab04723e8ac22c6070829610e3a292b0b0831c7c1bb583f9aae1b52c1ec13111715aae1ca96aa89af135c23554878aee1574a43583b8ae61d143b54f5d9eba44ac1a1905ab07304840a65837896612dc38b416d81b20c140e68113230a05b4b65542f88e211bc270942ead73036cb5c81d70a82151423c8501038960d60b381d3039560ce006800b052209d42de832eb06300a42e48459305f107c1f64e35827638d2c16c3a302c206642c9582b89564fca99dd33b03465ac2c14c72528f1498e2859262b04f0e9c1c383bcb04b0e8494c58238ac2162a316c133117106ee0ac85010375188e316862325b16086639868918dd607e2af858cb03b0e8cb6a56b983ae5ae2053c553014d477629191dca68b0eb49a255138a12544a25fc509097d5cce2549732aa0b142ca8254a78ae6529ab20c56d2c8149362af924cac9b048cb26494f810e253a85fc335217d57de0f095f6aafb05acabe54fb82be53eaa52c50b2949526e2bc949aa7cf14349f353df8a1a4f7a9f0c48727c15b8639296e0a89b51343c5581b8c461cbabf6c55f2fd950ce2769432aff70584bfd581986f20ef2bbcd7791109605e1bc9280a6570df49955815826e4fb2c09c37929f95db6246976cad2346d4942877d0efe14ecb485515a50a4b3245dc5ed0e2d137e1d3881f104a22ec94292c72a2a137ac08c73d06f249c2c07c2891cc160363938736a4c3157c2849260b017178c024820eb013085c12f5807a5d605e2c02c73d0ead4c26984817cb00712e425b832eb00314441c094fcaffb1f1c97491b510fa5ff2bfbc06527955f8618997f6af9b5f84be68caeafc31254bf04d5b8616356abffd2c70fce5ff6ab6852f17fd4636288815b07521c7cac98d950a5e4632bfdc71f23195fe63188438afef55bc089525b80d2496a0dfc15b037d5fd6288976e88fb127423e54d38bd207f433e40d3893a034a314c62929a55fce29295670321534e30f85c4896b12d4a69572bae5621e2bf8c6512c155b660f996d8afdf157cbb797eda32e1d5a3e1c7c3106112fe2ad84beafd7197c3ab40e3811a469206fc0df01c51afe34286beafd320b444657e78c6a226abf2c10302021b72995c13726555f8e2069472af9b1254be6578786165e1ab13c561292a589abf0c48d19515f7e3d880baafbb06649e257db83ea40eaa4bc561292d51862779460afb31a2456a57d78266130abeac133273d5ebe05797aeafa7003c010814cae3f0e54b8f484f889e497241bc49125fe1a242208403109e4c5c2998836afa34b3c269851723915f3e24a8493194d5f362448cc2af970ea463957c99eee08747c557c7a4e65eb6bd683bcaf8b01240aa4a0f941e3f826a7cd4f0aad283e1788395141d5f0eb65810e87fb012c1fe57c185e20efabdfc28b1f595ee624a97b8af7b12542c757bb84be095c315820eaf7321e4af457b790e61ff29fac4cd27ea4b3aa2dc4032bd221e40bf945aaf6b524c41257b3874e2b3abd8c161074606fa993d327259d5ebe0878119018e120423657ad904248dc9a557aba6a645ea985c57126155ea63899208af4f089cb1752bd8ace4c4c09992bc88fb103423e57a5957a04dc58447738e261dca9f4c57327d151ce06e9472af47150c3c357a1919a4c0abcfc87b246e4e7abcec4030906109202ec05d04315e6e2f385e525915e662488fe6af2f0c145fe579585ca5e4e137932eaf2307f418b82b4af1f150c94f543baf1a5df4a1d948caf1b15b4bc6573389fe13bc31a9732af1b1994bbe932d0ead5e2eb6582aaaf132fe47fd5787aade043abc2c6552d060a0c144907eae8f1594ba348bf917e2332bc1c1150232034402c8024a6eb0efc9ba81b083f700b40fd4b07960e2bac1f18af6aea331ecba88c84af0306bc9ba83be810b02140a2818aaeff4dd4bbec56b016a06c2bbdc0772d96045260ec65d18395de641383beaeef0bc41e157758cbe1d4aba6cae509062beab69c3a32e754ab622d974d0ea1164e95681bc893f164c34b849f0a82150c23b84ff0f091f663ec87dd108e231cb69547b890651eabb9c4a70d055dc62908596aedf157c2c5576d85e24bd2bb5c3b507323f82bb4d74d0ea54f1e2b493c6aecf12a436e57659f6637941198f76aec70bcc1e1576183fa0982bafc5e707ed5d761d98fe4aeb715a4a9447118e221c042e2511b87c6446a9b1c49126c55d668da917ea4131454904449b8a3a103424d8436a3ff0f748ff5757a4ca1d4abaac5152aee5c6aba9c7af0f495d461f18c96aa030c045fe45938d2e127ca8085930b295d3e3478784ae9b0f8437496a4ae970f8422d574989421a0aba3c13724c15d1613c9048ae871cf4639574182c248bab9fc44124b95cf644180510c115cee1de922f2e73208429d92e290231fdc4088328ae6f1e643fd5735893a46aab99c08b08791376220817f103a13749e8573180d205f2877c0452de540c681890ef067a3ccab97c60704315cb616c847eae574a143bf5729809a518aab9d2ff080655ca435c441080620dc4355727ab4a0fdab92c0490419505624e9414ae470124b7c5721824e5c7e0fe8364ab9b57341af571d8b66170433e571b8a2a48249fa95c2ae3310bc91183faaa6716bca9957178156155ab8ac64704e9) (ReplayFast.packedGroup 6 0x1e3c08d91bb1f7d65161418ee71f2a3e647c88f79083e60c40b98051106a1eac0385943843609dc71699291ca639346dd98e3048a174c7288e411c92107c2fa805102e601c43d287ab328320b443883ed0cc21852c98d9311c9564fe25e8feaa42f1b3c90b593d8bea63c2444cee71f1e3e4425e88b5111137866f082831ba55a0601f9680aab33e7c13f8f768b8f09dc40783550b8e17a4aac593bac36185ac9cc7a3326f4764441555984ee638c0148049040e086c12298d905063fc4c998f870bea0144aac8616b1b33e6c7cc8f951ef260c420f85f531b164d6a1c8730b2673fc420f8fe8b2633f6c1418f92b25f64bc72182791c7d64be142827b1ec15fa6bf48618b25b0d5ca8d592bb2560a241418f8cb2573e6c13d8facb2533914729827d1c85649e04397aeb24b0ef44119923a5d24afaa7cc38729f1648644d84d0ad230e9cb4854a9a9520792c8fc4d902f96446c889504aa930e8c1c09548af5f149c0c9519588061104bd79194b23b0c84043810ea85f50bca66591b8e4a62f439755298ada54a2c8cc1330981645e2b9936f0e0a50f43b5804b247564561d39358ae575cac93b5913816a5a120aec04f02ba05e2c88c85702fe51eac87c1e1235964362b785150e1a5a94c7b93c8a4470364ab895772446043a9d1d3a30ead642e18d81d507955d6ebbe853b2eb555362b397d6a89b5534a2656ff871e5bfa0d6c567026606b2c84c63731e5641e28f81d90b3964163929206b20707649c859018ae6155a926c19924994cb69969398b1ff4f8c39858fd8a4e4ceaad4c73127121834ad458fb861e0f4a99ac70d266953061d68527298163e60438190b1ef178439758f582ca4a5a5ffc199299e2ffac79c52308795c962f69724af471c94bd191acb05f1734c174269a3b247148db85a304d163c6109961b0c2537160178dc4b1df177433c58ed876203943c685510aaa11fc28081ccaeeb123ca6651a3811a468ab53c165027e4a5aad4d48328c2049c032925eaa4b02ac32395a8a51b4a3493b517d8a2249dc43e92e929b11b0e1c896b70e620f5432a86c2a29b142c2b296a72ee9441619b9104a1b72cec1f18b40a1b31d2c19950d7a1ae436c35490d8a29345247b15009850640228a4cf8d04fe39120fdc5d903f545060f781f105c54076272922e8a53057ca6c81310f8e1f2443192370a6a14a40d7500fa01e45f489e86a9227d403e8a091490d6a4532258d00f2a4a12c4840500fa03a411413e900eb1d714642b985feb1d3444c824821f20e950160b381932d6203c4a0258e7834a0712c72c00d0665638e1298880a9cb19c4a7258e186e2177cb2c58df86f248c2b7ac4a90c625bd444353618ace4d82c6ec5272965636e2b092248b9700ac2e5841f097a0fbcc6cd7e90c2d635e14d90f4b1ab1754145960ab1a705fc94293d131a313843bc4c198cca197460c58cf8a224c32bf5c56d2fd56336249858c80b301640e558cb8ada60f2c64d115078a432a99ec52726794b061c092c0ad5719d4b5558c7af6a0efaa49c4d929256316942927eb1871cf4c5d58c1870e04c4c5fc71f074a5f1ac5ed23d0e9651aaa8ac3852ec55156392945527a550bea178878a85b5454a0044df903e137c3ef928509b250b22ffc76f0e621ccc2ff939ab1770e0493858b983325df4969d2d30fa562de91b977cb16b1444a6c58b38e1656662ee8730a90f1214acc948710f162c606c81ccb15f0bdc40587952c6562b6392878ab1573bbc7ef83471f891bde2eb86f6ac7318f4b1c58a988a610741f658a78a4216728f0c2770cf91bde25e91fd23c21bda3cbc4bd0f2e47f224cc6ab08d21262c52c33d06823dd2c51c60300bf018410c805f0a096286716813d1c8d627e14a8db6b13b1ab4b2b589b8d56595ab3dc02f2cf601bac4cc0972416032c3de8804b12f3f847f29895878a3eca95fc381257d624e0eb953cb123129c28e8594b11f0774b0a5537875654dac46c3a92895622e0b381932d6203ccc44c1a303894b8e32e856d0e7a4bfc971884cae33077cb0a56b989425ae23bac18b2e321a0a37ac2a51ae904f608d84bd0dc204f43ba86f48f8704f43e183f09e633cc41a1833d21ed3cc679d83371e61621e19e8fc2b10b41247a3833d21f1620e70e841f22756206223847eb0ff1ac435b9170b0fb04840d34af18ab615742b08af0b0f7066494c587983da07bc12b567bacf60792679c56b0ada33cac3bd23710f61632a85c5692a1561d63fc820d0bc610eac39c1db0112062aa85c441090a1974a85858cb093075c8d75847b08e6122c38d5fb07d961beb8582b1040d4b6e0e881670e4a4b6a02cc5270326063c02c803d2bd561b67c5836d1f8561ae01f98698bc60832c33d46f010e203c12b5865897212cc0aa586387560f4a8b2d16521ca1abc87151658d661ac48b2553f82ce0744a9f56d78a36051cb6b58618dc60cb2c2fc1672a8d61760b39291038a045c0d19322ae4b0d6cb92585b809e6166014806eb0af17242fa84210d6a1852c07c5cd11060fb441687f6abbf577cc0756ebadd609d299ac51b266961560ef93928c9f193c13a542f82fe4a14a1758538aca18b234bc69728d961461a5829130660cbc00d96ceb09f08d4b05584d812202eac25c05b048e023a81ad01b206a08a480058499ec63d9c11f8f6e9dff3bfc1a09038abbf)) (q (ReplayFast.packedGroup 6 0x1e5e13b8db71f5603f472846f59f0e3dda308c3691dc9172e1b4824a8b4b520c1b841e98f8a287201bc0370836107c2e3828303d216946dd810b1c9d169607e81051bb907a601b841b083e171c141827d1c8a375407f8fa8806f3f842e3828304fa3e1c13b85a503d23d8c722804523b664b419a83551f6200dc77441e98b4a3f842e3863d03d209dc2e58797008a476cb83820b066a0d541a585ab0dea597430887f71f820da47e747f78ba60f5c01b8eeb1dda1b842fa822d28451bd62e58fe10b4a1e5c8ed834b06aa0cd4b8387f71bb21bd46f147f78b963f842d2879723b60d5419a97070fee185c30847f78b4a172c3cb97071fc2476c1a582bf0fee3f8c7e083671f9d1fde2d285cb0f2e5c1c7f091db066a0d541a587f70ba61bd445a8fb510561f463e88fcc8fef3bd437a8eec8f2f171c7f085a50b96174c141865504ee1e5c6f0820731ae082472a8009009236ec2d58e2d116a20ac8ec8883043239023cbc33506aa0d5c71680371ca91bd601b8dcb1dd61b8437a46119dca00dc7c445cb8b8e0a0c7c38e3f0b963d7c3cb82c31ee6184422981051ed918462e9861107d91e5e01787968c2317cc35488330c21172e7c385cb1b9e185e11786f68b973e1c2e38283111116962e382831f0e169401786170b9638fc3cbc0fd1b9d172e30b824b0bea086c2e9828304fa09442e587968c2f086c2e9828304fa3d8c6ea824710623dec2fa85cbb27646da2d2cfe10b8e0a0c13e8f8704ee172c2d285f50c2e3d8c7228f7b008a091cc968fa31baa3ec437a8335068e0ceca5e8ee90fee3e8230bc5cb0bea16947f085c705063e1c13b824b0c2e09147bf8e41008a64b47c486f5066a0d1c19d94bd1dca3df43fbc5af1cc9185e7c385cb0bea17cc3fe45cb84363f842e985c7050609f47c382770fee22c47b18e45106201143cb992d1f62172c30b8ee9111a0d5461e48b18fee22c42e3828313fa091472080eb1d8927f67c387f711623b0c1608f5e8fef086c3fb85c71f0e46dc4fe88930f523724b29824a9b93086c2e3827d1f0e3d8c7bd82472ca637524fec21b0ba6185a3fecf5f05863dca125c24b1ba209146e7424b849609447af47f78ba61fdcca087fc9163086c37b85c7050609f47c3879710620944444c0fd1c7d20c672280e71d911e5e6ea8dbb01d6372237bc5f5083e00bc2e9980f11061984b0e4037806e174c45a86f70f2e20cc32f85a50c23224c30846f58ba600bc12186f507da199433086f123d6186237ac831106622c444986f10cbe18622e3cf910dea3e542e985c7082e3e1c7b0865504ee27f47218f9d1f2622241038209009200fc2f18ee71ba65a547cc8347048605cc4fb4e4384ee37842f6888904160114c9849fd9f26086c37a8f950ba6171c20b8f871ec2195413b888913fa3784c7198d7048a3e747cc8dd31ef217d4c6c86170b96390c4468ee7008a30f24fecf871ec21bd47ca85d30b8e105c444821b0caa09dcc958f8d32520114c968f9d297a178c7cc86b70c32223441688b51dce43d40458dd2916b00dc8fe4889916a0d5401b8ee68deb3e1c7b082770bde013444d820f1f2222246e982470dea3de2444cf911f0e3d8413b85ef1136086c2e3841711123de412282491f1a3e6435b8f930c32203c4498ee70f5205cc03948899f0e3d8402682770bde083c37ac3691f1e0d2c7c945c79f0e3d847cb86f51f0e3d844fe82531f3209147bc85f51112172410d86551f26374c20f802f07c209dc45a8de11f3a5fa402485c70c2e390c4468c3d905a43d245ac35506ae3b9c7ce88b523f927f637a8f871ec2195413b889b1f2a174c4fe8f990bc6638c6ba820b3262390c024835708b23b9c7ce88b523cd27f67c38f6104ee27f4024820706aa3e4a4fec8891ba63e1c7b0827711363e5420f802f0ba61bd432a8ee713fa64c4721845930623b1c00688b52b7608247ce85af187a0d041978f8eafd33b9c6e98f91031605cc1a38a16916b0d5c45a4ec791363e54103992d116b3e7425e88b493fb226c7ca85d3008a5c1c1038f9d097a47f47c988b586963e3c45a8f908deb22246e98f871ec2195413b992b1f1a64a40228f931d8e1bd444d82071f323e541aa841f04823b9c7c8818b02e627f2763c2771f0e3d8432a992b325201147c68f93325a3e742e888891ba6086c763880f06aa178c2f78f991f2a107c35b97e921eb00bc20f83ef0976055400d921a9d8f3e1c7b088891ba63b9c7638f97a3923e52763c21b04ee3e1c7b08655325664a40228f93325a3e742e884bd1d8e20d43d58f9102e622d40398f8f083e0d2c7cc85e329793b1e01582771f0e3d8432a992b325201147c9992d1f3a17448fe91e7083e19947cc85e3041e3e4419a834b02e604f47c748899f0e3d8432a82771b6e3e642e4888932563e34c9486b71f263e5c10d82471ef217d4309888b23b258c40738ec69f2f09dc01f992d1f3a64acc948db71f32226c1038f95066a0d2c1aa8f8f1dce1b8401b8797083603fc7cb48899f0e3d8413b8db71f32172432a90f52d0217b42f78f9d1f2a03f4c988e4306960d54444563b8bea014cc785307849a4c1a7f4c5f500a263c27e6c11b2c753e1e1408f9e9bc309dcadd951d0bda546ca5e821b004e013401f994332563784c718245328a3e6c7798fe932663f347c381e901260f5c02880710f46) (q (ReplayFast.packedGroup 6 0x43d298cc1331e8d1fbe04181188ccf18ec2ea86670fde583a6fac5451be94b56aca9868a5a30a6c6f152af8ae64b22949c00b001a069a910d8b710f548563779814a3fb19ccb7151eb8ae2165208dc63b023500063d987bd0176000406451e780920d5410341fb868a07ea8f2c74f073546c620183e32361466693b813127fd4656148834b2d9d45c616883cc9f0b18f466f46c38e0e1b0a7b9c577088220747c24e799d16397c13c8e7888db100c1f184412f3a4df4236485182924ca240dc81b07b650f2273c5770906100c257856307c61e7443184e7108a20e44288f72a1eb0e4487a481b8a32206a87ac7072d6e5a3c99083d531661cc4a99832112ba41ae9b4934c9e6f57bc79b4ff586f65f6a7f1c3ab1f9b160c06c954b2a8e0c3c7e6854f034a13c4281805f0b6a18147eac27505c93f3606c954b061e0b7c17381a527ad3f0611890689b97059cc934c3d8d12634a597c48d0d1250ba596c3250c661b72595c1c50aa64b4243acc0b10ea2ab60eb926894e72144a3d48759f8207847e0887503ba282a43acc0b14e62ff45958b2d165e2aa41d1857131222a8ca0c84a1154a2a9ca258aad0e8a51b4392868510ea64443838dca965f2cb45fe954918092cb65fe8381165a48c41c0815b155a1c7c9404b2d8a2a2ff461e8aa131be2fba595cc091ebe302a539cc0b0ae229ccc488b2a94e73f040ee89e303c22ff41c0815f14e6302c20b8b2f166a1d14596991727ce2cc2597cbfd0ae22cbc599851f26f12cbe1d2941909422cb4a258b2e9f8349a46054fbd876660747f24fbb880652927dcc21f21853ed6098939e9f630e049464fa98e1a13427d3d19903553e860a484d09f3b12347ccd3530b19205e0b0881730813e5e41392ae9f2b147ca3b4f918e1a4822607d53d181d3dae7b58fb89f1f121c32e873d300a3e263448f87b1a622f27c2c84308c13e0e0b380d903893df6c6288bc9ef7010c96a814e9ef321843cd92be98271514aa54c118d1219748b84c0fa4d260ac6098c110cfe4edc6074f73af3a01948ca479783ae60aa364c7970d913db6374949c9ec318349494f5f89565062772c387026e4d5a252c51f2632129431892890ade1cc427f8ee490e721cca10818a9de312843e14ee9ab2a546a773c1ef03da096261ec5710b2a1c4c61e97a902964b24253923a9dcb10d4c7985eb29a93b268f298448cb7142c1f184830806196a763c73102964f8a762c38126ed3b0e0ef83ad2f4539560cc88b69ca3003cbe9971a9c9b0e84c654e478c62391a724c199273e48840de4e478a4e0dc427f8731086a10f4382870329a9390e13982e29c83400419e906a9c5b3e1411c8f5e9bd71c9c30e87369bc70d5cadd4de18e4e1c8c6efc6dd29721b6a6eece051bee08746f54dd98622618a2f7c573096650f4382936f0e621fd41ed85e100965f4c27d87270e4660e42e2939b0bdd2576ae5833306ca00344ae4dd7acfe0d7a6eac3271ba707541e94dd18ae6146438293009b9f076c9904dcb897604cc3644dc9a5764c4a6ddc02f305d30f6389983a93fb0064011816f2d9922d628c873691671c9429186230e6d22c6836823520c5224639298ad29861e1a444c725298121d62b8851f0ed61cbc36285710a3e1daca29872e90e7012c1fc483183ba60aa415d4910ed51b263648a9e903750f438285732b4a4d0a3fec1cb0392140c2aa9542896b007c01181a709691fde034813324bd1f46acf95bb0ed91e5e09887968f870774c53462d8ace18b23cbc13317e91bd624086da8de712ac8e846c9826e04c4554467ba5d64afa2f7d1d70ed5172e2ee86c50cf5171e32086c90cf90e36023920284971784a2440379f0e3ddc01b85c7050609f43cb824b1f4e393413b8045325a59f4398424b8f2e171c13e8f8704ee17bc026889b101e083cc9683350696092c7d18fb11dd23e842e886e10b963ea41c68fab04921bca1c6c5d104361ad41c68dd5048e1bce1b48f7a871b1b8421081730c322234448887510361bc41c6874f2429172e02682770bde083c19a889b04364724a319607082e12ec6ea86f302e601cc3d488b28497013413b85ef041e0d2c44d8283048a092c2e581051c92391c1b48e408b973f247dd83691f05092e13b889b048a094c2f7804d041e0d2c1258fbd1f960da47c2424b84ee226c12285ef2d020134107834b066a086cc96880f0d6a172c1258ee51f123df421086190fa2222a2e5c21b0dea37642e58dd68deb1bd4c2b4797806e171c13e865504ee64c47ea8fa51f8a17bc44d9681297a086c12982451bb63f647c08051020a3f5c210985711261ea41b48fb7069e3bbc038c173005601c209ec5f502791bd6c9b888a83d317d4117813d8c2a586c8db411b8d5617dc23480cb0d1a21cc3df40379f0e3ddc37a80371fc2171c141827d04ee046c7d58e511f9604f440783550b5e476c1228f851cca0da47de413d84ee0114c968ff51f9600bc03283e11de2062c0b98347097a04f47de834b03d104f625e85d30279046e37a802f1fc2174c2e3828304fa195413b85e3101e1f0cc948e491c5a638c0b9833506ae0d2c72a8e47097a628408d87968f8709dc2f1880f005e174c0228d75297a64b4129833506963e8c7748fb11f4205cc25e813d823604f43cbc6650f851bd601b85c7050609f413b86f50f2e37546dd967d1bbd) (ReplayFast.packedGroup 6 0x3462910d4cb037120de2bc883689bb15dc26e519b8a36529a870c58521c1464628f95f6a2ef158ca78515d8a1e5ef2836c08b2b01419e2b8954ea0c715bcbaa503586aa01240a643f180720fc280fc7270c060dc245ac5ab0b6e1c9c31288b50e2d40162b09470a003059caf195709fff4dbc0938ff182c239227f6ca2302662af27dccde3324138fe2ed955f03c938460238d892af248ea704ce092a566352704c03308ae02ea702c287051238fa6eec227044a37726fed0370512397a6fbce051bee464411f823d1bf937de7028df720c609048364e059c12381411382291c2138167048e05045e430a704c225045a08ac70448b191623ee481a8225045a407a458cfed116208c411c90669fdb40047ff823f20093ee610e82231f713f56c5295b11e113efe10482071f5f16b400582749f573fb422c8fe69eb71754b074ef39de63efc19e8f709e733ebc79c86ad0d623fc279ccfad0d523eaa761cebb22ce0a2c8284c118f6e1eb24fec6a331d926ce1d886a301ca51324d8c0bb00ce4a724d6c52703a251724d5c155004a05a48cd49a583fa095a4bac561233125c691096fa89df13bc9e944cda5920d6c266496d826650324a6c1672e8d245607784368b730cbcc4241b9837216e449548e7ad6a4ffa471c1e1305518260f0953c8b7316e4304897512d6239c4c8990f11fe24549ff89790ace238c28684af033215dc2b8898d1e7225c497b844112c214f43ee81e12d3e5df44ac491591fe06642bb95bd2d6a3ce44bc8971088249743f0939491cf18242dc896b03723b0ca4847e78a1a159c3f0861b285e5f5a2dcc3b50c1206e41d188e707661f9c4c69419095626444ba85bf0b722624352915c8fcf264493f88d30fce57d2473c51f0afa1c944fe961d11fe26348c1856d236a489440f812711ce20c44c448e787464dac4a3853383ba51ba270c56528ed06561d4871f032a4e52204c3b12f4506e60dc8409130213844b59443132113863cb89750b7e16e43bb86a512e2075c93485b10b7e1e5c33c898918222632204c1b912ea102427085330c1249a43cb8989131a15a47c7460983722602299c9750372102427081d7039e23b448a871f074a0e040af853331862442299d31327ce1f1c4d2928528a6502c4e144e189c2075c4d544e193021ddc3cb9269135a26c44d983a511aa209cc6188e726d62532204c971037225d44c893691302238c3cb81d727fe2624a9e88ff12f24f844b641b9837225c4204897513221384783896a89c34da447185110e4a12142ae858307b60f742c48885104e13844b6852328a65b344c48159070245dc032843b078618dc179894689c34da44718511090a15742c48885104e516c3428381077a0e84c56440992ea06e44b8855d07b614cc27086891312514c4b695ed10f24a1420483a528022634a1e953512f110262ae84e1090a073c47183a508111386242855d0882579427098a08a6725d43bb848507b600442df80230b7225ac29998a71e7250f487a897912c2586c4b6945311fe05543528f5a8a6707543448dd91311102638f85770a22057c1c08589252a45dc43c887d110a14cc40a92e9104e218c1bb92bf0782100c20497a70056089c30444e1890a157426c84e10b12517c9e841b992e23f5449589752fba2624242855d0b1a221441387250b0206e44c696ad28da4efc4b58685074262dc291936b13fa53d44a341b98b7e16c43a786790cba12142ae858d10f206e44b59463033223faa31c4850aba518c2c641b982fe1c942bb83ad308a1e1c8ad95510e7606e426e57dd925626444ba848531b13f564958975318a3f54bee58d98aba36aabeed45312e225b44b5850f2df621e48da95f5a30623fa7ead45312da0c9c28789712df621e443d91b502fe48dcafa80c72fba238c47f815b0b7e007c7da94a312c20e847ea83ccafbb0c9cc1d83a12fba23fac62d45312ea1a14c5bc97112da586e287947b02fe586ac53c55d08825794c69877910f213642c458a1874a1dfac35c523087526ce93f89b2abcf1574af358458d0a1a24a978990884f183c2134f5b82763d6ac1dc1db07a560c61c094f6b05f144433d53cfa79e21eabf4c4ab314d4cde2b09336afb7494c3ab56e38ae60f6c00880232dc61332bd4c3af2b8155160e781672a895d660e7932582ce4c92b71d6e3259155161d89544ae8f073caa256e38e260532b4cd25330095a5e13d8e56ad2b429c86a827d229d59feae1951d2d4958762c085710e8a4dec25a54b38a4652ca8d0c50923413c1e1d781d501b21ff26eac3af1ba93bfe97498b49dfb3c1c77e833b067e3bfab0dc8792df5581e1d696dcaa5f1c94a974fd5871e3f52a7ac08d0c6e5a5aa6ac1d11bb151c6a3894a2a987100ca4d54c1861e5a62a5cc2c70f0d52961d595c0a93b1a248d854918a3e15f439289fca8ef1bbc9354dcb839e372a4a6c1d31b9625328aec68922b9518ebac8878a8a712a4a7a52efa5de3fda4e4c3db137e50f44e4491187b624424dcd9230fad24464e3943d137100661ed80110046007c00c8911287a246aa17c6e9287d508e1c59762a7ff0f6c00880232b865a94386814ca7af1434ba3537d82664afa7d4c5191f514da60b396aea0730e94ab24fa18e1a146c7d04f079dfa3c1c19c833d20714d3612a986aa6870ebc1e7532987560754c7d50f583aa))))) (q (q (q (ReplayFast.packedGroup 6 0x188c2c38c208c9325844af85430e4a1464b41874b07424a8cc5641bb87e6008c613819912c2257c612917b10f221ec8da92372b16192499b8a1280470fcc3c18095004606ec45a8c6b1172538463648b9917228942a1988e916b02543c183f3004606ec45c8a250a4e06dc7248543235a02544b5874b0e9a259c39285272d061714baa8745073215342c0943f2e064d9c45a92d503022ec41bd90309c930664636923510f6607c2498c6691730664c6588a107421f5c42d81f918d614644b589670e4a1d2c2a198ad11235a0c95141bb8a86643c0dd47fd8742535a0ddc3f3004606643c18745037625f4a7089770a3248d43f0887b24ee5dbc46f84db037a0e840ed8fb083771c940dd94c5037106ee01183f30e4a1a9c3a5874d0a9a16043fe889103765a6c293945f0c925d5431194670c723f441d08fc326ce0ce40ac8e48837722441f980230f0653840cc87250d4e15b43a5874d0aa215342a1858111721464b4192350b8a1f8443d88b329da4d9c0dd8cdd0b1922e60a89541145922461f980230f0653840cc88b9112262b4392856d0b0222cca768c77145a4f3c2c348918e960f1c196889091731d2c3a687450a865964b4d852728be1924baa871728ce4b541e392a68ffb22241f98783004606642b68a2f026222e445083a10fae62b442d81f91e65008e3fe92612c2a008c4be9443124d58564c094431255008e93087fd00462d5496d8a2f075e62b43c192511e67324c952919e804749843fe83f30a865c648d6961502620df401183c729ad008e0118f32a4c31ff404a8b4b18da0ec493056839dfe1c243975261812a25ac4b394d68ffb02543a287fd07322d2c7f081cf07e602548be8a248ffb1d2c93083af315a07543fe8fe5065a0b6cc3652619256249c444878307e615b439d89e70262466493086e9233e2d4ab0aca2f2886279a1f9c3f32c2a273c47f88fb11110fce1f99615812a2afa90ac49524b5467e39287f487e71c94a6283ad07e606e456488fb29ad0fce1d698ad0e4a5314b708aaf02e21e0c47d8acb158a0fcc2469215158d0fce28c86a103721c943a585550a861604951919f07e64b3a8dcc13715ad465e8cb87508f071d143c18acc8c931d2cc56969b28be192277fc5e10bbe4b223c1c7832a5e46e23c1c7451dfe1e0c51954ed8aaa150c28c87f50e6e17f48cf4783a3721d2c3a285550a861604b2c969b28be17f438b878329da262c8cf5029868640a2a76c3db2d5e0604b3847838f061d147d851b9812a1d146384eff812a1d1477f8c71193a150cc8743f38b5615342a195832592005408f83f308293bfe8dc86990d461d146478ca1091a4f3477f887ca3731d146154fb1879e0f4c18d839c812b1d14b418c2b1f62551404a445183a6585204ad6832fda1144b418745076a0e6455796a322a2368c6cf873b01291146b418b36812b06642b69231305a460c912837f0fc248dc932886703621d5c04a845100621ab414491b89f635a0cbeb85430e761554a768aaf14263ec461354ed87420e8c5578b371426309c2b6838102be62c493b94f709e205ac43d8c2529da560abebc543235a5f5c0eb97dcb01f0af485357dd8a86147c2ca91ad2d061d141da83990e9a043486a97dd22a25a8cbf6c3a3166d5f7635386ad0d62453cc77914aafaf147c2a1968326f230a2be2c1e31fc122460118890aa3f1c9428f943f0bbe1cda448d0f92226070e19c8f4680471c943a5874d0a9a150c2c081512fa6146401187f50e12171439b86011122070ca8f567dacfa41cabded3230319008e011801107b60534b3857a3afa662120e3c16703a6071abc2c2db20e948d62b6873b0a8648dc93281af246a1d52baac74b06595d1e0249868ae071cdc1b8851f03c55a8e3c19132ad071d141bc83b50732444ab3ec23b2005527e043830b04c1524e1de9273292620927d7c151293d0fde1fc8faf07ed47968f28874a84310bca10564f8416002cb8a46698d5a18ec22c86689aab355411a8d98ac7312ccb94561d845258a2afbc25911622e7aafac2ff1016223c30955ed8a9a13d43c251cba39602ea6b1c3691ac557968e2965a9a6f0da469b55e3826628ca9ecc7a927b156c625984b92f8956061298734aaf317b439a555f8b9e088c2fa8614a94f107ca53531f8eca4c7aaa7cd3b02e6345aaa6c4e92e0554ae229952aa1a717dcb199081af6e1a32718c27704fa39ec4078e309d1b434c74682832101425ebc2968304f6425a809d7852189399e7338285051209ec8094e679cb2399c13c8e829cb309f41438e589abb0a141448d5ca20b0d14882531f8bca60da915c50b263d3a86292808d24cd1df61e0922b0ef93a7e7508ea308a63a7a8e7c63f2c5e473c135411b80a6046aa95d463083a20bc42984988237024408d54f18246053a2c7d7ed0b1d39e673c94f1203609ec80654f1850a09fc83f5149b25e4522a65c3f7293263da26fc3a709bd529e017980e9c7f00e471f54918052593a4b6c50912d9196e2b1865a8ffb0ebc3fe547783b66472a38c50d3231518e2e998a8a8bf1c94c70545b850a613a8d0c55d23410fc62ed83f0a8a709f4b1c51ef852a47ba0fdc23703f546561a591948b9719042e54dc580ca3712a26c50d2a99503601f984a86970d2cc194cf38ac233ca9e9d6a30371029e2a580a6a53b0a74b3e4d198552) (ReplayFast.packedGroup 6 0x5447a481731e993d261c883931e4e425c1e38e1e9e3b38dc1c88a129c6f0e441c983c707923c9c44b95c1076a4e449c98151209628b409d93771e6a3c74795833b1e9640a47a482891c6d4ddeae09391072205441b6904b075207544f3504b86fa3ca60988f3a86db0e449c8815107265704793889720960f1c61690b1146a32641be93771e6a3ca4374836d0e6259dc785539187260e4479393d5287943ee2b993d51dd24aba269c57309a542c609d813114c5425e01f8247040d4056144907c9c7342247428289216138ce719827b05063c82719ce3304fa38e2809d0972025403677492c89e933c9c1e383930eca4454a8e8f49067243ea793d5c1201a3c9c1c881db03aa284c2f78b370c5a3092806c39120963c9c61690098752075459b4f31a8821d94b414f2d84f209f482b4f0584f20a147434e93a722409272dce931cb60a2c8044e5b9cb60a0473a4d5fad12357a734ce6904f640526c8c00d0189357e806827d206d34ce979827d1e0934866998d5f1a41360e14395ef1e5a3cda448cf3111223c226b7c337220d35ae1438e99066e3a8a6afcd5f050e360c19b8d909abf35bc19b8d6a9a6734ccb818d5f0512354ab81c3370516360ab57cefd02a206ec2b997150c9e1daa793d5c103b63c9cb51c3910bdd5a1e0b885eeacfb50ac3e94f2787260ed43a78f2710ea4e4c6038c0529c207445944f27acfa3c9c09d81db14593c9e1c88f2703b60542b3ec3c9072205c4098967c9e4f0f24793567d82a23c9e79383891e121d941438f58abe3181c30088b09e3357c4b3e8f19067a42d2b3ec343066e3c5aaf8d01b2be23bea460cb35183628445cf815b11814e46845827f1d2d40b61458e969ebb002c8164f57813e486a735ce6b204a09ec80b4f258ec2549278ac187007a0532131c26304f24e4277cc61d247138be14490369a6b0d141a38efb1a6a38bca92827b1df138ee1a18f25050a0a1c13c8e3b1eae484478a43899eba0e241a283471e110e2679d8349207507d60fa83892075203e2f1880eab830e4455795c106fa59f2ae0d5c1078e4452ae0d5c10752075453b56838df21c0c319983eacfb076c4e750298bda52f2781cf0320523caa781c33706723c0a84cd0bf213209e413e827b207644a4a838ea6acef092444055c1a0962b3aa98c03f040d50a6196832b0b7a006c13a5391a0fe0d0c78782811e4141feb43907ea5e73c4c78782871df13f2e22091769eff0bacad78287050a3afa7b7c1bb307254c2716cffb079243a2116c22d1c5a3dfa116c22d1f96087c7b7422d844608b47b344ef89de4e427efc15b0a2240127dbc18f02ca5b02777ceef1f6e4bcc1a995c09f6f50a4777cfc51f6e0cdc19d83391fbe3da4b928eeeab833f147b483431ddd50a6ae098ab06620034a1455c1809239942d7820ca96f251c5dd4451ab82151422853c18e4a008c3c34ba183b601fc0c5405983a2059c02c93c0928f2c5c5d08a8d03322edc4a3894525ca2ef439294b7243e2ed4b3b8bb9304a4ef2b3bc50903324b945de9823253221ec1d092650f0e1cecbf58b9f2caf0e3cb0354b783324b945de93b98e4a008ca5b4beba5ca2faa5d0cba1151a2edc0cc92e5128e25145d88bbd230646d4c00887913f2607c6f88bb309262ee25d0cba1151a637c5d845258a4a4ee2b0ac1db010e0c84c3382570bc6097aac3c32d30c21b949c453db89264f6a9e5d34b0ead4a6e04593caa4834a6c9205021872a5c82749ce672042421c13f8e92a0b70cdc19d905aa1530544a78835ea0970f1c9df5011ab0e3e9275bd18b2e2d39f6c9599289c130a2c7044e639d6e39f480882831cc539f614582811cf93ade75b904b04fe42a28bad175243543268649615217a0cdc8115615868a0cec80c50c9a192406c19f90b4a483148c3929240ab1713d432592e6aa83519c39854ffad4a4eac90454ed82764d848ced19d2a09535e29387caa8530d44b7954178d52595a9e6c5d3006a0fb29d1c5cf047637ba98ec051044201ba96dc5ab2ced4b561179250a4c3024c110827f239d4946014973ca46b178c12986389f57148c21b4e4f9f56393a8cfc1b9263a1a9287ec5e9054e203a826c27d28a653fc17c50318a7214ec9d184609f63039c70e47158e2a4b3a7a1c4a1282d3cfe3c997df03611ca63a5874d25461ca2799c2af2bed39267d983c721a937e6c64904d066e43f245cc655055d22d601c93f0912340ec19c902e8ffb59f46fc47838a124bda324c1511e8d0fce09d8131147906ee0059428812b144ca7d4023812a06ec4b5874b12ce008c637923d0e4a0fcc60f8745073222cc1b887370e62319451285190a3e1ba438b813118d6054463685eb1e863cfc20d981483775b84011878307e606ec3248c9b0ffa2d5c2aa97a9146204c4c5a92510f924ba464a923710fa467c0d593cd0dd2590422b8c828ffb26144c487fd111228c23fec725033226144c485810a22632c97b83a1192a53b4c56464980465b844c2898903760fcc3c1854328865c645ab8a310ffa632a311c5192d0506ee01196e11851008e04a874b0a861c940118c1f12be25840dd8b37075e62b431185191121188e0118095183e06ec59b83f325b6284c61281510266075477b41bb812a008c60f8543321e0fcc0cc802312c2257c3c1856d184e06ec3249359278a284c8da969b10f2)) (q (ReplayFast.packedGroup 6 0x4e4c08195df0c661f4247ac16f0ae613ac31488c109461db434a864d037207c491c48c18eda428c19383b50db21b7416a8d4f0226045473488c08c5313acb5b416f82de1dc490886288d932244504462982de1dc499090a30ce219543b786c9097e07c419383b501565c54005801f015218a425484a30d9a042447a980904162a5c0dd92f3272647342ab8a9f143a2864c898a1a953f573c71a8d711aaa27fa54bc7132ba64e4a314d0a301561dc4b8a80a92642004c00d801f00161dbc0f88327076a5f84314958f11eb19ac91c46298ee219c4105808f0c0e4e0c25b8f1b16f6155a303c6950c3e1b6a0b7d0a303e21d1c3a4864f0026002c00d801f013e23d49c1816f0d9a18a4310808f2fc105be47a9321214607c432787470ce242d400f93830eba1554aa58013003605bc199809f00161d243a285490a9a1b2425f83270db6120408486070596097c6fb906b1f7e54244fb46078ac25bac10b86070416141c2c48879236a2a5c9ca8a34952f574c4f148f5a146193c00f874903e20c9c3b68e450daa1a5491c46c9939e12fe2758aa9153e1b2428890a303e20c9c3b686e911ea120425484a302062a8c0dc95df1bf61b543068e450e921dc42ac85730b1221ec30d8a97302a12fc55a83e315662b8a55ad6b715692a5e572925b0c662a5a559d8150cb65adc5594e458eda07c477c4dfb8eda1be43b685ed216923d63b690a303e20c9c1da86d90dba409c32682d529d6353c0898db72bbe4e4c47a8d919e3617126a7c64d03e2571477c4aa9953e4c82551caa3154a468440d8aa898a3381483f4a9f86da0e44851832707a60b4454f82d31893364436a8db72bb6043a54fd0a30d922a7c1be832721460db41c886c9153e50a4b57876515423e8c62490371e6e0a1496b8ea29893428c1b686c915420a1c7b34a9f8722258454f46c989d61b225bdd1cd272513ae8519715014a007c0058013242219ac33881f1064e4b9c94484eb0d9a18cc047811289d71cdc39884e909d61d743b195248dff31442428c488d931bfc5bd81990ac2144485183271a9e0e441b68df50902162443d9237035e3ed44b086c89beb1b6416a90ed0229353e5bd83272d6e353c24086d905a60f326a7c1b70ac214442c48fdf10f60e8491b93bf1f6a37ea460d5df27251bfe5bd81b70b0a428c0f883270ae61bfc3b687711e365bbc389870f0c9e3724005801f013e1b6436a951b27361204aef86211fbe2fbc1d488c08dff428c2b98b7b064e0e441b694290dfe1d24327875f242606ecbe88e0511222fba37fc36d072215cc05581b70ac214440f883270ed6566c37f8e451b92353c36c80a9034e12040068589018a21ec70292371f6a2fba5bdcb7b0ae6462c3b586ff2b360c9c8518df5072202ac2b0851103e2372436c84810b1221ec91b8d4f032e06bc098896117dd353e2b9836d0966353a979c00b015206ecaa693f4a3170c9c8518df506da0e442b985550e92193c3af954b242606ecbe88e05165137d62b98df50eda1dc4aa587130e1e193c005809f041e577c5944b7b96f61db41c8815106da3764a9d8b529bb30db46ec4b7b8ac2144419386e916f6193436c84810b1221ec43e861b25d251348c5929383aa37628c5d4d92d6e2d025bdd0a3252607c48c5954b16f54a4e19386e902664fb424086d921460b542b0813302be4f7c0328113013e09d25bdc32716f624dc77c86dd0daa5d9c251922b8d0a2dbcb0d8b84a1e7158c91550b583e23722851c3930cea1db40f88327079a0b4c13886d90daa128c0dc8ef896e32dc456450278db217f436e501b82065f942fe86d89e3715cc3a386ff0edd3c0682f827920c93bee1ee901b03713a360f997a312a938d613b813b1c6a3c04b128f1a9b931a6c0dc8d56970f003c010814f2db12df60cc815b1b9206b25b8d44d10ae46d4a9c8b8716fa196c5b84e7b8aee5cfa738c48f2009371e310939a9b7b36f411482271b8d36f66de82411ce139e66e08e6f045e3a42734c109269a1b726b9c11305aa1b626b2c27b1d6534a66b98d6504f634a271dce8d1c7639a413d8eae9cd3428c71dc28904fa39ea6c8d507204e5be2699c01b1b21098e97982631a663bea69ace5b1cf209dc77e8e3b300634d47344f75868e3dd271dc3451c75425e2599900a0ff2e7c7d98f8b20fe08a44408ff6a0ff5f247d9504ba3b6081c813c03f021d408e80b8f2d2049406e2518478a0130f4c6ec83a115922d544c08a2f12fa18b46e88c929e97003c01081549cd339a48114d5f9abe3d2a7d6c7690eca51fa7cdc015001205527b8d0b5204e0a1c8794f4ba0fe406a7a4c51b21f53c9e7ae987c9e1b081c8f38ba09ccf350c2ab4e53806e399c7298fac9ccf00dc7cd4e5384f23dc2722c391072643ec27584b30ebe546c94985569c0b39147028f71050a394a722cf632f7e391272dce671cb5383607281b892c30e447068b3712c2257c7868a131e3b0eac02c4f0d87220db40b88aaf2d46309471bc1512a7538361c88aaf033238343f092372efa308a706c199272a4f1495a8c2c86db076c1b64dfb985a0ea459b436d87220db471b90091e3a38dc1c8939102a257041e38dfb1e6a04cc6124dfb9e3a0e449c8815107263c9c44b83c71e923c340b98f2b1bf60da47064f2b807e36dca8d87309e1b3cac1b48f0c9e933c741c883c72722) (q (ReplayFast.packedGroup 6 0x46408785f10d9a0b5c12f45f186da1c0477b8ffb1cae37947e88feb08b205cc50644bf80720e449ea9527014e0db40b78327041e5be42f186d50dba12fca0680f306da1a9c2f887010c523fda380c36d1cf918a676696011f1517c61b6989507a512fe08782db2f75029e01c839106da0c9c02291db297a541c2f186d50dba03fc1e982d92f7500e619384bf014e00e4022862929ca082c1ea810301f617c2314d6f92a361db22f8c3270db6112e49094b080730c9c01c85f1097e029c225862915661b6c3808b7b110d2ace19381031ec518a619380a709d60c9c2f88039097e029c2258629189237a40b784b10ce21954ae880af0db62acc6a181e12b8a007434d8d571e36362421c8bcf17aa2f44b428bd29a870c9c7b14c49864e1c0607d8f628be30c9c0b784bf014e112c31495d1096219c401c85f1076a1a9c3808ded048234a48018c4902063da2624c061064e1b6c16c8e11277e3f3481e8439189134a612091e911051c0619395d1076a1a9c07d80ff01ce0f4436d8ecf05b2400cae385468be3105ca24903f0836107c82080ff1bd900e60b78327097e029c2258629096219c4ae885f104f200e420b9449213a106c20f909f01fe380201cc4bf014e112c31485f104f20c9c0b795d109621a9c01c84a90db61c04780806105b20f4407d8e1108711c0611a85cf2abe222c8ec96291daa039c700802d14a100e625f832702de029c22586292ba217c411a82790b9e12c433886a72892427401c87010db634a47808a512abe380444580e723b258a476a4d2985b24efc7e6909b18932f6c1d48b1a8e03040c7c945f1864e029c275832702de12fc053844b0c521c04703802d2ba217c42e784b10ce21a9c36d8ab314a23c045bdc6050432004e004801301892ace20b8421083e512486f4a5180a217d4aad470182de0c9cae885f1096219c435380fb01fe039c1e886db05b23c047c685cf1dae294409e84170836512486645f1864e088c11d85f11e0118a61938b9f0c521c048728223047641a42f8c5f11c151c0619382350466087471385f120ed18a61939053204a09041148df3200e17c607d80ff07a20b6436d4547a3d258a2225c4bf064e0f542a383cc814f12fc0b78327014e548422587050e61151e12c826105b25942225c3b527260f52053c4bf02de0c9c1da81ed16f617b40538e3b0daa112c624939288970c9c25f80a716f61b542f685f1041e00fc1e882dd021d029e19383d5064e12fc5bd85ed0be2083c005803f0cd6029c3b1875d001a05bc0ea81a70c51029e2a3844b09461b6c05381128c5317b4107801103da0ed4aa68ee9272618a425b8d290aad18a66f585c48be32dec2f685f103da12fc0b78327076a52c4389870107aa4e4c71d866b156637243144ab395665c42624cf1b1b912dee25f873095670f741ef81b90946543254fc3df1df517c63e894e50416012401f800911360c9c25f816f076a1a9c54f82190be22acc5bd832721a92dee624827b214238045bd909c9893370c7548ead16f7107c2e682410c2a47d417e4ab3876a0f549f49392953f0c9c25f87d129ca082c01f889b153e37dc5cf4a9f864e05bc46d8e97219a381c83290d10c43107c96a44bf95660c9c54f83d529d605bc25f8d75008a03a4ae28621049203140508b7b0eda1b141714b7b83da4e6c38887010cd6372432944bf864e12fc0b78b7191b64352559c327153e12fca75816f2cee52f486a8d65112e425482f83692119236e6b290a6897f0c9c54f83d503aa07b4a7583b50e9e21d49c985731e360f341d088db1566082425f862127061dc2559c1ed29d64c549f4814b27361884105405d8c06017254fc16f064e2acca90874f10ea0ed41ea83cd03aa4e4c1d088db0ae63c6c5518b9f153e03bc69783b51c921a9c17f8807238a3b7c853920b28a609a483d86c520f12a8e5b88aa31a5e087c865821d20dd087e10f8fc096e340ec812823d044a37cc55acd2f200d2ace0b78327076a0f54ae280fb14924e4c2b98f1b153e2e7c554caa32076409411e8df295472a8c70982311c152a8e11b94aa953f53ac310825703de4e0caba4a9781961ef44064a598b421a32528d09f04f2433a524d0a72e8a435247ac3dd07be11dc0dc44eb82060f5225fc1ed1b8e08220b7c8f506da13ac8518327076a12fc9c9816f2fca1b546fd95de82df05bc27588f506da1db485183270206353c36c416f91ea0db430690a3076a12fc9c984eb0eda1ba40ea81e102de0c9caef8db71ae612a425183cd07422a5c5248b7106fa5adc62a4a4994ba294452c865b14912a5e8608e9d0512444247ad30b02de0c9c80445df8722177a460c3dd07be06e42519446897f07c425f881a8d935c4c5aa46298db6042412f45df92c22fda25fc705072215cc85192fb04ea06ec9b7416fa14612fc0b783912852177c314857325f609d40dd97d10d9118a62ef816f0722428ca14836d097e0c9c0a8862907a60b4462486c987225abc4b086c88c530c9c31445df82de0db419385df0c530b4c1e945df864e05bc3b286d50c3a05bc19387650daa1c1437c816f21460c9c1b685df0eca37d41c881511bb2128c0dc87670ebe50a405584bf03e217143198de304e61b244b08f191c0a031400681a71de6350c1438d410aad05be8518327076a05bc2b984eb0c52230447a86d507aa) (ReplayFast.packedGroup 6 0x754b7f4315992e28b493b887b24ca25e44bb8c7f0ad61c945e783af2a86353c4598c9518ee124c18a925b1769110e5168c9324ee21ec91b8c7f16a6110c9ac819907425df4602838f2db935562a085510edd353e1d793bc9a8762d46124d298a763254249865d0b1d33b66948a6099d733b49d28cea9a6b1cf44fbc51308061a2438f89f6812b316404a8cec9a534e945314cfda4ca5faa62bc37d1e75070e8898f4703860d1c19891528397558c97c81ca98a3008c9a24c4d81125aa2624c36d07a52fd6011946a97e725e44bb8f1c91632a8c4584bf1891a05fc2b0850f08ea000429c815926bd228667e86371d41196640f8825102a4b1c9a3858a8b53522c41245318bc655e2238d8df18ad110e0cc8c970a223094450923710f6608a04cc36d1e8d0006201817f0abe15d423884750a7214dc2988099088606c43ab886300021964390871b0b512f5628184f10c661cd218ac725062a1e1c602873b2fd51bae39298ad0f0e1a8434e874b0dd51c761d283810a221c72376c3810dd920463a08227102258ba376c3a50a220ef437698ba97a749dc43c91b5272a4d6495a8c9897a353645a04bcf979e0ebc9e04bcfa7820e8464b8ac716a628b4c658c248e3b2e8c1e086ed8a5a5ed2375d2a12a8106fe31880890a49067e0ad83a70e7a609c37586ed070e207c410882324e648bc8da969124ca4ba426c871d033e06840df980526124d5c31d804f00564f925d1d27d07024aaa5bdc2b505565e6cb8244cda3921332596cc4d188662346294ab583c249d2559c5690cba2a2e39e97db24f127de98b85310f812556344873d0ad2197422098d3108622f495644278a2601a421343f1a9520fc2315c33d0c550fce1f991b913a1225e24795e8910f3874824823b22951d86759914f0506429a380d2390ed91bde08b803b0229199e578858a8c572ebc4fb8ba315164b045d4433d86f20df44fd432b9c823c2a131c0fb055d087e22b8e9e83133cd4819833d21e1029e699959c807300e46e782630726029c193803903b64c443a7832b043e06247298f571c0918a63148921050e4412314c3370676415210fc3270072076c1e9832b04c60e4c988880f1e1a1b5416c961483130c9c0ed83d302e20ed435381890436021cb0a82610c564eac10f904f20ae40946f985d305fe00bc40588090f4e21a40359189009e405c1688ed0843f087c17f880b0ca207947118f5b22c5087e8748e0b0baa3d6c33387f321d61e7c16791892115062619381db07a60e845cf8aa900fe01dc0c1818930ca18a437b98c91aee087caf882188def18a45548231043a08d48378d2f224918a6554903b204a08fc1128ab520a5177e38086f686571d843358393241e00e4053919b064e076c98882632e46049cade832b0bbe4b0c2f845df8726177c5f98bf5280e2fc22f8c88721ee40bc1a2910886570c9c01c81db2622098c1c997230cd6483c053876123363d7413a921b2291098e131866b0726483c01c87610ed218a40b7832703b64c44acf895524260cac2f88efd112d17c61c9816f03b64c44acf89611faa05bcacf81db0be22acc13c8f17069242f2559d59f1ec92556131866b0726483c01c816f064e076c988959f12aa258477e895504c60e4c01c816f064e076c988959f285245224aac2630ed21d843148393007205bc19381db2622567c335920f0712225e1c989551f59098e01c816f07260c9c0ed931104c61b5444b90ed1f7e0b3c62849219cba4064144902a912f0c9c13186d5112e00e41c981db26222482506d67305bd24860b781db1e1a0f4c0c582d901fe396cafb4263864e00e40ed9311072605bc4408897094606e44908961141a098c77e8ab303e224844b081db26220e4c0b788810ebe1d9c0c596c91a423adc13998f526452ace0ed80ff0315098e193803903b64c441c9816f04c52836a14832b1cb524860ed9311072605bc44084be912f00e40b7832703b61b746fa93110726098e4409587097e25841318f2e897f2a8c5cf416f83b651ba053c0390952391a01cc32700720e4c0b7951903da19d415880c30eda029c081901b01d21b6454f84bf2de61a4438844bf80720c9c1c9816f0cea0ac405381031659070e0e190f8814f5a3c01cc03907220db405384bf1242225c7bb8fc330c24b0c7fe83491ded24861c88bee912f0db4ad64887a0b640ec19f912a8e031c04443827f1cd5221e735833f04f23a52380ce6b067e3a14142833f21111bdead195a0897f00e44b080a7072205bc19386f70eca618472d8f2f097e098e6af833904c51bde01c80a7072205bc19386f702a215cc97d92d702a215ccbe98e5b0ec218a4338943d25ce012c9d6923a8def00e44b080a7072205bc19386f706563bf237bce5b0ed21d8469a462983722a7c2bf80db096917c6805909106923c42195cd33065512fe01c839125ad029e01c836d072205bc19383b50d4e4f5444b80a7097e378c44082072b3e412c8f3803f0daa0b6c83f89610dee17c471c87010c5241f41a08f0e8e0336f473a46f79c661c04443827d1b8239bc7478e911cf21bda443cebd06823a62380c27b050642e41a090e68be317c484180350c52421c8428dff20ba174c20f8a508c530a2485790611a52380a2f8ce831d0236fc73686f71cfd12fe01c839127aa029c1b6816f064e0f4c25f803f0092)))) (q (q (ReplayFast.packedGroup 6 0x14344f7460ba56e2d543e788d90e4a4adc493929f0e9a1a64c5e86a109da1cc449386e92542182c10b856713ce2c5c09993a88d434adc493935c80030004350924900021a8439581dd2ed52506a2a943e927f1a8c0dc92a28e571c9429387372a3e50fc0ee988f2a7a150c3958c4d0c72062c0c9835b19ca0c2c12b4925a5b251aa491c37912491b061bf837917511a8635089230d8124a62c58879110a46d4413918330322d12492c37f1755248e00095450a12159c2c58879236a1b7e8c18b568d831a8464d422d839e372c293933b28ba16cc2dd81ef03da313411689448d4300042b386df124614242c5887b110a21fc932882711521a8495c93c08d43149c39294d70e661cdc374870b0c1a0efc1d0878b0f0e1a1435186a10d3a1cec360919f0eaa12344da4923b05a25ea06ac37f25b90216b5380872f5e02140b480d490030e8c0b085928dbf000440097ab10020bcc17586df2cbe248cb328ba8924751b435181b9277e0b642938725010e1ccc12b81ed28a91b7e40082f30dbe24a40cc95450a4e1c942b387330e6e1ba438586fd124a251c49188bd118a46d43ed94a3035e05646bb49258e4a27144e392a30f0a2fa43a6946692471d544be89810e7637a2400d5450a4e1c944bd88012cbe51b435181b90e661ba4a2a88a30276248a400c2f32a8a1b7c49288dd0a4e1c9439986e91146049c385873705e20bacaa2808710021894c7c893f1282302c96c8ce5134925eeaa28b5492530664b329299184d24965aa928f06f22cda470c94717d123764a38b24900314242b3858b10f60bc4aa28b2903fa527c31b8b4d092a2d3c6e094068dbf551436f97ed02760e8c5aa956116b11b7e1d082f305e20bacaa285270e4a159c1d1892716b224ac5aa892512522ca458b85090b1607f4043887910f621fc12b949f246e499445482170c1a18dc31792d9169a1e3434286a327b62fc45a8447582765582222c3811fa10f9e3e78c9a82c71f3c64e413999ba326c66e8c7919ba122c645400187ce000402ac1d7081100061f380550dbe28c40db8725076203649fd89fd230a28cc2b387250a12162c43d926510fe22a44bd8801024e5acc0dc8885104e282c182812d11be284c4fc846f000207f4342836321b21e32096c37f2ec500062b387250a12162c43d926510fe22a44bd81b9145604e409685090ace162c43d848d1b8227e446f800108de6412000c48d0b1621ec932923710f205fc46e88e1144e11d40008539088a058c79f497bafd628ac39d94572ed9200628485670b1621ec932923726961d5c32e8a288dbf0f9c02a8a2e88df1c9438586fd25461e34173821725b1015628681330dbe326c02a93fb1939015650d872513fa04cc286856707024afc40087c70f924ba432f897b12fe322c0bf92370c36208c0d781ab28e20f0c29c819b033a00d405d86ad0d7211ac23787b100aa1e4a50dc65d100304cc2868567257e1f2491b926527950f9e1f388011451283ec6f8a1e915f0e8c94c4801aa922d3a3e7c15f30611b7e33d927687cf1f3c1f389e728da1a1436f9419094e128437887e5a306637c3f28a1b14e6285a378c707287d1b7e9df946d076a078c0cc83a1058e3eccc6f9299143e283c53243e78f9e4efc1d0862d07ce5064253815f07024f9c5a643e782660ed425d81e31dee05443838ffd066a3bdca3693bf0e9e12ec16c82d305ba0b1c7c58f9f1d9a3ecc04b805301921eec3dc88af1002514c7fd95171fd60f9c37886df0dc2572c7e14dbf870264924dcd4450ead1f5e37496d08f9f36fc3eb89e70a1a04cc4dc81330a1a159c5ab8b590cba4d2c3ab88c50f9e4afa3ebd2d30fae06642bd8567095e376423384410372371c53388ef26c228848c187e110ce50fca8f873b0dfa37a6951946a9b8f06642b381af1b8e121c5184dd98fae37645188a2b092211f45134de5917a1d5a6ecc7d71bb2299c6e18a5a9bb306643eb8567035e371e8c187e11b8228c26e1c6a31e861544a3547d78332159c2868133035e22dc3eb86e925d2216c9ab9505071650fc5db990518f1370693288450cba5b4425e93c69b7f12ec284866710fa4ba443c91b523064df44f34dbd83fa077429980871ab6021409f80d5ad965e1a031c0d500c535de09398f89ae70e049184d71aefe5dda420d8c31931109e21380690f431e844204d65888e194a04ac095158d33a60ed97e892ef076c4bb4ba18926123c67449778a4e5adc3e5969f270a4b6cc598c4d28c122260b48192812b25dc44494d5012905160a28ba092ef222401c897697e7076cb4f488991122fcc04a4d5f87561142444cc95012a25dcade888918fe15ac5a98c9312f3124c6d54977992e22245a98cfb25c9222604a897712f222226abc089282922264448c98862b12142438d00812b2b1c04a83151a9f15c4c874095862a0254609c1d9182646b204aca2d012a238c18a4095812a325a6a1c7251833507cb244095862a078467d8c192d3e054477b813116824b9418a81e12a7a3f841c793b90129306663f867f18323fea67dc19916a5339e08681011d752f4e93292372eb52f3e0fe8d5b2f15110e248848719ce11f467d4315958e28b4649927710fa4ba418a8d4317a643d45a94315945a324c93b887d25d2325c22183151932350c63f8a2d24ee21ec932873d2a52301428895650742) (ReplayFast.packedGroup 6 0x61041ba81af26961b8402b85fb033a066c3c0800727ca1a2c20549c782be33941c08021289e1f2422a95b688eb11d461649c3870e55524e0c38106fe281a3f2c6e928110f9e38f94c6845b049c94b4085810a08b492487e50002328c1d289c7146108b63f2800107ce08b46518d77185108b6651822d0ace326c284959316ad08b64e085090ace08b24e0c9c3138263f21f3c7e507ce28c26a4c2cb04ad26065118a5729da293a457c9f5170631e45bb47e5810a1f9492488ae929f0f8c89d48af8fca253c0008981031e45ec43c91b51bb25eac457418f8976059c0e780d9038a068c0c74ba998ba59945cb418f839e059c2938d49031e00440aa4981984e35dc64f42e785ca0b9c137964c92a325f44c098fc929f02143f28001129e3814bd585670a1208b48bd8885104e21ec91b8879250a1c1c25d83b507666074be08e07072a2ea40938f3d2e520d92116c9510a4e059c116894d01b20f741ef81b92d9a0e8423c847f0e32120434292869c0f05dc6e58b289c0b253c8bd8879236a460c5ad89910459253e2b3894f0e0e60b491282f305e2049c5db971f180d253e5aa81670a4e25340e780d925220e84a2e92972d4e07144a78127032e0bccbc04e0182d201dc0c948af93f245ec442882710f6211443c92850a12159c25d871f074a35dc93e812d318e502c3bf8b150a6e2cfc35686b3281e22bc22d8b3c93f335dc5a147e5810a00044fc8e01283249a455681030942043408480f7076a15c4c48874f09760eccc0e913321ba387c75c8ee105e60bc402780290122524443a87a30f4a0e543db87af02a2032406580bb1e9a1f9409d86891fd9380604289f900022ab47004e03969a0f8c5a74e01b03a271a4fcc085000238044fc8a2e88930e5422449f9a2f62214413887b246e21e4942812d146a0e946bb927d2f82284c50589f926961c1c8104e01800237fe0af8381138e53dc1d28c9e915f436c59e47cf915e2e5c3e789f497d30dfc5f44dfba69e0d726fbc3012e1937d640f853b255137a697387349b7b0aec8534a1b82763fb2350c3a519ba0664aa4929914cd0356c6193a50d422992042c001143637a404293d3076a37d41d9981d1b7a03525ddc37f164903566508b5917760bcc06a4dbd83ba0ed47e9808707320e6c18b98791b7937d6b5c8dcb1bea0eec6504d4982ce149c94b8f4b280a622c06c985c8777323c5dd868905e60dfc1d2871f1a920eea6fac67902ce372cb5c81dd19f233fc5f68d1118c6121c06c81c50a8a4dcc677860f1f7526d66bb8c2a8cf3059cb5c81dd27a6149cc7e945d0b7607bc2e086790d4a07148a085450216166a042c9b50002286c6f48c4d03ba4f4c1da83b3303a3f4c1cc839b1f8e4e94493837f010a2c5a4dac001143637a46268ca3136a2d6a464c73d1b9623245dc8df386fe49c2464cdcb2d7260441d2822d119137a650d8de91be6313464e94c916b137ce6f48a1b189a4e945008b54989b149c0e781671fc25dac94b835928ba4e243988727189a16c42d998fc9bd3000465280011436327c4c8898f08ea45ec616887931fa46d46ecd18316b5371e5188dc713cd286e50d81631bb228cc0b18a1b1bb232841d2871f2a92339466e87c72d724a14a058c8e9bb3630c2b38a311b8e4e944f34dc7ad7228ac7c78a289437000465280011946000451a80011436321a0b1cdc71bb2058c5194dd9b18628045174dc780022f72623c73323ee1cda5eecc9f0f9e28d2464c73d17ba311c5d288c9237919e66e5852731fa5d64a2e85b30b7607b40f885c101e2039c33c86391cb63cca6e0d2452a092f8638f8579272a05848d949538e3e531c342942b103e0e94344936b03ba4894093853303164a5c4a98be100fe059425096fc9b7f2d1c6bbc13b17e13396286937c99bb0e944e389f298f3057c1c093e697bb49fc32e969897b7630c4f249b583ba159cc16922505e6049c299818b17ba02244da849117b52fc61bc98be97d31c7cbe34baba50a48dc5d4d34b24f922be0cc88af074618b45344a73897638dc4f24a6593de27d481c89f294030e94b1049c7826614346df49b58332159c8bf92251b821f824d7c37f2461269e176935a8f17100c2419338876f44cc1db91128c173ecc1db8fe48043159c989924f28e10006000860b1062000430580210d1d105600a816508291d6615690ef056100864da8161076a1c949c49289136a4a7c9108df103e207b4010873b03321ba4b2f85670d321e2c1d0831329461f848da923724ca21e40d781b1024e02bcb60839b055e19543ac89c5134e5dd44d749b5a56e48844938df08c170004305897f8a3e1c94bc7937892f70e8c4a2c37f251d1d2e25d8e368c17182c34780008deb0de450f468f80464e32305c0010c161bd4374870724421bf4385868f0e4a4a24a8786e91caa06dc1da929f0e761c1c0f181990af6159c25794d107421d2c3a68161200a528c3f091b5246e219c43c81b1089a5dbc52a474b8e4a53441d086fd0e0e0ed47e2839b06ae0c1c94788eb140248f4c2346f58e4a12ec94f92210e960d8ca79460b8c160002347d2210c662514347897b193a28cc09993ed064a1bd24bdd46b0e761c94944950f0ace25ec91f8a2e92f704cc7bc944c928b07bc0f6832504b123661c0837f13f11d361bf8a0086c707cc007802103da053c1b146a18a12)) (q (ReplayFast.packedGroup 6 0x49c9678545078662c41d089c125190f0e93b8885104e05641c083c3177a0bb493b887d25d2144406c8a9f0702263c5de8c0d251a05f41d0806500d205b42548c7c84b306a43868519076a18cc1928bd50e6a5ccc131812704b1098e46e8a3484b3036496784d10a8a58248e498b1038a179c1b2825904c20e6c1658262908334244df89bd31fa2104531473f81621cfc64f8c4d12a1137624984dd0b191cfe00080b119e6326428c81a909ae321c51a927710f6328c6529237108a49942498a0089bb21ec91b884524ca280226bcc9f01634fec058412f8a321c149b240b1a56e269c05880230e4a55141d889fd0f1a135c5178a312a8a1c944fe81b9025e237c95244d78a3233cc26e84d724ee144443d9237108a49944c1873f24ee21f497498b51855260e93b887d25d262d4614473f8fae278226bc72500461e3464d8c9d0d0a06e428c897d254a287c3e4884d184e322ca6c8441090e135a26ecc8124ee21f497498b5184506a60b381cf10a102c6aa2870d016228bc518812f99e628a428c84930b1a21ec91b884524ca26d451940b18e4a27f41d8870d0a3233cc50292770a2221e443d887d02fe21149748a0713160e040af88dd02fa049c09781291306261c6508c8d259e134422084850a860f8422e878d08b602c40d486850cae198caa893d109ba013c203873f27c9262e503851924ee21ec42292650e1a48dc28889e1110a209c43e92e903720e040af88dd02fa5ddc093898b00ca302c96784d10a8a05b4256842d0e69281e6419277110a209ca119277110a209c43e92e90a2206e438685190702057c46e817d2eee049c4b78bb300ca30049678545240e12b40b64a059902326c64e870d0a3233cc32e8a1f10420e045028a06943f48dc4229265136a286e2438c8a940f04b45db4a058e4a5774903952d095a04e488e4a01ada21ba44dac65d136a1d5a4fcc47903712786249865d0b1e26d69e3934b07c248124d3c001134e1c9406c954513fa325c5168c7f24ee14441c0815f10f621f44428c95191234a46b8884524ca4ba4413865d0926542c60293c72da205f4a1180af060a0f843748065176a4a6c4d4c4ad0225269e0008c92931b1d249b787050a3212ccac197d3023e4e6c97386010e5d260664f8951946a23740988c2c929f07bc0f882de927326a4b5848ddb05e49da457c56124ee162c2878a4e90cb159c6e0446d8a16120c23647cf8d1264423a5c73d27ad182e0dc956e82c7049c9124085ae4e253a003cdfb06bd0006042800710621d2c305800702c6021400087cf03320e9c94c87cf2cca309a3ead4e118551f3ec0e87cf0faa25145aa480f811212a4c7947d59b7e1f546bb8b148fab510437494790a06149c3198325010e3b9c1308191024e547492c867512725a0a3e7ca0113f11d2e04280071062058c0428001076a60743a5880f0f9e1f54b5581770332460c3f091b5246e207cbbe89a717651f56c0e87d4901f1d2c0b18001303a02143e794810fab066494c8c9c8f9f4e94305474b82c60004c0e83b5076602143a58b5929022c5c1bf91148e97182c3a78163000260741da83b3000e021425d874b07ae23723a5c1710d4e086c3198325010e0dd4130839b225e385430c8417083e471c8964375863e18cc1ba460b800e0214418800102c6182cc0e987b193d182e0b1800116b50fa6973962286eb021cbb0418f8e4e1c8c8fe40d5a30648b44d34021b1862e52003c08502c6000406a860b00420e9c00383b51ebe078c1d983e91f8e063ca40874c8043001c3058199076a3d7c64f850906ea5104398863114ae2604527848f2d561f5405a8176800f182c7af8021322a001a010cf5f0042327a305c9e7076a3d7c0f1874b29023f441c58b16831f599450f40d5800202140b180d5031e182caa493a50d4326bc502460b99ba4b84c61847586fe27820c7c475031e16460cc83a313825d020c7cb97094a22ba06ac18f0002058c23a858501a911d62c287ce831f058c0428001031e11d40428633061a3b9c0b184bb01aa147ca208f9526f2537c6f5872303721c5c6ef85ed0bca164412c86d505b2182c7e84475800202140b1818f010a18cc0b1830d1dce035428f944129be37ac37e81b90956377a06ac00101aa1a820c7c18f0c660c347738ba90a3e51047ca94df095637ac39181b91bbd063e319830d1dce510438586fd1b921b6c2558b9707462e5c687985314d1058e0428163031e11d2270cdc907be53a40dc418f831e0ed4a4096ab02ee4e14a6b84f52d56059c2938583039e4a4406c83132d4e4a5ca2e8a9f038a3f84991880f0a8a15540f89175229111d60428797000221942708475136a329223ac5092ede21e4942927f08e9138664e8c9f09c2309a432c86502c625442938a01131a262c99d48658002219465285092ede21ec91b81630ace271e0b381cf01b2071499f929690cb000464f4781874a4dd46fa83be8c331864aab807282c702143cb81628dc328cc46c92e08d171cf4931440b827646740d543d78e7a37ca0b1c0850002058c6ff8bdd07ae0fa68bd887b246e21e49428a291aee49f4509853b2d565df450543d79bfe28ba1bac6e90e0e286c92340218266271c64340079902143409985790ace12bc762815f19ca0e0438f83a518f200843e387c90f3621941eb85d707d22054942923706e6) (q (ReplayFast.packedGroup 6 0xe9428795e08a4b02243189469101d0f5e5ad927f0e3e0f5c1d288d3261a2c74963850f0b1a2c6c24280890c62149458f46638a7a16443318b5487871c341e14663993a06644d78bea8b23052428c893931f104a61ba80b104ba14f433181290dc21bd42c8936d0d41164692685908deb5ccc90e46e18dc24db4537964514991b869269353115d04a629e81290fd111d637689f2825304a429e86e10dea0e0423a4129866a14f490e97330e9a23240948b9c919314f490e97330e9a1b841c086f48e9b27ac2878a648deb4a3497089f48dc314f4c0e466381620dd412e853d0cc6008233cc3810e99198e370819924620e049728a688a7b487c34744dd81125bd212ec375016214f433188c90cf2097426e98df18c2493462f44dd89ba271cc6f8c63137e0e9ca07898689bb146492684dd31be313a12ec0b106ea14f433188c90cf2158428c825d31be0e8c8c18929236a143c43c9231244a31042c68923024e022431b84810de9097605883750a7a198c464867904ba26f44e3d8df135e2eb24e0c9af296d26f6c6f851909ba26bc5d2425d81620dd429e8663119219e41da839904ba26f423e98df137f15847ce8c52937b0e8cc6f898798860584287849520090976043830b30f2008c39285610a3226f4a7a8637240e527c12e86e9254a1e3480882cb130e058ca3449bdb1be460c8da97b9184119e633c89bd168a2e6cc088b98937b15844de8b9d168e1c7c1d29819103e209494292c728161dfc2c6915d17161a1424096f716e926f628c84dd0dbd26d6c088b76934f2d241eb8b1493170eccc0e913289bb158426e46df9706604459e467996ae19e45ac425d810e097c12e83172a3a4f54bf94679966e158436f94b72a2a2094963858d22ba124c33c847d16d91b7e0118087061661e436f86fb0e1224fca354987b21210ec240810327aa1634158887b0caa5d5a36fc5190dbe2d3a33ccb790cf22c724a8d3a518b923665a18b9530222e5a464c0b116aa14f4c6f8c2685bf092416f483f919220fcc8a815b29f2318a464d24d30022046c6f8a228fd327cc3768b9c804327bc0108b968cc714f405883750fd220443318a3102b653e4614466386ea14f405887e910226004331483fb1be288236fc5610dbd20463f4881113e6270c5a3481196ae14642b089e710221ba48cc8b369023144493b887b246e211493289e1169d1fa65aa87cd9ae6283a29ec3750e1a0f0c29e471d935e251a36fc4930b1a21ec91b884524ca26d229ec0b10a7a0dd436f98011462198e3318a288dbf2d644f3870d0a32144493b887910f646d491b884524ca2d3c4f086de8cf312342d4812c8a7b0dd4386853d078619e2370cd7314cd19e69188381145d0f0e91983c28a7b02c45aa44d589aa6004c6f8a1c89ab2d044e189ec86eb00041ba80b116a611c6c6f8c24889b195c2384443971a637c62a4375816200042218c9306ea31fc2b0857519f61c9494f873b16a6460c3f091b50fd248dc43c81b13046163426a844d0a79110e33c856d192631fc5a99183274a46d443c858d192a110c64c4375866a1b842938c7f0ac20dd49129183024e46d443c98230b1a143c2408ceb011218c437ad46908790dd65c88b9324fe0f5c4668b2117a60dd459846e18dc26004531924d14c11b864f68129172519e65c88d0318fe3414331c5610caf124c7cc44438926110a294c3a5174502ce4c081c480cf144c8e88481026215bca7d92bf0a5206740cd87c90f9a1c64390871b246e20fc31181ab29fe02cc37496410cc6195c22c93e500ce1092333c1310ada53ec95f83f58a7626e21e1c70d02923e84a328ff90e610eee7fc873486e705040a392f884c70fd426840b1800202c41b9866704c6075cbb996b9155a1e5c33c8ca10786372c1dd43c394b629541e18a4c8cf31e5c9e981b70ada23246e3426380020dcc5568c9706e6000455680b10cce1e5c3bb82630cf228b2333c1d7155a49d4c618c9687870e94a25437381620004333871d07860dcc9b7943d07b6049c28c8bf11426257c0a096b086e74dbc09383a50e3e5f1c37084cf287a0f6c9b787050ae6146446f88d9260228c4be08a0b072a0dca370c81f17562082315c4cf145d0f0e37083c30dc21bd45198561074a1cf4935981124fe559431586e9250a143c9668a17102228c2370c66703521b84519921d145e0e9439e927f2aca4a1428792cd144e5ccc5184811ae66481a315c3a50eee0ed497083d70c551bd653386f525c11c76000895101610dce182814303fa2f3c6ad9792825349dc43e92e910f24a1440a85110e3e0e941c0815f0e3a2374c20927d2e560dcc0be8129102125463768950930315140cb932692a3199c4c0895093074dbca1e804b0e0a64d24c0d36f024e13961d2838109c92546c618c9c9273140c90e48418c6e3b22272d7ad24e60ef427284d92691199e4208c930ac228b40e789c7246e4c9443d8c770a1e199a420c3a507024a34649426387ae60445d38dcb143909660e78f82816302c412c81d724e90966058800100aa3262058c0010162098c12c473f8a224afa131c74f1392327c64c851926de049c1318141039e15847c18197035e48dc43d858b0a1e4c9449c4263a6de049c13144d7891e496a12cc0b104b226041e1c1cf2ed5096605880010e7e210426b81a90e1a096451a851911ba) (ReplayFast.packedGroup 6 0x2ce45081d302ce15bc05996d7074260d470681ca914300044b3484b800231c2059c56d03a6059c2908001280225ac4b388cd246e49949cc86e924120dcc059483f800231ca415c001169520a692991bc902f30a432e8c2290230004637480f800228923f4cfaf01291f7e61b86ef199502060b581a3316101e6032808100f205f4ab8815911591f6691d82b48f9b1cf4bf541778ace05da3c4c3a528151e061f086568e9b04cc432472baef6045a12dc5150ade4b24a7f91c90bc2096a394c1cf20011c761d488168d1b17dc346470991ea55ea238c47127011bfe38595dc8deb1724a0b46df805e54aa360c2891cb11a860488e088d2f479c7dc46798d5e461a333c22f30ad11c61ee8470852f0a5c7ab4663805a4e8a32cc4592799195e2b394708c5700bca3145c38b9e516a2d4c09515ad164602393e28aef2574196453d8e0a63aa299c5690fb1141ea99876c89cb11a486944e1a7aa59fa26ec0d9129e488a1ebc44107ad13560b381cf25225ef2238c5b10b861382226d2d90f1911161d2873d2859110e394878887771c4cb8f425d892661dcbbe40d5a8c21cd2058c705105650f2033c7250cb21c3437d825c80430c5cbe14001800202c401080d500cd097639280232e9d0356418851f26f2150c9c686f31ebe035412e89ed31862e4206ac51f26f2150c9c686f31931019e01080d505da019a1bac1dd2e910bb62b7988e80cf008406a806705da17bc1ba83bb31be35cc51043bba74a35cc4084375a7fe15bc39280230c4662443c28e510775019e01080d500ce058c2f74315a1ae61fc8ac4067804203542b780b105da0c545cc89f1168a24ec49e91d131222dcc2508b7f171215dc2018066862b0bb406a802127fe15bc05891d1312239441ba83150e4a008c311878507774a94a7f431593ea0c545ce43758b2227ccc608b46862b2d242538b770dbe144c32e866685db035401081638e1a48240a596a531fe474206ac02101aa492400080b1004203540b183b524d231fca0c81030e9e0c541d183b31d7202d443a82ed072a44ca18ac6f105d9058e63f9419094215c4c488b8f13da2dbc5c2815f0a26058c5c9871f106d058e5b7851328da1bc43428bd1109651ea06ac0210162000406a8b5302c60e8c0cc83151a0a26ec68497fb0a5a254a18ac9af0ada4e949128be5024e14ca0b1cb530e5611c206ac00102c60352176d8df1ae6287212ecd7319d9058e6b98a2c81ab02c40008b52804302c4010825d01aa0bb42b0816326de049c3828315099e5104097837506f20ee4c5f8942877350f41ed8dd086eb04bc9b7812716922c541d28be8862b0ed40f183b5271e3ef2176d36f024e1c1417684cf288204bc3608b550746110c9b78127244a15ac67a42ed96aa0ed40f18983271e19e4b8983b31f8d0356010825d0162000406a41bf86723f0a06ac0d519261354176938f31be158462c963d1b56143c37f81bf187d0bb663f856116820de41768b930e3e49c41d283bd0a76207c4108825250a48dc963877f2efa16343428b3109020c7c33a86d885db24d449b946d0d2e490491541778ad631fa06ac3b52d5652040bb80d518fe4e3cc5c8c7f016a158459082ed0f022e4a06acb8d17c60e8c06a425d81620084000825d062a0dd41dc83ba82c7058c9b743bb825e4dbc0938b5b17e22cda1bac12f26de049c1dd83748887066480e97c6877704bc33183a326de049c0cc92250a5a5fea1bacb4317e22e5a18ac25d062a110c2b08c7f089a2e4c1d28374862b09749df83a1062a0dd463f856108990dd663f8561171e2d0424985a930310c5612e83150a4e1d3c48889b710510c5626a844284bb097418a837507734dbc09398da86eb4dbc09384cf11ba279a18ac37504ba158463f831507720eec64a43b9971e2e4c5908493074a16a49b5431584ba0dd463f856116a60e8c9ac83b90776341c6d58481062a22845d043bb8ac2195c63f43b994c625e452f43758e4a48741da965f03c64efc1d0825d0ac231fc1ba83b9033215849ac87df14be4dac4ff43b9971e2c844f6849326d64a2c9e1437598fe597c2b08707320a4d945d085070b1221e48da9183088a27b212ec25d19260dd46b9862a86eb133c9b78127172e13944f7425da43e597c6808b8d14ba460c1c091b5103e0ed4b2f81e3277e0e841dc82f1182e0e547e241298a4e1c340a48fa10316520c1dd402189ba1a841d3825d062602c41ba8129004214f41da8399076627040b886a70e111a86058837504ba04a401084dd0d4214f418983b507320eccc0e81710d4e1bd4384c21b010e18cc1308e15225e186420f8417239244b237ac56103321f7c1de8379135e2eba370c1b9094623d2350c53d0cc7637c62e46598a321c24313872e8ca7194c2a093b3259d1376058812906ea0974010853d11b215843318b5b2daa1a845a38bbb164a606432c882504224b1c2c583130a1e13745ba46a18ac2269c39e83792925198e2b08519010e0c94319825f04222d6c1d286590cc60de45a346638c66495437487350e325ccc986850f136a2cea32cc6590779008629e802088eb056c1c3922e87af120ca124021804220fc3e6402180420f5c23a8591b0222f6a1ebc9f513862d22094c3750162097429e8129029233cc2c886630a4a0f5c38e89af17da59145ec43d78a4a0f5c5ce8bbb16ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9dc00086490cfe250c08c849b04ee0e7c00083f5199a32ec09d80b51e8a029c75743f582ee2a2a08cc001033219244a183f51052046466b48298ada2a2a324c00110621bcc50a8a430c9228f2262c65f1515126e9d28c3885db02cc010880f24920bb4000882916722da45b1856d0e7a539c37781cb0276136428588bd118a2d74942885f0ef213141f0883116ce1a245b08089093520a613b839f0a3e000441893d32d7219fc4a18829016a24d47574829800232ec6178c7f197232d439e88290395250e4a1865f0cc232ea4a1ccd70cca32e249eccaf07c632e249ac01d1a66029c26a48c7a08e3ac413f90a481c3577ca90979b238502ce01080b301c2327a0d9c5270e0a43ecac385f081c3066413b80e1036656f40ef9275012a231c6318c4f0c1233a43328c4510e619fca5048c783be4fcc2409275012a56f409d88e30c123bc44638d1119f233bc67f86611f95231e09d88c7016a06d43328532918f1bbc67b914d19c506ce0708a23036629bc41fc7e90d170db493441b381c220fc51181990ada1a2c04a90b10dde06cc3ee88c72db6295a41fc0b514ad1a2e55a80e18002291492480e1000230ec0cc8cdb0ada0bb4667813b0dde06cc3ee88c72db632f2070c001016a32f2059c02104ee00040598c5d144630ec5a495bd073a46444d640b3804200040598b9714d2038466a40b384ee20fc059809502761a2cade839d2b0e444c7a390f906760cdc8a988bfaa3a4122345c51f13ea1a2cc818a6e8d1715b44fa99070902295c05a86650a660f9e81881b4816749d4b5a81d913e900860598021117e1a2c1f3819917ee4b9443a468b80022ff460d8bfb0d1621d245fc0b3004224d445f893d02e24e944a188d90bde30aa4a1c393185524f6059802107ce22fe6168935004205c449e88bf1a1e02cc0108935127a5c4cc65493d8d1605c465288bf87261fa2345c68b117d24d60598021107e00049d28935024e04c40998c3926de30ca1f3c131126900860108c07004202cc5178c9f07ce444cac390f9184e0ce449a43e7816600841f38c9f072624f2137c26f141a0b9249ed3a5193924ee4a88c5a87cf0084059800107ce30d4664813b12750f9e1f3936f024e000449dccd5126b066440b942b0fa64d2a1f3c00119a64e9466a4021816600842b8990f07cd1fa62f787e8902f0ea4bfd43e7907e0f5e924941900023d7c52083e709421a2451d4021816600841eb8935102e24e63048ce91de232846428c7b311a323a40bc1df24ea025449b88e32f421cf40ef91ad0ab2499440b8756926f1bbcb749398926b4e94519482ba74a28821ebcc2d0166008451a8ca52d6a025409d81df27e612043048ce91de2328c63e8c87192219747e54021804200041bacc39274a30ea08cccbb03ba0dd4bb983d6804300045fe802102320fd49d28cd703ba54f47788cbb07af32c4c468cc48233066400092e51062290a010c001148a20c401081dd2a7a32f493a8cb3199e21cc88d40218002336c4d08a45134633642b6837b179a0774a379927010e0c5c65e812702ca05a432e96cb0042046406384810942129c1eb8cc719663f2c66746498dde4cb49b043f580024e9452143d7997a07741ba97730d06331c659848108820f5c426884524ca5da422d40b381660fd441589350c922d0c5fb83930b06258c0b888d90ae650f438295a5131a1dba324c0b307ea20ac49a8649180d24d63a7887507265a1c46cc17111b119261c9817102621922494c001183d20ae1fa882b03a52446c108c6890572ab441548af8e0a0542324c5ef0c910fd605983f5115e309c05983f5115e327405983f5115e2d546038911193d248e1d5990a92230c6c39e93d7012a0eac0ea956302e224440a68043007a4ff2488c1d50a32552c2a284dd07b659c246ec37d222523261be8fd0915f05c445788c903c22ad4539809491b302540a89318919322bc5ac88af16b61cf49eb88bf956a0252457c17103b249d471b8094915b4a148de43f581660fd40e947c1891627da1fac00107ea2ce45b48b6b0e7a4f5c5b18b5f0de62d9c4508b61094247421fac00107ea30e461d856d0e7a5ae43cb8c31185e30dc24386890cba634c6f243f5800205c409887c102a20fd466696b90f2e331465d8cd7090e4f8465884a707323d021fac3f50e7a4f5c41bc00118d51f061fa87c10002057c38f96b903ae1e5cbb98cc51976335c6588513106d1f061fa856f0f2e2044c2480010f82329cb5c8ca91143121c4aa47c1ad72144c39e856d00021f0465a94d90cba26e23e0c5130e7a1a2420187c10a6a53ea1fac00119b60fd4667868b8a1a5aca1fac00119b60004098815f0f2e33641be856f0ada612465e8cb30cba144c0bd83f5266102ce059868b145e228405981d30d171a2cade937b10551a2e28f880f3206279a059c0b3180e02cc605800117fa22b4b5a971903be151460794a5164e2cd43458b30915b00045fe8a1113c628240ec9275181e1a2c04a40b38166074c51788a196aa038692194a52a7e26b407280e112fa00f40dc95ea83a7000463640b381660c0c0e981df24ea0f4c0bb809507420eac5ad8b3716b21cf437788bf2801074e4f381d930c5071e1d5953701ca5622059c80f1056074c41f884b016622841d081c70a8a46b2450c001183e0004a0088cd18d649940e5c6ef2731) (ReplayFast.packedGroup 6 0x1ba415d04905163874014882b228a10b44fa482ba0920a2c2ea8e1d0052115c4f180bf22a21ec4328882b1bdd28667599145143209dc5b88db71fe6452c36d89e105aa024476f4a1988aa00d450480bf0b4217343d6914b238a627cafc90a6942f17a414f96809423170c507c7f10f6647e4506c0f31dbd282601a8455296a02fa503c241111e1e9cb1a806f2ca64544028895baf0a3b7a30fc417140a453c2f481ed006a0f848a2843908aa02fc3d887ad105e47141f685a10bae454cafc90a70c8e3fcc14a86810c3e18d44ad87112bad281601a828908b219648df80be94033acc86a80352092574c11981e52cf61fc4002964293ff0a7c4c683e1082e451421c88350d9e638c2eb91270e0e454a4fbc2d522a127d68a586630fe21ecc8fc80f91dbd27c611b9112906b1154b0947b5a092387401a84590cb20a2c71f883504421ed483a91f905823b7a4f6c035137227b43d887ad105e47144f8914b0b9a106c1f649f18d8a627c8a890a7012658da10ed04903ca170c10e49ef812600d44f689e10f5a452c8e2879f2c6e45424f6c9b9017d27ae0848fe08f3f17f412a939c8cd34514014884d0b0a0a242e98459017e1ec43d687b5105e1edc3cf8dbb0cd2452c8a886cb095a119c2398edf009e024406549e5848258348538029083e1734b1a8a51112641d43d4985b059a3b7a4f0c41b13c1278e05f91c13135278622a85cd2c25272613b8662931b024c048898c938f26b48a2421d843a452c697907493873fe489d424ba28a453c36e8453049527062f39448937f108420e914b0497092c89d49bd9dbe03a47f049bb820e3f824dcc45708aa453c92b913a936f03ec7f049b588ae1ae457a49af82063f824d6c10d1fc1269e057914f056a11644c3498d9b7a3b7a217c45708b24514217913a93173b7c160907484cf0b5476f4265a3b24714a81826504ce3b7c00285a30c7e084cbc29150930f472489d49839dbe09a483a497d910638724aec5fb00ae084a4aac0fb2ba5139e28584e6833f067c9139333304d2546112823d20ea597470e484d909a2b240eb8fe092775f6456f4939957e0e9456748d9b106452a426c84d11b224e45644899adda037434d88990a8213b49bc493992fe262c4aa895091b321344718ac8909b213446c89392f8a257449d898a92c729f453d83e3150124ee2b8874530861dc42f2926928324efca3686f9020624ec9c5495d94f22554c2186f10e0a2ac40a883f31e8d25561d997cb2265254e7018b5292a32dac1d99611226524ee49f82c708c924e64268d4f159124de1f18ac091ef2be41f18aec91bb0b0c83a48d991ba23dc46c8a76926b5ecc55f48f7909a36943a28ac9308615c425a965f12821c14c3088f703da3d2cc4248dd909a56f456448d9957e5ecc1d99132909b21345648ac315962b3432e914f0e4a147c60c48bf8ad26012439cb5f0cba2da2426c84d159a2b0c2b48acf300a22f4a158a76909b2b2c56688498cba2b0a41fc83f15562bd43328b0e907f20fc43a866115ed20fe32f94ae90570b0cc74482985960b4c83a91510bee08943568d4c8fd31adc2e4993c8eeb00042b5856d19751386b338b5e88d71104344848708d5126e24398d288d715e4433884d119a63442354085ab8614542b78774804300040108277010a05c41f380d509361fa40a88451186a4b5c27047e9893603541f380851e8e04cc9b7800111b230ca3edc1011fc1138613b8eb309c25c8c324c30f2ba5138613b914f0eda0a2c45f44d9806e3f6a1facfa51c960a147b440d58936136404283e711b22ad418780d503aa0fd41e844d989360f9c04281710042000461a845102a24c64619445184ee1384228449b810a0f9c46e44518a2a15bc8e892750956040c08680e087eb00041d58c3487cf008413b83f507ce25841cb43f5810a0df4042817107ea054479443f5810a05c42f783e7804209dc1ce43d784ee0e5a059c2851c5d02160598085184d072e13b89610739035649d8b42816702cc0e583d703b6021401080d506420f5206ac52703b609dc5db80d52dcd0f5e0e580b303b6008413b839d03660f5c0b796150642649cc1d81652b3a0b5ca3b43d7810a072c059802104ee3c347fa8bb681ab56eca98888101a9038613b80e0839702145174119833259f4bbe40b383a6021605980210232072c2b895bd07ae258455a8a19012a62440428a1687af56f441f41cb83960f5c0ef9275012a0f9c3048ce91de221cc1fa8b2d18bd0fd613b867f2f12312c620866529410f9e0ef9275012a24dc49c43d7905609dc55a88e3012a054433f839f02763d620e5c1cb2b7a147c934990306da1fa44f241cb84ee0f5cb5a80950ace072c1fa8bf907ce2d1c59e871f0e7a02d44248ef1167d0fd61f388e316890f9e0ef93f304ee0fd41ce867f0da20f520e5d6b5012a09dc09d81cb0d4e19fc1f383f5170202d43308ebf014e3d621fac1df235a151413b8167248626b422881c5073a029c79582d12b710f9e13b86a70cfe025409d86ef0cbe3d648b991292a3a0d4c6b790568397072c6af88e31731072eb5a80950276159c0ef873d29ce072c26c88bd118a4a143ed877b07424fcc228848111c62dfc05a866507cd0f5e13b88e30cfe07847fd839f873e29ac3328a52873f197c3308a5485db0cdc74441198166008417683d70332)) (q (ReplayFast.packedGroup 6 0x591c33140059c3a07a442690d5000a16e475980b7228a1734052914b0872090435d83db2e52145c933843d081e176434686690c8e236a2ecc5cd082e09dc4f187b4814b16e405b81e921aa044c2ec861f11b60294b8a461f816e451486a81e90bb24b148a886b31c3a00142dc8eb30b9a187c55597e72275176670e80050b723acc05b91450b9a435401481e90bd207b413b82950bb2187c85387ad2276024c8e283db2e5258dc8a886c50bfa447c78d91808b9b472489d8455083a2b8205bce1d21aa16e47598029000a07a42e68417016e452c12084a91fe62dc450f46df8e723d1a05bceb303d243543668ff3214e2dc404980b70f5a471443b45cd9c3a43542dc8eb3005207a400285e9239244ec239914b3106173450387b10bb2295c8a886b113c9176613b8295016e024c85344739d6607a442685850d9a3fcc25690a716e2024c05b87ad238a58dc8a891a708e6086c12489828b73001486a8e1d03d2576c15480452a0e346485395c5283a3b7c2dc89af228a176421c8e112e52103c34686410c861b6c98a97088d1b17a40f68d910d0119a65528485154d1766962824922a241d4359863f08d21a322dcc00503d20aa402280c50142387442689af228a26fc570849321c25bb45744005a1aa387482482330b72105c0028eb32ba628044f1913b0fe2582c2ec9616800b38742dc8005082e412486a86df229610e4023866904ee4f745244669846600b433486628dbf00148a290d5209208cc0f4884d0bba1b7c13b8a49003a34cc00995c5013e191c012867d008e549cbf187ab9526121454a46df882e4124119802d137a44ec334960f03ee17662ec91530e723d1c1a191128cd31fc43d48832800b105c86a9049046600b40f486691d66574c500913b085a452c2e785c3140e1fc43d880048cd343548248233005a03b476f96530f461e943d591d90fda21c4334914b0b9e198cb0e9635149e2922334d0d5209208cc2c88a4d227609dc0f245b99c3a435482482330b7245143348eb32ba61b7c8a584210b86278c3f846dfaba63acc86a90490466213436f8ae113c6124c3dac80d05f11b7e119884d091e1254549863315e919a62dc91451c3a21344df8ae10926438457494dd0b72451470e89bf109a2b842498ae921aa41241198633152116e670e90d5209200b40f4884d0b0a19a475995d30b72452c36f85c28b7321342c281e90cd2574c7598e1d21aa4124119802d0bba1b7cb0581e503ee176489d833522a65d7c91d93ab0df600342dc46699c3a27040768edf0cd229448a54669809e270489d90d5209208cc3668a4d095a09dc14c846703ca429c3f580972ce907a633489bb229e07a4759889d228a115c33489b50f6a29848a584390d6a2bd4192831f1135298670e89b50f6a105c44e914503d23acc8a7802908ae19a41298a612276226c13b828d017e429c3d680932bc929862e9898d1069282607a8fe0936b453c0f48eb3113a451422b8669109a0c4c570849515e922764d686689057116489d842d239108ae11591128f6b19a40f48eb3229e105c41587b5227519a60f48eb3229e213486a82890cd2451422b89b50db21b7444e8ff92276174c50484890d362bba44ec1e91d66453c86a82890cd2451422b8aa5056a26d436e85e30db23874089802905b602fc83a87b1044e20bc549862b03fe18d41fd913a8cd319a44f58e1c8f3f1b2c3cf4669890207a4759914f21aa0a2444e8669082e281489d842d2296090450fc5e1143e3b7a334c1e91d66453c3348986913b3acc014914f21aa0a24824823331aa1b7e3f887b323f23b7c2f0c0f71fc107a68a7889d020a03ac07e91451dbe38742f095db053a4a74853914b0b921ad421081e920ea091444d913b0872114c57045e19c3a41242f082770502429c04f82bd018a454402386df227522764db90d51c3a22744c5c23d222522768a790d51c3a2274aed90a72d2a26bc8a286b9209a3b7c53082db20ea01444c582f9082e202c40387a7238a01bc001965a94c3453c86a91450d72213436c8af5090a037457f489d9c3a43548a79049005a08cc1438f5b0fe21ea44d7889d082e20ca52ed637000637ba52dc6410db5295670e913b3106295252bc6c72715295601785cd2ca6555cb1a49bd846659ec02789bc94a341242e78e1d009e4354119802d2276620cb29967b0f461eac52491d910e25874b1a8a4fa0ea0b3c8a84a4da09243542ee86cd0b2219f49c5913b0c8e45442ed90a714925984a914a2d847e444a4f8c4531c7d262e8e489bf227600bcafe862a8d1b5e9cbdb868c913b45144df8833aca626f22f0d0491c3a20cc89d89f10baa38740168f5b0fe21fcc3d48871113a17848a584210d6a199c30a90750be6288a44ece1d2892105c037804f00a2262a419d0490baa387420e84530c5638fc4198221113a41d4c4d8a2385864542510c2f91016201c44791c504d616842d1861493c700a44f14a1f805247e4ba9965293eb3acc70e85e7082e27d450ed0491c3a09dc13f85c7214e454432382bb051e485c76f86a72296221c2e785f330b6555c30a49f59d6626348248029016e1ec43d686510f4e4714331914b13ea3b7c160931d20e927d6367828f214e4124759985b2416088446e915090573874014841720920a2c41590d504663d6c3f889e38f6600163d480b7000a) (q (ReplayFast.packedGroup 6 0x1e8c17f9151101620cc32687a719ae519c973806b0fea1f7c4ba40a58c6e00140008633195e435483a914f04360dac2398edf04aa444c70e80a505aa03b48a891450c76122433c40a5a1aa001400096950f4602948a848298b2244ec86a80050002453c039821b20920a1c3f4c89f03c911ce8a7907521aa0dac76f80050002086c824828717fa0ab47d88287000a000413389f686d70014000821b0fd2412412a8e1d2226413485382fd10161e54bd3915106d611ca3f4c00500020a1c2ea82f710161944b0781e513863872350c28b2a01184e1858072858b0b1488945d1a3d25e9a125c26923e108962878e7080e71a8483a80732296089412590d5229e1adcb0085d11dbd092e350907500e6452c11290d5229e092cb4a84318512576c759424ba1aa08a48a786b7000a00048248287173e0ad417b880b01ce1e54b0e8ede844b435470e822900a21fa48a740738d4241d412590d5229e001400089bb044a2e7c0398e1d0862184c5e49113079a25f4158917110523b7a4becb9f0526139485346138d721ab48a2843322a1139686a800104cb0bdc1328806886301cc70e914f21aa26ec1258225173e412415a843101fe4512218c9bb0d722f9c2728417086227c489d44e58d722f5c073848f09ca3b7a039c24b000a4354112914f137600043098073228a099c8a8889d082e10b489d897d1d662784afd865892fb01cc8a28001137608945cf8293214e18f4b0c85d981da3b7a039c051044a26ec00086b917ce1e8c17f9151101622743d385d9082e01bc039802b1f4e49da309d14f21aa26ec00282250002412444f8f5a84cf1ab43d1424ba1aa453c353824b22961b7436a85f50b9208a4b1d86131dbe222c8ec91c512fa0b5407f90a71f0a3aca125d0d5229e00140008631137608945cf89871c3a278c365914504963acc158845709ca099a125d14521aa453c0738edf049613924c3c631044a26ec35387a322a21b2c8a282ff101619444178f5b0c56261c8244225844a444a4f2d1d52c39278e8a790d513761a9c00280010db24544c578a0c937709dc14482871d6635d482449b5807e5bca3edd1d511051a863ed90751d6626ec4f1830f229e1a84824800500022f241828bfd136a197c5e546a1800a0004145803331aa2e7c3f8831b0f522f245e389e51c3a03c40858edf0d4245124f2c05100de12544e349e39376001400087db1d660c7c1938bfd016a2f024f0c05130b126ee83a822b137638724dfd6811b6e17b439849bd8e4a52e4a3549b987e628524dbc00113b526d63b687070fa1260e140979692b733440008b0a913b178c8f14893aa9e3612443d433321121de43b91370842385a43bc41b083a386a41ac835228d112e225913e8ffb17d42e786132ad2582a110c2210ff9213676e8e2b05163b3a41ad04305024282110c221044608bc6f64221a086386c11090728897427c1409040848f091c225483383e21934380482d875a0f323fac6fb0fe91ed66ba820704161c2c39840bf928e2a6a05ec0bd000602fa3d8cad315a22b5432d85a88f5b36746cb84bd1a751e8e8ea97a68f3f000c0654739882e0fea346c2cb079919e62fb90812c5d199ea53913a80e301443338421111a224c41687a91b7601c41b4913b1e8e43e41a793d48bb3105c3d39858858b0b142ec46699a5e387230fc04f019517661b591328ba303bc7f045cd85aa429a2dcc0e71dbd02de14982d3016d10ce219879e89cb1ae46a682f923be57fa239c2d322650ede1138212843b0b648cf41e9ac62099a026d89d2f4e1bd42e985d120ea452c89d91530492013421696f30e1a51f205bd0d5076e0f345fe40a586d60b748994005814a26ec00240a5800a07a405285e9007e139405b808b041502de0528473043a07a427284171d66435405b914b228a1aec13b8295214e024c5168a2089cb11cc759821d228a02dc8a580a5000a47244dc913b08362b82239c21d016e029400281e91a32022c272421d93d6001205bc0a5000a07a4c4f8db71ff2429c13b82a922763acc05b91451432105c4f689ee816f07a405280051b6e0aa47598ff9227600d42198472814b435400281e9209202948a280b71d66574c019821d22763fe492b914b082e1aec2e182352ad61fc43f991510f6621c48fc955f12b508768248033000a115405f87b10ca20872272d0d5228a452c35d800503d2213492b913b08362b8457494dd21c102de4db8004814b412486a800501fe3accae98033014a10cc508914a814b412400281e901fe3acc01995d321aa495c89d8a0f043900160f48e1d000a029414f843d1d6602dc8a285cd082e27fc89d889b04a609148a592d520e910f62f4829f0b8e4544aed8d19253a041485380eb043609148a591450c7e3b7c83a86af09c902960028e1d03d2412405b9145087a3acc4c680a5229616e420b89f52276176c41a40a59c3a02dc8a2843d1d6600140f4898d209210844f080a52276179c50e45b98d9e1774983828f20ea429c9309151258a0c5c8d3443d816e451470e9049005a00140f482a301d63b7c027843d082e16e48a58887087201bc02385e70f4603142e3886f013e454433c90a68b733b7c8a281e9109a1b3c9629151235611a4577849315fd10f60f48005016e451470e884d137e2b842498ae90d9e0c944438a90816f26b400240a5805a) (ReplayFast.packedGroup 6 0x485388db04950bfe16b83d0849f21dc1274293a4723552029c6410bba0a4c30281ef234e1274a13852303d2150402942f79daa09fc76741c18382078a10ec60503de1a8c10e42518bd2541c12885c4858301cc91c954085271904c77428dadb24a82135c64103da17a48cf42678c82095c132d4d32a0d09463888506849f44f470c841f2269090e28c86fb0e5d08fe0b5988883d30f741ef89f882eb0a542ee86332c9d04f612f8d18823b13dc0c840738df2141a02fc5e52b31014e91c85fe809b1774b9a9678805300a402982cf0052014c15b868d00e600a402682492296453c02982b70daa435435b80c8809b014c01482cb0052014c03982b7079a0b3c08e82931d6609dc0028001229e0adc86a91510d5a01345e4827105f62024434805f2296090437a8e1d085e269a02fc005000226746d28da103de180c2f186390a464b9c02f411d800a00048a782b721aa10c45fe404da29e0adc86a91510d5a001400086d50db226ec5fe82931d660bec40588090f2a21a46978e1d10560132039c073016f02dc029868d005101ce0298029059e02dc8a790d522a21ab403980c990220012039d14f016e43548a886ad00e6086c8248287000a000401486d5049e38748fd8f5a80e741248a780b721aa0a1c029802900e62e7c15a80c921aa0b3c8a886ad177103268a790d50baa0a1c16791510d5a001400080c880e701cc82440c98daa1b642c888b5227501ce03990d4816f014c15b802880e30a2c7594053800a00048a78029214e18f402986a700e202dc86a96950d721adc3569145229645442198249113a0b6c70e8417085a3b7c027913b012e514cb0c85d3005e200c402823d105e1e9c3de865907de01b45be80c8816f01c402990a7229e00a451186a70c7a1aa4355914b228a180c160929d246a3b7c7598417085a025c141913b04d61ffc32c407180a6429c0028001229e00a4824828100e2435415686ad023a2ff2038c30f214e453c824828100a60014000802917fa0acc51186ab08e5014e014805300e2086c05b8245079a0bfc16b8ede816f01c410d8053229e429c00280010052412414085d50642435405b811d814a454205bc2f71016201c32891c514b9029616c83cc8137202c328952280e301c485390d52d2a0014000809b2296099451690d4813700a4853807121aa5a54002860309ca25448894071a29e429c029809b014a01c41819113113644ec05b914b048626fc70e40b7a53a1e4475940a5a29e429c13b82831d6601143da409ba29e429c01490490502026c86a82ad173e01ce119823500e5026e187805280e30c0c5cf40538052014c10d8071048a0924b4a82ff1dbe0b6c8a7914b0b92435410d8005000245442f995f480e3014c8a790a7000a0004824828117fa0c5c1564053a14e0014000914f0052014c86a969500e20b6c76f965528a501c6029800500025a545fe82b12226001400090d5005201c45e4823f047a01ce334914a80e326bc36c405380a6429c0028001229e01c475982832f2d01c694e97070e61014e0028001214e453c824828117fa0ab400280011306453a014c073043600148a79075000201c430990d5013602dc75982890052452c35b89e5014900a68a790d51d66029414481e7000a00046cf8da30436014c04882f51016201c32887950f4e1edcc6a963112ba032482485a70bf206640b082551c3a444c014949106d21e3c0ba8173023a1e7205bd075229e02dc10d907521aa452c35b813d1dbe039c12f413d800a00042a340b7813e43548a7821b027a1ab435c9151228a19340f480b721aa164489d800500021fa482441e984ee09d209ed0d506d602968b88ede8137184c86a80050002453c039821b214e5a5431e809b1d66024cb01409b8c265a5486a8005000241d48a7807304360294309809b055a41d486a969500e20014000914f00e6086c12a8e1d079a0bfc1338edf05ba454204dc6132d2a4354002800120ea453c039821b013602968a586b7027a27942dc8e1c8137184cb4a90d520ea453c039809b0d7245142ec821b05fd026e002800104360bdc1b5880b1dbe1944073809b1c3a3d6caec904880e300140009075229e01cc10d80a5229617d42e4807121aa1adc0f48eb3051257d20f4c0a52296453c03890d50d6e0014000907500e6086c0f480e70a8e3b7a0f4c0a52296453c03890d50d6e172483a807304363fa470e413da29e435435b800500025a543ed4071a29e02948a590750bea00140008073043604f4759807104a2412414598d517fa1fac15991d9051a1aa40f49150851b0a2c3fe4071827a3acc83a80a52296453c0398615222638740028001043618ec853828d17fa02d403889c68c77001400082832a01185609e8eb3000a00048a780730d42412209ec0a5229e01cc07e914b0b9241d410d80eb1dbe18ec09e86b508e504f62fa813d0c2a429c44582bd23b258cc8a8463b9c3a1084239c105228902960028001229e01cc10d86370c26435405286ad22a211cc759828917fa0ad4158825505aa387476f802905ea20243d789a7309911ce8a7861321aa029435c914500e6086c41495db0bb20bfe86a80050002453c85396950c7a5862052c61321aa01cc31786250c6600140009075229e086c4ce895b13360294759828917fa0ad415881fd04aa30dc70e80510052)))) (q (q (ReplayFast.packedGroup 6 0x25244a5804f005217740ba86410bfa469c11582d307de0a4c8cf405180a203248a290d522961aec0528005000238742108887195d014604b821b00a2092488982cd2092435470e80050002292444f802d03ca07dc0fd913b06861b7c8a94051805217740649145012e086c86a80a51c3a0014000907506d645442178bfd0b9a0144002800100520bd4109880b100e167c2d18651238a548c66f904905523aca064c5e1012f03248a590d51c3a3b7c10d8005000200a409e91510d62295417e85e71016201c32891c505ba429c31f809704d904f61338e1d1dbe0b3c30280290c82013c10d809b0bd20994233821d0d49032676f821b21aa029470e813d22a205d41248247228a1acc06442478052026c32385dd048e0a6433e4247a1aa013c00280011d66574c17a85c91016119c3d382c1095905d686a8edf22a200a42ee8e1d009e001400090752c660dac2fb87fb228a084c3d487bd04ee0b048e190a7012e164209ece1d1dbe086c09e907504920b3c04dd04921aa001400090a71492586417a85a1013504f62fe80290c82177486a8e1d1dbe013c10d813d03d208ac0f881750b8a01cc2e5422b8bfa00a432090d5000a0004853824b045609dc52485cb03da0942115c2130b46586209ed0d50052190470e804f04360fbc09e92c502eb0014000802904ee0a6414a821305ea3acc824859f2fe2202a09ec21b058a0992052c30f027a387400280010052435405286a7048e08ac11982412092452c68c86c50d9a3acc8a8914502ea3b7c16690a711b618fcb2a95f882eb34643538001009e024423480cb0f6e201c17d817511b508ae12380a5027a08ac76f82ff05b6017407b86da8457091c05286a721aa38740028001005209ac8a8822b05fa202c40386510f4e1edc164914b14aa0f7c824802d0cc6594c275843087bf0a5444d42c9809e00a42ee86cd228a11a423980cb082e1074048913b28923aca135c04f0d4e001400080290d8e1b148a2914b084211cc3d4880d05f9091e09e83df0436029435390d5027a3874002800100523b7c135914b048e454436d8a5505fa202c32887a70592412401685c32ca63acc275c41713810b2625491c8848f3b7c123826b843600a436282c922a1029686a813d1c3a0014052914b048213ac13580c705b60bfc8a886b117ce07540ed8b231406151e0ad8511282109ae27590d51c3a02948a58241027a001400080291dbe09ac8a886b114aa0bf42f3880b0ca208ac16ec5d3005108ae86a8029214e08acb068d191d6509ae86a804f048200140008605059e0b64853809705ba435400280010052346413585a708ce151a275c13d07be435470e80a52296090400280011dbe17448a885f30d62295417e880b100e223c43784eb228a10842348a592c6913ae86a8241000a000435882fd1016194401485e709d6174e3238ff30cfa272482444eba1aa001400090a7012e58b427588da8ba338740528247027917260488547952e0bd2132d0d5000a000401490a7012e032c3db880705ea236c1328a48848f43548a58241000a0004167824705bb2924824889f0cc5029686a8e1d131604f470e80a505ba151c1ef813c8a8f43548a891450d6600a42ee86031dbe11a41648bdf235618e216ec2dd1dbe0f7e16b83cc85bb02948a880290bba180c86a800500020b2431c82c10f52203417a82770b4e346433e864704550b2612483cd059608ae86a80050002429c524962a827b08ac188822b0d4e41d470e800500024354113813d0ba2454209ed0751c3a08ac86a82c9229617d411386a700a2001400080290a8e3b7c09e82128593089c002800100521b14366915106d64512115d0751c3a0b741ef822b22960b248a885c91dbe0aec85385d301d63aca2e9c22f000a263493091cf209209dc05a889b0ccd172611780512c6626b43fd91450f52108423942c98592387411780511dbe16e48a28421327211ca2dcc1051d66263470e822f00a2220c92887fb082e1ef42c8c0cb058b119c256422b87be41d416280290bba0f7c83a8e1d1dbe16448a889ad228a08ac2348051005258bc3fd87bd0196025c14790a68b2300a42ee83df0606171a1efc2dd20ea3874002800121aa089c1ef859122a217dc1b5914521aa089c02880050002084c07685a780522dc47f995d28b2341d416e83df1c3a43540148591229617d409e822700a200140008213a3e6084a09ec2d5149204f446d4591a1aa089c0288005000200a42ee91a7082e10bc9ec8473805261640378eb3005a346482443df9c3a43541138005000200a476f8473229617741ef91512f4e0dac3fd91d9228a1ea440382c105ea141e31c84e584ee4b6a239d0d51c3a089c0028001005258743fd91d90f52201c17a84311a3210ce9088a48886309dc70e8eb32ba6616c44d988287bf00a43208edf21aa38742ee91a70bfa0fbc1ef829383d2148c320840d08f24e2c88f84371aaa0a4c3828d8908c90fbe1138005000200a416087a9101a0bd41eec27725890b7618483dd0436387483a8005000243541f7914506d60b748a8442f805210b613b938a85bb0b741e643ef87ba03dc1ea43df905a1a921eec30904cd0dae35985d08583105c2169653005e44ea133cedf21aa086c83a802904ae61e412f862505820b8c133824a8583191c14a8275003e0b048f7424b800a) (ReplayFast.packedGroup 6 0x4b7cbaf86dc80bb026c3ba8001027a09b42d0883103ba1f0c778953d090201740ca817b199a08ac665417b833215e4000824b0e7a1c7c0b08ab3095e32bc0bd8cc2849712bc2bc8cb119ae3314285871f02c255ca0cac2fb16cd01766538cbb16be31fc02e8cb482f7142c435413d813600040bd8195027a290c4f48a391566290209ec09b02f60004125825b049a1c3409e425b800262442b7824d84ce4e94666424b813605ec00096110c5a2d2a0cac0010a3e4de43798541095612941258a4313d228e451b8a3d0e7a06649ca850b095e06543f08be10d0a39ec20084771475092e000824b04ce32ac4cb899902b64e5428983250fc62f1497483832e61092e000822f02be53bc496892f04a24f9c1c18325163108be00094ef16bd05ee04d80010f2e5ae4c4981d727e649d4240817b045e29020bdc00102f6092c65f8cab199a4b8c665424b82f60004099824b0e7a096c32e806f049a22f44568ca884b714342578579000224f46578cc30e3e057c9f5865682f7000465c8ca7197634d465a413d8a3e15bc9e48eff0e61026e28f809b0ae249245569269283262449bc848109420434084813d15be2be44ef8a8915da2c44581815b0a260b2455e859f070e0fbc213817b16122a743e3870529fe096c40a83a30c46084438c8376827b2afc04d94190942147c55692490ae24de4c4882c908ea0e9409e926e88eb0e041bc89cc827b0e9423a942b027911d6a158a7c8593026c9349419021a040c5568395076624e48f285710afa369c75c90dd051209ec8ad8f25215504f65428251289629fa04dc2c9027a2c4c56f809b16210b2609e8af9123a247c56f88310f2e1bcc4ef8a891612056c1928a9d0716129457688f700d211d444c8b02827b0b245698add0b4e2b6c559813c8b4f24044818ad310621e5c37989d114f216a40ad84a515a20f8c1928a8f070601a423a85a391322b52192c4ab0c660c94a208de11f29118e22084030906218c421845a85930b242d081dd08c516869bf988e85930b244e7442196022bac5878b070d1210821fbd75f2e520fdc731459f824e4dbcbd245939b5a36d422c8d2c8b230584c0b45318dd2196a275d49925be1cc2026c5690099126e1d9915688eb144c3d0979c87df144c1f7447390725e72231c3a52eb910f639e8acc836b02d43328463036910c625d8001026626e2217c6610843100c8d443ef8ac604dc1f193051dc9092e1258cd687bf3bdcc9f8ffc877f2da40008a8686d71c9417fc51f0e6d0bf6c0e966285f72d7c5b58b5d16c22d8ca4e8b6880b7016c047404d8dde013491342f580022b2a16ec52d102d026e0008acf01360b6e0008ac28593630c56642c5824e04cc7c88cce858714340998178858301bc56142a385e61df2149c3a3077d09be4a7826f004909b62b7933484d72654000890884cf2d8c0008a8084cb000453b425196ba000453d40858a4215bc0a48715010908ae667873d045509362b4950522ee216c29b88c30ead08be5228a43147228ec450822e8497336c6668cb1198a1f3c65d424798e6319c48898d318d108ae6678c7f045632fa117ca45148628e451b8a3d293a28ea115c6891f0e01ba10ec37d1561084e0cc8b4a83f74e945b341f78a6252f20e3ca4502ea2daa0cfc685038d05d60ad8199257904f653c8ad315be5ae432e88bf0e7a2b5449d849b1179033632f82f12f82164c297973881930004567409b9efa01ba04bc3e1108a49949e34051874e0142037c65d117d017620184af0a16526a029d265117d01460cf852f08e901369d090f2805b15e438f943724fd00a60ad83a7077e208c974991f250100160288a0900a2029470e800500023b7c02e91450052452c210802d22a211a43578096805b0b0c15e9075214e08bc016402980ba451476f806f22a211a4014805100a602940028001060a01346618cc1092632d2037c05100520c14962405380a62824028405380a2029470e800500023b7c0299075049a452c037915100ba4514357842108d2025e65791ab198501be02888dd00a7387476f804f04360144029914b012e4544b1989ad0ff645143d487bd084211a43cf806e812f3b7c0288e1d012e4514c07802d884217d40278029236e49443fd8eb3087a1ea4824802d00dd025e76f85b900a1014e70e8edf009e086c02880a504a64124016805d228a014c8a884692c661fec3d487bd00d603340b88fe1036e078a029c051301e0144129904900521774052800500a63acc15185c680bb26b40284053800209fca80405180a243540528e1d000a0004029809720ea0b6c8a8805d229609043588bc880bb014c028809700ba41d204bc0a5000a00040288e1d21aa089c5e38bc900a617848a2848d01ba2f0a029c05121aa029470e8005000200a476f804f012e014c8a5824117921ac48a88641059e181404d85e91a32087475988db0d4a119c2e44053a1aa38744c580c9228a025c02890d5014a0014000802917922f1c359848d22a2014c5e140c980a200a42ee80970c0618e476f90d51c3a262c02890d51c3a001400080290582091c3d48d191fe6203446d82f4812f387476f804f00a243540528005000200a483a82271792025c8a5961d0d6217d43fd915104261ea413b84311a324e2c82485e7005a620c03740979c3a435483a8227014a001400080511dbe)) (q (ReplayFast.packedGroup 6 0x575497a422f944a00bc90f8abf033b2ec49d38c6a83372ec490a8c64805f005c017822f033a27140cd419da43e025400b819d0dd2092c5648a2f1caa2d52125c19d0e161ba490f80950aca1c94a5980172a1e550c39d8755118a217c26183af243e0254125813311da23ac221424b9226066a117c02f0457005c636402f805e487c04a822b0dd208bc1258a3312da2b32125d21f012a092c46f819a8497156c392896d2ada21ec932875514ee1ceca2c8d94845f00bc115870b0dd2487c04a87252a860ebc117824b12da23bc0cd424b92362464221422f8e76232a115c02f033b487c1b1819b8e4a53141d681b90dd500be1cd838f157e15841c7827718e225a451289650e4a144493b815f10f621f443f92370c36499497488a9033a00bc4b3896b277a31bc392870d0a321bfc39a860d0c4a4b640cd878c833b0e841d893591695066e34293db18cd00be635896d266e04cc32b86e90a76066c0ce8179035600bc903875718ca11644d841df85aa0aba0dad31325764cda0cbc4af0aca219a0cac665016a15b42c4887b108a4994a46952882f7076ca6041778296145c131409b806e3fea047c1972a962d62026cea721960a248944017802e01340f094c080bb183c32d4017811e005c026805d013615c4a0c8aad24926244250812f27820e840b1c00102ee06540bd81af307a058c51e41af800206bc4f4417b800205ec61941af96ce099c5b093e104a106560008a3916be065463f417b80022ce43168a1482c7066421881af297e1f4a04dc39900bb026c1ca804d0e8a15c402e409b811e013404d81dd311e071c2a1836b28d650fca8f91e306b251ba04dc017009a026c90f88368137005c04d8001009a0654512409b809a058c90f809b04cd058e04780170002013425d851f0e4a350c0b194cb01362d9c270887322c5058e00b800131262d2a047c08f0d1e0132047c163002e0004026817b071e487cc2a808e82f7005c000896702f5058e026816300464d141eb8163809a127c0b181b504560254117851f06d6023c0bd93650c1a18c40ef88e50a6223a2117c1b5002e08ac04a804d032a06d41158095009a510c0b1849f0a3e0dac0bd93650c1a18c44988531126508ae55a81b584ee0134378839a82c7013424f81b912de058a0cad42f1ca905fe13b839a82f7013424f81b902c7147c9ae409b80aa013200bc04d0136005c9dc409b809a005c04d93fb0afa15c401184b511f6250204dc399002f005c934809b002e2b0c026851f1a862b349db8aca8137005c047c04d235a0dac9f985430d9651aa00bc04d0de2026c561804d002e07840ee836b243e0e6c28f8d43060a2b3455f85690e4a147c04794cb159619748b1816313a60f8c4ec416382b60e04b69408f894e11f431b8acb0cba459c874848705e62a5200bcac3009a127c0dc81dd09561bcc0b1851f0e4a0dac9ae94cb0c66005c0078905121e243447988d7011e0f8c24180691c41058ec488543271a013204dcac3009a026c93a81630e9e15c41ca84ef235e166c43a8685090212ac250817b15022a1453d896314fe158c217417b809a026c9598163813649d4561804d0e4a46b41b593f30a861e1434286cb2a7a12840b18a81150e2a1453d91b114fd058e204804c82330f8c2418fe68137075c53b405d86d651b438392c50ed501362c2811907ce05fc20b805d032a49d404a811927e61204026822b01360e3c275982b094219fc0bd83e316b608bc0b18c1d22c5058e1f1850b19fe302c53780b502c505fe02e804d0c1231f20bdc04d190d0466567804d8b0a013408c83e682c73db4ad4411982f6013408c822b00ba0e3c0b184eb012a12bc0ca817f2a6a06d2117c1990e9906d60cc93f3090215ac60780b5094231ec39e86651ee631d20bfc19527e6120402e8163012a0464275838f02f60134115809b169a0f8c0bf982b0cfe06d4b5e9162836b27cc5cc8c0b2b52198405a87e482ff0f8c2b581330cae215c42e886110b605fc42387dd118660ac250822f036a01bc599422f97324bfc5c5417b809a16141f3804d049608bc0bd822b00ba0e3c0b18095095e142c0f093f3190a128439e949b2606100c4668cf119fa3052125c09b169d08be02681190456026c5b693a519c108ae345805c809b046404d805d02f606549f9927524d20254115822f0496013402e809b023205ec0ca93f324d208ac1179275012a0f8c1c784eb0cfe20fc8b1424b845646b42ac9275012a4fcc2409269150e12845808421107e1c7c0b0831b09cd08be2408aeb15d2128439e806f1f122b8a026c4a1009a2aeca4e8ab6845749d404a84af27e649a45708a7d15ee142c25094c315dd06560f0805c82f7238c02e41198c12017204dcc1300bb026c0008c73013616141f3805d283249a40818571311e06540bd809b00020e540b183b32c222ff41fb822b016a3ad408c84e08457000451c822f18fd065602e8571312105ee556805d8732026c000805d19b632f43ba851f02c6333c257817b16d615ec0ca81c71966142c1f188311de21f0c66c8cc7090219740b084410806118c7b0883a838f129c3e1419580022dac0cc8a45038e0b1472a88650dd232cc398863707062f320bdc09b000201740b18ccf1342268cc7e809b00020174522879719b232f4b5c9893198e4f84659405d8136161402e83e6827b) (q (ReplayFast.packedGroup 6 0x6a40648c72835301640178acf033206a404a870d28821cc45de863118fa135c643417782ee01e42af8059036a000453b83a709be49b41de86e9250655941bf8ac70a1e2a340a48ac117aa038a0dac079036a09b49d2838684db2ca41c78b4a836b05dc03c805904ee0e6c13b873d002e149c1e183551bd60254284826d0dd251044a3831106ad05de03c815702ee06d41c3cabf071e2a820dac17700f201640da8b4b231a28920dac38f064e2ca4505838726b24e4cb4e417780f205dc53b81aba31a273a0bbc27700f2016400b839b064e05dc04a85190e1a510439889470d2e2a8a0bbd17b10f648dc5e98a292faa2d3a03cc177005e03240bb802f037a01e463941a982be22dc0da86e9070651045de4177835205dc00088ff11f663f20d4c73d02ee0004c5d89ce82ef06ac02c82c507362afc4b5870d0a32157c0d4831f144a144493b887b246e2604ab283a101b20204c58850317aa05dc5d88c6509ae319a0d5c1ab30be092a0d5c2c5157e0b142af8a2518d604cc93b887b246e186c93281ab0cae601422c8c66870f0e3c386851928821cc434b84be86af22c4b2e8aa886ab0d5c1aa8731246636dca32427380b20c9c0a282770a4e5a9c192835900ee189c697836b03e223041398d3086d709dc6db91491ca6039c2e582e284e709cc1f44363ab5e3dfc8168e2c86b30dc4398835929050c9629394611ac2062a18bce931e0a39aa0cfc4a90fdd016600b8059193a01640178017193e01640cf82fa85df2d940008a82833f0e3c0cf873d00b2005c5648c0716aa0664bc68c80833f016400b819f05de256a0cfc19f00b20bee00b81d302e90bbe00b80591936067e02c80171592005c1c78c070f9a22f494281d50e7a1c7c8de9435033e322a162c38f00f10a4e0008acc811f207c26f91b5250a14bc296969280b3023c02c884b00b22b320e8c6ed13b9023e02c802f194a023c0e88059078602542848acd2c7a2d620e8c059005e329404780591942059c0e88851012a54fc07280c7165e323a047c059011e0e3c6058acd16b228cc2b0956d033221ec126d2372efa3212047c1b700b22b34519927710f648dc04780950e1a48ccaa3408f811e4cda117c9b7148101be117806e837b0e3c639405980b20934222873d24fa234c96386ed000206f44ed424d805e032402c41bd878645ec5824059805e06f41c7805900de09345ab93a5159509361c7855f049a2a842628a76849b0e3c0bd83c3012a1424b1e8b290f9a23149639597169d05ee0bd87cd117a23148da92c7272a49dc4f3417ba74a2ca2037cacf19462d6c6068199049a321a02cc38f045e01644c2898918122b2c03798fd146101be93b887b17a6320a02cc73d071e157c02c8aa10e3e197cc0288bd118a4a1496391bd0ef2161c562868515820394b9a40598e7a0e3c38f806f07860254284817b0f9a22f44629285258e1de4a66959707561a1424088f512de01620bdc95912ae364c02c406f8e3e1cf42af806f0f9a22f44629285258e46f43bc858724ee28ac3428a27093a05ea037ca0b24ee21ec932806f180108be4c78991159e3034c7e8a3524ee21ec5e98c86837b00bc1498c73037a2d9c9d28ada837b2afc0178c73052608bc1e18c6b0a1206f2117c02f045e31ca149cc7318de2afc117824b92d6259cc7e422f944a49dc43d926500de319a115c87b17a632f203cc0791fc506f65a5963d157d05ee5159193144d01e618583ab1ba500be017800100f205d600b8ac880f300bc000807902ea05ecc1483c3244237c448788f112f623ca0bdc02f076a0e6c017800102ea01e4566855f000229dc565817b10020a4c29d882124ca21243ab417b800229dc1d1830502c2005c179894703fa36e4560850f092a457443c91b5037a14ec424858e82eb00bc03c8157800229dcc0089ce80f3551401783b507361c940178001002e4adc18280d913fa0ec48c281b9129e2b2c56689cf158a1234288981f10fa2214974882728462a340fe8d5b08de6414b65838100f226a2017c15702f600ba0abc02f02ae60a42938725271248846f8894906ae51d41898aa282af08ac4b3896b005e05d40ab8c710a4e1c9439a870b0dfa24fc29387250e6a1c34374824b169608bc29387350dd209b4635853b253109be284964a84970e843c6873b04da08be2848c6a82af055c01787250bfa1a74950938882af0e6c392802f0a4e08bc0ba8581002e0c14c5683a127120f0ca3595ed0e160d5c45992d926ce05641258cd7196212540ab424b9546251a117c22b12ce08bc1cd415795ba0efc666819902ad08be392802f0a4e1bfc0ba81fd157e31c46378b4b033215840b0896b0e4a021c18b82571b720984632860d0c4a143c24a958d25b2401443d887f074248dc454878d03621a1416780af11721af20bac02f12ce4da4c7e402f845e5b84117921f012a0e3c017801704de0b141258017176e28bc564817516a9092ea9786850e4a0eb43c394c5002e0bec1778a33049628c217dc1b9027222cc4c2848d12e50bbe2ad8509002e162443d92370592092c56697d516b1092e4a382ef04950b2656597d516ad0b165058c0715424e9c5cf426f9e0e08ba136c55f247d08be00b822f18d905de29184b30e1a22540bb826e84c70f847d4425b8a8a13c426e4175870605d2126c65f016a124ca1d424ba99a) (ReplayFast.packedGroup 6 0xe84a004477891e563221fc25b011e0e4421f424b8002023c12d824a88eb6444b1f878a88e305243868fa123920d92237c4a908e1118e249848d196911360f981ed06bd112601291ff00c5036e06d8b2a887f073c7f0431fab563f0a183d0eb1c5208cc82c42e782ce0714b63843e84b7617c04741a98e4e4eea0cfc6312ecd023e1738511265249dc43e92e929b2023c494419d84b602520cdc31f095218c412191fd0db903960179790811f067c994800101ca0b9c4b5896727f631cc38f808f26de50f428c812702964d045d8846f033648ec1cd419b83fa1c1c22484270dca481a0b6d1c90fb1053ea038c6681cb067c994800105ce144493b8879250a03944b38c71029e1c3428c8307256e31ccba1871f2aca1de41d0868502da06a45d8416d82be00044b3896b24ee21f4974851126820e0c093817d259e0194034854518ca12a40b6414f8002057c93b887d25d214440ce8c6b063218cc0fe813327f20982072c2e7033e4ca40008c6f12ce31c40728725076227f40408c69029e1c3428c819b060264140d48c650d0a586c633419b891a000493b887b108a15845d8934118ce049c32e84412e9613420a7c7250002259c4b5927710f6186c2888561033a31ac18081fd12da108400386e9029e00f4ae5804304ae16bc10b40e58002259c93b8879250a14442b08c732e861c7cab291bd286a0e84634868501ca023c386819b060206a20cdd7350335023e000815f24ee21f4974887b0c3621e42888575033a31ac4b686e9011d067e173819f00024ca40178967089a520440d819c889b49dc43d8001265211345fe419f80024ca45fe819f26524fec173927710f60004226c44d18e111462a292f0833f00049948c6f2652067c22882e724ee1444383800117fa15d443c887b10fa211430d92e912d6259c639815f0e3e023c635851908de118c1cd446f8e0e1d1c3a4842728ce08046f44463a87a0f84000865518ce124c05a845e811f00040998657011e05e41f097f718c911460008bfd005e1614002846318de00042288a2488c71c341ce87311b6e109a228c83724ee21ec9329237000204cc9a597eb18e1067e228932905ce00045fe927710f648dc000819f03391146994800118e200049948bfd05ce49dc43d844d97a6319a173d329101d06a60fe835f06ca048c0a581a905cd096e0ea83ab2a8e096caa5444580b2510210bc217059e1132218c4871879088e11187fc885f142c9b14229851208a2213c02f2b99108601796c0883300bc99e41e983d255f220ac02f20d510260008474839700bc0e543e7805e0f9a1fbc01708a10fbe0178df687af00bc5c341b985d606e21dec02f07990c7600b831c84cf025413342438e46090a1d7c4cf1e910e7639187f4873700bc3b94399802e419a1b0c02f06c10d96017836486bf00bc1af435d805e0d721cbc02f07390e560178396872300bc1cc438f805e4c7a1c3c02f31ad0dae01791da86b300bc6d24355b0ca3dba0a6c9ab02990c9613b909885f716b432942c58a26109a0e1c335038509ce175862884db00bc6eb4007805e001a12ec4b9082909360f68e8c845713ecac542299c621b02108c72726cd080e1d6875a816315cc05841d3807225da0e8c3351ddd06f6114963a837308446ee41a981ca06e497c4043805e080c1b280430555055e2bb8dd680b31ba4386896d012900be00b8059159201640178391002e074a02cc02f00b21d149c6815680b3055c02c8001005e0e44a408939159e2a34376837f139e4a3c2678ac682af00bc0ab84cf00b200041ca83912cbe2a845658ac705e214242ad8939318d055e0d48059005e4fec0ab41a980b2000403cc9cf0dda2b3a02cc02f07222afc017839100b2133c635850900f22d2c0cc8561072a2ff463394952ef901660178391144a144403c801703c62d2c0cc81a9072a2ff4633897100b231a20dac4cf199506a603c8561005e0e441ca8bfd169631bc0cc825d18cd01e6017839100f2133c635839517fa5d64632856122f621ec91b884518ce02d4bbe848f07c650c203cc02f07224fec639856100f2143c2c5887d25d221ec30d923710f200bc1c8839517fa15d4512871f02be023c0cf8c6a811f12bc099865710c610640bc4079805e0e441ca8bfd00f2289493b887b246e023c0cfd36f024e59b4633408fa4ee21ec30d802f0e0e0e440ce8c6b0f024a6a03cc02f0722319202cc3130afe51cc25196ed01ba13cc2a08551022a1bdc901402f80f2005c64e802f00f201646524061874e023a02cc059000201e4566405980f231c40d481db00f20e3c60580590622149c1928deb1c0201841ac8087043206e40cf81f106d506a60d4800100f207420d4c07918e201e45668079071e302c1628b59033245e412687e082eb578c566407982ea00bc00b8079193d018689896ed28e6037434d808701560184171419f8622149c0a281db2d4e38041ac83251a5e189c012956f07d21a44721417789520c4c0cf978282eb05dc03c817482ef01e40bb81a905f505de9d281768353005c1c78c0682ef09dc1cd807900b2005c9498b5480f300bc0bb80c9005e01e40bb8b5b037a06d456f8bfd035201640cc822b199e05242928cbd1966199405a977d091e14ca115c22b22f506d60178177181a06a40ed8272835305dc0178a3502ee00bc03c8b5b0abe))))) (q (q (q (ReplayFast.packedGroup 6 0xdce312980c80fb01f4444435786ca048c1af4307acae3142181d053224a08dc71342fb802e0f52173c3570593149c05d87310e664d34a3040bf91c2039405f42bf89da14040c9426d8cde4604973981a849701a492f422596aa59bc51741df96aa4e9464f41a9b19628ba0d1c0e50041066e0ea831b30c5065e25985190ae61c14a1e936f1e365b8c0cb401987261d3c04a8019096614642b98705287a4dbc78d81978ede1db4ac197d3009646042a4923b023e06a20bdc58501a905b6025816c82eb2c4c543918d13b904ee0b083a9119e4c0a071c1490a361c34238813b01c6140c903413b86ca04ec1b0415d8a22056c9d7956c829f14440ad98072ad904ee1a7992081cb00d40a7806f806a023c2b0806f16b232946428161272a0ea43f1822525d231ec0728c2b316a28cc0ed808928c24a244bc8ca081cb4634519814930e501be01a8519011e01bc072813b1bd605745a78b5b124e24ac39e871f064e373cc1d83970742066c3bd8b4d11a64b1c23b415d80de039401a85190276561c0cb832703b660ec7e88fc307420ce47f8413b806a023c2b0813b169e2d6c5ab873d0cba579c3ab8b5103b62314963830f1aae161c5a6413ba74a321c651809789261974c0f887b246e49949cf87530dd2025a072c15d0332065c09d817480df00d41e180350e1a113428c806f28820e7490e8731084e189c31884cd2392150c268814b0416372437083e9031e09c417d406f806a1c342268519011e15840728b4f16b624ac4f38b570e7a1c7c0bd851124ee124c32e95e7252a21ec037809716a20e84342934106062c5c0fe80dd06ca356cbca40e5806a1c3428c819902ea144493b887b274a321c6518bd3092619748e980972682589c5de80af03fa0394b808426812f049c04b84d0832f4e9461641779eca0ce47b34175a74a28d20aec08f13ce45f459b4157806a053e90f93b882774f3c93b40d3856a0ac4102921880df21fc4548879250a50d49fb93da806b00d4b70813b012a00d406980390faa00d404a80d3027606643c1806f185904ee01a8095029e034e0478927125600e45ac815716b6057459b813b0dde544c430879b316a279c011858100720c9c3928bf50a4e5964b4d98292512522434986c50d960974069415d811e055c5ad892b124e37c44f38133088a065a0abc08f00722d6428494e7166e0c9c6c983bc81a7149c6e781db1c020e5c05d96cb03be1caa05dd725136a062a01ac0350176025401a80d32cb2149ca2f86e91146049c017814503b62fcc0b7820b1f6d034e069814f805e02540cc85851fc2029408394cf2531034e01a8095011e279c0998b5722f621ec9329237005e5ab45ac934b2fd6581c59440bba7820eb401a4099868a3b8a02cc1db2d1d00d604a803500b201bca708c2c80df532404a405980b200d404a808f166e04ec0ed958711463f4419d8fc280b300d404a815100b245ec43d923729c25f545094059811e45ec43d861b13ce2cdc09981f916b2026477b4035812a00d401781db00b24e1438394d72d1e4c44a75844d0e46055a02cc1db2d4e0514017808f00de2d6c0cc8059253101be29381db1c021424b1e808f0ac22d5c4938b5912560094037887910f64a1493287cd16520c6c23e83ca80df16242c3848d169a034c5a84059874257ca01ac02f012a023c1eb8035270a1c1ca75917b10f246d402c8b5b146a2ffc18d826d00e615da02cc095011e45ec43f88a910f6186c43c91b52d6e19549c2860d00b2195c9ca8b5700de0f8401787071aaa2d3c4a984930a46103424e9427122a1b0a037cb5716a212349874059a36a4e544f34035812a1424047814f22f621e443d887d236a186c974803516b228cc0ba815b2826195cb138179018e02bc187806502261274ba84035812a023c8bd887b0c3648dc43c84af0ac215d401a8b5b146a06640998657035a4d2c40e844f190d00d604a814f00de09dc8bd887d25d221ec30d8879236a119c28484af0ac215d439e81770266016432b81a30332504cb13881d02ba024401a844f0175068e047917b10f6186c0bb865707c204cc4a9929b032f4d0458b4177811e4a0c4f3414f812a1424047814f02ee065c5ac963d1949065e047917b10f648dc28484af032e2d6c51a819902664d2ca4341978a1212bc04795e70e7a2d5c0cc9486829f023c8bd887b0c3614242ba814f145632445a88c8f191a04cc32b81990e7a124c452844f032d05de04a808f1452538c5a7406f80de0254047917b10f6499491b817702f630220bbc08f0f9a0b24518414f8a12023c8bd887910f621f48da861b25d2053c13b8a2b16a204cc32b94132c4e02440ae8035017702ec60880ca829f45ec43d92651922323c64687cd180502c63858364811f023c058825b0002551463940db8276501a058c25b0002259c3bb843f12d6023c0b3856101b6092c0e792911b9650f49b78141028e1ca412c87f906e600949918553016231a4209972d05cd02c63bb81cf02ce4a4412c85550e3e259c4b5872907424dbc0a09323028e372c5d880b1089211bc16c82bf30420c1a058c77718ca02c4287848930424a1a06dc08f0a4e092c12d8167000225ac6358c1f039e04ec12c81a309aa56740bb80db029e31920bbc71f034614240e7896b18d2053c6328c672df621e44a68177250a0e84488877e88fb) (ReplayFast.packedGroup 6 0x6403783c505da02ac14b8d2104e602a21bbc019015635446a98f190153155c05483ab30f90bb61bb829707260e9414582ed1d150e9685c833721890e4e1428d6a86ef360c78c433f867237f2139cd511aba347a059cefd052e0dbc00c806f061e43241398f7101663a9419f8e5e86df006433f802f06de02541bb90fd27aa0db43b283de86ef00bc00c9533065a01bc33f89610eca17c21b7c0190cfe1da43b2836f005e54cc196801900de17c44b0436fa1fa5f421b3c01725610d8e33a806e86c33e7c7bb827f1cad0ccea8c806e8653157c06682f109b6631a192cf771f860cfc7fe425784ae0c7600088fa84af095c4b34301860201ba156c1f103da1194a90806e85030ab4258806e84af095c18e801900de25840f881ed03e617c43b2832505d60f146fc8329205e424c1409106865307bc1b395a6864b0c7412b801900de25840f681f30be21d940f88325217e3cbc19b8f2d2b650c76158825792be07b40f992a6805700acbd841e783b600640378961061e0f520e9c25f3016095a039c011005e006438393852d6e113403985dd0a7a109c183954104a6191c0e9831b1a663dec0f3431b80322dc40374307884e1054c72820a860b00443b6805f0ae2147c2ff42c98a22056c1d183812ffa05f2159c01111f63c72126c01900de0b241e4803c803f0c140374011849a006400f88c10b7e16c433e95c5056609d400842c980320d8c03742b3861e0932008c01900de00442d882011cb600bc10742b180320e5a126c96b000223fa101c527241a0dc2100ce3b056201ba0f3c33306c1076614c93dc82570accadc806e8197079c0f5836e8057013c095802b095e057c1e187990f761fec0278815019607644318377080e0eda0ecc8130ff61c6c3908329076e0dba0d9c4a92ff105ee0af94da80c301849aa40b1840202c209ac38b0a12156c2c58885104e21e440a83a502be61041e082272761010e284855b0085015e39e850d095e0e0438e802d231e4b94a0d80570bf604ac09a81a12e6e58c2072c3db2b4a14f2037c17b154200045fe8157006a146425980e507b601bc3828573036600bc3e596b72b4a114422684fb23ae4b9a0d9caa100022ff401a815700de2fbc0d985ee82f705ec60340e582f62a840008bfd01ca00d460340e5a87a302c0bd80e5154105ee550800117fa0b2447396b50a3e005c0ec8307049a080c0bd4307a3a23e443868ec683b32a8416488750e9e1614b52870d01aa21d4550800117fa0b2493a96a50e1a0764b5a802324522ca45f78e4d14150b2655080010592005c7f0417b82f62a82173c37d2ab903963a7800117fa039460342c9b0aa2ff20bdc8750e9e05ea112ccb700022bca0efc48d08c6124c0008aee8357266c000891683532c640008a70833b4594875916f0d7645a20cdce61208a115c820409981323bb20cbd6971f3d05d6032814e817f3ddcc4b82791f3d01c634f988080cf4f548064059a29e01c4824403d9eee3fec1458e568033006401c803d00ce327405f806700324a4c02c803d03bd02fe033803d1591019e0cd80190072039402c8067003202fc01c802f1b9e05d205fc0190072039400c8067005e373c02c89cf159e14441de406780ce00f400c8039017e2ae40cb8dd50345065e02c8067007a02fc55c8b4318ba006401c93a518b502fe0338019007200f464e80192526019c01e819700b20672033c019007203945578067003200e4072819725260b9a033c019007203946ea8a7700320c6c05f86331dce4884a208067012a1ba401c80e5032e4cac4e74197803202fc0ed808728c251e205fc03d032e309c05f801903364ee40cb803d007232740cecb550d9206a456441978032066c05f803901ca4ee417340bf803200e401e985f017d01661838018807b00640f0831c80330c6c0ce839300b20f3400c81970e0e06ac01e971e832f0674b56844480330674b56831b07260f341d0968f03aa01641648197003200840d58095044a2eda222c2c900320082164c19d032e0064564425b826e054462b419783c25a3a00cc19d003200d40cb81ab8e2611342b983932d6e50f428c867707b617fa0cbc035072601640cb4019803206740d590f514ed06ae12d8019059206aa12dc25b159d0b260ce831b03b64c4200cc019155d0b062c3959715c1096eb56819c80330cd400c803504b617bc0ce4019866a06741c9825b0032065c0a883931e8e04dc4e7425b80b2067622282c904b62b3416082c904b600bc557847708e20b2412d831b159e23fc4e7874b033911dec2f82c98592111623882c1002e0f9c56442c981ca0b2456642e7888a273a164c47101ca11da05fc1db063602fc16482e7203e22c223bcacb0abe2b3c53b8849151511c6160802f27710b9e0ed831b05ce02fa160c923058111be5658493158506b630d9237035a213c32b444f83325144a9c42c1889e5a340f08c9d089e5a340f082c12c0e077a218c48708621a2445386bc88cf124430787f6889f0394160d68d03c22b24b4681db2c0e2b344e785112ede21ec9328acf05822b2a222c445159e0ea453b444981ba182a222c511159a5594567443f95964e1c56044138c4a60221f4c16506610f5eaca957705690f0e09a812b0f250ef66c996e4811b18dc8d18db9011a5ca4ab340438cba465cacb403d83fa42a4021803d1a91)) (q (ReplayFast.packedGroup 6 0xb9c9d2807514d507ee0be83ab03f64dbc01a41fb82fa0eac09381b51fe20ea465141b582fa0eac0478b5682fb0bd40be8adb036a035417a8adb036a335c1d7808f03f506d617a817d186e2b6c1d781b5011e2d9c0cc917907521f8491b8fff26c2332a0dac2f5076e05f617a8adb075e09dc5b383d702fa06648c683a9253206d452043d785ea2b6c13b8b67075e0f5cabf88d287af0ebc17a8cd70e7a09dc93c8b6684ef0bd456d808f02f901be1eb806e80cf09dc033416d82da01ba071c27701c5006600c806e898709dc6d844c184ee20fa1ddc3bb00dd0fbe1f7806e831f063c03744bf8eb201ba25ac277240512c613b941c803b09dc00e401384ee004a252c2772051127e13b8f2a891309dc699448784ee549223fc2772e2911f64d2806e88ef09dc8f3447184ee2202232c2773259118e13b8de288af09dc90b445184ee171a1c6c2770719112613b98e2888b09dc327444384ee546a1ccc39900dd10fe13b96f8883309dcb8e42bf857e01ba20ac2771b6d101e13b8d7487bf09dc85f43db84ee567a1e9c2772a390f2e13b921a878f09dc44d40ab84ee02aa1e2c277237505160a2806e854f0a9c03742a9855201ba14fc29f00dd07fe0ff806e841f09dc107429b853601ba152c2a500dd0a7614e806e85430a840374299853201ba14ac29500dd0a46148806e84e309c403741fd83fa01ba104c2770411082e13b820a878719b40374319863201ba1e0c2770cfd0ef613b8680818b09dc06242b5856a01ba157c2af00dd0e5e339806e840b081403742ab855601ba1cac277072d0d9e13b83948183030403740c3818601ba008c56f0a2a005c9b78705287a3c6c1de83670eda012c3a4923b0022132a1dec0172b4a1c3cb5240e181c22dec037417d85ea0eac637405782b61cf4286838128561c7429480570f8e05f2069c0d300dd0ede0108ada875f33640008b108757023464d430786120c1a0bec22702f90e9600c80e3012a0e9401a85090ab6564c58843a5961634349d28d0a8727639c012437b867e1cd2183c019060e1c1cadd430780320e4c2f4837b074a1d1c18343a586ee0e4c2f480191b620d9c0524393ad6e0dee1bb80190fa10dde01c803684db3f6c7b482871f490046008826c81a7004406940df8022037a10bc011042d0a36008828c86df00449cb4369802224920c7c011031d0d16008870086870044b41433f80224b9a19ec0112a810c0e0088f308457004411542fb8022110a0a6c01102990bb6008940285af0044c8d42c18022106215fc0112d9508ee0089466840f0044b5841f7802251520f3c0111be10786008939a83b7004495041d3802248e20e5c011265d068e008923c82df004496c414580224602053c0110b8900960088024811b0c3c03ec1e105f501d60ed8207010e5184a3c820703b60c8417d8011040e076c19080a7003201bc0e583cb075a074c04382bf30f2149cbd7807d02ca05bc0d1814500ea1124bc38025011a045c05084ad047611fa0b7cac9040e076c053816f00ea2aba0b7c20703b60c84053801900de072c1e583ad03a60e840b78127012a0234578850915960b0443d861b09822c1c47b873d087d074e0f380a7840e021c0ed946128f200dc1038087064205bc00c833503a6076c1e582cb05ae51dc10381db0642029c19a808728c20064037852703ee19fc25840a7866a081c043832102de00640e981db28c2149cbd7983b0e6e4e240b296770e0a567416580a6840f076c7f08207007200641cb8dce85a30664ada423b806e076c18783cb05a6006433f803703b61364037419389d213dc0c9423986060b4411c823b1c250b469a8903a856304ac15e95de852f0dec19e427596be000453e4273af9a32b4660848b19a1026604c827306863dd2139cfcf06923d9a0bbc273310e05da139ceeb1dda0cdc771409981323bd2126ce650be108f6118823d1bcd06ee828834522d5065e0cb8fb2817f0a741228d68814f00640379521078e452204fc3a1003202fc0374037856209cc00c806f049a00bc04f80a703760124b678036814f0064017809f27aa0a5c0538095049a0f7a053c29704e609340538019005e027c9ea806f1192134c268851b073d081e00c824d005e027c103800b041216b4139806f04ea00da14bc09f0032378c184824d013e0064c96802f007e40a414b83d305a2043a14bc24d003201bc01b827284530a5c176833904523c3a176d0151ced0a5e719827d05060ce474441bb9eba0ebc0dd40b3a0260a5c19c80b2852f42e474c827b211d09ce126836f1ff509361b682b0816738cc78940a781660064017806f12c230a45fc809f06de029c1398de3325a00fc14b8ebf225209ec859824d22da097c167987e852f0064017806f12c22fe4716427386de027c0178c2901660064017806f12c22fe405390e91d7e09ec85991290e62093601785e32cee083c83c834b06d2441a059c011013e0dac00c802f205252f42d685af04ae550204fc09f015300640378961072d029e1758e2c813f02a404f836f005e00641cb8d33065e0cc4373876b0ae6029c1c440a986de093204fc36f013e0c3c00c806f1e5e5a2c811409f861e027c00c8c49072d027e059801901560dbc03783c5078e0e5c3b3875f05da0ddc05482731a66027c1d581a71a82399a139c01900de248419f8f088153) (q (ReplayFast.packedGroup 6 0x1b4c36681be84fb12149da426f84fa09dc054825715620a341498c35011e2ce4347881b061a30ec137963c85273d7c146c27704fa2ac414685850d1e0082146c68f04ee09f45588c35011e0dd459c427d84fa238c193801901520a344aa80a4851b0064054849f01490a16b4a950716e109f6054932084bf144433d97f4847b1c7c3c4422b8aba6332019c285006507ae0f5837a81cb0394a1e4229b0de07ca106c08f0565080e2418fca82f714340bd41f99cb60aba0f9d521055507ae226825683cb07cc37180a6829b095c0a641d389160b120cfc02f1f6d05a6017828c827b24dc563413b80022b0208fc797095620c48e8941911320c4c149819f0276000408f89d918fe2bec572974d0a26100c6d7949a823f04ec09e800103ca015c08f413b800205a453f411f93ae047c4e940578a1a074c1c0813b07b207ac02b41e58002275453e89071216015a08fc3e3023d067e28f8797095620c49bc91d128320a4c18985590002181c318819f0db619548ee86850c8223ec39e8001067e1cbc37481db0ea222f4462969110be272c13381f914e9074e9728535005906feaef82b4831715bc00b95c320c65c6c8e495df00dd035619a80d482ef0b4c36b40bd88fe0a52059c08f151d01360dc817f006e00bc1e9817703160134232803f094a118c054863304be0f140598249059e080c36a80bd06fa02d20dcc76508c607b41b38343006d069e6c083391a7d062e0c58655009a00bc25280a907a617b41e28228831711940059195009a00bc25283d30152069c144818a834f0f7c054418b9d360ce471e41898c2e39ca0c2ce8704fa3afa0c0ce571ff60a247d9404d805e12940bb804c823b13a408e41778eca0e520b4c3b504a2000413a8963027a047e24191608177028c017811f017600641c8986104ae02a40fb839e823f00641c887030ece00bc29380a304ae05a414d82912e4a26d4106811f04060024005800d09ee59ac0d381f707660bf40bb82e082d30064051818b005e6184054801f0312140c0c2818102d20dc478c966b0371062e1d5800117610626017986100320e4412b80a903ee0ecc17e81bf03163c0c0c4418b803200bc12b839103ee0ecc38187670e0a149c0518f271f36062c1b884fb067e08acb97827105c106fe6bd8d87066e35620c5c01907221c140178f9b014659ac793825703ee0bf41d987030ece1be4293817705c209c40538da90c0105de2fe81d31b52192a08fd725136a0642051c02f014606fc08f81770315047e3748019023e08f40f2411f8dd202a4017801700320b7c08f82ef147e3954664870519a6632c1d093c107cd047e15281bf023e02d2152c2df0032028c37480a9005e04c415288af1ded0b7e00c81bf15b6047e08f80a3054e3fdc7fd86b706023eca152c0a912ea04c493b979f077d06fe18c82a7005e095c00c83430721062e08f80a3054e00bc00c818b053617b40df85a5054a3ce45fa8034854b00bc12b801907221c143b38f2704560dc20dfc2a5015206fc77b42a5805e054411ec7050721062e05182a50151047e0518019023e062c1a683910dd202a401785ef0479062e017817786a60fa494b411f82ee028c01780a9031609cc382811e831702a4017818b269a224208fc11f054b0c7c7e8411f83fe4d340aa811f2f5d05de31b802f003205dc0a883fd287a0e420bbc0a3015205dc12482a5037f06fc7e842a59dd61844776423d83ca0fcc77b41e58152005c000836f1506272c93d8266817b02f40f290c521720ce479041e583ca08f419c8f230d523c7a11ed0c30d52431a0f2d0bb0d5242da05ec0bd0d5a1adc7a991010672448a05ed121017a0ce47a886b11ea902f687f86b12205028e05e8019002e0c040f18087005e095c209827303ee1c143b3875f03a60ecc17e803504e208f40518f2728c9028e00c80170602078c0438527054e140c0b2873703ca069c15780a305bd08f615383011b4e36a413880870a4e0a943258165047a079415742a59b52192c18a8d6505c21cb4420423d862a092417041e5860200bc12b82a529760afa05ec30104e600bc12b8302806700cc2ed845503ca4fc43f880010f6602f20dcc1b9047a0caa1d5ca7106de2a3a1d4d3c325d605ea1cfc2fd07663daa153c273054e1d9401780a9073e4b0c1c4439f8be202a2139c019072106d6139800103690a86184836705410b5e34c82d686df0e7c00080a906f20dbc0308ace86df0e7c1b743a5828200921cfc0a906f20e8c1da83910002005c0978ac9251e2b1a1b7c36f0002005c586436f8e3e1644054430d8626148c31884a9033e181c338866b06dd0bb6186830285cf11048bb865508e902a601782e70152307a173c02f04ef0004557422f92522aba10ecc6d00022b220fdc1cf28b9018e176806300490716204821d13a106d60da8afd09162b9a0dac495091a2b8a0ccc2ed038905f674d8e3d06823b020abd79b077902d611781990032276c0ab8017156a182452f8a5307820e7c52580b507c63abca42913882af276c0be8a6d02ae326a0ccc17d14da26dcb568a4082fb1ddc01acacb02fa0eac2b08035003206d40cc81fb04ee29b4ab6887b246e5df467b4277875246349d28ff126e229aa0fdc1b503f630a40be83ab006a161426783a483f705f41d5808f16ae05f41d582e703f609dc03a8a6c84ef) (ReplayFast.packedGroup 6 0x1d44e7808d0032061431886270c662b040be8a8d00d200bc1c18e130986062c07e8aa2830b06ac5668185064623ec03a81a7079a0e844e78ac90a225594b708ace8357061447d80750e621ba44e783b929020254557808d24f62b220d3c2ed016906160c281a386ee02d20c2ca8d030a08e40c580fb2641062e3248018830b50cc398801908c60f1c2f684c330d62364560417d951a2abc10481f482e736ac29782dc82c7084c55f4159828e0e920aac00f0dc6068c002402385d63dfc01181851d6600bc054804d1d82055410785af30a23a6c19d8ea680470bac144827b229e42cc054804d22e60564024834b00450566144914f005e0bac0269173015209ec859820f0b5e6144883833b225105560548049069605f20a6c73d0cba10c209ccbc700022a6208ec52706e5037e0f681f1050103064a180010981009606f96f1004902d61ca82728167037c384406fb10a0d74137405f888a1dc2010c02115b10176005820a80ab02cc5e34023a20e0d047ac400f8046023400740238a3e25fc09c8d4300be50fc00b85810ade47443869891311e0174250802307ee062c100946b00de19341aa400f80aa147c4bf81391a86017c00b800f037e0a0402e854324520b4ca35405d8a3e46b40818594801f370c28f897f287e1ba400787250b0217b417d83a1016a0b4ca3595ed06d2150cc48988f0e6e08441b9860d02b203040008155294605cc02e40c18f6202b41c0811c816b50fc2f6851f12fe04e46a1805f001e1c9400b8581040202d437e893f0e6e51acaf683690c4a628c2a182e3235a03dc2ca40b5808a370c09c943f0e4a147c2c088bb21de12942db80c1016a07740e3946f04ba053205ac00f287e17b417d83a1002e02d4253810302c607147e240b5801e50fc2f682fb21de0e8428f97291b861ba4392801727e603ec97681630e6e183405a41639b8625fc0b140b58f62071413b80b5221e443420e8e0e82e71f9c6354155835e09d208ec11d159504e6a1f800f03ed02d61288ae510b2274a02fc51f00be04e42ca405f821a04e48d6405d816a017c4fd8a39146e017451d41398a8626f208eca8d1582074c56240ad8002273a052c64d0c820a02007c97f0a3e005c0f681f104ae003c3788d4302560a04080953c801f095c0f881ed12fe147c00b86f1001e350c140400f802e147c4bf82570de2029409c8993015a06ac0f881ed001e16cc3928d4307f66434135812b023a265a09cc2570de2005c28f897f014a02b40d581f103da003c2d98725000224146a183fb321a2424095890f023b197424883e3020a457a056c9190002267a052c5bb0e4a0c84623407d8d0a5db2031c4b300fa0254052810106260294031854b09e614fc27480ad0b2e572409c8d4a815b0414052c4b3014a01f463f80630966471c2c940a5862602b40528d84815b02b403e84b300c6471c0aa81a7023a05cc69e841f070232aa08eca17023a01f4259805e834f029450b8d1682ab02946cc829f00c602fe2729234815b0a7c27a84e9054a0f4cac0407d9b4201f4052c02f053e13d42748449071e1cd203ec4b3097201f4052807d0966018c8e380ad017e0d443d640bf897212dc197807c815b01f425b84b9005e0cba052c049069e055203ec07d1b1e360405280a90536069c19d83d31b6502966cd807d814a01f412282b71ace3684054829b08ee4b4414182b280fb12cc25c80ad009201f40178154815b02b41c3807c815b0294056829b1a4e0294056829b1126006408e84b300c6471c6cb845913aa000451c40ad823a12cc03191c700fa00bc0548449015a362c6928d151a72363422c841f026e291a056c37d017e02b469140bf867234da056c4b300c6471c6be8d131afe116420f8a46814b0a7494e84f509d202941e98734814b0294150836a814b12cc03191c71b0a1eb46bc85ed017e358a04fc09518d5018eb1c806280fb36146b18d7880c701f404f81ff0032092415380a92b62018c85684e909e610ec14980a5082e18dc14b90ad0159092603184e909e610ec29f86310b3200120ffc4e909e60ad421d40639b4213a4279843b086e56c414980a5002e0ad400c82a70522018c054841709ee469414b80ad896634e46928d8f1ada362c1f980011409018e00c81ed0a9e152c25c84f309ee07fc12491a503c6018c07b80ac856b18dc23842b39a3a34ac1a08d22852713cc274809f0876178c224829b053e153425b84b309ea14fc27487710e2e1cca052c04509e613a404f843b0c6e61d204fd34d09ea13a439b407d805e368202fc095147a00044ec403980be006415a80a500be006403e80390792027a02fc0a500be00e400c829306da0a12149c05f007201f400c83c105260c5c1ed804d2881017e03e8039005e0c6a01cc64700be00648f080390779029600c82b3072a0294323801905660ef42f4807d07ea006415a82b3814a0acc01b807d1fe60ae418783d08573006415c95d285670ddc99040a585660f5418880a48567029400c80390729029600c803700fa2dc400c8037078201f404fc3072b7d01f603e80fb01fa0acc1ea407d8566027c68c832100fa029204fd2110032027c1598a48813f0acc080809e856b0c441e0409f813e0f3a159c377072a0a9a157c4450aad0aae17b8e2a854b17a4024820a84ef09dc558429380320a161428a48851b)))) (q (q (ReplayFast.packedGroup 6 0x264b1b84552395064609180810502090430c417b832209ba026c03906261a3c353821b28f204840e3829302aa036402680932c0a0be40da817b02de201c13482d90389069e189829b087e002c23f81a685370c4c0d395db0031054e1268123083a026200bd34d0c6209bc1ce8153002e0e2214bc29901ce0b8a0c8c039052e02da0b2c10100b104fe0b2813f032102d601c97cf0926125405a424b8c1e092a046d117223a116474f4039811a00e20d5c12d00df04840d58212802f005c0374293802e5f12148c017118d037e00b80de814b005c052428d802e0fd2144c01705190a1e00b884c850b005c41a4283802e112a140c01711b109ee00b833284f3005c1584277802e0c1213ac0170559066e00b819a82db005c0b640d3802e034a139c01716e109b600b84be8387005c0e1426b802e0d12070c01701c1074600b81d08453005c1144201802e0802133c017201d06fe00b81be84bb005cad2425b802e3aaa0f9c01703e5096600b8eac84ab005c8a14251802e3aa2127c0171db1093600b913a8493005c84e423d802e433211dc017226d08e600b90708457005c3b64221802e3ac210fc0171fb9084e00b90488423005c823420f802e40fa095c0170255083600b82808413005c7a34207802e43420ffc0171da507ee00b8f8083f3005c7d241f7802e376a0fac0171db507c600b8ece83db005c7c941e7802e42520eac0171d95074e00b910a838f005c75941c5802e41d20dcc01722a506d600b8ede835f0a2405541ab850e02aa0d3c017050902de00b91128073005c01c80b68347078c1b04193802e0aaa0c5c0170441061600b8fd682ff005cadf417d97620004546417b802e44ca0b7c01722a1055600b90a6827b005c6a341358002047c54e412d802e10ccae9412584364132091c0171c39048600b90d4823b52b410540e588d2187a05dc41d08aa61c4c2d40b580022b82055c017229d02a600b95d28147005c1274067802e15cc84b954d06b2019c68d4099802e451204ac0171491020600b914a80fb005c7ec4075802e5a5202cc0171fc100de00b826c805f005c02c4023802e1d82002c0170009008600b99308033008c00bc037005e006401083b1002d00de0178019006d014e086809a80933e7c7bb82791f6500d62ad8509075100be0d18366804300bc9e08017806a014c01b8017011e2afa00bc02f002e008201bc035015200bc00b81e30092054401b8ef6809301f400b803503c602a403a804926de3bdc0bf80a31ffa0d1c7e84075802e00d40f180a900ea4dbc040809880eb005c01a81e31eee086c28c84bb015200bc03a8feb287a05fc15380a307e23fec19284592402395a024c017006a078c01790350092048c7e180950886028a04ac0a91ffa0cec7e8407d802e00d40f180b50a3200d4054802f0e0a15cca1e95850ff20c92037c6e300dd017e00b857100bd008e01190d480eb13242639585064900d601a8075005e618203ac0750a4e00bc12b807d04b2081c090812480fb00d41b380ba80e30bf4026c939011e087201ac0350a4e00bc05493890e6248cc391804d2e8e0932026c0a9005e06449a6832d1df900d629380a9006a01343989233032209541c4404d810e0c2c01a80a9005e51940b3816501460cc40268890806b00d4184803506ce0c0201ac52700fa02d404380350e5a09840dc81fb014500d605a807d0e4600bc732811d04ae02a439886370c5e08ec0f0919b006a1514090876b2b3a0a9c87e86470bbd00d601787310c6e095c03e8723023a02d431781e104761c94a20808728c20db427f84fb09ea005c6e580ab006a03dc03884ac806b1dac2a08035002e0254b5081b481571da48eb409585fa126a03ec07d016902060bf80a280fb6374293873307fa00bca1e8f5d00fa372c1e580a280fb021cc6e85270e660ff4a1e807d06da0d9c0fd80ba80fb00bc7ae87650ece149cbd7819328ba13f405181b903f23c9c05582ae80f300fc21f40739d3e115410f911880d75d0c63840538002005c03c8ac8806f0fcc000836f139604dc13340078f362b0c01b8abf159e1c7c49c8277000e2b3493f98cf261a234c4e785090a1e4b1c5638ac1045605242928034800f00dc55f88fb00a62b1c00382c12902273c09a8a8c80a700dc55f936f099e049c39f89ce8063079c3474007959600dc55f917b110a209c003812d1519001e5658037157e45ec43e883d10f6211443c9285236a156c28484bb11f223f410d8007159e24e438f931b0ef608f43bf8a770a6e1d0c3a08ac50d0a1a1c06c9735158611bc560813d280e0f9422e845b10da00c435487a50dda10bc214840500d5001e0038a77006e2afc8bd887f115221f4974850911f61c946e589cf02be0e0495f817b2762049c13b806506160ec49fd89fd0162104c0408acd158a05bc210878d00fa07f2003c037157e45ec43d92650c36156c284836f07464a6429d805305e253f41758037157e23ec1bc838104ee273cb2f81fd010e527c56680071ab61d5c0aa865506ae0afc0df4053806e2afcbbc917a806f00dc05a8053075a0c3c1e6405380a629dc0be808d15922b3c237817280a702345648037159a00640be8acb0cbe08344e7851100a600dc05a81d52685014e5678ac32b2e014c43d403780ea00dc47d80e5012a05f40398aaf04b6273a01bc03702fb) (q (ReplayFast.packedGroup 6 0x74055802f007a3b0c055812b008e18ac4178853083a114c24c804a807b002401e801c808f0aec143402f84a20a2c107400b801200bc013804700390026013801d00160024023c6d10d9e028a004c1c700160024091804700a6017c00e81230012002c0238053017e148c0d9800480a7009c00e80a301f2093c0fa862103fd011e0918009004e007402380a3021a014c0fd92d500f9011e005804700bf00742f482530486141a023c01d001611241ac8253054a011c06385e90012018c013811107ba115c1e0850705d20904a0c8fab23ae51a40e04047801617a4147801c8017048c00480270016007405580a3008e017c128823925aa08ea02fc10d00be01f431081fa80bf062412c4059894e0132029c02701460074023c10d01e9008e03a801c8017008c0558009003a0af400586d3038e07140b78099023601640da400b8bc60074129820b0016008c055800500be0302004c01d056e0024029801d048a009c05185e30239002600e82450bd2082c004831309ca0862013c01d0626009c00e815500ce011c0828101000a1a0c06596c30156099c15e82830d6a0a12025c2bd0095019e00e80c502aa009c055801d04f2012c3558ec3007b043401e404b84420a2c10840278142009c033804b26dd019e03380a10482089c91d40c586160f1a050c067078102760348075861600ca013c067004e179cb94801d051e05fa033c3130039009e00e89c1004e019c36886cf1c21019e1e08241044d009e6c484b31382011c2f3801d09f2103c18983c1083209040f084b4803b048403a8027008e27042f38d890a2e007406281d9013a0284033824d04aa13e4207842b02ae425c11f4067878213940f0806684ab048403a80271382362428b824d20da3844203812c849b048403a802709522702013c027049a00120efc1df1436084a126c02700ea0484126810324d20f02126c51f00ea009c0d9d1eb0781009e03a80270366013203ac1210356576c03a412182420062123c1e3021d090e2538004848315c4002423f94b60ef20abc5430c8607840ab412184e604847f980a88243048411f84a9009a06ac8e48026847f044c16a86da8243048c3238241009a08fc08982cd0241089ec4880048243177432391e10c6a04840e28227006508fe2ee823e8483090420b91c9025909062ee8647004e478211fc6cd23c103d697781f680b303d402c42358e6a1c2c1ad803e8463059c0d04027804e0a02117c4a90099068611f839281971a0cb94403f837e5c140f9402b87020e8c286857b253245ec01f97ff04be0b240d08879103246d4065802a844b10340264223869209520d1c51d0099055617a8154811b14e4295924a80e701cc04640398072068a038c03900e101ae01c806a82c700e40b141c180720702060c0390181087601c821c83bf00e40ef421b807208ba109c0390449082601c82fc840700e412341e5807224d20f1c03903c5070e01c8c68837b00e455f41b9807225a20d4c03912c9069e01c8c66832300e4512418f8072259a0bec039169505ee01c83b282db00e46394169807231c20aac03918dd0496092804c82a70224026413b84066444354878a8147028c09cc439009904d601c8ac5000231a2092cff71fde106c7f540b7a46e04cc9a58e7a814f029c6739590814f3ecc7f781051cad024e0fe826081031c2c213405b83fa0fbc209836504e205a2026c13b009901563838276809b00e4632403f82c214441c08d44806700e40be40278d9a054a00bc0e90091000e001862704ae18741898027002e06fc0f98647014e0a24318826f0d4e048402681c7013202a41098033049a4b7c0b686fb0126082200bc003024a009c1898017007e01360908213046202da01fc039000218c4057826f177e2f0401f86f308162f1201fc0390ad6000409c8055091e143c16881a8802f00e4001861d0c62049401383130d1e095c00b804d15222a4c54e805b0272225c0d58879007e4a1493f8a9a80b71a3c09a404d802e09bc1c280b6802f00e40928a8f004e0c4c00b80651551005e01c800315a6005c318812300722b44569883101fe2b642478098802f00e4001863115a20494547861d0c4e009c189825713a201a40d5804d041a09c405380170245013601c863115a22a3c4e8806906261b14366804d1c4a123c24185a315b1013614b803b00b500fe189836304f609c41354003804e0c4c0d58039007e049401383130d4e05ec0908081042608d409c804d02aa000c0b7869b0d8e0264b0f80010f5505ee01f8257031e0bfa01fc027007d0496319821b004e0c4c13782570d4e084c0908081007e04b40c783c3072e51e40268155000605bc34a8dc904860544448820903ca024e1a481b88007173c8f6888b111a47143f6963700064fba026c5cf0532071c2e182230fe6071443882cf23da05ba01fc0810426173c18981210d4e083436a82cf05aa07140de81b4804f0c4c35381a7004e00fc36a86dd009a080404981210156055409280ed0369024e0d38313004e00fc36a86a7009a09b4398404d859e0b540908081038a58040da403f84de18ccba3803f30d1009e0d38257031e009c28f826f1f2a1cdcb859747007f00340e14027834e095c0c782a9052a0134b85803f004e1fe414a82a906261a9c09081c702aa0934049817b02e2064436286cd02de) (ReplayFast.packedGroup 6 0x73c0158155004e146c0b385830966649c019936b103e209494292c7004a00542af927f0b0e00dc0a98725031a14140a380470462033c0ac4025839e059c0138573025e4dbcb6b80371f06050438f940b0efe154c0d281350d0a0092001c03b006a087400186ed256e00da01fc03102a900d601c821d300200ec293800b007e00dc0308379006a038c10d403f843a600401d852702c20e8c013800b006204bc0aa80150652157c01a973b0cba00f201ac37f06f200cc10d808703fa052409f84208017000410e8027158e14242ad8035007260041d194fd2532604cac9803b318e0dfc29d821b006e00c429382eb0066597c3928155010e1bfc00a832908fa5fbc0fe800b0caa083201ac21d006a4adc0019545007500d60008ac7006a087401b86ed0076059c0e79927128a00ca01ac071256e00ae1d0821d0006253401d401b83fa02c401f400382aa1444000807b002a5fd443c887b250a211493f8037007a11bc00d80af0005006e32e855f08c2542c0468135136600e2001c0152fea21e4942927f006e1c9401e865d0006000400f887f115221ec93288450036019412f8127004616140b88083026a01e41f08089158e00d425e802b0436010c01c805b0e760ec4019878d05e61afa044c0150fae1f12041c9b301ba091a03dc1550a2200f4acb888500f63e5a03ec0c7021d01ee2c283a300e24fec01c40038006005400480650035016e180805a80f3157413e406f8e9e0352036c0030775004e2f4801280d71ddc035401187720042033c41707f1013621a804c80c710dc026405f893a013202ec0830099014e318804c8097022c026404980f60132023c41100990116291804c807b0b6c0d3403b815a064201cc26502f900de064816c805f06a400088f8804f0c740c740238372000447e402189060b9a00ec0df01a5002e0f7800a80375fd4288815f07024eba00cc73b0e7a00540018398802f0d7ca7883648007000c02380170035000e00c809b0032000c00b95db006d0066001800901fe00ec0ec80190bd234640458017082a58240924019802e0252001c0170302006400b801d027a000c0cb401d86b201e400440038c8e00642f4801704ea000c24380130e8e1d7419e4019851a005e00480170046041c0c240178626005c24081552832009a00bc017000600648d740178006005c00cc1070011005e189815503be120400b94272356154c15e82c70392006407e80890072285c0104019a84e15442a5840d0afe04441c68faa802f0c4c0aa80dd03bd000e2a085710032000c189815503be5afc0134003800615cc01797290032005c01e801d009a011420d8251035e08f2022c207035e096200ec019005e000c00b80090a8215c401e818101de080424085450116022400e81e3284e07340ef817702a900f6001802f0012576c07d809a802f00bc20a8008800700bc2f480190ae21504001803d002e09ca01ec481062611440aa81df291e009a001c02f0bd200642b88541008a12c4001848102aa10b423d81de805f00642b88541007a00bc0248101025901260bf80a905760c4c0aa81df284e009a017c0190ae21504017806e808f03ec004403d807a00dc096803d803212042b88541007a0c4c0aa81df004e523ca13845107ba03c412e8438807b00642b88541005f1204189815503be009ca47942701d609e2013c04d016a1244109401981320064011c10b001100660118027015e0062013c099004602bc3b18009004e285c2f48273098651047f94027821602a2011c023001203fc04c402380360bac053401b803209cc054801780063fca00acacd000205a2006c2710019000e00a870700050056115867106c60c4c0d5801504e6000ca408012802b541ca408d18802702f402e8294801b029400685c10b6a16b41b4400d814a17040f9800d00265c3c04a82be8027004c0aa8015001a083432280a50b8216d42d681f30066005c00d86392d7e025415f81df2cd23894871823320a1005e00b801302aa005400dc0a50339005e0098015001a02942e085b50b5a07cc31c851f002e0afc061966908224744b624017802600540d9820c802702942da81f3041a0f0c009801b0432005c171401b802a029431986da802b07cc10680ff002a00241e140158b7a17042da801503e6040c10680490289005605281f301da0b8c07f8103041a00342e083c1057e0854011400d841a07cc2e0804b02aa003400d80a5008e1514017801502f6082417280ed01d203749f9803c802b003400a816b004e0012023c4b9041a190c322804702f6160caa94047841a07cc02580a505ca03b407480dd01b20824023404b89120f0a023c1550b3600f60ef9156805f170407380fb05ca06640bd402781b2075c0d04023aeca00ca00ec50109e20f1c20a843480170b2c10b40098012059400e4009804e048c0048dc5001600bc0e3803d0046083c0f8804b008e028c12d85dd085a0a4422a841d0122013c23480e50f761ee43df882f0f4e1ebc42a83ed07d601b405c84970bae25b2023c0090096071c023801c8097002400e802f0c8e0c2c15b80530065008e011802f0096191c004801d056e014e22b818a8097071c13f8123009608dc0f3404b838e048c01e8009032609fc01382490bb6371400e80bb04b6011e0869558807b002400e82bb02fd00be09180270012))) (q (ReplayFast.packedGroup 6 0x2c32e8011001e00dc002838b05e600a401c802d24fe100446880d908f222a4b5d81348027003400e805d002e004c25d972907fe16bc040401fa74a06f200ec03d001a005c0058491002a0f8c00c84bb003a003c00f81d702f608248aa401f87c60064bcc800a803b010403340198016003c01b8059094200f4a4e81348027003c01b80050026086a00bd26902125062006c011000a05c400680090002086c0a881371b990046005800f006e001403280110002002410d81370026506402c84a1007a04ec09a40138e960052008c065001b003c00580270022005401b8585004600bc0028009004a086c341806f03ae06f402880388017055444c8135007a11040078037003215e4002811f062612ac0de800b000214340998021034616748f581d7002a00e40b1815b25ee497410d87c905860194004400b8de60552002c00500750026002803b00120034009821d0a220004386800b026a005c0de9277011e21ec0f1801f01ba21140878117000e02bc24084a3024e00f40aa936f0f8a00541f0865d08bd005e009800280032b1c000809e8017001401d8013043a144401385190e1a00f4b7d887b108a002c01b812f002a005c1f080790cba0b5c0aa401780261c3428c84d1024e001401d821d0a22000c0de934100ea001a005c013043a001401d8511007a1c3428c800b07c24abc2688015024e579c0aa8313000e0072005c013043a001401d8511007a5bec43e883d10f6211443c8485001201e432a800b002e634c39d873d0736005200bc6850d12055400f8053045e1b5a005c403084610943068069001600ca009c03d001a005c563800f006e06f408f8155004e004400a88a1026a005c007800d158e00dc0de811f02aa009c0088015004a1a0c0eb803903ca10f438696a51f22052c0a180050076004c05980330d0a0e2c1514025894204d4450803c802f003c01b800d004e000404f8f910e1a00440a596a500d6005c24080590956128401e8135000a00ec28983e1002600cc101806908e5005e013800d0002027c7c88017002200542b681270012007c007800500761a0c08981d7015e00e4104844e802f034406b81ca80270024a1c800a801b0024002803b004e12ec2868013037a04cc00f8007004a003c019803703fa104c02a800d002a4e940ed8039002e075c06c80c3021d009600481bd003e001401d81330a1a001c012800f006d0096002803b0a1a06f40998009003e001c2b384af0af200940aa84ab113200649f9803d026a075c220802102c6207402988570f0204e2003c03b043a023c003803903c602bc03e8546804b06f4002803b0266009401c8163005600d401f805908ce00f201fc51f001206f400f8005007604cc2b3850d095e5064089806b015e22ac01e83e107c611ac0318225026900d6002803b037a15e406380f7282650643f0806b006306b401e402b800a00ec01580c701ba504c09a87e1016e00f2015c009003e001401d81330a1a043c08b80af00b222ac1f1803c804b002400f80050076075c06c811709020164125803c80270014009821d001e00dc08f81550002002401d801f004a00e40eb80d924d2045c21e805909421f0409a4025801e00dc01d802700ae015400a40138b0a000a005c3010125001e0479627007100160058003037a004c0e78039043a001401b8071274a61ec7f8801526e2027a002c00b000e009c01880048027002c10e80130072023c00ec0030379004e0038009003e002c10e803d0026007401b81730902121408b80dd0269004e01e800b043a004c2498173006d0076013803e8027001c0fb8009003e07e400981350d46037410f810f03aa1ab4061804f015662640ec81ec8027002c10e84930aba163443d923710f2001c2208003036e06f40b184e30362031c057810e8017001c0ee803d0f86016425584a1026a0554290800f006e5174c468038800f021c003821b001604240e8400b80161f0c10e400b807a001c10d80870066054c247800b070a0074012807f010e041c0c382291e9e004c3fc8072804b00f42478184803b054c01e848f01f60612005c1530a1e00f42ae848f0b1221ec91b81bd011e058c965803d000e086c0a981bd01b6027c28d808f0072143c2ae848f0b1221ec932808700fe002c00e86552e16009437484d10376050478a8fc8804b50f43a98014803b146c0438e4f020e061c0df89b509a1002e247850f0e721fe42f585e70336088ca4b400782a601fc00581bd000e0774083810901f60874287982310f600f401284cf002a2f4c7d087390b5616bc2f3801c804b123c04f80672dbd001e00581530252027c003803d284254d2003c153000e002c10e812900fe027c01e806725f9001e00581530a42009401585010306067c00397710d06032c2a0809f08f200f408c81c2800f054c0438033000e002c25584a102aa070c01e8085006900ae0058153010e00cc003807f00ca00ac25584a102aa070c01e8851006b019404f94212a2264fc32d402b8d06027c01e8067023204d444c8155045a5442012c15300ca031c07980dd0d06070c04f846d0079002e03b807f004e000c0ee800b02ce03640d0400b8006021c01c803306fe0e8c007817b03a5001e307982b02a9000e10e800b0006009c01283b90062005401b927f11aa0004c088006804b000c01a821d0016) (q (ReplayFast.packedGroup 4 0x6f40aa8313000a0004005821d011e00e42a380c724ee21ec91b816302e2078c2b092cb022900060058005043a06f4047803926b20e84006800700020554251803d026a586c34298ad00e1001e005821d011e00e42b08005029e027400340018d4e1204005821d000a49dc43e883d0a22049c098813304360004004803300d2183c13184288013001409980010262086c093803d0016087418580090902144407f806d002a065400d40078016087404780390ac20014288817102ea001a006c00d045e0552006c00d0016001410e81bd011e00e49ac83a124ee21ec0b1805f007a04d49df8045002a02dc04b8000801b002c002821d037a023c01c807126b1002e28f800b001e00dc0068017002a0044000856f004a165c0eb8039003e0044000851f001e00dc005800d002e0054012856f0b2e075c01c802f000a008c028821b0e1a5a947c8815b074e033408380fb01de1a9c01e80e11ff2228410281eb046a04d422384ff08f100460078037001a005c00a800b0a3e004400284af0a1a006400e805d009601240198013004e0bcc1c580290072075c2cb8541004200f2013c0150032003c01b873d0016009c01581d701b2068401e850103d2013409a860d029900ae00281bd02661434008800f006e15e401c816302b605e401887c88043) (ReplayFast.packedGroup 2 0x16000c005821d000a05c40de8561011e00e40f18547018e0004003800902aa0c4c08b8065009605741c1803280130024005821d092600f2004c001001608740de8005011e05c40f18184800f00040058005043a06f4047817103c6001c24a8184800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35674 : (runProg 6 (evenMask 217) (s35674,get4 s35674 0) p35674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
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
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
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
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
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
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h29 h30 h64 h72 h78 h87 h91 h92 h93 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35674 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R Z7401 u92 92),(R u1 Z3 1)⟩,⟨Z924,Z4947,Z924,Z924⟩,⟨Z1784,(R (R (R Z5456 u29 29) u93 93) u102 102),Z1784,Z1784⟩,⟨(R u113 Z2604 113),(R Z6809 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3762,(R Z7569 u30 30),(R u72 Z179 72)⟩,⟨Z1102,(R Z5067 u78 78),Z1102,Z1102⟩,⟨Z2049,(R (R (R Z5727 u29 29) u93 93) u102 102),Z2049,Z2049⟩,⟨(R Z2785 u102 102),Z6966,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u72 Z393 72),(R Z4150 u78 78),Z7724,(R u72 Z393 72)⟩,⟨(R u87 Z1228 87),(R Z5176 u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2239 107),Z5853,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2979,(R Z7193 u30 30),Z2979,Z2979⟩⟩,⟨⟨Z592,(R (R Z4536 u29 29) u93 93),Z592,Z592⟩,⟨(R u27 Z1419 27),(R Z5290 u102 102),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6518,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3237,(R (R Z7311 u16 16) u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,Z7430,(R u65 Z31 65)⟩,⟨Z992,Z4989,Z992,Z992⟩,⟨Z1856,(R (R Z5599 u29 29) u93 93),Z1856,Z1856⟩,⟨Z2661,Z6863,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z227 65),Z3818,(R Z7600 u30 30),(R u65 Z227 65)⟩,⟨Z1135,(R (R (R Z5091 u29 29) u78 78) u93 93),Z1135,Z1135⟩,⟨(R u72 Z2084 72),(R (R Z5748 u29 29) u93 93),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u87 Z2831 87),(R Z6995 u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z437 65),Z4196,(R Z7759 u92 92),(R u65 Z437 65)⟩,⟨(R u72 Z1244 72),Z5202,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u107 Z2275 107),Z6044,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 (R u27 Z3019 27) 43),Z7234,(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨(R u45 Z633 45),Z4586,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1572,(R (R Z5341 u29 29) u93 93),Z1572,Z1572⟩,⟨(R u49 Z2491 49),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3339,(R Z7332 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3660,(R Z7455 u30 30),(R u65 Z65 65)⟩,⟨Z1008,Z5017,Z1008,Z1008⟩,⟨(R u45 Z1892 45),Z5621,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),(R Z6918 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3875,(R (R Z7643 u30 30) u92 92),(R u72 Z276 72)⟩,⟨(R u87 Z1180 87),(R (R (R Z5139 u29 29) u78 78) u93 93),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2177,Z5769,Z2177,Z2177⟩,⟨(R Z2865 u64 64),(R (R Z7036 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z489,Z4248,(R Z7784 u30 30),Z489⟩,⟨Z1317,Z5241,Z1317,Z1317⟩,⟨(R u109 Z2315 109),(R Z6234 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3117 45),(R Z7259 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z753,Z4694,Z753,Z753⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5374 u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z6719,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3403,(R Z7351 u16 16),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,Z7497,(R u65 Z130 65)⟩,⟨(R Z1041 u92 92),Z5045,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1967,Z5649,Z1967,Z1967⟩,⟨Z2750,(R Z6937 u30 30),Z2750,Z2750⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4079 u29 29) u93 93),Z7669,(R u87 Z343 87)⟩,⟨(R u87 Z1196 87),(R (R Z5157 u78 78) u102 102),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u43 Z2222 43),(R Z5794 u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4428 u29 29) u93 93),(R (R Z7822 u64 64) u128 128),(R u43 (R u27 Z531 27) 43)⟩,⟨(R Z1356 u92 92),Z5270,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2333 45),(R (R Z6348 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3193,(R Z7294 u16 16),Z3193,Z3193⟩⟩,⟨⟨(R u72 Z823 72),Z4921,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1731,Z5401,Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z6775 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3462,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,Z7411,(R u65 Z19 65)⟩,⟨Z931,Z4953,Z931,Z931⟩,⟨(R u43 Z1802 43),(R (R Z5460 u29 29) u93 93),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2617 113),Z6824,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3773,Z7576,(R u72 Z185 72)⟩,⟨Z1111,(R Z5072 u78 78),Z1111,Z1111⟩,⟨Z2054,(R (R Z5732 u29 29) u93 93),Z2054,Z2054⟩,⟨Z2795,Z6971,Z2795,Z2795⟩⟩,⟨⟨(R u72 Z397 72),(R (R Z4158 u78 78) u102 102),(R (R Z7732 u64 64) u128 128),(R u72 Z397 72)⟩,⟨(R u87 Z1232 87),(R Z5182 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2243 43),Z5862,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2986 124),(R (R Z7201 u64 64) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z606,(R (R Z4540 u29 29) u93 93),Z606,Z606⟩,⟨Z1427,Z5294,Z1427,Z1427⟩,⟨(R Z2457 u16 16),(R Z6540 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3261 u128 128),(R Z7318 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z7436,(R u1 Z36 1)⟩,⟨Z996,(R (R (R Z5004 u29 29) u93 93) u102 102),Z996,Z996⟩,⟨Z1863,(R (R Z5604 u29 29) u93 93),Z1863,Z1863⟩,⟨Z2666,(R (R Z6882 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z237 65),Z3829,Z7608,(R u65 Z237 65)⟩,⟨Z1140,(R Z5096 u78 78),Z1140,Z1140⟩,⟨(R u72 Z2094 72),Z5754,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2841,(R Z7002 u30 30),Z2841,Z2841⟩⟩,⟨⟨Z460,(R (R Z4211 u29 29) u93 93),(R (R (R Z7765 u64 64) u92 92) u128 128),Z460⟩,⟨(R Z1279 u29 29),(R (R Z5211 u29 29) u93 93),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u45 Z2298 45),(R Z6068 u30 30),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3037 107),(R Z7238 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z676,Z4618,Z676,Z676⟩,⟨(R u27 Z1591 27),Z5347,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2505 49),(R (R Z6628 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,(R Z7337 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R (R (R Z7460 u30 30) u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1019,Z5024,Z1019,Z1019⟩,⟨(R u109 Z1931 109),(R Z5626 u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3880,(R Z7650 u92 92),(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 Z1184 87),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2201,Z5774,Z2201,Z2201⟩,⟨Z2870,(R Z7056 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z501,Z4274,(R Z7788 u30 30),Z501⟩,⟨Z1327,Z5246,Z1327,Z1327⟩,⟨(R u109 Z2320 109),(R Z6264 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3139 109),Z7268,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z774,Z4732,Z774,Z774⟩,⟨Z1665,Z5378,Z1665,Z1665⟩,⟨(R u49 Z2523 49),(R Z6732 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3433,(R (R Z7356 u16 16) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z161,Z3721,(R (R Z7511 u64 64) u128 128),Z161⟩,⟨(R Z1065 u23 23),Z5050,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2006,(R (R Z5710 u29 29) u93 93),Z2006,Z2006⟩,⟨Z2757,Z6944,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z381 72),Z4094,(R (R Z7684 u64 64) u128 128),(R u72 Z381 72)⟩,⟨(R u87 Z1200 87),(R Z5161 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2226 107),Z5803,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2946,(R Z7176 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4515 u29 29) u93 93),(R (R Z7841 u64 64) u128 128),(R u107 Z547 107)⟩,⟨(R u27 Z1362 27),Z5275,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2337 45),(R (R Z6448 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3204,(R (R Z7298 u16 16) u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4927,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1749,Z5410,Z1749,Z1749⟩,⟨(R u113 Z2555 113),Z6781,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3467,(R Z7379 u16 16),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3555,Z7415,(R u65 Z23 65)⟩,⟨Z936,Z4965,Z936,Z936⟩,⟨(R u107 Z1819 107),Z5477,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2649 u60 60),(R Z6843 u92 92),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3797,Z7586,(R u1 Z195 1)⟩,⟨Z1126,(R Z5079 u78 78),Z1126,Z1126⟩,⟨Z2061,(R (R Z5737 u29 29) u93 93),Z2061,Z2061⟩,⟨(R u87 Z2817 87),Z6977,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u72 Z401 72),(R Z4168 u78 78),(R (R Z7737 u30 30) u92 92),(R u72 Z401 72)⟩,⟨(R u87 Z1236 87),(R Z5189 u78 78),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2249 43),Z5871,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2990,Z7216,Z2990,Z2990⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4552 u29 29) u93 93),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1558,Z5301,Z1558,Z1558⟩,⟨Z2476,(R Z6556 u92 92),Z2476,Z2476⟩,⟨Z3318,(R (R Z7322 u16 16) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R (R Z7444 u30 30) u92 92),(R u1 Z40 1)⟩,⟨Z1000,(R (R Z5008 u29 29) u93 93),Z1000,Z1000⟩,⟨Z1879,Z5610,Z1879,Z1879⟩,⟨(R u124 Z2671 124),Z6904,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z256,Z3847,Z7628,Z256⟩,⟨Z1145,(R Z5117 u78 78),Z1145,Z1145⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5759,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2847,(R Z7006 u30 30),Z2847,Z2847⟩⟩,⟨⟨Z471,Z4218,(R Z7774 u30 30),Z471⟩,⟨(R Z1305 u93 93),Z5216,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u45 Z2306 45),Z6140,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R Z7247 u64 64) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4644 u102 102),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u87 Z1618 87),(R (R Z5363 u29 29) u93 93),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2509 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3375,(R Z7341 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R (R Z7478 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1027,(R Z5031 u102 102),Z1027,Z1027⟩,⟨Z1953,Z5632,Z1953,Z1953⟩,⟨(R u113 Z2726 113),(R Z6927 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z3884,(R Z7655 u30 30),(R u87 (R u72 Z329 72) 87)⟩,⟨(R u87 Z1188 87),(R Z5148 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2205,Z5779,Z2205,Z2205⟩,⟨Z2882,(R (R Z7081 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R Z508 u78 78),Z4296,(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z508 u78 78)⟩,⟨Z1342,(R (R Z5261 u29 29) u93 93),Z1342,Z1342⟩,⟨(R u109 Z2325 109),Z6302,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3179 u64 64),Z7283,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z809,(R Z4911 u78 78),Z809,Z809⟩,⟨(R Z1675 u128 128),Z5383,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2527 49),(R Z6765 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3439,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z165,Z3735,(R Z7532 u30 30),Z165⟩,⟨(R u87 Z1072 87),(R Z5057 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2021,(R (R Z5715 u29 29) u93 93),Z2021,Z2021⟩,⟨Z2771,Z6954,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z385 72),(R Z4122 u78 78),(R Z7689 u92 92),(R u72 Z385 72)⟩,⟨Z1216,(R (R Z5166 u78 78) u102 102),Z1216,Z1216⟩,⟨(R u107 Z2230 107),(R Z5819 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2968 u60 60),(R Z7183 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z565,(R (R (R Z4524 u29 29) u93 93) u102 102),(R (R Z7850 u64 64) u128 128),Z565⟩,⟨(R u27 Z1382 27),Z5280,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u109 Z2358 109),(R Z6458 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3208 u128 128),(R Z7303 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4933,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,Z5434,Z1756,Z1756⟩,⟨Z2575,Z6788,Z2575,Z2575⟩,⟨Z3495,(R Z7388 u16 16),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,Z7423,(R u65 Z27 65)⟩,⟨(R Z986 u91 91),(R Z4983 u102 102),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1841,Z5495,Z1841,Z1841⟩,⟨(R Z2653 u60 60),(R Z6850 u30 30),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u1 Z207 1),Z3811,(R (R (R Z7596 u64 64) u92 92) u128 128),(R u1 Z207 1)⟩,⟨Z1131,(R Z5083 u78 78),Z1131,Z1131⟩,⟨(R Z2072 u8 8),(R (R Z5742 u29 29) u93 93),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u87 Z2822 87),Z6988,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u72 Z405 72),(R Z4182 u78 78),(R Z7750 u92 92),(R u72 Z405 72)⟩,⟨Z1240,Z5198,Z1240,Z1240⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6000,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2999,(R Z7228 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u45 Z622 45),Z4568,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5308,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R Z2484 u128 128),(R Z6582 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3325,(R Z7327 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,(R Z7451 u92 92),(R u1 Z45 1)⟩,⟨Z1004,(R Z5013 u102 102),Z1004,Z1004⟩,⟨Z1886,Z5615,Z1886,Z1886⟩,⟨Z2677,Z6913,Z2677,Z2677⟩⟩,⟨⟨(R Z269 u8 8),Z3866,Z7639,(R Z269 u8 8)⟩,⟨(R u87 Z1176 87),(R Z5122 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5764 u102 102),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,(R (R Z7015 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z477,Z4236,(R Z7778 u30 30),Z477⟩,⟨Z1310,Z5237,Z1310,Z1310⟩,⟨(R u45 Z2310 45),(R Z6194 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(R Z7255 u92 92),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩,⟨⟨Z738,Z4676,Z738,Z738⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5369 u29 29) u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2513 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3384,(R Z7345 u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R (R Z7487 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R Z1037 u92 92),Z5037,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1962,Z5642,Z1962,Z1962⟩,⟨Z2745,Z6933,Z2745,Z2745⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z4056,Z7663,(R u87 (R u72 Z334 72) 87)⟩,⟨(R u87 Z1192 87),(R Z5152 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2213 43),Z5785,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2890 u128 128),(R Z7138 u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z512,(R (R Z4328 u29 29) u93 93),(R (R Z7811 u64 64) u128 128),Z512⟩,⟨Z1352,(R (R Z5266 u29 29) u93 93),Z1352,Z1352⟩,⟨Z2329,Z6318,Z2329,Z2329⟩,⟨(R Z3183 u30 30),(R (R Z7289 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z813,(R Z4915 u78 78),Z813,Z813⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5388,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3455,(R (R Z7365 u16 16) u30 30),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3758,(R (R Z7563 u64 64) u128 128),(R u72 Z173 72)⟩,⟨Z1096,(R Z5063 u78 78),Z1096,Z1096⟩,⟨Z2044,(R (R Z5720 u29 29) u93 93),Z2044,Z2044⟩,⟨(R Z2781 u102 102),(R Z6961 u92 92),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u72 Z389 72),(R (R (R Z4145 u29 29) u78 78) u93 93),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u72 Z389 72)⟩,⟨(R (R Z1224 u8 8) u23 23),(R (R Z5171 u78 78) u102 102),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R u107 Z2235 107),(R Z5837 u102 102),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2973 124),Z7189,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4532 u29 29) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u27 Z1414 27),(R Z5285 u102 102),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6498 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3232 u64 64),(R Z7307 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z906,(R (R Z4941 u29 29) u93 93),Z906,Z906⟩,⟨(R Z1779 u102 102),Z5441,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2590 49),(R Z6797 u30 30),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3501,(R Z7392 u16 16),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,(R Z7402 u30 30),(R u1 Z4 1)⟩,⟨Z926,Z4948,Z926,Z926⟩,⟨(R u43 Z1789 43),(R (R Z5457 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),Z6814,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3763,Z7571,(R u72 Z180 72)⟩,⟨Z1105,(R Z5068 u78 78),Z1105,Z1105⟩,⟨Z2050,(R (R (R Z5728 u29 29) u93 93) u102 102),Z2050,Z2050⟩,⟨(R Z2786 u102 102),Z6967,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u72 Z394 72),(R Z4152 u78 78),Z7727,(R u72 Z394 72)⟩,⟨(R u87 Z1229 87),(R Z5177 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u107 Z2240 107),Z5855,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2983 124),Z7194,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z593,(R (R Z4537 u29 29) u93 93),Z593,Z593⟩,⟨(R u27 Z1421 27),(R Z5291 u102 102),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6520,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3252,(R Z7314 u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,Z7432,(R u65 Z32 65)⟩,⟨Z993,Z4990,Z993,Z993⟩,⟨Z1858,(R (R (R Z5600 u29 29) u93 93) u102 102),Z1858,Z1858⟩,⟨(R u124 Z2662 124),(R (R Z6868 u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z231 65),Z3823,(R Z7601 u30 30),(R u65 Z231 65)⟩,⟨Z1137,(R Z5093 u78 78),Z1137,Z1137⟩,⟨(R u72 Z2085 72),(R (R Z5749 u29 29) u93 93),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R u87 Z2833 87),(R Z6997 u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4202,(R Z7760 u92 92),(R u65 Z440 65)⟩,⟨Z1245,Z5204,Z1245,Z1245⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6058,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7235,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u109 Z657 109),Z4588,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u27 Z1578 27),Z5342,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u49 Z2495 49),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3351,(R (R Z7333 u16 16) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,(R Z7456 u30 30),(R u65 Z66 65)⟩,⟨Z1009,Z5019,Z1009,Z1009⟩,⟨(R u45 Z1904 45),Z5623,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2712 113),(R Z6919 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3876,(R Z7647 u92 92),(R u72 Z285 72)⟩,⟨(R u87 Z1181 87),(R (R (R (R Z5140 u29 29) u78 78) u93 93) u102 102),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2178,Z5770,Z2178,Z2178⟩,⟨(R Z2866 u64 64),(R Z7053 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z495,Z4250,(R Z7785 u30 30),Z495⟩,⟨Z1321,Z5242,Z1321,Z1321⟩,⟨(R u109 Z2316 109),(R Z6236 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3119 45),(R Z7260 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z756,Z4696,Z756,Z756⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5375,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6722 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3417,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3716,(R Z7502 u92 92),Z139⟩,⟨Z1042,Z5046,Z1042,Z1042⟩,⟨Z1968,Z5652,Z1968,Z1968⟩,⟨Z2751,Z6938,Z2751,Z2751⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4080 u29 29) u93 93),(R (R Z7677 u64 64) u128 128),(R u87 Z345 87)⟩,⟨(R u87 Z1197 87),(R Z5158 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2223 43),(R Z5795 u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2928 113),(R Z7173 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4452,(R (R Z7829 u64 64) u128 128),(R u43 (R u27 Z532 27) 43)⟩,⟨(R Z1357 u92 92),Z5271,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2334 45),(R Z6366 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3201,(R Z7295 u16 16),Z3201,Z3201⟩⟩,⟨⟨(R Z826 u78 78),Z4922,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1742,Z5403,Z1742,Z1742⟩,⟨(R u113 Z2552 113),(R Z6777 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3463,(R Z7375 u16 16),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,Z7412,(R u65 Z20 65)⟩,⟨Z932,(R (R Z4955 u29 29) u93 93),Z932,Z932⟩,⟨Z1807,(R (R Z5462 u29 29) u93 93),Z1807,Z1807⟩,⟨Z2626,(R (R Z6828 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z186 72),Z3793,(R (R Z7577 u64 64) u128 128),(R u72 Z186 72)⟩,⟨Z1114,(R Z5075 u78 78),Z1114,Z1114⟩,⟨Z2055,(R (R Z5733 u29 29) u93 93),Z2055,Z2055⟩,⟨Z2801,(R Z6972 u92 92),Z2801,Z2801⟩⟩,⟨⟨(R u72 Z398 72),(R (R Z4159 u78 78) u102 102),(R (R Z7733 u30 30) u92 92),(R u72 Z398 72)⟩,⟨(R u87 (R u72 Z1233 72) 87),(R Z5183 u78 78),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨(R u43 Z2244 43),Z5864,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2987 124),(R Z7205 u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4546 u29 29) u93 93),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1430,Z5296,Z1430,Z1430⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6542 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3262 u128 128),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,Z7440,(R u1 Z37 1)⟩,⟨Z997,(R (R Z5005 u29 29) u93 93),Z997,Z997⟩,⟨Z1866,(R (R Z5606 u29 29) u93 93),Z1866,Z1866⟩,⟨Z2667,(R Z6892 u30 30),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R (R Z7611 u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1142,(R Z5098 u78 78),Z1142,Z1142⟩,⟨(R u72 Z2095 72),Z5755,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2843,(R Z7003 u30 30),Z2843,Z2843⟩⟩,⟨⟨Z463,(R (R Z4212 u29 29) u93 93),(R (R (R Z7768 u64 64) u92 92) u128 128),Z463⟩,⟨(R (R Z1301 u91 91) u93 93),Z5213,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u45 Z2299 45),Z6094,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3042 107),Z7240,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4632 u102 102),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u87 Z1606 87),Z5348,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2506 113),Z6648,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,(R Z7338 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,Z7464,(R u65 Z70 65)⟩,⟨Z1021,Z5025,Z1021,Z1021⟩,⟨(R Z1939 u102 102),(R Z5628 u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2719 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3881,(R (R (R Z7651 u64 64) u92 92) u128 128),(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1185 87),(R (R (R Z5144 u29 29) u78 78) u93 93),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2202,Z5775,Z2202,Z2202⟩,⟨Z2872,(R (R Z7059 u16 16) u30 30),Z2872,Z2872⟩⟩,⟨⟨Z505,Z4276,(R (R (R Z7790 u30 30) u64 64) u128 128),Z505⟩,⟨Z1338,(R (R Z5258 u29 29) u93 93),Z1338,Z1338⟩,⟨(R u109 Z2322 109),(R Z6270 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3143 109),Z7270,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z775,(R Z4904 u78 78),Z775,Z775⟩,⟨(R Z1672 u92 92),Z5380,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2524 49),(R Z6748 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,(R (R Z7357 u16 16) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3722,(R Z7512 u92 92),(R Z162 u8 8)⟩,⟨(R Z1067 u29 29),Z5052,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2017,(R (R Z5711 u29 29) u93 93),Z2017,Z2017⟩,⟨Z2762,(R (R Z6945 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u72 Z382 72),Z4102,(R (R Z7686 u64 64) u128 128),(R u72 Z382 72)⟩,⟨Z1201,(R Z5163 u78 78),Z1201,Z1201⟩,⟨(R u107 Z2227 107),Z5805,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2953,(R Z7177 u16 16),Z2953,Z2953⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4516 u29 29) u93 93),(R (R Z7842 u64 64) u128 128),(R u107 Z551 107)⟩,⟨(R u27 Z1365 27),Z5276,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2338 45),Z6452,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3205 u128 128),(R Z7299 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4928,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1753,Z5411,Z1753,Z1753⟩,⟨(R u113 Z2556 113),(R Z6783 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3488,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,Z7419,(R u65 Z24 65)⟩,⟨(R Z959 u23 23),(R (R Z4980 u29 29) u93 93),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1828 107),Z5479,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2650 u60 60),(R (R (R Z6847 u64 64) u92 92) u128 128),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R (R Z7587 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1127,(R (R Z5080 u78 78) u102 102),Z1127,Z1127⟩,⟨Z2063,(R (R Z5738 u29 29) u93 93),Z2063,Z2063⟩,⟨Z2818,Z6978,Z2818,Z2818⟩⟩,⟨⟨(R u72 Z402 72),(R Z4170 u78 78),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u72 Z402 72)⟩,⟨(R u87 (R u72 Z1237 72) 87),(R Z5192 u78 78),(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨(R u43 Z2251 43),Z5986,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2991,Z7223,Z2991,Z2991⟩⟩,⟨⟨(R Z616 u92 92),Z4554,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1560,Z5302,Z1560,Z1560⟩,⟨Z2479,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2479,Z2479⟩,⟨Z3321,(R (R Z7323 u16 16) u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R Z7445 u92 92),(R u1 Z41 1)⟩,⟨Z1001,(R (R Z5010 u29 29) u93 93),Z1001,Z1001⟩,⟨Z1882,Z5611,Z1882,Z1882⟩,⟨(R u124 Z2672 124),Z6905,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z265,Z3848,(R (R Z7629 u64 64) u128 128),Z265⟩,⟨Z1146,(R Z5118 u78 78),Z1146,Z1146⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5760,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z472,Z4226,(R (R (R Z7775 u30 30) u64 64) u128 128),Z472⟩,⟨(R (R Z1306 u91 91) u93 93),Z5218,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u45 Z2307 45),(R (R Z6168 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R Z7248 u30 30) u92 92),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4648 u102 102),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1621 u91 91) u93 93),(R (R (R Z5365 u29 29) u93 93) u102 102),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u113 Z2510 113),Z6694,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3378,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,(R (R Z7482 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1028,(R Z5032 u102 102),Z1028,Z1028⟩,⟨Z1955,Z5636,Z1955,Z1955⟩,⟨Z2731,(R Z6928 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z330 72),Z3885,(R Z7656 u30 30),(R u72 Z330 72)⟩,⟨(R u87 Z1189 87),(R (R Z5149 u78 78) u102 102),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2206,Z5781,Z2206,Z2206⟩,⟨Z2885,(R Z7086 u30 30),Z2885,Z2885⟩⟩,⟨⟨Z509,Z4306,(R (R (R Z7796 u30 30) u64 64) u128 128),Z509⟩,⟨Z1343,(R (R Z5262 u29 29) u93 93),Z1343,Z1343⟩,⟨(R u109 Z2326 109),Z6304,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7284,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z810,(R Z4912 u78 78),Z810,Z810⟩,⟨(R (R Z1676 u92 92) u128 128),Z5384,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2528 49),(R Z6766 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3451,(R (R Z7362 u16 16) u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3737,(R Z7534 u30 30),(R Z166 u8 8)⟩,⟨(R u87 Z1084 87),(R Z5058 u78 78),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2032,(R (R Z5716 u29 29) u93 93),Z2032,Z2032⟩,⟨Z2773,(R (R Z6958 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z386 72),(R Z4126 u78 78),(R Z7693 u92 92),(R u72 Z386 72)⟩,⟨Z1219,(R (R Z5167 u78 78) u102 102),Z1219,Z1219⟩,⟨(R u107 Z2232 107),(R Z5830 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2970 u60 60),(R Z7184 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z579,(R (R Z4526 u29 29) u93 93),(R (R Z7851 u64 64) u128 128),Z579⟩,⟨(R u27 Z1383 27),Z5281,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2361 109),(R Z6460 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3209,(R Z7304 u16 16),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4935,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,(R Z5435 u102 102),Z1771,Z1771⟩,⟨(R u49 Z2576 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3496,(R Z7389 u16 16),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,(R Z7424 u92 92),(R u65 Z28 65)⟩,⟨Z989,Z4984,Z989,Z989⟩,⟨Z1849,Z5502,Z1849,Z1849⟩,⟨(R Z2654 u60 60),(R Z6851 u30 30),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R Z7597 u30 30),(R u65 Z221 65)⟩,⟨Z1132,(R Z5086 u78 78),Z1132,Z1132⟩,⟨Z2080,(R (R Z5743 u29 29) u93 93),Z2080,Z2080⟩,⟨(R u87 Z2823 87),(R (R Z6991 u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4184 u78 78),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u1 Z414 1)⟩,⟨(R u72 Z1241 72),Z5199,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u107 Z2272 107),(R (R Z6028 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 (R u27 Z3015 27) 43),(R Z7229 u30 30),(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩,⟨⟨(R u45 Z625 45),Z4574,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5309,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R Z2485 u128 128),(R Z6586 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3326,(R Z7328 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3653,(R (R (R Z7452 u64 64) u92 92) u128 128),(R u65 Z62 65)⟩,⟨Z1005,Z5014,Z1005,Z1005⟩,⟨Z1887,Z5616,Z1887,Z1887⟩,⟨(R u49 Z2682 49),Z6915,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3868,Z7640,(R Z270 u8 8)⟩,⟨(R u87 Z1177 87),(R Z5123 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2155,(R Z5766 u102 102),Z2155,Z2155⟩,⟨Z2859,(R (R Z7026 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z478,Z4237,(R (R (R Z7781 u30 30) u64 64) u128 128),Z478⟩,⟨Z1311,Z5238,Z1311,Z1311⟩,⟨(R u45 Z2311 45),(R Z6198 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3105,(R (R (R Z7256 u64 64) u92 92) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z746 u16 16),Z4688,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5371 u29 29) u93 93),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6715 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3385,(R Z7347 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R (R Z7488 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1038,Z5040,Z1038,Z1038⟩,⟨Z1964,Z5645,Z1964,Z1964⟩,⟨Z2746,Z6934,Z2746,Z2746⟩⟩,⟨⟨(R u72 Z335 72),Z4064,Z7664,(R u72 Z335 72)⟩,⟨(R u87 Z1193 87),(R Z5153 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2214 43),Z5788,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2891 u128 128),(R Z7140 u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4340 u102 102),(R (R Z7814 u64 64) u128 128),(R u43 Z519 43)⟩,⟨Z1353,(R (R Z5267 u29 29) u93 93),Z1353,Z1353⟩,⟨(R u45 Z2330 45),Z6320,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7291 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u72 Z820 72),(R Z4917 u78 78),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5389,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3456,(R (R Z7366 u16 16) u30 30),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3759,(R (R Z7565 u64 64) u128 128),(R u72 Z174 72)⟩,⟨Z1098,(R Z5064 u78 78),Z1098,Z1098⟩,⟨Z2046,(R (R Z5723 u29 29) u93 93),Z2046,Z2046⟩,⟨Z2782,(R Z6962 u30 30),Z2782,Z2782⟩⟩,⟨⟨(R u72 Z390 72),(R (R (R Z4146 u29 29) u78 78) u93 93),Z7708,(R u72 Z390 72)⟩,⟨(R (R Z1225 u8 8) u23 23),(R Z5172 u78 78),(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R u107 Z2236 107),Z5838,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z2975 124),Z7190,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4533 u29 29) u93 93),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1415 27),(R Z5286 u102 102),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6502,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3234 u64 64),(R Z7308 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z907,Z4942,Z907,Z907⟩,⟨(R Z1780 u102 102),Z5442,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2591 49),Z6798,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3505,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3524,Z7406,(R u1 Z8 1)⟩,⟨Z927,Z4950,Z927,Z927⟩,⟨(R u43 Z1793 43),(R (R Z5458 u29 29) u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2614 113),(R Z6819 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z181,Z3764,Z7573,Z181⟩,⟨Z1107,(R Z5069 u78 78),Z1107,Z1107⟩,⟨Z2051,(R (R (R Z5730 u29 29) u93 93) u102 102),Z2051,Z2051⟩,⟨Z2787,Z6969,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z395 72),(R Z4154 u78 78),Z7728,(R u72 Z395 72)⟩,⟨(R u87 (R u72 Z1230 72) 87),(R Z5179 u78 78),(R u87 (R u72 Z1230 72) 87),(R u87 (R u72 Z1230 72) 87)⟩,⟨(R u107 Z2241 107),Z5858,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2984 124),Z7198,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z596,(R (R Z4538 u29 29) u93 93),Z596,Z596⟩,⟨Z1424,Z5292,Z1424,Z1424⟩,⟨Z2435,(R (R Z6534 u30 30) u92 92),Z2435,Z2435⟩,⟨(R Z3258 u128 128),(R Z7315 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R (R Z7433 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z994,(R (R Z5002 u29 29) u93 93),Z994,Z994⟩,⟨Z1859,(R (R Z5602 u29 29) u93 93),Z1859,Z1859⟩,⟨(R u124 Z2663 124),(R (R Z6873 u64 64) u128 128),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3825,(R Z7602 u30 30),(R u65 Z232 65)⟩,⟨Z1138,(R (R Z5094 u78 78) u102 102),Z1138,Z1138⟩,⟨Z2092,(R (R Z5752 u29 29) u93 93),Z2092,Z2092⟩,⟨Z2834,(R Z6999 u92 92),Z2834,Z2834⟩⟩,⟨⟨Z455,(R (R Z4209 u29 29) u93 93),(R (R (R Z7762 u64 64) u92 92) u128 128),Z455⟩,⟨(R u72 Z1246 72),Z5206,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u107 Z2277 107),(R Z6062 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7236,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4604,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u27 Z1579 27),(R Z5344 u102 102),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2496 49),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3352,(R (R Z7334 u16 16) u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R Z7457 u30 30),(R u65 Z67 65)⟩,⟨Z1016,Z5020,Z1016,Z1016⟩,⟨(R u45 Z1905 45),Z5624,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2713 113),(R Z6920 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3878,(R Z7648 u92 92),(R (R Z298 u78 78) u102 102)⟩,⟨(R u87 Z1182 87),(R (R (R Z5141 u29 29) u78 78) u93 93),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2180,Z5772,Z2180,Z2180⟩,⟨Z2867,(R Z7054 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z499,(R (R Z4270 u29 29) u93 93),(R (R (R Z7786 u30 30) u64 64) u128 128),Z499⟩,⟨Z1322,Z5243,Z1322,Z1322⟩,⟨(R u109 Z2317 109),(R Z6248 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3134 109),(R Z7261 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z772,Z4702,Z772,Z772⟩,⟨Z1653,Z5376,Z1653,Z1653⟩,⟨(R u113 Z2521 113),Z6724,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3418,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3718,(R Z7503 u30 30),Z141⟩,⟨(R (R Z1063 u23 23) u29 29),Z5047,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z1969,(R (R Z5708 u29 29) u93 93),Z1969,Z1969⟩,⟨Z2754,Z6939,Z2754,Z2754⟩⟩,⟨⟨(R u87 Z346 87),Z4086,(R (R Z7681 u64 64) u128 128),(R u87 Z346 87)⟩,⟨(R u87 Z1198 87),(R Z5159 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u43 Z2224 43),Z5798,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),(R Z7174 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4513 u29 29) u93 93),(R (R Z7836 u64 64) u128 128),(R u107 Z542 107)⟩,⟨(R Z1359 u92 92),Z5272,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2335 45),(R Z6416 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3202,(R Z7296 u16 16),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4924,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1743,Z5407,Z1743,Z1743⟩,⟨(R u113 Z2553 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3464,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R Z7413 u92 92),(R u65 Z21 65)⟩,⟨Z933,(R Z4958 u102 102),Z933,Z933⟩,⟨(R u107 Z1815 107),(R (R Z5463 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,Z6831,Z2628,Z2628⟩⟩,⟨⟨Z187,Z3794,(R Z7579 u30 30),Z187⟩,⟨Z1122,(R (R (R Z5077 u29 29) u78 78) u93 93),Z1122,Z1122⟩,⟨Z2057,(R (R Z5734 u29 29) u93 93),Z2057,Z2057⟩,⟨(R Z2810 u23 23),(R Z6973 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u72 Z399 72),(R Z4162 u78 78),(R (R Z7734 u30 30) u92 92),(R u72 Z399 72)⟩,⟨(R u87 Z1234 87),(R Z5186 u78 78),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2246 43),Z5865,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z2988 124),Z7207,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z613,(R (R Z4548 u29 29) u93 93),Z613,Z613⟩,⟨(R Z1439 u60 60),Z5298,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6550 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3263,(R Z7320 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z7442,(R u1 Z38 1)⟩,⟨Z998,(R (R Z5006 u29 29) u93 93),Z998,Z998⟩,⟨Z1875,(R (R Z5607 u29 29) u93 93),Z1875,Z1875⟩,⟨(R u124 Z2668 124),(R Z6901 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z244,Z3843,Z7614,Z244⟩,⟨Z1143,(R Z5101 u78 78),Z1143,Z1143⟩,⟨(R Z2096 u102 102),Z5756,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2844,(R Z7004 u30 30),Z2844,Z2844⟩⟩,⟨⟨Z466,Z4214,(R Z7769 u30 30),Z466⟩,⟨(R (R Z1302 u91 91) u93 93),(R Z5214 u102 102),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u45 Z2300 45),(R (R Z6098 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3080 124),Z7244,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4636 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u87 Z1607 87),Z5350,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2507 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3372,(R Z7339 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,(R (R Z7467 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1022,Z5027,Z1022,Z1022⟩,⟨Z1947,(R Z5630 u102 102),Z1947,Z1947⟩,⟨(R u113 Z2720 113),(R Z6925 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3882,(R Z7653 u30 30),(R (R Z325 u8 8) u23 23)⟩,⟨(R u87 Z1186 87),(R (R (R Z5146 u29 29) u78 78) u93 93),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2203,Z5777,Z2203,Z2203⟩,⟨Z2878,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z506 u78 78),(R Z4284 u102 102),(R Z7791 u30 30),(R Z506 u78 78)⟩,⟨Z1339,(R (R Z5259 u29 29) u93 93),Z1339,Z1339⟩,⟨(R u109 Z2323 109),(R Z6280 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3145 109),(R (R Z7271 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z776,(R Z4908 u78 78),Z776,Z776⟩,⟨(R (R Z1673 u92 92) u128 128),Z5381,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2525 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3436,(R (R Z7358 u16 16) u92 92),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3724,(R Z7526 u92 92),(R Z163 u8 8)⟩,⟨(R (R Z1068 u23 23) u29 29),Z5053,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2018,(R (R Z5712 u29 29) u93 93),Z2018,Z2018⟩,⟨Z2764,Z6946,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z383 72),Z4104,(R (R Z7687 u64 64) u128 128),(R u72 Z383 72)⟩,⟨Z1212,(R Z5164 u78 78),Z1212,Z1212⟩,⟨(R u107 Z2228 107),Z5806,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2964,(R (R Z7178 u16 16) u92 92),Z2964,Z2964⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4520 u29 29) u93 93),(R (R Z7845 u64 64) u128 128),(R u107 Z556 107)⟩,⟨(R u27 Z1371 27),(R Z5277 u102 102),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2339 45),(R Z6454 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3206 u128 128),(R Z7301 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4931,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1754,Z5417,Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R Z6784 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3489,(R Z7384 u16 16),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z7421,(R u65 Z25 65)⟩,⟨(R u87 Z968 87),Z4981,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1833,(R Z5481 u102 102),Z1833,Z1833⟩,⟨Z2651,(R Z6848 u30 30),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z201 1),Z3800,(R (R Z7588 u30 30) u92 92),(R u1 Z201 1)⟩,⟨Z1128,(R Z5081 u78 78),Z1128,Z1128⟩,⟨Z2066,(R (R Z5739 u29 29) u93 93),Z2066,Z2066⟩,⟨(R u87 Z2820 87),Z6980,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u72 Z403 72),(R Z4172 u78 78),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u72 Z403 72)⟩,⟨Z1238,Z5195,Z1238,Z1238⟩,⟨(R u107 Z2269 107),(R Z5990 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2992,Z7225,Z2992,Z2992⟩⟩,⟨⟨(R Z617 u92 92),(R Z4558 u102 102),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1563,Z5305,Z1563,Z1563⟩,⟨(R Z2482 u128 128),(R Z6572 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3322,(R Z7325 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R Z7448 u92 92),(R u1 Z42 1)⟩,⟨Z1002,(R (R Z5011 u29 29) u93 93),Z1002,Z1002⟩,⟨Z1884,Z5612,Z1884,Z1884⟩,⟨Z2673,(R Z6908 u30 30),Z2673,Z2673⟩⟩,⟨⟨Z267,Z3854,(R Z7633 u92 92),Z267⟩,⟨Z1147,(R (R Z5119 u78 78) u102 102),Z1147,Z1147⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5761 u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,Z7009,Z2852,Z2852⟩⟩,⟨⟨Z474,Z4230,(R Z7776 u30 30),Z474⟩,⟨Z1307,Z5221,Z1307,Z1307⟩,⟨(R u45 Z2308 45),Z6176,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7249 u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4666,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1625,(R (R Z5367 u29 29) u93 93),Z1625,Z1625⟩,⟨(R u113 Z2511 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3380,(R (R Z7343 u16 16) u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3696,Z7484,(R u1 Z101 1)⟩,⟨Z1031,(R Z5034 u102 102),Z1031,Z1031⟩,⟨Z1956,Z5638,Z1956,Z1956⟩,⟨Z2734,(R Z6930 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z331 72),Z3886,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u72 Z331 72)⟩,⟨(R u87 Z1190 87),(R Z5150 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2210 43),Z5782,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2888 u128 128),(R Z7098 u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z510 u78 78),Z4318,Z7797,(R Z510 u78 78)⟩,⟨Z1350,(R (R Z5263 u29 29) u93 93),Z1350,Z1350⟩,⟨(R u109 Z2327 109),(R Z6314 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7287,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u72 Z811 72),(R (R Z4913 u78 78) u102 102),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5385,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2529 49),(R Z6767 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3452,(R (R Z7363 u16 16) u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3741,(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z167 u8 8)⟩,⟨(R Z1093 u93 93),(R Z5060 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2038,(R (R Z5718 u29 29) u93 93),Z2038,Z2038⟩,⟨Z2775,Z6959,Z2775,Z2775⟩⟩,⟨⟨(R u72 Z387 72),(R Z4132 u78 78),(R Z7695 u92 92),(R u72 Z387 72)⟩,⟨(R (R Z1222 u8 8) u23 23),(R (R Z5168 u78 78) u102 102),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u107 Z2233 107),(R Z5831 u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2971,(R Z7186 u16 16),Z2971,Z2971⟩⟩,⟨⟨Z585,(R (R Z4528 u29 29) u93 93),Z585,Z585⟩,⟨(R u27 Z1384 27),Z5283,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6464,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3210 u128 128),(R Z7305 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z894,Z4936,Z894,Z894⟩,⟨Z1772,Z5437,Z1772,Z1772⟩,⟨(R u49 Z2579 49),Z6794,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3498,(R Z7390 u16 16),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,(R Z7425 u30 30),(R u65 Z29 65)⟩,⟨Z990,Z4985,Z990,Z990⟩,⟨Z1850,Z5505,Z1850,Z1850⟩,⟨(R u124 Z2659 124),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3816,(R Z7598 u30 30),(R u65 Z225 65)⟩,⟨Z1133,(R Z5087 u78 78),Z1133,Z1133⟩,⟨(R u72 Z2082 72),(R (R Z5745 u29 29) u93 93),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u87 Z2828 87),(R (R Z6992 u30 30) u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z429,(R Z4186 u78 78),(R Z7755 u92 92),Z429⟩,⟨Z1242,(R Z5200 u102 102),Z1242,Z1242⟩,⟨(R u107 Z2273 107),Z6034,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3016 43),Z7230,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u45 Z627 45),Z4576,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5312,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R Z2486 u128 128),(R Z6594 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3327,(R Z7330 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R Z7453 u30 30),(R u65 Z63 65)⟩,⟨Z1006,Z5015,Z1006,Z1006⟩,⟨Z1888,(R Z5617 u102 102),Z1888,Z1888⟩,⟨(R u49 Z2688 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z271 u8 8),Z3873,Z7641,(R Z271 u8 8)⟩,⟨(R u87 Z1178 87),(R Z5126 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2175,(R Z5767 u102 102),Z2175,Z2175⟩,⟨(R Z2861 u64 64),Z7032,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z483,Z4239,(R Z7782 u30 30),Z483⟩,⟨Z1315,(R Z5239 u102 102),Z1315,Z1315⟩,⟨(R u45 Z2312 45),Z6206,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3108 45),(R Z7257 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z747 u16 16),Z4690,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5372 u29 29) u93 93),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),Z6717,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3388,(R Z7348 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3712,Z7489,(R u65 Z126 65)⟩,⟨(R Z1039 u92 92),Z5042,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1965,Z5646,Z1965,Z1965⟩,⟨Z2748,Z6935,Z2748,Z2748⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),(R (R Z4077 u29 29) u93 93),(R (R Z7666 u64 64) u128 128),(R u87 (R u72 Z336 72) 87)⟩,⟨(R u87 Z1194 87),(R Z5155 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2216 43),(R Z5789 u102 102),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2892 u128 128),(R Z7141 u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u43 Z521 43),Z4352,(R (R Z7816 u64 64) u128 128),(R u43 Z521 43)⟩,⟨(R Z1354 u92 92),Z5268,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2331 45),Z6334,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3189,(R (R Z7292 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R u72 Z821 72),(R Z4919 u78 78),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5396 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6773 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3458,(R (R Z7367 u16 16) u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z175,Z3760,Z7567,Z175⟩,⟨Z1099,(R (R Z5065 u78 78) u102 102),Z1099,Z1099⟩,⟨Z2047,(R (R Z5724 u29 29) u93 93),Z2047,Z2047⟩,⟨(R Z2783 u102 102),Z6963,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u72 Z391 72),(R (R (R Z4147 u29 29) u78 78) u93 93),(R (R Z7711 u64 64) u128 128),(R u72 Z391 72)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z5173 u78 78),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u107 Z2237 107),Z5839,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z2976 124),Z7191,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4534 u29 29) u93 93),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 Z1416 27),(R Z5287 u102 102),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6506,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3235 u64 64),(R Z7309 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z920,Z4943,Z920,Z920⟩,⟨Z1781,(R (R Z5454 u29 29) u93 93),Z1781,Z1781⟩,⟨(R u113 Z2602 113),Z6801,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3506,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R (R Z7410 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z930,Z4951,Z930,Z930⟩,⟨(R u43 Z1801 43),(R (R Z5459 u29 29) u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2616 113),(R Z6820 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z184 72),Z3767,Z7574,(R u72 Z184 72)⟩,⟨Z1108,(R Z5071 u78 78),Z1108,Z1108⟩,⟨Z2052,(R (R (R Z5731 u29 29) u93 93) u102 102),Z2052,Z2052⟩,⟨Z2792,(R (R Z6970 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u72 Z396 72),(R (R Z4157 u78 78) u102 102),(R (R Z7729 u64 64) u128 128),(R u72 Z396 72)⟩,⟨(R u87 Z1231 87),(R Z5181 u78 78),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2242,Z5859,Z2242,Z2242⟩,⟨(R u124 Z2985 124),Z7200,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z602,(R (R Z4539 u29 29) u93 93),Z602,Z602⟩,⟨Z1425,Z5293,Z1425,Z1425⟩,⟨(R Z2456 u64 64),(R Z6538 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3260 u128 128),(R Z7316 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3619,(R Z7434 u92 92),Z35⟩,⟨Z995,(R (R Z5003 u29 29) u93 93),Z995,Z995⟩,⟨Z1862,(R (R Z5603 u29 29) u93 93),Z1862,Z1862⟩,⟨(R u124 Z2665 124),(R (R Z6877 u64 64) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1139,(R Z5095 u78 78),Z1139,Z1139⟩,⟨(R u72 Z2093 72),(R Z5753 u102 102),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2840,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z459,(R (R Z4210 u29 29) u93 93),(R Z7763 u92 92),Z459⟩,⟨(R u72 Z1247 72),Z5209,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6066 u30 30),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7237 u64 64) u128 128),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4614,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1582,Z5346,Z1582,Z1582⟩,⟨(R u49 Z2497 49),(R (R Z6626 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3353,(R Z7336 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R Z7458 u30 30),(R u65 Z68 65)⟩,⟨Z1018,(R Z5021 u102 102),Z1018,Z1018⟩,⟨(R u109 Z1930 109),(R Z5625 u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),(R Z6921 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z3879,(R Z7649 u92 92),Z300⟩,⟨(R u87 Z1183 87),(R (R (R Z5142 u29 29) u78 78) u93 93),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2199,Z5773,Z2199,Z2199⟩,⟨Z2869,(R Z7055 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z500,(R (R Z4272 u29 29) u93 93),(R Z7787 u30 30),Z500⟩,⟨Z1323,Z5245,Z1323,Z1323⟩,⟨(R u109 Z2319 109),(R (R Z6258 u16 16) u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3137 109),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z773,Z4704,Z773,Z773⟩,⟨Z1654,Z5377,Z1654,Z1654⟩,⟨Z2522,Z6726,Z2522,Z2522⟩,⟨Z3432,(R (R Z7354 u16 16) u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z150,Z3719,Z7507,Z150⟩,⟨(R (R Z1064 u23 23) u29 29),Z5049,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z1996,(R (R (R Z5709 u29 29) u93 93) u102 102),Z1996,Z1996⟩,⟨Z2756,Z6942,Z2756,Z2756⟩⟩,⟨⟨(R u72 Z380 72),(R Z4092 u102 102),Z7683,(R u72 Z380 72)⟩,⟨(R u87 Z1199 87),(R Z5160 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2225 43),Z5802,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2937 113),(R Z7175 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4514 u29 29) u93 93),(R (R Z7839 u64 64) u128 128),(R u107 Z545 107)⟩,⟨(R u27 Z1361 27),Z5273,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2336 45),(R (R Z6446 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3203,(R (R Z7297 u16 16) u92 92),Z3203,Z3203⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4926 u29 29) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1748,Z5408,Z1748,Z1748⟩,⟨(R u113 Z2554 113),Z6779,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3465,(R Z7377 u16 16),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,(R Z7414 u30 30),(R u65 Z22 65)⟩,⟨Z934,Z4961,Z934,Z934⟩,⟨(R u107 Z1818 107),(R Z5473 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2647,(R (R Z6839 u30 30) u92 92),Z2647,Z2647⟩⟩,⟨⟨Z191,Z3795,Z7584,Z191⟩,⟨Z1125,(R Z5078 u78 78),Z1125,Z1125⟩,⟨Z2060,(R (R Z5736 u29 29) u93 93),Z2060,Z2060⟩,⟨Z2815,Z6975,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z400 72),(R Z4166 u78 78),(R (R Z7735 u30 30) u92 92),(R u72 Z400 72)⟩,⟨(R u87 (R u72 Z1235 72) 87),(R Z5188 u78 78),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨(R u43 Z2247 43),Z5868,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2989,Z7215,Z2989,Z2989⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4550 u29 29) u93 93),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1556,Z5299,Z1556,Z1556⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6554 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3317,(R Z7321 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R (R Z7443 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z999,(R (R Z5007 u29 29) u93 93),Z999,Z999⟩,⟨Z1876,(R Z5609 u102 102),Z1876,Z1876⟩,⟨(R u124 Z2669 124),Z6902,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z247,Z3845,Z7623,Z247⟩,⟨Z1144,(R (R (R Z5116 u29 29) u78 78) u93 93),Z1144,Z1144⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5757,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,(R Z7005 u30 30),Z2846,Z2846⟩⟩,⟨⟨Z470,Z4216,(R Z7771 u30 30),Z470⟩,⟨(R Z1304 u91 91),Z5215,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2301 45),(R (R Z6100 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7246,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4642 u102 102),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1608,Z5351,Z1608,Z1608⟩,⟨(R u113 Z2508 113),(R (R Z6669 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3373,(R Z7340 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3683,(R (R Z7473 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1025,Z5028,Z1025,Z1025⟩,⟨Z1950,(R Z5631 u102 102),Z1950,Z1950⟩,⟨(R u113 Z2725 113),(R Z6926 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3883,(R Z7654 u30 30),(R u72 Z328 72)⟩,⟨(R u87 Z1187 87),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2204,Z5778,Z2204,Z2204⟩,⟨Z2879,(R Z7073 u30 30),Z2879,Z2879⟩⟩,⟨⟨(R Z507 u78 78),Z4294,(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z507 u78 78)⟩,⟨Z1341,(R (R (R Z5260 u29 29) u93 93) u102 102),Z1341,Z1341⟩,⟨(R u109 Z2324 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,(R (R Z7282 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u72 Z808 72),(R (R (R Z4910 u29 29) u78 78) u93 93),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5382 u102 102),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2526 49),(R Z6764 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3437,(R (R Z7360 u16 16) u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3733,(R (R (R Z7530 u64 64) u92 92) u128 128),(R Z164 u8 8)⟩,⟨(R u87 Z1071 87),Z5056,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2020,(R (R Z5713 u29 29) u93 93),Z2020,Z2020⟩,⟨Z2769,Z6947,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z384 72),Z4114,(R (R Z7688 u30 30) u92 92),(R u72 Z384 72)⟩,⟨Z1214,(R (R Z5165 u78 78) u102 102),Z1214,Z1214⟩,⟨(R u107 Z2229 107),Z5816,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2965,(R (R Z7179 u16 16) u30 30),Z2965,Z2965⟩⟩,⟨⟨(R Z559 u91 91),(R (R (R Z4522 u29 29) u93 93) u102 102),(R (R Z7847 u64 64) u128 128),(R Z559 u91 91)⟩,⟨(R u27 Z1381 27),Z5279,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u109 Z2356 109),(R Z6456 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3207 u128 128),(R Z7302 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4932,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,(R (R Z5432 u29 29) u93 93),Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z6786,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3491,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R (R Z7422 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u87 Z969 87),Z4982,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1837,Z5494,Z1837,Z1837⟩,⟨(R Z2652 u60 60),(R Z6849 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3810,(R Z7593 u92 92),(R u1 Z206 1)⟩,⟨Z1129,(R Z5082 u78 78),Z1129,Z1129⟩,⟨(R Z2071 u8 8),(R (R Z5741 u29 29) u93 93),(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨Z2821,(R (R Z6981 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u72 Z404 72),(R Z4174 u78 78),(R Z7748 u92 92),(R u72 Z404 72)⟩,⟨(R u72 Z1239 72),(R (R Z5197 u29 29) u93 93),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u107 Z2270 107),(R Z5994 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2997,Z7227,Z2997,Z2997⟩⟩,⟨⟨Z618,Z4566,Z618,Z618⟩,⟨(R (R Z1566 u78 78) u93 93),Z5306,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨Z2483,(R Z6574 u30 30),Z2483,Z2483⟩,⟨Z3324,(R Z7326 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R Z7449 u92 92),(R u1 Z44 1)⟩,⟨Z1003,Z5012,Z1003,Z1003⟩,⟨Z1885,Z5613,Z1885,Z1885⟩,⟨(R u124 Z2674 124),Z6909,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z268 u8 8),Z3861,Z7638,(R Z268 u8 8)⟩,⟨(R u87 Z1175 87),(R Z5120 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5763 u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,Z7012,Z2853,Z2853⟩⟩,⟨⟨Z475,Z4232,(R Z7777 u30 30),Z475⟩,⟨Z1309,(R (R Z5236 u29 29) u93 93),Z1309,Z1309⟩,⟨(R u45 Z2309 45),Z6178,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R Z7253 u92 92),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩,⟨⟨Z724,Z4674,Z724,Z724⟩,⟨Z1630,(R (R Z5368 u29 29) u93 93),Z1630,Z1630⟩,⟨(R u113 Z2512 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3382,(R (R Z7344 u16 16) u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R (R Z7485 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R Z1036 u92 92),(R Z5035 u102 102),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1959,Z5639,Z1959,Z1959⟩,⟨Z2742,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R Z4050 u78 78),Z7662,(R u87 (R u72 Z332 72) 87)⟩,⟨(R u87 Z1191 87),(R Z5151 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2212 43),Z5784,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2889,(R Z7109 u30 30),Z2889,Z2889⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4326 u29 29) u93 93),(R (R Z7807 u64 64) u128 128),(R Z511 u78 78)⟩,⟨Z1351,(R (R Z5264 u29 29) u93 93),Z1351,Z1351⟩,⟨(R u109 Z2328 109),(R Z6316 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7288,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u72 Z812 72),(R Z4914 u78 78),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5386,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6768 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3454,(R (R Z7364 u16 16) u30 30),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3756,(R (R Z7560 u64 64) u128 128),(R u72 Z172 72)⟩,⟨Z1095,(R (R (R Z5062 u29 29) u78 78) u93 93),Z1095,Z1095⟩,⟨Z2043,(R (R Z5719 u29 29) u93 93),Z2043,Z2043⟩,⟨Z2778,Z6960,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z388 72),(R Z4138 u78 78),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u72 Z388 72)⟩,⟨(R Z1223 u23 23),(R (R Z5170 u78 78) u102 102),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2234 107),(R Z5834 u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2972 u60 60),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4530 u29 29) u93 93),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1385 27),Z5284,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6492 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3211,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z904,Z4939,Z904,Z904⟩,⟨(R Z1778 u102 102),Z5438,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2588 49),(R Z6796 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3500,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3614,Z7429,(R u65 Z30 65)⟩,⟨Z991,Z4986,Z991,Z991⟩,⟨Z1853,(R (R Z5598 u29 29) u93 93),Z1853,Z1853⟩,⟨Z2660,(R (R Z6862 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z226 65),Z3817,(R Z7599 u30 30),(R u65 Z226 65)⟩,⟨Z1134,(R Z5089 u78 78),Z1134,Z1134⟩,⟨Z2083,(R (R Z5746 u29 29) u93 93),Z2083,Z2083⟩,⟨(R u87 Z2829 87),(R Z6994 u92 92),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4188 u78 78),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u65 Z434 65)⟩,⟨(R u72 Z1243 72),Z5201,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6042,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u43 (R u27 Z3018 27) 43),Z7233,(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u45 Z631 45),Z4582,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1571 u78 78),(R (R Z5316 u29 29) u93 93),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2490 49),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R Z7454 u30 30),(R u65 Z64 65)⟩,⟨Z1007,Z5016,Z1007,Z1007⟩,⟨Z1889,Z5619,Z1889,Z1889⟩,⟨(R u49 Z2694 49),(R Z6917 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3874,(R (R Z7642 u64 64) u128 128),(R Z273 u8 8)⟩,⟨(R u87 Z1179 87),(R (R (R Z5138 u29 29) u78 78) u93 93),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2176,Z5768,Z2176,Z2176⟩,⟨(R Z2864 u64 64),(R (R Z7033 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z488,Z4246,(R Z7783 u30 30),Z488⟩,⟨Z1316,Z5240,Z1316,Z1316⟩,⟨(R u109 Z2314 109),Z6218,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3111 45),(R Z7258 u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z749 u16 16),Z4692,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5373,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),Z6718,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3390,(R Z7349 u16 16),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3713,(R Z7492 u30 30),(R u65 Z128 65)⟩,⟨(R Z1040 u92 92),Z5043,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1966,Z5648,Z1966,Z1966⟩,⟨Z2749,(R Z6936 u92 92),Z2749,Z2749⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4078 u29 29) u93 93),Z7667,(R u87 Z342 87)⟩,⟨(R u87 Z1195 87),(R Z5156 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u43 Z2221 43),(R Z5792 u102 102),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2893,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4426 u29 29) u93 93),Z7819,(R u43 (R u27 Z522 27) 43)⟩,⟨(R Z1355 u92 92),(R Z5269 u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2332 45),Z6336,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3191,(R Z7293 u16 16),Z3191,Z3191⟩⟩,⟨⟨Z822,(R Z4920 u78 78),Z822,Z822⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5399,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6774 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3460,(R (R Z7368 u16 16) u30 30),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3761,(R Z7568 u92 92),(R u72 Z178 72)⟩,⟨Z1101,(R Z5066 u78 78),Z1101,Z1101⟩,⟨Z2048,(R (R (R Z5726 u29 29) u93 93) u102 102),Z2048,Z2048⟩,⟨(R Z2784 u102 102),Z6964,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u72 Z392 72),(R (R (R Z4148 u29 29) u78 78) u93 93),Z7723,(R u72 Z392 72)⟩,⟨(R Z1227 u8 8),(R Z5174 u78 78),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u107 Z2238 107),Z5852,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2978,(R Z7192 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4535 u29 29) u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 Z1418 27),(R Z5288 u102 102),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6514,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3236 u64 64),(R (R Z7310 u16 16) u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z921,Z4946,Z921,Z921⟩,⟨(R Z1782 u102 102),(R (R Z5455 u29 29) u93 93),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2603 113),Z6806,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3517,Z7399,Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35674 ok35674)
