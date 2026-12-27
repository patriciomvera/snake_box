import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s18739 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12080021532) (lf 90117) (lf 90117)) (node (lf 11342766217) (lf 96768163708966) (lf 11342766217) (lf 11342766217)) (lf 6510288981) (lf 3178861)) (node (node (lf 7379454313395251101828) (lf 1134999473396039720) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3825639461) (lf 1941733) (lf 10940039198)) (node (node (lf 97316511015049) (lf 1008905281033994292) (lf 97316511015049) (lf 97316511015049)) (lf 117111478853765) (lf 1657386792527724592) (lf 918841539252813888)) (node (node (lf 1946378251) (lf 130851011411976) (lf 1946378251) (lf 1946378251)) (lf 1712209) (lf 3162407) (lf 7822176175558769311768))) (node (node (node (lf 1409359877) (lf 900825483422728220) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693858444) (lf 104461389774904) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1810635) (lf 3473791)) (node (node (lf 9887797105876965343236) (lf 927840490828185652) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 35737953558581) (lf 7315742763) (lf 1409187)) (node (node (lf 82814444134824463330082835) (lf 116561118134336) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12101460473106039095304) (lf 8389615733) (lf 79173293146128)) (node (node (lf 855771900802187406) (lf 9395699724) (lf 855771900802187406) (lf 855771900802187406)) (lf 62127843418129) (lf 3309885) (lf 8855247886883911794712))) (node (node (node (lf 1006706695) (lf 8264898036627138740254) (lf 1006706695) (lf 1006706695)) (lf 11216124835161333628944) (lf 8389369885) (lf 107212048416784)) (node (node (lf 43432789811215) (lf 16107536496) (lf 43432789811215) (lf 43432789811215)) (lf 35738356211743) (lf 132507057873069) (lf 109964249595958)) (node (node (lf 99516071190661) (lf 138552290541646) (lf 99516071190661) (lf 99516071190661)) (lf 1679437) (lf 3252619) (lf 9664118800)) (node (node (lf 1008911880453079184) (lf 936836693356052500) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 132505178579145) (lf 3391821) (lf 9298059816646293913624))) (node (node (node (lf 92918464454791) (lf 105563719991326) (lf 92918464454791) (lf 92918464454791)) (lf 106114751733905) (lf 1585320401457315920) (lf 13086670876)) (node (node (lf 10671480967) (lf 1008922876307046484) (lf 10671480967) (lf 10671480967)) (lf 106115624206496) (lf 1957999) (lf 15033720928)) (node (node (lf 3691175943) (lf 1080980467258097748) (lf 3691175943) (lf 3691175943)) (lf 8707854109071898132620) (lf 3375385) (lf 864774695634042904)) (node (node (lf 8412526037914533249156) (lf 97867273240626) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1744981) (lf 3539287) (lf 900812289282998300)))) (node (node (node (node (lf 1204357) (lf 112155286749212) (lf 1204357) (lf 1204357)) (node (lf 1342130965958639626) (lf 96768432144426) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 6510288921) (lf 3506545)) (node (node (lf 5033271307) (lf 116559507521576) (lf 5033271307) (lf 5033271307)) (lf 7852171301) (lf 15906676901) (lf 918841536971112478)) (node (node (lf 114908697043081) (lf 13825065014) (lf 114908697043081) (lf 114908697043081)) (lf 7822338331541218279556) (lf 1085498367919390896) (lf 1008922877850550356)) (node (node (lf 86871821664394) (lf 7674512144379207122956) (lf 86871821664394) (lf 86871821664394)) (lf 44535523155985) (lf 3195179) (lf 94568200978456))) (node (node (node (lf 4630618117) (lf 1135012667535654940) (lf 4630618117) (lf 4630618117)) (node (lf 16040468623) (lf 1062963868517138488) (lf 16040468623) (lf 16040468623)) (lf 1663131) (lf 107212047613968)) (node (node (lf 95117487743109) (lf 109962706092086) (lf 95117487743109) (lf 95117487743109)) (lf 31339772715033) (lf 16040960235) (lf 123158389948512)) (node (node (lf 15944596496403) (lf 12885934144) (lf 15944596496403) (lf 15944596496403)) (lf 13490495625) (lf 16980590828) (lf 7084306408210998558736)) (node (node (lf 106113677910169) (lf 7674728317161321299980) (lf 106113677910169) (lf 106113677910169)) (lf 62128917192721) (lf 3408193) (lf 83571339870232))) (node (node (node (lf 9597689991) (lf 900814494077878302) (lf 9597689991) (lf 9597689991)) (lf 16174686381) (lf 14832804045) (lf 10939990040)) (node (node (lf 9961593097067841052682) (lf 927851485944463432) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 1432179870104207390) (lf 139104396091621) (lf 12886237248)) (node (node (lf 810731505810817156) (lf 138552693194836) (lf 810731505810817156) (lf 810731505810817156)) (lf 59928820162573) (lf 3211529) (lf 116557896908816)) (node (node (lf 352291) (lf 91269397528596) (lf 352291) (lf 352291)) (lf 132505178579089) (lf 3408207) (lf 9298239960631389061144))) (node (node (node (lf 110512261111943) (lf 116558836432926) (lf 110512261111943) (lf 110512261111943)) (lf 1466419) (lf 15101198496) (lf 1597468)) (node (node (lf 1187857) (lf 98964502659124) (lf 1187857) (lf 1187857)) (lf 614467) (lf 69826438324303) (lf 16107462768)) (node (node (lf 10330573028832560988180) (lf 630578718380752904) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 61028197556295) (lf 3522841) (lf 83571339657240)) (node (node (lf 11342766215) (lf 1310776) (lf 11342766215) (lf 11342766215)) (lf 102762974726248130400632852) (lf 3318163) (lf 1134999473395925020)))) (node (node (node (node (lf 1204359) (lf 13422362652) (lf 1204359) (lf 1204359)) (node (lf 1053936882281627786) (lf 7674701315354766327856) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 761883) (lf 3187075)) (node (node (lf 10403029131) (lf 11275321384) (lf 10403029131) (lf 10403029131)) (lf 12148162708) (lf 1974501) (lf 1134993975838007326)) (node (node (lf 114910844690577) (lf 16912449590) (lf 114910844690577) (lf 114910844690577)) (lf 5302198343) (lf 68727329169461) (lf 774702708455309328)) (node (node (lf 1302559) (lf 936836692819181580) (lf 1302559) (lf 1302559)) (lf 62128917192783) (lf 3195187) (lf 954857689203769368))) (node (node (node (lf 13221568645) (lf 954876376337989660) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176731369638) (lf 114362363281476) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 6510321741) (lf 10939924496)) (node (node (lf 918813498284261508) (lf 131952938975286) (lf 918813498284261508) (lf 918813498284261508)) (lf 11511025036863824265240) (lf 15772246187) (lf 12080021539)) (node (node (lf 46731190542357) (lf 116561923440716) (lf 46731190542357) (lf 46731190542357)) (lf 5302231115) (lf 16980476124) (lf 11543904272)) (node (node (lf 123708011454623) (lf 792721504877281294) (lf 123708011454623) (lf 123708011454623)) (lf 114912858316945) (lf 3522881) (lf 113259898847256))) (node (node (node (lf 1122313) (lf 1080958479173025822) (lf 1122313) (lf 1122313)) (lf 12953460881) (lf 778319) (lf 900827138058944536)) (node (node (lf 113809185431691) (lf 109962706534472) (lf 113809185431691) (lf 113809185431691)) (lf 1581121) (lf 132507057627309) (lf 13690830883)) (node (node (lf 954862087250813060) (lf 15033417824) (lf 954862087250813060) (lf 954862087250813060)) (lf 100344827885064449117683724) (lf 3162383) (lf 9664708624)) (node (node (lf 1400995) (lf 9932570644) (lf 1400995) (lf 1400995)) (lf 132506252353681) (lf 3375445) (lf 810734797835190300))) (node (node (node (lf 92919001325701) (lf 10604232734) (lf 92919001325701) (lf 92919001325701)) (lf 12081062050) (lf 106994141370981130044981282) (lf 116559171977244)) (node (node (lf 26939175837705) (lf 113261777895476) (lf 26939175837705) (lf 26939175837705)) (lf 46734412161093) (lf 16175194319) (lf 16912769148)) (node (node (lf 87971199090824) (lf 81372987424776) (lf 87971199090824) (lf 87971199090824)) (lf 100949364644900102929465358) (lf 3359007) (lf 711652307632373784)) (node (node (lf 31338833174565) (lf 15973220462) (lf 31338833174565) (lf 31338833174565)) (lf 14295793812) (lf 3473761) (lf 1409052)))) (node (node (node (node (lf 1597579) (lf 15033171996) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 130853695766576) (lf 130304007577741) (lf 130304007577741)) (lf 1007691) (lf 3359103)) (node (node (lf 1155085) (lf 98967589666868) (lf 1155085) (lf 1155085)) (lf 34638441930775) (lf 1974441) (lf 11544059958)) (node (node (lf 7674638256168252850316) (lf 138546921832502) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1646665) (lf 8523833459) (lf 756683904920027152)) (node (node (lf 10551960982613777367054) (lf 97865930522636) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 62127843418185) (lf 3506487) (lf 810731499434704920))) (node (node (node (lf 11074183301) (lf 138546921832476) (lf 11074183301) (lf 11074183301)) (node (lf 35737416572945) (lf 13959594064) (lf 35737416572945) (lf 35737416572945)) (lf 8389369941) (lf 900827137522073616)) (node (node (lf 1171471) (lf 13691617356) (lf 1171471) (lf 1171471)) (lf 8389042205) (lf 62129722662989) (lf 442403)) (node (node (lf 46732801187861) (lf 13691240524) (lf 46732801187861) (lf 46732801187861)) (lf 15772262603) (lf 14093884496544365527102) (lf 954857688666898448)) (node (node (lf 123708011454609) (lf 9529917454) (lf 123708011454609) (lf 123708011454609)) (lf 132506252353743) (lf 3424585) (lf 138548666662936))) (node (node (node (lf 40134926082057) (lf 98966650126366) (lf 40134926082057) (lf 40134926082057)) (lf 97318390276241) (lf 12986944728738600517712) (lf 107212987154460)) (node (node (lf 113810124972175) (lf 112161729790028) (lf 113810124972175) (lf 113810124972175)) (lf 1441187619047669808) (lf 9298240007368016167116) (lf 14228414548)) (node (node (lf 3691192343) (lf 9298167925027583557696) (lf 3691192343) (lf 3691192343)) (lf 114912724033677) (lf 3440913) (lf 756688302966538264)) (node (node (lf 99517413531813) (lf 96767761121328) (lf 99517413531813) (lf 99517413531813)) (lf 8855446076609906933904) (lf 3539285) (lf 927828389891653660))) (node (node (node (lf 110512261177481) (lf 954849990877544478) (lf 110512261177481) (lf 110512261177481)) (lf 64325255864371) (lf 1925315) (lf 138551552344092)) (node (node (lf 10035389090457605734408) (lf 138550545711156) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 46734412128261) (lf 62129856716849) (lf 1335422)) (node (node (lf 87971199090824) (lf 91268592222216) (lf 87971199090824) (lf 87971199090824)) (lf 114363102478478) (lf 3490079) (lf 756688303906160664)) (node (node (lf 26940786647049) (lf 97867541135396) (lf 26940786647049) (lf 26940786647049)) (lf 778311) (lf 3162467) (lf 116559775957020))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864790088797028380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 11140530214) (lf 11879653541) (lf 11879653541)) (lf 5973385289) (lf 3375473)) (node (node (lf 7379454317793767399558) (lf 92367432892456) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 3825639445) (lf 1876165) (lf 10603749406)) (node (node (lf 114908697059465) (lf 12885426230) (lf 114908697059465) (lf 114908697059465)) (lf 125908377247941) (lf 16175194349) (lf 954870336271843392)) (node (node (lf 2080595979) (lf 720654015100207116) (lf 2080595979) (lf 2080595979)) (lf 44535523156041) (lf 3211559) (lf 8264898033328603856920))) (node (node (node (lf 4630585349) (lf 927847081589604380) (lf 4630585349) (lf 4630585349)) (node (lf 11879669903) (lf 12751192120) (lf 11879669903) (lf 11879669903)) (lf 2056413) (lf 3506559)) (node (node (lf 9887797112474236461066) (lf 1080962878159061044) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 31339772813337) (lf 8255299691) (lf 1409091)) (node (node (lf 10403094675) (lf 123158187999296) (lf 10403094675) (lf 10403094675)) (lf 12101460473106039078920) (lf 8389566573) (lf 774706006990241808)) (node (node (lf 104464343359630) (lf 7231979437793722482700) (lf 104464343359630) (lf 104464343359630)) (lf 62128917192777) (lf 3162431) (lf 810731504266543128))) (node (node (node (lf 2617319431) (lf 810742501530304542) (lf 2617319431) (lf 2617319431)) (lf 11879686313) (lf 15101305045) (lf 107212584484888)) (node (node (lf 43432789794823) (lf 16912842876) (lf 43432789794823) (lf 43432789794823)) (lf 69823350956087) (lf 139104127639757) (lf 112163272884278)) (node (node (lf 117108257235077) (lf 13825458254) (lf 117108257235077) (lf 117108257235077)) (lf 42336231399437) (lf 3293443) (lf 79173293359120)) (node (node (lf 1008911880453030032) (lf 87970863284244) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 114912724066449) (lf 3440973) (lf 9298077831044803428376))) (node (node (node (lf 110510650499207) (lf 109961766567966) (lf 110510650499207) (lf 110510650499207)) (lf 132504104607913) (lf 15101296848) (lf 286748)) (node (node (lf 13892706439) (lf 1080980470345105492) (lf 13892706439) (lf 13892706439)) (lf 12953452704) (lf 69826572574827) (lf 15033172035)) (node (node (lf 1253401) (lf 630578720192692232) (lf 1253401) (lf 1253401)) (lf 8707854107422429315212) (lf 3408153) (lf 900803493189877784)) (node (node (lf 8412526040113556504708) (lf 11946688562) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 64327135043605) (lf 3359067) (lf 918826688060915740)))) (node (node (node (node (lf 1335429) (lf 116553870131228) (lf 1335429) (lf 1335429)) (node (lf 1342130965958639626) (lf 11408965674) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 5973286937) (lf 3178869)) (node (node (lf 1812062219) (lf 123156577386536) (lf 1812062219) (lf 1812062219)) (lf 7852171285) (lf 15369543845) (lf 954870333990141982)) (node (node (lf 114909770817677) (lf 14227767350) (lf 114909770817677) (lf 114909770817677)) (lf 8412634141899923931268) (lf 7852679219) (lf 1080987066810892384)) (node (node (lf 1946378253) (lf 792721504743063564) (lf 1946378253) (lf 1946378253)) (lf 53331750412361) (lf 3178801) (lf 11543969816))) (node (node (node (lf 9463472261) (lf 105561572507676) (lf 9463472261) (lf 9463472261)) (node (lf 12819194023) (lf 130854635290686) (lf 12819194023) (lf 12819194023)) (lf 2056347) (lf 94568939913232)) (node (node (lf 112709673787525) (lf 112161729380406) (lf 112709673787525) (lf 112709673787525)) (lf 35737953542185) (lf 16846266603) (lf 131952939393136)) (node (node (lf 46730922074131) (lf 116561655005256) (lf 46730922074131) (lf 46730922074131)) (lf 14027399305) (lf 16980590812) (lf 7822176171160722800656)) (node (node (lf 123705863954585) (lf 107761535320076) (lf 123705863954585) (lf 123705863954585)) (lf 114912858317001) (lf 3440961) (lf 105563317338136))) (node (node (node (lf 11208302727) (lf 918828892587393054) (lf 11208302727) (lf 11208302727)) (lf 12953460905) (lf 16980353237) (lf 10201096216)) (node (node (lf 9961593097067773902854) (lf 954873083708735560) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 1432213955031851062) (lf 132507057823917) (lf 12885450816)) (node (node (lf 954846693886673028) (lf 14228111444) (lf 954846693886673028) (lf 954846693886673028)) (lf 59928551661581) (lf 3178765) (lf 123154966773776)) (node (node (lf 417827) (lf 96766955749396) (lf 417827) (lf 417827)) (lf 132506252353737) (lf 3440975) (lf 1080947481909264408))) (node (node (node (lf 84122371432581) (lf 123155906297886) (lf 84122371432581) (lf 84122371432581)) (lf 11289920813158069854242) (lf 843877) (lf 107215269134364)) (node (node (lf 9346855575561) (lf 105565196386356) (lf 9346855575561) (lf 9346855575561)) (lf 1614019) (lf 69826438291535) (lf 16107044931)) (node (node (lf 10330573028832560988168) (lf 7231754255613330292744) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 61028197556239) (lf 3375389) (lf 6198817661073102192664)) (node (node (lf 92370185240710) (lf 936856485370658884) (lf 92370185240710) (lf 92370185240710)) (lf 14765695172) (lf 3375457) (lf 92367432777756)))) (node (node (node (node (lf 1597575) (lf 13690830876) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 104465416306736) (lf 130303739125925) (lf 130303739125925)) (lf 680011) (lf 3219847)) (node (node (lf 11476770955) (lf 7379562412976084877352) (lf 11476770955) (lf 11476770955)) (lf 99517749035156) (lf 1876169) (lf 1135014319085289502)) (node (node (lf 6493974569610265067656) (lf 1032246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4899528711) (lf 13724936101522781798452) (lf 83572547584016)) (node (node (lf 10551960965571011592206) (lf 10738565132) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 53331750412305) (lf 3227955) (lf 1008900884732313624))) (node (node (node (lf 10000375941) (lf 1135020364117164060) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176731369614) (lf 130855037943876) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 8389402717) (lf 9664225296)) (node (node (lf 918828891648401546) (lf 11543756854) (lf 918828891648401546) (lf 918828891648401546)) (lf 4362510365) (lf 9224444023324234301610) (lf 12080930868)) (node (node (lf 46730922074117) (lf 123158993305676) (lf 46730922074117) (lf 46730922074117)) (lf 5302214667) (lf 1720444884832075870) (lf 900814493138354192)) (node (node (lf 106113677861009) (lf 90169483231246) (lf 106113677861009) (lf 106113677861009)) (lf 123709085573321) (lf 3547567) (lf 116558433779736))) (node (node (node (lf 22541666230281) (lf 1135001674701570078) (lf 22541666230281) (lf 22541666230281)) (lf 16174817457) (lf 1040479) (lf 918841536568459288)) (node (node (lf 9731956871) (lf 927853684967718988) (lf 9731956871) (lf 9731956871)) (lf 4362592313) (lf 139104127590605) (lf 13691805772)) (node (node (lf 1677910035) (lf 138554572243056) (lf 1677910035) (lf 1677910035)) (lf 100344827939109294114947084) (lf 3211535) (lf 7379562399781945344016)) (node (node (lf 1466531) (lf 130851816718356) (lf 1466531) (lf 1466531)) (lf 8265082710607389065360) (lf 3391829) (lf 10603446300))) (node (node (node (lf 110511187370117) (lf 7379562407478526738462) (lf 110511187370117) (lf 110511187370117)) (lf 12013813906) (lf 1925349) (lf 116561319460892)) (node (node (lf 44533509398537) (lf 116560312827956) (lf 44533509398537) (lf 44533509398537)) (lf 55530505183301) (lf 131957436268750) (lf 16912449603)) (node (node (lf 10738671764) (lf 792721504474628104) (lf 10738671764) (lf 10738671764)) (lf 100949364644900102929432590) (lf 3408159) (lf 86871619387416)) (node (node (lf 31339370061863) (lf 91270471270436) (lf 31339370061863) (lf 31339370061863)) (lf 729159) (lf 3490145) (lf 109962706092060)))) (node (node (node (node (lf 1335443) (lf 16107044892) (lf 1335443) (lf 1335443)) (node (lf 792728653582860428) (lf 855781789896474674) (lf 792728653582860428) (lf 792728653582860428)) (lf 614427) (lf 3383707)) (node (node (lf 15944059559947) (lf 12081004596) (lf 15944059559947) (lf 15944059559947)) (lf 11437260579666835947542) (lf 1646761) (lf 11543273526)) (node (node (lf 7674638256168252850312) (lf 109964048269376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 40136939708425) (lf 8523833451) (lf 94567663894544)) (node (node (lf 105014166282383) (lf 882782497342423052) (lf 105014166282383) (lf 105014166282383)) (lf 44535388905489) (lf 3178809) (lf 98966247473176))) (node (node (node (lf 13221666949) (lf 756691602441043998) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446953) (lf 130857722298476) (lf 62126769446953) (lf 62126769446953)) (lf 6241820701) (lf 918841536031588368)) (node (node (lf 17043571204107) (lf 13825835086) (lf 17043571204107) (lf 17043571204107)) (lf 173731159212084) (lf 68727060930637) (lf 1335350)) (node (node (lf 99516071190675) (lf 116562057658446) (lf 99516071190675) (lf 99516071190675)) (lf 13758980235) (lf 3162371) (lf 1135001673762045968)) (node (node (lf 864779649745617040) (lf 7674728318260832927758) (lf 864779649745617040) (lf 864779649745617040)) (lf 123709085573265) (lf 3457353) (lf 10201579544))) (node (node (node (lf 79790579942186610048679940) (lf 10603642910) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 106114751766673) (lf 12986944728738600517712) (lf 11544059932)) (node (node (lf 13892722831) (lf 954876382243618894) (lf 13892722831) (lf 13892722831)) (lf 106115624206496) (lf 8855504637150434525356) (lf 14227767363)) (node (node (lf 2080563219) (lf 8855392028460266979400) (lf 2080563219) (lf 2080563219)) (lf 8707854109071898132676) (lf 3457297) (lf 94568200765464)) (node (node (lf 99517413499013) (lf 855780696961564720) (lf 99517413499013) (lf 99517413499013)) (lf 8855446076609772716176) (lf 3359063) (lf 954849988058529820))) (node (node (node (lf 110512261243017) (lf 11544100904) (lf 110512261243017) (lf 110512261243017)) (lf 3557187621) (lf 128658162860194) (lf 94568940027934)) (node (node (lf 79724190736521) (lf 12080627764) (lf 79724190736521) (lf 79724190736521)) (lf 117111747322053) (lf 1657386792662171728) (lf 1032259)) (node (node (lf 1269787) (lf 96766150443016) (lf 1269787) (lf 1269787)) (lf 1071971074416656526) (lf 3522847) (lf 92369177608216)) (node (node (lf 31338833158153) (lf 936838887815708708) (lf 31338833158153) (lf 31338833158153)) (lf 778263) (lf 3195235) (lf 131952938975260))))) (node (node (node (node (node (lf 1106053) (lf 98964502642716) (lf 1106053) (lf 1106053)) (node (lf 11342749833) (lf 129753513033766) (lf 11342749833) (lf 11342749833)) (lf 5973385241) (lf 3457393)) (node (node (lf 7379454317793767399556) (lf 105564391079976) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 7852204085) (lf 1876133) (lf 13087522846)) (node (node (lf 114909770817679) (lf 13422362678) (lf 114909770817679) (lf 114909770817679)) (lf 117111747289221) (lf 16175177937) (lf 954873085252239432)) (node (node (lf 10671579283) (lf 78074720927756) (lf 10671579283) (lf 10671579283)) (lf 53331750412365) (lf 3309863) (lf 9297915701458217795608))) (node (node (node (lf 1409392645) (lf 954868679756480540) (lf 1409392645) (lf 1409392645)) (node (lf 16040468647) (lf 936856480001851448) (lf 16040468647) (lf 16040468647)) (lf 1810587) (lf 3539327)) (node (node (lf 9887797112474236461060) (lf 98967590256692) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35737953558569) (lf 7449960523) (lf 1597612)) (node (node (lf 12013707411) (lf 131954281152576) (lf 12013707411) (lf 12013707411)) (lf 14027399365) (lf 14020088513050675347548) (lf 86871082516496)) (node (node (lf 104464276209806) (lf 7674701295563557027852) (lf 104464276209806) (lf 104464276209806)) (lf 53331750363153) (lf 3309887) (lf 10200989720))) (node (node (node (lf 2617368583) (lf 94568603631646) (lf 2617368583) (lf 2617368583)) (lf 12953460909) (lf 15101305037) (lf 107213927677976)) (node (node (lf 9961376916589078724614) (lf 1409150) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 69823350956063) (lf 139104127639725) (lf 116561319460918)) (node (node (lf 117110136316053) (lf 123159530176596) (lf 117110136316053) (lf 117110136316053)) (lf 59928820162629) (lf 3547567) (lf 105562780467216)) (node (node (lf 303139) (lf 10738630676) (lf 303139) (lf 303139)) (lf 132506252353741) (lf 3457357) (lf 9298086838244058185752))) (node (node (node (lf 92919001325703) (lf 112160789856286) (lf 92919001325703) (lf 92919001325703)) (lf 132504104607889) (lf 123709823778976) (lf 1335324)) (node (node (lf 13892837519) (lf 116559776301140) (lf 13892837519) (lf 13892837519)) (lf 565315) (lf 69826572574823) (lf 15033983072)) (node (node (lf 10330428896601853558792) (lf 9395920908) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8707854109071898083468) (lf 3424537) (lf 918817891967795224)) (node (node (lf 10846928731713944436742) (lf 104464342564920) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 102762974726248130400632900) (lf 3391835) (lf 927833887449874460)))) (node (node (node (node (lf 1597573) (lf 138546787041308) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 96764808331312) (lf 11611234443) (lf 11611234443)) (lf 761931) (lf 3252619)) (node (node (lf 2885804043) (lf 131952670539816) (lf 2885804043) (lf 2885804043)) (lf 99517749035156) (lf 7449927719) (lf 1134993975837745182)) (node (node (lf 97317584773257) (lf 15033172022) (lf 97317584773257) (lf 97317584773257)) (lf 8412670170696942895236) (lf 68727329415253) (lf 1080987068958376032)) (node (node (lf 1946329101) (lf 87970325921804) (lf 1946329101) (lf 1946329101)) (lf 62127843434569) (lf 3244337) (lf 918828892184739864))) (node (node (node (lf 10000343173) (lf 918844280247222300) (lf 10000343173) (lf 10000343173)) (node (lf 12819193999) (lf 8707800059272789360708) (lf 12819193999) (lf 12819193999)) (lf 137453719077018) (lf 107212047826960)) (node (node (lf 112711552868493) (lf 113261241024566) (lf 112711552868493) (lf 112711552868493)) (lf 35737953542169) (lf 15906726091) (lf 11544060030)) (node (node (lf 46731190509587) (lf 138551887888456) (lf 46731190509587) (lf 46731190509587)) (lf 114362699776136) (lf 139105000063196) (lf 810742500590780432)) (node (node (lf 106113677910161) (lf 129751768203276) (lf 106113677910161) (lf 106113677910161)) (lf 123709085573325) (lf 3473729) (lf 109961363914776))) (node (node (node (lf 11208351879) (lf 927836091842150430) (lf 11208351879) (lf 11208351879)) (lf 11879653521) (lf 16980353229) (lf 13087473688)) (node (node (lf 87420906365067) (lf 1080973873275338824) (lf 87420906365067) (lf 87420906365067)) (lf 12953575583) (lf 139104396091597) (lf 13087801408)) (node (node (lf 954862087250813074) (lf 131956428636256) (lf 954862087250813074) (lf 954862087250813074)) (lf 100344827939109294114947140) (lf 3244301) (lf 131951059927056)) (node (node (lf 1351843) (lf 97866467393556) (lf 1351843) (lf 1351843)) (lf 123709085524113) (lf 3457359) (lf 1134990677437808664))) (node (node (node (lf 92918464454789) (lf 131951999451166) (lf 92918464454789) (lf 92918464454789)) (lf 11289920812058490978322) (lf 876645) (lf 109964249595932)) (node (node (lf 26939175854093) (lf 109963242962996) (lf 26939175854093) (lf 26939175854093)) (lf 1663171) (lf 132507192090831) (lf 16107724912)) (node (node (lf 10330573028832560971784) (lf 76974940848136) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 100949364644900102929465414) (lf 3391773) (lf 774706007527112728)) (node (node (lf 1384489) (lf 13154648132) (lf 1384489) (lf 1384489)) (lf 120960574849172) (lf 3408225) (lf 98967589650460)))) (node (node (node (node (lf 1204363) (lf 13825064988) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 107763951239216) (lf 97318390243469) (lf 97318390243469)) (lf 1007699) (lf 3391869)) (node (node (lf 10403045515) (lf 7822320299542938452008) (lf 10403045515) (lf 10403045515)) (lf 12148048020) (lf 1876137) (lf 13087604776)) (node (node (lf 7674566190327676371080) (lf 1135017065582231606) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 6912860231) (lf 2056315) (lf 7084234350616960499728)) (node (node (lf 10551960982613777399830) (lf 93467883945996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 62127843434513) (lf 3359031) (lf 1080958478770372632))) (node (node (node (lf 11074117765) (lf 1135030259721961500) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176731336846) (lf 129756331606096) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 6510321693) (lf 13087408144)) (node (node (lf 918828891447050372) (lf 12886310976) (lf 918828891447050372) (lf 918828891447050372)) (lf 8389140533) (lf 1941613) (lf 12080144436)) (node (node (lf 46732801155093) (lf 131955086458956) (lf 46732801155093) (lf 46732801155093)) (lf 99740291179273090748661770) (lf 1720444884831944766) (lf 918828891647868944)) (node (node (lf 123705863905425) (lf 96766553096206) (lf 123705863905425) (lf 123705863905425)) (lf 132505178595529) (lf 3375433) (lf 123155503644696))) (node (node (node (lf 40133852274697) (lf 94568604221470) (lf 40133852274697) (lf 40133852274697)) (lf 16174686353) (lf 778271) (lf 954870333587488792)) (node (node (lf 113809185431687) (lf 1080976072298594380) (lf 113809185431687) (lf 113809185431687)) (lf 4362592305) (lf 139104127590573) (lf 13826023502)) (node (node (lf 2080579607) (lf 16107159664) (lf 2080579607) (lf 2080579607)) (lf 100344827939109294114897932) (lf 3375377) (lf 7822320286348798918672)) (node (node (lf 10773132748219717271556) (lf 801730904363253796) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 8855378520966094717072) (lf 3424597) (lf 900806791724777500))) (node (node (node (lf 92919001391241) (lf 7527136360068471586846) (lf 92919001391241) (lf 92919001391241)) (lf 1482805) (lf 1876163) (lf 123158389325852)) (node (node (lf 10035389090457605750796) (lf 123157382692916) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 55531042054213) (lf 1974385) (lf 16913031292)) (node (node (lf 10268868744) (lf 10738532360) (lf 10268868744) (lf 10268868744)) (lf 100949364644899552838074382) (lf 3440927) (lf 8855148807692109463576)) (node (node (lf 26940786663433) (lf 93469494558756) (lf 26940786663433) (lf 26940786663433)) (lf 729111) (lf 3514795) (lf 112161729380380)))) (node (node (node (node (lf 1597587) (lf 16912449564) (lf 1597587) (lf 1597587)) (node (lf 1062946280693907620) (lf 11945836594) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1007643) (lf 3408255)) (node (node (lf 15944059559941) (lf 900818893063913524) (lf 15944059559941) (lf 15944059559941)) (lf 11437233557518980268054) (lf 131956697792680) (lf 13087637558)) (node (node (lf 7674638256168252833928) (lf 112163071557696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12101460473106039095364) (lf 16980599019) (lf 9663905808)) (node (node (lf 87971601793166) (lf 936825693676175372) (lf 87971601793166) (lf 87971601793166)) (lf 62128917192781) (lf 3195197) (lf 7527082313574408159256))) (node (node (node (lf 13221798021) (lf 92369580261406) (lf 13221798021) (lf 13221798021)) (lf 62125695639569) (lf 8389369933) (lf 1080971122617221136)) (node (node (lf 43431850270731) (lf 14228488276) (lf 43431850270731) (lf 43431850270731)) (lf 173731159113756) (lf 13429734148749317144652) (lf 548918)) (node (node (lf 117108257235091) (lf 123159127523406) (lf 117108257235091) (lf 117108257235091)) (lf 15772278987) (lf 3195139) (lf 94567664697360)) (node (node (lf 1008894837821472912) (lf 114358739402766) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 132505178595473) (lf 3162443) (lf 7379562404179991855128))) (node (node (node (lf 79791760605864921497911300) (lf 864777994169139230) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132504104607917) (lf 1585320401457348696) (lf 13087637532)) (node (node (lf 10671480971) (lf 1080977171810222158) (lf 10671480971) (lf 10671480971)) (lf 12953567408) (lf 9298240007368015970476) (lf 14228676692)) (node (node (lf 3691175955) (lf 1135017065716875336) (lf 3691175955) (lf 3691175955)) (lf 8117504253868195217548) (lf 3522833) (lf 810731499300290584)) (node (node (lf 125906229502117) (lf 11812470832) (lf 125906229502117) (lf 125906229502117)) (lf 696403) (lf 3424599) (lf 92362600939548))) (node (node (node (lf 6198790635083801870468) (lf 98967321215016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3557187605) (lf 7315693637) (lf 107213927727134)) (node (node (lf 88520417992845) (lf 8265042163909842763828) (lf 88520417992845) (lf 88520417992845)) (lf 112713432342661) (lf 13577312605488510795824) (lf 1597566)) (node (node (lf 2080612379) (lf 9127264264) (lf 2080612379) (lf 2080612379)) (lf 130855844044942) (lf 3178789) (lf 7084306412609045069848)) (node (node (lf 31339370061833) (lf 11006312484) (lf 31339370061833) (lf 31339370061833)) (lf 581655) (lf 3228003) (lf 11543756828))))) (node (node (node (node (node (lf 1138821) (lf 442396) (lf 1138821) (lf 1138821)) (node (lf 792726454291169416) (lf 130853024677926) (lf 792726454291169416) (lf 792726454291169416)) (lf 6510288969) (lf 3482023)) (node (node (lf 1006739467) (lf 113260972589096) (lf 1006739467) (lf 1006739467)) (lf 3557072917) (lf 15906676933) (lf 900827138461597726)) (node (node (lf 88520417976457) (lf 13690830902) (lf 88520417976457) (lf 88520417976457)) (lf 8412670172896167502018) (lf 16175177905) (lf 954875284275494988)) (node (node (lf 10671579275) (lf 7231790286609372577804) (lf 10671579275) (lf 10671579275)) (lf 62127843434573) (lf 3162411) (lf 756688308737998872))) (node (node (node (lf 2483134469) (lf 1008911876090232860) (lf 2483134469) (lf 2483134469)) (node (lf 16040583345) (lf 1062957271447273528) (lf 16040583345) (lf 16040583345)) (lf 2056395) (lf 878285499884830736)) (node (node (lf 95117487743115) (lf 1409078) (lf 95117487743115) (lf 95117487743115)) (lf 35737953558553) (lf 7449960491) (lf 113261241720910)) (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (lf 114912455598217) (lf 139105000063196) (lf 92368640737296)) (node (node (lf 88521357598865) (lf 104463000387596) (lf 88521357598865) (lf 88521357598865)) (lf 62127843385361) (lf 3375425) (lf 1134990677303017496))) (node (node (node (lf 4765048839) (lf 11544018974) (lf 4765048839) (lf 4765048839)) (lf 11879686289) (lf 16980386013) (lf 10200834072)) (node (node (lf 9961593089371192508422) (lf 918844286689706056) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 69823216672799) (lf 130307900154029) (lf 12885426211)) (node (node (lf 117110136283269) (lf 131955623329876) (lf 117110136283269) (lf 117110136283269)) (lf 44535388872717) (lf 3178761) (lf 113259361976336)) (node (node (lf 319523) (lf 7674584206371291693076) (lf 319523) (lf 319523)) (lf 123709085556881) (lf 3359055) (lf 1008889887871205400))) (node (node (node (lf 110511187370119) (lf 113260301500446) (lf 110511187370119) (lf 110511187370119)) (lf 8855301943827363070096) (lf 15101296800) (lf 548892)) (node (node (lf 7600770206283894702214) (lf 12080037940) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 581699) (lf 69826572574799) (lf 16107044899)) (node (node (lf 10330573011789929414664) (lf 720652915320127496) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1695823) (lf 3473689) (lf 927825091356753944)) (node (node (lf 10847144904496058220550) (lf 10738368568) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 102762089264516544363790356) (lf 3440987) (lf 954855485616750620)))) (node (node (node (node (lf 1138823) (lf 12885426204) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 11811618864) (lf 15772000427) (lf 15772000427)) (lf 1007709) (lf 3449251)) (node (node (lf 9597722763) (lf 138549740404776) (lf 9597722763) (lf 9597722763)) (lf 12148162724) (lf 6912794663) (lf 1134996726899245086)) (node (node (lf 114909770817673) (lf 16107044918) (lf 114909770817673) (lf 114909770817673)) (lf 8412670172895966150788) (lf 68727329300565) (lf 1135030264486920288)) (node (node (lf 10478164980977407000588) (lf 882793497290637324) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 44535523123217) (lf 3162419) (lf 927836091439497240))) (node (node (node (lf 11074084997) (lf 954873077803057180) (lf 11074084997) (lf 11074084997)) (node (lf 16040583311) (lf 8781587035567761784900) (lf 16040583311) (lf 16040583311)) (lf 6510321749) (lf 9663963152)) (node (node (lf 774698310208405636) (lf 116559775957046) (lf 774698310208405636) (lf 774698310208405636)) (lf 35737953443865) (lf 15906726059) (lf 13087637630)) (node (node (lf 29139004497941) (lf 13422805064) (lf 29139004497941) (lf 29139004497941)) (lf 1663051) (lf 139105000063196) (lf 94567664107536)) (node (node (lf 123705863954577) (lf 130851279847436) (lf 123705863954577) (lf 123705863954577)) (lf 132505178595533) (lf 3506497) (lf 112160387203096))) (node (node (node (lf 91268995678343) (lf 954857689606422558) (lf 91268995678343) (lf 91268995678343)) (lf 16174686377) (lf 794719) (lf 878307490654584856)) (node (node (lf 9731956875) (lf 1135017068803883080) (lf 9731956875) (lf 9731956875)) (lf 12886466718) (lf 139104396091565) (lf 13423370312)) (node (node (lf 954862087049461892) (lf 138553498501216) (lf 954862087049461892) (lf 954862087049461892)) (lf 100344237589254090412032012) (lf 3293453) (lf 138548129792016)) (node (node (lf 1368227) (lf 936830091722686484) (lf 1368227) (lf 1368227)) (lf 132505178546321) (lf 3539279) (lf 94568603435036))) (node (node (node (lf 110510650499205) (lf 138549069316126) (lf 110510650499205) (lf 110510650499205)) (lf 98968060313746) (lf 876647) (lf 112163272884252)) (node (node (lf 26939175854089) (lf 112162266251316) (lf 26939175854089) (lf 26939175854089)) (lf 1613893) (lf 16175194347) (lf 16912449571)) (node (node (lf 88520954912905) (lf 720654014831771656) (lf 88520954912905) (lf 88520954912905)) (lf 100948774286038799349235726) (lf 3440925) (lf 6641539518842936737816)) (node (node (lf 26940786663461) (lf 15839002732) (lf 26940786663461) (lf 26940786663461)) (lf 14765695124) (lf 3440993) (lf 11543167004)))) (node (node (node (node (lf 1335435) (lf 14227767324) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 114361021104176) (lf 130304007577765) (lf 130304007577765)) (lf 679963) (lf 3416479)) (node (node (lf 13624500363) (lf 9298167911833444024360) (lf 13624500363) (lf 13624500363)) (lf 34638441930803) (lf 1974473) (lf 11543167011)) (node (node (lf 7674638247921714299016) (lf 1135019264605519926) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 5302181895) (lf 8523849851) (lf 7822104113566684741648)) (node (node (lf 10551960982613777399822) (lf 96766418878476) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 53331750395977) (lf 3424567) (lf 94568201568280))) (node (node (node (lf 13221601413) (lf 131949851967516) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 130855843250256) (lf 1450033) (lf 1450033)) (lf 6241820749) (lf 878307490117713936)) (node (node (lf 918828891648401540) (lf 13423181896) (lf 918828891648401540) (lf 918828891648401540)) (lf 8389140509) (lf 62129722712141) (lf 13087703092)) (node (node (lf 46731190509573) (lf 138552156323916) (lf 46731190509573) (lf 46731190509573)) (lf 13893214411) (lf 1720444884026638398) (lf 927836090902626320)) (node (node (lf 123708011454617) (lf 78073110659086) (lf 123708011454617) (lf 123708011454617)) (lf 114912858284177) (lf 3408201) (lf 131951596797976))) (node (node (node (lf 40134926016521) (lf 810734797969588254) (lf 40134926016521) (lf 40134926016521)) (lf 106114751766697) (lf 1843297) (lf 1080971123154092056)) (node (node (lf 10671497359) (lf 1135019267827138636) (lf 10671497359) (lf 10671497359)) (lf 4362543153) (lf 139104127393965) (lf 14227767331)) (node (node (lf 1677910023) (lf 16912466044) (lf 1677910023) (lf 1677910023)) (lf 130306155323589) (lf 3408145) (lf 8855446040869469945872)) (node (node (lf 10773348927599102173218) (lf 90170691846180) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 8855446076609906966672) (lf 3473749) (lf 918821190502694940))) (node (node (node (lf 110511187435657) (lf 8855392005370522796062) (lf 110511187435657) (lf 110511187435657)) (lf 3825639475) (lf 1876131) (lf 131954482479132)) (node (node (lf 10035389090457605750792) (lf 131953475846196) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 46734143692805) (lf 62129856946225) (lf 1032227)) (node (node (lf 10738671752) (lf 90169080578056) (lf 10738671752) (lf 10738671752)) (lf 130855844045002) (lf 3473695) (lf 9297870665461944008728)) (node (node (lf 31339370061861) (lf 96768029491236) (lf 31339370061861) (lf 31339370061861)) (lf 680007) (lf 3539297) (lf 113261241024540)))) (node (node (node (node (lf 7158066364012550996100) (lf 1032220) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907596) (lf 11946328114) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 104576584825608356753915930) (lf 3441023)) (node (node (lf 42333143965709) (lf 918833291573428276) (lf 42333143965709) (lf 42333143965709)) (lf 11437260579666835849238) (lf 7449976939) (lf 1409059)) (node (node (lf 3422773267) (lf 113262583201856) (lf 3422773267) (lf 3422773267)) (lf 99135164195684672269221896) (lf 2072701) (lf 900799095143366672)) (node (node (lf 104464343359642) (lf 1062926485121597452) (lf 104464343359642) (lf 104464343359642)) (lf 53331750395921) (lf 3244349) (lf 7600869289869380583448))) (node (node (node (lf 7231862348606289805445) (lf 7822176178857304195102) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62126769446929) (lf 6241755165) (lf 1135014318145765392)) (node (node (lf 17043571204103) (lf 15033794656) (lf 17043571204103) (lf 17043571204103)) (lf 1564735) (lf 139104396091627) (lf 1597494)) (node (node (lf 117110136283283) (lf 131955220676686) (lf 117110136283283) (lf 117110136283283)) (lf 13893197963) (lf 3227907) (lf 98965710602256)) (node (node (lf 1008911880453079192) (lf 87970862792724) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 123709085556937) (lf 3375437) (lf 7822320290746845429784))) (node (node (node (lf 84122371432583) (lf 954849988058726430) (lf 84122371432583) (lf 84122371432583)) (lf 132503030833297) (lf 1585320401457348688) (lf 10939187228)) (node (node (lf 13892706443) (lf 113261241417806) (lf 13892706443) (lf 13892706443)) (lf 12953567392) (lf 9298240007367613317292) (lf 15033172003)) (node (node (lf 3691241495) (lf 1135019264740130892) (lf 3691241495) (lf 3691241495)) (lf 8707800064226900869260) (lf 3391763) (lf 10200776728)) (node (node (lf 8412490009117514285188) (lf 97867272749106) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 679955) (lf 3490135) (lf 11274616860))) (node (node (node (lf 7379382255801213173892) (lf 11274731560) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7852171315) (lf 7852564549) (lf 10603487262)) (node (node (lf 88520417992841) (lf 8265060178308352278580) (lf 88520417992841) (lf 88520417992841)) (lf 125908377215173) (lf 1657386792661942320) (lf 900827140743299136)) (node (node (lf 1946378259) (lf 114358336749576) (lf 1946378259) (lf 1946378259)) (lf 130855776895118) (lf 3227941) (lf 7527028270378879615000)) (node (node (lf 97318121824393) (lf 11006804004) (lf 97318121824393) (lf 97318121824393)) (lf 12617996333166321254422) (lf 3309923) (lf 98959670804508))))))
set_option maxRecDepth 524288 in
private def p18739 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18442d145518c221542238c5f908e117862ff84708bbf17ec238441f8bce107a2eec5e3083d16f62f2841e87ff17841ff455f8bba0ffa29fc5df07fd0cd62de83348243157c09040038a7e000a22cc44f08b12d2e0af819588aa0652591c40908b7113c22d49e58892279229bc4530a6d0ed61da8b2284df074c137446b839211aa0f1c1cd03c507860e681e0860f0bac183430d85d60c320efc1cd03bd07ae0e781ea86130bac184430b85d60c2a139c1d304e509c60e98270812f074404b4b49857e2cc25a3c19308360dba5a2c33106992d0e0ac8a3f8812113c0b58aa9147d2d060878082967f05cc0bb813d15d92cf61e584689607113c1548b02967705f455345b78622298c18f85b70b812ce6242849c966f174c18e4a85889e2a1222ec44f08b92cc622a8155032917ce1c58b1484cf22d4133887b166217cc46088c50f1622fc11d82af088e14ac453851505862a2c59ac57d05b117ce22788c1118a1e2c11d82af0be62a12133cb35166222d443d88c1118a22fc11d8589164206d44238267058a0b3c5094b35916a21ec59a82a5114d2cd645a8b3110f62304462823b166a0acc44d4b3595f622f452285f38be617d42d782d90586229a2dcc60f0b712cce554816496631a943508b00965f111c5704ab1884a2ac2596c0590e652c8e2788b229533186c2298a988b2718342c94a9f953e0fd45274b2b834e0954536c0d70236067402f806b030a29b2594c4f106f52a961db8aa4964f12d42964b2582da16d2591c0e506f90f9e1ee83e69643111c58fc1ab08cd2c761f589e505fe136a58dc46708c60f440dd4a7d826229f22c0c4550b012c6630184fe962f16e43078558962b0c441904af5887e2bd2589c2a504760b62588c1cd051d17a6178831c8b670a3c2d982908a87000c2f48542961f10d40be8ab588aa2ad2586c15502d12c2e281852896131cf4583c09f11b1290e397809f1155171e22a82c7148516ce01c81de8abb16cc2ae416d8c36171a0b2c16d07ea0592582c09f071203d2302c6070c092c0e0ac8aac960312fc2944aff8b4e0b6256cc40515b12bee2258ad2819b069c0ce817702e6033457d44c9805e0a5225fc4c9097e11ea57ec4e709fd2bee09d8aec949f114c5274af9828e04fc00f4af7889614ba57ac09f031d2bce12982dc95e30cdc2164a9b889e10cc28b8a9a949f293c0ca4581832a160416c4aef80ee05da576c06b00be007a575c26505c5165630d859495d30c442edc61b0bb60ffa573c41d15152b9654a82d895c710745434ae18796118a2d8c5b30b612b7e31085cd8c0e173256ec4cd07920d8256dc05502d52b66098816895af027c4c94aa788aa0b1c5534ad589ce13ea569c14507dd116620383a308b12b4606c8a5a959f0ef41be4acd8a2e2a1a565c445078a118a564c491157f2afc23d4ac7857e094416e4ac587fa059a561c05502cd2b0617889ea957f12fc28e8526954f145c5538a42957b101c1d2845a9577112c1f74ab981b6296a542c43515092a8606b81c28ae3169c2d7861b0bea15c42f98aa103292ade212842b0a5d2ad654281550bee06542bdc5b30af52ace22283c708c92ac6215852a93f30a244fc4aaf8536165e3078596955b10d42048a85155705a4554c5ef0acb183c2b24aa7949a2a1a4b1c09f08160154188896302d618661ff85610c36176a2bec57d0c312a7654e8570954b03641bc4aa388920fba4f2c2fb07d5276e4f282d713b529462fa85f284df0494137408594a205a2041c083000a0212550c3f508b92a7e2298a9a953b186c2f54a9b88ba17ac30d8a998c3214d254bc187019a067253ec40507ba29f254ac5f30bea16ba549c517148a2a1c548c5eb151f186c30c4a8d889a13342964a8b88a60b0c29a4a898bd62912543c453058e14d2542c40908b92a0e22184668c2b185c30a4a818646174e2e985b78c2e16da53fc3dd08020fa45358a4494fb0fa40b48a7b8ba6185c2b1458f8ba6185c2b945798bea15e22b6c6170ad9162622384668b0315c42bec61b0b4d129e22482fb07d911b602e85810c22151a05bc20f08f502ce0598007016d11ae253820883af01140e2846d03ce11ac23781d70b1e0822236c1c50b02160c30886130afa16240eb846d041302341044a7988860fba2c7c54f0af915a6226852a8a7714ec001453d8a7a000a2a2c6110b1d14c62a285688a5314a42118530861f0bac18745fd8c2216022c8c1cd007a122c0f044ad89b212ae25584ad0859161e175803d09160c2a2bfc2eb007a122c186454f8c22161a1b2c6130b210d7e1b2842106bd12c62f4854e842318342bf40978962025c10845418a8217f423844df8886119226ec4dd08e6137a53bc1c9008a079a53ac61b0ae116ee30385ba94e70eb4538c33706f129be52581a514db061c00f4a6b8bda29a630b85d28bab10ec1f3818f0baa183c2b74a67886a063c22d8a658ada185c2f64a6386620d3a530c33f06fd297e28e847a94bb05140ba43fb87f614d252dc33707560de252cc3b306f9295e1df8a55888a118a529c33706b529462b8861b0ac1293e29a8a4d8af217d43114a4b830a0692261c4c309a611ea524c23f0742027c07a4a4788aa05f452344c5898a135423d4a478582290a522c44f080210bc22e4a4382be0652520c44f075210242304a3f8812116251ec0330161) (ReplayFast.packedGroup 6 0x57c0428b4a972b0c445ca4b9f82aa02145984b9580aa2e5254cc40f08b927fe29b8a9108b508be117837893f30e64540422f845e0dda4d8c5c106a50a26144827f13f10a264d889fe84f70a2413d4a1f9532116a144c27f0511275e0ac816884f709ec4f049d585e20f9a13dc27b13ad0a2614489d4936309ec50f4983955e187a4b7c98312de03c44d84a538752117a2b7c56f117925b6041896c92d304bc2f248cf813e26823c8c12f17bd15be2b7878a8e77027c17889aa8d5f1334529456f916a1e440d881b90fe21cec460856f165e111c20281b1037210ec2318acb07020ee435787231092212c4268055173d1abe467844708c6124428286ad0d5e2efa2b7cbcd159602cc2b788450e46212c04f8499092e21ec04182a900a625a25e6c4051596126424b88d910aa22cc43d88d102aa0aa43084a99953217aa0a8c44d099a0d6a0a6c15100120532596c05316592d261cf809f0bc52c2609885e4935b039452d48d796920b72429cbd9161d1cee45e88b50fe22fa439d878b0362214c42388cf888e229c0aa817d058e293c28a852a90a706c442a885302aa05f42028131088e10ec0dc846317e62c2446c818f0baa0bc42b588d114ea0ecc5e681928b1f06542c783e890a706e439e473b8f1606c40dc88c5080a0f742b78853108a145c39d844514ae118c42483ad109a139c188853e8e771c8c42984f509ba02cc4d6884a8adf1014098843b02fa055439d88cf031e15ac2b78a750aca171c0b3805300aa2fb2467c17d0e76055404f8bf1154e2f1c46b857514ae15944674bf19486111452b846311520e041d6805517e222b239dc73b154e1cba5f9c44514ae118c4688381075a015446f8bf186222e525f7c12f054617925f5c4810a51140611b850097d322f43c8c78b17d21e443f888bf116a2fac0988a850bde159439888a702b22c0c0b3887b00aa126c45b4bed90f6126c4544beb835a211a5f4c7f1032206f43c58be911692b1e5638b0e97d3229c45f817d17d22b1c5a54be994ea17ac5424be7970a0dc25f2c42108c5141e2838528875f0ebc2844be38aca059a5f0c13517bf0a8c0b44bdd948a2f6e5bc85ea885b0bb4216426384c60b725ecc2bf05b903de2fb855d01ed2f5e217845a97ab2a745224bd3949a14da467c16700aa233a2ccc5990b2e15e430f8ae297a307a410345e78bce05aa5e7c41b06a52f3606088de91c303040c9479384960b720fcc1f9141d1e463c98791081223823c9c40508021e4a5e5c0530c0d2f26243830a978f05f42e34bc582fa06525e1c09f05e2263a06ec18701ba0672593c5bd06a614545934b05960a134e27b83528987134c2614a6594ca11725e0ca5108b9130e2618bbf94be149a5dec41906a52eee528845e97730cc42ee4bb78622186a5dac42f08020e5c1788b5896b72d6c1f44bb381ba038400f4bb1875e0cdc5944b91972214ba529c3af14a52b3e2788ace809f07a40274baf953a116a5d6c07502ed2eae04f89a89753125423d4ba7870a186a5d2c4e706e207541fe841b03252e8e54785171743139c2994b9f813e0bc42db4b9d8ada063a5cdc09f17012e662e686210a6d2a06178843715020f9a29fc45302b214fc3118532972f0db456f8532972b055406081670b9715942e54b93857e14d2562c5b9063d0f8e191832107c62b125c8c42706c52e3e17f83ea971b179c56c4b8b893612541854b8986ae14a24d6c4bb13592e1e30f81590abd26b604f89ac970b17342bb4b838a2e14ca264c02d09912e0621f856d0b82063c20d834e82cb29ec0b24b7f898614ba5bec4190a652dee20e853496f329d45478ae395c6171a276c47b067a13b41bb4b77805a01fa00ac0150291179e29886248b9715d42e585e696cf0b1c5b38a8696eb2aec09383eb02ce0bbc5b9c3fd063d2dc652f852a96df0c441b74b6d80620c225b5c0e506f12da6223846296cf188c2bc819896cb036c1bd4b6382aa05f40c94a6b94d60f925b0c43508ba05f42f58a7503252d7e06d811696bb0f9c5adca690bda11725acc3e714d217b422d4b37886e0bc459b83e696af048c0ce4b558a2e14d25a9c4bb09f92d46204826c969f0cdc1bb4b4d86620dba5a3c41b06dd2d0e22d8a6b07d1174e2e9831e957b161c14a4aad896a14a2308c43f02622b64178861094ff150c2f04a6789060c2a0f1c03d0916078a30dc33106d9184e1f583ef092a184a30bc3eb0c2700ec185400380060282308ca7b07cd166e29d859a8c1f139c1b6460d89060c1a001c0030a99181e1548b428bff00b401883ec8bf70bbc1f5430386060faa2fcc44308c517d61c384bb069a0db40b685be8bcf11445a345e5889e2ab22b8c44f0ae117561ee85d48bc7113c5334539885e29fa230c44f157908260e38208832f11540cb41e5838e0792136c44f08c109ae0e5826a8417072c13641e7838e079a0e4c1c904150dbe228836e87d30f741f443e587ba0f9222fc44f08bd14d62298534832711540c9419988aa0662299c4530a650dd6229853886e711441ba437188a20dca1b6c45106d907562288370838b07140ea453f8bea14fa001c60d0005177e30985de8a7b184c29e459d8c2616722e2c6070b89156e303855a8abf183c2af45bd8c2e16f2090c6170241170630b85c08bbb186c2ee44718c2211c219ac611066914ee308853a8b47)) (q (ReplayFast.packedGroup 6 0xcdc1ec428d83a60a3266ac0db19a70ec419b837a99a3135c29743e5885e0f92667c33706fd1aa63548174999b08fc4584305860a0fb25d2c0c1174928d62918a3481c7037c071459d8b3a160a190c05706410eae19b83ab06ed302e2bb8a750b9a17ac605836e9733104422d4add889a2b72562c38b158a30d2532c43514ca30fa30dc4e71732186a665c13b02e10fa609883e89993135c0568ca8998f002c00d8148998b06341a84cc3868619c212cc25913b10ffe188841507fd330612c89dc997f0acc47a4cbd874609b25e0cbc10b5d32ee162881e99730acc47b4bf1889a02b426b8bf09847057c1608198950f0b1454344ff984613fa53fc13714fd32de0fa8042996b0acc3d147a185661e82659c9e50f5d2b3e06d8ace863f0c441c1831e809b01340f54cb1890e0faa2e7c5cf0af6064a657c247022532b61198cab841a2be2654c1d904b20882053c0a704352ad62198ab4994f046408e80cf0092007a652c15502be1e9a651c09f05e21752644c92d191224da641c2c102be1602238c4710c152fc619b83b106c117fe417838310610d365f880b0807f320c1a64039860217fc5f88039007d32861c18bb6993f16441af4c9d879a137a562cac50bdd326e219845c99330adc4004c9785660ad440e4c958622322a649c2c7120517662ae85d8991703041988c8a80f701ec0ba45e9873217a2648c1270529323e1d98462991706645c28c8a991b0e245314c8b87120dba644c2f11291321e2d582d8990b0ee4231416988aa0cc4060838902d2064c1fb85bd0ae5320e1778c549903145c4944c7f866219c21b2c58306ca082a2c2c5430b0931f61db837c8f03248c16289508e2f1e0402b871698f72a3c29b4c7998420c1a63bc12718eb076414a4c1f983e0a3a639c58718a90d560e681d104350d461a8840d06a931c60ec821a98df09f450e4a67864a299a636c24b05b5078624481e0895f12bc26c4c6b84ba0b8a26ec0c106dd085610a82948433086426e4c69848a0b6a633c38518110216163808496cb0ef42788b6498cb0c440b446938d260df4071c0e3003d1306260847a85c3094c1704a6b872e0bc4535845a977b091416e428d839a0a32560c39715812a1e160891283cf079c4384169866203040c98b8506dd02160ac8169010a158420e8a8f150d19ce2078bbc814f029c054801e861f120c187467187ba10dc2de465f8ce219cc00f44b98cc2197c00f42f3873212e4179834c94c3139c29b8adf17f11a4e06f8a608d1f1a3c349801e98c70edc1bc4b6789ce0e1c27e49d5886e27525a1c43517b51e460ac879093f3100c4fc4b3782be2d9a540c40315010f7e2018b3683930b0c0e44335885e2d0a090c3df02410ba6174833498c3145c5454c13888a304a5acc401085e2d62601c4e718060dd262fc1b7150531761c5831106d9297603d8a5c8beb0cc421e85f498b70e7c1aa8c4d17ad276e0d38177152e2bb24ecc9db05a60b544ec4c5984a20b6a62bc0750939315622183ea98a70bb41dd80db06f13146222846698970f0c6254c4f8a2e1bd205ac25b05c502be0068019015e02d40a8c3c902a1163e21d858e82a30bac1768150936310c41c2833113622f5a626c5c50be1312e17580770659312617582ed089a13341b14203840616ca60dcc1b05b9163e09c817d0b1d1c0e38082f10e050cfe0ec828e81a3034419f8378988f0c442058131166d2d4e1d08b52988b110c1f64c43813e212a620c8c5114e2a9c4614bd1881e107455a4a9195220dd2030c06117a113be277847a8d53014407c46458406077a242c65d0c8a19f458786a884031214102802f03bd012e100804a8b270cc428b8c3084d7164c13544bd85522fd2025c04b03d5127e24f84bc891b00b404041e7858a0b0c42d41c9858e2182021c0430919023604681c8808b01140f3448d891a079a61fc17d086a063a5ebc40117ad068616681ad034130f612880fb83660b6a01ec02b01f600f261dc4a909b130e622583ea986f13841bf43298652120c018830c986b101c1c5845a812b048c04a801e9867101c1364c318722139c617c533185b188431185cd14a20db41f9845a9857139c5cc860e9853101c1d18a1e984f00c42418329061530960988b02984718142f84c21890e14a260fc295183b04941394c1b85a2096c0d9856e98330014008814a982f1cc43f8809f11712d0e2008b429487290c3f74c15813e03e2609c3ad08c530460db8588981f04e45564c0d8066053a605c40d08b53026218845a811f10c41ce845a807b023c0584039807200f41f64bdb97b6117214eca170216265a0e3c1c703960a724d8c9b10bd9301e219845a8abf15dc2e6857508aa0304188855f08260dba5cecb9d0ae530162b9809f087e2e72601c41906d92f4e1638bd3178d30060d2842906f12fc6019803707d92f560d68bf096972f545a540d581aa0de25ffc185033d1446288853896b710bc5ad45e582aa1792556c40108760e7c04f845b0bc617b420d85c1155a0d4a5fec1590bc92fee01580b097f30cc40ea4987813e0bc44c344cf899e14b25fbc4e70a6d183e1cc83310622183a0d0c0d703412fd6098840502fa02125f9c3bb08c92fc61668bed81ae068a5f4c2cd03452ba62288ae897bf04c44e24a7d8876056453e4b3182fa2cc25e6c4cf0a5127b617889ec810b) (ReplayFast.packedGroup 6 0xc94457467d9182058c4618447163519ee52b88cd078a2da224ac05508160a9c46b816a860f2c1c4618d431a8e347c3e78267060e1264428430783761f3c13383190e4619f433d8b19109a342c609884f109602cc62182f1135612541834b198e460e9c39188b5047e21540f38ce909ce2c626a3cd43160e230c4248d471a3e06ea57fc23f058633a457f4d4798221f3c6a2c49b04cd350e46184471a86341c4244d43960e06d442281b91186215445a84471a862c6c4284d4385862da41e383bb109630ac4264b078b12230a39ec73d160e1ff2605c0e51761136e26d8c0a9a83347c2c44d3f88ca17e46054d3d85e2285269dc3e91a3211c623f84709a730bbc6464d37828a0fc262ec12702e52a2662e8a889a6b0514551459982be166414f4d3382b2102413685eb0bde16542b2829b04fa275a698c395058a0dca697c5bf06a534b606b819c86e7139c0ea80c106e5068621281a09477139c25d8a3a8ba710ec20585d31a312f9e0d78cf4864b30e4192861291c30c4427380c117ce2382676c5891576302e0dd82d10add2b0e2058ac28b9703041c7831102aa172c56d4a7d828e299a4d1c2a714f91766098805513aa176460a46af85e2268a241c5f914f23154241803b14ce0c941e2849c8b2f027c5e3815f058e15cc2ba856d0b2e30fc13e828305350cae19583da8c8b113435743f58182302c67683f48a4f112c61c8abb05d6120c01d8cc7029211ec52f852680133074139829500121912101c203051d141e28382e29a5706cc5754d2985e216da693c35717912c760da8cf4860330e455d83010a5205242558b1c9a4b10243c84d23881217860ac85e0885b30e42258c2116e1062600c801d031210b2690c05902622a025e5c39f1795347e0d8884691b31cf446888d9192a237a68ecaa913ad346e46a83b911a5338e0af8c8a8a4f12ac293435986b2299a63dc23919c529be5d98a6e92d30ab44b44c5d858a31ea0eac57b0c4a15dc2e680c109ce07525a3c4e10a6d17262e48573168d2fd616082a717e9270e4e18bd696fb2df462e4d1982620f9a68bc2c5161d335e66b8a848117021c0458c189a2b01040ab81669a2706e42334a3984b606b416d4a35946a28e21f4c43b07d100ae03f897e801f00ac03f800f0161306621d8131031d2dde60c8b769a2312545b84d0f83621622686c38f16dd323621f809f1919342e223846318722aec0a18a6709062efe1ab8bbe9a1306d42c44c87824e05d2038c07102e9320e0938af4987b0afc61e4b91898a14a2081c1a7020529de178831e91af159464342fd885210941e182fd01560d722fec17d11ad11be22684d7172108262fe854f14ee11bc1044bcf890213621adc44905f60d6a5cfc09f179e178a5abc13b02e50596157813100b20592599cb3308b9136e2258a790bf23154294852b028e121c1ab851d06162b8426d45018a520b8c25a8500931705f46414091812202c24b9c98b01d625ca30cc31108a2102c1ee81310c32059a2c7c40502aa05f409c8b9f050a163a080c17713b604045ab4c09830e06725a9c1ab08d1180e273851716a6180c5f9ca8f0a652dee2048a9a960b0e7422f42e1859a0b82562c4470a5212045b84095812a068a550c24505c5270e5f985ea937f169c2b887bf951e2dea3aac40706222b12395c38518122c142f54717833e2a840d2428b851626fc14289c285170a0c14589e689431284395805900a61d52250c7170f7d0236250808c86bf13441af407d801e001c03e44f7856e230a24fc4f7093d275e15389d68333057c0cc4d07879a118a56dc40b15b5019e00f8067065934160bb810393b6040c681c185033934060db846682cb05944ea45cf8776173a67fc07705f60f0c1964a61870e298219ec33d06fd186e1c3861a8247048c0c44cfd89ce2fca67dc1b300ee05e204ac17702e60124016809497d306a45f44cf98726137267bc1b70add2fce0b68a8f03a92ee604380a08c1306a40bb440d88620e7c22f43f38c0618240b68a5108be09b420683f306d92c16228843117710526091814895bf035c0d2436987ee0da42de41d596fa07522e7c0d917e610841bc43738332065c1fe841b083a0dcc56f837487eb17ac1fa419386620e24060843f013e05f40c985cf0ae615dc2e0855b160933d61e88468819b03340c289da973310d422e43fb858a2a3c53a83fa950f24a4273892487eb06640cb83f517311376219845e80d30e4c66d85eb09b9013e034804e83cf2a1c0f34bf3835e2fca1f2c40107c9275620189d496eb112c5ba43e388160f8a2afc38f0abd184620286108b6f0e0c2db4c47870e311a605c407074a03046054cf3867212ca678c2c519d3139c63d4b8582be293a26ec0c1072633a41368411081a0fcc0cb8b8509b9173e06085cf03a933be1d48a9d96f22a72605c311181533b61c98cda87f7065c0cc841d07f533ae1d28c3299d30e4c22f8cdb0bd52aae555826c99cf138466a4ce5843e078410d4a9d8bd6117a44aca9d08bd1cae39580551129338e15282d888e311c42894ce18a2e0dd2030c24d00c1178602985e099bf0ea45e54bd1881205541638bdb17a21044527460780b2181a2f0c2a902d5143e286850f0bc133760608b3699b705b453a80c1168f06640cb83fd168d33662048c9a81a30edc0684cd798f617aa1b1c36306be))) (q (q (ReplayFast.packedGroup 6 0xdc6188839302da19d435083708ceb2a3c0b680b901821a145f486fd0d7e1a6c366402b863218d41c9800d0026058c02a802a8643054436a84970d9e0c84334446187260bac67c8674864318d421a84610bde16e4203831107260c8234ec2b90d6d0c8624c83210d290546175869d02a219a233acbd70dea30e436e415182a21934006801d0d2e052c36e81310ce91a8627386fc8ceb1bb436a84790dfa13cc33a469d86be1a922b3c4e716f9054622b86d518961b3c18884070716159c34e86cd08b617ac0b68a8f0d7e1bf4630869b0dea0544376469d88ae159c3348c4b0d7e1b5436786fd080e0e2c22d85eb14ea2f1c5ea86848d370b0c60146998272274a345cb0f02aa1a2a34bc2eb0d1f11241f5468b85a62c221f6c44907d919f65238391112919ee1538b088cf304c44eb467589ce274a337c44506b919b615f8c688cbf069c5f6465d835e2aca32dc0c113790d7e1e480ad06bd18ae26b85288c331004535460f859a0b722fac2eb18722f342b785068be7096c2fe45d98bd6319a2e9c1a905c117465d78bc48b570bac006801d0032004c3458c390d1d159e2b38675088210ec2d545678866159a240c4e7090105a60aa81688b972f340578c488b8b069c5d645bb89ce28aa2b3c435085e160a25cc00d003a006400984b90cbe18a4337866d02b20a9c2028adb00aa0bc42b385bb063d16ce31d8acb0c7916ae175870f18721c222c1c2eb001a007400c80130cbe30e433c455f85d631522acc1ad18b1155e0d6826089b705f46028bc48983101c2f9411d80de047224ac4cb0981120618882f10be91156076896686df0c441788331063e2c941b7442d8b8a0d3a1ffc14502e50f16216832585d630e2183c2bf1535098629480b505c61204130830180120bde58885b2854707dc500423782b22fba113c4e717e508960ce84291549026e46182a30136055e0d785888137230c1518157013507960ac849482af16245b481b1035622d40ab8b2f14ae0ecc0f282a7044a1c6c3fd87f715fe1ff2112c589036206ac0ab8b2f14ae2da41d981e50e6222d415380b3044a1cf44d04225854e0b0c11282d9047e2302112c159054e169c2d485ab151e15b42e0856515162b6420e822515fe238c46a8d391871089646d88d319062aea0f2c0b3116a1c443ad87950f1a1e3c11f809f132e1e5c16184e7134e089c4d741578b1206ac3c58589036222d40d58b69054e055c0f2887b16822cb44be41e598720bac45a8b69088e184c24c8c1303fe1ab4355862b15fe1a9a0abc589036222d41538157141e16245b481b1116a0a9c0ac815703ca089439c88cb047e102c56d88e30ac214c41dc8a8f11ca236c22983ff15150896112873100aa22da112c1590b1206c445a82a7044a1ccc30886190e6a304c39b42258b1206c445a82a702b22b642b1856d0ac22a3c0988b69047e089433d88c711a22b9c57a42258c22186468d8acb182623720f2c71b0fe61fe4205805515b6159c2dd8a0f047e1fec1e283b90fea29dc3fb415782b216240d888b5046e055c38d87f3092a0b0c3fe41578e6216240d8823702b222d415381570166079424a82c31189079646788c682af08dc2c481b1116a0a9c5658c1302ae23344688aff1191055e0ac8055092a0b0c472861911bd026e15188c3088e0c0445a8589035e06ac3f7826716d20c1c0f28157013622ca0f2c6990d3a07fc30941578f121cbc454805508161fbc45781310876055c66683c5077222ac5218d291159055e4e58b7712f5026e3c4872f115201545b483810fde099c0f686990d3a111c11b8325182622b418881ff159622bc45885d305ee139c22a81e50136055a0ffcc3906062efa0f2c22503fe26020abc7890e5e22a402a87ef0d361a5c45781310c32054c0ab853d0b0607944e48b7712f111561888055081603e42aa85570ab205b42b685b90aca0db45ba841b183222ba192c2370e5e0e043f788ab0bb20c92183cd450fdd0c0615181911a82230a151c8c3160e0c1c22a8c110372136c151830111310a8e60881b909b60a8c39683018b960c02151c3011822111c0dc8d3f09b6157c151817d02be0e045978acb0772172c44e889f18ca22822e5cc1105a215bc5658b2f0372136c676826f18e60a22151c75b0ff61fb41518b2f07721fcc2e587f68abf13d4180c1b91822136c2238d3f05a215bc6768c3900760c04693852888ab0c1c58388c3116a183c07481bb114e11542af8267088e1a943508d108abf111c231823f0582197432d8d0b0ff2157c3fb83b318261fcc3fa85d116f21ff22e8c65b0cba169c2e882d913aa0a8409387ed052a14a42448b708abf34c43fe4455916a057c22a8acb1826295c3fd88cd11ba291c15988a315f6238c201855e88ab111c23188b511822cbc1dc84550fee172624c826688ab0b041c08cdb0b7e03042e480e90166115433e87f3118e05f421f809f06622594593467d8182308c2bd86250aee17341b382c102be03a4188836f08322a2c46c460f8e622c1c30781b50f15183e4618b07060e22d40b181bb0cfa1c8c30782c1088e341c3f98b69078e0eec3fa87f718561ff2307c16303761c8c30788b517ea22f2307c8b502c606ec3f88a470aee17342238d070bf20f1c1dd88c5117222dc30788ba8e47111c3f7826716d2341c1e383bb115222ac4568c47064b) (ReplayFast.packedGroup 6 0x7ec0fc41cf97d6081c0e78abe8c130bb41bb80128c0f073452f44ef95d62f34168856f03a20f120a5c4f1002613ba00dc00b0036052c146445188a231fa2fac39706091766005801b029d068e5d981a2812b0b3404a41e383c630e2026c04d04610ebe27883ae81ef0ea407b8a40851711142324217842e307a142c28b0bb209dc14289e08bb3277c13f89e68ba71134668428b84de0a2a0bcc1b300d605e22a9c4d7089a0d8a0cfc175020e05ca075c155150a2d8453285ef01d62f8a04ac1a9012a067a29ec83d10fe1f7c08ac17d154e2242055c429084a02ac1d880d906ba00c408a40cb819614f42a945d18586287a2ddc14d024a0a3a2d9c3b908d116ae0d581728b2713440568360802b001c00a457d8746181a2bccaed02e113ee0d5819e89b3341c0dd44cf856e026a25cc285050614e20e2c32716d9009e01381f7038911e609887b888eb0c64041446d85b215f41ba4345933a267c1a2899a824b04940a543f9858a26fa1b4c3f906d1039e20080e688c310c45e543f5871e0fd220ac4051a310fce218861887d310141f443ed98a6004a181c44906050f662188c5a87a7101c65e437388122c3219ac447099d0c861628c92860b10d42e842e18f4604c440241d588920c120cbc0c5031315442a5416983b21272061c0ad07920d7c19481168007021c0618002826f101c54d40f58876027409b818e81cf04c45ad402181fe0cb2009c0130d0a008407380130daa1b34334817d0dfa03d4326855f0dba101421d8131032e344c0c484630c6a14541c08169172a1b4c52b86ce832f19a407a855f0dba10ec326817d088e111462786d302d218d40dc80b50d4903d6334817d08a230446808c5f189e1afc22286dd0da60cc43388573178d008601086be80ff0e541b9402b82fa065a010c2d101ce004c36a815f05820b3c01086f516d200ac565849707a21b4c3678c950c6900ae37e86d508f21bb427985ba80431bf463086230af20cd200cc39503a9004e01086e505c203d436a802b07a606ac1ec855f05d6003400c80130c86195c32a8acb092e02c4329873b0ca1004e2af80130cee2b2c190401387b2003400e855f02960bac00c8013121e1b145658497026202c436189870d81004e1ec86ed02b20a9c2af8451001a00640098acb092e02c403f83ed0e0e258c38243ed82b20a9c22883dd080a2b642b085db06221b3a1ecc55f0c5a1d2431386290c7a16cc1538159092e184431c43d3805606ac2af82e101ea1b5423c84f509e61bf427383d30c5a1d24313862905860a9c0ac8b8d0a6d0f4e273800d035600740a589d30c9a0dc433081310d8900ae01582e086e30a9c57f4321892e12e2170c0f50daa11e423a80e705c21b340d88d0f08ce13cc22284d9064218ec320863f147618f2190c6cd001a00640d88467088a02c43698ad70cd10b86175800d0032004c565849701620b8431b87010dfe19ac04f83210356193c2af807f00aa1c0c4b543218c6e1c0404f82eb15061c0c4c742e18cd206c4541800d00322b2c058849705d61b4c31a86cf17861b7207ac0210dca1bf40d78ab317ce1b5423c84f30da606bc2c4847508f22acc5f384d90dda28ec37a402b8b1200aa073c6e50043008437e402b87b21bd2010c6d501ea00ac1b886d308620bac073832109ce1bb424b86cf186a17ac54780210d7e0b0c5aa86f5187227b436e402188620c841c280e9034e193417080210d7d0c861c28431066230b429b82e185861afa073c6d5070a0bac0068479003a1b341708321189e30e42ab86dd0d6e039c36784970cd2053c279869885c306b427382e10dd90086228840902b20a9c22d8a1f147e17ac2f785f7082a16542b285b10bb60a7c4eb82d906220c5c65b802103ea11b21b8c0f50da600ac1b886ed08f213cc37e86d509ce1b541c282eb07e627c45198a37021626bc1a584fa86e31a1407a84970da61b3c21884070dfa2f6c35f4335948e19a2073c407194205b42ec402b81ea1b5431a802b01ce1bd437e83350a2e1a1459b86be864310c41988c2e81cf0c84009801901ce18d422b86d506e2125c1e9437185d630e41c9849706e203044dd86d30dba0bc436743718a3e0bac00680190d1216ac34382f101622eac32c433581821a12190c45707ae004c00c80e70daa18d41c9865b0d0900ae07a83210dea00ac1b883350bea1b3219ac6350da610c436a839306e2193459185ef0aca0c8437a82eb18721b7420086bf066a275a1b8c6fd005618d436a86bf0ba61b3423082c30bee16c463d84990d2900ae36a863507261bb401583710d9e17c4302849b0d2a08f457e86fc86430c8436683d9856e19a2190c635001a007400c86d30cd202c404f89930352193420486fd04e61afc4cc8a9b052e268212ec25d05b90546218859281eb054436a863507260c8401586cf06e217bc2b280f50c9a1afc691849b0d290cd6098866881eb1b540a8863506421bb401586cf07260dc42f5816d14ea0bac07a8c390dba1bf42738ba519d2270c34282bf0172068c35f81a905861b3207ac6690dea0f6436e839306e21bd424d8695047a17c430285f70aba0cd415b818d0d9a03e407a80510182182434243358dea0cd429186a109f90f6617583ed028a1a721b8c2eb17ae1b7461c84dd0de900ae22b86ed0daa18d418c83d9005619341b885eb19d5)) (q (ReplayFast.packedGroup 6 0x223c27288c307cf076464882e1948a17b453484010a7211c41f3425982720b820f9c4a303e60adc16883ed059e09642c5c95310de223c488823b0b1509660da8259099d0fb61f68484820305cc2ec81011a0a29b2328c2b311f10fb61f684768c9f24e44ea892e83e7128c32082b703e6253c43784010c872d0c48841f385a212140f986f50199128e250808b0c820adc4a9891105862fd431f84a30ac2173c5478bf71281022e15b808b0f71190615b89568c23257c3e6861112b918fe202867889470b0c229843b07ba1a343488777080a05644d18679054e15842b182b30b2a2a3c2ed8a69053e0a6c29a8537091e142c2518d3a8c23056415386108c7b146c69d463b86220e0c0b68b4c8c73100c65143df86220e0c1ef4071828201c231bca6913a918b621d8ad914f61052314c4a1179a1e2a313c2b310b1118623089068c330acc39f4607824e063435445a585a207ca242c2d1056607c223bc1a7019a05dc23b84848b1b10940ce458b854a262a2acc53d112d144609c85108a9f0acc3cd4547856e1d3a1fec131080a2a1434583fc8a7f0adc4a7452d921e05641538b091299022e4a7808b122113be06c8cd289b30adc4a943fd8bde15944eb885a818b0f1c52a408b82b219ea02ec43b082a0bc4098838508022fe45d38d1507fa10ec20a813115b20be40b382af00ba151c2a8808b018912fe15b886e89430adc3dc446188761e9448282f10829079616181e487eb136423343d78ab63052007c00f102d0a36294828d16162c04282860884fb0e741cb895a8483057c5e382c709b615d413e8283155d05e60a08178843306cc05a400f84320fd40074219897e24c410c87491296003c43482411822251420685eb16f2242a120c9491676242a10cc00f03660944171400f801e205a0d0c4a112d9003e00786dd0db22b14120400f87ae068412081b1167a12fc10c87b3001e24aa10cc1b119e9003e4988749013e01544c9800f12e9068612083d7036212fc0d08aa1013506860d8893103421d2404f8993128e12ec4f7821905c506860d881a108cd0f5e4a483d710d2242c553894a87af05f4434425d86fe0f5a053c1d900c2029a120c8170f66251425f8931150a17bc2b2825d048223cc692890a84830904434894b150a17b42e085eb151e14a42ab84b50e92242c04f839f08c219cc4448535057e1e4a120c241121509764a284bf129213bc4a589310f662a142f68517117a17042f58a8f081210fc54d8533057e138412e8c69128e06b41ce84bb02a21d2449d809f01ca0d4c197837e89df1ecc4a28869161e0afc5de88bc884f1084213852a898711342618528898f04bc56144bf897e111468084bf159612fc4a38c51097e205c3d981b110d205540be81b90e9211144a58a571826118c495893b0702238225fc341012a2512257c43514a5121603b8c56875f06f46354095812a205a118ca8f168d02561188931075e251c48580951242252c21a82c3090a1384273893b075624ac2038c29153614544a485d31179121621a8bd30a6e21a431184af1775025648589470dba1b6421a894b090a1d241d4845f0bd62de404a8868890b2f544348bd309c2139c66a893a875f08c41d7893088d70acc47943af9216252c36e86d9075e21a41fa8921090a1d2425f846b129112fe1618c611536188c2038a51125633e41da893a88d71b6436e846a890b0f2459543f58dba1b6404a43af82fa2a9c1638949099a12144908253004e0ebc24b874912760fd449544af87520e8c1c8874912562b4449d4485948e15ec312817d154e2a2c11b894888d711345644413977616ba164c5a505910d9615b89488693131c136c20f043d08c6118826d1292205c15b892084db1ecc40b890b150a17bc2b2834910d209b41668d230ab21d221a4cbd112950a8e0de8c6884ef0afc5794231926208c413b881684130b0c1538409041109de3d9890b150a113449088bd09ae252c2f58a8f1516145429742378a2a2a32021c51903ea0d940214231926208dc48588170f662a142f78565048221a411881ad0e92348c136c889059a1e4a118c24110d22a142f886050aae08c44a3874907521402120ca850bd629d45e3894a846f242c40b87b3046e23ca118c4cd0a5103ce2048a8b054e07f40ac861f0c461594528816b01e609b2108c053166508260fe82d9081e2f020feca8b054e2cd20fdc221043632c425741f98b0e0faa0fbcb97082614fa01fc4e70a2e10f425d833117e616fc01f4171835605c20f9c6650de20adc36441f191d607be64c88f883af0e5c61941cf86920d12013cd2b179a009a057c27705062732046c8bf0f16229c5fe87f0804f099401382e3035a07345f582d10a3e026c2b7844b05ba0afc2428607097e14b2025c14b0461009e2778265015e147c04d82d109ea03a417182dd035a15bc15f8485089607bc43d81cf01fe012c0f9802713ea27dc4d981f113e5009e1688027141226d4500828103ad009e27a82410b1a162c108854f03ee009c235808d0412281c2818a04804f009c4ca41f7930a009e140802683e7282c50789b9140607c612082090b1507be0f981f7009607c450781ef140507c60f882a283e727f44fb81fd03e625dc02589f2815f099416882e3015e041c2b7844b039e21ec0fb89fd13ee07f44bb41f783f225f40fb897a83f3) (q (ReplayFast.packedGroup 6 0xf424684cf045a082a045c4850c82017429f808b056e244452285f70b6200ac1618c7b02b71264447408b856e1d3c37a86f101990176045805d00562f34267405d8116128401584970056056c565805d0909059615b891082b72b2c24b815a80bb00ac13a8499056e01740bf891502ca220202ec453080a0f744d181590c7e0a9c161862d0ac2158c2b285db05ca11fc2ca8a8f14d20a7c0e3805d053505fe15b891682b70adc3088918811700ac05f808a823f2f3413340bf85a202ee5e685c880bb123c08f402b83e6017401580bb19722c8416882cf03ce288c16b80be817700ac0f9890f0a3e25543db86e70dd6128a02ec02b03e6017465c843b12aa243c161894d0dd21bb44608a45042217ac2f685f70ba62a3c2b685b1126a2a2c63d809f083a223463b818e80bb00ac15988f7005601744aa843b01762534436840117b6243a05dc0bb080210ec176874c81771d5c386870b01990176015852d0f6d00ae015823f03e60f8402e80bb16d22c8405f84610566133c3138d3111e20eb41d988ef18f223b425282f110fa090c50a40bf96420b4416781e71426133c10b85288177017401581f30176118465f82b30d6a1ac428f88e7056629142fb855d0752100411f843b058617444ff851b0a3213941f340bb80ba00ac07481f30a3e0b4413a817f0382060405d80bf02b609d421d81e710b61af435c817d15122a7c27184e50a32144a0adc27503020b8405d40bf87fa243205dc2d102c608fc45f8401148a0ea42f585ed0bee29d42b685b10d3e1a8c133884703da05f41628a4707f603d416c8305017e02ec158815b0b3506064a88a450bd629d4305417f80ba07cc015823f0876064419f83ed05c224342008a45075217dc2ae86bd0d721aec35f82110ba6241c60a8a4900a201040ba812716b22d2417c80cb883610740c0817f1862032a170c275047e147c21d82c307fa100452283a90ba227fc2fb841d0a2a146c28c84e50aba174c303840108762d645a482e50da20b821fec2c3047e10ec37086e50422174c499809f074217644458c7b0b4e16a42d68a8f0ada156c5458c15083a0144643818e87db07cc015805d067e147c4538275047e10ec16188bf080229141d485d113fe17dc28d851909ca157434f86a307cf181c170433f918a244c11f8951080229141d485ed0bee29a42d8855d0dfa1be410885d3127230545248051017205d40938b490c9e05ec24d81a511220afc63d4211983e077452f405d805607cc02e84470422133c29486490c9a08ae26a8b70842308fc2678529042211c435f86bb0989084637e86f909890236159885680bb01742a7808d00ba29142f785650c7e067e15988e6811b32fc02ec1f304ea00ac21d805d033e0ff452285ef0aca100407482d1038610ec1f081310c7e0234115887f055e0842115cc7503b2090c19f8125006600b410d89d9040f08ac103419f8a161ed202ec05d148a17bc2b287bb0c7e244a02ec50b0f8d00ae0f9805d0056342431a863102032e44267402b80ba00ac30c8cbf020229142f58a7508020acc313860b1686239a080c3e1034e035c0ce8185034e04040b9800d029d00ae0f9843b00561d2c3a88731148a17dc2d885eb151e18bc31982750a3e11dc3a08a8b162614dc28d851907ce1c9a015c1f300ba10ec2e284010a8a29142f58a75080209d428f843b07c20b4416781e70c16162c0be8b4315122a7c678802b0d7a1ae445384e109c6139428c890901720fb41708bf118fa049c0c68907120a0c240cf86ae8b1729142f58a750c16079c2fb85b1151e09d428f843b05a2162c42d86830cfe2a2c58985370a3614641f3883c8c1721c452389128a8b0bb42a245c58b8a0b444358781117e25444868b790b4e2c4c44585d998ea307419f45c58dc21b9406643ed82820fb223bc2c30e810bb623b865f01ae0bb400982bf06f20dfc1c084e113fd162e13385c5108d151637e84768a5f017c0bb451398ba0b8202ec1f300ba2da422385130e261eec0ab8d07018a0eec3d687af0f62079c615451383e601745b485890a26055c08882d1059e079c50982d71445144e28f87510c6618bc251874088cf218c178886488c30acc47d405d83e610ec159805d0f6a1eec1fec78b0f4a29142fb85b10bd62a3c3cd864b0c8e147c1618a8b162614dc28d85190ef60f9e27283e680bb07cc28f805d07fa119a02ec2b30a160b4452285ef0aca18fc489843b0bda29a42fb85b10ada17ac0b68191080a04c43a088e7011a118443f823b055e0b6459982bf00b21c5c4828425085210ac2978aa509ae242402e890688c3126c66484608a17147c233c9510dbe1b8c251890c87db076c14a408d914e04c4153808c80bb139c02e41f389b207cc1f682b70a16255c2a3823f05a2244432882c3099e119c2c582cf0486284a233c6f10dea06ac2d5817716ae00b45d9819d084a119a285c7b912ae1bbc37984a3122112961d0840300ae0bc460a8b170645107e1d68b4e8417090c638411f8a161014229843b07ba34ec289851b0c160dd42a284a50416047c20f44a388a60f740ac84050c7e15842ed82c3054e165414f848f13460a6c285856314d22a3c21d82b30c7a2a2a238c2c30c7e0a9c46b43ed856e136429f8957122229142fb85b10bd62a3c21d82c305662a2c589853711f21bbc379851b0a32) (ReplayFast.packedGroup 6 0x78e0f18271051107de1638b8483df07bc39480590ea507be02a805311250706543891e833f049c0988aa3001d05961668a3882b72dcc5614157871a04462058110829315943c8403f870e00fa088c4e7062207da085c73f05721d3a080c2c317ed03ae2c68b1e809f013c53740cb858e1662062cc9703dd030e21d8414817f003c41240bb806e0d62004c00904e102561568d328127097c061408d92de25cc077845480cf110c110821d01260d32024c4cd07820d6c19d84a705f60f0409e806680870cc40ab402b834e2a5c2bc4023808600ac01182b7009201765b48abb1872050c5c48a668093110c56986508047010c015855f0046121455d8cc70201008e0158043004629e40a38c5508860b4454185f907ea06ec062810b022207e45e48221099d00ae021805d0056111c26786d90dba08ac2944043819602fc01180cb0056012404a8cbf157630e401d80430c4e067c55d8461027a10d461c803b05d60acc5e98a9d11ee1acc27084e707021a4c4784043886a049c2258149011a05f402182c51a2e2a7c3d085150f4a345c21a82b3153a05941ce8af10f39010e65a8043017623a2046c08d056602ec3b7404982b6025402480eb1576049c57d81c11a2e1edc162817d086a2a7c28a8d1715f60b4413385d30f4a0fe41628a9d16260e743bf41c182fa10d40e082c1017615c43c38b130f95070644187a9055e1792075cabb024e2bec0f3820903821dc441d8a8504760abc572404985a22bec0df81ff1576049c0758b0f0f761edc5878afb0f4a2bec21a8b790bd60122075c2bf05820b143d489d9081203ac12687428413243c05d877483ff216c55d812715f6070605d8772812b056c21a809503fe08240e089468413217c43b8879107e0e741618413162507fe0ad8095086a21a40e0890f12c22a7424d827c838310d404a839d08be17ac53a8a471215032e242802305a2032c0e0802b0a7e0d941ff84f7056e12842a3886f08122c3c07582bf05a6049c0c689d9042a2632065c0cb090907f600983bd0c1107ce2598cf30842185c1f741d38792164a0abc38316dd032e02e81570196051469a8d37092e2af2065c05d0046055c29f84bf086a0adc06587cd0f4e2a745a184070f8227943e18385159e1f120d0c14303a9055e0ab848482cb10d43cf867d0f31055e02e80a70a7e10d401182d1037e12fc15b80cb0f9a1f243d382c317a60fe454e8b1309f2230c66087848197345c58782c11231012622f83d3073a32cc3d6404382aa25a2011c02b0092008c02180cb157630e401d8b210abe2da40b28a670606055a0b2c55f088e2da40b2818183a62c420b2cabb187200ec0ff8a6681972c840b28749159624c404f844715c22f3424c80ca82cb2c844a58749088e14ac3d989471216145411f8129858607f2065c0b30341010e011802b01960d94021848481970124011805d056e12842a380cb0116110c5708acb126e24b44a0843f013e01542058c5505de16da065c5470c82128426c8911047e0a9c1b882c303ca0b644a0892d0b4e03941188a5881170ee40728be51651010e0a285aa80470124015808b0252010c0118afb05661acc1e240238086056c3a48435012a027c20685ed0ada0e7c2fb88bd0dae1b6c2ae8191179a251c11f8a49182a01440208175024e2e0457a80230195010e0ad80431576049c61c82ef02ca085c21a80bb0c521e2c3db83a914a617ac2f68a8f17362a2c3d785150ba505963a080bb0e25010e0ad846b0f6609d4021890a82b7251437083c48253022c024802b0a7e12141b28129028a34dc69a815b0a8e059416182b7126e223c2068a9518f504a613a82b7025212820adc07b1579055e0ad8568814f051469b8d35184e05d2024c02b03e6012432e81af0b9e055c5f38365193a059415b84d9128224dc49682c3185501260f9802b042201240c080a7157630e417582b30f361acc09e89da814f2bec3d28afb05860824314878b0f6e029c3bd8b130b4e16bc5478a510a6e2fdc1e984e10f621eb406b8c7c814f2bec3248c3905d6029c55d420995f61ed20c0c485042206042504049805607cc10882b30412012402182178d760f12024c209197e22fc5e6894d064a243402486e1157630e401d80d7014e222c589823b0b4e07f4547851517ee14dc57b85d3127a138463e8bc8814f091c09f81d9014e01846554209856e0acc29f81299222010e54285ef0aca17ac547859508120b0c1538159041202ec14f8a8b19ae0a6c0b5812900850846485821108d61b6436e80cd0f65084616182a702b2251410480bb08122a144b481270bd617bc47985950aca22f414d829f02d609a40fa829303b22222105c1a71a5907ce04581570c81071e65884ac811700ac0458640823f10244eb408b92a2252c0458abb024e047a0c0c1a707fd05fe17f83f082b72aec6638a5e823f1eec48980bb854e2ff2045cafb08c101760158364807b100c1c1836e805700ac01e805d01160b4405d84bf1596125c58e811f056e24443a7892d126e291c11c805707360f5c2bb411f80560b4405d82b702b5022e01e802b05a2022c0c082b7023e079c0bf891083031264015417f82fa2d2c4a7408b807a0b4401582b7017621ba01ec02b017e00f2024c2c3121900f602e802b011612140d58b1f084a067427d8b3d17ce2b2c2d581770092))))) (q (q (q (ReplayFast.packedGroup 6 0x4e4105842508560614015814f181a012c06c80ab06b2246a025c185085210040d386cd123e012c48d82fd123a319c2f5865f023a2a3c15f81c10a6d012e5da8c35123a17ac56e816d151e159c4924043846a03340118149030e24a401c8043028a34dc69a808102ea05fc175832709da052401c8023123a247c2068c4d067d010e0a48023124e2484021891f076a302c48d891d013e0fcc178852307b1010e52285eb151e052401189270a2e240c299840115360afc2f6856d07ba1b1c3658435089e13ac2748043034a05ec07a85dd06d20ccc1b585db02c2057414c85430a1e26da021ca450bd62a3c0a48023124e145c29984e909d6100454d80e101720afc0a480231206249c36686c70d9600e4021891b009e07ac60f88b50492077405b804a808729142f6861514d215b42f5816d08020f7421a802315d23434021816102ba0a6420d833301ea14ec2a188b50c02143c1248a0d07ca149417a849e830f061c11ac1490635061e0668023007205240538929124e24944908517095e10042f58a8f15362e845c182bf01ee247a066c023007205240668744825b04b453f4081828a34dc69a8abc805f08f40c3401182ea0a54148802f01020044139422588b20e8c27f40d981b20892119c01d05d630e40a741d58572239a0a4c2cd007206a416f4097983e122417b4039812e07542048023007205220eac0390591025e04b835b007300e41cf809703aa04bc293800f029a07a625c89d083ab0e7c18080970e7e07a424c8a850bde15940ea41e9812e0e7c180889b03d2083612b860e83d310d439f88f710fa337c4734039873e025c01c8a850bde159420488f90f22244201cc2b900720f9c166839f150a17bc2b2809704c6075643e8d2311cd00e615c809711f60f9c1cf8a850bde159404b803911ce05646918ac310fa126c4764039859a0f9c28b839f150a17bc2b285eb151e0c0404b8457024e04c400788e71a4614cc47b86b30d6e21f427084e7049623c444d80e5149608d4119837d03d2083400f81d506fe0f6c210803887cf0c0404b83e385721cfa1cfc3e3073e025c15c85270f710f8e1cf800f06021c4c15c87b9181e1ebc29484d70f15052654285ef0292240a1cfc0970f350c06180840917aa008c54285ef0aca0e7c3c88902873f025c1adc02311d50c6e01181f10572249a180cbd50591097601188848407008c48d40978406025c011831b0602240c12e8abb024e2c0c1cf4359976a247218dc203012e008c18084090636249c481835912522a6c15f835b073f1764442435b950a17bc2b28b031a46049c17283ef084a2b7a1acc02309320d6a18dc3010406025c0118925124e008c54285eb151e10d44948c8117422e0c48f84e101ca17644818359110a31f466f874484bb008c4818159150a17bc2b285ed14d217ac204844f06b609744904301812e0b2601187aa850b14745d4425d80460c6c24d891a8407008c45a8097812e094c3074187873e305204bc187150a17bc2b28203012e243c691825d0bb2223212ec0971181080e04b8bd50e99025e1018457012d07ce20185e88093172c02440f3858603ca001c0c10005068623981f280930684024421b847a12920a9c2750509025e10d8187012e231421a891319be02762ec8890812f086c0c38097086a02744888cdf0bb2223a04eca850bd62a3c1668191013a176428b8ba11706221c07bc4e101ca0f8a04ec3a9150a17dc2ae85ef0aca1024011823d1a46014c35e86b901ee305407c8087120e02740cf81671a2a054c2a182c916f5025e461818704362f5454285ef0aca17ac54782cd086a008c28b88a719be05645d0887b170622ec12584e101ca0b6c119837d0ade025c12e819f13ca2b0c45b421b97aa1d44180818683b703940098bb28067076c14a803304350c065ea874f059a2a142f583010a2e2a3c5d08b830e8e13841f1c37f08520692180c0e517461d1a101c2cd0f260b745f582450601061e16682dd048a1e2a06ac009040502ae19b83b101aa2bc40c381850156007a027c07b027605045d9804e86370f7409880c30bb60c6c0b343cf88f2207208ec3cf04aa047465343d7967624321eac023103d033636486cd01990f4e38f840d105904761e7811c87931d943b18ab90ecd0f06453836f9676211a1b2c05907460f8a1adc903110a30944904359920622142be891a867f051469b8aa305de323448e433b87ba10e42de432b85e20e0c4f543218c7616fa182c5d7083610b212fc30504be015c3b1429b88060a6a18fc40300ae0a6a185c5b5063d0c160b1805304bd079e28b881c8393079c0e442ff880a04c40b342f988862b4a176c0230fa50b963a282e180461c7216bc87300461f52169c92903822fca160c17d10c1006600c8bc6839324a419081c8856f0b1c40341a397fe068a159cce70a6507260e4885c8223145c08842b181ae32ba156c39519f90a6e21b8d288527114c5c38c60851305542048b60814b101c2fa40a38a7a1fa2000c0a300020292075c1ab01d509f618c83d484d30c6418542678a0a0caa102c2051671097e38c875900aa1f82126c80f103e0b0c403423196ca108458d422d8e2a1ef402b877c84571f5c3ea82f10fb5085e2338868842b0bc440842119976203a104c33109ce07fa0adc055081616e42b2815a83ff114c2de861d0a65) (ReplayFast.packedGroup 6 0x211c3158864803b307c0c0829102ea09cc100801d17210026010800301d2003c0088457037a002401c81310f35002629482e317d609141258009012d00860078021008704e413a8539097209fc1388a1c805308f461b8224804300a40078401086a11742f58a750042239c5e388fa804300a4010800e8053010c014800f080202aa021c02902fa010c1228c40808700a4007817d0086244c5ec8b4a8087003c200843508ba17ac5478042805300a4008886e805300440148871001e1004129805680530044438800f080210d422e81810bd62a3c008851700520914342886d16aa2e845c182bf10ce1384025cc1f03ba076423d820f009a0cf2014c011108d009e0088870803717ac5478b828007000c00d800f00da004422b80270ea21cfc0148139007305340de89c4804f006c007800300da009c025895711f200a401c404b800609940078a450bd62a3c00d82b911f6010e5ec8b548037115c00880030086003c0368a45003617ac3a8874f151e01ea021c04b008501ee13b8b54803734ac00d406d80221c944388011004e21bc200826500af0c1c16e404b851a14a45e68499027609cc04b4043804e06f4283402180222164288886e803705f40078a450bd629d400d8b4b057e306c16f401b8f4a17cc4534003801e000c00d802100521d4447d81b3097227a2014c00f08022d0c01481b30e8100a64f484b911cd008600d8003001e004442c8725027206cc138853913d209e44f1401b8006003c0088457029a29142f5801b0042010c01481bd17bd008652285ef0aca1eec12c802111f5010e0088a450bd62b1c0144039948a17bc2b282b902721ee4010c4b906e5006e008877310b204c40f44003801e1004008800300361c943a88b430e81006e0d9826103662d5c0bc8011003621c40be8913187a2d2a00dc1b30a5e100400d8a45168617ac5478911187a2d5200dc011086a21b4340886f0d0a007c00d85eb151e211c12d82db057e2d5200dc45b08b20e4443180d110cd000e00780110036000c5f58a450bd629d401088710f761d442fe825b01a900860078011148a17c430285ed14d217ac53a8529096a006c01480c3008621b439286850072130c177842710ca085c1ce83b718c60084280404382fa171c2fe82510e8100e6436886707222b52014ca750ee605f42e387a48007003c200801100ae000c52285eb0bda17bc53a8a690aca00a443787b9079e05545b180c314ca059c05c809904a2014408b83b1076e3222014c00f0022000c52285ef0aca17b4534856d0bd629d402b840107ba10d4227804b04b600a443887bb02fa05545b1813101ce030c60c81670172148404c80510bba045c1a183b1127100a600780570006012c12d8a450bde15942f68a690bd629d41b3840107ba10d42278517008604c4061806d02fa2d8c53285dd1a2a021c0148343007101b60088a450bda29a402180c3026201b41a08217093620f4581885a80db00444368a450086039c09885ef0aca16e41b38865076202b403d818b1572218c1d18365131220f40ec85bb00da2d7a03dca450bda29a406185170ada17ac54783dd086a113c2ee8c1900520224050854b05d2138c5c1404380221dcc54987a48007003c20080110086000c03d886f0157190c4ab407b802210041ee807b10e21eec0be80e70a421caa03dc40107ba00440a8851710da05f43954043802229142f68a690802113c02187b11286219c4a0893f0262030c0be8517073a178c1a1833a80af004422b81bd0e261c94587866d0e61000e13a800f0022008c52285eb0bda29d42b68a690006015c43787b9079e2d8c0618c3f057600a42d084b11771000e0088a450bda29a42b685eb14ea008c43887bb0dee1bec0be8b0f16c6055409880c318322c240148003177204842a582970b460b2a02bc011148a17b4534856d0bd629d413a80570f6e1bac373886d0262039c061817d178e2d8c0aa8c3f0a1a00a40018bb9024209ac2a64057948a2e8c2f5404f9186012e46280110781010e2008011148a17ac2f685ef14ea29a42b287b110ce04c40618b6314ca021c68a8029007302840c480c6802300440a48023125100be02b8b14805704e45da40118292008c364804300220f144904011802200ac52285f70aba17b42b685eb151e012c0a480230d92010c3668b01124a03944d6891d005e049c0278af4805f00e40a4802302ea01ec028802f110900460158a450bda15b42f58a8f009603a40a480230d92010c21a845712360e94072801111d604e45ac8bb5116a0bbc48e84d7089a19141b18099031e013e0bd841d17260692008c1490046246c36686c916022494008891d04362ed4442812718ea22d2008c14900461b3401c86c91602249448d83a5148a17dc2ae80e908ae00440938b5905de013c44282850ba622d2027c0e90046015c11e88b501f202642a94011889a00441428b7e809700ac0a480230d92010c21a891f0726117c2f585ed02da2a3c2e0804b124230e41778c8d123a279448d87550ace015c49284991109012e0a48023123e10d4015839308be17c430285eb0292008c36480430d9a2c044928a87055a33a405c82bf034a2adc45a84b509ae13f448e80ed136100ae0a480230d9200e43a2802b034e2a5c36486cd167d00ae01c80cd0086052421a80230d9a0b9449088eb034e)) (q (ReplayFast.packedGroup 6 0x6c006c007154206e440c8007154206cc3e9875f103e002e5e88806800f001c005800d0a5213540c08bcd088e2b1460f801303b2323c24e400d8016001c0c0824505ba0b3455081bd15f62e4437280030cd1002e003824505ba0b34550852917d6135c005800d1822111c030827116e2053403486b6801b14a426b8427037a2e440068013046608bc1338174802f201400889008017005c00580b106a9009e2c883ea8043103c0fb401599222ed2003c04f000e23e400a804304ae0b8c0d8800710de010c12b801505ba0afc17181b70042001c0be8ca50e9e06542ba8565004e04bc02b84db126e295c49640278086095c00a82e3036e001c3dc4021800e207200ac007002a006c40e4015807220d2003c04b0086095c00a81d9004200b40138006805b17e40ec825715961414033402180860054025825705c60b740db801d98ea07642dd8033005a081a00ac0430932012c021825705c606c400e804b0086095c17181b1004206dc2af827100d2331c00a8123009a17e422182570c2631545d480bb0691013602182570abe110c52b8b8f038e28f4136847a8043012c138804304ae0b8c0d881b7029a01a400ec04d1001001e221801d000e0082026c04d10b101a60578c6f13a100762218067003a07ea032c06502ed012e021820d0096010c24c8043041a0282027c5d90087010c447804310fe013c5508043036201a404e883c809f013c0b18043154206f40348149111501a602187de809f010c550804f036e06c43bc87590ed62cec3c3404f80862a84027807d008601a400d884080fb06a40a4878280d3010c0c88096809f010c55087590352028a021caa100d206c40218245009e029403e82dd057e216c0298155166215d42b282ff0906003a03ec04f014a014c0348245154206dc02182a9141e25f411e808300fa125c52b8bfb1342027c49a40a58e82013c0348245154206c402182dd057e120c00784bd0e49013e0348aa1036206dc021804f0f7101a603482450c1d01a6021801b129e010c025c01b00f5010e4038043048a2a840db871d009601a416e81e7057e14d430f85650ebe014c15485e112fa1014041800f08862b82034c2450e3a01a41548a0f047a206a034caa1008606dc3af404b8ed2014c154804b12fa125c041404b8552012c50740439032010c55081a90fa6029438e8819103e079c15b8069100e2de459b85eb102a02e4675849717620f4a052caa1035202863e9871d1032207c0f380a1082210cc0fb880c8143201c677881a813b045444740978ab2006c051409180b22a02044c90d10d612f43da407b90d60f5c4a8406195760c94030406d8a3e003c2c18abb00c314a466384c4809f013c3b9404b8e4208f441b40438ebe1c7440e88070812348c5548c9a8073253c15c88f48053057c1638983159900861a681fa803b02440e3401b8042000c008801b10de255c49b891102be2f1c163857514ea02942b285eb125a007447c85971a4a1d3c3dc81b315dd00765e8840d0f721d3c0a28cfa8037006c008806d0071006e00180a700060604010801108ae006c24c8c1f0922125c0fc858708460fc40a381df18d606f40a581fd08f6125410781a08037000c0c08021002210d4014886510e21a1442d877310da145c1b78409150a0e7425d8151143e17b400d804310ce0afc2e084e116060074122883d0e4a076406d829500c232b2014c003004205f40278ab5150a17b4014893912aa244c1ce84bb1882010c581809c8087170409383f105de3312014c5eb057e00440c0851716761afc487801b044e0f042708909048a012a010c02912ae010c01084351222190c54e8bd3080e0e4c270892d07562502036c2b90099015e0aa84c680530ae40218029009b23ec59d88e6808700a4008803910dd00a622b80110006008407480290892010c56983ae8053000c69a804d004203a4008843508ae06f43dc886f12a610245878155057e2d8405c80c112820cdc52d8c6d125a00a4447404d800634d422b8011004203a40de800315462794347812705de01340be804f161e0afc6348c40809f1eec59d87a4809b1dcc436886314820ea40ad85ee80870c0c551849905ee04fc1394027860627940b48c1e8043008402180271a561d42013c043004e1d443dd826510a5010e001844900862b4c695810a8087010c026817d086a145c13b8a9e80870044392886f0ee6099420480568043000c224802100862b4c4ab82b911f5010e010804f0006009c4ab87510f7602b412d840902aa2a1415c8b610bde23ec05c856513ca1a3c0cf892f02ce014402c811711220d5c6544021809e000c010804300da1d3c67f892d080e190a036c00308922b4c0be84350a2e2a7c15f83e304b603ea021c021008601363dc84090c85010e010804302fa2a9c0ea4043886a00840be8517153e0afc0018697009e004422b82a3000606040278303015a096c1a4847a8043000c22480110e4a21bc0108ad300730ae442c402180221dcc54285eb151e145c4368ba10566219a00ec435173d0026110821f03ba02da001c00f008600240be8003001e226c12282dd057e2d2c47340098006004442c4003807200840078003001200740938aad183a0604294804d0c561b4c5c8404d82fa003c04b8793057e2d2c45340398042002400e81270042003c0018aad0022) (ReplayFast.packedGroup 6 0x7340e8806c81c306ac03240a5814a0df206cc0230ebd032615c880e801f003c49040bf800e207401189268127024c401400d800e003205dc385168902b616182d90b4e16bc5478a5115322a2a04ec2c516f2169c63d409385a20032045c431160902160aa82c505b216043df85a6805f0e340174083842a205a01ec38905e200f407880ef0642298a025c4970052008c565804b010a1d9404582d10932020a042c4970052008c1688acb010a0274041824f014201541cd81e512f6285c40581c51a79020e0748093010602d44bd40a18046204204ec029092e012c042808b893208e401182d10fc21f94049803d0fcd0216014849700462b2c042823909321f8a042c023105a0794404404b805203a416885b3011606ea014c2e105a22b2c5f383d1163a17e45b4823104aa02b424b8029058a145c01180850a1213841ba86210b9a012c4988831105e17fc5db40858b4a0272014c023010a1f6200dc40501420a9c01482e70396006a025c0230176012c40940bb80462052025c60d00462044178804a815b008c40e403d807a03b414d40a1954e105c149404f810e013a04dc2031041024e07480930046097a049c1ef0459021e1dc84f1010e088c27883b903a202ec28480ad0141021e5f2837a810b0b4416b8023010a08ac306804b870628c2021cb231552012a020c023100d005e09e801e801b0d6c400400b857a008c15d40039032008c49140018002008c003865d01250006001805700021384277881509ce207a000c00300ae19740038001104e002c1d1839110422ae4411400b801a001c32e8001104e10cc415800300ae2e0c3118a5108b2010c5eb88210ec233fc05f40018002197440c40018006015c00680670156005c28b80d7068200041c083a3072204640d383c919b217ac5478375057e300440a4001839a001c0018057001a005c06484330a2e035c0748191068202ac03380d90016038c26e85eb151e0dd416a897b053a26d40208087032e0002005c09b0016116c1268a9081b3081408b40c98866145c06b83c30156019c50b8117047601e403b87590fba10242e840178cba000c02b800d01ae03a40c883410156019c00b80d90191005e11d87eb016e0ad400b400d8cba0384001800701ce20e402b80f509c2139c00640f580ce02ac06b865d01c2000c00380e71052015c074819106820364064823b0fd202dc07380c5105103264cb8a19136a0004043854b0aa203241b384f281ab008c049c0111245000e06a848b039a024c2bf844900060ce4050409381ae035417d809281cf008c00889588007074c00140e38562000a070c62b000503661a480028127024c001409d813a000a06ac35f000503462378002819b339400140cb866a000a063c213000502ee1078002816f076400140b58492000a059c4d1000502be1108002815b132c00140a98152000a038c4d70005015e02b80071249006e0aa8517080a0a9c5bc80cb0252006c2b08070815702b400140098012000a038c1f502d50196038817300ca04ec0ed80a79812007a02bc0231035002602b8008814b015c07140a380ae068a050c05708f5027602b84948137015c081409780ae2c02044c05715f1007e02b801e810b21d401187d680fb01f4011866480fb001c364407b8486000a036c21d000501a602b8ac480cf091c0014061979a000a02bc0070d9a008c3344007800e000a027c21f0005013668e8a44809705645f04045880210bc22e85f70b6208fc0224047880210bc22e85f70b6217bc2b285eb151e165416189d70a6e04d4027404589720b6200dc517080a0f7415380cb052602145538b37008e123c0958133030616140224003809622fc3f88023116a000c02682eb0036112c02b852918422ac40c084ab08f5015e3f88023116a000c00d81e3113501363f88023116a0134001804b117d01363f8804b1872015a025c7f1004622d40308a571596304c02685f907022a0c0d88c5f0136019c025876d108a213442881111091019e0be851f18810186026806100ce17e453e8a7880cf1fc401188b5009a2a0c0d8809b0572210c4528b3b1131018662a804d8fe2008c02688b505c609443f88023009a31440598c171325015e01188b5003622fa027c40915360564153829f05b205ac15e859d196d013667b88b4809721540d888b500461ff200ec25d0fbd003666a8832801710242038762800f001c12d800d04320b74027800b009a0072005c007016a06b4025800b10d6001c10c800b00961ed4027849b00ad013e006800704b60b7415f80b5035a0864027804b0016019c026806080cf149c030c067001d015e027800d000e0864293800f04b60b7415f804b00160184098858f00ae2cc2033c0891115018605684d708de15fc110405791fa23fc31b8572809f012c00588188097001c0dc80b4801700340058003009601360c0844b0a5230e426a82eb16e1012e001800704320182005c04d001a001c00585570fa5002e40f804b00161d7a026c00702ca012c40f804d0ffe1f445e8875c809b09d402680030096149c006404d84ea0034025806d00c205340f481350ebd012e10c8006801b001c0b2800c80871024603403990360e74409403394d215b460c8cc30185004e0be8b9d166100360098007154206e44a78013000e2a840dc807b001900b61cc8d208027))) (q (q (ReplayFast.packedGroup 6 0x7c084804d029e1304081404d81e207145da82f1031a263a00fc0770086008400183ff00d6007c026800e803f010c0018021020201f403b801f07460e2c02b808101b62ec200fc05f00d6019c05580831322033c0c6801f02762702026c0f1026e2b02021c02100ee040403580510086050c0a4815d00ae040c07883ff00a2003c4fc818d0535010e23284df088a003c07881370656020401a805718ba27e2010c05f00d601f400a80a7004200e606b806c804300540538020804f03c40ae828a8043039c03389d8802b0104000c0030002005401081128003000c0388003004e000406c40278006008c0138817085e10040218039027a05ca01cc0030046009c40b8127009a036401c80ab012e0bbc068404d8802013201cc023004e205c001842f080200e4021c0fb17b6035201cc1270046009c40b800301e22ed403b813d02ed009e047844b00c2036457d8043001a2aec003826f004e039c0464027827a00e4013827a80c3023c001800180c20002047c00300e302fc010c0d518c2189401182b50041010e15282a1003a003405b8145052900e603a81768003000405f8cd90bd62a3c63080d48003005403380950072010c07d80d700e202bc22b816300022adc0ce404397a2035201cc0570812008c0788039011e010c2fb40458172021a021c2a702b201140938023157600840218816812b015c00a8457004602ac01c800702d202540064169881202ac078808f0bee008c13a802082cb053c06d80de802b008c00a4161861e026a074c0e904f904660748474821703a408540838232020a08dc11b010501be037808280f301e4041406380c6020a03bc077010502ae055808282bb0f1c041414f8762020a0a5c3bd010505261dd8082820b041404140fd81fa020a086c10d0105050e1e88082821f043c04141098212020a06dc0db0105035e06b8082828306bc04140d381a6020a054c0a90105041e083808280bf017c041413d834e020a035c06b0105033e067808281ff03fc04140978802025a05dc431017500f621b803c82730c64186413786320c2204dc32d013504ce17d809a80df01bc04d412f892e026a03cc079013503ce249809a80c7018c04d407380e6026a078c0f30046204a06cc0d901e103ee17680ee81ab0f5406a40f981f2008c33140e381f6008c333400981c60022095c2a718c205642f341258936026a091c09b079a020a090c4bb070e0cc421f85170412089c0c58d2e822f0f2c04d411380c202fa03ac0750105032e28a8517019602fa02ec05d05f202fc15c800c81ef0efc04d40df822e020a049c09301be0a044e340df8126273a064c28f024a0a52005c24103ee16fc27284e30016106428c859f05e61502033c067010502c61d9809a814f06d4041407b80f6284a04bc42f16b90236510827f1435010602080f6810f044c046808280db340c0534047808e025a01ac0870069013e0b88ccb0282007a01ac035019201b201ac035019202d4027403595960ee46428421006a2ca406f80b080b706ac2324007800e016a000c00700010096003802481db001c0764003800e000a08fc0070391047600382d2822b001c1084111800e06fa085c0070375040e003891e8203001c40740fb800e1b2a07cc0070d8d03de003890281e7001c48e40f1800e1eaa077c00710c1039e00382ce81ab001c49440b181b602c2064cc850772140c2108376815b0e6c056407780ee026a040c00701022052062ca6908a214841f440a180f6007204dc0a1000e026a056c13101cd0076003801c80cb001c032404980920a5204bca2514520d2c1a24093850e0a0c4fd406d816a01b2041c00705c901960f880c500c90206011891e808710bc2008042800306fc00081c280cb0324493405b8392035412640498d1e16ea023c345068e073c513404588122aaa012cc81124d008629880251026001c407881f049a024c010881d18c22a6c311840714a22044045849700ad00863328045102e025c0104045800e203c55d8afb024e047c3af4025804a205c2008007103e09340228a45153617ac40e8a8f046e14d2022c0250042205a012c0250e3a001c40f824d01de20745bd875f19fe04dc4084025800e203c40f824d004a207415a8b7b001a34d43af4025800e203c00a8665046e0122010c81b000e203c52285f70b6200843ef824d1625008640d8007101e29142f785b90bda17042f58a8f14ea10bc20083e1002a1c74331866703da207c1268ae30a6a040429b87d30832146c28c881509c2139406b84ef18fa204c01c881101062ed4179834f0bbe00942a4804703e60c8c189805a802b206c1d480150fa6008440f4015800e203c40d823f002a1d7c20482a7015a207a00ac81b0752001c40786650102205c200842f148a17ac2fb85b101e62044078804518f6024c3ef806501ee066c40f8ce913fe20542708ccf102602dc00a40f790360ea440f8ce913fe03dc40a40f580f62842079c007101e29142fb85b101e231ec24d87de81e3001c12640819036001c407823f01e617dc2d8824d000e203c16c80f10542020404940f399d6103440889e5102503c6003880f05b231ec15087df14ba024a010ca9d08220082077c66507890126545862314a2008c0798ceb0ebe012440840ed8582203a00bc143002d039e04f843f0c722754178830481c7) (ReplayFast.packedGroup 6 0xfdc18b8315017202f42b585bf033a32341a9817b05de11f425b820915ea1464093812d188a003a00fc0d90012057c0c98d310201006e06c8001000600241d0838900ae00d4040401981b2000400180410012006407d80e7023e007c02b801b004a0174080401b81b203c400c811f01ce007c02b80fb008200240058b790aaa003c21b801b14220084080809d0141008660a809f00a2026c0b080371349007e06c8001000603ec0208009006a032c66e80808037036407d8041001208fc08080ed178e027c0fb857317a610642e084d2803303640008b530005002e06c80010006002400c800b0356137c145800f01e20bc41cd89eb003604da005c01901b200040018041001203ec073811f003e020401a8057074e0084078800b004b027411f80f50039008600c80e7023e036400480010006007c040803500ae0e9c07d8041083e29cc270822917a6284411f8100803f03640008003008203ec0af811f00120c441c780c11916066407885770af62b2c2e686251806015a00cc0d90002000c004801f01020c4400c802501f6008469880f11596015a012c01901b20004001801f0102010403e8009035600940788acb00ae2bfc15282a1003a0384006402581b20004001801f010200241a080e9016a2774541803d001d008606c8041004a002200cc0d90002000c080801f01020c4402080090032015c56580f10042009607d811f19c5008606c80090002000c56580f1013e01f40d58589017e0ae400680e11506007418f800e8033036400080030202010403e8009003203bc0d5805d0b12003c05f840305722e8c00685b501c200bc00e401f81b200040018035075a015c0788021003e002e06c8101087e010407180f9001203ec0768b7917a62cec00540218002000c01a805701b2010400482c3047e008407d80e7013a01ec00e402181b20004001801f81ca03aa00dc031007605c200bc0d9001208fc00080031a62180c07d8b21017d000600b80fb01aa01f422b8041023e00040af8bdd01da293c00783c50049005e22b80110041004e00480d90036004c0018409001e007c040802b02022a1400885ed0222019c06d85c1010e046c00b809901560e040a5812701e2015c55d83f1017e0bbc25d83508057004c00a400f902e008c007401f81aa004c001800901b2102400f80f100560bbc61c83f1017e049c0a88057016a005c010402b8026000c00480d90812007c0788c670bde16e42f685c10bd60e1405d84b50056010c5f985150a2e2bdc05f404389ce010a015c3110639007e00480d90026000c204868f05de04cc1c58311063a16e42f78b508027006c00480d900fa03540098101102e00a41e2805718aa079c01580f10266007c016c08102ae0102015c01b0026205c06a81010052015c03e83c5017e00fc040801f8026006c40b80d5020200a402b807d078a02fc01384df028203ec08a81e718aa29e40a3813f0012036400f80a5003a1384157823b08d9009e0a4815d010200fc0784013803601f4011800f14f20f140a38c55004a004c09181430292057407880810012036420582ef01aa007c00e811d00b20c2a009c07d0036008c0078a79004e0f1405f8441024e019c00480d909be037c0a0809901f6047c0094027819e034c044401f80ce002406c84991716010402b812501560594015401b8012036403e83e1080a006c080813100ce005c00f801d01aa02dc0348041017e2cec07d80c90282035c0548086803f035400480d9080a04040988067002e007c02b8acb006a03c404083df025d005e06c80030022005c07d811101320114144401f8202002406c8131003e03ec0768027008e0134091815d005a03c2026c10100ce002406c8131080a037c04c80ab0baa03c417782f10135011e00480d90202114c05c80fd020a2d8c5b48573017e0094534833b0066030c19780f105de19ba013c00901b2162405f80470172036c5b180810ae60314013404780ce002406c8131080a021c08d80990156048c2ea82f101e1007e033800901b2050406b8087023602ac1c08123012203c200dc3e10012007c00180d50096015c01180d900ce010400d80fb0282035c2c4811b03ce048c0a4802b82ae020200dc04101aa036403e801b00d202fa00fc4570029005e0088a6501f5002600f8021003e000c00880fb0056007c001801101f610d400483810099002600f8003002203ec00b800900ce037c055804701e10136026845e808f011c026c5eb14ea001c5e2404783ae022c021c12f00ad005e00f80d701f6034c0678009000602e403e8175002e0084011800f08022d84015c15f0081008600a8100803f0024053817680130024006801f021e054a00fc01f0042029c1454021803e0024006800302a601dc0358075021a041c0b7802103c2327a010c093015e0e8c0598056803f002400f8003014e11942238064803f03c4004800d00ea007403b8397003e0aac010802b00d601d4086816f019a024c0638591008d00ae0a9800c80430024006810702a5007e0788009001a01dc080802b001e309c61c8064801301dc03580510042040400f80a7021a03fc08781070006101c5cc85ef0b72010c078804d1a6e09a42438008809b0e5c0078137176a0bc40c689a8808713045388080803f0084080807700a2010c0018407173217bc2dc83ff001e)) (q (ReplayFast.packedGroup 5 0xbbc04083510162056c2e140058012035400083dd015a048400240138012035400080f7075a00b2006c1010032002c00b897f05720034000816300263154007801b015a046407880b70992012200dc0d502020064005851f002e25fc0098c55001e0f7400484f501e629542318a3501e210840908c3b06ee020200bc0090002058c1d0839501e20204145833716d6042a009c5f90651002e00480d50016004c05f801b001e110c0138465028203ec00b81011676010200bc00101aa002c00980bf0036003c00c8c55003a04cc2058016803b006c007800b184e315200dc0d50016004c05f80090002006c010806f00f2018c00e8025005608ec157808501f60504232828b084203c40148040805702fc00d843901aa145c03e802b028200e2015c001020204c420283dd0032035422980fb01da05540b385610ac617742b68033065e306407880990cdd00a600484bb01aa0004157823b010a03ec630862101ae0de43028b670101009600583e1065100860058013017e006c1f0802101e211141458141020e00941ae83610062121c09c402581f602fc21c83dd01aa145c004832f066e02042738311071a0db40ff85cd01da18841628ce08043002c00980bf0036002406a84810102008427080db06f9008600580130682002427a8399017e12ec178801b07c200845168a2f09522f3a010c031026d006e00480d5024605740a480f109020202009c589021e2da2005c0190002058c0058013001e00340a6813512e1006600080510036003c00c8013001a04d40328b69024605740a480f107be020200cc0190001007e03e806880370144000800b0033015402981250039002e03e83c5017e004c00682b9056a0402004c00b0886002402b803501022b2c078807d000217e408b805508160f1405f843d0032040404f85fb0b6d006603e800b078a02fc02b85f9022e0004205800900aa035400bc12b0081002e02b8acb01e2002406a800102c6003c0258101015a04ba004c057006a020456580f1066203540658453000200a40a181010012003c2348b69028202fc07d80ed02aa0ae4338800d0ac60bfc02880128013015c0a185f8800b02c4040400181aa036400080030012010400580051596111407b805700b603ec08f807f0102107c53984e1017214dc5268198800b002c000800301e2006c00c81170162015c0408005002e0402002c0d90002000c02080f10016006c00c811700ae02c4040801f01f606ac03e80dd00420afc051800500e6013c2c4806480430364000800301e210fc004809f0016006c00c811700ae01040588081003e03ec0d5833101c603e430d8a6119d2) (q (ReplayFast.packedGroup 2 0x1400080030202004407d8007161d00160058009000a08fc06a8001004600345b481e702520102006c00b0012001406a8001001a02c40408371008100360058009000a08fc06a800103ca0102002c005003e02fa002c0090202002c06a80010a2e00341c0801301e212ec04f8005001e29e462a803f024e) (ReplayFast.packedGroup 0 0x5002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18739 : (runProg 6 (evenMask 217) (s18739,get4 s18739 0) p18739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h29 h30 h64 h78 h87 h92 h93 h108 h122 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R (R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124) u128 128)
  have u116 := (R (R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124) u128 128)
  have u105 := (R u123 (R u107 Z2233 107) 123)
  have u111 := (R u123 (R u107 Z2236 107) 123)
  have u99 := (R u123 (R u107 Z2238 107) 123)
  have u75 := (R u123 (R u107 Z2240 107) 123)
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u52 := (R u116 Z2628 116)
  have u59 := (R u123 Z2999 123)
  have u121 := (R u124 (R u123 (R u107 Z3028 107) 123) 124)
  have u127 := (R u124 (R u123 (R u107 Z3031 107) 123) 124)
  have u91 := (R u124 (R u123 (R u107 Z3035 107) 123) 124)
  have good : Claims4 f s18739 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5116 u29 29) u78 78) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 Z1025 116),(R (R Z7511 u64 64) u128 128),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u43 Z2243 43),Z3810⟩,⟨⟨Z190,(R Z5361 u91 91),Z190,Z190⟩,(R u30 Z1318 30),(R u116 (R u113 Z2549 113) 116),(R (R Z4210 u29 29) u93 93)⟩,⟨⟨Z385,(R Z5646 u127 127),Z385,Z385⟩,Z1772,(R (R Z2866 u52 52) u64 64),Z4560⟩,⟨⟨(R u45 Z627 45),(R (R Z6882 u64 64) u128 128),(R u45 Z627 45),(R u45 Z627 45)⟩,Z2049,Z3498,Z4946⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5148 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1147 u94 94),(R (R Z7746 u92 92) u122 122),(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u109 Z2315 109),Z3884⟩,⟨⟨(R Z270 u22 22),(R Z5436 u22 22),(R Z270 u22 22),(R Z270 u22 22)⟩,Z1414,(R u49 Z2688 49),(R (R (R Z4326 u22 22) u29 29) u93 93)⟩,⟨⟨Z429,(R (R Z5711 u29 29) u93 93),Z429,Z429⟩,(R Z1862 u52 52),(R u30 Z3165 30),(R (R Z4767 u78 78) u127 127)⟩,⟨⟨(R Z774 u111 111),(R (R (R Z7000 u64 64) u92 92) u128 128),(R Z774 u111 111),(R Z774 u111 111)⟩,Z2065,Z3603,Z4987⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5203,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1227 u22 22),(R u45 Z2339 45),(R Z4048 u127 127)⟩,⟨⟨Z309,(R (R (R Z5460 u22 22) u29 29) u93 93),Z309,Z309⟩,Z1578,Z2764,(R Z4480 u91 91)⟩,⟨⟨Z499,(R (R Z5736 u29 29) u93 93),Z499,Z499⟩,Z1943,Z3322,(R (R (R Z4838 u29 29) u91 91) u93 93)⟩,⟨⟨(R Z827 u78 78),(R Z7182 u16 16),(R Z827 u78 78),(R Z827 u78 78)⟩,Z2087,Z3672,Z5027⟩⟩,⟨⟨⟨Z173,(R (R Z5258 u29 29) u93 93),Z173,Z173⟩,Z1244,(R (R Z2460 u16 16) u64 64),(R (R Z4144 u78 78) u91 91)⟩,⟨⟨(R u87 Z343 87),(R Z5494 u22 22),(R u87 Z343 87),(R u87 Z343 87)⟩,(R (R Z1675 u94 94) u128 128),Z2787,(R (R Z4534 u29 29) u93 93)⟩,⟨⟨(R u43 Z532 43),(R Z5859 u127 127),(R u43 Z532 43),(R u43 Z532 43)⟩,Z1993,Z3432,(R Z4911 u78 78)⟩,⟨⟨Z933,(R (R Z7351 u16 16) u122 122),Z933,Z933⟩,Z2155,Z3724,(R Z5079 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5130 u78 78) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z7577 u64 64) u128 128),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u43 Z2249 43),Z3831⟩,⟨⟨(R u1 Z201 1),(R (R Z5367 u29 29) u93 93),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u30 Z1325 30),(R u113 Z2555 113),Z4224⟩,⟨⟨Z392,(R (R (R Z5656 u29 29) u91 91) u93 93),Z392,Z392⟩,Z1779,(R Z2890 u128 128),Z4676⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z6911,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,Z2053,Z3519,(R (R Z4954 u22 22) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5155 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1184 87),(R Z7755 u92 92),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u109 Z2326 109),(R Z3980 u78 78)⟩,⟨⟨Z285,(R (R Z5445 u22 22) u91 91),Z285,Z285⟩,Z1421,(R u113 Z2708 113),(R Z4352 u22 22)⟩,⟨⟨Z460,(R (R (R Z5716 u29 29) u93 93) u127 127),Z460,Z460⟩,(R u116 Z1879 116),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4789⟩,⟨⟨Z809,Z7016,Z809,Z809⟩,Z2069,Z3615,(R (R Z5001 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5213 u22 22),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u87 Z1231 87),(R u109 Z2360 109),(R (R Z4078 u29 29) u93 93)⟩,⟨⟨(R Z324 u23 23),(R Z5474 u22 22),(R Z324 u23 23),(R Z324 u23 23)⟩,(R (R Z1593 u23 23) u29 29),Z2771,(R (R Z4514 u29 29) u93 93)⟩,⟨⟨(R Z506 u78 78),(R (R Z5741 u29 29) u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1959,Z3352,(R (R Z4853 u29 29) u93 93)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7214 u64 64) u128 128),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2091,Z3682,Z5052⟩⟩,⟨⟨⟨Z177,(R (R Z5262 u29 29) u93 93),Z177,Z177⟩,Z1254,(R (R (R Z2486 u108 108) u111 111) u128 128),(R (R (R Z4148 u29 29) u78 78) u93 93)⟩,⟨⟨Z353,(R (R Z5597 u91 91) u127 127),Z353,Z353⟩,(R u49 (R u1 Z1697 1) 49),Z2801,(R (R Z4538 u29 29) u93 93)⟩,⟨⟨(R Z588 u16 16),(R Z6721 u92 92),(R Z588 u16 16),(R Z588 u16 16)⟩,Z2008,Z3439,(R (R Z4920 u78 78) u127 127)⟩,⟨⟨(R u87 Z968 87),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u87 Z968 87),(R u87 Z968 87)⟩,Z2178,Z3756,(R Z5086 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5139 u29 29) u78 78) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1093 u93 93),Z7661,(R Z1093 u93 93),(R Z1093 u93 93)⟩,(R u45 Z2301 45),Z3866⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5372 u29 29) u93 93) u127 127),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R Z1356 u92 92) u94 94) u122 122),(R u124 (R u116 Z2665 116) 124),Z4247⟩,⟨⟨Z399,(R (R (R Z5661 u29 29) u91 91) u93 93),Z399,Z399⟩,(R u43 Z1789 43),Z2965,(R Z4736 u22 22)⟩,⟨⟨Z724,(R Z6926 u16 16),Z724,Z724⟩,Z2057,Z3555,(R Z4960 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5172 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1196 87),(R (R Z7822 u64 64) u128 128),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u45 Z2331 45),(R (R Z4006 u29 29) u93 93)⟩,⟨⟨(R Z295 u78 78),(R (R Z5450 u22 22) u91 91),(R Z295 u78 78),(R Z295 u78 78)⟩,(R Z1437 u60 60),(R u113 Z2726 113),(R (R Z4425 u29 29) u93 93)⟩,⟨⟨Z472,(R (R Z5726 u29 29) u93 93),Z472,Z472⟩,(R u45 Z1892 45),(R (R (R Z3210 u94 94) u122 122) u128 128),(R (R (R Z4802 u22 22) u29 29) u93 93)⟩,⟨⟨Z813,(R Z7056 u16 16),Z813,Z813⟩,Z2079,Z3619,(R (R Z5005 u29 29) u93 93)⟩⟩,⟨⟨⟨Z141,(R Z5218 u22 22),Z141,Z141⟩,(R u87 Z1235 87),(R u45 (R u43 Z2393 43) 45),Z4088⟩,⟨⟨Z330,(R (R Z5480 u22 22) u127 127),Z330,Z330⟩,Z1625,Z2776,(R (R Z4521 u29 29) u93 93)⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5746 u29 29) u93 93) u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1966,Z3382,(R (R (R Z4858 u29 29) u93 93) u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2095,Z3707,(R Z5060 u78 78)⟩⟩,⟨⟨⟨Z181,(R (R (R Z5267 u29 29) u93 93) u127 127),Z181,Z181⟩,(R (R (R Z1302 u91 91) u93 93) u121 121),(R u49 Z2505 49),(R Z4166 u78 78)⟩,⟨⟨Z365,(R (R Z5601 u29 29) u93 93),Z365,Z365⟩,Z1742,(R u87 Z2823 87),(R (R Z4546 u29 29) u93 93)⟩,⟨⟨(R (R Z613 u75 75) u108 108),(R (R Z6763 u64 64) u128 128),(R (R Z613 u75 75) u108 108),(R (R Z613 u75 75) u108 108)⟩,Z2020,Z3460,(R Z4925 u91 91)⟩,⟨⟨Z991,(R (R (R Z7396 u16 16) u64 64) u128 128),Z991,Z991⟩,(R (R (R Z2205 u105 105) u108 108) u122 122),Z3761,(R (R (R (R Z5091 u22 22) u29 29) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1137,(R (R Z7686 u64 64) u128 128),Z1137,Z1137⟩,(R u45 Z2309 45),Z3880⟩,⟨⟨Z247,(R (R Z5431 u22 22) u91 91),Z247,Z247⟩,Z1366,(R u124 (R u116 Z2672 116) 124),(R (R Z4322 u22 22) u91 91)⟩,⟨⟨Z403,(R (R Z5707 u91 91) u127 127),Z403,Z403⟩,Z1837,(R u45 Z3117 45),(R Z4752 u78 78)⟩,⟨⟨(R Z749 u16 16),(R (R Z6991 u64 64) u128 128),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2061,Z3578,(R Z4979 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5192 u78 78) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1218,(R (R (R Z7842 u64 64) u122 122) u128 128),Z1218,Z1218⟩,(R u45 Z2335 45),Z4016⟩,⟨⟨Z300,(R (R (R Z5456 u22 22) u29 29) u93 93),Z300,Z300⟩,(R u30 Z1538 30),Z2746,(R (R (R Z4469 u29 29) u91 91) u93 93)⟩,⟨⟨Z478,(R (R (R Z5731 u29 29) u93 93) u127 127),Z478,Z478⟩,(R u109 Z1924 109),(R Z3237 u59 59),(R Z4807 u22 22)⟩,⟨⟨Z823,(R (R (R Z7136 u64 64) u92 92) u128 128),Z823,Z823⟩,Z2083,Z3654,(R (R Z5010 u29 29) u93 93)⟩⟩,⟨⟨⟨Z161,(R (R Z5236 u29 29) u93 93),Z161,Z161⟩,Z1239,(R Z2456 u64 64),(R Z4124 u78 78)⟩,⟨⟨Z335,(R (R Z5487 u22 22) u127 127),Z335,Z335⟩,(R (R Z1650 u16 16) u64 64),Z2781,(R (R Z4530 u29 29) u93 93)⟩,⟨⟨(R u43 Z522 43),Z5781,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1982,Z3394,(R Z4905 u78 78)⟩,⟨⟨Z920,(R (R Z7333 u16 16) u92 92),Z920,Z920⟩,Z2100,Z3715,(R Z5066 u78 78)⟩⟩,⟨⟨⟨Z186,(R Z5302 u127 127),Z186,Z186⟩,Z1311,(R u113 Z2516 113),(R Z4184 u78 78)⟩,⟨⟨(R Z379 u16 16),(R (R Z5606 u29 29) u93 93),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1749,Z2850,(R (R (R Z4550 u29 29) u93 93) u127 127)⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R (R Z6805 u64 64) u128 128),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R (R Z2044 u99 99) u111 111),Z3465,(R Z4940 u91 91)⟩,⟨⟨Z1001,(R (R Z7443 u64 64) u128 128),Z1001,Z1001⟩,(R u43 Z2219 43),Z3765,(R (R Z5096 u22 22) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5117 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1028 116),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u43 Z2244 43),Z3826⟩,⟨⟨Z192,(R (R Z5362 u91 91) u127 127),Z192,Z192⟩,(R u30 Z1319 30),(R u116 (R u113 Z2551 113) 116),(R (R Z4211 u29 29) u93 93)⟩,⟨⟨Z386,(R (R (R Z5653 u29 29) u91 91) u93 93),Z386,Z386⟩,Z1774,(R u116 Z2867 116),Z4568⟩,⟨⟨(R u45 Z633 45),(R Z6885 u16 16),(R u45 Z633 45),(R u45 Z633 45)⟩,Z2050,Z3500,Z4947⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5150 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1177 87),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u109 Z2316 109),Z3885⟩,⟨⟨(R Z271 u22 22),(R Z5439 u22 22),(R Z271 u22 22),(R Z271 u22 22)⟩,Z1416,(R u49 Z2692 49),(R (R (R Z4327 u22 22) u29 29) u93 93)⟩,⟨⟨(R u65 Z437 65),(R (R Z5712 u29 29) u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1863 u52 52),(R u30 Z3176 30),(R Z4769 u22 22)⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z7009,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,Z2066,Z3606,(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5209 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u87 Z1228 87),(R u109 Z2356 109),(R Z4052 u78 78)⟩,⟨⟨Z318,(R (R (R Z5462 u22 22) u29 29) u93 93),Z318,Z318⟩,Z1579,Z2768,(R Z4484 u91 91)⟩,⟨⟨Z500,(R (R (R Z5737 u29 29) u93 93) u127 127),Z500,Z500⟩,Z1950,Z3325,(R (R Z4848 u91 91) u127 127)⟩,⟨⟨(R Z829 u78 78),(R (R Z7186 u16 16) u122 122),(R Z829 u78 78),(R Z829 u78 78)⟩,Z2088,Z3674,Z5034⟩⟩,⟨⟨⟨Z174,(R (R Z5259 u29 29) u93 93),Z174,Z174⟩,Z1245,(R (R (R Z2482 u108 108) u111 111) u128 128),(R (R (R Z4145 u29 29) u78 78) u93 93)⟩,⟨⟨(R u87 Z345 87),(R Z5495 u22 22),(R u87 Z345 87),(R u87 Z345 87)⟩,(R (R (R Z1677 u92 92) u94 94) u128 128),Z2789,(R (R Z4535 u29 29) u93 93)⟩,⟨⟨Z565,Z5953,Z565,Z565⟩,Z1994,Z3433,(R Z4912 u78 78)⟩,⟨⟨Z934,(R (R (R Z7352 u16 16) u64 64) u128 128),Z934,Z934⟩,Z2175,Z3733,(R Z5080 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5132 u78 78) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R (R Z7596 u64 64) u92 92) u128 128),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,(R u43 Z2251 43),Z3842⟩,⟨⟨(R u1 Z205 1),(R (R Z5368 u29 29) u93 93),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u30 Z1326 30),(R u113 Z2558 113),Z4232⟩,⟨⟨Z394,(R (R (R Z5657 u29 29) u91 91) u93 93),Z394,Z394⟩,Z1780,(R u49 Z2902 49),Z4694⟩,⟨⟨(R u30 Z679 30),(R Z6920 u16 16),(R u30 Z679 30),(R u30 Z679 30)⟩,Z2054,Z3545,(R (R (R Z4955 u22 22) u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5156 u78 78) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1185 87),(R (R Z7816 u64 64) u128 128),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u109 Z2327 109),(R Z3990 u22 22)⟩,⟨⟨Z286,(R (R Z5446 u22 22) u91 91),Z286,Z286⟩,Z1424,(R u113 Z2712 113),(R Z4354 u22 22)⟩,⟨⟨Z463,(R (R Z5719 u29 29) u93 93),Z463,Z463⟩,(R u116 Z1882 116),(R (R (R Z3207 u94 94) u122 122) u128 128),Z4793⟩,⟨⟨Z810,(R (R Z7021 u64 64) u128 128),Z810,Z810⟩,Z2076,Z3616,(R (R Z5002 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5214 u22 22),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u87 Z1232 87),(R u109 Z2361 109),(R (R Z4079 u29 29) u93 93)⟩,⟨⟨(R Z326 u23 23),(R Z5475 u22 22),(R Z326 u23 23),(R Z326 u23 23)⟩,(R (R Z1594 u23 23) u29 29),Z2773,(R (R Z4515 u29 29) u93 93)⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5742 u29 29) u93 93) u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1962,Z3372,(R (R Z4854 u29 29) u93 93)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7237 u64 64) u128 128),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2092,Z3683,(R Z5053 u127 127)⟩⟩,⟨⟨⟨Z178,(R (R Z5263 u29 29) u93 93),Z178,Z178⟩,(R Z1276 u29 29),(R u49 Z2490 49),(R Z4152 u78 78)⟩,⟨⟨Z354,(R (R Z5598 u29 29) u93 93),Z354,Z354⟩,(R u113 (R u65 Z1714 65) 113),Z2804,(R (R Z4539 u29 29) u93 93)⟩,⟨⟨(R Z590 u16 16),Z6724,(R Z590 u16 16),(R Z590 u16 16)⟩,Z2012,Z3451,Z4921⟩,⟨⟨(R (R Z986 u91 91) u115 115),(R Z7377 u16 16),(R (R Z986 u91 91) u115 115),(R (R Z986 u91 91) u115 115)⟩,(R (R (R Z2202 u105 105) u108 108) u122 122),Z3758,(R (R Z5087 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5140 u29 29) u78 78) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1128,(R (R Z7666 u64 64) u128 128),Z1128,Z1128⟩,(R u45 Z2306 45),Z3868⟩,⟨⟨(R u65 Z226 65),Z5373,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1358 u94 94) u122 122),(R u124 (R u116 Z2668 116) 124),Z4248⟩,⟨⟨Z400,(R (R (R (R Z5662 u29 29) u91 91) u93 93) u127 127),Z400,Z400⟩,(R u43 Z1793 43),(R Z2968 u60 60),(R (R Z4740 u29 29) u93 93)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2058,Z3557,(R Z4961 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5176 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1198 87),(R (R Z7831 u64 64) u128 128),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u45 Z2332 45),(R (R Z4007 u29 29) u93 93)⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5453 u22 22) u91 91) u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,(R u30 Z1531 30),Z2731,(R (R Z4426 u29 29) u93 93)⟩,⟨⟨Z474,(R (R Z5727 u29 29) u93 93),Z474,Z474⟩,(R u45 Z1905 45),(R (R Z3232 u59 59) u64 64),(R Z4804 u22 22)⟩,⟨⟨Z820,(R (R Z7081 u64 64) u128 128),Z820,Z820⟩,Z2080,Z3620,(R (R Z5006 u29 29) u93 93)⟩⟩,⟨⟨⟨Z158,(R Z5220 u22 22),Z158,Z158⟩,(R u87 Z1236 87),(R u45 (R u43 Z2394 43) 45),Z4092⟩,⟨⟨(R u87 Z332 87),(R Z5481 u22 22),(R u87 Z332 87),(R u87 Z332 87)⟩,(R u30 Z1626 30),Z2777,(R (R Z4524 u29 29) u93 93)⟩,⟨⟨(R u43 Z516 43),(R (R Z5748 u29 29) u93 93),(R u43 Z516 43),(R u43 Z516 43)⟩,Z1967,Z3384,Z4859⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7291 u64 64) u128 128),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2097,Z3708,(R (R (R Z5062 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨Z182,Z5268,Z182,Z182⟩,(R (R (R Z1306 u91 91) u93 93) u121 121),(R u113 Z2507 113),(R Z4168 u78 78)⟩,⟨⟨Z372,(R (R Z5602 u29 29) u93 93),Z372,Z372⟩,Z1743,(R (R Z2834 u115 115) u127 127),(R (R Z4547 u29 29) u93 93)⟩,⟨⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R Z6767 u16 16),(R (R (R Z614 u75 75) u92 92) u108 108),(R (R (R Z614 u75 75) u92 92) u108 108)⟩,Z2021,Z3462,(R (R Z4926 u29 29) u93 93)⟩,⟨⟨Z994,(R (R Z7410 u64 64) u128 128),Z994,Z994⟩,(R u43 Z2212 43),Z3762,(R (R Z5093 u22 22) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5144 u29 29) u78 78) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1142 u94 94),(R Z7689 u92 92),(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u45 Z2310 45),Z3881⟩,⟨⟨Z249,(R (R (R Z5432 u22 22) u29 29) u93 93),Z249,Z249⟩,(R Z1383 u59 59),(R u124 (R u116 Z2674 116) 124),(R (R Z4323 u22 22) u91 91)⟩,⟨⟨Z404,(R (R Z5708 u29 29) u93 93),Z404,Z404⟩,Z1841,(R u45 Z3119 45),(R (R Z4753 u22 22) u78 78)⟩,⟨⟨Z758,(R Z6994 u92 92),Z758,Z758⟩,Z2062,Z3581,(R (R Z4980 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5196 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1219,(R (R Z7850 u64 64) u128 128),Z1219,Z1219⟩,(R u45 Z2336 45),Z4020⟩,⟨⟨Z302,(R (R (R Z5457 u22 22) u29 29) u93 93),Z302,Z302⟩,(R u30 (R (R Z1541 u22 22) u29 29) 30),Z2748,(R (R (R Z4470 u29 29) u91 91) u93 93)⟩,⟨⟨Z488,(R (R Z5732 u29 29) u93 93),Z488,Z488⟩,(R u109 Z1925 109),Z3317,(R Z4811 u22 22)⟩,⟨⟨(R Z824 u78 78),Z7152,(R Z824 u78 78),(R Z824 u78 78)⟩,Z2084,Z3656,(R (R (R Z5011 u29 29) u93 93) u127 127)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5247 u29 29) u91 91) u93 93),Z162,Z162⟩,Z1241,(R Z2457 u16 16),(R (R Z4130 u22 22) u78 78)⟩,⟨⟨(R u87 Z336 87),(R Z5488 u22 22),(R u87 Z336 87),(R u87 Z336 87)⟩,(R (R Z1672 u92 92) u94 94),Z2783,(R (R Z4531 u29 29) u93 93)⟩,⟨⟨(R u43 Z525 43),Z5803,(R u43 Z525 43),(R u43 Z525 43)⟩,Z1990,Z3395,(R (R Z4906 u22 22) u78 78)⟩,⟨⟨Z926,(R Z7335 u16 16),Z926,Z926⟩,Z2101,Z3716,(R Z5067 u78 78)⟩⟩,⟨⟨⟨Z187,(R (R (R Z5316 u22 22) u29 29) u93 93),Z187,Z187⟩,(R u30 Z1312 30),(R (R (R u113 Z2521 113) u115 115) u121 121),(R Z4194 u22 22)⟩,⟨⟨Z380,(R (R (R Z5607 u29 29) u93 93) u127 127),Z380,Z380⟩,Z1768,(R (R Z2861 u52 52) u64 64),(R (R (R Z4551 u29 29) u93 93) u127 127)⟩,⟨⟨Z618,(R (R Z6828 u64 64) u128 128),Z618,Z618⟩,(R Z2046 u111 111),Z3467,(R (R Z4941 u29 29) u93 93)⟩,⟨⟨Z1003,(R Z7447 u92 92),Z1003,Z1003⟩,(R u43 Z2221 43),Z3767,(R (R Z5098 u22 22) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5126 u78 78) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1031 116),(R (R Z7563 u64 64) u128 128),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u43 Z2246 43),Z3829⟩,⟨⟨Z193,(R (R Z5363 u29 29) u93 93),Z193,Z193⟩,(R u30 Z1320 30),(R u116 (R u113 Z2552 113) 116),(R (R Z4212 u29 29) u93 93)⟩,⟨⟨Z388,(R (R (R Z5654 u29 29) u91 91) u93 93),Z388,Z388⟩,Z1775,(R u116 Z2878 116),Z4600⟩,⟨⟨(R u109 Z657 109),(R (R Z6900 u64 64) u128 128),(R u109 Z657 109),(R u109 Z657 109)⟩,Z2051,Z3505,Z4950⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5151 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1181 87),(R Z7748 u92 92),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u109 Z2317 109),Z3886⟩,⟨⟨(R Z273 u22 22),(R (R Z5442 u22 22) u127 127),(R Z273 u22 22),(R Z273 u22 22)⟩,Z1418,(R u49 Z2693 49),(R (R (R Z4328 u22 22) u29 29) u93 93)⟩,⟨⟨(R u65 Z440 65),(R (R Z5713 u29 29) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u116 Z1875 116),(R Z3179 u64 64),(R (R Z4773 u29 29) u93 93)⟩,⟨⟨(R (R Z776 u75 75) u111 111),Z7010,(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,Z2067,Z3611,(R (R (R Z4991 u29 29) u91 91) u93 93)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5210 u22 22) u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u87 Z1229 87),(R u109 Z2357 109),(R Z4064 u22 22)⟩,⟨⟨(R Z321 u23 23),(R (R (R (R Z5463 u22 22) u29 29) u93 93) u127 127),(R Z321 u23 23),(R Z321 u23 23)⟩,Z1582,Z2769,(R Z4492 u91 91)⟩,⟨⟨Z501,(R (R Z5738 u29 29) u93 93),Z501,Z501⟩,Z1955,Z3339,(R (R Z4849 u29 29) u93 93)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2089,Z3675,Z5040⟩⟩,⟨⟨⟨Z175,(R (R Z5260 u29 29) u93 93),Z175,Z175⟩,Z1247,(R (R Z2483 u108 108) u111 111),(R (R (R Z4146 u29 29) u78 78) u93 93)⟩,⟨⟨(R u87 Z346 87),(R (R Z5498 u22 22) u127 127),(R u87 Z346 87),(R u87 Z346 87)⟩,(R u49 (R u1 Z1688 1) 49),Z2792,(R (R Z4536 u29 29) u93 93)⟩,⟨⟨(R Z586 u16 16),(R (R Z6097 u64 64) u128 128),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1995,Z3434,(R Z4913 u78 78)⟩,⟨⟨(R Z957 u23 23),(R (R Z7354 u16 16) u92 92),(R Z957 u23 23),(R Z957 u23 23)⟩,Z2176,Z3735,(R Z5081 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5136 u78 78) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1071 87),(R (R Z7650 u92 92) u122 122),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u45 Z2299 45),Z3854⟩,⟨⟨(R u1 Z206 1),(R (R Z5369 u29 29) u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1354 u92 92) u94 94),(R u49 Z2588 49),Z4245⟩,⟨⟨Z396,(R (R (R Z5658 u29 29) u91 91) u93 93),Z396,Z396⟩,Z1781,Z2952,Z4696⟩,⟨⟨(R u30 Z688 30),(R (R Z6922 u16 16) u92 92),(R u30 Z688 30),(R u30 Z688 30)⟩,Z2055,Z3547,(R Z4958 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5157 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1188 87),Z7819,(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R Z4004 u91 91)⟩,⟨⟨Z289,(R (R Z5447 u22 22) u91 91),Z289,Z289⟩,Z1425,(R u113 Z2713 113),(R (R Z4366 u22 22) u127 127)⟩,⟨⟨Z466,(R (R Z5723 u29 29) u93 93),Z466,Z466⟩,(R (R Z1885 u99 99) u108 108),(R (R Z3208 u94 94) u128 128),(R Z4800 u22 22)⟩,⟨⟨Z811,(R (R Z7033 u64 64) u128 128),Z811,Z811⟩,Z2077,Z3617,(R (R Z5003 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5215 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u87 Z1233 87),(R u109 Z2363 109),(R (R Z4080 u29 29) u93 93)⟩,⟨⟨Z328,(R Z5477 u22 22),Z328,Z328⟩,(R u87 Z1606 87),Z2774,(R (R Z4516 u29 29) u93 93)⟩,⟨⟨(R Z508 u78 78),(R (R Z5743 u29 29) u93 93),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1964,Z3375,(R (R Z4855 u29 29) u93 93)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7247 u64 64) u128 128),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2093,Z3684,(R Z5056 u127 127)⟩⟩,⟨⟨⟨Z179,(R (R Z5264 u29 29) u93 93),Z179,Z179⟩,(R Z1279 u29 29),(R u49 Z2491 49),(R Z4156 u78 78)⟩,⟨⟨Z356,(R (R Z5599 u29 29) u93 93),Z356,Z356⟩,(R u113 (R u65 Z1723 65) 113),Z2816,(R (R Z4540 u29 29) u93 93)⟩,⟨⟨(R Z591 u16 16),(R (R Z6730 u64 64) u128 128),(R Z591 u16 16),(R Z591 u16 16)⟩,Z2017,Z3452,(R Z4922 u22 22)⟩,⟨⟨Z989,(R (R (R Z7382 u16 16) u64 64) u128 128),Z989,Z989⟩,(R (R Z2203 u105 105) u108 108),Z3759,(R (R Z5089 u22 22) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5141 u29 29) u78 78) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1133,(R (R Z7672 u64 64) u128 128),Z1133,Z1133⟩,(R u45 Z2307 45),Z3874⟩,⟨⟨(R u65 Z231 65),Z5384,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R Z1359 u92 92) u94 94) u122 122),(R u124 (R u116 Z2669 116) 124),(R (R Z4272 u29 29) u93 93)⟩,⟨⟨Z401,(R Z5678 u91 91),Z401,Z401⟩,(R u43 Z1801 43),Z3105,Z4741⟩,⟨⟨(R Z747 u16 16),(R (R Z6970 u64 64) u128 128),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2059,Z3572,(R Z4962 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5185 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1199 87),(R (R Z7839 u64 64) u128 128),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u45 Z2333 45),(R (R Z4008 u29 29) u93 93)⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5454 u22 22) u29 29) u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,(R u30 Z1532 30),Z2734,(R (R Z4427 u29 29) u93 93)⟩,⟨⟨Z475,(R (R Z5728 u29 29) u93 93),Z475,Z475⟩,Z1913,(R (R Z3234 u59 59) u64 64),(R Z4805 u22 22)⟩,⟨⟨Z821,(R (R Z7117 u64 64) u128 128),Z821,Z821⟩,Z2081,Z3652,(R (R Z5007 u29 29) u93 93)⟩⟩,⟨⟨⟨Z159,(R (R Z5221 u22 22) u127 127),Z159,Z159⟩,(R u87 Z1237 87),(R u45 (R u43 Z2395 43) 45),Z4100⟩,⟨⟨Z333,(R Z5484 u22 22),Z333,Z333⟩,(R u30 Z1627 30),Z2778,(R (R Z4528 u29 29) u93 93)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5749 u29 29) u93 93) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1969,Z3392,Z4870⟩,⟨⟨(R Z904 u22 22),(R Z7296 u16 16),(R Z904 u22 22),(R Z904 u22 22)⟩,Z2098,Z3710,(R Z5064 u78 78)⟩⟩,⟨⟨⟨Z184,Z5269,Z184,Z184⟩,Z1307,(R u113 Z2509 113),(R Z4172 u78 78)⟩,⟨⟨(R Z377 u16 16),(R (R Z5603 u29 29) u93 93),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1745,Z2840,(R (R Z4548 u29 29) u93 93)⟩,⟨⟨(R (R (R Z615 u75 75) u92 92) u108 108),(R (R (R Z6778 u16 16) u64 64) u128 128),(R (R (R Z615 u75 75) u92 92) u108 108),(R (R (R Z615 u75 75) u92 92) u108 108)⟩,Z2022,Z3463,Z4933⟩,⟨⟨Z995,(R (R Z7422 u64 64) u128 128),Z995,Z995⟩,(R u43 Z2214 43),Z3763,(R (R Z5094 u22 22) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5146 u29 29) u78 78) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1143 u94 94),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u45 Z2311 45),Z3882⟩,⟨⟨Z258,(R Z5434 u22 22),Z258,Z258⟩,(R Z1384 u59 59),(R u116 (R Z2677 u115 115) 116),(R (R Z4324 u22 22) u91 91)⟩,⟨⟨Z405,(R (R Z5709 u29 29) u93 93),Z405,Z405⟩,(R Z1858 u52 52),(R u109 Z3139 109),(R (R (R Z4757 u29 29) u78 78) u93 93)⟩,⟨⟨(R (R Z772 u75 75) u111 111),(R Z6995 u92 92),(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,Z2063,Z3599,Z4983⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5197 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1220,(R u45 Z2337 45),Z4036⟩,⟨⟨Z304,(R (R (R Z5458 u22 22) u29 29) u93 93),Z304,Z304⟩,(R u30 (R (R Z1544 u22 22) u29 29) 30),(R Z2757 u22 22),(R (R (R Z4471 u29 29) u91 91) u93 93)⟩,⟨⟨Z489,(R (R Z5733 u29 29) u93 93),Z489,Z489⟩,(R u109 Z1930 109),Z3319,(R (R Z4812 u22 22) u127 127)⟩,⟨⟨(R Z825 u78 78),(R (R Z7162 u64 64) u128 128),(R Z825 u78 78),(R Z825 u78 78)⟩,Z2085,Z3661,Z5012⟩⟩,⟨⟨⟨Z164,(R Z5248 u91 91),Z164,Z164⟩,Z1242,(R (R Z2458 u16 16) u64 64),(R (R Z4132 u22 22) u78 78)⟩,⟨⟨(R u87 Z340 87),(R Z5490 u22 22),(R u87 Z340 87),(R u87 Z340 87)⟩,(R (R (R Z1673 u92 92) u94 94) u128 128),Z2784,(R (R Z4532 u29 29) u93 93)⟩,⟨⟨(R u43 Z528 43),(R Z5816 u127 127),(R u43 Z528 43),(R u43 Z528 43)⟩,Z1991,Z3399,(R Z4908 u78 78)⟩,⟨⟨Z927,(R (R (R Z7342 u16 16) u64 64) u128 128),Z927,Z927⟩,(R u45 (R u43 Z2103 43) 45),Z3719,(R (R Z5076 u78 78) u91 91)⟩⟩,⟨⟨⟨Z188,(R (R Z5341 u29 29) u93 93),Z188,Z188⟩,(R u30 Z1313 30),(R u49 Z2528 49),(R Z4196 u22 22)⟩,⟨⟨Z381,Z5620,Z381,Z381⟩,Z1770,(R Z2864 u64 64),(R (R (R Z4552 u29 29) u93 93) u127 127)⟩,⟨⟨(R u45 Z622 45),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u45 Z622 45),(R u45 Z622 45)⟩,(R (R Z2047 u99 99) u111 111),Z3488,Z4942⟩,⟨⟨Z1006,(R (R (R Z7452 u64 64) u92 92) u128 128),Z1006,Z1006⟩,(R u43 Z2223 43),Z3769,(R (R (R Z5101 u22 22) u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5127 u29 29) u78 78) u91 91) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1036 u92 92),(R (R Z7565 u64 64) u128 128),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u43 Z2247 43),Z3830⟩,⟨⟨(R u1 Z195 1),(R (R Z5366 u29 29) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u30 Z1324 30),(R u113 Z2554 113),Z4220⟩,⟨⟨Z390,(R (R (R Z5655 u29 29) u91 91) u93 93),Z390,Z390⟩,Z1778,(R u116 Z2879 116),Z4628⟩,⟨⟨(R u109 Z659 109),Z6910,(R u109 Z659 109),(R u109 Z659 109)⟩,Z2052,Z3517,(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5152 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1183 87),(R Z7750 u92 92),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u109 Z2325 109),Z3976⟩,⟨⟨Z276,(R (R (R (R Z5443 u22 22) u29 29) u91 91) u93 93),Z276,Z276⟩,Z1419,(R u49 Z2694 49),(R Z4342 u22 22)⟩,⟨⟨Z459,(R (R Z5715 u29 29) u93 93),Z459,Z459⟩,Z1876,(R (R Z3205 u122 122) u128 128),(R (R Z4788 u29 29) u93 93)⟩,⟨⟨Z808,(R (R Z7015 u64 64) u128 128),Z808,Z808⟩,Z2068,Z3614,(R Z5000 u91 91)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5211 u22 22) u29 29) u93 93),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u87 Z1230 87),(R u109 Z2358 109),(R (R Z4077 u29 29) u93 93)⟩,⟨⟨(R Z323 u23 23),(R Z5473 u22 22),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1591,Z2770,(R (R Z4513 u29 29) u93 93)⟩,⟨⟨Z505,(R (R Z5739 u29 29) u93 93),Z505,Z505⟩,Z1956,Z3351,(R (R Z4852 u29 29) u93 93)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7196,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2090,Z3680,(R Z5050 u127 127)⟩⟩,⟨⟨⟨Z176,(R (R Z5261 u29 29) u93 93),Z176,Z176⟩,Z1253,(R (R (R Z2484 u108 108) u111 111) u128 128),(R (R (R Z4147 u29 29) u78 78) u93 93)⟩,⟨⟨Z348,(R (R (R Z5587 u29 29) u91 91) u93 93),Z348,Z348⟩,(R u49 (R u1 Z1694 1) 49),Z2795,(R (R Z4537 u29 29) u93 93)⟩,⟨⟨(R Z587 u16 16),(R Z6715 u16 16),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1996,Z3436,(R Z4914 u78 78)⟩,⟨⟨(R Z959 u23 23),(R (R (R Z7360 u16 16) u92 92) u122 122),(R Z959 u23 23),(R Z959 u23 23)⟩,Z2177,Z3737,(R Z5082 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5138 u29 29) u78 78) u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1072 87),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u45 Z2300 45),Z3861⟩,⟨⟨(R u65 Z221 65),(R (R Z5371 u29 29) u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R Z1355 u92 92) u94 94) u122 122),(R u49 Z2591 49),Z4246⟩,⟨⟨Z397,(R (R (R Z5659 u29 29) u91 91) u93 93),Z397,Z397⟩,Z1782,Z2963,Z4704⟩,⟨⟨(R Z693 u16 16),(R Z6925 u16 16),(R Z693 u16 16),(R Z693 u16 16)⟩,Z2056,Z3553,(R Z4959 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5159 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1194 87),Z7820,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u45 Z2330 45),(R (R Z4005 u29 29) u93 93)⟩,⟨⟨(R Z294 u78 78),(R (R Z5448 u22 22) u91 91),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1430,(R u113 Z2714 113),(R (R Z4368 u22 22) u127 127)⟩,⟨⟨Z471,(R (R (R Z5724 u29 29) u93 93) u127 127),Z471,Z471⟩,Z1890,(R (R Z3209 u94 94) u122 122),(R (R Z4801 u22 22) u91 91)⟩,⟨⟨Z812,(R (R Z7035 u64 64) u128 128),Z812,Z812⟩,Z2078,Z3618,(R (R Z5004 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),(R Z5216 u22 22),(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,(R u87 Z1234 87),(R u45 (R u43 Z2383 43) 45),Z4084⟩,⟨⟨(R u87 Z329 87),(R Z5479 u22 22),(R u87 Z329 87),(R u87 Z329 87)⟩,(R (R (R Z1621 u91 91) u93 93) u127 127),Z2775,(R (R Z4520 u29 29) u93 93)⟩,⟨⟨(R Z510 u78 78),(R (R Z5745 u29 29) u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1965,Z3378,(R (R Z4857 u29 29) u93 93)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7251 u92 92),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2094,Z3688,(R (R Z5058 u22 22) u78 78)⟩⟩,⟨⟨⟨Z180,(R (R Z5266 u29 29) u93 93),Z180,Z180⟩,(R (R Z1301 u91 91) u93 93),(R u49 Z2495 49),(R Z4160 u78 78)⟩,⟨⟨Z359,(R (R Z5600 u29 29) u93 93),Z359,Z359⟩,Z1731,(R u87 Z2817 87),(R (R Z4545 u29 29) u93 93)⟩,⟨⟨Z602,(R Z6732 u16 16),Z602,Z602⟩,Z2018,Z3454,Z4924⟩,⟨⟨Z990,(R (R (R Z7394 u16 16) u64 64) u128 128),Z990,Z990⟩,(R (R (R Z2204 u105 105) u108 108) u122 122),Z3760,(R (R (R Z5090 u22 22) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5142 u29 29) u78 78) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,(R (R Z7677 u64 64) u128 128),Z1134,Z1134⟩,(R u45 Z2308 45),Z3875⟩,⟨⟨(R u65 Z239 65),Z5410,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1361,(R u124 (R u116 Z2671 116) 124),(R (R Z4321 u22 22) u91 91)⟩,⟨⟨Z402,(R Z5685 u91 91),Z402,Z402⟩,(R u43 Z1802 43),(R u45 Z3108 45),Z4745⟩,⟨⟨(R Z748 u16 16),(R (R Z6981 u64 64) u128 128),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2060,Z3575,(R (R Z4965 u22 22) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5189 u78 78) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1201,(R (R Z7841 u64 64) u128 128),Z1201,Z1201⟩,(R u45 Z2334 45),Z4012⟩,⟨⟨(R Z299 u78 78),(R (R (R Z5455 u22 22) u29 29) u93 93),(R Z299 u78 78),(R Z299 u78 78)⟩,(R u30 Z1535 30),Z2737,(R (R Z4428 u29 29) u93 93)⟩,⟨⟨Z477,(R (R Z5730 u29 29) u93 93),Z477,Z477⟩,(R u109 Z1918 109),(R (R Z3236 u59 59) u64 64),(R Z4806 u22 22)⟩,⟨⟨Z822,(R (R Z7135 u92 92) u122 122),Z822,Z822⟩,Z2082,Z3653,(R (R Z5008 u29 29) u93 93)⟩⟩,⟨⟨⟨Z160,(R Z5235 u91 91),Z160,Z160⟩,Z1238,Z2435,Z4108⟩,⟨⟨(R u87 Z334 87),(R Z5486 u22 22),(R u87 Z334 87),(R u87 Z334 87)⟩,(R u30 Z1636 30),Z2780,(R (R Z4529 u29 29) u93 93)⟩,⟨⟨(R u43 Z521 43),(R (R (R Z5752 u29 29) u93 93) u127 127),(R u43 Z521 43),(R u43 Z521 43)⟩,Z1981,Z3393,Z4894⟩,⟨⟨(R Z905 u22 22),(R (R Z7305 u16 16) u122 122),(R Z905 u22 22),(R Z905 u22 22)⟩,Z2099,Z3712,(R Z5065 u78 78)⟩⟩,⟨⟨⟨Z185,Z5299,Z185,Z185⟩,(R u30 Z1308 30),(R u113 Z2510 113),(R Z4176 u78 78)⟩,⟨⟨(R Z378 u16 16),(R (R Z5604 u29 29) u93 93),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1746,Z2844,(R (R (R Z4549 u29 29) u93 93) u127 127)⟩,⟨⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R (R Z6792 u64 64) u128 128),(R (R (R Z616 u75 75) u92 92) u108 108),(R (R (R Z616 u75 75) u92 92) u108 108)⟩,(R (R Z2043 u99 99) u111 111),Z3464,Z4935⟩,⟨⟨Z1000,(R (R Z7433 u64 64) u128 128),Z1000,Z1000⟩,(R u43 Z2216 43),Z3764,(R (R Z5095 u22 22) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z5147 u29 29) u78 78) u93 93) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1145 u94 94),(R (R (R Z7732 u64 64) u122 122) u128 128),(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u45 Z2312 45),Z3883⟩,⟨⟨Z262,(R Z5435 u22 22),Z262,Z262⟩,(R Z1385 u59 59),(R u49 Z2682 49),(R (R (R Z4325 u22 22) u29 29) u93 93)⟩,⟨⟨(R u1 Z423 1),(R (R Z5710 u29 29) u93 93),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1859,Z3158,(R Z4759 u78 78)⟩,⟨⟨(R (R Z773 u75 75) u111 111),(R Z6997 u92 92),(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,Z2064,Z3601,Z4984⟩⟩,⟨⟨⟨Z87,Z5202,Z87,Z87⟩,Z1221,(R u45 Z2338 45),Z4044⟩,⟨⟨Z305,(R (R (R Z5459 u22 22) u29 29) u93 93),Z305,Z305⟩,Z1572,Z2762,(R (R (R Z4472 u29 29) u91 91) u93 93)⟩,⟨⟨Z495,(R (R Z5734 u29 29) u93 93),Z495,Z495⟩,(R u109 Z1931 109),Z3321,(R (R Z4827 u29 29) u93 93)⟩,⟨⟨(R Z826 u78 78),(R (R Z7178 u16 16) u92 92),(R Z826 u78 78),(R Z826 u78 78)⟩,Z2086,Z3671,Z5023⟩⟩,⟨⟨⟨Z172,(R Z5252 u91 91),Z172,Z172⟩,Z1243,(R (R Z2459 u16 16) u64 64),(R (R Z4142 u78 78) u91 91)⟩,⟨⟨(R u87 Z342 87),(R (R Z5493 u22 22) u127 127),(R u87 Z342 87),(R u87 Z342 87)⟩,(R (R (R Z1674 u92 92) u94 94) u128 128),Z2786,(R (R Z4533 u29 29) u93 93)⟩,⟨⟨(R u43 Z531 43),(R Z5837 u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1992,Z3403,(R (R (R Z4910 u29 29) u78 78) u93 93)⟩,⟨⟨Z932,(R (R Z7343 u16 16) u92 92),Z932,Z932⟩,(R u45 (R u43 Z2115 43) 45),Z3722,(R (R (R Z5077 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨Z189,(R (R (R Z5352 u29 29) u91 91) u93 93),Z189,Z189⟩,(R u30 Z1314 30),(R u49 Z2530 49),(R (R Z4209 u29 29) u93 93)⟩,⟨⟨Z384,Z5627,Z384,Z384⟩,Z1771,(R (R Z2865 u52 52) u64 64),Z4556⟩,⟨⟨(R u45 Z625 45),(R (R Z6873 u64 64) u128 128),(R u45 Z625 45),(R u45 Z625 45)⟩,(R (R Z2048 u99 99) u111 111),Z3491,Z4944⟩,⟨⟨Z1021,(R (R (R Z7488 u64 64) u122 122) u128 128),Z1021,Z1021⟩,(R (R u43 Z2225 43) u59 59),Z3773,(R (R Z5115 u78 78) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18739 ok18739)
