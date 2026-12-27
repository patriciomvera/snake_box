import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s38806 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 1153049059096592422) (lf 57349)) (node (lf 12819194023) (lf 112163273244748) (lf 12819194023) (lf 12819194023)) (node (lf 14832771277) (lf 9371873836529263165504) (lf 14832771277) (lf 14832771277)) (node (lf 132506789404873) (lf 7674647250169005228040) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13422895236) (lf 3424597) (lf 8781713125362212110384) (lf 13422895236)) (node (lf 105015777091763) (lf 112163071557696) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745107) (lf 950373879711924232) (lf 1745107) (lf 1745107)) (node (lf 140203907735787) (lf 1153052356020912142) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 3473789) (lf 1153051259730493502) (lf 1237015)) (node (lf 140200686117047) (lf 9297978755151535980574) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827037) (lf 950362886877184042) (lf 1827037) (lf 1827037)) (node (lf 2007157) (lf 1071953479075741744) (lf 2007157) (lf 2007157))) (node (node (lf 11611185285) (lf 109964249595944) (lf 11611185285) (lf 11611185285)) (node (lf 6912860231) (lf 1135020364117164072) (lf 6912860231) (lf 6912860231)) (node (lf 1876163) (lf 140751447679056) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902529118) (lf 7674611236765148987428) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1204363) (lf 3326251) (lf 8707709972986590625834) (lf 1204363)) (node (lf 1450033) (lf 1144052856904466556) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 8265060189303468556360) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906726091) (lf 7674701293364533772296) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758734475) (lf 3473761) (lf 8707709980683172020280) (lf 13758734475)) (node (lf 9076653869361651925158) (lf 113263388508236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729159) (lf 122606687879206) (lf 729159) (lf 729159)) (node (lf 9372026984762366017742) (lf 1153035863748902932) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302683) (lf 1409091) (lf 9003074085033454960744) (lf 1302683)) (node (lf 1441187619047702584) (lf 8855355976573503766558) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321749) (lf 950362887279837232) (lf 6510321749) (lf 6510321749)) (node (lf 2023543) (lf 1062950677867495480) (lf 2023543) (lf 2023543))) (node (node (lf 22542605918217) (lf 107214598930486) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 927841590339813430) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258181) (lf 6936615357632695353352) (lf 7047258181) (lf 7047258181)) (node (lf 9445881521099197104318) (lf 7674692301558441803812) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1220741) (lf 3277117) (lf 6789203556619568693296) (lf 1220741)) (node (lf 1089971177395601554) (lf 12885426216) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750412361) (lf 8265096221399022469198) (lf 53331750412361) (lf 53331750412361)) (node (lf 13429788193594314408012) (lf 738678309348737038) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13892706439) (lf 3309933) (lf 8560145037491505184828) (lf 13892706439)) (node (lf 4094058539) (lf 138552693194836) (lf 4094058539) (lf 4094058539)) (node (lf 1777815) (lf 950352990869733412) (lf 1777815) (lf 1777815)) (node (lf 132507192107241) (lf 765703206855852070) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302559) (lf 15033172003) (lf 1302559) (lf 1302559)) (node (lf 141300197630113) (lf 11543707688) (lf 141300197630113) (lf 141300197630113)) (node (lf 1826911) (lf 1004407182454145074) (lf 1826911) (lf 1826911)) (node (lf 113643491687329514818043960) (lf 1098982773421408318) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 57727649128457) (lf 1080971125167358006) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311039013001) (lf 139649520484472) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 140748226887688) (lf 16443547813) (lf 16443547813)) (node (lf 9482770506746634698944) (lf 1153051257985663012) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13355786375) (lf 3424585) (lf 7231979457584931782704) (lf 13355786375)) (node (lf 16443023509) (lf 15033794656) (lf 16443023509) (lf 16443023509)) (node (lf 114912858317001) (lf 122606285029384) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007368016167116) (lf 6936768483318561112078) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10134659219) (lf 3277173) (lf 9003056046445689634876) (lf 10134659219)) (node (lf 16980091053) (lf 954849988058611742) (lf 16980091053) (lf 16980091053)) (node (lf 8120967257) (lf 950356289538883622) (lf 8120967257) (lf 8120967257)) (node (lf 141303419314385) (lf 846770199171924010) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 123708011454623) (lf 819744752982736926) (lf 123708011454623) (lf 123708011454623)) (node (lf 46734412128261) (lf 1144019866924613672) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345441441) (lf 1098994320172548156) (lf 141302345441441) (lf 141302345441441)) (node (lf 14020088513050675347516) (lf 140753327358060) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12685025453) (lf 1144021520621748288) (lf 12685025453) (lf 12685025453)) (node (lf 13893197963) (lf 1144014369366933558) (lf 13893197963) (lf 13893197963)) (node (lf 16040911015) (lf 7010510420318724866056) (lf 16040911015) (lf 16040911015)) (node (lf 3293455) (lf 7674674288259443916838) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 6789194546121779052586) (lf 155659)) (node (lf 16040583339) (lf 1080980471888609364) (lf 16040583339) (lf 16040583339)) (node (lf 15906611405) (lf 9371900858127027437632) (lf 15906611405) (lf 15906611405)) (node (lf 1080992019110461640) (lf 7231952413996934955016) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2885902347) (lf 3424599) (lf 1153055656837546032) (lf 2885902347)) (node (lf 105015777091751) (lf 131954281152576) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 1062972116733624328) (lf 1744981) (lf 1744981)) (node (lf 132507192058063) (lf 140748226986004) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671546515) (lf 3383707) (lf 8707800059272789360708) (lf 10671546515)) (node (lf 12819292319) (lf 7600923336363444011038) (lf 12819292319) (lf 12819292319)) (node (lf 1810587) (lf 950367284923760682) (lf 1810587) (lf 1810587)) (node (lf 13724936103172250681444) (lf 846774597218435122) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10846928731713944436742) (lf 116559171977256) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13490512007) (lf 116556286296104) (lf 13490512007) (lf 13490512007)) (node (lf 1892547) (lf 1062977069569114216) (lf 1892547) (lf 1892547)) (node (lf 115457101795695841518534718) (lf 6936768495413189017636) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 8707718980185845383210) (lf 7158066364012550996100)) (node (lf 7583834161) (lf 105563719991326) (lf 7583834161) (lf 7583834161)) (node (lf 113813078204559) (lf 8265069198701746569292) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943787) (lf 8560172030501967134728) (lf 16040943787) (lf 16040943787))) (node (node (lf 112161729888388) (lf 3162467) (lf 8707718987882426777656) (lf 112161729888388)) (node (lf 9076653868811560468630) (lf 13691191372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974931) (lf 122607358967856) (lf 974931) (lf 974931)) (node (lf 62129856946225) (lf 765702107344224292) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671579275) (lf 12885426211) (lf 1153052362329145452) (lf 10671579275)) (node (lf 106115691389105) (lf 954849990474891294) (lf 106115691389105) (lf 106115691389105)) (node (lf 8389369941) (lf 936845485086998576) (lf 8389369941) (lf 8389369941)) (node (lf 8121147447) (lf 882808891795603516) (lf 8121147447) (lf 8121147447))) (node (node (lf 57727649128487) (lf 123158389948512) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147973) (lf 954873083708735560) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 738678308946083848) (lf 7315693605) (lf 7315693605)) (node (lf 141304359002337) (lf 7674701308757696561188) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 7010591507102250238000) (lf 13221666949)) (node (lf 16443187379) (lf 14227767336) (lf 16443187379) (lf 16443187379)) (node (lf 6510223439) (lf 9298167932724164952142) (lf 6510223439) (lf 6510223439)) (node (lf 132507057873101) (lf 828750301896310798) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5435940873) (lf 3285391) (lf 7674728343549600366652) (lf 5435940873)) (node (lf 11585104751533025017882) (lf 138553498501216) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 1827015) (lf 950362886474530852) (lf 1827015) (lf 1827015)) (node (lf 141303419363561) (lf 846768000148668454) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10551960982613777367054) (lf 16107462768) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9445602264933595480224) (lf 1008906378532012072) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 778271) (lf 1044957721445335096) (lf 778271) (lf 778271)) (node (lf 8523849851) (lf 1062957274937262148) (lf 8523849851) (lf 8523849851))) (node (node (lf 11611234443) (lf 900825483422752832) (lf 11611234443) (lf 11611234443)) (node (lf 7969930299079227113608) (lf 9371810780636921724982) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986815079) (lf 6789140484234552836104) (lf 7986815079) (lf 7986815079)) (node (lf 3187075) (lf 7010528451209908797478) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3342667) (lf 8781505959779352690736) (lf 11208417415)) (node (lf 1098981675118133396) (lf 17047060606) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 132505178595529) (lf 1004396184519131144) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298226494919463764140) (lf 1153022669206519822) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 1153051259596275772) (lf 7748434236364146507923)) (node (lf 4362592311) (lf 1134993975837786142) (lf 4362592311) (lf 4362592311)) (node (lf 15101272265) (lf 950362886608748582) (lf 15101272265) (lf 15101272265)) (node (lf 9445818464107210014896) (lf 1062942981286101034) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 319523) (lf 900827138461597726) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 109959216431144) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005191840) (lf 140752455172156) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304224768245) (lf 6272640672762163413028) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 15906349229) (lf 1008916280780783688) (lf 15906349229) (lf 15906349229)) (node (lf 59928551710789) (lf 7822320312737077985344) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908841) (lf 8781397851398063046664) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 8560136018197622521894) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 7674647268860702900266) (lf 1138821)) (node (lf 16040386703) (lf 123158389522528) (lf 16040386703) (lf 16040386703)) (node (lf 61028331806735) (lf 9371954901322555981888) (lf 61028331806735) (lf 61028331806735)) (node (lf 1925227) (lf 8781478916191355863048) (lf 1925227) (lf 1925227))) (node (node (lf 1400971) (lf 3440987) (lf 8560145031993947045938) (lf 1400971)) (node (lf 135802102669479) (lf 112163608428616) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 140752454746120) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194319) (lf 7674638249566820237332) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282159239) (lf 3506559) (lf 8707908152260916215888) (lf 12282159239)) (node (lf 1144019871287656606) (lf 9298023791147809767454) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1728715) (lf 1062965521945559082) (lf 1728715) (lf 1728715)) (node (lf 139104664576213) (lf 1062947379332612146) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10847144912192639614982) (lf 131954482479144) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259987013) (lf 123153356161064) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 140753059340392) (lf 1925283) (lf 1925283)) (node (lf 141304358953199) (lf 1153018272636338212) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 8707800044979138199594) (lf 4630585349)) (node (lf 16174817457) (lf 116558836432926) (lf 16174817457) (lf 16174817457)) (node (lf 8781650092566125297806) (lf 8855446073854818779212) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941613) (lf 8781587002582412951560) (lf 1941613) (lf 1941613))) (node (node (lf 5301723143) (lf 3211625) (lf 8781587028970692018232) (lf 5301723143)) (node (lf 66524279136297) (lf 123159127523406) (lf 66524279136297) (lf 66524279136297)) (node (lf 974919) (lf 103364831109180) (lf 974919) (lf 974919)) (node (lf 62129722695761) (lf 846766900637040676) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1319061) (lf 13423108168) (lf 1319061) (lf 1319061)) (node (lf 141300197744801) (lf 9298167906335885885470) (lf 141300197744801) (lf 141300197744801)) (node (lf 16980386013) (lf 1062965522348212272) (lf 16980386013) (lf 16980386013)) (node (lf 17114783975) (lf 1071960076145508412) (lf 17114783975) (lf 17114783975))) (node (node (lf 31339370061861) (lf 138551552737404) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595147913) (lf 1135020367338766414) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 801728703729385480) (lf 15906709733) (lf 15906709733)) (node (lf 141304358772929) (lf 8560226089090658467876) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 8781478938181588418608) (lf 2617319431)) (node (lf 12685090981) (lf 16912449576) (lf 12685090981) (lf 12685090981)) (node (lf 5436448841) (lf 1135023662652391508) (lf 5436448841) (lf 5436448841)) (node (lf 139104396091621) (lf 936836692953399310) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1225023082331226120) (lf 3408241) (lf 1153029269363392572) (lf 1225023082331226120)) (node (lf 8389140541) (lf 139654083887216) (lf 8389140541) (lf 8389140541)) (node (lf 1630359) (lf 950373881590972452) (lf 1630359) (lf 1630359)) (node (lf 141303419363505) (lf 1044926383753330726) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 105014031999119) (lf 16912769148) (lf 105014031999119) (lf 105014031999119)) (node (lf 1614019) (lf 900825483422728232) (lf 1614019) (lf 1614019)) (node (lf 1826975) (lf 140752455139384) (lf 1826975) (lf 1826975)) (node (lf 16980599027) (lf 1071971071261786192) (lf 16980599027) (lf 16980599027))) (node (node (lf 11879686315) (lf 954868685058244672) (lf 11879686315) (lf 11879686315)) (node (lf 8560262142083443753096) (lf 9298086854736732602422) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 8560027915313891016712) (lf 7449927719) (lf 7449927719)) (node (lf 3260675) (lf 6936768496512700645414) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2751537159) (lf 3490125) (lf 8560226095687728234544) (lf 2751537159)) (node (lf 34638441930791) (lf 113261912113206) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353741) (lf 828737103797354504) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574823) (lf 7674701296663068655630) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1243039678052057092) (lf 3506553) (lf 8707800055974254477374) (lf 1243039678052057092)) (node (lf 69823350956087) (lf 927836091842150430) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007709) (lf 1044957720237375526) (lf 1007709) (lf 1007709)) (node (lf 9445818463007429755056) (lf 801737501433020464) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1368227) (lf 1080971123556745246) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 1080976068271767592) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 1062965523287736382) (lf 876645) (lf 876645)) (node (lf 141304224653501) (lf 6936723459416915230756) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11879669903) (lf 1135017068199903304) (lf 11879669903) (lf 11879669903)) (node (lf 12249052440094493458500) (lf 8855355995265201438784) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 66528037642281) (lf 8560054936911655288840) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227925) (lf 8560145025396877279270) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 8707691958588081111082) (lf 1138823)) (node (lf 1071953479747289230) (lf 1135039060579942512) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100948774286038799349235726) (lf 1135012667536113728) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960491) (lf 7674692286165279014920) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624270987) (lf 3318163) (lf 1153035865762168882) (lf 13624270987)) (node (lf 100617327796375) (lf 131954818023496) (lf 100617327796375) (lf 100617327796375)) (node (lf 8117540287063797563540) (lf 950352989795991572) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203773452495) (lf 8707709960891962720276) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080595979) (lf 1335336) (lf 1153051260938453072) (lf 2080595979)) (node (lf 35738356228145) (lf 8855337962174994251806) (lf 35738356228145) (lf 35738356228145)) (node (lf 1663131) (lf 1099000916034355242) (lf 1663131) (lf 1663131)) (node (lf 16980549861) (lf 846777895753318456) (lf 16980549861) (lf 16980549861))) (node (node (lf 127005875298439) (lf 138551552344104) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333745221) (lf 1135039055815114792) (lf 57730333745221) (lf 57730333745221)) (node (lf 8929278100447367282850) (lf 140753461993582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204578824383) (lf 7010591500505180471332) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1122437) (lf 3359035) (lf 1153049059365027882) (lf 1122437)) (node (lf 11289920813158002606098) (lf 138549069316126) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 44535523156041) (lf 9298239989218691383372) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722662989) (lf 8781695088973470040072) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 113810124955787) (lf 3178861) (lf 1153051259327840312) (lf 113810124955787)) (node (lf 12886417590) (lf 139651802185806) (lf 12886417590) (lf 12886417590)) (node (lf 1777875) (lf 127558315409512) (lf 1777875) (lf 1777875)) (node (lf 111225344864161882050265136) (lf 1044925284241702948) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1548437) (lf 13825761358) (lf 1548437) (lf 1548437)) (node (lf 141300197728417) (lf 1144001175227400222) (lf 141300197728417) (lf 141300197728417)) (node (lf 1810645) (lf 1099000916437008432) (lf 1810645) (lf 1810645)) (node (lf 66528306077753) (lf 936853186835775550) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57728185999397) (lf 918841538581725238) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906181) (lf 1144037462198173792) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 936836692550746120) (lf 16443613413) (lf 16443613413)) (node (lf 141303419248833) (lf 8707908128071660404772) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 8560136023695180660784) (lf 4765048839)) (node (lf 16443187365) (lf 13423181896) (lf 16443187365) (lf 16443187365)) (node (lf 62128917192777) (lf 1135030259722158176) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057627309) (lf 1098966279539032078) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1204243) (lf 3506545) (lf 9002947960054632546364) (lf 1204243)) (node (lf 12953559213) (lf 819741997224230942) (lf 12953559213) (lf 12953559213)) (node (lf 6510288981) (lf 1099000915631702052) (lf 6510288981) (lf 6510288981)) (node (lf 132507057856689) (lf 140748629737510) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8191210140627843072142) (lf 17046683715) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 1008911876090232872) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 1004417078730031164) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1144052860663513322) (lf 1071984265401319528) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 12684992683) (lf 107215269593152) (lf 12684992683) (lf 12684992683)) (node (lf 5167996939) (lf 9298167919530025418806) (lf 5167996939) (lf 5167996939)) (node (lf 16577798375) (lf 6494001586253917896712) (lf 16577798375) (lf 16577798375)) (node (lf 3326211) (lf 1153018272770555942) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9195012228) (lf 3457359) (lf 1153035865627951152) (lf 9195012228)) (node (lf 34638307581975) (lf 12214796342) (lf 34638307581975) (lf 34638307581975)) (node (lf 1080987069898670284) (lf 950362884595482632) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13503521126143666995278) (lf 1153035863346249742) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1220741) (lf 3375485) (lf 8781695118660283990078) (lf 1220741)) (node (lf 8523341855) (lf 1135001674701570078) (lf 8523341855) (lf 8523341855)) (node (lf 1007691) (lf 950356289807319082) (lf 1007691) (lf 1007691)) (node (lf 16443662515) (lf 882802294725836848) (lf 16443662515) (lf 16443662515))) (node (node (lf 1315073083908046852) (lf 1144021518340046878) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8412670170696942895236) (lf 954876376337989672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 140752455188542) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9335178535360133824700) (lf 8781397866791225835556) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 16040468647) (lf 1008918477656555596) (lf 16040468647) (lf 16040468647)) (node (lf 14027432139) (lf 8265069192104676802624) (lf 14027432139) (lf 14027432139)) (node (lf 108807456308923179341512744) (lf 7674638242969750470664) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359007) (lf 8781587019075087368230) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 1153051258119880742) (lf 90117)) (node (lf 11476983951) (lf 1135019269370642508) (lf 11476983951) (lf 11476983951)) (node (lf 15906513101) (lf 8855392024062220468288) (lf 15906513101) (lf 15906513101)) (node (lf 132506789388489) (lf 8560090965708674318344) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1138699) (lf 3473749) (lf 9003074054247129382960) (lf 1138699)) (node (lf 101717107957927) (lf 113262583201856) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728707) (lf 936823495659749384) (lf 1728707) (lf 1728707)) (node (lf 132507192090831) (lf 1153055654555844622) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080563219) (lf 3506557) (lf 1153052359242137662) (lf 2080563219)) (node (lf 12953575583) (lf 9371765731446508404766) (lf 12953575583) (lf 12953575583)) (node (lf 1810643) (lf 1004406082405629994) (lf 1810643) (lf 1810643)) (node (lf 68727597867123) (lf 1098975076840013872) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15369347237) (lf 112161125400616) (lf 15369347237) (lf 15369347237)) (node (lf 5302181895) (lf 1144027563506122792) (lf 5302181895) (lf 5302181895)) (node (lf 1876131) (lf 140751650029648) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902398014) (lf 8560054952304818077732) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335435) (lf 3178801) (lf 1153024870108856362) (lf 1335435)) (node (lf 4362477609) (lf 10603528222) (lf 4362477609) (lf 4362477609)) (node (lf 131405666967755) (lf 8855355999663247949896) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906726059) (lf 8560145008904202862600) (lf 15906726059) (lf 15906726059))) (node (node (lf 1417349) (lf 3490145) (lf 1153024871048380472) (lf 1417349)) (node (lf 9076653869361651925142) (lf 116561923440716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974937) (lf 116009886548010) (lf 974937) (lf 974937)) (node (lf 1974385) (lf 1153049057888632852) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 1597612) (lf 1153051262549065832) (lf 1269907)) (node (lf 1441187619047702576) (lf 918821193455861790) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321741) (lf 1004406082808283184) (lf 6510321741) (lf 6510321741)) (node (lf 8121147507) (lf 1098979474886524984) (lf 8121147507) (lf 8121147507))) (node (node (lf 57727112241189) (lf 109964250415176) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 1080963977670688822) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258149) (lf 7674485120582419595272) (lf 7047258149) (lf 7047258149)) (node (lf 9445881518900173848766) (lf 8560136017098110894116) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1351813) (lf 3350935) (lf 6936777509209513541680) (lf 1351813)) (node (lf 12685090995) (lf 13422362664) (lf 12685090995) (lf 12685090995)) (node (lf 62127843434569) (lf 954876378753957966) (lf 62127843434569) (lf 62127843434569)) (node (lf 13429788191944845590604) (lf 765699907113009166) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13892837519) (lf 3342701) (lf 8707718990081450033212) (lf 13892837519)) (node (lf 4093992987) (lf 139652204838996) (lf 4093992987) (lf 4093992987)) (node (lf 1728711) (lf 950356289404665892) (lf 1728711) (lf 1728711)) (node (lf 141303419363565) (lf 792724804620124198) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10551960965571011592206) (lf 15033720928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7121298999747529801888) (lf 138550008840232) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 794719) (lf 1062965522482430002) (lf 794719) (lf 794719)) (node (lf 13872496543862660726840) (lf 140750240350270) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 57728185999369) (lf 107214598504502) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 1144052855360962684) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 6125057697579801018376) (lf 15369543845) (lf 15369543845)) (node (lf 1157564758318907584) (lf 1153052357497307172) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 10134610055) (lf 3457353) (lf 7674701315354766327856) (lf 10134610055)) (node (lf 846777896962130068) (lf 16107536496) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 123709085573325) (lf 1004392885984198664) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298240007368016167084) (lf 7674638246268285353998) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013707411) (lf 3309941) (lf 1153049060572987452) (lf 12013707411)) (node (lf 2072765) (lf 1008893184392364062) (lf 2072765) (lf 2072765)) (node (lf 8120901705) (lf 1004399485067329574) (lf 8120901705) (lf 8120901705)) (node (lf 141303419314353) (lf 855777398426681386) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 15101075617) (lf 878301993499017246) (lf 15101075617) (lf 15101075617)) (node (lf 97926681079912863791333380) (lf 918844280247222312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345375905) (lf 140750105501756) (lf 141302345375905) (lf 141302345375905)) (node (lf 14020088513050675216444) (lf 1099009161700474990) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15906250925) (lf 918844288233209928) (lf 15906250925) (lf 15906250925)) (node (lf 8634004080183119200394) (lf 9372080996614564446262) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781927) (lf 7674593206973476683784) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 8560118003799113007142) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 548875) (lf 3260709) (lf 6936768498711723900970) (lf 548875)) (node (lf 16040419471) (lf 116561319755860) (lf 16040419471) (lf 16040419471)) (node (lf 8707854109071898132676) (lf 8855446067257749012544) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108541542600) (lf 7674674271766769500168) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5033517067) (lf 3539287) (lf 8560136024794692288562) (lf 5033517067)) (node (lf 105015777091735) (lf 12885884992) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327672045589) (lf 1099000913752653832) (lf 64327672045589) (lf 64327672045589)) (node (lf 16175194343) (lf 7674584206371291693076) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282159251) (lf 3408255) (lf 1153035866970128452) (lf 12282159251)) (node (lf 17114325175) (lf 8265006123018195828766) (lf 17114325175) (lf 17114325175)) (node (lf 1827019) (lf 950373881993625642) (lf 1827019) (lf 1827019)) (node (lf 13724918087124272316500) (lf 855781796473192498) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10847144912192706764834) (lf 116561319460904) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15503843527) (lf 1135023662652096552) (lf 15503843527) (lf 15503843527)) (node (lf 1892515) (lf 1062977070374420584) (lf 1892515) (lf 1892515)) (node (lf 141304358985975) (lf 7010555471708161441828) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1089541) (lf 3359031) (lf 1153025969620500522) (lf 1089541)) (node (lf 1369155863667154984) (lf 109961766567966) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 131405532717199) (lf 8855365009061525962828) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 1153029265873731592) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3195235) (lf 1153025970560024632) (lf 1171471)) (node (lf 1515577) (lf 138552156323916) (lf 1515577) (lf 1515577)) (node (lf 679959) (lf 116010423418930) (lf 679959) (lf 679959)) (node (lf 62129856913489) (lf 792723705108496420) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1319067) (lf 12886237248) (lf 1153055660864077932) (lf 1319067)) (node (lf 106115691389089) (lf 9371900839435329765406) (lf 106115691389089) (lf 106115691389089)) (node (lf 8389369933) (lf 950373882396278832) (lf 8389369933) (lf 8389369933)) (node (lf 8523800631) (lf 936852087324147772) (lf 8523800631) (lf 8523800631))) (node (node (lf 31338833174537) (lf 131952939393136) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 1144024268058640456) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564549) (lf 747685508200841224) (lf 7852564549) (lf 7852564549)) (node (lf 141304359002305) (lf 8560145024297365651492) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13221798021) (lf 3506497) (lf 7674674293757002055728) (lf 13221798021)) (node (lf 12685041829) (lf 15033172008) (lf 12685041829) (lf 12685041829)) (node (lf 7583965263) (lf 1135020364117508174) (lf 7583965263) (lf 7583965263)) (node (lf 132507057873069) (lf 846764700405825550) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5436219407) (lf 3309935) (lf 8560172059089269456956) (lf 5436219407)) (node (lf 11585104751533024952346) (lf 139653010145376) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 2023647) (lf 1004406082002976804) (lf 2023647) (lf 2023647)) (node (lf 132507192074449) (lf 855775199403425830) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 86441664369572064459407374) (lf 16107724912) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9445602263833815416992) (lf 1080963973643681832) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1843423) (lf 1062972119954849848) (lf 1843423) (lf 1843423)) (node (lf 1024123) (lf 140750643003460) (lf 1024123) (lf 1024123))) (node (node (lf 15772000427) (lf 900827140743299136) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 9298059833138968330294) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274567) (lf 6936714436824497684488) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 8560054953404329705510) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 1153025970023153712) (lf 13356032135)) (node (lf 1098981675520786580) (lf 105565330604086) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 132506252353743) (lf 950356287525617672) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298240007367613317292) (lf 7674692289463813898254) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1220629) (lf 3424633) (lf 1153052359107919932) (lf 1220629)) (node (lf 4362592287) (lf 1144001175226744862) (lf 4362592287) (lf 4362592287)) (node (lf 123159866671304) (lf 1004406082137194534) (lf 123159866671304) (lf 123159866671304)) (node (lf 8892402629997261095088) (lf 1071950180540858410) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 352291) (lf 918841536971112478) (lf 352291) (lf 352291)) (node (lf 125907840344261) (lf 927853678659469352) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005126304) (lf 950373883335802942) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304224768237) (lf 6494001601647080685604) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8707709976289488486564) (lf 1080973874818842696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162629) (lf 9298059838636526469184) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642343) (lf 1153012773199069192) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522833) (lf 8707709970787567370278) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 8560090984400371990570) (lf 1204357)) (node (lf 16040583311) (lf 1135030264486920288) (lf 16040583311) (lf 16040583311)) (node (lf 61028197556295) (lf 1080969471739166784) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449976939) (lf 9002839845076273135624) (lf 7449976939) (lf 7449976939))) (node (node (lf 1663115) (lf 3473755) (lf 8707718984583891894322) (lf 1663115)) (node (lf 105015642841255) (lf 113263120072776) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 122606285078542) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773485263) (lf 1153018271562596372) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 819742003734659206) (lf 3539327) (lf 8781695128555888640080) (lf 819742003734659206)) (node (lf 1581121) (lf 9371810767442782191646) (lf 1581121) (lf 1581121)) (node (lf 2056403) (lf 1062972119015325738) (lf 2056403) (lf 2056403)) (node (lf 16980549875) (lf 1071954578587369522) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282290311) (lf 10939727912) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874311) (lf 1135030259721961512) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990851) (lf 140753059438696) (lf 1990851) (lf 1990851)) (node (lf 141304358953151) (lf 6936777502612443775012) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2483200005) (lf 3211577) (lf 8781587021274110623786) (lf 2483200005)) (node (lf 132504104607917) (lf 123155906297886) (lf 132504104607917) (lf 132504104607917)) (node (lf 8781650092566125265038) (lf 1008918474770874444) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930667) (lf 9002947931467330224136) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301854223) (lf 3228009) (lf 1153035866164822072) (lf 5301854223)) (node (lf 66524816023593) (lf 131955220676686) (lf 66524816023593) (lf 66524816023593)) (node (lf 581655) (lf 116011094507580) (lf 581655) (lf 581655)) (node (lf 62129722695729) (lf 855774099891798052) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12684894357) (lf 13423370312) (lf 12684894357) (lf 12684894357)) (node (lf 106115557171361) (lf 1080950780041494558) (lf 106115557171361) (lf 106115557171361)) (node (lf 1843421) (lf 1062972119417978928) (lf 1843421) (lf 1843421)) (node (lf 17114783927) (lf 1098981673909780540) (lf 17114783927) (lf 17114783927))) (node (node (lf 26940786647049) (lf 139651064365182) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013061) (lf 1080980470345105492) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443580645) (lf 828750301493657608) (lf 16443580645) (lf 16443580645)) (node (lf 141304224686305) (lf 8707800041680603316260) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 1153022671488221232) (lf 2617368583)) (node (lf 12685090965) (lf 17046683688) (lf 12685090965) (lf 12685090965)) (node (lf 62128917192781) (lf 1080987063925211232) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823917) (lf 1044923084010487822) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 149538950479886) (lf 3441009) (lf 8560226102284798001212) (lf 149538950479886)) (node (lf 173731159212093) (lf 16912449656) (lf 173731159212093) (lf 173731159212093)) (node (lf 2023575) (lf 1004417077119418404) (lf 2023575) (lf 2023575)) (node (lf 132507191877809) (lf 1062940782262845478) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8191075032088930599054) (lf 16913031292) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630403) (lf 918839882200645672) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 950367286131720252) (lf 1843297) (lf 1843297)) (node (lf 16980599019) (lf 1098992669026058320) (lf 16980599019) (lf 16980599019))) (node (node (lf 130304007577771) (lf 954870336271843392) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 9298113876334496874550) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 8781388844198808289288) (lf 7986798631) (lf 7986798631)) (node (lf 3285391) (lf 7010555472807673069606) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4899020805) (lf 3359055) (lf 8707800048277673082928) (lf 4899020805)) (node (lf 31339772698647) (lf 116560447045686) (lf 31339772698647) (lf 31339772698647)) (node (lf 132506252353737) (lf 950360685572194312) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574799) (lf 1153025967741452302) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 151738241949700) (lf 3539321) (lf 8781587032269226901566) (lf 151738241949700)) (node (lf 69823350956063) (lf 954857689606422558) (lf 69823350956063) (lf 69823350956063)) (node (lf 761883) (lf 1062972118746890278) (lf 761883) (lf 761883)) (node (lf 7852679219) (lf 828759099197292592) (lf 7852679219) (lf 7852679219))) (node (node (lf 1400995) (lf 107212987891742) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 112158239719464) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876647) (lf 1062972120357503038) (lf 876647) (lf 876647)) (node (lf 9445872513900345131196) (lf 7010510435711887654948) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 16040468651) (lf 1135017070347386952) (lf 16040468651) (lf 16040468651)) (node (lf 12249124497688531386436) (lf 9298077853035035983936) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129453998121) (lf 1153014972222357512) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277077) (lf 1153025969352065062) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1153022671085568042) (lf 1204359)) (node (lf 1071961176731369614) (lf 1144046259834699888) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100949364644900102929465358) (lf 1144019866925072448) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7181262891) (lf 8560136001704948105224) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 3375457) (lf 8707908135768241799218) (lf 13624500363)) (node (lf 135801968418983) (lf 13422755912) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406036) (lf 950362885400789012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114718439) (lf 1153024868632461332) (lf 17114718439) (lf 17114718439))) (node (node (lf 253979) (lf 1597480) (lf 1153052360450097232) (lf 253979)) (node (lf 35738222010417) (lf 900806794946347038) (lf 35738222010417) (lf 35738222010417)) (node (lf 2056347) (lf 140751649718314) (lf 2056347) (lf 2056347)) (node (lf 16980549845) (lf 855785095008075832) (lf 16980549845) (lf 16980549845))) (node (node (lf 1035927981061849222) (lf 139648916504616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 1144046255204073512) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 140753864745076) (lf 1876069) (lf 1876069)) (node (lf 140204310388927) (lf 7674674287159932289060) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 9003074050948594499626) (lf 10000343173)) (node (lf 12282388627) (lf 139648580960286) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412365) (lf 9372026965513663807564) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930637) (lf 1153049057083326472) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706443) (lf 3195245) (lf 1153052358839484472) (lf 13892706443)) (node (lf 4228358195) (lf 123159530176596) (lf 4228358195) (lf 4228358195)) (node (lf 1827033) (lf 17181179987) (lf 1827033) (lf 1827033)) (node (lf 13577312605488510795824) (lf 1062939682751217700) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1810581) (lf 13826023502) (lf 1810581) (lf 1810581)) (node (lf 106115288670369) (lf 9372080983420424912926) (lf 106115288670369) (lf 106115288670369)) (node (lf 16980353229) (lf 140751649767472) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466164312) (lf 1044939577892864062) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57727112224777) (lf 954870335600754742) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502109321) (lf 1135039059036438640) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 1044923083607834632) (lf 15906676933) (lf 15906676933)) (node (lf 1157564759124345056) (lf 8781695104366632828964) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 8707709976285125509168) (lf 9597689991)) (node (lf 16443187349) (lf 13691617356) (lf 16443187349) (lf 16443187349)) (node (lf 6510223433) (lf 1144037459111116896) (lf 6510223433) (lf 6510223433)) (node (lf 139104127590573) (lf 140748226936846) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675923) (lf 3539313) (lf 1153035866433257532) (lf 1543675923)) (node (lf 139101174472877) (lf 864777994169024542) (lf 139101174472877) (lf 139101174472877)) (node (lf 5973385289) (lf 140752454975524) (lf 5973385289) (lf 5973385289)) (node (lf 141303419347153) (lf 792727003643379754) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 8191210140077751713934) (lf 17047249022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 42336097181701) (lf 1080969471201902632) (lf 42336097181701) (lf 42336097181701)) (node (lf 1585320401457315920) (lf 1044957721713770556) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2072701) (lf 140753058922600) (lf 2072701) (lf 2072701))) (node (node (lf 15906218155) (lf 1135012670153392192) (lf 15906218155) (lf 15906218155)) (node (lf 99740291179273090748661770) (lf 9371954895824997842998) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257863) (lf 6567788562548890320904) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 7674647266661679644710) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109960357789828) (lf 3539279) (lf 8707908134668730171440) (lf 109960357789828)) (node (lf 93696104730989123407855638) (lf 138550679928886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080987069898670280) (lf 1004406080123928584) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13503584177088541573198) (lf 9003056021156922195982) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 14295408773) (lf 3391869) (lf 1153049060707205182) (lf 14295408773)) (node (lf 69823216672799) (lf 1144008873956327454) (lf 69823216672799) (lf 69823216672799)) (node (lf 614427) (lf 1004399485335765034) (lf 614427) (lf 614427)) (node (lf 16577880243) (lf 936845490254381104) (lf 16577880243) (lf 16577880243))) (node (node (lf 1315106069458231330) (lf 100066497314856) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8412670172895966150788) (lf 1008919572671741992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 950373883738456132) (lf 1892581) (lf 1892581)) (node (lf 9445872510601273245884) (lf 1153012775078117412) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12819243151) (lf 1008918479804039244) (lf 12819243151) (lf 12819243151)) (node (lf 15906480331) (lf 8855365002464456196160) (lf 15906480331) (lf 15906480331)) (node (lf 108807751456828358694338600) (lf 8560081958509419560968) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408159) (lf 1153035864956862502) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 1153052357631524902) (lf 90119)) (node (lf 16040419495) (lf 1008919579315667022) (lf 16040419495) (lf 16040419495)) (node (lf 14832738501) (lf 954868682172563520) (lf 14832738501) (lf 14832738501)) (node (lf 1080992019110461640) (lf 6936804508817045258248) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2885804043) (lf 3490133) (lf 1153051258790969392) (lf 2885804043)) (node (lf 101717107957911) (lf 116561118134336) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990867) (lf 1004417075240370184) (lf 1990867) (lf 1990867)) (node (lf 16175194347) (lf 792721505279934484) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080563207) (lf 3539325) (lf 1153055657777070142) (lf 2080563207)) (node (lf 17114341567) (lf 7379562407478526738462) (lf 17114341567) (lf 17114341567)) (node (lf 1810635) (lf 950363986388828202) (lf 1810635) (lf 1810635)) (node (lf 66528306159701) (lf 140749300826160) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1026915284114751620) (lf 112163272884264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893181639) (lf 1008922871206674472) (lf 13893181639) (lf 13893181639)) (node (lf 1925351) (lf 140751447777360) (lf 1925351) (lf 1925351)) (node (lf 14093884496544365527102) (lf 1153014974101405732) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597579) (lf 3211569) (lf 7674701312056231444522) (lf 1597579)) (node (lf 62126769446953) (lf 11544018974) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858300559) (lf 8855365006862502707272) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846282987) (lf 1153025967338799112) (lf 16846282987) (lf 16846282987))) (node (node (lf 1679493) (lf 3514795) (lf 7674701319752812838968) (lf 1679493)) (node (lf 9076626847213796245654) (lf 123158993305676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729111) (lf 122606956314666) (lf 729111) (lf 729111)) (node (lf 62129856946281) (lf 1153051256911921172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269899) (lf 12215148598) (lf 1153052362060709992) (lf 1269899)) (node (lf 1441187619047669808) (lf 9371864810638310735902) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389402717) (lf 1004407182319927344) (lf 8389402717) (lf 8389402717)) (node (lf 8523817079) (lf 140749837697080) (lf 8523817079) (lf 8523817079))) (node (node (lf 31339370061863) (lf 112163273670732) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527527676485861384) (lf 100067101835318) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852630117) (lf 6789068426640514777096) (lf 7852630117) (lf 7852630117)) (node (lf 9408965512754617893054) (lf 8707709969688055742500) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1613957) (lf 3375425) (lf 7674647272159237783600) (lf 1613957)) (node (lf 12416606373) (lf 13690830888) (lf 12416606373) (lf 12416606373)) (node (lf 5436465225) (lf 8855446074954330406990) (lf 5436465225) (lf 5436465225)) (node (lf 13429788193594314358860) (lf 792721504877281294) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 927828394254614662) (lf 3162479) (lf 9002866895261339729980) (lf 927828394254614662)) (node (lf 8254890027) (lf 131956428636256) (lf 8254890027) (lf 8254890027)) (node (lf 2023635) (lf 1004399484933111844) (lf 2023635) (lf 2023635)) (node (lf 132507192107217) (lf 801732003874881574) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10551960982613777399830) (lf 15033172035) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9445602264933595545776) (lf 864791188308672552) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 778319) (lf 1004406083345154104) (lf 778319) (lf 778319)) (node (lf 13872496542763149099064) (lf 936856485370658884) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1400875) (lf 1135014320695902262) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 864791192066850870) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 6272631650169745866760) (lf 1892455) (lf 1892455)) (node (lf 1157563658807279808) (lf 1153055656032239652) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 11208351879) (lf 3490121) (lf 8560145030894435418160) (lf 11208351879)) (node (lf 1098981675520901284) (lf 1409144) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 132505178595533) (lf 1004393985495842824) (lf 132505178595533) (lf 132505178595533)) (node (lf 8855504637150434525356) (lf 8560081961807954444302) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013723795) (lf 3252619) (lf 8781713131959281877052) (lf 12013723795)) (node (lf 16980091053) (lf 1080950779504033822) (lf 16980091053) (lf 16980091053)) (node (lf 15101272277) (lf 1004400584578973734) (lf 15101272277) (lf 15101272277)) (node (lf 132506789224625) (lf 936842191719497770) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 123158188531870) (lf 864780749256523806) (lf 123158188531870) (lf 123158188531870)) (node (lf 97926681115941660810297348) (lf 1008916274136809512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191888) (lf 140751649865788) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 14020088513050138345532) (lf 140753461575790) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12684992677) (lf 954873083104755784) (lf 12684992677) (lf 12684992677)) (node (lf 1679437) (lf 7527172407557188288576) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 8560036922513145774088) (lf 15503777959) (lf 15503777959)) (node (lf 3408145) (lf 7010609516003201613862) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 7674638261661448142890) (lf 77978150488493595035746308)) (node (lf 12819161231) (lf 1135023667417153620) (lf 12819161231) (lf 12819161231)) (node (lf 1695823) (lf 1008911877701107776) (lf 1695823) (lf 1695823)) (node (lf 131957033582792) (lf 8560117987306438590472) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1171595) (lf 3359067) (lf 8707709977384637136946) (lf 1171595)) (node (lf 135802505339063) (lf 138551351017536) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 140746615840776) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735759) (lf 7674611227969055965204) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546503) (lf 3441023) (lf 1153049061109858372) (lf 10671546503)) (node (lf 140200551833759) (lf 8855301933377975222302) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056415) (lf 1044951123436044330) (lf 2056415) (lf 2056415)) (node (lf 13724936101522781798484) (lf 936846589766008882) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10847144904496058220550) (lf 123156241842216) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893165191) (lf 1144030862041055272) (lf 13893165191) (lf 13893165191)) (node (lf 1990891) (lf 1071984268823871592) (lf 1990891) (lf 1990891)) (node (lf 141304358985967) (lf 7674638258362913259556) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1409359877) (lf 3408183) (lf 7674728333653995716650) (lf 1409359877)) (node (lf 12953460909) (lf 112160789856286) (lf 12953460909) (lf 12953460909)) (node (lf 8781650092566125297862) (lf 927853681478058060) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 8560226073697495678984) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080497675) (lf 3309923) (lf 8560226100085774745656) (lf 2080497675)) (node (lf 35737953558569) (lf 139651667968076) (lf 35737953558569) (lf 35737953558569)) (node (lf 778311) (lf 122607493185586) (lf 778311) (lf 778311)) (node (lf 62129856913457) (lf 801730904363253796) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269909) (lf 12885450816) (lf 1153055660998295662) (lf 1269909)) (node (lf 141300197744825) (lf 8855446048566051340318) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305045) (lf 1044951123838697520) (lf 15101305045) (lf 15101305045)) (node (lf 17114783987) (lf 1044938478381236284) (lf 17114783987) (lf 17114783987))) (node (node (lf 57728185999399) (lf 131954482970736) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035271) (lf 1080976072298594380) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 765699906710355976) (lf 7852564517) (lf 7852564517)) (node (lf 141304358904033) (lf 1153025969217847332) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1105927) (lf 3522881) (lf 8560118009296671146032) (lf 1105927)) (node (lf 12013838485) (lf 16107044904) (lf 12013838485) (lf 12013838485)) (node (lf 53331750395977) (lf 9298239993616737894484) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639725) (lf 855771899660582926) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5436219401) (lf 3342703) (lf 8707746011679214305340) (lf 5436219401)) (node (lf 11585104751532353863706) (lf 16107110512) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1826967) (lf 1004407181514620964) (lf 1826967) (lf 1826967)) (node (lf 132507192074417) (lf 882796797167697958) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 105014166282391) (lf 1335416) (lf 105014166282391) (lf 105014166282391)) (node (lf 565315) (lf 1135007169977434152) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 1099000916973879352) (lf 1827023) (lf 1827023)) (node (lf 1040507) (lf 1044949473497514064) (lf 1040507) (lf 1040507))) (node (node (lf 1053936882281627786) (lf 918839888039215168) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262138234951729288) (lf 8265060179407863906358) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 7010501413119470108680) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 1153014974235623462) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7305658333200028598407) (lf 3440973) (lf 7674728336952530599984) (lf 7305658333200028598407)) (node (lf 1499191) (lf 109963377180726) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 1004399483054063624) (lf 123709085556937) (lf 123709085556937)) (node (lf 1957999) (lf 8707709957593427836942) (lf 1957999) (lf 1957999))) (node (node (lf 151734014066692) (lf 3449251) (lf 1153055657642852412) (lf 151734014066692)) (node (lf 8523358271) (lf 819749700785061918) (lf 8523358271) (lf 8523358271)) (node (lf 761939) (lf 1004407181648838694) (lf 761939) (lf 761939)) (node (lf 9445818464107209818288) (lf 1098971778305130538) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 417827) (lf 954870333990141982) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 954875276826345512) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397715736690848) (lf 1044951124778221630) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 139105067245805) (lf 6567788577942053109796) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11879669927) (lf 109962102505544) (lf 11879669927) (lf 11879669927)) (node (lf 59929625468997) (lf 7600977398250670227520) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528037642341) (lf 6789167505832317108232) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178773) (lf 1153024869840420902) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 8707664936990316838954) (lf 1335429)) (node (lf 855780697633505422) (lf 1144037463741677664) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 61028197556239) (lf 9298239982621621616704) (lf 61028197556239) (lf 61028197556239)) (node (lf 7315742795) (lf 1153022668803866632) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403045515) (lf 3490139) (lf 1153025970157371442) (lf 10403045515)) (node (lf 105015642841239) (lf 116561655005256) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704470204565) (lf 950352989393338382) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114718443) (lf 7010609506107596963860) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269787) (lf 10940039198) (lf 1153049061915164752) (lf 1269787)) (node (lf 35738356260921) (lf 7822320294045380313118) (lf 35738356260921) (lf 35738356260921)) (node (lf 1728667) (lf 1071972721200316458) (lf 1728667) (lf 1728667)) (node (lf 16443662549) (lf 1098976176351641650) (lf 16443662549) (lf 16443662549))) (node (node (lf 15503646887) (lf 13087211560) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874309) (lf 1144037459110920232) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 1071986467847127148) (lf 1990819) (lf 1990819)) (node (lf 141304358887615) (lf 7010564478907416199204) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630683653) (lf 3227961) (lf 1153035865225297962) (lf 4630683653)) (node (lf 131954281685164) (lf 131951999451166) (lf 131954281685164) (lf 131954281685164)) (node (lf 8781650092016033906830) (lf 9298167931624653324364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722712141) (lf 1153035862943596552) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9961593097067773902854) (lf 3309929) (lf 1153049060304551992) (lf 9961593097067773902854)) (node (lf 1405158271937331240) (lf 13825409102) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 974871) (lf 122608164274236) (lf 974871) (lf 974871)) (node (lf 62129722499121) (lf 882795697656070180) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1548449) (lf 13691543628) (lf 1548449) (lf 1548449)) (node (lf 141300197728441) (lf 9372026940224896368670) (lf 141300197728441) (lf 141300197728441)) (node (lf 14832804045) (lf 1071972721602969648) (lf 14832804045) (lf 14832804045)) (node (lf 16577781943) (lf 140750106132540) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727649128485) (lf 864791194952532022) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035269) (lf 116559776251988) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 846764700003172360) (lf 15638241477) (lf 15638241477)) (node (lf 141304224686273) (lf 8781587017975575740452) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4764852231) (lf 3227973) (lf 7231970450385677025328) (lf 4764852231)) (node (lf 16443220153) (lf 12215222326) (lf 16443220153) (lf 16443220153)) (node (lf 6510223437) (lf 9298240000213807661152) (lf 6510223437) (lf 6510223437)) (node (lf 139104396091597) (lf 1062937482520002574) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1225023082331226120) (lf 3457393) (lf 8707800054874742849596) (lf 1225023082331226120)) (node (lf 12953559213) (lf 17046683768) (lf 12953559213) (lf 12953559213)) (node (lf 9076798002143725928598) (lf 1044957720103157796) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303419347177) (lf 1071947981517602854) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8191210140627843104918) (lf 17046683683) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663171) (lf 927847081589604392) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 936852082156765244) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114816755) (lf 140751448309840) (lf 17114816755) (lf 17114816755))) (node (node (lf 11611234469) (lf 1008913531800387648) (lf 11611234469) (lf 11611234469)) (node (lf 5302231115) (lf 9371900852629469298742) (lf 5302231115) (lf 5302231115)) (node (lf 6912794663) (lf 1153011673687425032) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 7674638259462424887334) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4899282953) (lf 3408207) (lf 8781587024572645507120) (lf 4899282953)) (node (lf 65424767508519) (lf 123157516910646) (lf 65424767508519) (lf 65424767508519)) (node (lf 1008921229322191048) (lf 828737104602660872) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 69826438324303) (lf 7674728318260832927758) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1220755) (lf 3187075) (lf 1153035866567475262) (lf 1220755)) (node (lf 4228309023) (lf 1080958479173025822) (lf 4228309023) (lf 4228309023)) (node (lf 680011) (lf 1099000915765919782) (lf 680011) (lf 680011)) (node (lf 16577896691) (lf 846773497706807344) (lf 16577896691) (lf 16577896691))) (node (node (lf 1466531) (lf 1134996726899245086) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 1135019264605519912) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942183) (lf 1071972722542493758) (lf 942183) (lf 942183)) (node (lf 9445872513900345000124) (lf 7674593222366639472676) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12819243175) (lf 1144024269602144328) (lf 12819243175) (lf 12819243175)) (node (lf 12249124504285802504266) (lf 9371864829330008408128) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 66527500509225) (lf 6789194527430081380360) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293461) (lf 8560226090190170095654) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 7674692304856976687146) (lf 1335431)) (node (lf 1071961176731336846) (lf 138551552344184) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644900102929432590) (lf 9372081002112122585152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960235) (lf 8707709954294892953608) (lf 16040960235) (lf 16040960235))) (node (node (lf 1417355) (lf 3408225) (lf 1153051258925187122) (lf 1417355)) (node (lf 135802505322663) (lf 138551887888456) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 122606553661476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16040911055) (lf 7674701299961603538964) (lf 16040911055) (lf 16040911055))) (node (node (lf 221203) (lf 1409059) (lf 1153055658985029712) (lf 221203)) (node (lf 11806208975238779568176) (lf 9371846796239801221150) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9224371956932425629850) (lf 1004400585250062384) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16443547861) (lf 936849888300892216) (lf 16443547861) (lf 16443547861))) (node (node (lf 26940786663461) (lf 139651063988264) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 139646433427496) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 720654014831771656) (lf 7315726437) (lf 7315726437)) (node (lf 9445881521099734106334) (lf 8560118002699601379364) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 1153052357899960362) (lf 11074084997)) (node (lf 16308953267) (lf 1409064) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434573) (lf 1144026463994839116) (lf 62127843434573) (lf 62127843434573)) (node (lf 13429788193594314408036) (lf 1153051256106614792) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10671480967) (lf 3244397) (lf 7231979464182001549372) (lf 10671480967)) (node (lf 4228358187) (lf 131955623329876) (lf 4228358187) (lf 4228358187)) (node (lf 1777863) (lf 17181696160) (lf 1777863) (lf 1777863)) (node (lf 13577312605488242360368) (lf 1071946882005975076) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1810621) (lf 14228414548) (lf 1810621) (lf 1810621)) (node (lf 141300197695665) (lf 105564659515432) (lf 141300197695665) (lf 141300197695665)) (node (lf 1810637) (lf 140752455073840) (lf 1810637) (lf 1810637)) (node (lf 13872496543863466164280) (lf 1062953976402378814) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31339370061833) (lf 1008913531129298998) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595131529) (lf 1144046258291196016) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 1062937482117349384) (lf 15906676901) (lf 15906676901)) (node (lf 1157564759124345024) (lf 1153049058962374692) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 10134560903) (lf 3375433) (lf 9002857881465015205936) (lf 10134560903)) (node (lf 12684927125) (lf 13825835086) (lf 12684927125) (lf 12684927125)) (node (lf 7583965257) (lf 1144046255204139120) (lf 7583965257) (lf 7583965257)) (node (lf 130307497500845) (lf 7674584203072756809742) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1812111379) (lf 3178869) (lf 8707908141265799938108) (lf 1812111379)) (node (lf 16980123837) (lf 900806791724859422) (lf 16980123837) (lf 16980123837)) (node (lf 8120901717) (lf 950352991003951142) (lf 8120901717) (lf 8120901717)) (node (lf 141303419347121) (lf 801734202898137130) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12953329823) (lf 89620801191966) (lf 12953329823) (lf 12953329823)) (node (lf 46734143692805) (lf 105561169854504) (lf 46734143692805) (lf 46734143692805)) (node (lf 141302345474257) (lf 1062965523153518652) (lf 141302345474257) (lf 141302345474257)) (node (lf 68727329366077) (lf 1071986464424575084) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11879686309) (lf 1135014321366990912) (lf 11879686309) (lf 11879686309)) (node (lf 13893214411) (lf 9298239977124063477814) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 6789149491433807593480) (lf 15638257831) (lf 15638257831)) (node (lf 3383707) (lf 8560090982201348735014) (lf 3383707) (lf 3383707)))) (node (node (node (lf 109960357789828) (lf 3375445) (lf 8781695110963702595632) (lf 109960357789828)) (node (lf 93696104703966975552176150) (lf 139650191573046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1080987069898653896) (lf 1004407179635572744) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13503584177088541540430) (lf 1153049057485979662) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1745045) (lf 3416479) (lf 8781713133058793504830) (lf 1745045)) (node (lf 12953575607) (lf 7084369466302363254814) (lf 12953575607) (lf 12953575607)) (node (lf 1007643) (lf 950357389318963242) (lf 1007643) (lf 1007643)) (node (lf 16846315699) (lf 1044931881311469616) (lf 16846315699) (lf 16846315699))) (node (node (lf 10773348921001831055364) (lf 107214597963816) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 1080977167783411752) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 140751649931332) (lf 1925349) (lf 1925349)) (node (lf 2089087) (lf 6567806592340562624548) (lf 2089087) (lf 2089087))) (node (node (lf 16040583345) (lf 1080976073842098252) (lf 16040583345) (lf 16040583345)) (node (lf 130306155323589) (lf 927847084408291392) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205487591464) (lf 1153018270757289992) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3440927) (lf 8707908129171172032550) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 6567833617236861780010) (lf 155655)) (node (lf 12819193999) (lf 1008922877850550356) (lf 12819193999) (lf 12819193999)) (node (lf 15906480325) (lf 9298113881832055013440) (lf 15906480325) (lf 15906480325)) (node (lf 131957033582820) (lf 7010591485112017682440) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5033287691) (lf 3359063) (lf 1153052358302613552) (lf 5033287691)) (node (lf 135802102669491) (lf 123158187999296) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728659) (lf 1044957718224109576) (lf 1728659) (lf 1728659)) (node (lf 140203907735783) (lf 846764700808478740) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3691241495) (lf 3359103) (lf 8560226106682844512324) (lf 3691241495)) (node (lf 140200686117023) (lf 7527136360068471586846) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056413) (lf 1004407181917274154) (lf 2056413) (lf 2056413)) (node (lf 68727597867093) (lf 828760198708920370) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1368103) (lf 113260637044776) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 1080980466318344232) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 140752455336016) (lf 1990887) (lf 1990887)) (node (lf 14093884494345342271550) (lf 6789194542823244169252) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1597587) (lf 3162419) (lf 8560145027595900534826) (lf 1597587)) (node (lf 7583703081) (lf 100066161770526) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967695) (lf 8855446071655795523656) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943819) (lf 7674728314962298044424) (lf 16040943819) (lf 16040943819))) (node (node (lf 1679533) (lf 3539297) (lf 8560145035292481929272) (lf 1679533)) (node (lf 9076653869361651826838) (lf 131955086458956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680007) (lf 116010289201200) (lf 680007) (lf 680007)) (node (lf 62129856946257) (lf 747687708834709540) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671579283) (lf 13087719478) (lf 1153055660595642472) (lf 10671579283)) (node (lf 1441187618913452080) (lf 927828392710619166) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6241820749) (lf 950367285326413872) (lf 6241820749) (lf 6241820749)) (node (lf 8121147495) (lf 855787294031331388) (lf 8121147495) (lf 8121147495))) (node (node (lf 26940786663433) (lf 113262785298510) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614661) (lf 1135007173199233078) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693637) (lf 7674512142180183867400) (lf 7315693637) (lf 7315693637)) (node (lf 141304359002353) (lf 1153024869706203172) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 1153019372953288752) (lf 11074183301)) (node (lf 12416606357) (lf 13825065000) (lf 12416606357) (lf 12416606357)) (node (lf 62128917192783) (lf 1008919574282502222) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091627) (lf 801728704132038670) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3288457225) (lf 3211631) (lf 1153025970828460092) (lf 3288457225)) (node (lf 4228276267) (lf 15033368672) (lf 4228276267) (lf 4228276267)) (node (lf 1728663) (lf 1004403882979688484) (lf 1728663) (lf 1728663)) (node (lf 132507192107185) (lf 828753601639153702) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551960982613777399822) (lf 15033983072) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9445602264933595545760) (lf 954863182198259752) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1040479) (lf 1004407182856798264) (lf 1040479) (lf 1040479)) (node (lf 2056315) (lf 1044942876427747396) (lf 2056315) (lf 2056315))) (node (node (lf 1342130965958639626) (lf 900825483422728227) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8560262142083443769540) (lf 9298023804341949300790) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944167) (lf 6493992579054663139336) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 6936741474914936373286) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3293515) (lf 8707718983484380266544) (lf 13355835527)) (node (lf 1098981675520901268) (lf 16912842876) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 123709085573321) (lf 950352988990685192) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007368015970476) (lf 1153018271159943182) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12013756563) (lf 3375481) (lf 9003074060844199149628) (lf 12013756563)) (node (lf 1564735) (lf 86869471985694) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 1004403883113906214) (lf 14564368585) (lf 14564368585)) (node (lf 141303419117745) (lf 1044928582776586282) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 303139) (lf 878307491057238046) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 1080973869248479272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8302034753247350751392) (lf 140750105600060) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14020088509751603462204) (lf 140753864228980) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15906218149) (lf 954873085252239432) (lf 15906218149) (lf 15906218149)) (node (lf 59928820162635) (lf 7600959383852160712768) (lf 59928820162635) (lf 59928820162635)) (node (lf 9076870068535266164902) (lf 8707610875103090622472) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 7674692302657953431590) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 1153018273038991402) (lf 1106053)) (node (lf 16040583335) (lf 1080987068958376032) (lf 16040583335) (lf 16040583335)) (node (lf 44535523139655) (lf 9298167925027583557696) (lf 44535523139655) (lf 44535523139655)) (node (lf 131957033566408) (lf 8707691939896383438856) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1269899) (lf 3391835) (lf 1153024870645727282) (lf 1269899)) (node (lf 101717107859607) (lf 139650862661696) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 140751649439752) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114734831) (lf 6936768486617095995412) (lf 17114734831) (lf 17114734831))) (node (node (lf 12282224791) (lf 3473791) (lf 1153055658179723332) (lf 12282224791)) (node (lf 17114325151) (lf 864777997927317534) (lf 17114325151) (lf 17114325151)) (node (lf 1826971) (lf 1044957720505810986) (lf 1826971) (lf 1826971)) (node (lf 13724936103172250566740) (lf 1044932980823097394) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 88859811120682653817520134) (lf 123158389325864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1080987063388209192) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 1099005867393450088) (lf 1925315) (lf 1925315)) (node (lf 141304358985919) (lf 8560081973902582349860) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 8560226092389193351210) (lf 2483101701)) (node (lf 16174686381) (lf 113260301500446) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 9371873843126332932172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224444023324234301610) (lf 8707800026287440527368) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080497671) (lf 3178857) (lf 8707800052675719594040) (lf 2080497671)) (node (lf 66524816023607) (lf 116562057658446) (lf 66524816023607) (lf 66524816023607)) (node (lf 778263) (lf 122607895838776) (lf 778263) (lf 778263)) (node (lf 62129856716849) (lf 828752502127525924) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1548443) (lf 13087801408) (lf 1548443) (lf 1548443)) (node (lf 141300197744817) (lf 1008893186003435550) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101305037) (lf 1044957720908464176) (lf 15101305037) (lf 15101305037)) (node (lf 16577880247) (lf 1062952876890751036) (lf 16577880247) (lf 16577880247))) (node (node (lf 57727112241161) (lf 13087637624) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 113261241368654) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 792721504474628104) (lf 6778560549) (lf 6778560549)) (node (lf 141304358904001) (lf 7674728330355460833316) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 8707691961886615994416) (lf 1006706695)) (node (lf 16443138213) (lf 983080) (lf 16443138213) (lf 16443138213)) (node (lf 62127843418185) (lf 9372026969911710318676) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307900154029) (lf 882793497424855054) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 149538950201352) (lf 3375473) (lf 9002893916859104002108) (lf 149538950201352)) (node (lf 1548349) (lf 138554572243056) (lf 1548349) (lf 1548349)) (node (lf 2023623) (lf 936838888017231908) (lf 2023623) (lf 2023623)) (node (lf 141303419363537) (lf 936839992696242214) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 105014166282383) (lf 1597560) (lf 105014166282383) (lf 105014166282383)) (node (lf 614467) (lf 1144014369366392872) (lf 614467) (lf 614467)) (node (lf 2089183) (lf 140751649833016) (lf 2089183) (lf 2089183)) (node (lf 17114833147) (lf 1062963872007028816) (lf 17114833147) (lf 17114833147))) (node (node (lf 97318390292645) (lf 918841539252813888) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769480) (lf 9298077847537477845046) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986864231) (lf 7674584199774221926408) (lf 7986864231) (lf 7986864231)) (node (lf 3252619) (lf 6789194543922755797030) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 3457357) (lf 1153029268558086192) (lf 1122313)) (node (lf 31339772796967) (lf 112162400469046) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178579145) (lf 1004400582565707784) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574827) (lf 1153024868229808142) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1243039678052057092) (lf 3473785) (lf 8560226103384309628990) (lf 1243039678052057092)) (node (lf 35738356211743) (lf 918828892587393054) (lf 35738356211743) (lf 35738356211743)) (node (lf 761931) (lf 950373881725190182) (lf 761931) (lf 761931)) (node (lf 9445818464106941382832) (lf 140748898172970) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1351843) (lf 1008913529518686238) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 1008918473160097832) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 1044957721847988286) (lf 843877) (lf 843877)) (node (lf 141304224719085) (lf 6789149506826970382372) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12819243179) (lf 109964249989192) (lf 12819243179) (lf 12819243179)) (node (lf 100344827939109294114947140) (lf 8265060184905422045248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642313) (lf 7674611221371986198536) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195157) (lf 7674701309857208188966) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1153019372550635562) (lf 1597573)) (node (lf 1071961176731369638) (lf 131954482544752) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644900102929465414) (lf 9372026958916594040896) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315742763) (lf 7231970428395444469768) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3539291) (lf 8560226096787239862322) (lf 11476787339)) (node (lf 135802505322675) (lf 123158724870216) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002018649834406084) (lf 1004403881503293454) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16040943823) (lf 7674692292762348781588) (lf 16040943823) (lf 16040943823))) (node (node (lf 2080595987) (lf 13087522846) (lf 8781713142954398154832) (lf 2080595987)) (node (lf 35738356260913) (lf 8265042151815214858270) (lf 35738356260913) (lf 35738356260913)) (node (lf 2056395) (lf 1098994318964588586) (lf 2056395) (lf 2056395)) (node (lf 139104664461525) (lf 140749435043890) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15503515783) (lf 138549404860456) (lf 15503515783) (lf 15503515783)) (node (lf 44535120437257) (lf 131949449314344) (lf 44535120437257) (lf 44535120437257)) (node (lf 1597603) (lf 140753327874156) (lf 1597603) (lf 1597603)) (node (lf 140204578889967) (lf 7674647265562168016932) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 4630814725) (lf 3326265) (lf 8707908131370195288106) (lf 4630814725)) (node (lf 1466419) (lf 10604183582) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 9371954907919625748556) (lf 1712209) (lf 1712209)) (node (lf 68727060930661) (lf 8707908112678497615880) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671480971) (lf 3342697) (lf 8781713129760258621496) (lf 10671480971)) (node (lf 12953526455) (lf 138552290541646) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038938879508502) (lf 122608298491966) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129454063665) (lf 936838893184614436) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1810593) (lf 13691805772) (lf 1810593) (lf 1810593)) (node (lf 141300197728433) (lf 1134993975838441502) (lf 141300197728433) (lf 141300197728433)) (node (lf 16980353237) (lf 1071979318672736304) (lf 16980353237) (lf 16980353237)) (node (lf 1144050111280365750) (lf 882809991307231294) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 31338833158153) (lf 878307492667850806) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455598217) (lf 1144030865128407124) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 855771899257929736) (lf 15638241445) (lf 15638241445)) (node (lf 141304224555201) (lf 1153035864822644772) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2617434119) (lf 3260741) (lf 7674692308155511570480) (lf 2617434119)) (node (lf 12416491669) (lf 12886310976) (lf 12416491669) (lf 12416491669)) (node (lf 7583965261) (lf 9372026976508780085344) (lf 7583965261) (lf 7583965261)) (node (lf 139104396091565) (lf 1071944681774759950) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 149538950479880) (lf 3482023) (lf 8781587031169715273788) (lf 149538950479880)) (node (lf 1581245) (lf 139654889193596) (lf 1581245) (lf 1581245)) (node (lf 1777753) (lf 1062972118612672548) (lf 1777753) (lf 1777753)) (node (lf 132507057856721) (lf 1098969579281874982) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8191210140627843104910) (lf 17046986878) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 954868679756480552) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 950373883201585212) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114816747) (lf 1062977066146562152) (lf 17114816747) (lf 17114816747))) (node (node (lf 130303739125925) (lf 1080971125838446656) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181279307) (lf 1008906380142968886) (lf 7181279307) (lf 7181279307)) (node (lf 16040927463) (lf 6272640657369000624136) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 8560081975002093977638) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152082650513412) (lf 3440975) (lf 9002947953457562779696) (lf 9740205152082650513412)) (node (lf 34638307680295) (lf 131953610063926) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080978823360118984) (lf 1004403881100640264) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 13503584177088541573222) (lf 8560226076996030562318) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14295408787) (lf 3219847) (lf 8707908142365311565886) (lf 14295408787)) (node (lf 8523341879) (lf 94568604172318) (lf 8523341879) (lf 8523341879)) (node (lf 679963) (lf 140752454991910) (lf 679963) (lf 679963)) (node (lf 16846332147) (lf 855780696961564720) (lf 16846332147) (lf 16846332147))) (node (node (lf 1351717) (lf 1135014319085289502) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1144026463994478632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942187) (lf 1099000917376532542) (lf 942187) (lf 942187)) (node (lf 9445872513899808129212) (lf 8560036937906308562980) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11879637135) (lf 954875284275494988) (lf 11879637135) (lf 11879637135)) (node (lf 12249124504285802504260) (lf 7822347334334842257472) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 108807751488355205487820840) (lf 6936768480020026228744) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326229) (lf 8707800042780114944038) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 8560136020396645777450) (lf 1597575)) (node (lf 1071961176328683662) (lf 139651063988344) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100949364644899552838074382) (lf 7600977402648716738632) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846266603) (lf 1153024867827154952) (lf 16846266603) (lf 16846266603))) (node (node (lf 1679499) (lf 3440993) (lf 7010609525898806263864) (lf 1679499)) (node (lf 7010591510958326464662) (lf 139651399532616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729171) (lf 116009618112550) (lf 729171) (lf 729171)) (node (lf 17114718415) (lf 7674728321559367811092) (lf 17114718415) (lf 17114718415))) (node (node (lf 221195) (lf 1409187) (lf 8781713156148537688168) (lf 221195)) (node (lf 11806208975238779568176) (lf 8265060166213724373022) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810525) (lf 1004403883784994864) (lf 1810525) (lf 1810525)) (node (lf 1135041812513980628) (lf 1044936279357980728) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 31338833174565) (lf 100067102187574) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877828) (lf 1144052852273938472) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852597349) (lf 6789041405042750504968) (lf 7852597349) (lf 7852597349)) (node (lf 9445881521099733975230) (lf 1153022670682914852) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221568645) (lf 3244349) (lf 1153055656434892842) (lf 13221568645)) (node (lf 16308920467) (lf 12214255656) (lf 16308920467) (lf 16308920467)) (node (lf 5436465229) (lf 9372081008709192351820) (lf 5436465229) (lf 5436465229)) (node (lf 13429734148749317144652) (lf 1153055654153191432) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 113810124955783) (lf 3260781) (lf 7674701321951836094524) (lf 113810124955783)) (node (lf 4228358171) (lf 14228062292) (lf 4228358171) (lf 4228358171)) (node (lf 2023641) (lf 1004393987374891044) (lf 2023641) (lf 2023641)) (node (lf 13577312604388730732592) (lf 140748495519780) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 990895282853200020) (lf 14228676692) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 141300197695649) (lf 131952938975272) (lf 141300197695649) (lf 141300197695649)) (node (lf 2072797) (lf 1004403883919212594) (lf 2072797) (lf 2072797)) (node (lf 13872496543863466033208) (lf 1071961175657136190) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 57728186064937) (lf 1080963977066709046) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668971721) (lf 138550008840312) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547845) (lf 1098966279136378888) (lf 16443547845) (lf 16443547845)) (node (lf 1157564759124213952) (lf 8781713118765142343716) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11208302727) (lf 3408201) (lf 1153024870511509552) (lf 11208302727)) (node (lf 16443220133) (lf 14228488276) (lf 16443220133) (lf 16443220133)) (node (lf 7584096337) (lf 1144052852273938552) (lf 7584096337) (lf 7584096337)) (node (lf 139104127393965) (lf 1153014972625010702) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3422724115) (lf 3195253) (lf 8781695117560772362300) (lf 3422724115)) (node (lf 1548461) (lf 918821190502776862) (lf 1548461) (lf 1548461)) (node (lf 6510288969) (lf 1004396186532397094) (lf 6510288969) (lf 6510288969)) (node (lf 132507057660081) (lf 828755800662409258) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15100813471) (lf 107213927727134) (lf 15100813471) (lf 15100813471)) (node (lf 55531042086981) (lf 1135012667535654952) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709622460577) (lf 1062972120223285308) (lf 123709622460577) (lf 123709622460577)) (node (lf 14020088513050675347548) (lf 1099008062188847212) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 130304007577765) (lf 1144019869408149568) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772278987) (lf 9372026953419035902006) (lf 15772278987) (lf 15772278987)) (node (lf 16577847527) (lf 6936723444023752441864) (lf 16577847527) (lf 16577847527)) (node (lf 3293449) (lf 1153019372282200102) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13422895238) (lf 3391829) (lf 1153049059767681072) (lf 13422895238)) (node (lf 93696104730989123407757334) (lf 109964048269376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 696403) (lf 936823494854443016) (lf 696403) (lf 696403)) (node (lf 13503584176538450182222) (lf 1153051256509267982) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14295408773) (lf 3441021) (lf 9003074061943710777406) (lf 14295408773)) (node (lf 106115691372703) (lf 819742001653530654) (lf 106115691372703) (lf 106115691372703)) (node (lf 104576584825608356753915930) (lf 950360687853895722) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9224480056519836713138) (lf 1062946279820984368) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1315106069256880132) (lf 105564055535656) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5302198343) (lf 113257751363624) (lf 5302198343) (lf 5302198343)) (node (lf 1990885) (lf 1071972723750453328) (lf 1990885) (lf 1990885)) (node (lf 69826975227967) (lf 6936741473815424745508) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 16040468623) (lf 112161125761100) (lf 16040468623) (lf 16040468623)) (node (lf 14027432133) (lf 9298086860234290741312) (lf 14027432133) (lf 14027432133)) (node (lf 108807751488355205353373736) (lf 6789203534629336137736) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473695) (lf 8781695105466144456742) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p38806 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f40298e21236606328e0c8e5107d46f60b4818b031a09dc0298e21040e368a8d9c5d1236504f60b48271031606242e880531c62082c6d1412f812204f40979193039a18ac28e51a391ca22f246fc8df11ee22c28d0c489091a389c5a0c35111c7101c1bd4827869a16ac24683668bef139c24d408b8086022a125c8f5104d022e2fb8e330116382c12586f311c5092e0458e0b0496238e1228e00849746842fb8e3316823864717875d0b4a092c6fc816d05820aec6f78e2111c616dc2e18e2d1c4e1acc1a691a32367082471848e3968238641608def02de07540c247d78e1a03c43eb88e2a343022c7058b411c3205bc2de818503ae09148d08dee905320a4472881ea347184c2e3863d0af222e447a88a88ee71dcc283877a967f1774303484180ce13523eec35106f51f4e45f87d310820b4a3e7c8570f932324470408b968238640218b3f03aa37bc04591a31b4d022e5a08e1900862cfc0f385f71c6638bc3ae81830b4a07546f7861702d6320c63f87cf091212342458e2706a20dec1f2864311721f2440d81c705860b14045808509fe22343ee87e3019d1f3e1258df91682386418d8043167e079c2fb8e331c5e1d740c185a503aa37bc30b816b236606946f191bd0c7a22e445e87c90f9e206c3f881c7000603be00480eea37b2d0470c824b22620af48ddc20f1c4146ce2fb8e3316823864717875d0b4a185c1258df916861a8c3599131102a38b25a1c63d045646d445d4b3f849637e45a08e19063617dc719816f030a16dc2de8e2d1c5e1acc0df875d167e2cf45a187b50de12d062fb8e33049637e40b782511c16010c0f281850b6e38b40df8739168117de2fb81d5236546d647b8824a36717048d5c16f236517de12f85f71c3146a62bc881311ee22aa8cece311187084c6d147db8fb6230a5dac8f5102120562eb86068f971b0c71a470b8f9e2052308c6610bf7187c310851c872308ac40888f5104506662cc802903321664014873502220a9a139c81311ee2072125c273235609cc13a82bd058e38041258e1884eb07b46f7427384e638cc1c885fb1c4209cc71982bb04e917ee1398e3304be38640f785f79bde093c8d0439184be386213ac24f1c0109ce6f181dd02de46ec13991b51c5909ce0ee870b1c02467470582711c42092c70c81690b9a06b4139875b0eba38bc71a85bd0dba198c30886231bde07ec6d18085231e204c3e5881d038d09ce8ce8e0b0e72167c8d48da7035a17348de85fb071e470438788e10fa6215c2fb827504e61c048e283990722389a1ccc3510096170c1bb4391a352369c1c791c1233a382c39c8701190631fc640835707320e4425b88870fba226c8e381dd1769471e24e851f0a6e14b42aa8c58a38b46a46d383e5238a389c1a6803506cd47168ce8e0b04e238848d48c8106a2012c2e183790a6a126c27291c5080e38ba8e2c6a30d4a38d4718832f23871e543e151c18912123471391bf86a2012c2e18378a37b467470587390b3e46a46d388b10f9622ec46f870f0e12122424685771c4e0d4402585c306f60f9420386431c5d46ee6f191a91b4e07748ce8e0b2336389c1a685ab006a12348dc8e2d0e7217340d691bb0e1e1d6c8de88110f92214445783670bee0f94351863b0cce38ba8dece0b035a17343fac16903151f5e3eb87f4a37706b42e6816911ba1f24408818aa37307748dbc16f236b16dc8d9c043030946c62c28606a35f23d440d470b82d246a46d381dd233a382c06f86f304de08e441387c910a223748cd8e27069a16ac01a848d0e160d9439c838f1c5a38d48d6c6e30c1946ae0fa8e20a35304c46dc51a789ce469629c849aa34709348d0c2c11c01467e4728854a33b09141288e011c320b0415d8def03de38828cdc16f0096170c0c25199917a465e4728808a32b16a4019817ea32718b404d81cca323206c47a88b88cd714b4272856683d307a4333c6670afa19aa8c7c16b00a606328c3c7e3184b24243fc4c1fa30e307c611843f1849307e22b844b183d463615982af147d462e1588a6aa31342cc86d831521e9461e22e8451088a30aa896d12d224d461602885cd031944b689586a52259460e16f818101f209aa8c0c6f90b661c7a8bfc5990d1219928bec7250e862c6e1928b1991d623b4424455f8a9615842af879d0a2e10b256ed17d15ba2c6c2f88b1890c7235c431517da2fa2b9c2f78ae4a2fb17cc2fa8b328c1f1b84306c60f0af618328bdc54b0902139426a5179835206746e851778242054a8bac54d22ad45ce1dc83a909a945c68b486a0a2df45140ad83d1825200a21e5c3d1097a0f2a8b6c351092a16fc1bd516b8f261f0a8b4c6270c4a14728b3c123024a00a28b2c89d0bff23f443f45fd8bfe15bc2fe516391fa22728b0c3d507e1457e1f08434a2bb153c26a878b0a3912be25a84af0f05456e2a6838507ba118421751598a96119c8abc385086545561c2854b08ce10ba8a9c54b08da14bc2b2515187ba102a8a7cdd91bea06b46fd514d8a92046c3a6814722971e0c40088a51221452630b863ca28f171c30c8678a28b0424093815aa28716cc30251418c9a196c2cc513f85de44d289ec6ab0d4e437289dc54309b214842ab51398242055289bc52308aa156289ac107028944ce291845507e144c67188e2f0d5237e2047c08f01261472897c16702f9) (ReplayFast.packedGroup 6 0x20463a5876290132294400470991462294478466b864217963fc857792122112245c7490ec507862a5866a82fb00dc0be41d989ce14e424c418b8a6a0da424c417f8bca178c26a413d8e661e7a035c1710bca01aa09cc1cb0b3104be1258804811716c430340578b66181a015c5b10cc9002e0158e21001638041638def02e60aec70c81d919023214097402b8056015c6f7402b8056022c6e781ef040237e40ce8de280af00ac0458dcf02ce015c472881f091637e40ce8de3041e08348e7405780ae20240058e010116373c0b3817f0066369c16081391c31015e015800b1c02022c6e785ad1c660b0470c813d1bf206c402b413d8056022c6e781f51bc6067c02bc2551c1500ae0458dcf02ce015c6f18201041e08346f78e311b46471440f88e5101200aa02bc0571bde022c6e7802b103a20146d188f504261c2202bc00b1c02082471885d1237a472c408400b8116373c0b380571c1607846fc81b1105a201447a88110016378c09e8e21031637bc10391b31b45062e09e8e210016378c416880511ea015c705808b1b9e07846fc81b10aee20748ce413d8016378c416880511ea206c40880571c16022c6e781e11bf206c40b38271027a062c0c48def0ae647323b8c0410051002e0058e21105a201447a881b0116373c0b38201041e08348e78dee801707846fc80571c160c640458dcf036220b44028807101a23d447b88991036209442c822b0ee237bc41f8da30422002a41fc82d100a23d440d8db9107e04d470c477183c205d4102913103d3188c04881db0399002e3518df90116373c0b38e312262186415e86ad038e38647168e350006002c2ee85b10ee218140f4838f07ca101c71385af06c520b602b8e0b0116373c0f08df9036200aa0f0c1e103de37bc416808b1b9e07d40fd91bb1bc5122e0fe91c70116373c0b381fb091520b60f080571c16022c6e7819f03ea378a13ad1c11011078671081e1105a386459e8274905b015c705808b1b9e067c6f181b91c5a20b459f8e2e8f9705d437d829b0f96066a0f0c1e11479472e47a880500552cf66dc83411c6909d602b8e0b03c20c540458dcf167a067c15e82751bc52cfe36c85b1167d20b60458dcf00ae382c0b3819f1bc607dc6d181ed1bde185c04281c7103e239440491951059122e8c98da283c3078424581d11bdd122e02b8e0b0116373c8e5848b1bc5472e70c81f52395473e7188da3238b18648c9402b8116373c0b3802a8917067c24581fb2377368c40ec05302ce20740c6856f0ae605ec4719192903b059c408881311ea23dc402881d02f615c48c9448b9c4207848ec402b82f6122c0bc85a91c6600ac71751a180c613522afc4bd097e157a8c9c085038d238e8d788048813226442c4405976a20121bdc16702fd039e1fd84090a39015e0458dcf049238cc2d682471b4e00cc1218e1900ae05d40b3817f100a23d440888e301ce09041368281050638846f182bd1bde0244641862903e238c46d185d100a60642073c08b1b9e059c2d6803302fe202c46487f302ea036407380f1004e004c0108c81190a12242468e2706f646846f7437b83a2320c8c9857d0c560dec202851ca3431234713808b1b9e059c2d6803302fe202447288bd234216d42dd8e2d1c5e1d7463f82bd1c6207f471051a1891a389c24480270026022c6e785ad06f646841f28e2f0eba190e30b8642a36b17642cc4c8383a2073263fc6a523b9238e02b823d1c6a0cf415c48e1871200a202bc1750116373c0b38c81190a37e402b819d036a378c71682830bba066c00d80690482091c124857f0df6369c71980330b5a05fc406860b11320e3c8b988591c4e230e1a6848d06c91f2e00d824080af37e402b828302ea31fc471801b00ca09046d182430afe38643e5880511ea206c41f8def0402238471091d7118531fe6fc80570116373c0b385e10bba38c471688e104861ab42d18def02f6386446188051c4223d4106881b1b4620fe042883e91c7015c1418175033523867168df900ae08141008e311c421ab41218e1911871f2c18b8807236a08aa41fc08b1b9e059c0e38619057a46ec718405780ae23d440287ca905b04e46d347cb8116373c24582491c6500ae2dc808b1b9e00ac01b80331c4e369c1a8849511c5122e0b385ad02f5015e6f182ab046e05d40458dcf02ce204440d8247048609246d38e191c6600cc0bc880911ca22f441f8def058a0af41618e211186015c3ad8e3509161c2671885778ba218648e7448b865a1f2c3ca87bc80af022c6e78167006605e440588c911c216b46418c7f238a071c2b985770c36062c0c687090e1a015c394848b04f613fc41688fd111d47160458dcf0b5a059c002818d0aea17343868e2d091a16c471380452341230e0458dcf0b5a059c717875d0c2e230c8ef483f8116373c0b38e19006605e440488e5117a16b441f86290c4647148ef483f9c32022c6e781671bf200cc0bc880911ca20fc45e85ad012207340ed8e2f0eba477c1048e21062e0b4a8efce2f1c6244c48eec6130c79476e3518660a3b30af470c51d78d46181a8eac4e709a9474e360860880d701ac0cd516d809245b28e8c6b3045522ce47288b2a39f05ac408881b031a473600281c69187071c04288c2a3970af471051c9903e1c2c8c751c78c3238c28e2c75d1c5d1f1e3e3800ca367)) (q (ReplayFast.packedGroup 6 0x209a8e2c16b238945de2a89176a2bf15348af437386a20dca1bcc35106f11bfe24286fe81d3121c074418582de06120cdc171033515ae2a5856a8ad3152c2b445678a96159a2b2c54b0ac91276240849c8933120424c43e386aa0f8a1bac35106e90dde1a88376885f1534217456d8a9615b20e6c173039910c62a68430885b153421644338a9a10ca21ac54d08691e962a787a48f3b153c3ce47a18a9e1e82120c175048105662a88158a273154489c41538aa2054a0aac55102a9055e2a881568f3f153c3cf47a38a9e1e8a950c4e925410bfe0ae82fea4970c0492541e982e607a28a9c4e922a545162a89144a4f3114493c52bd82424aee087830902b715440ad52b9870e135295bc4530c76446295ac14309f61062959c3d507dd4ac6917873e8937120424d52af807201e2956c5b30e3e4aae2c38606893714e438080fd093520fe398883ea5531c5c3888680a54f1dec3238776a48f14e424080fd248d191e323922c8ef7194438c877aa54b15341c284d4a5470ec426a52a18a9614bc2368566a347089c35e4855a346215294fc90310e32294438529d910a240a901c54b24054a6e2db86088aaf150c2ab48fb89c223ea94cc2b10e521cfa94bc74b10594a562978463081523ee47d8762863f2c6418f52938aee0c92948c4a50ff14a3e2fa8742a51b2114191528b8ea61d442cc519d8a12218628d8778900323b4430431d9002467418e52698a6249a28abc69122ad37e62a38df8a3971e9c3a791caa4c31d3c18792609bf31d346fc52898a9614c43d98568a50f1d0c47389079212151c4838782a427152c90951cb8a9e472a942c7090e8548063a69200a37746ec941c4a50946452a940c48709a949fe399854f0cda0c2c3d2527d89c21d3417c91baa4f70ac43948742a4ef154493b52798bea01d41ac83a4827b1544186813ca4ef0c3c0aa527581a606f406751578aa2030c8ab449188fe124224bc49723da0db4332527380ea37f2921c54924851fe62a48325108a212448488ed0ff223ac0a284b50e8549c630e922ca4df0d64886526d86fe0e8a935c22720e11f5600688990fa944d62a482fb2269497e0e18dd4a3f30e148fc4de98e8619cc92f88ee910b2294442484f8c1a3d6a3f5c84f0fd5374e71c8dd3034637a2439c90910e549a63d99228a4cf44c446752618a9e49828f6c48123d9062e240818aa4cb17d4271807506fe11141d15263909a0c9a930c7a70d1e1e8292fc6bd11ab235c46a525d834237d22fbc4810a6e1c6c2fb525b908a0c928a7cfd70386453a92cc46922e919ae2a4866a91f71cfc150c2a111f5495e34f9158a4ab369c423525385f2452e2a3914a81ff48ec39f40f781fe03da928c5370ef1493e3da82310689493634787c4a437150c2928749243521fe294887e854323f4474429f853e134c150487f8e921c9423f84dd0e0e21fa903d2070e75452e8a58144a4971ccc910c54f0f564882924c47f0e0e124a923c71b0935491616883209bf31c941768df8a48705142f2c5e5064949062a3872505da1d341148783247f15dc191487f892621fc44288fd114a23a448589030e761e0491ec6a50ebd48ee2ff88e8a4731c9459f482d8a861384292882ca34f12048d35237860a0d0a41dc8fd107548d623f8359091d20ae484882aa4671a549165231860a3d0a917d13111cd221e4848887096d48b639687310b3148ae0ae854f23ea0c1c269879e9bc70bbc6f191eaa34b12048d24e2189fa3882914c54b08e613a42b24de38ff20b446f152278ff21c0448488e70e7d2136427884ca44b14fc171813ea447243c43cc8d710f148863a7879ea43f1c6c29b8774a43b150c394874d05ee486e3c191630aad48663db9212a42f17bc31d90dca42b1ea4909c5310ad14846271920f8bde1d0a905c54b02be482a17fc12105fd48362ee8608a417043c1849138a41302dc014520789620e8a902c7491c41480e29784710ac948062a3872b05ee1e0a8ebc4df08b61552451c8451096242445287f91146475c0a24803909e200a417c8ed105d47fe31d912aa3fb14cc8f7485986421d3442c40f781ee00a2335c66b028921664228909023621628fdc8451096242445287f91146051427985569bdf0bc46f78e308aef15dc48351f98d1a10b28fbc54f060e055428d879ea3eb153c1839138a37b46f43fc51f38eae1d542cc51f19002467419151ef8902126a8f6c369092d47ae0838da2a3d3120424b51e78a7e47961718774a3c7229445151e185a20c9a040c54f061e1a3c3d1407f80fe003c04051df8a9e0c3c3cf51dd908a473a8e9c5d70b62474a8ecc66d0d79475e2528556a39f0b4419151cd8d2a1a6c2cc51cb8d1e1e728e3c89d11fa23ec8e0c74b05a21d8a343c53f0eed1a0634086870b3146ee2a391baa37b242444d48598a8e216217fc55105fe043c0aa51bb8aae226c48488598ff2241c42c51b391464676452884a967b2cf443f5163913644c648489069c6714ec32a87769c63151c39582f10f05389e44d913a9c43151c39582fb0f05380603c83cc9bf31e0c6f7c9071bc7242442283209b9f0e141e74da791fa23ea6d1c54905d6046c0a24c85910a22944818762990321fc47e885e910323b44404b3f8a8e1d24245878311f62cf647e890a90b3051425a8782907f175c3ce482d8ec6155c40dd16311f5) (q (ReplayFast.packedGroup 6 0x320c08d874b056a050c3af8843106e02b431987d8a78b064c01453c3a3e61e729dcc52111e94b5696a8a548b9f298452b85cf2772295c9e0c15d14be4efe5348a25277b14848ddc11b05f21d348dd53bb8e4a1cfa9dcc91f12460c14938d3b705ba1d3c3d5853f0eee16e491092710f414ede3d5874f0a7e0b743ba53b58b7218742cc4637860a1e7a2e7ca5f14ce4eac530838f227622742ff845f0a524ed42478493006a228446a889f1112248448e8a65147a089c2f886bd0e761afc30985cf0e4618ec31b889308120d8a9dac70714c94ece44d93b1984a4d8296ac1072276226c612811b25a94ebe0598142a75b0bf41a253ab94be136453053a986f61a6642d880e8d271a643498598a74f16ec1bb53a58f3a1e7c33682e7272a1072094c1290172054a9d1c8030956050a997c107265d4e8647c875ea73f02cc97c539d891e4b9c1fb539b8a4e4584973848ea73321c4488523ba4761cea9cbc74b10854e5643d8803028d4d8e9b18142a727200c4795391899e0f3a9c7c38508594e3627c83f4a717222440091f8a67318ec99c83eea713240c9c3d1e30ab1191e3288646a70b0f544215383808a0dd29c0c0b3028d4b9629084d9089a0d64972537f82b64df605b80bd00514dee29f8861a44a0b8c43053798bea49ea9bbc46507ba4bc29bad167027d320e1bf8c82a2a311948a8520780ea17d490353738bea28f29b8c41d018e1af29b7c72b25b54db60a191d98156031c8ec8434a5ff029497f536b8b861f729b4cf4d1d9e068c75b536784c64604135536590f222829b1c4b308314d8617a811b23d94d7e20e841b096613ec0a1535d870a11e29adc61d0cc94d661ab870123d14d5e2678434a6ab0c340aa535381fe124a9a8c0b311c94d3e0228376a69b4a743af534b817e45da9a4c08d01514d1e2698154a60b11a4982534588e614cc9a1c4e90acd4d06090933f821e0c240aa533d90020e8299dc3f5267313e43af533784b6095409f53358c621ba2999c03f00f54cc6399830d0f49477e3a791dea65f046c965532d80b601ea993c7490e4a4c9a641c0b319054cae43c87fea65312d439f53278ce61e02992c65505c638cc3bd93238a2e102c0228378a64313ec1f8531f8e5e08f437f531d89f21e0289ac08f0151388661291311c4244d298dc4e5248d4c663d4874f262f1ccc185879ea29b13948a646838b320f7c341842ca62b184c2ce85f90c7e4c4e45488b0a6231d24987c7250f01450e2d991430b0e1c7a969c3a519033204247410b82164b4a986c7fd10ee320a985d22d0f394c263a693078e4a1e0a215d16908560f8a982c385085d4c0e2739246a6030b8c3bc52ff813e00a297ec35925d94bee392921aa5f30dfc20c52f7807e0dd297ac74b0ebd44de0889136a5e71f742dd85bf0ef14bc63488430a5df1d343c052ed8a421c1c89d9165a2ca123a975d1630aad4ba624885ff113a155a973c86f11054b9624885ff113a1552971c88b12214b8607e871ea5bf042401452dd8e4a4b6e3a48782a5b318ec35d52d7898245da96ac2f502894b4e11d80e8a5a316fc1bb52cf87ba10b2966c5330acd4b2e3a682f522954b261ea8418a58f13ec20c52c58b4644ba961c5210e0e15548b28492a56b042407452a9893a0e64135527d8e9e1e82097c12f047149e62da8376a3f347e439d521d8e661d3c3cf51fb8e12156a8fcc4b1073d475e612889b0ab546563a7879ca3274aa43ce518b87aa105a8c2c873082d45fe3398416a2f316d41b9516f807600fc24c406180c213528a6c52d0ac944de08580289907151495a44978902125a63fc61d22fd24262a1913691f7149447d48fd8a8647ea451c543114523de2a8916e91eb046c93e48ed89b649e2475c4e12439239617c914c91af11a48fc48cd8a86475a0bec5af02f923262ce8c7e918b05cc64148bb82d2464a45bc2b3231522b60d39178915706bc8c248a582ce46520a3c549028d06260b481888ab7150c2ad423982da08e20c6c169031906460b48190838f05ac0e34363869a0d8a1b2c34d06c90d9e1a6836682f7059c0bd44198a8a1062249c47f0925123e23f848e8ab3150c2ac47838a8e1e0a0a5c5490295050e2a48142829315240a447858a8e1e123c0c5470f011e262a38788883f151420f441d8a8a107220bc545082d106e2a2841a82f3059c0bc488b914a222a3f4c8a50fd1219645288648f9b23943e647f191ca1fc241ac8e51069224647b889090a723dc42947ef91ee1fba403c8f7100d22a647b88ba90df235c43747e791ae1f9a433c8ed10cd222647688ea90d323f4434486b91fa21aa421c909111120e648488388fb3210c3ec48999086233244bc843116d216e421885a87b722641ed47e191321f823efc8990fbd1fce46487f28af323d42bc47c791ea1f1a44ac8f5118915e64548578912722b42bc4891915615e227fc89709fd223e44984fe911b224427f488b912a13fa444c88d09fd21a644784fe896f222c25b4867911212da1edc86707b51f6643483da801b1f6400647d18fa200323e6c7cd00194b0639292538e9a046c92952bf8b9a063e0b4818ea3db041c0a2c549028915562a185548a6b139c29a91ec8f0f151c3c3513f8a9244fa41fc54f107d455e2349156a3eb05748fa41d98902076290ac54f242948662a592188f97178c3e54827806a) (ReplayFast.packedGroup 6 0x3ae26edce030376068c6ed4e039fba06847014ead9d5a3b140d18f0e9f8f09ac7cac0e304813df67ca82bd1ef93e660d1817a84ef1eac3a787a11f320b7490f8277295607cc0fc8fe51f8d3e663d5874f0f423e6416e902703e64302a60c1a303523e22813c2dd0f5609dc3a7921f29553e667cc90272981531e360808aa04f1eac3a787a105ba487c13b94ab03e648843d5874f0f420b7439886c70116409aa5cc1730c5252e40e654c18f560b74343c74f0d0d52ae18985cf06913e6616e87ab0e9e1a1c3a787ab0f4209dca60861d244252ac51e81ad03463e6419d8eb2a98b28442f789e8a987100c23c4e018bd2007c00b83511c01530691082770f560b74189874f069253043d0861d298652ae2de94ab0309530e7c58a3ca9831ddc29b85cea05716f40c24f8b834606a47c54fc9803e38064c889950bde38044c042778e9e0b743d5853f0eee076c92592210e5a1cc43d582dd0e9e14fc3bb94c10cae022c3ba94bf298609dc7e3cfc905763f1a13bc777204e40ac13b82bb1efe068c4bd897d2281530e16e87ab05820b1c8634fe585820b1c7f254c182e2066c00f9140a97f077c12c8344a97b0b0481554bb941e27a42218a04a973009491650c1858e0aec8115027a04e0b1c15d901ea04f43041609026a96f1fac45354af856252ba820c4630ac921464288606a013410482482c7201152d61638eeea9671eac3a793dea96350443a14f6b835e3daaa57c4e10be24a142ab54ad85ea4252a55c015002e48b2a54c52d09ca15a2a53c5d90e6d50b63be940f2859529622a845f154d528e2708556a93f0c0ca4f54a1883613bc2aa549f82ba0b741a4549d897e0202a4dc7a10f461cc48f9549989820c0c89c54978a461552a4ac52308a6155205cc0bf017200a272dc0c71cb5524e23a86f1084e1ba28a5c53923d13886083872909c20bec8a58e210aad47ee91685990d361e72323c7770c8e1dd222cc4e108b247ec907427d82d205b413e549191aa1aea27ac7ff10f21ff42a480b306fe219c27a8418a91b14aca46548f89f2105aa46c7490c76139429681e1086e0f54993890b10d6369c1f793590ebd522e1ea867307ea4e643c0540986665022a44c0c71cdd4826a2e9479227204840ab80fb021a4822a43c68f0f461e8425f87310a0e12648f785bf23e552161f080288317139c0c554838c420f8aa40c4e7079d51fe0748028a8fb1ebc1838348a327010402284988c8f1d3c323919287a351740ac8157021a0f42a3dd22d0f4551e629c913928ba0484260810d02ae12640468045005151de8f992338f3e48cc3d0547588d21a343775473a25e51c62fc946f912e203aa36c74d27e151ae7788ef505823b6aa34c7fb26c1519e26084d107991f663ec91eca8cb168c8979463880a063290dc72b243551860ae945aa8bf1a641b152b5824e4ad2a2dc53f28b551760849138a8b70b74a2cc121027d515e2138478a8ab10eca29c3d50835514632b8776a89f145c3d052df821a4b7a8bfc44f07aa0dfc8bf544d89ba138c54a51f78f62512c2b484bf098247daa25c5090a0e0c1c9a383070f3d512601c932c81ff1c1c07f54078a5e501aa23c63b0e961d92a22c4e908e615b2a21c0c302ad51061ac8f4a81ff03fc247543f8f623d9aa1ec12307c614729f0d3e1029550ee18287a2a73b149c1ac939ca873222c4815437860a0d22a1ac72926a550ce0e6820b0eae1e92a18c4c10ad1509e2709426a85f195c0f5542d8e5629e2a15c4f10aad50a68b18554a84f137455d54258a4e124a1d6c3bf075a1352a11c5db0bb21352a10c42f042610b2a0fc52707ea4b9c24948518b662142a0ec16b02f90b4e0bd827584ea0b4aa0dc6550cae02a2a0cc72b27e34fc42aa54178e4a4d4a6cdcd970eba366a248c3590921505694e848aa5631d24958878297ab1c943948bd4a8271cfca08c7090aa9503e392872914f950361ac939aa81711ac2b5514b89e613c48a55409866a15a29a9c4dd0e0e14a49a9540788e215aaa02c4e90ad148be9179200a8070e6c7a554018e524ac490053ff88be15629fec2ef020e23f419053fb86de03ec0ec53f9a7a20f1a9fbc7190ee54fd63ed863ea7e746bc0e35323a4d214c42388655264638ca63fc7750ee6145c3a8865518fd4fc6483889aa7df14ec32a840a98ff31fc21653ed8e0e1cfa9f5cda70ff54fa6008807a801b216c006483390a620ca449c097005121462d887728ce3030c21a466f8faa19c433788928af315e442845cf94ae058c2e753e78dbe15929f2c46b0d221bba9f1c733279d4f86995841ca7bf1a3c3d053dd8a0a1592927c2e7056e493a9edc2b727b30bf49274e219c42226a9ebc46508614f5602f92aea7a7191c340879ca7a300fc3ee53bf86aa14722e7ca5702ba173c52f93bf14c14b562e0871e8b9f295c2e792d506021ccc53187af279f1a3c3d152d582ba297c53092d514494f369d98556a79746ec53453c98a4a46ea9e0c5210aa94eae346842c8fb346f489d45cf94ae058c53087d90b9e295c9d5924b27814f1e392873aa7574eac52c8a5f14aa1164290815d0aaa4ecc51247d98fb2298297ec3050d3e1e8a41bc4d302b51f662a185cf2756295c0ae8a651242296452f8a67144a116497e85ef08fe148489d87071136227444f8c2510e6369c44488010e8a1cec90384b50e52)))) (q (q (ReplayFast.packedGroup 6 0x35140df81bd1ab631ec36494ab043504e616f92710302060c17e94cd0326132c26682a3047a0d140ea94d5032a05bca5f854f0a96346409c85990c961eea68cc54d0a9e1544012858f06a2346435080c50435346626484bb0db61b54a8e83c700f9344e286854f0a9614043bc87bb2a7616649dc8d73057a34643ae8d129ae735dc3ae8d72a773153c2a58551143a28344bb8a212772284aa9dc50d0a165496342862ea9ab348c69282bd278b075467d527185be52fc9e294b329aa54ec692954924e2556c12782012abd49c6aa485510a9e0c44938953d0b66065410086072a4a07aaa9dd55d297e4f14a6a953b2966556c10082932abf0b7c65a8cad05823292aaed3c529e154ee2a78551062254ecaab555ba9665354a9494bea9ab52cc16f955b29aa54ce2a5854f2a65556e12c94b32ab64f14a5f82b92aba0a2465b555d9942067464e555ba96632a2aa4d4d52a9154ee2a78551062234946a381a5037a54eaaacd55919ce06a46a45559834a06fc67855579a8e06fc6b75529aa5232a2aaacc6103663272aa9c589032e00a2aa8ccc518da06ec697554f80be01e2aa6c5dd0335552e26484bb0bba1b5c1e4860aaa93152c2a787bf1a79550602f805b043154160da8d5aa78b0b7c9e282e7296654129e2d50b05ce132c2669541278a0a9c1518171032608ecaa3c0a32923027401453c589961334a599491048e03e407a809d055205c49e2554583924f12a6ac50d0a9e152c280877529aa1de209cc2df0a1a132c2668501054e0a8c0b88195047a45043bc824f0e3204e40f555418a9e15444f082f912cd324e0598c92aa17153c2a8950b2a820bdcaa1c2f516255506a85854f0aa22bf417c8bc8aa7f207c2e880530e160642471d1c511c60deaa9ed53d1a3e33140cf8ce2aa7b54f465f81b119cd54f60d2819d198d54ee6768c7d2a731774a9bc05f033554d630b81c6aa671efc65e55318382318a8c8d191238954be654833f1a7954b6692952b865632a29f9c61927e554a665081a5195d533626584cd299933d66a681a519e9549e3ae8d32aa4b1b5469e551daa4a54746435525838206f46a45523aa4606740d38c62aa4731940d98cbeaa43184c31f551f8822451aa8ec1bf038231daa8dcccb1a4606746755519866232ba6c7ccf30eba33d26c5cd8b0eba363a6cdcd9b1ad1545ea8b9519197e06d467855198352067466a5517998a34bc0d18ce2aa2b14342809450aa27016c03c551186560cb465e532f8e564cbaa87c5010976093412791eeaa1b1014a73550b85da153c2a882e905d62c0aa84c54f0aa20c42a83ccb519520c6c6575505996a32a418b8cb6aa07007c2cc4b6195b60be45b0550185d60bb457554ff80a25362a7ec31103ea0a92a7dc085038d53e6028818ea9ef0e742fc54f58a9e152c3e154ab8a9a1544a5554f38806515aa78c54b0aa2059465b54ef8c32071aa38c5a30d5a171ca38817aa9db1ab4a75c5c70bf153a62a7854b0f75539e02994d8a9cb10ec9f854e399520cc469e4ad985ee0be456c54e1857a33eaa6fc2330f755376029818ca9b7175c2a6854f0c3a1b0435054d98ba20632a6bc6a3204d193e3278598a9ab195c3e154d3811a0312a68c38f08e9533e02985cd0319533615b82a6a997112422f8b7ca9570234a5554c98ab2156c27784a1083152fea5f854b29925334a6588e50e4a2e42a65c11b05f2051c612889b0a9a239425194cb0ab611540538b6aa99b153c52953c189b24f02a65c4a30892156aa64c551144552fe2a88a230a9a52e60598a46a967152c2a88164a95b225c40c54ab80b60312a48c50f0a020b7c09f539d91c6071a938d2711a92347c0da8cc6a4e349c469781b9198949c60d881bf19a948ae0da81bb1be948866fd8e390d5238da90fc265092a098a8ebc02f225d43061db8398a12315bc2b9863ea11702cc22491d7028d410e1bf84410831409e30e86608d131a241c5842ca0270ef42da803f06f13f6e26d939c9f93137c2ad4f97894212cc2aa91bd02893df627185ef2715105e22386731efa1e0425184b10aaa4d9420b4f7d921e244443c91e3082e12842aa4f59807e16d41de837696cb17c42f78b649bb73d7478086b31eb109de16e87ab0d0e14fc13b4851848209a213bcf7d0e9e0b743d5877510a249c4910802704ee1cc439684cf097e492c1208ddb29661e842c78581003e1994a5f819b298e0d4400b801f00f20f3423e869f183e3f6c7cb909703463f22803d0071f3a3ddc0d58dd0a00f401c0cf81b71bc9401e70681a11fc53df63a787ab10a249c491085810f42197ca5c8f7c9f2713847c9855a9fcb23544504f7d90a249c491080270e5a492c1208f7c9f2752444504f7d84ee0b743d59017211e0af484a4ddb82c64862428c17302de0b7491087310f561d3c3d08ddb298e21443bb86cd0a6e07aca554f6d871e18126edc2dd04ee3f940ba874f0f56492c6ed8f6d12f648aca56895c9edb05bc0b88175036a06a47b64ddb85ba09dc0b9817502de401c6ed8f7d1f25401e16e817504ee28f48099007045a410a809c17504ee1eac84a500782e605d415e822d200d376e00a817102ea007403c8dda9fcb05cc0ba908b21220af48094f6b8b7616fc3b94dd99bb206d40d481c11b8537667b581bb034637627b5cf6b1b8d3f7634684750de1380e6dd8ed10342) (q (ReplayFast.packedGroup 6 0xf40c24c658996153c266855129f9318e18994b297a71f7c40648bf8db208d23e4d4b3197904e609c87c9197904e609c822d045e53d23e4c139045a52ca09cd4bf24e204e464b87c904b233b4aaa833f192206cc66d47c9992e49c409c82b705be52fc45f87c91a46318c6328bd31a4a075ca704c65827249c43e4952a98c731b466295510342338ca958d2317a6150469e4c6183960724aa98c688f9322fc64b927102720adc16f94bf18c21f240b78183048a075463181c118ca069c6728ceb0582337a632c4cb0a1a1bfc9388139056e0b7c6328d5b0bba066c303801f2a761662632c4cb0a1a1bfc45f927102720adc16f8c651b36362ca7485dd2a7631a6a81819a98cb22fc9388139056e34bc632927102720adc6978d0706563292632c2c1195a0cac6a04c6398f631a41608c6e8f93548c0f5820118c606cc63d8c7d19161f246444c639996335c6664c61992e49c409c82b7297e143426585010976079ca91817118c217742d8819b0c0e003c00f954b0c9619642cc87dd0dfe091c8f74c6198c2321c0d98cd498c306d4a9848bf827249c416f85010a1a1dd419f832d0ef2325ca5f8ca9117e150463181c118c1318e64b94bf18c606cc64345418bba150245fc13924e20b7c280850d0eea0cb43bc8c97297e548c0bb88bf18c606a40e08c64992f325c676d2712a5e04e265cc1c90051325e64b927102720adc16f94bf19da54e465c8cf71b3633cc67a88be99ef32e43ad927102720adc676832d19ee53a265cd27102720adc67695391972325c28682df0a0233ec196833f1a1e1de445f8c9c9a1f49c409c82b71a5e32da67dd27102720adc64b850d05be14043ba8d2f197a0cac6bc4ced99da04e4a88927099eb0cac65e4ced9972325ca5f8c630352343c67a8ccd19f633b2687c2df199633ac67dc1812a9d33d665c8c9724e204e415b82df2956335c10a821b00be33662f0819a99af143428081d503b633643bc87c919ad318e9388139056e0b7c66a8d5b1ade33d40eb8c6299eb14342808d8b0ef234ba65cd4bf24e204e415b817719720cfc6794c97a4e204e415b82df297e096464b8d232a36332ca9c9504992f33d409c825924e20adca5f8cf3192d32e664e819d036a3284a9c8cb899eb04e412c9271056e52fc1968cf519ee4f54a8b4cf7aa721b24a55821c99eb04e4938832d04b252fca74871929564f54a8b8815043933ce66d819d036a33dca9c8d92992f04e412492711a3a0aeca964c63857a343a5e9cd251a721f2469948bf83ae536c10b47c98eba34ba285c3d50e92105a09cd4bf027254f49ea850a8a831b54045450b8a16150466281b718d915060de81b118c5142e68f8cc7036631da09cc1e70271103e1e1807c827352fc16f81391a26103c127850b1a3a0b049e2450b881e093c266850f04c203a4a5f8139030606040b7850b0a821f2445f953b17a61774aa985e12a3a1bac05090c097a70d440c1818102de166438a80a70fb922fe1a894bf0a9e152c45f80190142066c3ee85dd0e361eec6a881bf1b2522feaa980290c0e017ca8e47c98a820d44285840f049e1334287826101d206040b781c9040208146a280288a830b7c938816f030604e42078261049e133428780e90a1612ec280849903021534264854b0a82017c0cd807d0b0e1774aa983c70e3e028423c87b52a291506a5f81830a1612ec264951d0bba181c30583c90dc235440de8c908a1752fc0c1850b2ab20754a5582190bae181c3648d768a17142c0d281a718ed142e67381bd18c9103ea5f82df0272344c0c1816f24e2143426585010976103c244950f23d21bfc1a885410a1622fc3e48d4b034a33ca285c50d0a021de4689850b0a9e152c1a287bb1a6e16640e59524917f14342858201041e18bc9ea85990bba54723e4d55919ea35cc2d28bd31a7e339c37981a70e1a31dc3e483bd1eb222fc30683e50d4619125e9c1bd034a319446ec3bd00fd150625d850123d20d44265850d0dfe47bc24482df0ef252fc6898d1f1a7234cc68e875d0b4a1bcc697870d1a4a23745da82c119f6072c0e482010b3203dc67185c5009a09bc0c8440fa97e0b7c93881391a320b9c28685010ef2344ca718c971a9a15042079519297e143416f85010ef2103c6a845418a9e152c2a88bd917a62f8c9de8b00881f15342a0854f0a9615441588c5f166e31646258c5126c21d34395811b020e148426c847f0ff61ff44348867081e3e5a64bcc97033654a41988d76992f351c1988c971aef35440d28cf6992f017c1068c91037a031c64b4d47995e54a40de805f18c1346628685010ef2344c2a7854b068a1eec69b8d191aee34bc6928d472aae06943648d4519d935de6bb95271a7135de6b9805f1a8a1b24a8e4d7399ea363c3ae81a51a95351603281d5043534de35185c50d1634dc6a28d2f1a9b35343ae8d4b037e06946c585dd19e535366a68cf5037e17746c54d459a8e555c0d285dd19d934be2a785511a5e2f8c17a8b3a9a6f15446928d391a6634dc3ae85a50c2618f445c88950cee34be17c82f7160134660cd8d192ab2347c67181ad1a5d34662a685510d92085c10e81c90189344e6918d45037e06f40d28d5b18f654e46754139830605bc28682df24e252fc265854f0a96133428082fd299a0a8c1a28195047a543c12794d503aa04e43bc8d130f76) (ReplayFast.packedGroup 6 0x155c44e85ff29aa03ac07e924915795356a6a83e5294a14ac2708557113e2004444889b184a0adc16b85490e66046c3a59511157a120429c95030e021c7438a8a63149a481c54c84e72a32040425592a510860f54559551982360c044a58949028602ac8e6822d043a086c0e581950b31540ea8191eeaa2f11f421655118a5613842ab847f1ae61c1ca87c89d1b4e226c2a4852b02361d2c421950787d21d7aa74d4e30a5653a2a82c89b184a4d8453b550389ce4aa2a71d4e3159d53f61cc849ca9eb1154a4b54f182de098aa71ca3529c62b142918ac529d313849e68a76a9c7492ca6a44978ef2139c24b54e18a7e03f438d92a8a9b70be4a3654d5958a2b44a66c52311e94dd605182df26e913c627886bea98f1c043838fbb14e5531629582d11a5e530e92a8322a97f13a42338dcea9673c9c2b190bea2fb0bcc48384a522f94a4608d82eb252250f2a57c223147952161ea80b302864cac20c5471a11a3bcaa23d255064d47ee16f85330f521d3c3bb91e70c9a196c38991faa0ef4224781856320ed50f608d82eb24854e3677f856320e5424e8498f2e89e3233c468913110d61e0c278938ca2f71cd41c5917a920f1c9417983252486211427e8906912318e431a8890a8670bb49498d48a8633bd49f7d05f0ac6415a849d0e90ac64352846d04b0ac6414a814cc252262051c27e93069a6714cc2728d329b2b3c6c78c82bd1dbd3626150875e9a6334c46c486ad1b29405680a902921260b048615015a11a408415d9014a11b0b1c15e908ca78b0d4c24184d4a7730084243943ca18b07e40fa87a4a17b15f42c2860aa0bb0d642fa910c9d1f415482e848d1d1d3a5674a90bd091a43127bbc2eb1eed4eb61e783c9270316d43ee5355807201f284cd03521320b0486d534d824605d4120859322cd4c8e23f852710d146163398de90d7a12848c288ce9bd31c946f44c8189c614ac1ac870719020e7a39ec73d09461d12976c691271d4b668988d48a5871c9494ec6730f0e488ca29529582364e5a65fc4dd197d25de13582630df209024b1c0bb22bd25864b08963005125d64ba89770051477e90984bf23bd475617682d123a948960ab81590a1250c23b8d22501ea1dc2938c72505e62cfa915c0fd027d483e3489174a3ef10f41ea863b0bde21b28eac7250a4e1c1c59f51a989d2119c2b351218c762bd2820c52b06b203fa815c7011f7521b6271852b0e0e0d649c5886d07dd3eee2998fba9fff14ac383835923824a742474fd7897a159a7ddc4e501fa47ba7ccc673087a1aea7cbc6f3235206327cac5270921038608680e100513de62f885ef14853dde17482ed160538e60da94709c631ca4a574dd98a56511a6e9c0972865366e3d993229b2f137c9074d9382e2554a6c7c5b31029362e0dc922a9b0f168c7cc4d77a84e2afa6b9c4d925d90f6e1a783da9adf1d247184d5b8bae531a6a8c52f20813536087935491af153c46b417d82ce05f243fc54710fd1d9e27287669a9705848fb4d498e9a0bb49834ceb8ce6523c3c2483d859220f441d8809121633aa6a3d1f1028d35162198431071a52123d0c8d50d7d1cc63d783448e5b1cc439691f30d021e826a0c48123a910ae61285490e96368c08d84ab1085026628e8099085534fe13582630df21c7a69cc3511a6f14e4699c0fd0931105e3a684169a5f0b44a234d258f6e52a24d8c30504ed26964d289b09a3f17c489049a5934a18ec4d64d1d921634666d3875e9a2710f4a4549b386a20d5494a452d89ca14b48f449a7934e26cc33989ac9a1f0b541a54cf199e2374c0d781bb1ef1341e3ac851c997f1c1c65f48618a7e03f438d886099ef256c3a68cf699f7444483886a9222533de4a78947129624dc4ad84e10a46114c39282f927e133d628d877699e7253c2f7893299e338e47ff81a11f753336a628a0e915b376466688ad1eee06cc6f24ced845a4eb2675c11b19cf0be43c18ce5896a0512671c2f92701337e1a8835527dd336e3a7854f06aa120c29f81210a39335e43788a099ab195c1708772999b37646fd8f8f03423f5a665c5390931331e08782a6998b273c1ac89d2918b02444624cbf8a524d342494cbd88ae4b6265bc7251136227c89888890f021cec33685e90dd11d9e29684988c4b175c31285988ec31d842788766995f13849614ca5a2c6480264bd1bd028d3246392935099173e541324b41803202a2345c0450b762d02342c68b0d0a1662644c54d0a96530a63ec54d0a96361ca618d968a03140409c8a5698c718bc2cc48ab806e44ba0b4c16911551f26202912e8a1f059409f45018626152c2a881650f9215442a7831319120c446318289192e04e4287850d0a96140465e87bf191604fc99b825718fa1de2645c3130a9e318c2a58cbd0f7e1f2464b850f0a1a140436e93370ef11f262a783130a961f0c18987c898c704e46318a3c98cb148c8dd4c638626322464b81390a1a1404631950718ca07d46458ca50086061412785bd0ef23242645cc890626325c631950718ca0b9c09c91b7191532966528caf19aa067c6784caf835a06e465f4ca599ce35240d18cc6993b010c8154bd397a644ba64bc13505c6324618995329917153c2a88cb7193a32bc188819f05263282644c3130272153c2a894f105da0bac57d4c87836a28f263ec6d52a2e28f2637c5b718d3))) (q (ReplayFast.packedGroup 6 0x3ac22a8caf01fa29ca1f3c9bf09160f9c3bd4d899b121cfa66ac09101510f9e1f382b70a4633549f193d92a5133569f182dd0a4654a21f3c0eb01fa4f8ca6684e10a461524561811b0e9611fc6579249197e0f9c440888c8ef7122c4df8a750ef64e2a63fc6c3042d1dee4a189470a9203ac08d82f90e9a4c1c48585ff05ae03f4a138abb0a4e541c991942509222b241ea8701152e1ed429f877b15623354234838518fd55263a5920ea76f541c485449fa5ba2cf4924448b891628cc24f848b276e26faa7ed1a729f9521e2dc871ea76f0b5ca43894712862b243da853f0ef64edcaa3d32f15954f4e9768a96a76f4edc3a793d291af1a3446b5487a65e2b2c182811b0f5e1d2c4a189470a924d843fd94872a0e2aeaaa2c38d086954f63a78776893f122c24f8a32a7b714e428e449f891626fc53a849f15924c1616e93da893f26fc15b82d7093e2b2c398823314c1127e3a5811b056e0b5c295854907ca1c9417c92dd1216243448895071112202455d85392a061c0424f873b260a0be496e89111012242c3a5811b0a924b0467184ab156221a4a9dc3d325d94c1654b85f51495127e2a484a5093e138c0a58869152e02ac05983d3260a2ac29c5d3e315954c2e228837f2909406e15e901aa5531a44219528f818200a2245c48b137e4c2c9e684e11456148c2268555113644c416b938b0e5228ac44f8889251e0b5c1f292a92a674a6451152a98e021c1c518853925514a3e155928eaa631464217550f8a721272a6ac305290d51d6374869108e94c2e24589bf279a0b5c270852308aa155444d913126164e2e51c87b50a7e4e2c99ac915122e1a3ca6a530b913644c4394933526164e2e9008a3aa617289411987af0d1e1d2c98553358e021c1c8d38a30a617227c444889d1b4e1cec3af85e92669235e46b94750a2e0f7c301930aa51f4a3c5115275894e1062907d50712164b726b9c469241d1cb6155873e8d03422c538448b937e0f9416b848b0a721a0451382b72a061c0439684e10a4628ac2268555113e2004444920714451cb61f282d70a720adca81871b14721c5438e8701122e4fec0ec872d14761d24392952f122a245c270852308aa15549f8889f114e0b9c44487eb144a1cfc39d82310d0a544405580d514451cc618087308d0326fc2458d730d02319417e823109c2148c22a8555113e200444482d707ca14e415b92a90e020d143d78a9f240e294a7eec64b0b311a0629191bb14fa138429184550aaa227c400853907ca1ebca2d8925124e29b452a82331fba1a0424e8357147e17d403a83a48d031d2c27085230aaa227c444889d1b4e1c0438a875f0d0218c437485e927161cec254950e9fbb1c74329849d0b6a3f743744d7389160b5c9fd84e7234e076469c87010e3a1c546b9872d18ca49d206ac1bf0386035293ad52f12ae046c53482330d0a294c93a82fd0156544293ac4550a4613842ab88a70fd6227c444889b184a050c25a92750e7d54be091810a8e5b0adc180872c9ae7122c0ec91a70e2a1c742738d390a4646ec29184e10aae227c444870105ae29f46b982ab0e7e1c843d78305279d35ce182872d8f5e0d14119919b04c605d4340872d0f45122e6b982b705ae122ca97530985f24c22a97c2fd2a5b08c41a14cb785fa0d0a245c48b27c632dc5185511843a551410d4cb78a4646ec561448ba7c6148c27085572a22173c1198a3b091628e43da865719aa1c043a68cb6891722746d3889b2262148c2a1870725ba1d2424582bf2a0d54462e782fd04660adc16b8523068a1ed48dd951115ad54a647a8ad6a7c70c043d793e2a5cb1ebca1b4d7388aa35cc9728a730a4654a451391bb14f954ae1188348aa531ebc27085230aaa227c44482d728b61c1c39f82ab29c30c141a352e5a5ca35ce5398d7328b6503a972c45525c953563a792a70f394b9653982d725ca148ca2d8a2711ea29f2a2dc7af05ae24944938a7b0a7e4edc3a7877b27a71c4c9e98776a5db11a497652e58a4613842ab889f111222746d385430e0e1cfc2e7823325ca54443a58b030ec6541c15f93f0a5cb0aac3d78305068935cea888a26937f53544df8a8897470b8ca7049bf937e2b146b98ba329212f7e3928bde9ae70b5c5d1815d024235cc09f4bdd85ae04fa5d1cba301d64b9454c4ba389c2148c0ae945b153245943838ace937f2b144df9491137e2e8c38091a7157926fe5d187070e0254a407c89bf159e4edc270852308aa155444d91311383480456849bf89c2148c17f815d137e27045ee93b717be1c9407082e70e9a11549f840e18242038489c552997461c1c0ae945b159d2e8e5d18d732a5103860ab808d01c154a60ae812105ae04fca48c0fd157935ce29c8abc974713842918ba328c203ac24985ff113a53d25d1cacf09c2148c17f85571ae60d5ca94810d0212148c2708557113e22242708ba30e521cec4a4894b0bd2519c531803929212e8e4df89c12a8e2e8aa94c89b2262057489c91f505ce4b74568535d879a4d741e553cd89c2148c9e653a581664e92a93c74927e15356a6a8a88aa4b0b7c52b552380be01f2a83cda70bfe14ac26e8707091e541c9915165889a0d648b28554a9ab28d4a6a8ac4aa3b1a7ca8dc7a50a2e54662188435070a11f2a71c51d22d2538aa74c22d0689538e34f83e2a9ab53a4a7184e10a56) (q (ReplayFast.packedGroup 6 0x1c945a748d1855614cc0b188c50f6215a425f943706521e7a462c3330a921d2c197873f11d2541c55e433389ba2af2197c72917bd0606009816302721d6c16b83e511de0a5c0c092ad066a34fc199857d0c7623141978f60918b058c16b8533118a18ec09f812507ca234411680a9007228f42f88fb9036e38da468d0a921420af480c43358b8207748d54333830223bc1168a62830314cc0b1875b05ae04fc091811507ca23bc14b834b06861ec417383330c764ab40c0824f0b82010c0c281d5066a17c484d90dd058240da19ac5491492552452941818eb60602199c16305ae14cc09f811511de0d2c3d8874b0686152417e8abd14ee4edc4e041819a7e098c2bf82fd0481004e09c88ef0eb60c4c0a083e507ce18ec19a818111a20cfc199832b06763bb489590ed211244143338c8d056e004c0eb82bd207d004e7e282690482006c00980791c7e06cc52548d183020c4c0a083e70c7604e4477875b07ca234416b8a0504d631840efc1df0ccd281616b834504d62814630ceed225528163ad85bd0cc2409c2c2808b279a0bf496548d182723bb4189813902820f9c31d833503020ce41a083e511de0cc4468826b21fe439c2e782bd03aa40ea468c75b0cce1eec135826703ae16f433090270c3e1e943e5821683030cd4189814107ce18ec09c88ef0eb60f9414b82d703020cfc19590e9213a44020c0c2d7062605041f39469062623bc09c814107ce0cd43ad82d70f760cc41a085cf07ca0a5c380863b0a564cd40b9874b0ebe23e4612936114ea54bc39988d1049e17040c082a30e3e04442c98cb891a305cc69f85810122028ca978733226e00a40c982a6866b0c4c0a083e70c7604e447783e511a228147768f671dda28147af8335065a3bb4502875b0cce076c6304eed8e0e2aea630cf331e820af47764a058eb60a5c7b082d7065a2812468c139062605041f388d115761c1c94f8c6114c20774135529f85b22982468c31302820f9c09c82d70e0218ec2a48c6104422aec22b811b0e96541c46886bf0be2292a8b0c1d119a9318631d852b25ea0d0a5b2c5bf169701143ee4297991a521a14ac5f1224504e61f285390272058c27294a903c247f43b387b1086e1c041ab85bf052e502419e813f23264d3c09283b7076a02a45b281230e0223bc1f2874b052a18c415b94fd0e2a07ac0b98b4b18c222b25a5cb4b265e2e6a14bc4e523fa1d9c2df83570e02058c0f0843729521ec429c88ef07ca0b5c09f9193269e04948d480a920820a5c5b2c63b0e960a5214bc76706ae0b9c2958ab315a245849cc92dc852b14ac1fb929f0ebd066614b829509a904e6189814107ce18ec0cc82d707ca23bca66813921d23d841959101213a469c5b2860d2245427612482bb213904e63ad8539252a198430f86210b0a409c33384810272022c28e812b2012545aa7ec53904b253f2a8bcf651e0a1ab47ad54cd83320b5c189814107ce14e41f2950328d31c0431d852b25ea4f4c1a2545b8e661e8a9e9c22d14c14bd617392f506021d2c3af88f9184a4d8453a53a18e9648d49d052f5a7a623e497a53d3a2624b7456553cda0a642ec35690b49a3b347496e500983c6199a349c4bb0a390666189814107ce066419f833d065a0adc3494a0584923cbc79e82bb1e211a4e53a8a4b044e0bd477b4199862605041f382d70eb623bc3dd869306620d0431d875b0f760f9429c950309021c0438e87152012298499a812b013a028c3ad87bb0c7614ac3a5875f11f2240c612887126c229d40b9854f0a7212041f2952f08ae0fdc1fa835707a60f540ec84990a3a11f425e87570f1a10b45028198a66b07ac1279014a013153c3ad90270cc21d5c31086230f4a1474399812304824024965ca750562292a804ca4b044e402294ac5b90b761272646c57f0b1a1982349c2d7062605041f3863b0a7223bc295875b07ca04fc28c95030e021c7438a8c8d0146251c4a191670e96115c3af890310e20fd41fb83d506ae2ac40ec8693071a545a820c22d0685323629c95030e2a1c7409f81250246146c33380a9002a005c021919327f6098c25f847d04820c043d28693183e3d3a477c31302821a8c24581630a661ee49a2940b29520b5c09f8115249e0aac03f92950e524104477823306920b9c18284918a561524248870715862abc54a92050e920f5403a890b191a21a2248c1070e525134295873f11ce23a461285ff029602cc24848ef86260504351848b02c64d143dc94a90a6615a425f82d7027e146c92782ab252a18dc4775041a89a29248208a4291df51344778bb78e0e297a5d5c707020e1ca49658b8c91df1ca439f88e711de44c44319205147a2eac4768bb6a52b0c4c0a086a30916058c3dc93450a6615aca5482d7249e0adca2684372816531c5398a6d281a29c2927c231069548d62a4929489232abc91a8a92891726fc24583e71466124451c82dd0a7e1ed4270852308aa155444d9131266a28ec392874d24024fc49278a26892303ac22a8caf01fa28c21f3c3e7279a124246bc43b292d1dee3d788d689230f9c24589bf0ef62b24083854901d60bd408d89b115961d34900890b122203f42ff8809284e2aec0a58527264602cc24883d327a62ac29c5d42724922aea3bdc54902361d2c07e8abb2a0e51a21f3c48b137e1dec1f3938b0a4623d4a2d8a7ca717) (ReplayFast.packedGroup 6 0x40664628a9f00ea38aa7e3c5491492291c5298f4988fe149c7a44fc58a66058c5678ac10f724d14a05856b153a2adc21b83d501660dfc20c8877100223b45284f5f949a183482e4f4982361d341ea92e3260d3c8e3d8816305ae50da446c86711193bb62fa8d1c9cb73dac1b94d1f82c60b743db834a9a3b1c943a682f9250d32fe2be91b097b74f4c158831302820f9c55d8bdb159632fc9978a74997f0be43a69307121e2354486880102361524485932308ae0bf452585f1044e23b435f906520c62a5c1f483b520c12f6e4d88bda99730f0c30642cd824609020b6c16b02da0b3265bcb3d284932367e38264991715f42bf8758989f14e424e91a7252a4d3a5edc01315910cde29c82d701fa540a158c013056203f429c84e5066e058ca5483e524321ec43dc8acf03c210dc8fe87670b7e464c1bb91a9056e29ec56b8ab705ea2f6a5efc4e523fa4b443b3433787ca2f7c07e816329520cdc272854b0a72120409f91930a3608b489a4bdf81fa0f942728163243252a43d887b9159e078421b853923fa1d9c2df8a6705b20d0c173934f23522b5c55b8bdb81664b0a5eac3b722de0dda5dbc12d0a390ac607e82b097672ecc882832b1ecd2ece19f832d1e812d9e35490b089230e246a043f78c4607321f9c3f309de0fda158c2b100260b5c2488ac90e36218419f87728c6f0be417a8bda8923004c29c83e5252a2b2438d9303269e1272158c53900260f941584365a7264d82158c2d703be2b2214ac5ef2229077e38d95028027004c31b8365092214cc0b18707056218ec35181df16ce0adc5ea87b1280a183414a8a4896cf18ec0b185330d462ecc3d88b67280a18325d9c2d7176608b45db41df8a66058c38382b10d461d6c1f2866703be095c15b8bd50f625014306807f149217c47de8e3b036608b483f4bd58e0e18ec5248ac314e6115c11385f1240a499c35f41df85621a8c1f2875b0cce0b6464681630e022f543d8834b068e077c1808c8a97ab1a8c1f2875b0cce0b641168bb382c61c1c31d834305ce2ecc39c8ac325ba243c46a8a4908ae089c35f4bb38e0e18ec5d992dd121e23545248457044e2ef62f886be97671c1c5d9845728e11e863d0890097570d2c1a183010f752d1e1da9278940b064c154463780260d942488b4702c650fc29582b10c7618dc5d58b4702c60ac431d80eb1ece0cf47818a051767089c5c64bab968e058c158863b1ebe0ac45a382d701d62ecc3d88baa9767058c7b34bab8d460f943ad866702c618ec295904105ce34745028ac2968f058c15886a30eb60f948b68297255a09845a34b678f6250147bc9122968f18ec0758f491d763d5c2f785f1065e28163a58cbe893f1374924449186ca004c158863b01d61d2c65f8aba8917413c85b86af215d0d9607e8012865f00dc2d783650812203489742fb8b0a1982158c0fd05f62f7c15880fd06260504245849f05f60aac299816301d60f9412b82b7065e1ec4a028fc50c1a4e0c893910f00fe38fc0dd839b16cd0bee07e82b10556127c1898141091614cc0b187b9268a502c24882d904660d247b382b7060a0bea278cdc11cb63c1217dc2e70e0e01fca6382fb1491124607e8bb70626050424587b902c6127c7b342fb82361242158c0fd06260504245816305f60b644778bdf06260504245816305f60b64477849f09e2281415888d114ed281618981410916058c16c8a4d11df1ee4428c23306950bee17d8a6289e30c4c0a0848b02c63c8a24fc3130282122c0b182d704b63bb407e825b05ae0c4c0a0848b02c603ac278849f10a10cbe19793531579127e295822d06660d0c1738abd093e2b42468c22d196d21462a4874b177a046c5d9463785f23472278c25b05f70b5c18981410916058c3dc924e83032b0c529905d153d04e637b8758824b02cc20c40138a561d6c1f288ef0272004c0b18533030218dc31d82d7027e048c27882b7024a214480c83e50eb623bc0b1853305ae04fc09184f1056e14ac31d812510a223443838bd505f6183427491a90ace10dc5618aaf0e92522a17dc707056e058c7b0832d14e62b0c52482fb0be243da468c2ab2256281419e82272105214664681e710a104960b1875b0cce40643ad8667056e0aac2998163027e049409181150152003c021803904d209042bf85870c0e066c7b088d1067a1c1c4568bab168d234668f8a0489e314cc0b182d7027e04941f2826b008613c43d88cb9069513c60b182d70c7609ac1f2875b11de234462781dd06860b9c7af87071586292439285f108ae089c2784c4f976e313a68ec7491a3940663d88f60989f18ec7af48c595860d6454f46378026058c2998139189e0aac16b813f022a146c15b88c50f6215a425f863698c305bc13448c591de2f7c4624c4f8302004c0b18533027223bc16b813f022a313c6308eed8f625382630c5490e9609ac0ee8bbd17670be45d94c4f98c214cc0b182d7027e0454477834b06861ec4173874b04ce08dc5268eed1e461c1c3ae883d189d3bb615882fd14ed2ece5de920f176532e60ee80a898c30f943ad88ef02c60b5c13588d11ebe2f7e3838abc91a3079c33341818026058c299813911de14ac3ad83e50e020a5c16b813f022a146c0c082ab056e4ab4468863b1ec20cf4196816306921ec450285f11ead28164e0874b1b12137452449c18e52))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc43b82af14f6222c56b855f249a2adc54e811b05d602cc9ca939e91171c944458fff1582149c23f846b0e4a152408d88e5215e02ac1e992f091171c944458fffa6a22ada445cfbb0e2a139407e90b708d625444a9925311ca0404055917b0d0a10c243bc1190a66222c56b855f249a2adc54e939f10ee20049328a50911721b408c888a9aab07ac31883f4911750cc431c22314a10d6e0a4932b27450d3e399830b254d05b624788830bfe218c47491f8823321b40b6835b02321c1c445834f1579222e3838533249a2b0c17988d3122621348e7822314910466436888b02323ffa58dc5f10e791cfe58d873e911721b40b68533249a0464445435ba0560d6c4368d551fff0bac4388ab304525312316c62d07c535561ad816d10da14cc926888b8a560b44438927115710d6e815811982da21b4295811b05d6470447c8c2508560f4c08c814682db21b49db816d152a222c299835a990302bc3e3435b85d60b440c091d5108e2a7c191855f04522a620b6d44d02da0d6c3838871155d0d6e295835b238105b6a26816c91a70bcc96e416d88a214ac299854902360bac1688fff02da18c431d8a5f157a0b7c2af846b045e1a445618d550dd64b7496090af0bd2243425983e910020e7a445ca9310e302cc1ea852b0a92046c175874b028e49e43fd84ab10d12196444932886b705b416882eb0236114429588f912062414612842b10ca21346d1814707d20c8c25980c707410d3e11482eb298905b63a582d105d6046c228852b0eca23e44818c25107210ac438814502da0b2c1a783d707b2040c08281c707e6207c1ad87cc90db2a34295888b151218ec6408a8508fe1c1c4369267150521b62998a8d11162a244368c81150a13a423385650f7a1c1c23f863b0a564e8434f88d299032a344458a890c76115c2958c8115060f54059946911f221cc93a923499032a344458a8910da4fec24084e90c7614ac495892f08ce45343de924f14d651a49f5936091a70f4c1ea8a8308ce4e3a436ca8d11162a2431d84570a5629fc27185ef276e2a148fb83590e0e32044368a831efa4b4c1be84b309f60f4c3fe88d326d94ede1f293d29117222c54653a3887e10629cfc45107aa4e7a445c52b0a66152408d874b27464934547872505f24b7496088e5122212ac059888b2a762a0a9d1c74b023614ac299854914fe11449db8a8f0abe2a0c1ea80b306fe106443a887b274621a29dbc53307ca0be496e890b03022a1407e93b6a8d31d2c815875e850b0a1426a51fd89ca47f2a1fc4e9070a119c1e4517b87be45ec2cc48e186a62382a1bc7b328a14cee4358da7267550269d6804507914fe63f180d2a7a703f49e6c533276f13948c98bdea733119c1c284e927f252fa9b5c5bb0b620f1a9acc2e514ad4d26463867e8e8b2224400874526b20e7a99ac22904462e625cfc223173d4c7e399830b0f494bd6399830b279d4b8e04e9136a54f1eb49e752a58d221baa94fc0ab0cda45628c3d18701a5157e3d6868d08d6502c2af8564a4f315241ea80b3087e52140a184a724df21a43fd526787aa4e82927c7330a66152c952838508ce044489b856522ce0f8428e878d085949363d69228823302ac8aa41178e660c2c3d1405580aa045c08c87d18fa21fcc076520f8e520abc39f450f80262a1c84d811b241e298416f850f14ea0abc083924d159214fc8588ac50452490a926c013150e143c84eca7515630abc6f1450f94c20b7c9078013213605041f287330616143c29f874f21621e94562869f156210f484e4c858b621812287c2df150e2b243cf852b05a21d2c283851b0a1e03ac07e8abb27161c1c6425249855e041c335520f80262a1c90782b31495483e5438acb2866472e1118a4aa3630f5499150ff85c614fc87f51ab8ef24c7c8a0516f81fa42da69fc26b0b7234fa882c7070ec543fe3d392a723951c4e38c8713239942de38e91a48f3f1e7c92687a4a1631d3c3d39450a15f1d349718d48a13b059423c8f38a1370bac5434491a26e1242841c511086941860bf819aa0bb16042c4860685f715ec17d504f8b12164c39b93c49a0f164c2c783551a0d40fe2c085890c0940de8b0822d2692087a2c5c5830b16181a5edc4350d9e10ba427c87d110644c44379307056313e41f841818a92046c3a595068027004c1588bdb030240dc3db8163243213a43518f79109d40ee03a8a48a06f004c1588bdb03021a8c299816307ca2b0481b87b1280a2a749c1860d1e9140de00982b117b60604299816315ae40dc8d48ab708ae02cc17c92c2a06f004c1588bdb15820604351816307ca2a742f78359270618347a3501980ea38a27e2c359089e17bc26e854902361d34983890b121a243c48893231002235440483d3073e0e941be84b323b2052a7afc04b26d53d262f7926e8303058c1f28f491f8a0b7490c87b709d2396c7af83e505ba1edc0b1921909d2396c299856b09ae502c36f86e50ee61ddc38087470a361d3c09f818101d61c9412d834705ce3f1c983890b121a17fc44494250e7617d454a4fc58a66058c56787b9268a15ac54e8a5100fe1b942fa80751c753d26299816307ca3f1416e92190f6e347c1a484bf09ae13a415582e71cb63d247afcabd1ebe2a627a4c3e51cb615aca058eed0e9e1ddc362879c9ddb01fc2a48fc720323bb454a8f491525) (ReplayFast.packedGroup 6 0x21e18989451282426c08d882b284e2aec2948707238223e44818c25085622146d181472716123c0818105010e00d43e8482b80262a94189909b01fa062c54b830b149601fc03a8db690530b4494b4703a38e499a30ac2df14c50b263a591c10856368c165814705921d943818615020602144148238893f2134191427d84520c8a02ac7070a52137423f85490e520abc1778107241e03fc9a988e7069a00d4612882b110e44fc0a4827d00a90d761ae88d31216369c24f8fd78a5219ae38391c0893f0d743be8313093e4b241688df90566292224fc35d11a62444404877d0aa619ac24f81e108d6004c5508ce38236338a335c55306261ef4a54849f80262a8a1aec66b25423f5c238940703c21eb4a26895912aa2b0c54f85290e0e046c17591c111f2240c612842b110a368c0a38087093e123c081810506ba1f428a1c0a714d13f5e335852f06263f5c3de856b08c62b449ac8ab89faf4d4495093490a521c1c7eb924d24f22ac48a18a6ca4f3118c08d82eb05a22ac493a8a70a49b4d449a485290e0e3f5c950852f24f2159c25e811b05d6470492688f907ba10bc61280ab028d49e6294870708c6046c16892789faf046c7eb933ca6932af408d82d11fae4d229cacab114e54db62d7837a9faf1a7c7eb524da49a4db29a4d349155d4db618582eb1e71450e22e85ef1ea6450c7a65359816608a408d82eb05a2351a9a8c1e107fe34ca9a4c22901660bac6a35279a67a08a41759278a67b2acc05982eb23824fac0a35329811e0f8a913c229064919ae8fb866b21ff0acc522466ba3ee046c17582d121fe19ac4248889244e1c043838fbb154547c68f881448abf157c346846b0a0a141c21684cf0f394c2e8e6931ea5e3138493352d38a52127a964c1e1295211c43de52b9863e1cf2248c18b013e124294fc52923812d8e5b18c230bea2dc25b1c5f10bde2d8a93fc2d124f31d2ca6187629faf14bc2318fd7259d49d611480b31a8d49c642591e311fb116c7e44491a7f6124407b48318e52041c13d883123c6202493848658642212443288fc91e3483c47388f1184a478c938d13f09e6155a933c5250aad498e44c880ea4af1494927c4e1282523ce93188f2940b1ccc502524d889611745495227894a4ca28e7d1cf0cd547e634f931e905320a40e351f78aa6004a8f3c6910dd1473e4248865894a21923a2c5ef09c622243a284b124213bb62278eeca30b0abc53d50ff85d64912867c11b05d6422a857c2b304460c927ffc43b25913f1e27082af27f93df611285f1230921be1ac886e9ddb149c1ac85ef02d922461ea93a291171cec35e86bf0e4e1c8c441c63511224d22437c4dd0a4e123a436c74f21fd0ac643e8883226221bc1588782907f1cd495c435b81660f541ad47f984462e3a2f2c1d519a9143e2f889be895708942f882b325210dce2dd837282db138c0b643f185ca42c2199c359219d046629591c08027004c287811907e221b425587f906660abc98c8925124e47ec52a4333907e1ea43a79319066608a42f2943d015602cc0838a7124ae29b2199c33314ee479c394922726c120fe3a79269126624c487f47f9823212ac43683f1071e1ea43a783e511160abc3fc931914ee29cc17191e71cb61c6441f488b9efa222c4a5894923f6298a3fcd3190ff1222e299855f05d6046c98c87f9020e19ac98582cf216229723fcc74f124a249c87f44ab90da0fc408c8eed05d6222c3fc82b314a64b042558a490a4e290c7ff8fc68ff31fe4a198fc58452088c52647f985d6046c5618ad109ba08a43fc85f114a5222e9348a9f152a1c9423f852711ca222c05580b307a62a4c348846b08613bb622884e310da0fc42a4811b1dda3f141598a531a924b04485890d121e12ac25985ff100223548e78abd045217bc35f839f07d20fb485751cf89c6149c1ac848f0e720e7a7e2c45109c63df45688abd0e4a3524960943306b2239448684b3018e4cf27bec2291ef93bb61f882eb08a20e3c43681190a660f943d98fc505c6396c77682b31f8d3bb6271838f1dd93f163d982eb023611ac2b290f5097a1a4421980ab03f6051c37688030cae244c6a48a689e930f5405993a287e30464497892b07e22a3c8fd8a56907f3d2441f860487e304643928fc5150602cc21f886d150a0fc453f926915120be494e43f18a4e10fc1ea8359273e21d443583f09f8b21b4542847f0a4e3f1453f8fff8e4a152408d82f90e9a239498380ab121645541e988689f8b21b454281191ffe2a2417c8fc49fff0f9493487b308d629fc8a68451150a0d6488593591cb5222e2a4811b215d21de392913120524a7c3c3486da63604662a4886d023221dc567845711163ffc56091f7156e0f5405991cf055e29ec08d82eb028e1fec3ff932310f21d1c93f9452a3ef45ec11492910bca17bc055925715393ffe436811910ee3ffc8bd8ab701662b3c8e7c2290bcb046c17585e5028d3ffe08c886d1ffe45ee1598a509fff1394240888b10da046443b8acf045225444a98fff27f6493c53d810728793ffe436811910ee2b3c1148a9d1efb17bc948488b90da046443b8acf08ae14cc56b87bd0e4a0bcc7be8ab711163ffc85bc4e908ce15927ffcac10e4a3df455b8fc51539222e8a6846711153df622b80b32539222e69983571f761c0454e8f7d121a352243bc86d0232)) (q (ReplayFast.packedGroup 6 0x4eac537924b15550df6538924b156d0dc6270845f0ab6226c6129361113e222444e8da710e6046c292874b06e21d7c31d8aa10166050c25984b51cca10721b8c4e10e021c1c1b893ab15460ce4537437194e22abc19cc2b7066d01ce71989b109c2117c2ad889b184a4d8408d889f100222241f2831306720f7434f846106e229ec53685ef00e6050c055843506fa0e8c03a8a3e80e712cc25a83a3073e1cec3a1807500e616ac38382b510660d9a1b8c3390d3e11841ee840d02360c14270845f0ab6228446a889f1002222444e8da711363094399931f0f460cfc1a08c83028602ac21a821d06fa0e2c0b8807f0c1a3de429a8f79015a1d1c22f83e50efa138429283710e761d7c25487270c6218cc91a922107b6031c465867f0d79320e399845f09c2040425984b522f60a9c7bc81950e760dc429aca9d22a229421b8c7010a7a1384383837107460e7c03a8357149203f424e43718a7a24cc54a91f301fa0dc219cc55306720e3c23d8e630bde138422f855b1142235444f88011112226c4398c250a7a02cc1bf904324ca320c20e839f07a612d41ab873b08161c043188131093a1afc97f8a508673138422f855b113630949b0811b113e222444e8da710e60ce45388a7b14da02cc292874b028612cc25a841d1cca1c04383853514e5399691e873a8673046c270845f0ab6226c6128339028602cc731c0a714b90ce6399830509c2117c2ad889b10e6154c259833908f62a4c059841d0cda1e8c1a0860d14863de49354339896a138422f855b113e222419c8ab7148e17c439d87010e0e14d45574339860a1ccc08084b50966046c270845f0ab6227c444889b10e6153c0a080b321161074336931f0f46144c19f834106720a9c0c993b726f229441138e65075a398a9bcc5130a9e4de41d6938aa76f027c062538b9cca029c51e4e65844e17c47325379a7164bfc731905704060af480652ff844e1ab452487070e7538ce719844908b62acc34f8461153138ce270855b11363094719889f10021a7c230811b07ba1a7c54c9379028602ac21a837d25fd4de625992ffa6f229328a8c075074511861ee8461271d38ce270855b2a0a0c0439984e10ab6226c612811b1296252455980b302860adc08082a70546064c11d92fe8d1314fc32a83dd08ca454434481351c663dac945537980ea17d41d1446f8caa112427087ff184a4de443c87e7113619b40698555044213bc376904308de2a7a9d5c4490a46155444d8c2510e64e829d1c69f28b54e861ea939581664d8a9c5c13103154d662248ab6a6a34d442679358a6f31ffc6128879113652829acc68d28754d461ee846527554d2623292cea67b0b8c38d80fd189e1dca99cd4db14f94cd67168fb103423fd2968c74f263d48ee91d8492a593061c3368218a54f0e2c26a5297a846181a948c74d23094a1e1608ee6a4f717c493d52798b761f72938cebf033a3b62928c701241d493601792438b5244ba908c5a902f50c7e18f9210a39f004c52d51c7913220628d0c49925a247ba8c3c01316dd46163929286a2fb201c897517b82ea05c4154513f83fe4c7a84ecfe50d79426e0098a90a0531c6c8fe4fc7834e53fa502c11114093bb607b91a69b133d543ca8f3897c717c411286bc97b33dac3ee4bd18e3649420efc53703bd218607e871b189e21825e7c5b50c0d2f2e032819a975716ec2dc91e8973f21ec4018142969b06ec75f4ab18e92210a4a2c90d11121cea4a0d2dd167a4b4a478c2e7059e0d0a473c0672341237e37187c490ef1c943a48876910b0adc5d5487781fe493c1f58d8890cb016c014486389ba4fb241cc7071dd920c629593388ec31e843b0482b89c64de21c9c4dd0e0e4a62043c10714f5015602a8393230a0e4c043805510564cbc5a6482b90560e4c04382f300aa088c192890722fa211408385f520522f2c43b80b317a120ae1c9808700aa20ac1598055010e0e4c41582f304460c94483884510961294083913123c62f64a15930690572d347108b92872701548bd83932866021a1c9c05522f60e4c04380552582129499a8d1d14a24d142fa8a9c872701548bd808705e61df418987bf1e86015479282891db229440d48ac909c23472043c05502360e4c0438be3055e2e7c2764087872601548c282eb105630944228325010e0c4c15c93350f5a3c921c9c39305660154528439380aa2b5c043805510624a44399830b254e0e4a418c733010e015418592a726691c361ff938289db0bbc083924287272b3c2f88a50810f01545648087072512de01c8cd48727138402a8549230a0bac41587fd184a200c444882f108a226c192913b0ab6155c276852310721ca4083883111e21d0c13f84b70de6167c35b81a90baa0e4c38688df0bf120e65d380a7179d20ae08d913f14f5021e02a8ad700aa45ec043805505d6046c56085211146218c192408781fa021a1aed187028d021e1ae82cf062614e409f851b010d0d7602a917b09c20154175886506421c048d3927115390156189835d00aa1df43df88d31222478c97882d11e6a1f4616f8a608f3f473c19042c995620b22043c73306161e7a02ac08706ba427416484e124ce226c6128fc700aa44fc1679395022a14e4915437186e21272043c26d06ba0b240438aca85931384933889d1b4e226c41c8c250a4a046c17582d10591) (q (ReplayFast.packedGroup 6 0x10f494e54b59e8652d478b54c383ca46da247c48f06cd52de06f80eca96306840d98fd8a9434d7423e548b9c3e0e6c8685485804a005c0544023804600540545469900e05f2a1dc6ad0d6644a2961c43d25852db65ba8b7116e62db443f8b76a8570bec045541389c252c29fec90926f352dc0695363a6c64de2384c7090e754fb69f6907f0d5641e29f6c6af0d5a44529f5c11b020e0bd40a540e1826203829efc59d0b9a0e7435885f8a7af16840b483632797214c40953bf894a12cc1d14bdd82ba048429c80fd17b94ede2a8812111151d0e3a193b389c2156a9c5c8732262106a9c3c7b129514de67558eaf037e3ae29b8c12102ad4d8e9b181b503623c7a9b1cefd03723bca9afc74f0a621ea43ba427f8e5609fa98ec22f0d0a1ba2911c873184a4e52462c5450a464e12253c8c51559104e253841310d1488639987a48837107420d84b1263946ae2d8860a8f13057c9a244fd8892116444d91ab2441107e0a48147096612d427d84fd083e488c3c453598a66058c2b4535782be44e29a8c39b06c5491617492449037206c133533982360bac0a35325a3e64c2a092c2eb02494a0e08d874d2506156a982c2f905d6300222cc873184a1162910c5590ab613bc91052ff8a4a1562979c0b3184a21cc67b82e70f4619b49af52d98892049667b889b02494b5603980a714c9477e3d491dea0870c14821446f89b211ba7cac4db1f29363e3648d8ea58f112c9b851d981924762700c3531c01481e2719206a51f14fc99244f5888a13d2697c52b1a5d49ae9ab87a2a47b12c43c44c81815a3202673c11b226230943a68ce6a46b46ec56a5183a6c229e2279d0f321e21a948774125816611248c1855b09e613bc250814726560492910c4a5173d46ae2798558973f02cc5cf841a893f127c45351838892156467b889aa2f71a7421a4ce5984a44c43c2878709fa33923b2c7490ec94546156832499d71e1c2588ceaa287478c933508b8e921e12628c5250a423142821c7af27bd398e9c389109c6716fc2054cf790e630940598149028e12cc963469b8e9e4c7c389869b2355320e2ef873698c3121c12048ed808a4bca301c60311d92ef6383875e91db18042cc48cb8e0e20ca445c483277d215e292876490670acc58d481ba5aa098a3a1d2d911351a3634687c48e5b05d4a78468982ea3182340c3dd086119fe9d9853588be156a24dc74b0a4a499c40d8764891f1fcc42b446f8a42123a1f3c487090a09021a2c14102c901ce0a0855302ca13842a98141062601cc35183e7068a1c94710846f14de4f2455587b505f22394984891123c608c417e855b019641aa237c535093611ba29ac46f00e61ed41a28e2109c2249c492868902360be4340446f868a11bc9e493bd158111be3be84e101fa062c9e48535153a244422d91e30ab50dc61ee93d6868b154c189814100e61a8c1f384e106e20b743da867f155a256c4ab86550d121dcc55c8701089202cc08d855b08de051c0a1889f04620b9c25a88890e5a0d1233fc9b106e3154c189814100e61a8c1f384e106e22ab45559267113630949f1936114dd12a69b08a7c86e30dc48a1437d889202cc4398c2509fa13e49b1437186fa01cc3d7935109c20dc407e818b0952499c44d8c250f5e4d84493892529a912a62708a7b156e021c9ac8a9d0e5213d49b0449ba60a01ca1bed3e300e7126c0398ad11c4229dc2a9837d0cfe12a49de8abc8cff2b449e48ace8c67388456b449b80e6138424d94a50ab6226c61293610c66503c5378523267118ce270849b294a156c44d913105ae01cc2a986330f7620cc29a46338936232c039849b09c252942ad889b226219fc290874323761384a52855b113644c433f8521113a17fc247834d1142235444f8889155a255408d93ab0c66089c2f8888a8e8701cc24d94a509c2156c44d91310cfe148416b87010e8646ec380807309365294270855b113644c433f852105fa0f6c15b88a111aa227c400855319ee2ab44ab811b27562ae43198a69044e17c447691830d7a2a7c336838512c64a3ca8848cb8e360ce205dc0bb251d126e16b807309c2154c24d875b0a4a499c3dd889b184a4d8422f8833281e4ce2419c525056e0bf41a2822d2795126e03984e10936117c2ad889b184a44c49b0930914f9126e03984e108be156c44d91310a6a126c38d837186260dc224dc31309360dc23a1c4e10ab6228446a822106821dcc3198631177919fe9848ac28c6746ec5294535a6122b5a254c71b093714f407e849d056e0b5c13580a723351186267806c88b302cc9af4371814e173a19bd137054d01ce270855300e60dc4a52855b1136229c61287eb26c20df41828277066e29ec34f87332a3602ac29a8a50866f1384a52855b113630949b083050aa60df444e85250936154c27094a50ab6227444d8c250a4a12a425a81011b4e1d2c1be9361114e1fac08d814705ce118431981810c761d7c380867f14e603f419b91a705561164536467f8e6645ec15b83db06720a9c49f8a5f00ca02ec8c180288c67291429ac22701a512a61be9361023605140a182e7093702ac230437d862605041be44619b4e1d2c2308a6f0d3e060431d951b14e61d7c25f849a88c31ccca8e43db81ea54ba1b8c0730626154c0a0837106fb0f9c55343718236138422f855b113630949b0837106fa) (ReplayFast.packedGroup 6 0x1286673928c84ff112c13f4405880a53fa20fd13110e619cc2258cea883708a4157890684ff0bcc13f4381a872376213fc673083602cc20f427b85a237e205bd177017a02dc3b840b194b226ac57a891f12464a8452d86a309d2295c2a585332352159c52e8437045202c4533956b14d22994577957714aa0abc394933b28f2297a058c2290a66159c21b891d1242296c2a9921514ca29a400987250ce62894977890d121e2224417887911aa514c8c586bd1f322f8c05580b1096612841c085ed0c6a45dc9b8810f05ce2954157920f04fe3e5c13d4af983fe07f49b84af7a47e1e12202c40523ad2bd69a28a6295e71c1c431929f11d12bbe02a8a24935729649508a5b15de352c27492190a661e2417f91a913562f0c5df8bbb17622e9c96180ab135b0c0c9b849ab82422bcc4d589ad2ac92bce29582ff1a9618ec5798bc1174a2ebc3a4872b1a252bce6a58a6914ba2bc639287490c7614ac6894aef89d2486495095d915f22bbc299934526b214ac8d48af715ea44843d88af115f65234993874915e6242c3838d18abb34a84aebc5532bab296c0098a6489ef13d443384f7275d574e186945aa7a316fc9e855d1878611f2ae7ced103723a9aae6cdf51bba06746e4535180624d42ae5cea7036a3b42ae4c1b31d4d571e0da8f72974f0bdc5d3520982ba0c0c90455c594aa041c51255c38b0e182a714c3591c51191e29b874f0c8d57062d886c10cc556fe30e86c70cc956f61da8608ab770ffc5a355b98b6a4d3aadbc4d505224182a56c5cd295956d62e681af295b17e4a56918eab67225433c55b18dce1f12ad7c0392a25230e01a88c2ab5b017403c55ab876e01eaad4c48d1e95569e0228377234e1f72015c6d90055569601f93a6ab473d9cad0cf5b0e723c92acfc38f00f51f5e24680350fad45461119150a96752cc863529f9b4e4a7a58cc4dd0e0e491458c920e99cb0bcc672441b9006244c3ff8879016619cc20d538f89d2119c9ee938e895f242c3fd874d095e368aacec69902f9566e1798ce524b55666273807ea8a31ed416d9450ab2f4b7c26a51dd85e6339c8ee431d85d60abc18e9360a7174e2c9e043f18a7e0fc227cc4e10e4a13e427793f0a89f116c3a1533d855e4912958c4dd24d71c1c39292b09b1b1aa43598d8c893b14fc38d80fd093a0b8c99e84070ee54106a27926a85ab0b5482055958f6e15aaac9c44525f1564629b851cab1f0e3c1ac845127063d129d0c43f27415036271870728194de69bc8558aac31a7cab0558d81fa4692313c5b90cc10f8e31383e2a8f3048429c80fd027e0b7ca3c84812952139469981e10f7a464c1ff878f2269562e3f4884aab13058c9c3556585ae0c0cab252978b6e4a5a14fc17502e20a7a9a8c5a126a100162e886190009561e5da91af231e15cc45d5335899212f426884c328460ec4304417782ee3dd40d7933482ef05dc0dd9334ab0b1c94a09558380e6004aac0c5b10cc155fe18780c30f4a145c28d843509a2056a91cc5290e0e48e2abed37d040e51728d1c5f1234537a62258de89bdf0abc6f7557b8f22087a79fcf3d0d4a3cfaabcc5cd0c2e4722abbc1211a994cee293863b10c61c1c99d88e892bf26bc02a895ea0d352bc52b50678a9e1e3404791730a393f4e83290690d4a419a662ccc513953e2e7c58fd2aaeb4ca428e4095812a04840625573a73a2292ab8c17102e60862a71c54f0f1a538a8b9d16908460f8a89ec5d922e6183286fd0df227a434c35290d4a1bf435c86f86b121c953e68518fa7033e3fb29fbc725128a4c229d4d3a906c5194632893f6a7c30dfc22280b327c11f2601787c929f155be01d9512aadb1d3c29f81210aa2057c90a87a9097212fc260879d013245daab5c67308961d2465e88cf0f0321cc898918b09621e02ab2c1610a665592ab4c4530ab1450e8a18902a88b1ee4a224d0f845a343aa95c3032a55559e3dc9406a8970c1c16b815d0242512cab2c13f01c303e40705563860605741a1483d8e9a046c17c883c869708b41a552fb89c24beaab0c4630d01557e299815f0ad14e2e9c5889aa9ab13849758d48a5070c24a6a45778aee48028efd2831c67339c44d4d9b82be477a41bc8370f49195623886550f6614c43bb87731b36145c71948c58876525c462889aa393472445d5295a52a12748f7840709ce4d3a631c483090a14442898c628e1f16ac387503ba0762a52a7dc61729f51f3e1f5839706c51c3e24688c30f9e1c3a3ebc6f301be1f5aaaec4c1051e554aaadd5591e4e0aec1638ee0969716d45a5555985760b0477155578bba554aaaac3c52545554e035819b00d21352aa8c6d90115552e8cc837aaa5307ec0fe9528a9c30ef4a70550daa1a44baaa4c0332a5d4fa600c93e8aa53545ca9485d901161b640f48218aa7700640088078aa530a3415c83292a5154be2d4837b100a46bc30b88baaa530a342ec83052a52529c1e1857f0c1554a614685d9065a0c1437694a70afe181aa8ec6a92a41546e35395208df71bd437d8268aa2f0a44a9c5505878a01fa247c48f01e1540e1df860ca9e316b4019912ea1e7067c897481990322084002c18d000a071a79fd0f31e7e158c88154e18b6a182aa6dc4e90ac9510e181944284ef0c1c13b4127824e054aa6ac10f299b030ca63c12102b553163d9940a88b302cc22c93f8a53b)))) (q (q (ReplayFast.packedGroup 6 0x156e04a844382ba26b2092c09502ba526204ac1250ab6253c04a892f1276110c4a3894b01664ce440189131a92046c175927500260b444a9895b0caa24da221c443105a4d0448b482d905a057c48b482d824a251a221c55b125e24ec221894b0166046c175844b04520d72221c9270ab6252c4978095129e049417482af0e5224ec22192271092222448b882d142a336c509898110c6135c8b1482d855e13a4aaf895b0a664edc0af878f05723c6a3b1c229055e0c92335d361124d0496335894f125e24ec2248743024919ae4a7892f0ab60254168874b06a24bc4416889d0e021c1c6d3895f19ea28222adc93b125e02544a7893313161384224855b0e86226c44e8c251b4e1d8c273893f0a4219ac092c12512e9262e4c5809492670254499898b8882251a4c0c72906a24cf44248889241e218c380895f140d24ce4a78095125e24ec499892692eb245c4a98cdb12b5257e273914a92673f74499884b23c611249d9493385d224cc8a8898a92670abc1748325267a1484a6a8223295e26741f889988ec7256c2a78733278a2f0c0808da3122d11061a8801706a6007c2748473224110663398af6812b253c4978419088224cc20c903f0ec633344af844119b602544b4c96f002627ea499c93b12961384223855b1296226c44f8c25226222246a4893312b625a425a8d970566246a4b4cda319b6245a445c5f5132114ee2f88980812b110429d8763083240fc666895f19b6153c3a7896f111652ec49d801f012a11ec0598e7692bf163c2c48a0f1276285435087c30ce64492220c4190ec61f144a5903f1276251c4998cf3088211ec88a43818e9615141ea83808ec710644978763129e252c49d895b1a9219cc486890f100221e446a8af512651d8e20c892f0ec6057c9a08cdb1f2e254c4a7894b127e249c168822919e61c1c15782e925711d8e00f893b004a03143b18f970b26160438f903f12a6253c48b894b127e02cc67987071cf51d8e81f87a9122e252c0598cf31cf91066497893b004a007c3b189330832257c06289690eb60fc405b49698f5a164c2c08f970e3e254c4a7893f122e1c1c0598e8292bf1eb479344198a6624ec2c7859308321ecc7cb8759276e257c4b48a01143a21c44b949698a66164c2c78759276e154c00b8027004a007c4b48a03002625d24b4c5330b26163c3ac93b712d225ac4bc91d512d925a62a98013126d257e29985930b1e1d649db84830a96341c053812b12bd1066299854b0906106466f94070256341a20cc93b06fe154c49b894f12b611141ea8d490026243c48b887902be557c20c84c1015645da46bc2ed24711d8e497893b0ec627bc4f484e1132a25a44d489f51a9224448f188d713c6029c4d149a993de336c4f982d10e960d4441687010e0e38b44f3499589c2433a3b1c9a90ec624ec26f88d7113e20041f28441002e007c23a807d132a499448d4995932a01d400549af821e531a3b1c93b135211044978025003e26bc500847511fa1d0c44e8aad1b4e1d8c5018cdb0f4e25ac06280b31cf11d8e3a582d10a4a1d8a4d7c93b1352110426f80a70ab6227c4d7880124ca28f23b1c7630e020d44500870713ee38b607e950e935338b44fd80a713514596ac583249c5b24ec1f2843908ea284400b85890b02007c305898f00fa17d403a8e2ca2c734e4503512180f20f227eec4e71a713e6638389d29f2f139469c414b8166052a57ac44b09c617bc1bf8af49e4f5274aaf4f0b89b24592731cf272ab23c2a20ec0b30e9a112c20e4e2785823c5a6f4c30529d1346673192009a271124a5d441d9006244c3ff88790ce60be491e841c94431d343a58a2099eb34bc49180a7126d33aea018f5a8f0b1d34339878499cb0d441aa853d0815337e2388cde91f70b443a58729055e23ea5f1c2ef105d21de383852509c221da5e1c551021e4f125e0c76f0cc12efe289850d09a92eee30985a90c7a46648eb467d8a1233d233dc67b0ae619f25d8c6531fb92ebe44c8820974f1ccc3e1459f8b3e0e6c4614afb839e31a257ad2c724d92bbe0f586c1115926ae6d68db1058236d2477c2d911dd24863a6930722c6528a48ed26709464b6a3c0cdcb034e3dc2337c6730f01106e2238673271504162f79184816f299c20d8105016e057c3db8a570f521ecc27a80b114ca29a453184e30cdd02de53380b708351c16260830326ad02de0af80b68cdf17bc178929089eb0abc53240b78a6215a42608923123e048405b4105820a295220dc41b02c628940828a6709ea154c53195d50f6649a4901847109ca4a3a27aca6509ea295232ac7a922a513d652b82af020e08a4a1e444384520bc420f925a8837299c0828a65144a2954ae284430f6e1ecc3d48a5714c6106c53444438aa629940098a5b0e5202c427185310ad6118c52e84f526c104165338105263229a2082c10514cd0e7e1bf84430ce6523c98741058a620e7c0828a570f6e058c16e935905fa575c2b59407016229941a484d7068e118c53185ef04420aac6f48a5c820b29942a9839f0026296c392891d12424c6c1718a5f0caa4b044728ce714c602ac05680b310ba233c1148a5d020a456c52c439f873e057c512439fa6822892082c105020612cc252845d0bde0e7c9fb93bf0d7a00c42d587050cdd241e2b19062905f046c3ec455f8f5a157a2f6cce51c4d) (q (ReplayFast.packedGroup 6 0xd046514ddb98c234040038cdd03ea341418a85150a26131c0fb815b192a130c28881f9086a345426290c51bb62b6c5848b13037219cc6868d1b0dc62c326edc0b32609318609a8ca28e1b0e3c1cd839d1a121c346854b69800e337471c80c71a2a084464a47f587362da22b7c2111a2908e628884c30ac611d45ed847c800f001c1378cfd090a09b46304007847220145da8007033e15ba2bac0cd1a1515be3fa81890ba2014c68a82131929092e3ae8a66847308e4240824a800f1204003824b8b5e16a4684868b1a21001e0038813100e08e687980331932063e0988ca2800f3414138819f0902001c125880504724afc0c78d0d0ade43cc01b802f1a120a9e8098c668473067c240800100a243cc9628c670b5e34348098d08800f3414138819f0fea3414138819f0aea0a9c67e8239000e0622153c4c50556131c0c382a707cd0d061a08d1a90cb00e42418487011a21926e3c477183e342a349c4b90d25365e2e894e7238e19e2611c45b08be308a689c48127b5341e145828d177d308622b845f184133d6282842c99e7153426184290a3933962b1847c8f9317443e44cdf871e4e9a139c61929fe09cc0e34c9d8e5e46d2649c39513292f0e2999404976714942709429262121be383886e97470e6c717427584ea0dea5b1c6d920112bde2ce85c711924c4c2fc4af58da6515a387c0350e1d12b6269955c882712b42094a2180624f5a50ac2eb23bd03fe29480fe932b00dc4ca48ef82c623ba3ebc5ab0fad1f3e2d387ce8c8716a43214a07a6062e8a502c5231e1526a62d789a893ef1874ae048c38b56230a4fac03d2a4527a629894c480ab1d6c02a49e7861628124e2c1e71939026e04d862c936726cc04a469baae25442170c2e10d35125e29b8496937b137491d40ff89ba03fa4ddc4831a0d26e62989436935b03f4a7e49a9806e0d9a4d3cf051e4a069476c49a588aa4ff24d1c5a3006651ca29ec53d0a721f724cac5af28be05f24c7c0450d16101ca4093a693173e740d78f6e93033d843528f5a92eb069c0d295cc92bf257c4ba8f8d03523ec24bac1a3033a41c24afcff51faa06d47ba495b92b6257c8a781bf037a37924afc95b1bba3f3c0e08fe292b7256c4af81a7035238324afc95b1bea06bc826495b834a06b40d58dfa928f52945628457154924fe6ed893f0d521ab47ab493f9dfe1a9477e493b80665432499cf651eaa1a9c7b049278afe4aaa462c69f2afd222e187869f01864104abf878b106d111e2238a12910b445488c86a522351cf6383873c90ef12fc8ca484989d24d62296c76704b614b232ac65513cd20b621d8523094612c42aa936523151eae0df81b91b8d19ae45387eb019d142e291850a8a7746f497f44ef88fe13644624095812a253a223c707140d05463a6812585ee4fc204ac44702a2049404a8013128e058cab38936888f054409280951276111c03984e102361ed465d89230a7e51440538747118a24da223c12500e605442778447004e164c12080950b1e00943d78f170a760b9c15d94b51e6a0b640e6453ba4620252277c12502a202549f1844792a6149447a895a82a305444a5437d85ae22120a8c93b105a111c092807309c214ec0a8811b028202541a98025003e4ecc44d889d113e30946738da711120314335895b0166324c27e837d275e488c3d587331ca2040425a84ef12a611ec6a08e650e0e24fa416c151128d14ee0a881250a76251c039905d1eb514ee0a8894b0be2263c49d81251296111c9d9889b184a4d84493893b024a252c22393b31136339c2f8899d1276111c39992f28a3f147c2f7888a8a3f14ec4f541519f2e164c2c0851f0e3e0544382c93f0e0e254a331ca090e0e286232ac70713e5147e04a87b7136202540b18533280a40fc7ad893b0b1e16243508f650a3e286c2f789f482a302540b185330a96163c2c98483004e16247b387b70f621a846838f6302a23c5412082b705fa0b544d3451f8ce6252a0a8c2d71e6608dc15d8bb3025a099a092c917024a025449d81510caa08c416b815d28fa057417f81210aa2120c6838a210a3e14e429e942706060d0c155895b0e4a198c4e28a1314060bdca7246638cc626f450382f724d5198e33182f7137621dc4dc46638e4a49ac9f8843b13ed195604a82dd0f6a143e0ae952a82a302543dc87052abd049604a8483024a152c2998163122e352c0908d070e0a4862092c9170b021624303809502a2336c32a830723ea0494013859305fe09041898351002e007c03c946708f6339460f850f21de444484b82bb134a0b64869450f96c6143c70046558b1e16042adc6610887029c3314151824a009c2c9809505fe09040ae81210aa224ec2c785890b02007c350904f0c0e066c0a882d7088614fca3093b7266e095c2ad876b067a005c00f8079115a26444ce86731bb5156e2c085890c0e24ec1a88017003e1dcc0f4807928ce11ec68990988887025417f82d7004e164c120815d024215442c784830b021eec683853d0cc2110c9b88349045a07c44d2901488870c0c04a4151812a16242c08607024a164c0ae81510f7634e438f95a282a3025417f8551024a413c0ae82dd0ab60d0c0a884428ab702541a882ff0aa2049482785810b12181c00f801700f2519c23d853f05ba4edc0cd858f0d4205741aa855b02a20d1c81b876b0815) (ReplayFast.packedGroup 6 0x6fc3598b5b066204bc633825316a10cc60238cf91a1a1acc0038cc1008605bc2418481090e130c25c805f005201f4050838f16ca0f1c57b86cf1a290ad66c785dd18c50a9e0238cf9000e33040b78b5f037e06940de8d0d19ba319c4328de5192909be64c82a5000e33041228cfd0a26096468b85030ef2299c003826f19810a9600389c51981092e0038cc1138a32640038cc10496093c68b8313054a33fc19882a71a12123428984810a061de456042a7800e33041278d17008e33e42428481090e3d7c34583e507fe344468585a50d6a191445e8835048209b415a81bf037a0a9c68643319a2e001c6608d010eba2714688424b9a0233f415d824a854b001c66085130a06091412c8cfd1a2e27143bc8d01000e33044e28d110eba299c137c4810fae34240538f5e84bb544caa782188497328c1988d04847333fc67e804719f213142638cdd054a06941378b44825f120426184b9079a0f3c1ff8f5e808f001c66081dd000e330419a812f1a2e08e40038cc1008e345c63384c30972466c12b81851a1233fc2db8d0d079a1ce40e187f48473001c6608239236e343211ccc99000e33048cd8d09091a04bc6338481098612e42f4839b079a2ea2097c007198205bc43280071982144c281823904c2345c0978c6904ba16f468087790496344211cc0071982077464c8c95047233fc0038cc10a2a144424084c3098e31a4637919b0b8234346848d17091a1ce45c481ad19ba07e421a81f51886056c0598b288473001c66082591a2e095c64c812f18d2466c2de8251048a34246888d0119fa1d743eb412f800e07746604007847204bc6868007193200ecab7954f192a33740d185cd00a6518c6c34007994615bc64a8033025e3434510800719ba068c2e6805328c605e2003c239000e33fc03f833b025e130c25c954f007e0f1c28a84c703ea056c5b48164944308e42b78c95006604bc6868cf9036a00e40bc8805176a533caa78cdc904b00fc93c477f8b46068c2e685f8825f08e40978d0b0e1b0f0c03f412f825e33e42b78575819632522b7d5af047104be09782390902404c68480370b5e0dec40787db101a1024ad784371a1214442618503085e078c688840b07d60d8ca8d838f1a2a1b346e34243871e01fa11ccc670472342c5108c670ade33e40fb8cdd034200bc2ba42398ade33e4633802f047207dc66e81a10ae908e62b78cf9000e33fc11c870d0ade33e43728243025e1dfc65188251a122f3c1c780a708f92f3e28a85110986131c4ca83e502ca11e40ad81fd08692096372851109860ed42da95bd08f6175c21a477f98ce068466e856f19f2090c28984c5218a1f0c68d470d98ce34341298d0d18ce00bc0dd8179101e225c2d1856f19f204bc3868d150b8e17e435281e31a211c362b78cf90486001c67f8515098e1c34651833b02ca07f40ad470d8ade33e46868c67005e06ec2bac179100a2ed4412456f98ce15d4633856f018e32522b7cc670e1a094c686856f0d960e3c121842708f515be633870d04a634341c7802f036605e44028bb51a2a3f1c66e80c70bba32542b7877f0d523442386cc67036600bc0bc80c7192a20145da82430e1a34345e78c610efe2e3e36594568eff343421b8c67005e06cc0bc8805176a090c0038cff0a26120468a8fc719ba346c032954d0dc22e1c144931f171e2e6c5cb85211a0a1dfca094c618d46515c68a8fc70d52337468d85411a211c360d9802f02f2031c64a880f112e20145da85a329da3454108816919b9090e121870d18cd2f3e1f283ff132a34225b4c5631a351c3667c870d0ae915be2d886d70c11090e63382430add1c363868d1a848700bc35182431a2216a45b48d0d037605e440788971a361b443738d151a16171ca7b4b698a0612e437186e50ac915be68d870d18ce00bc2b781791a1620145da88251443032464a482583fe07dc68a94ff19b91c362b18ca28adf319c26184b9037606846868cdd0c1a17745e783c8868316d41e4425389021c32097ca3d0682346c129812f0dc608d21a0cd0d034606ec66e93d518cd09561cd8a2084a704bc003823919fd090e28184b90dba4f9a11cc33b194504be0038cff19f208e409782551a2d04be67c85ad0472001c67f83410486094c0da819d036633f464c8d0d19ba319c379803301be54e41bd826d025d0d062d6800719fe05ec40587f304a632640198341048633f21a0ccff04a652dc64c42398472321c6864239847233740ce8a3c847334040038cff147a06cc63395390512341418b82b714ad001e0038cdd18c20d0467c81b104722da440388250add0cc61988d1a8adf328c67c8de5192a15bc68d4de5818e032c6338d0b1bb700e402f840e8adf08342ee8d0119f20c6c0b88513090a120c262822b0d4615bc2d885990c3a34543d286af1a16158c6808cf90636121424184810b9e45043dd456f99f2340418d822b1a221aa42b74b69868233e40d8817902f62da42d48d1084730d0467c81b118c2340418d8d0d0b4605ec40388250472474468842398472328a5b4c481006e376a11cc4810d162da46338d0d1a12001c66e817110ca04c464c8de5071e0e5468584030472346a6f2c34119f206c42d1817b101a10240038cdd02e212142418e391186345468b85e127692da6686834119f212045b4839b1bb71a2c68443419bb6))) (q (ReplayFast.packedGroup 6 0x20f408d84af046e20ec16581c503d60274098812b014605bc89b80e9107e2384014917109aa064c10c872111c921d65f88c17182a2fec08d874d0a560f5443a5265862209b435490eb0426083c1048e6f1fda408c02994fb103e1c2c1138188a37b48fc863926514520bb48de526585d60be45475253a4a60be41758c16a4b70be41758bf4a4a72c341768b34a47f0c440f781fd03f607d4136902321d639bc7f6953f238945ce5968c5582c63cd2596d23d247e199c3188f35045a417c59686671aca35a404e81370256184464585b10a3a438c35686b721d645cc86d4b2d98ae30c45968c551fc714ac6738fe2a47f43a45649253247e2a92929cb2d0c762c7a91fc63b0026314a91ec1651e6935de5528a3300262b1a315c62b0eb11e163a68d7712161e1243ac54910d21fec43a9394a477069c7bd5013a9be0d1a749c67320252f3e19e833b1e6923ce12b8e92906715445e747618c161baa205c2af1e290e7e2f7839e844b0894419416d8e0e17bc22e816d06ae102c318876090670acc4798832873f19cc35e88cf10e644c41cf523380ea294a57bc6a515ed48c62e88678a2e714448b94d459b3a35125b4c59d16d131861898c60a44f1aaca8f44ad898e12b2912c1af27bd374e1038dd28ce30d4c33848778f5221da45ac02f1169097e2d9825e8f9f00c43e75223808a56ea901c4892b1d45ce2829172895f0be42574439887250328f4c1732af92d462e38b50a3bf0abc51346838e6a1a0a8e8c8e1079d4736059835ca37b0bac51d4683899e1cbc34151b5815622420bbc177001546ce39988c491cb02ac47251b18a9a1cd4953518b87aa462a338c5810b2619c2323c7a70c8d128611484a0a3330d4c1aa8f1a8eaf1d5c91951958d3e2aca8c5c43925f109f6426827c883308a420c47f984521fe28b1c43b22c651525d5c481175618428b1d3650ab1453e2178094a12318ec848421582e205cc10a45458a8a4e12250c2f3094119c634283550ce202528a5c463259d3296652913aa28316d43044493a82a124a32ec03705490e962f983a48c9f197432751218b760f2a663c733061a331a888c30f206e517404a8d16a06f0c3c46280c309a60562799ce871e52123479947a38f4640dc3d250f3a32a193491650ef861e086a867c3f90802147284cc69f012a4732580c2e91601425e177810723e104f609e851b1a99424622986ba825304a405f8028a09f1bac2b186e8a09b4c7cae990378e9e1f1280ace851d26158c7485013887a514a7f1c8f90ec93e769b091bd12110a8e39782a290a30b6c4284f8fa73e4cac671416182c20c0c06192249ec711440054f57aa3211e2793c3032a593c9639992fc99db1edc6764f1589c23c52252cce7113614d425284a324a5127e24f93fe85bb0b749ec4f1b886a025278bd05f067e3bd278ac5352366489a785c53302be15aa24fc229093d3abe29895949d07068c6ee478585f21e124d4d59d135139ee0b19566889b11347e44e659c3e3e9c0dd90e29cc71ca4a094e2f8dea1cda700c57f2b85379607281129b8f17745e54d9d86a60d54216809492bf257c5244d8782e61a12490ca75124229f2342c691012a1a126bbc5452361350e24095909a3749c47824d17a6fa0f4268ac44f06b20fca688c4e10aa93436a11860a9a17342cae78ec69a17342c78f819f1d71342e0d181ad1d5d34266d481a31b5521de43b92128a77117c29d4d0588be1afa680c26312ee04fc00d934c99ff148c68c4cfd88be11545b847d79cc6556c3eb82bd1db933e6299856a99bb1b6c5e047998a2e1e6421a4cc1998206dc0de8f8e998341340d98f9c99471ef42b54c998a4a34bc2299388992b0bc4a0c4c8791362422335c66b278124761918845109644c48f1891c98d348fc96e4c6785d60ba457f4c638d4e1abc77f4c61944246341568a78979f02640ad4ba9821e0c249bf4b8982424b7c9a5877096d31a94a904b518d4a4c525a2cb45019603346ce4b459b5e03247224b2983c20cfc8a64a219482463452748b58b4606ec89746ff847e1bfa145c28b09a921962db8606906b0254a3b86a08feb35dca1384d9158d1d5e3aa8757239a51ea1a0c3410c191f5eaad8f08858f431c163908e8f4305c40b98216858f0b1c81144f589ea377a3bbcbab0cc1183e5d586e90b6a16cc8f445758616431a27ac4f51fd115be1088fec89eb06ec7b8433185d649fa15ac2f125264dba153c63b0f4234ba152c5a92a9618fa137c26b0ede34fa12fc48509021c7a129c3b725ed075e27a8a54839b0f0c30741858c46075c2de818500220732128c1a9299d092e24084c3097249e41b9803f079d07963629026831f16b41bd412f8ac61efa023c2c11a85001e0038cc1025e063c02381e518dd04ce01e8078808f04bc0238cf9194604cc64c824b1a1234340038cc10902097c1288d1719fe12340df87391711092e0038cc1031e011c67c816f090246fc1db8d0b10ca15d20c7c12f000e33040c7825119fd08e620488c1116a42442fc418f831e34346338007198204bc0238cf9037a097c68b8739149d063e0038cc1298604be0c78d01025e0b44097875b0496001c6608d01090a12044e28d110eba295c68b81830e3d04be1258d01008e33e40038cc102de144c28182a51a2209bc67f831b14ae060c15387790eee093c11c82b51a1a) (q (ReplayFast.packedGroup 6 0x11f2028d05f1c3e43a413e905f1c3e52242a98e1f01de0e3c91190d10062010c0468b8f21d61aa40288fed0f9e0d5404a92ed132101460288fc7102e1f7c03b47cf82de01946e3856f87b600a2077d4890b6e11f423a8b8f0d461034875861301de3fb42ee860a81df3f1c8e392308113387c87482251f4e16a43e7905f03664934407889701de0e3c0638e6f0112438c35994ed0efe15ba044c27d036649341c780c71cde20148d785531ac6359c21b922321a22654197852307d24f0444d8b8f21d61aa45dd8ab1204653bc0449396956306cc92680c71cde20145da8fc70cf7080c7f640ef9c3e08943e78553165a03bca3a847c81df08947d3905f036643a49268b2d086e201444a91af176a154c6b18d672b7243440778995065e148c1f493c1113611f423a86a30d9610348758fc717763fb45a0902329de0224558867a81df56e486882251f4e00bc82f81b321d24934596880f0fb6202c3f98805235e16a42a98bb9204607ac30b94fb1cde0234054847d00821a8c3658e9b0c7e43ac1ac80ef29dd2ee682f81b3249a20145da82250aa611f436590eb1f8e3fb45a0c0c717712cb613e905e8f9f43a47d385a91c3e154c3e790db192249345a08805101e488c0228895112e438c8b09023197a0e3c5fd90eb15ea39bcac38b2c997b436c2a9847d08ea1a8c369840d228e43aa648cfa71c3e35946b48e65034206dc3728fed214611e423e81f70bba540c256838509aa0a4449394a703f207d48204b419682028c51e4bfb8d4a53aa5a0d0d121b6154c70f85a902fa203c44b8b4108fa0e3c8b09023065e4f0445387eb02fa20148d7822117f63fb40fb94fb1cdd2feeac380d296831a8c37286d321c643ac1cd94ea8f9f3e9c70f8d651ad210dc3e790d1008a2fec73281a1036e56e42da83b907523fb485193ad0bba12b46a082910c0e41841178b4097f701142d48e1f249a203c3ed845508be45845fd863e8f9f3e9c2d48e1f072e0fac3e78995081206844608fed2a3607e48754c67a9da39bc8758c5d8d8a515a62cd39d02f9238e4718e6e98ab2bd40fc8e6f1fda068c1fbd587100a05f20e9c1d303e6258c1fb4c53841643aa623c1f71cdd305e1ca8362982b00f49964c0b8bae4a6a5fdc61720452ee61018e6e973707fc7374b918b764d3a3fcc6612b024482126c24d1d3515be2b790ea8ce7387c05480c7011a39ba2f5d0eb1fda184c6cb45d5965628aa02cc5d500b20632287c7f91816089c5ac427d819a436a112c2250ce6089413e8b910bd60c24863850f150e2e6c82f822305da2e525cdc22f05da2ee22f5c22504fa2e6c2f591cb20bd2e6e79a815d150d17ae11782310bd6295a5c8c27d25ea089413e808109a647d42f58a86961b522c871427d844a09f4339c15f1e6909f6339822504fa2a1c94185ea960b2be421a49018242222a339c47921b619cc618843f188919ce23c90db08ae240213ec15d1e690896112827d247a19cc5828b1d0a6648a408d82eb161a2cac5c88ab515523e3c56a4b9180262ab46488aa09657426c54d4b0da45211ac34890db0aca12f421980ab1a8e0334a248e1e960b2c145144b07945601d45114b05947628dc6fc82b3144519ce339834f247919ce33985eb163919ce51485eb98c20ae48514381a30e2e4218ecc370026316a13ecc551aed089613e8381247a089418e8b1d0bd62b342508ad48bd7004c55684a1154d0c7618e8a350bd62ce41768229218e48fc82f45eba48228ea18ec531161a2c1c589874d17362c34587831d21d619cc58490b7160a17bc30690e2863b417c22b866d03e607e40ff930f20463fb4737890f11aa1aec8d186bd0c2e17ac8e4422584fa0e0491e82251e6a2c7498c831d04522a9c0098acc863b0c7453c811b212d0c76ac1831d14dd2c765408013151508969af8701145228d451b822514450e0662a8380907f2c94595835916390e061c0883e965b07e47f6483f9e6a28cc5968c5b265e0be441f4b2dab062a9241fd0c705fa2f5a1c0c9b104fb3cd41c0827d02c628ca1c0c27d107e3cd40b18381120b30d40098c5887030c4c1c08c31137e314a1c0cd6302362a94009852b1bb20e0447c8c2526c2311c7928bd6920311e4614844b21b523965168a3106b228aa13ec83f11ca241451a8a2d04fa28e4480822908ae0a9c2f88a2292030b9c63382291a5e516c480866d11aa32f213eca2d04fa28e2482cb2d00262b34596890505d6431c08d822923e20c2c043490585d609f6697827d12092cb655382eb218e046c1149097061629ba472ca29247a2a040098c130a66239460c82e71ac62cb45fd82f527462f125fdcc1f08ee436a596d0b70a56046c1c08bfc91cb30648638dd911f230949b0830b14d520fe8b98b2d1e6a20fc8de905f11ca2fec51a8ad119ce23e460a8765159d30561118b7097f72fc460b8b0d1fc63052472c83f237a417c472822920be2e6e1138ada91cb417c1148a8f1502004c67388f918321d962958764907f46f482f883f24a623941148b070c762c42472d25b0c760be41758c1c907f46f482f90c724ca20fc51a8a891736239461d4b9ba0be01fc6738e1f108a0c840de8a4c90eb0fa4434483fa37a417c8639265062228d429984e90aca10dc85b863120be35946b18d69107e21d2472c01318b920fe834883f04462e6a41fc74d012a) (ReplayFast.packedGroup 6 0x28f202cc43700de358c6b3820b1cde014ca6e80590312174c1d1885d110e09e410490c68143028470f905f015209f206dd15b041e20d2054c4030019028670f905f04fa43a40548e1f20be00341f283ff21a2169c05090e30d660704a45823926a1028682f90e9014243ac0b785b70d96175c1fc84011aca35a40638f351cde109c04a812b0a3a47cc8b840a187fe434401885a7008605bc1f2951d117222f45da91af233e3f1c1b193511fda0e3c87185dd0b6e46dc30480a103aa1194811809529f639bc0328dc7041a00a411d82c6815302647d3905f1c3e06cc51e4099814e0032028c3b50731008e3658c0a801b0894006805103c6008c01c80da80a327140284083881a5342028c02300a2436c82f8039010602a404685c88107008c02890db1f4e417c01c81db013a408c04190e30d6e06d40f3861d07ea0e3c0e990d106a21a2c2dd853d0b3e3fb40b8805f0bc2026477685990e2219822cfc1b5031902666b28d6900be02642e4418d8b4617343bf88af11622ed4403818d000244ba04cc1710bc2459c5d88eed0dee02621fac1b52b4a43441ca81d283cf438c2d1905f036a436c87586ef01de0e3ca7688af116246bc40394ef000644ba041c1db20463d6486880831ab643aa041c0391aca35a4041838f07620f140e981b1033a428c7f695172b5a13520e9c4551329020e01c807d033a00b203ed41d100a46bc8e294491cdd01467d3905f007218c42a984370056438c0da81d319aa02a4811808300a243ac362935b08fa199c7b5838f00f9074e2a9802b21c606d421b863103b6408c02890eb0d8a515c23e8e6f071e0edc042807da1a250741978995100a14849e091af113a071c435861b07e9014601590e30b4606d4028838f076e53b486888b1100e5072028c02b21c61ab40da84752b4a1034868914724c65072015c6d72ba1008e4e28fa70056438c2d18e6503a6436c70f805103c635946b49485004601f41e580450b76263c29e9135070e187c945866880fb0e742a980ef1722308436390d121d6171c2fc88b110a611549a8402b80a2078c6b28d6916c600ac29f807c83a7387c7d3805103c608843188553086e1b7c648847d08f240241c7838503a614fc81181e721c6168c2cf866d15ea56fc7378f6b21a20f3426b81f91fda56d412a86bb0b733f94a4a459f9c3e402429f81e721c6078c2e585b91ed643b43ba90d10a2e546404680a900823a6ca7886990b3d172e804853f03c635946b4807d0cc9079e0f18d651ad200ac03ec5fb02563cd2028c0510086079c339905e80a3387c82f827d1c3e417c7d381b3005e154c02890e30b4601f41c7912f0b4606cc4078897018e319a03ecfa70b46387c82f81b308fa1b148758b9121a2522ca769469116101467d3905f244643442d785530dae11f41c78437036618c48eb832f132a201429093c1176a46bc44e80c710d639bc1fa8c5d07b243aca778fc70cf6408a006c225001a00e4028807d03ba036ea9d80a880fb43a47d3807d0b96154c7d380db21b616a47ac90d1006e0fac2f5838f275117ae7ac90d107d600e48b090230c2e03bca2486a30d9a39bc31f919121d5036e06d85cba1c6068c9ea8fec8ae70a4426a407da1d2154c03e90db147a08bc67e407d8072458481185a90c2e036c871807d071e0edc8688c5502fa43ac407889717f501f606d90e300724584811847d0da643ac2e3944900fa39bc02f91c91fd9036e37295d080a3003487482250aa6417c02880db0b96436c2f590e3035215ca2f5c6b500723d6463790d103aa169c1f590230c2e18fc45c91af29f61796a898e6e8b9700e46b28d690bca408c2e590e3035206fc7f690a300be0ebead6807d075e0f04adb45cb8c2e0f0c044847d08ea512402f86a30d9610347378fed21d653ec5d7923081b7154c06d90db0b961bc467e45cba1b643a47ac90d119fa0fac37684490d222daa06dd05f007243a486090d10b4e179481180db071e0f0c3ef90e31cde1acca5685739fda103e02f813281b743a423e8475081a305473791e70d460224365805f0bd5014682f800d1aca35a47d38051036206d40ce90a321c63fb402f95392a2e0a3caaa9354811300e42074051a1d2417c7d3800d044a01441c7808921b61ad406d90d11eb21bc42b98455175915ce8748fa720be01441c790db03d615cc2e4c0cb1cdd15ce86d80db21a23d64871845516a2314a06dc3eb132902261c785a91ac6359c21b83b707864344871803702fa0cbc359880b101e13649e087f30fb6225c44d85f90bfa15cc2e485cb0c7a221c65780db01d901468748fa700a2436c04486f101df115461140899eb243441f5845b132901468748fa70072154c23e8475081a479c3518f590d964344875817d0c26201444a9231005b548c7f6400d9c3e022401681dd2372438c02881af03860cd48cd8fed214643b486881ed048a095c1a6803103ee408c8478e9b1cde05ac04280df0b3e013c006405183ba28f2016c0891c3e089482f8051038206f487190a30b6e095c12282591d36423c87695a7005a037c868848d01e201d43fb885b1185014682f8e1f0aa6014413e905f1c3e03bc1c794890fbf43a4871859d20be1acc021808d0152075481186170f9e3fb410890eb0dd253b42e38479115e1034ad947cf8b9a17e444b881881df417c70f94892926)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x210616f80b6906b22dc51048279626004c5fa47f7963a28a23efcfd715851e5e299815f26ae13042b347818a5244123bfc53302be4b5c2b3472f886610c425e85050acd1bce03a8a9a8d8f1ee452b439d873a1b1a2b9c09d22ce04c4a3f428f851e15ca307c4bf0c1d1b4e201847c896f10fc22a8bf883b7076c25b46cd8a7e048c28e46c7a1a638641cd90c8824f042409346bb86a60d548a745eb884a026a202d22d080908ee2f5823b1fa119ee32d90f28ce711545a9466788ae30da126c24d1f1237dc0dd90588bcb02642f28df68c8b0f0c4fa4641975e489a2b8c6410ae21912230c4d308c117962f2905684fb09f477a4665a49a51bc9124649871e11f2030d587100a493202ec05d00c1186ead694228bd708ec2f58f888c1345a42ef87970d410d1e1808346844b164c1aa90990449180e22e8c20873b180c865839d1c2d180e1ca83971c3517f6a3394c689eb13d42fe81a3035e372a2fecfa31c3606847f445f9825645a42e445eb834237da2f2c0c91cc117862a895968ba74b7c8bb45cba5be056a2e4c137265201f204cc0991c32032c6d0427d84fa392a2e0d4a902624f322bcc6fd048115be05391b688cb452c25e8d5087f703141fd8840884f1314289879c882326b47af44058bce4f0a200c84900fd0fee03180c487eb033479543af829e05921d1c469012a180a1c8cd611aa6123464d4377a35e001219ac3911f8d09f60638db484f3064c2b7425580be00e41d7424d849a372c0e08fa2849b06d40d98e1a84771e040d9819d1bbd08e62068235871e11da112c3531e35079e1c78376815351bca764099819a031c735407d826e04ac28e400d81322714006402d8bae2192006c07d005a02647d3800d03f23fb40d18d5b21c5028601c95ac801b026403e802d001a02a470f80a1046a408c0fc8fed1f4e0fec0f181ff1cde089487185cd03ce4f2c8c742258c3a1b1c2d885d7117e27dc99a89b1085e1a82054c07d005a028486d80c917350286054809980fa00b400690e90142438c2ce83e503e6408c0b58617044a3e9c0ee8239066a466c87690d1069a07e47f685cd013108e61128fa707ca08e470f81f91fda17340ee919b21a20cd487681f91fda07cc81195af03fa39bc8c7881310a6209c12682c6847308947d381dd07ca07e47f6823921b64894458885326a2466c868423987ca0ffc12a90d0844b07e47f681a303f23fb42e681f32046185c8e48b9a814301f401680a1044a3fb211ac02d03e601f2112c5d70d9a43a48dc8fa703e6408c30b82350342387c0ff8e6f1176207c1128189806e062211ad1b91f4e07cc81185d70d9a07fc7379587100a49340be8e1f044b43441de9140814301f40fc802c80fb01f44e280a083cf168c1f28403080e436c8688037182d074e5be80db88be2dea050cfa700fa003406d90e303a63fb40d183e50806101c05090da83a701f40e993d51c3d074e00683e5116a20342049351080e434206dcfa701b601f401686d903a6408c51e81e71fda53e40d08e1f046a56bc194821e83cf01f42d8802d0db243ac00683e503ee4834737838f238a207c8cf840721a200dc2d7836283a707a403e4189a32e4db206dc07d03c600b204cc1ad2146095c12280db1d3501f687590e9005a00341f2809921c62da445c88bd235e467c03e81891c3e00f40e98fed03ce408c8e285e483cf2bec0e785c10b8628f487690d1035a209c85182571d35074e0f69023238a311a0c4c07d21d600341f28b69117a467c9a890d1005a07748cd407da1d600341f28b69117246bc5da802d1f4e01f481191c51cde07dc7f681a3000901f600683e516d222f48cb8fa7116a387c45988b9176a1a9403e8fed03461dfca73817d071e39bc868805b2665026601691b90131036e84788270de615e204cd0e921d600b400680991c3e3e9c2d4861307ca036c81181891cde471441087db2a3618fc86d86a3197106262d4805b289202241c783bd21b64344a8d803710aa0d8a06dcfa70b52184c1f281f103da39bc7f685d101b6436c353951b082256cc45c40db8dca32e204ccfa70b5243ac01680db2046026401785a903ee238a06dc5a900fa02667f681a1080901f60f6802d80fa2714016407d9f4e417c03e90e3036a026486d802d001a0f940c4407d9f4e0034016807d20be036c7f6819d0d82175c1f2840721a226541c78c8481b71b042eb85b10c3a05c48e9821101b501f601689c50132436c016905f001a0f947d3807d21c606d40c4c4070143324c868407d9f4e026486d905f0b92417c875802d014200341f281891fda067420381d321a2408c4ca838f00f9074e0ed8a3c831302646ce802d014200346b28d692a7217740b885b100720234a24913707620f1430384d50c921cbc3014099815200b202cc03d2a2500b604c802d0142003487490e30b3a417c35983e5081e3fb40d485cd00b2408c0ea8a3c81330284016809918dd008e1e1802280b3185c9fa8818800306742d4951b117222f45da919729b20004921402d8142417c01680392a26172486d402da1d2417c7d385a9014200341f2803907fe434401b805921c61acc0da9243132a2014407838f176a1f6c5b4863f21d6185c811820b1cde094401640599f4e00dc874905f0b5217a46ed8fed033a490c4ca89a9100a203c26d8bb50fb65474875805903d6) (ReplayFast.packedGroup 6 0x2b52194ca4f044e01fc379860d06522a6a07fc0ff144e03fc39e8013014e29ba07fc73d06ca1ca41558a3314720cec518870701fe1374a008a3b014e1ec45e188e4989b029c443433b82c60cfc19d8abb158a292c564822718290d9600987290556029c4438aa306ca218a39ec73d18a21f662a987f50aae226c6128a7926c228da39ec2ab0aa61fd43ec8a7714f6499c44f88890e7a29ca3eccc5d1472046c17a867f0fb2313262ecc5d146a28c429287290e0e117c9274c5d98aa19fc55e4c558a4a1ca42a98707249e029c4a34bb988aa2ee25b6cb6d1a962b7a194c5f31c460ca46fd47418e4a1d02629d4bd2129311e27085f1250a14d260ac7070be24224956907e979314947314ab195622f246d481c11d71302e60a8c0b296248ea611c6f31b8130860098a44982f2a8c0098a3096a32d4456a4c15981637540ce8dea981737f4a588f9097f7293c52992b114a109fe059827e920b2414598438187022b8a5faca3b00e62b525ebc9bf16e118ce3198ad297a31494a088bd097ab01cc4318a3097a349ec5e7c9bf154d2f2655881b5036636ea5ddcdb51b7e1d746de434785c60adc1a34aff8aae226c67382df15fd2ee622f8b20975f42742ab4bad977e1e92398c2330e612e6e34f8ab4844b1604112473d947e29ec2f8873c972302ec34d427184e2493a1d2c07507492d0687a82bd206921463da8850826b090409a4a218606288258ec6a520e926e60ba858302de165438f8264854708f415149af979e3c5a337c43d0cdd0cd60d38334831b068c0c64991807e56aa4bbc2e3191925d6171897684a72f54129491d82da424a232c23108c901860d080608d9b121c36641878442061a0efc2e303bd23b6171921e899b0b8c5e844ad899a12b2328c2e30ca11bee17186fa91c705b44dc426985c609a2133c2e304cd09ae171826a84cb0b8c132426385c6098a46bc407172119c62cb8670916f05b49af472d85c61cb234dd1990d3509be171826e90370f949014135826a206a446c2e311d9219e1718d3e90ab04d49b3484782da52ca420c52322c520460b694308fbf16cc30547c983421f223e8c16d27dd061e0c389748a5f030c04a937c85c70b8c09a42dfa5d6480209ac8b7026a14ba16bd32f17ad04d616f813514d20b5c52b82cf05da52bc48e46f1962601cc60d460f8e0e183a363c44917d91056083847f0236136c1bf8867111a1ff420a93ea826b04d442a460f8a4a183a30acb9b05420252307d143102104d609a860f116d04d62978135116d0c8617482af064104d6978889d1b4e04d458e8fd705be297a09ad2f1113a369c2928b1d23821c0418780fd234a130409a91388c1f2c7429782c9177114be0b687d089ef0c344d74081861e4d1c0404471837e069476844658d1e0c143d087af0d1e410c18293cf0eae141c307439fa06e11e218fc01315690a8634f8116827b057c09e416d82da0b3c18f839f05be0b5c52b8a65016e154c232815f29520a82232c01314490a8646b813d03ae297c1508a5482db05b416f8a5a85431ca41504373a2f20dcc378441f844649ca20cc1a31bd50f7674495a91ecd0e7e16b952510aa05b418f8553073e2ab40098a3b2abe057c27284e92706129c7a5439f82da0b3c42082df0aa62d043a48def132109fe1bf84e30a92041c39484f7261905b616b952505c611c4167816d04fe0e7c4718a36873f11c40b68465059e1b1c5dc827f863e557c0af8121098249da0b6c47104520c7c8a982cf083e09fc20c816d07ba0e7c55a43dd8a5e0c7c2318bac873f2adc1cf8ab882db14bc51b8a39145e118c1ee914d02da28c220cca9f153a28ac54d839f85e631a213fc229063e454c167840d089618541cf827f15ae0b7c20c439f94760e7c51b4615953e09fc515441f88e20c7c1678f0b2abe057c0908463098213940aa82e7083e2ad455b8ab924722aba20fc2cf05ce08a419182e7108a211c20f8da715ae1f7c56a44718c2a11c45d74bb985be28925d7c52f063e2eb609a856a97370c2c3ab42a18e0e14a443182a11021119618f846493ef3ddc4fb44658d3e119242dc52910b512462a58490910f221c56948bf917e2b3a5c7d04921521acc85342cb8e9a0b2a5b4cb69003e4d525b4d35527d2003c00e805b0ba52d8e2f793f68f0b046c3c24b519476004c5564b41a39e2892596d20114d52c7616b9524904f209c60d4afb9e7e3cea558cdaf1dfa06ec75549f793ee550c5e442f9983a0be458849f785f227da18fc2d7063e5492082c4e302092886a2e8d1693ef0bdc57e416d8a5205b24d4c70715450c7e09a831e8d8f046c25582eb24ea291a18fc9a910821b1c16f82cf06261d6c3de822911ae04846a680b114ca29540eb831e93eb40ac51849a98d8e185220cca6904520bb43a491dd083126469058a54863f0ba4394831e91c708a408d82eb1a8e49d405595611569235e5328055144922ce4598acc917f28d402a8acc8833106451748bb889633da45bc2df14cd0a2e146828a916728d40098aa6910f2aac0098a3890a71b0c6ce46c785be1b1c429885585be2992429c7ad10a60b7c53448539082214c42a9345059e0b7c443847127a622cc8ea8a5e9167235c551488783c21e5c173923914bd216e2958aa2892713743838529092521560af885385be21043d68a69059e289417994af18d1)) (q (ReplayFast.packedGroup 6 0xd22319c2e725f64d8451d45f58c6628e229dc53b05ab057416a453b8a7628dc29d87f518a2155c44d8c25230514ee16a807314720b543fa9267113e22240398a2714621c1ca9944a985ae2cba253cfb72166067c7fd446584d6038c1324401880213441c688f68803457c21a85190b950e8e7de90b5036e38ea16ac087060a0b521cfc08711a10d268098342867b4a649c991ec865306b476140ff8e4a1c1c4a292dc810f021c07f82d902ba0ca43da952a865b411c160900e865303fc043946104b60b640518329065a1dcc0f1949e865b021ca30825701ea0b640ae80a3065a0cf43b5937103d605cc2974329a8c2096c29f93b70eea0cb41cf891901c1040651b8a2d14761c9422a8523249d03fe07f832902020b64043853f28a21ed432b87730ea21d4c119865104b250bc0b986850dda1ba41d1870d0fbe17746058a228653021c3da82d90cae19f43b9853f02c64cda080c2b70201052629185211545040616c80870a7e03fca2887b50cae1dcc05387010ea21d4c28b85130cfa545411983f105561274328933704b21fd4a1781731b0e1bb437485e907461f7c23a84eb1a1a176c21a810101560ca431b81490ffa22245658741158d0ca60398aa9157e281454d4125945a148c09240ff810e0ca407f816324323abc3db84e92a06100456e8b071c7503fe1948a3301fe029c194834915d633f45738adf0e9a1c94270852327e20adc56c434985560c4c51b8349137e2c821a4c45f0be228b451d85232b090ca605380ff010e0aac19481631a4a486475787b709ae13a4a818401069229345278a531ef234721a4c2d9010e396c1558c2306922a9c55e8a9900ea17d471443498be234742539019153d0ca607f80a71aee029c155831306520d245ce84a5172d0d261558313065213845eb84a50cfe0adc5a7432986522b54195c4a515990ca65e784e10236129422f82270be2311c29a84b50e4e1c8c44d88a1184a23544ac8955155a4ebc8d188831a0903fe4d88087810e057417f82d901fe08cc0518bdd28fa0aac194832b12f625f4510432b82ba0cac17b867113362882195cbfb14910ca607f80870146057411982d90ce20c0c510937102e205bc0b987a12a262bba043c329010e2942194c08701fe08cc16c82ab056e0cac194855302c61ee473d94a906920b9c19f8ae715d64ac4570432994460ca45a4932f17290ca629291bb06522b52195c2331e460caa19fcc21149d0cae5118a4b067e01cc5274329a5e2226c9d88a3e810f0cac5698087065628e40b180731591021e1958ad3065628e415b832b0652021c9608ad6867f08cc16c92e4865712a40b1832b014e0cfc51b8d770a4a46ec5fa433f82c61dec6bb82b70a750cae07f84a90f0a029c195833f02c635dc29292f50fb211949e784bf1a711e16053816305561dec15b8d7709c2499c44f8889144e245c394846517a91dee0398d768e8b25343bd8ab4882b10549f044a985b203fc11980a7056e0ca42548a370e7a0b5ca2287b90802308a16bc2d718b51cf6292923489530adc3a582ab095214ec6bb8533288a1ee42b4840129522c1c1a484d727060b9c715883f256246142fa8b148a771d2c292812589c228ec5168a27281e115409244a9856e0aac19d80131aee1ee4a54834915460b9c9588b508677149427092672376226c61284a886530b6407f823325c9058653a8a27094a29f207fc0ff02ba028c0b0894f129a28820b0c0ff024205742a882d902c20ca42998d4b027e26ec051833b132e288219dc53302ba0e7ca4c85688653058407f815d0652028c4cb899914410ca60b080a706260ca407f80a702c217c45ee82ff055629ec5648ac1128e1484731416181fe0484053815d05fe15440a082d90556058419d85331a96027409f89bb014603ac5ee80f513822db49a9815d170e26245c680290ba62bc405f8b78867703fc5ee816105fe0aac51f8a4b18aa29220b0c0ff0242029c0ae855105b20cec2998d4b027e26ec051839f1e162f0c0b08476873f095c0ae832d067a4dc4070951302e2162c456433b814e0c4c5e780ff014e0b645ee87f5128e1d2c0ae80a3055617c4113833b045a17c41a48c1505ce0c1c8c28ac286772f740ae832d067a1eec9b891392a261304268833b20e24eb4306433b82ba0e7a07fc2b701fd0ca64df8c3881ff0ca453c832901fe14ec0b1938706762cdc9978c5e8677139439e8b3315ce34cc053916f044e0cec9a7473d82c652a419e8b29270e139429c8d331f76029c8b7934f076a094c12c932f15622e7229dc32906cb2b4c51b8acd158e14ec9b0432981fe0aac1948a7706ca058c9c38b29086e13942a98539144e29f4009930914de2434950874514d90d961948a7705b20aac53d8a7509c214d444f88a1147e222446a85f1044e2c6c682875d135d0ca6194816301fe4e1c1558365146a28ec900890d1112288c7dd870116350d960b180ff270e154c009855305563eec0538701154e2d44522922f16350ca61558329146628d45118a3908be17c45e4432981fe03f41558313014e35dc4a3872909c20ca4292925717a2504c3808a4d234e3de2194c4e10cfe2b3a07fc0ff14f203fc1948a36867714cc0b192a1109246a459187b1164e55ac59c432981fe2b3439e80ff158e14cc0b18abf05ea0ca4950884923522aa43d88ab50f0a) (q (ReplayFast.packedGroup 6 0x2992198c33114c90cdea2e852f26e10cc609e8a61016e29a417682d1066d04f653080b70686295c09e87ad0696299417e87070a52298c512822906610d2e299816d0242057c09f80eb14ca02dc17e8349a5a6220447f8fd6827b0d0c52b8a61016e05b409e8a2506920b441758574869329841a18a57027a28941a18a5714c2295405b81d71bc504f605b813d02be2954a548a5f14ca075c58c434394c202dc3a5958914be14a40b187b119f202c46a58347144a57145328a550a92004c08d82f50e52296c231841514b90cf60a491ba86771494a9343398d1a1efa19bc0b724720bf2182c12105c603f41ed83050e020cda182c0fd02420b8c1ed8305066f38b43448351008a2ea2195d44f14b10c1652b871b14ce20a453042fd94be0c14058815f05fa2892182c38f05fa28940af8304863b248c48f920885fb0bf452b816301620e3c182c1e101fa34cc1ff93cc85fb02dc2a9801309ca34e417e82d102360bac9248a6914b6247c52a834f0e660c2c5318491108e117452c42fd816e234c48888090aa6004c52d82d12672338c25080ab14ba4ddc53142dd8292155a16dc845109621cc8f194c885b34f245334125844204940b042d79c760684800429f8d561a9c7dc8ffd034238da116d3ed210e449435b911a8317062c838907b0d4e41f20c5c18b0d621aac840418b963a41ca0b0ccfb0d5e1ad488f41258d5a1adc88b41019de607046d940d58a261434a11928a810f035416d8087024a33b40b0815d02022b1c08081610316021c06a812502c20b74925832b17e9040608080a71aed0406043812505fa058406a822d05ba492c03983db09c20a7c51d8917144628d43a680a70be2089c29a845f140e28b444d81490cde2ebc517866d020104960b0816302c20b5c092818b82ba28da092c16103160b5c0ae8a3314761d34053812485af058416b82d902c629d216cc2d701aa26c40b081632a8d0b5e0b0807314f2058403980d513624cbc56a416181aa021c16c816105ae18cc51942d782c218cc51b80d505b6021c4288161136208b446886330686029c16b8bb905ce0bdc430814885ef1c94270946c85af2ee45818b25166a2ce429184e10aaa227c444927b15d5058604380d505b6234406a808705b20bdc0b0818b05ad0bde0b0818b010e035442882f714ee12945f042f7a65e05840c59361014e30946438c3c82c30354043816105b308b468f4161810e035442882d914ee062c0a0816085b303540c5808710a20c4c17b89bf05b238840538c3a85ef062c17b932f014e0c7217bc4e10cfd0b669978c56831726c406a40ef81de0bda07fcc5f002630fa06ac08701aa03fc16c816311a1052e14f818a81ab035407f82ff029628da17bc603184e114461842d58a72028c09891a08467028c971414b82960354563414b81aa052c569418b84f20cda0a5c14b0a4a035491a414b810e03fc180829f05b2062c06a894f159a117c08d92ff11363094439822d11a2052c96a8ab527422aa20a5c3db0d3e04060518b9081ab035456480d501fe0bfc0a580731471035607f82ff014e35dc07f814b014e0bdc03983db09c2499c45387eb113e2004444889d1b4e226c89885250a860bfc5fa8a2d05aa1d2439292fb2622115411982e70cda288c1828a3106721c04080873b240e035451580ab27f61a6a182cda72a0e0afc3c042f7814e03fc17f8d7701fe0b640c580a702961384292807324ce22746d382d585fe0c4c5e78a2d0c761d2c3af87010e0e0ce4518418b810e1cc20a5c0ff05b20e7a09ad1bb146903fe31980ff14f2062c07f8553014e289c0098a6e81ff18cc07f818b0aa6313207fc18b014e0b5404388ef0a66058c2a98b5111661d2407f8a3715524814295863b1216243c4358da710f21d7c3808fbb157e04d455a91a91a2a175209ac0b31d2503fe053818b0aa6021c47788b305aa2d4409a814b0aa6021c47788b3279a0bdc900944d121a222493d8f7901fe292209ac0a70316154c04388ef11660b545a88135029703ac43f80fd182d04d60c581630a6613a42b384372352029c2a9808711de22cc16a8b5105b204fc08a8123026a47f40ec870106ae25d40ee834305ce4dbc485891110d6369c4048831145a2a84083814a826b0b640b180a30a6604fc09191a9012a13a404e808711de26e44ba937511c23d7c0ee81d5026a161c2c689270d4255041e642d582c60b643d882d482a3117c0a842d5810e0d2a0c5c63303160b5425482d503162b4c39e8a3685ab062c563818b14f2253c51b918306ca309417a823311364b6447e87451535062e31982d514ea062c16a954714650b5616a818b05b2021c5138a7d14f601cc97d82e706910b56270818b0bea149416a82df14750b560c5833b0be9062e1828a75060a0b545198d7701fa062c54b93610ffa22244158a4a860b0c1416c8a2700e6021c1169236860b0b64043822d1bd20c143d7834300e628e451a85251c62288a16ac53b05aa0cf431984a8867b0cf4319c2d9010e18ca16ac53b158e0b5419ec53b0fea2b2453a8a3315761c1c08d82f5067a292a29dc0870a760b64319c22d2ac514ee319853b0fea314457f8ad48c6714ec319815d05b2021c79380870f76343a319c53b0c6629ec5138a7d0a4a23d2319c53b0fea0b642fa85250aae226c61286330c6e23ac5fa4637810e) (ReplayFast.packedGroup 6 0x280c1818a0113fa278c2f782d121c1009e012802704ee2772013c277004e3e644ec4087814a0452013c115012a009c043814304ee273a0a1c115004a163c2c084431365021e1f2808702ae09dc0a141578b02045404a905d2731050e4ec89d3139620e44eb4087822a02542af846b1b3a19b40a180870f7227644e989e113964c4459e886e810f050c04a811508d60f942c98581004a1c7c1a8858f221e44741f5912b0cd2021c662414388820456012809506aa09dc08a815d028627744ec89d3139e1c1c50289cb25da009413b814313ba27644e9870702ba273c2c985810e3e163c33087c523fe275a0a1c15d022a025417281430ce21a446ce843702a2226c15b83050592055a182cc25012a1a448cc80ab0ce24ce44b942b7822a057417281430ce20c1404a869106aa4bb415b430594020b244b542b7856e282c50289ee8287050c4a54303935228020a1c15d05ca04540a193ff113e222464c8a011546232c4c242e5804a254a15bc115028613846ce84370aaa22746d38118844b16e484841578e0e25b20a1c0250a421494506411582ba0c1c33889fb142200942238a1304ee164c2c0871f0b1e283c33087c523fd02c60128663142d029e7a385632219029604a802788d602c2012c027004a154c00880a70609009613b8027004a02540ae8307014a117c21b8d9d0cda1a444eb8971143617b450440a582ba009c183814904ee0094052833d143e2784175811b114642bc4ce40a584ee009c012896712f20bb4013802512e625b44bc896f0a420bda013c011014e009c0af80a5012a0d541a980c31609029601380110b021624052809502be27a430281210a7e0b9409f93b7002e0d541a9801f018610d40ab917700f6082410784c124261dac0f5825712b6246a013c01105ca021c012809506aa0d4c33880c325061f0c21a86bb086e11f415b81150452009c04a835306aa030c21a867106a2005c00f81fd20ba01e42fe40278b26009c120905f208e0cb415d820920d5045650b8a0f0e86286a052c095002e0d5401385970a5e4552012c3130f4e1d3c04a854d09060d5429f851d022a336c18189b1002200940538306804b009404a85970d3e08946ce931f015610dc052889b184a050c99c8107136d02969d993c11415009604a8017004e009400f897312ce25c44b6913b114e213405291f912c10c4e0ae830319b60c1c4d8831d06260cae1f88010863b0254505897313b22f8c15089c286270c0c66d83071362025400b8027004a007c189896712e22ee40a888a7109a0294150896086270c0c66d830709c205243a780950a9a120c1aa853f0a3a04542cb869f044a367493e80ab086e0b9c64b8554860f25a450843038aa6336c1818305926e253c0098916860702542c9859706a6160484c914a86031dac03e42b7812a274c4ea89e10a4246ec4b38d19250626da13bc087002109c6172801083af0c443e089f71e850576053801082a305242ac4109862227dc77b40b18d223672008c2e30021027e453884d267900460848a670022295c058809f14be44ec44e8da71fae299204fca650212299c0088a5701624bc4453884d013e4cf452a409f8022027c0588553060904260088a57013e04842a880b10a7e0c0c3a78cdb123e042452f84810c8e299453184e1045214d445088d502a21de431885fb1a0a125c2f78a5882a3042438d8a5e8213027c181801114ae054453182290211054648f8cdb10d9042608480b1013e0c0c008913b113e222426c852114ae117c9bc80ab14ca483c27b8a54821302c404f8303002214fc89d88a111aa14843a78a5702421c043ba87790f4e18c45328a6308be08a435f93791f261ce4055866d1e2a0b9c41b4011813e00440848a6704ee29a2084c01114d202c4292809f02ba0bfc8fa83071246247c52a84d302124dc46e987d704821d5437c8bdd28961e9452f87af042229943838a631dae1ca47a0845f04e102961748762813f02c453284e1123e248c5128303013e29549b0867f184a298c44d886d02a1027e1818a2503ae295c0588a6500e6248c2a98733068e0adc92583010f5e299c1be8a6325e2088445088d5147a17c4682863b14b6027c052814a83af02c45328073123e248c02a82eb14ce4b643a7886d14ba298c78a91f903ad0c0e0088a6885fb04fc16cc0412221058e7af8b6504d502de66b9132802302dc0088a5f0162058c2738a59046338cc47e41638022297c05b80b1248e0b6205bc0b7144905469338a66827b14e4171922a816f004452f80b10aa602dc52b8a6509c20c1452a82f12436299c981832a816f004418e8a5e802302c426c85210aae226c898801114ae3524532401189120c4c2e780b700220bfc512401180223294058401182a202c453b913b016214848dd8aed024226844cf82311442003c008877114ce04f45d24151816205442528aed02420c0c0b141518e5602c426c852102a1058e9b894430156106c5d0413d8e4a226c44e889f2262369c444813d0556218a09ec74925ba23c43c040b7a77a02c653080b70662295c0b180b114ca0bf43838529068603ac09e872526e626f209ec13d14d10d0e09e8a6914c20cc452b816302da14cc09f8121144a29841988a572baa39ec53080b714ca0bf438383430662295c0b180b116c6298a1a1ca610662295c0b180b109c6)))) (q (q (ReplayFast.packedGroup 6 0x704660434b88aa115c562433d85d621620c5c0e9005103ee07d848101ee111c033846282c30b4486d415386aa054a092c18b024a1acc0b043218b6e1baa167c5e7052909c612b8245256904d609a82cf158904d61388acf04ee2a2419e8a35026a2b440af80252aee03ac5668a77055e50d4a4842cf82ba2a9c13b8a890aa60cf451a8121059e04d45688455064229dc187888b08f20ba417190be864309dc5538553067a28d4090813515a2043c18694c70156222c55988410cda413217ec2e31aad09c613b8a89067a28d409082cf026a2b444a4874f0a7e09c46cd8ac502ba2a9c4a38909113e222417e8779159a1c04270920f14ee028c0438011061a4cc4221883328ae355a17ec597026a2b4456682cf067a28d46cd8ac504ee2a240ae8aa71212229c426853f0e9e04844a4832114ee0c3c1a5810f2662121441942cf826a2b4416782fd0e9e03f438d815d189e133217ec27715120b4456742cf82ba2af427d8acf0146021c13b833d146a0b3c17e815f026a2b445448ac52276227c44484d90a7e1d3c090854f12920d54187888b07462b3436693b90d2a1884826877924a229da17ec13515a20cf451a853f0242252417e44fb84ee0b44544449d85c63cba1a3c2e31e690cf613b8a89068e2b1419e8acf093a0b4408d833d159e2b3427d879f0e021c1c7dd8abc89f70acc526449d85d62a221a3c277067a154c0a08a8902ca22fa19ec13515a21d3c171853f067a1c642cb8778867b252409a8ad1067a12745628347116d127619e866d026a2b4427e9194867b04d4568833d159a14fc54482e30e9e252424e87a9158a13842f68779099a1c0455e913b113e222490784fa8bdb04d45688acd093a1ea456280730e9e25242c785cb10c20c0c55e87a505ce04d456887a9158a14fc4a4882f09f70b8453b449d826a2b441718949082a1a1a19ec13513622b4209ac33d146a4cbc09a8a76867b09dc544874d05da0574553833d0a4652944848d19113629dc4399131021e1e0c258928306122acc8da94c6867b2b14012804102be2524118c0870b01051e07a852e826b04d4244814102ba0cf445941358efa08c409a8ac504ee2b3c55e8a8909ca2b343de955f146a22cc17988d31aa2454c487891115662a6443c88090166564c27d814685ff019c014413584622b3c2928acd026a5354544413585fe04d2118cabd04624c6c5624231893a28d407e85f704622a6224ec5530efa0bfc3e1849c801b0b8c006401797e226fc6094011802e004216ac2d50021124624880108837106c0084415882a00421b2c365002117866aa801086a30d4400842e185c200422e9c8e30021173e858801086670ccc0084331866200422e5c64d002107560ea801083bb077400841e383c60042051c0a30021073e0e7801083a3074400841cb839600420e4c1c9002116e63258010845f08bc00845998cb200422cbc65b0021164e32980108307060c008458f8cbe00422c4c0f72349160607a85758a5e111a2b9c2b32865155e171813e8a7714c43bc453587022b9c0a491bb173914a62ee88648a3f14fc3bc4377976a0dda254c48d21cd128609d8bb6846706dc03bcbd300ed005e00b823281ab005c06a414b802e052a05dc0170175100600b84008173005c05c4497802e4c92248c0170ae5101600b840484f3005c13c4483802e526a231c0170bc1111e00b85d28887005c2e54441802e1a0a20dc0170c9d105600b867a8253005c09443f1802e2e221e8c01717510e8e00b937e873f005c3ab437d802e32721b2c01717610d5600b92de86a7005c8f44351802e4c721a5c01726150d1e00b871285c3005c17040e1802e03821a1c0170ee10cce00b91fa8663005c9ba431d802e44da189c0170c490c1e00b83d0860b005c94540f7802e03da181c01724590b9600b91f285b3005c8b342b7802e23da14ac0170b3100a600b8028844b0e8c11281b903763852112d25f1f3d07ae6688cd30a39050e0ab8143087e112461841578896115c22f8c288287311422a8c2a822b0b8c80f40b1a56a14ba053c65700210296a178010813b1ccc0b88175061a043c154409583d60042043c09d0021009e0af82d9004b14cc0b6815f28b1007e00b81731125005e0138953002e19c413b892f04ee00947cb808702ca015448b4017804a3e5c2c0815d04ee021c01285890f8a025469c84e7002e03bc302847d13e60a5450c4017804a0d4400b85890b02007c26b84e700f603bc302847d222a442c71a8d9d199a0e6c33689e313d608a4112409584ee1f142c0815d0b1e198401289dd13aa273c4eb92b71fba11f2043c027143a00941a88d391f2e135c50885251c5a1c0413b870313b1009e01283510e3638b2012c027004a1c144a74027812a04540138017003e14cc85b807b0b02162404386050b26009438f8351224e38fc887839b0a3e27ba013c115012a009c052846b10a502960138581004a163c0a18660804f04544d98087004e055c81f4027804e00940438115136605b42c985810e3e02549cc80a5014e27ac4f789f30c76195416890e6814f04544d98087004a02941a880b1143a283450c85ef06b2113c05391068163009c08a816d06a20b44058863b242e43341ac8a0a816304540b685930b02009438f8351141202c419940a58b02045404a9399004e05b42c980250e3e) (q (ReplayFast.packedGroup 6 0x9dcad8465f82ba3d7a328c2770ca1197618d865b84ee2902329c087005119363268223044e300a326cb5704522e1a301c79b190517e622a8b928bab0a0ca9b45d383861eaa2e0c437028645d4077454799fa2b1422b8b6e8a8b017403c453b898e130c243865289bb038401244b5863a4a0401444b188764aca257c09b29060252251cf9525ce3452249c5232ad112461758b0085ab057416a43a588ba0e9213fc44504fd107e36294f2874309dca844373806e4db219fc1710c0505b60b6853a867b05d437c829485970b6428e42b1826e17e213cc1a90f9d099e1718d00846f028c248423185663df20b0c17104f1051e18b9078828b05140ae8553067e04642999229028e05742a9816100ea17520b0c223023214cc914807f045e37f20a2c1190a6648a403f8147144628ac117841e825304640948533245205742e0412984ce0bcc08c8533245208c4094815d10b608dc25a84a3096205840a286f3149d05860ae816d154611441ad8c4308d605820a2c2f315520d6422883a110ba217c612886b2642051211bc26705e604642999229046204a496d890f10f20464299922902ba08bc5548abf273e11441ac82371569099e08c8231028e28da11bc46b06e6442a118c15d0aa608dc1798013046108de3928119028e05741688a2d05da475429584928233020426e815d05620bb42a3816d0e9a339c257811b11f220ec2a2852b05a2477408c8765067a20f416582210e0218c41558237038a3eec13380951ebe04c47948cb110e915163d9815d0aa6221a26ec15d0f660ac41768a370aa6004c39288870a560b448ea849393ea2cfa158c08102ba28b40ae82b115461ecc2a9847f110e0bcc168923888ff057455442b182ba2aa41af87b302ba154c443835f02ba28b40ae82f30463234c489884d215e2912094c081023b05742a985d48103009408e815f0f1202044f6804104610206158811d06be051c13b8081004a01043c4847f13ca04a223fc02501d60d221c1c94109260c54a0b42b1823a0d7c0a387b304ee0094020878913e204a607a852f0561047608e835f028e1ecc56980250f5a1ecc0ae812915810ac63d980250082057c04382b08253254407580e105ce2aac29384511f2a0d644278ad6823b0d7c0a387ad0f66009402080eb02be057409484db023a1c1c96985ff11d2021c07a847f0706111a23fc9b905564eec4ab4383808203ac07080b905ce2504556843915710476094835f028e09dc08e802501ea01040af815d08d61dfc05c881b13fd0476043802501ea1ecc02080eb02be057415880ab023a27fc29742b1a2ee111c08782b9137105561a984468253021c094835f157d04a60a387ad004a057c090815d027a0104551893d158603841aa84470e4a0b9c05592db121e03d443c812923162aba0a3c15f2952051c3c48b69207637020a3c2b104ee02041c1802501d61e240ae8349152204840af85330ad213040aa82e722ee135c012804101d61e2423f84dd13e2051a26ec16d014e174c3b987470e0232dc983447f8f12057454e956d153d0e0e0af815d004a01043c494a906ea51040af85330ad213048bb80250082057449a8146856305743c4853302be502c0af94a90a6615a4260917701562afc01280eb15362aa408ecf9510fa21cc8c58ab481032a2c01280eb023a1d6c040848905622504a0b82e7055626e407042b182ba2a040128041023a057c15880870706277c6008355088e03d409443838abe2a0a158c0810f1210e453f408182be0484158813d0242057c60487ad01010ac601280410f12057c0ae835f154627445f480e105ce4b74487887905622fdc235877f011a02fc19042b18562462c055812686bf04840af813c8563021c2ba411d8242057c08e82b1027a301a158c15f0f6652a4542411d823a2a340ae956d151d047626e847f004a03ac3c4815f0a660574351816d05622f945f589c9138e149c3d9928913d215ac2608be7086e45dc1ea80ab014e174c3b987470e0250949cd941f10fa0d841af88730a8a2244a29811d023e0e0c33a87d5118218f2158c7250cb60094075878902ba1ecc3268bf313b6149c7ca835901c20b9c158465b8242057c2998569098205541739177011a15ac21b802501d6057432e89cd0cb5197639285271f2a0d64158465b817a0c8232cc1a31bc1195e1ed80288cab165438f82688ca701b4014465198c220d4545464f9c3e38fc3ae8e3c8c9b2fcc2288bea8c972d1477d8e51018e36e2323c3eb0cb918de77d8eff07d63be2319c0751ec50dc634c88c2830b367c0658df4803f1a44235801f0c4a10c41f0843307160e341b88d730f7205cc0c280a3047e00a2190c0f901ea00a20c2c7b302e608bc051818500520c8407a826f10aa1baa190c0f717bd08fe1ed82b8830b0c840c28760803f030400f823e8b7b36ac6d7819d1b51007e05183db003d08fe0e5827703aa07c4060869108d607a437686eb0f660ae411f81e110aa010407a801e847f152c0b98561014604c400f885504c609ac243871d01ca08fca118294864316f41904625886610c425e93dc8c0b09dc5af4603811a019401445fd98da31ac28e43e388460f8a2fbc6fd0eb117d60d495c68bdb06c46fd44fd9546115421f8c40899b330426681bb1f0d0a061418281042d13ee188821689b3175c2ee8216899b) (ReplayFast.packedGroup 6 0x32617194c120b206747d140b585c608ea044c24713cd016638f92e11995008e17185310e25002613b87bc8007057417180c91cda002482d813303aa40840428059018e387400190e500464374797808921d21b3c13b8479081a103c7f5805304a2205c3f08345016904ce171800321ca002482d80c91cda016404a809107f23e9479780c71c3a022487486cf04ee35746af815d08fa0e3c1e183b7025604dc098807d21ba43348338e99036a1f04197876909510326171800321ca022402c90e90d9e0574a2b40898f5e0166171800321ca002482d90d5019639b40668e1d00b604cc1058094801309dc17180091c3a000c87281f3204201647f581dd1f4a06840ff881d1cd90026171800321ca002417190e905c601647f582e303ba3e9401c800321ca07cc8108d5d1abe07fc736808900f201fc064881d034643742eb950500ba0ae465f8791174e1ef435091550a2e05b2064c2e3000643946c790dd03462072044c2e31f4a42840cf881c80b30b8c00181f921c9002636890e880070b8c00190d50192077482d8009019639b2004c2e30192010c00495131c39002617180c903ba416c3cf800382f6032433682710006075410b400385c6022470e817b20b6031c7368207204212741388feb1f8e204c3f7805904e6000c00480ed0f0509c6138827700b2290211fc277047d09c617180891c3a05ec82d80c71cda127410690c30192010c19f8277086e0c64850891d04e20592044c2e30f123fac322805b02f6416c3c290210c32032401e866d265a02241c783b721ba1d6486685a104f11e2620780c88c8b0b8c0bd87852042032401e905b00b239b404292c91fd6548c322838f076e437486685a129da4fcc457478583aa032202cc05902f70774064405985c60164736905b0f360324021866d03aa097202cc2e30192016470e82e302f6077482d417b85c6010c0e081a721ba3fac032954d07b60cfa02cc05901930b8c7d280c90f4e05ec3c28e1d00b60b8c6ae8d5f011243740d181b90f123faa3c2c2e3036606843d5417b85c603243d3817b0f0a387402d905b1f4a264486685af02fa203c44b9449071e0f0ca7690dc8f0b0b8c3d887851fd51ec617180c902f6080c04a478585c605ec82d87a71f4a1e147e347af886e24720bdc2e31f4a05ec70e87a7019207dc7f594ff0f0b1e14409417b85c6032402d87a702f6022486e417b85c63e942d180c902f6201417181f703e23fac1bb90208f4f0b8c06487a72b5e38723d5d05b03ee3faa3d3c2e30f4e416c0648fa503ee3fac3d581f120411eae0d08179805e0ddc40281788f4f0b8c3cfc0cd21a91e6e0638e1c8f0b201c3cd40c985c639b406487851c3a0b8c063905a8f370b8c45a817d21ba488c866478984aa42823c2c2e30192416c7368785019643523c2c2e30192416c7368fa50f0a3fac029819d29b2204c403817d219a0edc03f478585c600e4064905b1f4a376ca9190dd071e0edc2d181b529da4334458803722f903261718e6d1f4a35746af80c91c3a00e40e89021238a207c8cb870b0f0a43543c4879b1fd6376ca91825521ba0edc85085a3219a06e4455479b85c6539c0d18cb921b91e2617186e721d11e1617180c91c3a07448108e6d238a208444c922721ba207c385919700723e9487487892a460ef43c2478985c639b43368d5d1abe3fac10f94e7033e42840509505235a54a495140c980de0b8c7368fa51c3a032486a81d12042471440f9197116a4374911878586e643323c1c1311d310e661cc8f5f0eca3502167c4c5059d1e06218842d19e612f409585668e830b8c79640ff81fe2cea28fc2e30a3d061e0d981871edd06b60d68780899b13343a04781a00e1e047418dc88f0306ec4c5443b887620b4927444da6ca1132337c039011a19ba320c64123891dee105820902b11de63bc912522461aa483f43f987f20f8a3bcd43b210a1a9435990868eeb160c2c886610e451dc67ea8fd90ac63b0a3b2c4bf272118b6048812b00fa433c316413f810e03dc09f46998d323eaa189c5b306251d8e6988d8d1a5a1a9469a47178e221c5c14a4761811a0fea3acd05b21ba1ab487247579ebe4a848df41d383a6532c2258ac48e0b1c14607473d9fa61cf435986a921f11cf639e90f68ea70fac55146999fe2067483244859c0633c435286991d750b3e2618485059d12de25b8bee835b401c0dc81ac8ea3394c72b86a51ca91d1692a91c08e8338346c58dc88e7b1ab487e46ab8e7a1ac43558fbe8e7b3ecc3528fb48e730c0c3d242ffa56a110c17f84628e630d541d1472b840e082c3d142a9863a0aa203bc02f00ed1c9e6b68d750d4a35c2391c16f02e60252346c2690df6090232cc6590d191c7605d9545005104fe09f919305b11c4e3d4953c8e1b05946e0470580e62c42381c3db0de11bce05d8d448de304841e840e7826e17ec07385c88d9b1da43ac46bb8d22030c21941af835e3da232ac1750ca91a6e34d8fcb034237c234dc1bb0346375a32cc6591fe2068471146598376196234cc1bb0346379a346c68d1f551a560d78ea68d1b3dcc0d78dcc8d13115406b87e711422422343cfbd1ef606bc6ea46738ce62d620d6c1ad0386370a341c6f1182119f67c3925d1f9d19ee017950c8ceb18a430e80948ce30b441a3466f80b600a2334c48700f9197e240865e8cc7))) (q (ReplayFast.packedGroup 6 0x9dc3e044fb84ee1f0a26cc27713bd11ae13b8c1c885309dc587431184ee2c2a16ac27715f90ae613b8b10850309dc589426f84ee28a2094c2770621047613b8c1a822709dc5e2410b84ee3032010c22f004211ac03d92a480871c5414a402184ee16dc0b7855f08d6152c1178691003e010c3798487004249641c284e922ae10a46e384fa8043007c348822f02de008408e8218804308bc00f869108d605bc02186f30abe030c13b81230042006c2db816f0c161364190810b062101ee4e2853304ee11ac03d86d50d821894094801f0db204c405380c10226053c8a6855f0aca130432a8237230209ac1408310822701ec36a86c1271e1b6400f84d9235501ee03d8112825315b42b584bd19e9044e11793e480f701ec3d986c30dba157c23589c504de023409482d5085a141428c81130ac2155c0608320822711ac03d94bf01021b0c16a842d0a2214142af86dd0f662714094826f0b26235c2a5856702620ae421486fb09aa018c08980e50883224413144298022110426a42b984ee27142c9836500b209ac15c801123610b562af807b0dba1ecc4e2812904de1b0c235838b08520d9416a85090a361e0216ac429098612f4235854b0a6614742b38131107d04a613b8171115a265c4bf8129133509be13b89c508d601eca5f809f11ae0b8c3d986c30dba10cc218872f071a0e2c28b851904de05c4456899705a225fa137c4cf09a212f44e285930b720d9416a813106be09bc37f825b01d30cf4074407b88d600e446186c300f6230c36195af24b101ee03d932d071a10ca461c1e327c91a5670181bb0d29230638d87728a0309dc280413f8a7204fa459c8c508f122ae1e5809e8cab160c0b7865491174c0c38d934f1c5921d64838ef6823309dc08c44a990ea1b6c17140b985d202e208ed0bd1c0217742db829481730abc254409f823a230409088b3017222ac445809f1535047605c811d1182498454e48c1945622ce459811d823a04d2459c0b9065622cc54b88ab153a0b2454d48b382ba154c59546538156221a08ec0b90ca6047454b802502be010449891108e57021c257411d91560474174840b1535194e51588ab045204740838a9b055e50f208ec11d14d911ee055916501a5047608e80b981722a7a08ec8ab153604742558a42823b11ec515815f023911eeabb8a2a864f18ec00142db984a4ce208ec4f7015622ac35188c3152e46cc54982db08f608a41938653115608a435191b308f6230c27b830d0e9e44fc08e9062864f0c9c3d382ab03ee331a329c8ab05a22a7208ec277115608a435191b308f6230c27b8733209a1cac0ff900d057a1e9a05cca9b0ca62a5c08e802501ea047445582ed1166194c54b8931004a2304020808702ba111c05c8a908ca722ac2a9865291970b4424e48c3952e11249418a92918322ac08e815f0ca522fe18482e4823b0474459c8ab115e194e3298a9a915f051409a411d945604742528a96884f1a7c21340b9815602e49618a92915709dc53f4653952e5354291815d152111d629f82e086bf028c3294147828e43d204fc27706be027c58b8a9302ca11240ae847505a209ca04fc35f152e027c45592fb153d22ae04f82ed153d027e1af809f070629b23dec2770f8a00321c1c09d0e05027e54b809f25e10d7e1af944d152a28ac383802502be03ac1c192d3153e17fcabb88e9241e29b21afc35f1455046608c87bc8e07028c38148a384ee2a32449c8fb147d0c6636a86d70631213e06487af036a213a448c277057120fe37e86f704d10e5e0a78216863320fc18c83970939221e090844283170b640c546c7840a025225bc277096e11543634883810e057c06180a3088d22062e1887f82ba569a416c2ed0aee45423cec15d1555109e2a784270f3a17ec181447d894209a21cec00308fa1a9441642e385c60e723bac2e30ee904fe171813e8e470b8c39144f585c613d243ec2e317b119d6171867490f30b8ca9e464f85c6193a257c2e3095d179617185e490eb0b8c58645cf85c6173a052c2e3014921be171946a90db0b8c5dd424d85c6093213ec2e304f921961718e8e87eb0b8c1fa409985c60262431c2e31e650e46171839090c30b8c8ce485f85c63a52163c2e3058d1f5e17187d690b70b8c4d545e185c6178242cc2e321bd21561718d9490a70b8c7b5485185c64622427c2e31ee121261718ce8908f0b8c7f4484185c6436241fc2e321a120f6171905490770b8c794483785c6432241ac2e31aa51dce171877290630b8c735482f85c6435a416c2e321d520ae1718f3090530b8c664481785c63dfa404c2e31d610256171809490030b8c74347fd85c63c223f7c2e31a051f861718d208fbf0b8c69147d985c635623eac2e31d2d1f3e1718cb28f770b8c63c47b985c632d23dbc2e318f51ed617190d28f630b8c82c47af85c63f423d5c2e31f111e9e17190568f3f0b8c7f3479b85c63e823c4c2e31d911e161718ef48f070b8c6da476985c63c623acc2e320391c4e1718ee08da30b8c80546a185c6392a322c2e31c0912a6171909e893b0b8c86d447d85c6438a1a2c2e321450c661718e1e860f0b8c82f42e585c6431a0b6d09902d90a7ea808b6084e70b8c7954271a8ba05c419f830684a305d4134423b889647320bdccf1053e05da0b6c3030f45049e09381fb28b904ce18282e50f7d) (q (ReplayFast.packedGroup 6 0x1844197876f10c9005e09d800f0daa008409b81310256078c00b87e10f4e05742a380ef016a0f1412e40178276003c36a80210b6204dc098812b0a1e057400b8cfd05fa1f54308876f252a569c420864d091a20da00bc2270446005a010c5510a960592007c099001e07a43f7400f813204ec09b81310256003c01080e902d205740f189c503b61d643688115102e06d42a3416988061b4c1e081db000e0972074c021001e026409d81e3016a05a40748403047211e425f83f502c903a617184070a8e07a43ac4021801e04ec09b81310256078c01285610ac600840b485e50eca52fc074876080434abc03f838901d200849b584070631003e0f186c3001e057495781db2a81003e36186db0276078c0b4894f0bca101c4c7824b097a13441c2838903d2534c0078396831b007495740e98986120434583c6813304ec09b812b03c627140e28099007203a425c84bb0ac256bc957953b00fe059400e83c108860634361941b22ea157c3c780e6831b1f0c48f815d22ea12ba074c09900fe026403781e3138a03a4064813b026e04c4095818d086e1b6c2b183b71912076412e87e1109220d4414850f0c9a0fdc335425d807227142fd854503a71f0c3b782510b2e0bfa0c6c1e3138a03a4064813b026e04c4095818d03a609741c2936b078e101c1258319ab4e1dbc308425d82ba078c4e280e9019206340e9838f0132071409d813702560974957953b071200849b5824b095e184212ec1e3138a03a406481d3038a04ec09b812b0286021c3d382fd0f6a1e6c3cf80e7095e167c28486ad0f1a20ba0e9c54b0a9a074c3ec418d8d86026401c81e3038a09720bfc7930abd026607481c5027604dc09581e3138a05a40bf818d0472026417183cf1b9e0234203824b0b7613241c494d3095e17ec0a78c7f0cc108e636d8c890631063609d8169038a139c345823905c505fe09d816903c6271407481c50fbe1f843d887ab0f5e05fc0c643f5918a13ea0c6c137025617ec0b4838f063217941718dcf011a101c25787f90d46063218cc137026204ac20186db0ac64d7418c868a81d304ec09b81310256078c07487df0fc217ec9ea816907ea003c2689467079e101c34585bb0db62f0462743f582d205fe25f856109ce059434582e308061b6c45984fa801f04ec0b48137025617ec0b8817f001e006400d838923a20f3426a86db0ac616ec17fc30309f505fe0bf813b02d2078c09b812b0bf605c4098906107ea057c95d83092506023417f84030db611e217fc2e30eca101c022868b0b760bfc19e8c4e87eb0594a5f856329a61792074c1c527aa05c409d8137026204ac0b483f5086e033404c82e30f761edc07443f5827605a409b8131025608e40b8809905c61f6417e80e9811a0194051815d131e1a2c2dd85fb005213441c380e9189d08e609b81310256100c36d8c8904721a2c1d9831997561dbc627423988061b6c2b18479191204dc09581e30f8652843b584b909f601f40b29067084a43ba0b4c09f11ae0c64171840319c904ee0f189c50f0a202409d827d016a1e0c1fa802f08061b6c0f4871309521d042d192c5100a203c5da8895112e05a43c4821110561ab4a768239228d12a60f1878502761e0c1fa81e90e26028c20180b5138a20245a3883b02fa20146ad854110560ddc3c4413b83c61e1409d86d52b5e1a840658cb904e504ee03f89591076271440487410b46078c3c284a9071e0574043832f02fa203c44b94ed10561874361813b10c61dbc313413b8d861ee43e7812d027625841fc906709421dac17d8509235245c24b0c2732686151a4acc03903c61e1446b83b704e6032ca8986a092ab1b24016424d8606157a05ac9c5016a1504126484fa5420784a044847850e09a2064c0c9109e211a4a9c76f0f85253e18c88aa895320240da874086330c64254494b8a1243d24a4c5070a36155a171c3cb05c6027a3abc1e10ead12be04a84af0ed614724a3c39b013d251605384fa87e3028c04383f08937001c6b582bd05f90c86981809e82970b4424d408982960224190414b8146052a4a0c385013d03ee274809e811f00940af85330a96120427294a90f1e1e4c04780fa927b536c04f493782e2003c00c8065088524c61468890925f0f6c1af407ba15a067c7fa402189d20f1a00fc01f004201ec117809484ef08bc952413384ee04ca0b6c27702d91c1613b87048c9b09dc326470d84ee1c32339c2770ce51a0e13b8682802f09dc00b410984ee04220ebc27703ad0ce613b8338925b09dc4fb42f984ee0be214fc277053d24ae13b8b2c904f09dc41347f784ee1fda287c2770a1d0ebe13b83ae8f4709dc3d1492984ee4132491c2771945247e13b91c2825f09dc097491d84ee2e9a46fc27711bd246e13b950a922f09dc8b5491384ee2d62488c27712c9241e13b897e82cb09dc0b248ff84ee24b247ec277125123ee13b892a91f309dc5e348f784ee26d247ac27716a523c613b8bec91df09dc5f748eb84ee2ff2474c2771801239613b8a8291c709dc5aa48e184ee2c22469c27717f1234613b8a84918709dc60247c584ee27423e1c2770f891f0613b8bfe8f7f09dc60c478184ee2fca397c27716b51bfe13b8ada8df709dc5ab46dd84ee2d7236cc2771501189613b8a8a8c1709dc543456d84ee29aa2b5c277151d157e13b87be8a13) (ReplayFast.packedGroup 6 0x13ae29987ad09d30a1c49e44e7878e01fc04f408986161ccc04444b58e66153c25a44838906030ca9844cd80be567a264c69f07cd12fe0b2855687370e6c11c44bb92824aa2195c32b026912c60ae81e6895308bc09a4497884a25041e3448f8a7e1c9439f83250e02211489893070e8e147c4a291e4891b2504219448381864aea23bc09f27020f22014c5510052239c223408f811e1372239c0fb2abd11b64a0842e8877148c21d40e78256039a128c2510dfd0b2e0b982ca82771acc09d42cd859a182a234c06f0d29119e0dd866481330264346432d865a0c1a1a1c0870685046608c855e88871bdc36644418a4612c21eec04507b90c4e37b8312871f0e3c2754379871e0de21bac38f06e90f3e1c7860c813f0f3c04f43c7878e027a1e4c3c9013d0dbe1b7809e884b11a404f43b5876a027a1dbc3b7013d0da61b4809e87730ee404f43ab8756027a1d4c3a9013d0e9e1d3809e8833180404f436d86da027a1b5c36b013d0ec61d8809e878b0f1404f43bf877e027a1dec3bd013d0f0e1e1809e87670ecc04f43c18782027a208c4e7013d0e261c4809e870f0e1c04f4233806608ca201c38b22f50f9e20a88788313062440f43d187ce38d216bc68705ae06ec20c43bb8d461f0a14dc4c321050a1e239809e850b1c043b9426988da027a12fc6b50d4e4142064c4fb122e55ea03fc07f0a7e0eac1dd83b708060fe47ac803f06ae4c0c3ee887d053622441ab803f1eb20fe420183b707760eac98187dd10fa0a6c38c93010a2e144c43085830a020a3c683828504d254eca898443085e0322078c6ab03463fdc3528ff8819303ac0988567002e08bc3fa80c904be13f44af40c987023ab406482bb01e10a16143828485371c64132826b0a024c04289857f12ee0664232874f10c2160c208829b084a1ecc1e887f501d6145c0b28d0b0cde10bc14f83811e72097c27e442589f604c42b3441b80f63ec2208c5010a89100e41293032b490ff601a848e87f33d7c2088a0687eb0ff493c43e7a22a0e6c88543dd87fe1f721e6c7a309f50f2e22b844b15410eb61e589468747119c04f4397855e13b21c8c1cb00cd0e1655b805515690c662a987f7028a2d4217fc38115be01cc5b942cd85a22b220f5ceab1b52031c72041d7845e479a0bcc7050f7d04de48382d1132d03c634c85f51f15022e6758dc080cf019c04a861f0c4219d42c685910b0a15f42e583650836028c09b954101160d7c06c848702f2128403e851d1a2614f40eb8f4b1d7e3a2401b837310161fcc078871f07b9075e2c88675026e022c04a861f2a820d7c243862100ce172c2c2858d06ca106c0bc851d0a661f0a0bcc5510a96153c644891b29561704094894a826f16340338137012a172c2be92e101dd04de2c885850b1a025420d83650c4219d40f58533026e05e47ab864a82f307ac0bc85850b22163404a83650a6604dc051841b0b96030c888814308f214247aa417983d604dc29985850b22163404a83650b96019c33a857d03ae05e410687c3090505e60f58095026e14cc2c285910b1a0d942e586750f861c346058ebf1dde3d940bc8ed883d7163404a85cb00ce187c31081eb02560b342a5807d1a260f9ca438268859b07ac2c885850b1a025420d83650b96187c3108675059a3d5c2e081650aa243bc03e85091b050b3604a86210c3e07ac05180870b2204ac1d781650aa20d5433483a283d716340338557059a019c220408b8072550416c406782ba19d404380a305fe164403383db0cdd019e18c857d012a022c2e5858d0b0a164424b826d0c3e188433a838500ce006c243807d0aa21534a694067825604dc34980a306be1bcc19f806703d6307c0a193ad0a962eaa0f5c12b026e18c400581eb0722152c2848c7c872304ac09b869300fa2eac6778d7f0d161f242d78d7a870b0c64051808b0b2219d41ed835f0de60cfc033838500163b9477d8f511d6e3b3c0d98178870b307c0a184e9109d022e04a85b9012a100c2e5858d0b0a15f42c884970c3e188433a8c89011601f41978219070a030423c847700122f0a1c2c591125d0cbe0518193810e0582045c591012a172c05180870116100c136861f0c4219d4243848106be1bc438e868b032655041c2832f0452196a1c2c5150a0633846618d351a4e17f42d787c8865f2df43978b9916e221c4572408b81160c662dc80948117025433a8087014605840459541255d022e2c2808b11590bfe0b0821885fb13342e98cc10bda374217ac5db0bae10ca171cf4f1ea21aa477d42cb86aa1dea0c3c1870cf909e65d1910884bf1484974425d85d20bd437f425185a22ba2125c7850f0607043a0409381260fe20b6c92709f632fc0b64239879a027a0edc783019a1e120ecc53f0595074e85b809e82d31ce42af413b8b3a09e208ac20b012903be448897681d313a403f40b58b9a068ca324099908e09aa015c46302c9005e3e184fb0e9e147a007c13b025604c409b800f0042005c01585b10daa078c4e2815d010e07a4308876f095e569c6ad860d287e56bc8ac402b8daa078c24087e10d1619341c8876f2559005e09d800f0daa00842d88137026204ac0f189c5002e100c369922300560e3c0ec80b501321934051808701d20e443b7825e81d31b5436984030b6217ec30881d30ede0eb4128835502c902663f087ab107a))))) (q (q (q (ReplayFast.packedGroup 6 0x7a4051815d019602942c980a90d1614f42408411026e04fc1c4850101fa563438a83650832263c02e87351122099a054c19b015219cc16885f916e902a675b8f551e8a1b54361817d0b5e3d340548f50819700b44e281010196000c7a78f21063606740cd8913138a19cc22f84490ade04d413b88e2833b27147a7815d08a223d2065c101005a032c0b0819d04e5058635a845108b6111409a815d16de007c5b540cb805a05740b081010336032c0cec65d1e39032e06680cb0ce60c6c6d995af1c91066e29980fb0acd058613981db019656bc3504101848a040209dc617027504064e2810103aa3c4400182c11dd1040608081d5007a075406680cb10b656bc0acc5471c8d040608087410ffa09cc2ce825904ae200406f8881100220ec43183eb07f9040612c89c50b6e15bc12b89ad2b4e0404001883b10c61d4c139410183aa09644e2803d019a032c42d95af1cb2395401680cb0b6e095c12c856f2b4e27149bd875d16ea0facad78e4e807b3b941608f0c805b04040b0803d005a066c122886e820300b40d38101005a066c01e81611d821e2412282c11d8900f60168101007a069c0de8ec6807b00b40808ec303563bca016c161034a02540ce8159026a00f40168955197206a61718c631e021ad47ae402d82c2069404a819d02b204d401e802d197224ca0d2c159026a089c0ce8039007a16c40ac8ca9194e32e477d81a5078a186c30341a582b2117409a419d82b204d41138dae82b3058408081591b5a06743c18daf1b5606946d98245058236c20acc161020200f40ac86c92b5e08620acc1011a3605841a38eef02b209147134161820205840ea819d8b7a066e0cd81a1034e3aaa0cdc1012b923b0a0b0c03d2a0a075401e819b039a0584755819d079e0ef477c80370b5e0dcc406840906c607a431b419d807a3aac0e686a30daa1b2477f8f010c2606741f28f590c6d067601e82a5006e237477c4161807a066c0ea8161039a067475b81a9026a1b5436480391d763af430992cd03623d6475a85a707d6546c45c88952462103411184b6836302440658e4100b6567c1d8934906a603120d4c6af0d6a3af46ad8eba833707540808d1a82c307540808d1b020200f40b081cd1d9d058601e81011d86058436a8d5b026a1abc76a4161807a07540b081011d8e3a9c6508c9f1d8605cc01c8ed301221ad409a86c91daa184c448831d284653843238ecc82c304040b08ec303623a9a0b0c1a5033e3aaa0acc9a70203017c207810100be0564101820d0afa091442a81bd0f0636b415e8db682b300f4325810102c21b842784101807a017c2ee81590202391432589c503aa488c77f8edb1df2185c04285a72a6a20843ed819b0c7a1a8c294419b8f0a00f43ae8f051e061b8402b4101807a177410181011795056602f803d2a720754080c7851db621bc15e82931ded017e02f8eab02023bcc0db93d51b5d040602f8785007a177425681a90406080477b815902020a0c102819b00361f2c08485790f4906a601e85dd012a16c40d485d505062f2c32586d70c0d06a6437805f807a017c0d481b30c9654e40da828305121f5a0dac03d0bba017c04a85b102e206a40d9864b00ce0a54a9c81b5047a14720dacedf03623aa20d9c03d00be02542d885dd02e208345e587d700ce0a0c14c82a3052906a601e805f012a1b5c0b0c2270269017e02f8091007a080c05181a902c254e20d4c1eb036606c46d9405f807a080c2ee820126e2017c0d48283040a066c00d82490af207a428f81eb04461f2c0d987a51b6e21b417c41a980be080410181eb04fa06cc0808db680bf024401e95390072058201ec05f007a06a4ae593d5156106a60d4819d1d71040615d850e807b04040da803d037e07543eb820f05120e8428e80070a8106fe0da805f0496075442d81c1037d040602f81b50202070c0d48ec50582075476041c39e1e075494341bf9dce0b0478741b5848a00f2080c78903521d0202fc03d1dfa017c76181a31d56091402f8efd1d86068c75581d510dd017e01e805f048a1e1401e8ef102020aec1448ef680bf1e1401e805f112104067788785036a0aec1008ef680bf0a0c1448ef1057613f201ec05f02023bf477981c3007a36ba02fc05f08e23c7c0d48ec680bf3bf41948ef2807b04049b181bf0f0a3b6c01e82bd1ded00f601e805f2b3e3b6c77e820d041e39147808641238a3bec41083b70fb6226477c85a1138a3c0430c8efd0b8e3bfc49f9149026a19dc782875b050e1df42af41bf83aa4d8a080d3630b0a06fc080803d0352553c7634585a6c63c7c0de81a51b76103c768454184aa14864e28125824a150228ec7d7041a21bc0da8289032a147416087690d4214840de885b1bb6032c139457d841a1f5a290c769037e1d020dac7d7041a14840da86a10a8f0b0472141b58a421f5c1d0886f036a031c42d41b5aa7206d49438740836b06fc0da85471dbe0b043b44547aa72083c2a382c10f9e20ac12a864104e5151e75480071dd6271412a86ad0a831bac09a45218fae21bc76e820d1c8e32b465580c71b62017ca9c8cd91e1e3c4c32081bf1e1a0954783451d9c8e3bc4063832f2a6e36c2287c20327aa391c77880c71b6113f679d8eb3036a3bda007c00f068d10be12189412a2601e4217851100b913b605180870ca64de21a7c34f0269) (q (ReplayFast.packedGroup 6 0x174409d8377103222e44118899045619dc33c877d087e15c43ad8118827737d432282230276384c0b0c24f054504ee2d2875d0fa6452208ac1d51bda191410682928107020c7058185022a0bf44ad89c50422049208ac0831bea382c0c28e0d04d6383c0928161022a07546f6813b0422377215dce0b1c1a38241ca88aa84d737d470680831c161adc09a8db3138a37242cc85b90b26028c0988da504d6098c19e85c513460e540f38e0881070c6c4e2831b1c1a020c4ad8df50446383c35981350c8a38543678e1105761f4c46442bb9c1e19143ae8e130c8a093c6ff82c105760c4c6f640839bea383470786b3026a0c6c041831d0d9e3852041cdf51c1e1acc09a859d0c8a05bc70a86cf1c22184c04181d501460ca45a1822b0eba208c70991af04c2093c058824a8107383c6fa86b3026a38543678e110b3a19140ea815d1bda0cd445888c729da020c8a3433591520b448a4431b9c1a37d43228dc905fa0c6c70780950d66057409a8e150d9e3844309831d0cb60c5c6d98e070262369445282011c7220146ee94d1112a1034918432982ba23d437f8db32b061b7218ecdf51c1a383c3598135209e36ca18dcdf518ee31cc18d81350d5a384470a80931b6601f42b1878d0ed6142218dc6db1c290c4e1008e0685f71b5470a42f98c8a37b40a282e383fa0a4a165c645101e1f6c0f18e0f0eba190a163c2a30c890a0e0f981459b660514141809318ee31cc03e81310e5a0c4c13542a3858237fa141c64503aa37b470a82830f2a0a4e15e8e06850705143658e1509f609ce2b18db2828b37d47058273026a1ad470789c51b9205141f28407044e11744ca8e08828b37d47058273026a1ad470785b1028a385213bc76f1c290516813876f028909d615e8dec828b37d40a289c504e905166fa8e130c8a37242d682770b621b040f48135044e08a422e8457132a0b4c704875b028a409a13bcdf504eb383c35a813504e71b2470a42678dc2385212fc2870269095e73480c71c29092e6cf8ded238a3842122c90109f508f60ed82c681c308f409880e102ea1f5a11ec17301c107ae82282bb20c5076e0ed8c52839b05d40b982c7039a076e15e82bb202d07360ba817318a60b1a0e1c1350696117c4fc41c1a17242d435290ba837f406c85541bd81f613941bc41b58916097c5b3904a836714c43d984e88363158c69541a98ca2224449681292149069e07d894108ed067e00f8134833b0e2403641018a0a145c98040cd84120252065c387013d02fe22d83d081531de43748134801f02a40cd80a302ba00b401e80cb001e2dbc2248b6b014a006c05f80bb0c9502fe0cd8b6f08922dac22f80cd0269003e01e802d02ba066c06580a9001e029611f835e801f066c016803d08aa10fc5bd834b02ba032c00780a3010a02fc05280cd80b612ea05fc01b0d920e0405f8d448153066c0ae802d007a003c3398ef3015200f401684551495032e4c68455130502a687f8b72814b0e2400d8efd195200f432588ab1b5e0cfc031898f1d860e6477f84671d550216042800f1e090216254822119f200f422f844b08ae05744fc88ef1852078c499866d03ba021c0518ebf03fe07e42238ed916de2c7c0cf869f2b3630da01ecf5502020674042803d27aa4da201ec0a51e3a067401680cb079e00f40cd81e3002d02960528805235e067401680a902023adc772819f1d9e07e47a881f7238a394201ec0a904e6092401e40a582023adc05283731e8902160ce802d0196040475b80a51e8a00dc6dc80cd03423b3c2ee955100ae3d3c7a98085031d06963f480d2833b02a47728273057a067477d8f39034a07f47a841a582023adc0528f45015205f44028ee506ee07d4767419d833a032c09a81a51e9a1ab47a880a901963b9413981a700120af46c441a782023adc0528f450b5e00dc0d38272834b067408080a9044202540658eb7014a3d142d7803704e605740d281a78eb609d20d2c5b10f860bec7b6819a833b032c7e24145880e0252052c15d028a02a40808eb71eb236e401780a5012a3d3c2d4837b010b20148d780a91dca09cca9a8085057a39440fd8f38814b078c0524145814a08bc0f18f4f026a3d343528f5101523b9413981fd057a3ce2080c1dd014903367a68db9075a3d12065c22f014902a60e880a59df6003e016815d001e02a40658229026a02945b78cf9028a1eb45bb40a5805a003c0ae80a90196114405240cb922623d40f0881b0df502a6016865b001e116c052c27306363c740168229026a057400780cb02020b440f480a7007a2dd412382491036313c5c5400f819600b40cd815d010e028c0078723012a029409a80a9020203340aa819d0702112422a8b6b132a2b7c25d82eb040e3aca0cec19b02aa0e04224845516d62b7c13b84bb05d610641038db729c23cda080c095005a09cc75b8f4f062e0b442d48f392422203c3ed863d0c2608247a840a9805a066c48980cb02ba23d448488a70fd619cc0528135001e025439180a3010e02a472880cf04163d4410183351d9d02a605584470dfe02cc25d88e2814b032c0078095005a028c043815d033608a40d48673041608241658e511e721bfc059829f0d3e238a007c02d02ba032c0cd863103d2003c09a8229122623d433984930a463adc772889d10d617841f983d707b23162007c02d001e) (ReplayFast.packedGroup 6 0x4c04022916d042612fa00ac10d05ce012c0ae805f025e0edc1d9801502ba0254362841f0d1606bc0498479001a09f4240854d06010436173804b02ba04bc1d981e5021a0e4404a85bb0d8a107c34581af012611e410a85370806153418287171a8604b48f7410d83ca0b9c0ae805f025e0ecc00ac22f03fe11e434f8015053e4514a63810d06bd00be7c28df32072397c7e6802f009e02d200ac583002a241c0e6899b0fba491c08c41e5857a0b9c0ae805f025e0ecc0f282110b0600543ee9247026d08460ae822f08f204d4173812f076a078c022821302ca0842109c22f039e1002108cee71dd21a9477541e58096057409783b507660e4404a821b042e1e8404385bb0d160114032853d01ee47bc66e900f1f0a40f471c9038835f16ec0f241ad857a1a6c6e281af1f05017e108812f076a0edc025805f02ca06b2108c04b025e0ed41db805f115a0b5c373815d048a11e20e7c0c302ba11e202fc171039e07dc0fa805f228a048449b835e80bf073c09783a703f207dc117805f02ba11e421a85050a3212fa0ebc2fd03670a3c448405f80be06cc09783b5074e0edc02581d703ee07e40f681f502ba45b423c84350a2e078c28f87c3044a091c11e41d78366073e09783b5076e012c17e832f1121017e0d98131009608bc02f41bb9a5a330c0dd8c6a836b3d6c5a68dc0836704c409783b500960edc0d6ce0308d234220bfc38105fe148c2ac889d10d611041f78b7f09f22e0a097c17f036a05841ff94d10366012c0d68045010e488c0c285830b2602540eb81cf018624040aa8131234a12f4097810117b5073e0228691024607160b2813c82471464091871c836b08bc0d9c16102ba19220d6c5bf030b0114258417f808a05741ba416187fe01140f383750b7e3eea0a2c0cb067904ee352882a816308b409a4059826a10d43bc856308f101462128134809705747af85c30096079c20883f90a02197c0b7853d2b1a03f412780590162014486083a3050e0e9c0a2813d027e15a44a489c503aa077428c800902c2239c09d416186061e443174145886e03f4ac68715049e26b4280856302c205bc4e281dd025602a40ac84d511ce00440a24161804a05bc0ee8087046e004406281458ca2095c84640b180b205747af85c30096079c208958d049e14f41fc865f02de1d5c0588145013e13441c48236828b1594ac687150a0205bcaa780792a2601740a28685045e2714375414580121e443c98521039e087a058c0590b86012c29e815d1ebe079c20885652b1a1c544d680fd07f2197c1d4814503ba02c20a2c6d5285502c62b28955004a14040b780b109aa00443289557036a04d400f8419052a072c3b082188163009428084d3252e1eb418c405982ba3d7c2e1804b03ce1044ac687150a7a0fe4280865f02de05140908059138a07741af8087021a0e2423180b102b205842af87930e61058605486ed252d05668b485df052902c60ae8f5f0b86012c0f38411028a197c0b7958d00b20d7c1c4808708c604340ee89c501fa1c5412783f92446430405894c700da05fc14e8603015102c60b780b0828b05747af85c30096079c208958d049e0fe4280865f02de059409f89c503aa07743eb800f2446430409d88e702fe084c054413b90de216c063815904f9045652882d10cb5020e3288b8e80b3098412792b4800300040ee8001045e000402c81d11bd9016609a813b1c1e020c70886a71c161a9470680591c2619146e48001044231c463a92231c120dcc40282cb235e0fb41f491c501a20b1416187e7111d020e00081450c8a00040f9827480b3016408a8dec80b304ec70781c50c2e05846e485a900b216fc041881f1042465c3ed88a51b4a12548b683dd07ca382c31f951b0d62384417c8e0c810704ec70794fb1b3e19140d9800080b31914151813b1c1e38240c283eb1c16058400081ad0106000470a85b30df2460446f84e500b1061616381611b92382401b813b1c1e16a430b8083054a0dcc351880d08120d9c2449181030906b60c286e71c2906167068dc9000204d43528e1103f207fc6ee81ad07ee367a0b0c1610c8904ee0f18000810709dc00086450106073c0b08dec8107383c0418e0d1b9204546f6815d1c2a04ec3528e1100020b8c322414583fa381a09dc0831c1a16743ad8001026a452437388bd0576465c8b688a51b4904560e88000810700040418e150dc61dbc09d81851c1605147048115100a46bc0e880010c8a37b417c824b03670af40fd8e06830b000470a86e31c1e04d432286a71c22247c14182751c0d05161e783b4827746e4000411586e63722041ce1504e6020c09a85310002382c22e80fb0aca1dbc70786a71c2207cc17c40838a62000411086e50366173c0ae801f1c1611442228c2f16d623c42b98c2c800337d404181451c22000470581151c1e1aa41338134822b00047058e1504e6020c0008e0b0dae38544a98df50106000470586d7026a385411482270c8a384c3e1875b0b1e19241da8e090b560b4c4e28dc88003020c0a28e111bea1abc09a82fb030a045404a800104065732000c115012a0614101813b022a37246fa8e0f0106051470886af026a3774000815d087e19cc00f88e28277045404a8df50c8a061418b82071c0d045604181451c22383c3098df50d5e04d421b86ed030a07546f681151bba))) (q (ReplayFast.packedGroup 6 0x12c11381bb019207d40f681f90e4e001c15e839c819304bc02583b7076a0b5a033c1bf06890196097801504d2044429985bb07460a1c2a583b300961a2c0f481e3010e0324a54806700ca337409691a482231204345406980d20a646f2410d8b4608ca064c68b026204ac07391a50eda2eaa04dc5330902144c446409982221354399800880cb12042578baa808f011c001406185a20c9a02fc7410276000a015c2410479005e7de8fc115ee3f0a00ac01503d20184025812f076a005400b83ff0bd6081c105802b03920ecc054804516ca017c28f87c3084a140403280c50036026c250809911cd026e26280c880cb081c0b983370a5e121c316405f8056012c03083dd0afe15ec1ff8b65008a04bc1da8015002e082c2f58207039205cc02f83a707660194297823f08c9019628d87470a1a144c28380a9086e019400884d522ba1c8448e829f084a14d41c084e1029205449f8889b15d633dc5c140658a3614342898507015228fc12e873d026a1094062806311ce457439b401780c20ffc0158015039205cc02f812f076e01143ee801708f2026c032820504121b3c347853b110e21f4278829f191635e403e4065802a012c03083ff002e026c015812f008a1f742df857f0af60fd40e48173076a0e9c1db83b30152019408682010a7604cc280828b03320992099c12912ee24c4231410d809604bc1d983b7074e0054030805f00560ffc02283f50fba15ec2bf85bf002e026c1da80a900ca07240b98887053e059405b406582e6153c032821d021a1e945d685130022554a086c54f098a1f2c3c5847c80cb0c2c077401780c200ac09783ff008a0fd43ee85bf076a109403280170151019609784250a9a00ac03083ff002a01143ee85bf07ea07240b983b7040a0f8c34f853b00ca322c00b8852816f3bdc6db80c71c99019603e851f0a1213c2030c1d1002900ae00a81d1025e0edc1da804b06d2018423c81350766017c00a81cb03920db41b7802b02e60e9c0f48065040e030c060873d053e097425a8a3e80cb04bc1da804b07660edc02f8015039607241b6836f06d200ac0f480a902e6018423c8065024614e424083a7043a56348b6855702ca245c2314065825e0da4030847900960ecc1db805f002a072c0e4836d06de00ac0b983a70406080421a84010a0a14640b284f10aae07a43e1916d02010186097836906de0db400a805f076a0e9c1db83b3009610940e581c9005608bc0e5817303d202a403080650406081c05b810c80cb018411781e90152026c24081cb02e6019414a81330bce132c23081d9049904ce29c81c90396364c28093b8821b05a438b851e81931e942af40658e2a5632030c22f03d202a40e5806100ca1e3c221958c80c3072c0b9820300c20a5405bc5e711160932032c22f0392072c0b98887043a019414a8197019101960b980618b0e04ca015c17303e6082410583e3110e00ac367868f0d0a13c414f812b026235e441f8d12805711e434e829500561bdcac6402b8a9a1204250807d234a13c43888338802b00ac025815d00ca005402f812f076601841b680b703fa025492381ae80cb08bc03240b7890204d423c80b70a9a108c34b869d0d3e0a5427d82e503b61bf437c84a12b4d0186025815d0056043400a812f076a0edc08c822f03f207f423c869f027e13ec7f9802f220239cc71280611f5904fe02581e302331a2c04a410da8ae2bd4032c6c5012900ae00a815d00be10dc1ab802b044208bc03280ab039e043406987e50fce21ac450815116de2b8c5c2835d0a4e4c82086c15d005608bc23c80650182073c097813500be00541d980b70193059409f40b79306241c05b898c80cb0574015822f026a017c00a812f076601942c18983120e26341ee80b7a48e148c09b849e80cb04bc1d3815d005608bc23c84350a32141414d8963076a0ecc03280b707ba0dbcac6916d0aae078c09a81652576118c06488910ca2070205bc065025e0e9c025815d005608bc23c843507a604d402f83b5076e10dc1ab859b0b7616fc1b68101016e198c1ce912d0eba193c7e08e7f200619ec89440b797262dd405b815080cb04bc1d3815d005608bc23c8435026a00541da81f500ca16ec2df81010f8603de87d91030d4a4402032c12f074e0574015822f08f210d428c81f507ba0dbc10981c480570194ab8821900960254345812f076656340258087012a16ec3188391002a057402f812f076e10dc1ab8cdd09e200ac2a8854f0a9a05fa015c68b025e0ecc923916d0d16120402285bb025e0e9c1d9804b0ab610942e4883f06ca178c01540658096025434584810b7600540ae805f025e0ed41d383b300ca03dc0ba8907131a140447692472b1a0a2c4cb87011126264a07bc12f076a012c1d9815d002a02542dd868b00ca03dc06084790db6012c0ae812f07660e4404a85bb0d160ed400a8065041a03dc06084790d46017c05e8631074e0d5c202810d1db23d6c75f859f1e09043621b817e81ef0ebc09f4065811a02541c882170f42019407b91a519ba41ac87d91031c723eb200ac04b02ba04bc1d982e7021a005408c8391012a086c10b87a1010e16ec345806501ee469466e800c82330434117800d0f8608bc02f80150232073c14f825d25a228fa08cc2e7002a14fc0ae822f08f204bc1d3821f086a05c428b851903c6) (q (ReplayFast.packedGroup 6 0x224409a841b01e2017c28484a680f701ac033801f045e00ac03d809b0162087c064830f007a15442da802b029a181c27d8d832279032601580b782ca00f2058c1d1003d026e035801f045e04d4015808388ba115c225845f091a0574614407b803e078c0358067003e08bc09a802b009605ec03d80830896036a041c01f00ce00ac117813500d6221401e81d1043e13ec187816480f70114015807a80d70114015806b00f710cc218848d0d0212f41c683e106ea079c2c185bf0b1101ae015877f00ce007c03581d1043d01ae041865b0106007c0f7806b00ce08bc09a802b009601ec7da8e5d1eea3e042e88053238a207c385819104da026c7d885f1085202cc475409b879e0ef400581ab0135020e00f81ef00d6019c015804b010601ec7da8e5d1eea3e042e88053238a207c385819104da0ab404dc8911f3501ee035854b00ce011400f822f005601ec2da83cf075206f41de800b034206dc04d407b809600ac00f806700d607bc2a5822f026a05dc03d85f30372068c07d83ab013733bc7f0828b112101ee033802b00d6444c7fa8e7700f640bc2e88053238a207c385819104da2242041c01f05ce01ac11781350442291c51188bb01664fe2035c01f045e04d4015845d091a1dfc09a844b11ca112c5238a2f09562ad2033c067003e07dc015822f026a020c22e848d008a064caa7813508ba00ac0358069013603ec2da809e813700ac034813508ba06f4303809e80d305740a14067803e00ac1178135010611740f681f5008a178c0ca954f00d203ec1e688910ca2019a041c01f03da07d4022822f026a00ac0f18083099a0ef40444083803e078c0f681f5045e04d401580890b6a17747b6802b003e08bc09a81f503da078c04481f7008a020c303408990b213cc15e9031205e1a94819400d96820032041c171032e178c0ca8069098206f415b87a30351017e2c7807e8003194444881870001012609891fc80871bbc058401f8086007c10b802b009207a40924049805601240c2805f02ba00ac02495a700960e4400f87a1169612040c283a90772010c10e8715052a1764280808309aa0d7c072823f11d9020e240806311ce508c181837d1c5d00862728164803f010c015804900960e4400f8551061e021c01084810a720574022818508220224ab88219088e12341aa81e90106172409280d50c550226090814f0279007e00f802180560124022815d0fb9007e021802b0092012c1c880870a7200840ae81851eb201fc20883ab024a1ddc0f482192a82031400f942102ca146409e402182ba00ac024818500be569c208848100960e44044800f02ca00848a6809b012a1dbc33086d5028a098a04dc15d040e12342e4878f08850226240804b072200ac0ae81850822017c00795a700422244185828b064204e44a085c8810704c409580212b4e1bdcaba4043808a010a034c5dd0195010e0158049030a010c02fc131001d010e0ae802b0092569c3ee8185082205c4025839100861774aa780ca809316ec2da8124805704bc1da8015050e04d4032802b0ac6020c49f8083002a00ac2b18069010e01940978287026a0e8c13483b5074e0ecc21b804b0092026c02f82e7053e097490a8a3f026e48840448948809300949058127009245b42ba859501dd026e2a5805f15f607ec3a880b70046026c094828b033209948b68262816f52e41284083802a00ac2b1855d00d2021c032812f050e09a41da83a7076e0ecc025808300da02dc0ff81f315f21f5c02281750a7603247718f3d1e763b2cabc8e4c8193152c14f825d242a538c51f809905b102de025806500da020c00a802b0ac601a4043812f050e152c1d383b707661c8c04a804509ba082c29d80b704ba0a7c51f9215013212d2036c1fd019901a6032812f076a0edc0258069010622b40fe806c810707e4363406d915a13d432c81f3035901a60978015050e04d4015856300ca0ed41db804b090a0054032812f050e04d42a583b5074e0edc1d9804b00d21d8c0eb4069802a00ac2b18065025e0a1c09a83b503ea07b40348727000e0af43e74069802a00ac2b181f503da0114138812f0a960e9c1d987d700d21f2c26a402b825e00541da83a7076e0ecc025806d00560b5c2a581b3044900ae0368065025e00541438135074609a42a583b5074e0ecc02585332abe15a401583910e461de404a85c9025608243048bbf002228fc12e8891010500ae0978015050e04d403283b500560e7411083b30a6615a4aaf83a304d2011409880c901ee045c128811b02c60db4096839f05ce08ec523412d84a2046c14f865b04760b445c04117a05221f207bc06d00ca04bc00a8287026a0ed41d383b301ee045c44840f7aabe152c14f80f7051604a2064c58307ba230409b402b844204bc1d980152abe0e8c21b866d03fa07cc015895d08b2261a015c12f074e0ecc00a854b0a6615a413483a300da012c1588287025618245df801100560e7c3aa88910b7e25da015c609177e45c42c3802b01ca08f2036c0c9025e0ecc00a8487098e01941438135076a0e9c1db804b2abe04b43918779012a0d7c105820500d904b624084c5098e01940978015050e04d41da83a7076e0ecc0968045010e0f742c1853b03f607fc3938bad053d04b628984c5218a07d40fc829f0e4d0326032812f002a0a1c09a83b5076e) (ReplayFast.packedGroup 6 0x2914484889b226235bc9a08a3e8037057422a8449154100060ae80010ad602e436c84550a4623ec007862509c2155445387eb00e2006c27b80d50156104406780750cb5006e0ae8071000215ac2b680dd0e0238b4060801a81bb0574000862501721b64291845509c2155444f88892532196a038c15d0172000436c852308aa18942708555113e22242b5832b11462344038856d0726196a038c15d00021b6405c852308aa13842aa889d0bfe15ac19588a30e0e11bc1b08caf11fa23fc2a1800f09ee1d2c055950701ba047c076866b0fda1f1c038865a80030004091832b001e2544381815d01722aac48488a7109a2b4c53d82e9215e2942091c15d01722ab448488a715aa21340918a7d05d242bc5294123801e255c38140018002294c05c809d1212229c426889d1b4e057405c8525001e0c3c06080e100360b448e08701024638b409a8fd7267a29ca09aca79157e0ba442f4123818212a4007830f0f421c0a04ec15d14890006000815d044602e455492f10566229c42691e0800312a4007812302e205bc4ab809d031a0002091c0b90446149416880b91212229c4268455001e0c8c17384ec81ab14e424085510e6613dc473808d2326195a05cc0810246020405c8ac906562b2c30580d514e902e60ae8081154a14ac5638a750e524b2c05c860b15e62aecac687010e8a491205cc13501022b1c05c84111576182c53a872925962bcc564832b159603564168a4a8173003c06a830f0102182c06a832b15920b44563813514ea224405c41358102048e4a181158e06003a06ac081071e035426b8ac715960454564855f0102182c00782d104f60bb445f92ca822b05740408acb158e182c0ef82ed0556472c24740d5810203f41c740cb82ba2ab2059c15d0a4a148c3c0400f82ba020400780b30c1609bc2b58c650db102ce0ae80811aee05740408165095200b40598455148902ce0408165001e12a401680b3142a294a059c15d145a28ec51b80518a465352007c08102ca12a402884370166116c00740b382ba02046bb4051865602040b280cb00a20b341a3405182ba032c08a805104de1b647ce856c80a3032c059832b010205941a382d100a228e2065c15d095202cc060832b010205940658d770e4603540168a2300a30574254802d06560bac96c838500a2137c7e4889b0056048c29282d10592052c215883b07d22aa2091c32b14a103560ae80811aee0594091826e816702dc040c15d0aa6020405981610fee22bc5a8832b026a0354222849d05a22b4c0ae80810aa61fdc4578b51065628e4009879c82c30574040819f0aa628bc18f8aa0816702040cf85530166058418f8a2e82c30574059819f154102ce0ae8081016628b405981bf115e097c0408a3714760cac51c8439146203f40b040b384be0dfc0df80b3037a3d2443d8803267106f60ae81bf115e097c55681bd069e29ba0dfc15d0102154c3fb416189ca14cc0b08498837b05741bf827f05de041c1ad8aa8837711348c541b782ba337a0d9c10b06210606470807311d5042e0ae88ef0026042a091c15d0952046c01688f50dba181448484e1113a4eac0c088e30df6021c0518123027906be121807907120f1a0d6c1ff003d06ae09f801e835307cc00f41a7871208e20d1cf4b1db23afc7ad80b5806e02d2024c6a300910266351809883331a8ca2b40598d4601620cbc6a30c9106563518234826b13ac09a41938d4611e20c8c6a30385061e35183ce82ff125c09a417b8d461ef20bbc6a30ee905b6351864c82d30d4409a41638d7604d2040c0810269029e053813482a31a8c5d541458d4624a20a1c6a31245015e3518056827f1a8c40a413b8d46247a09bc6a3068104ce3518926825f0d9409a412d8d46560208bc6a32855045697a813481ef1a8c2c540f18d460a5a077c6a32011039635192ac81b716e409a40d58f5a04d2066c6df0269032e36d813481931b1409a40c18d1e04d205dc59302690026351800881371a8c27d408385a20c1a03fce7f1cfa1a94740406980d23f0a03dc075022901a6740903d103a4012031c0fb079101262ec8606803f057400dc067008a00ac00d81e706ea16fc02481e08037019c2a5801f003607ec022822f005603ec03487972a2601ec04f84770902534c2da8063227a181a03dc38929a501a600d802b128210b428b806701f614142b283df0182011403c809f034e16d400d801f03f60114117858b01761ce411f8a070011019e00f801b00ce011411781350056012c03d845d08ae117c03485bb0b6a0dac0a18b6f018201e40bd40698056007c117813500f6117422b845f008a01a40ae81430fba23bc4a0841109ce078c61a82d110b101a600f822f003607ec015806901060212034c01f003601ec1178165018601a203dc01f003607ec117806b00f601fc041c58b02d901fe015801f003607c40fd822f026a078c044407b803e006c0f881fb045e04d401585bb0b6a0222035c01f003607c40fd802b0019017e7db8ffb0346445200dc02b00d6006c04d80b6803701ac00f822f026a00ac041804500f601e4025802b003e0114033806b00f608bc46e8019003a221c0f7830f003601fc02f850901633edc7fd8e79103a40d203fc13500562214284815d00fd006e03d801f009600ac117806700d6011446e8019003a221c187801b0de2)))) (q (q (ReplayFast.packedGroup 6 0x32a0b0c0f505e6339c422832502c211fa0f3c1e7017d07b60c9803c83cf1e742a9802903ce1d3c0ae8165007a47e40c9415d8e9e14fc0878121028a13dc18681bb0416057424d41e7819600a450a806501821c0a000c981000101fe03f80008333221400040898112000204cc09900010186030800082bb05740cc800080b300040ae805883cb05745a5419782ba065c0004195800205740ca4193800205740c941df82ba139a0c3c1870001076e0ae847683b3057439541d7873a00020e7c40b000105ee0bd800081ff057407f4177800205740bb416d82da00020e5c4a3000107260ae8904838b0e9400041c382ba2d420e0c15d1aed06fe0ae8826837b05743fb4105820a00020ddc15d106506de118800082a300040ae8150828b051400041ab8cfe00020cfc4a50001050e0a1800080af015c000413f827e000209dc13b0001064664c8000831b0a9c000418b8a160002099c133000105fe41c8000825b0574096800082e31074000416990b200020b1c15d29c5045e000815d022d05860ae90fe82b749ec00041598956000207bc0f70001055e0ae8b64829f0574129414d82ba313a078c15d01e20002077c15d01de00020a5d2c30001052694e8000828f05749dc40e581ca000209ec417000104e66978000826f38c4000413580020574a6b412f9bb20002091d17f0001047e9ff8000822b476400041118be2000207cc227000103d6114800081cf18e400040dd8c6a000206dc6a50001035631d8000819f05748ed8000819b057447a40c982ba2a92063c15d154503060ae8934817f057453740bb887a000205cc44f000102ce2298000814f115c00040a588be000204dc6b90001020e22e8000810317bc000407587760002038c15d0db101960ae8a2c80bb1af4000400980120002028c6bf000101160ae80012506064a014c00102ba0114014805102ae24040b240518002011422e843701f601444a0869f003e1234ad783c88093057425c84c102ca048441940458002057422f845d08ae10dc022804902ae23bc3338c35128208a46198065179a01c40ae88ef05d60172038c00102ba117c22b804911de199c0228c35045230cc1688c6880cb0abc15a405d89062c7a024c001008a117421b853301f600242b24045800211740288941008a0574000843708ba03ec27380510a960124031813703550126051800108ba10dc2179513009211b42d985b1020101460ae83cb00010116000815d08ae117c552403f81360002014c00108ba10dc042819b013600040ae845708be117421b819b11de08a40c88157010a00a41f88b1f02ba30cc477847502360e5c5e640298002117421b819b0775006e000958d0e360eea00ac4111995003e0ae93d08003057405c801509ae00045548455292e226c8988523007e003a000c15d001e005426b80b900021b642918455292e226c898803e8003003c0ae80b9000253543a1814908b60c82007c15d000202e400d800f11460144555400f82ba0054260800f0242000400d87250172135c01486d908aa0cec173815b0156525c44e889b10e62ecc3a48525018623940dd8fff0822104c46882bf0c1d00a605c852500365354000401b82ba02e456985250c4a00043a4801509ae2aa422a8c9514f2253408a4015803600542f48045000202043fa8029113e222402e877d0abe226c89884a91a922b4c52782230105017645188d10c4a1c1c9e3404582ba006c014889b226202043fa80b9029200fe0538001001e12a401f87230089010e3c3908b0e4a2b4a00dc15d002a17a400080b9001e048429c813d248e45bcac68d3723261c047ac81e7168e0ea400d80b30c4a528c27087250e11006e000877d0102157c05c800f0952058c00d8e35093a051c83c80c7029e39e200ac0010efa020400a8043248e45bcac6855f0e2a12a43918168808700040078029113644c402188fb008b1c0c495404382ba00a444d913101021fd405c8149002a00fe05c8001001e12a439182df1a921c0c53c402982ba02043fa82dd017100560ae80b90002029c00a80650c62052404087f5086e155444e8da7005200fca6a8ad2807f05740008631014e02e40a480810fea155444e8da700521d2416888568053228c46886250e922ef200ac015099e00043be8081014e157c05c8029007e090c1e3403f82ba02e4000877d0102029c2af8015099e00a4262800f0242154401f88250b76078c29e958d00861c540c681588053263c0144015817200043be8081014e157c02e8015005201140ae80bb01b602e4000877d0102029c2af805d002a00a4088800f0242154493c81b70a7a563404f8941027255d2014c0bf1155005602e80010efa0204053855f019a0054052807501f203d40078131010e00a447d807112a101d6000877d0102029c2af805d002a01d4052c4c3191e35f41cd8d9080eb0574053800f00ca27144338655010e028c1aa8015019a0174000877d0102157c2a8846300ea13c405294d107161084097883f00f90296051808702fe0e1c1c480e7025e1bf40c54075801e154447380a4802b020400a406581fa0194665405d807201d4064800f0aa2036c05d8079003a01e4aa782cf00b901d60ae80010efa0204053855f0072003c0908551010e06bc0db882502220eac09e846309aa05340e6407182ba02e4000800f005a) (q (ReplayFast.packedGroup 6 0x154c01740658d3e21da02cc05300b2154c032803f0e9e189400c84e1001a47e40d5856c80cb01342b5800d0542014c312805909c200640d580530a7e003447b84c880b314fc00c8141001a01340d981bf0f52074a029c00f0c4a0064009800f00a600642a9800700b223e2029c00f0c4a00648fb800f001a01340038075054211aa00cc00d009a0064214890102390066007801900a6001c15c8065001e006402981b30166148c688889f1112138416a815b0dfd014e0068901009a15aa00cc04d0ad609bc00680251b36057c075801901fa003c02987bf118603540e54053801e228c0bf88d0801b01c4029800c80e3003401280e100e20c3c0af8533028600240ca847280e300340268071004a366c0af8041010e13642c04071801a23ec2a9804d066606fa034c00f07aa029c08d8b9f09664e92006c60b001a18942b6800f0a4604dc32d400d801e001c0268069001a23a43e088d3016605740c0400d801e01c405d8069000e01e40bc8075061a13dc0a281930416003203cc06900e2003c05d815d02c901c6034804d0d0613643814069801e01a408580b303d901a6007800726820ae4032c911009a11d414040599f3a003a02ac17119c50136026805502be014a02ac00f0052182c291804723763464472826f250615b2026c00f014e013446880550c16067c9e0826f11360484898933f12550156007804d11a223ec029802501c203ac1738041268224ac48585ff1f2a006404388e5088e1894055814a80a7154c0de404d81fa14e42ab812104de067c30581e100561d9a023c00f0a460f5409e4045813e00ac11c40398c620a12017c0b9032e00f200cc3a30335003e038800f017d00563a68104801f003c00a801902be019200cc07105a21d6c0bd401580e211fc0ac809c80230b443c2400f80220324060875b08fe003c00a80c7011e0024a544015804a03ac1a480708023154c038875b00ea19c2007c07100ca015423f40078eb6003c008800700ea0b441a240078052001c56380110eb601d400392cb119601140e040118c16001e0c8800701661d6c03a852b002224248dd889b023a30949b081130e664bcc00c40118e96001c059800f0eb601d429580d51a2222746d3875f2b0603543ad8f61022e5682003c52b01660054688889d1b4e1d6c06a874b02721d7c383870100ea344445088d5000e1bec0b68010802b00540c88428802b02cc3ad80750a560354484889b113a44c46d3874b025e04e43af8701000e230c00a88eb0326062c277811d057e0c3c87a4015a50624040899201023900460888050801f1d6c007800100220054383862480330a8447540158eb6000403a800f11a20354ac684110172001a008c74b0a5603543af890323c6182c05994f52782344426b958d1185001e07e8007029a4462007c0f505560b44a238138800300042d9818701ca04fc208801f1a6d001e0cb802b00290006003850104b6092400080250a66224400880090032003c32a89e7066100660438009047e224429985610ac602340958029001600640bb87d11a5607ac1af807b07120a2a00cc0ef03a20c2c044849b02c50046000823f1122096c012824904b2001c00c808d002208f414482d7065a03bc0fd81fd005e05a404b807f058220747ef4011805207443e88dfd03a205cc0f480a906be0044102820b00f6067200cc5330ad252a407d8157011500061248259000e01d44488019007203bc0e8832f047a0b5c0fe81fb000201a201cc07500323c1400ec0f501f2196a00cc165024200640bb870280330c2495d81f10479003e296802b03c1001e12d8019000e092400780090e662242007c89104b20064003828d047a1cd414886f50486003c01285330aca15a41d1808d016a0744029400f839a007400781cd007256bc0488079110e01340b281a2803b45bc69b8539052a053c0e886290c46049200cc89100325664074838f078202140b295af257900660748074800f140401c8259112256bc2a280792a9e096c12485030986120428885150032007415480f1001e06bc2ab800700da0162003c1d113ce07f400380091b32011c06d8d90812f3ef47e180db1f81023607a80f90dba0334ac186fe80b73e441d180fb011a025caaf80c50406082c02d8fd9210e37f460594ff1026201c45a907f076a05f4837408d815610dc04a8631011a01440d288d8811b03ec1d180b50056023469d8d3d0bd208e4267955f07f502d6046805b2abe0312029ce6703723f6402983c320fe3e441db80b520dd06e67338f91076e41bc01b83c320fe16840dc820503d202a20dccf91060e34ec69e900f04aa414c0dc912f100a46bc8e29087041e0af4835416982d2158c0eb416181f60e8c0b041df9202157a0b0c94103bd054e06581531b362b1c06581531b360ba41368029055e24041878193112242920a9c12101ea058415794331596255c0a94161958e057c0128087008225342c0415381ea00a40af802509ba021c02082e708f6054a065c0bf01960ba429180f50052073c4a68d1915aa041e18784ec81970ba405f8909114e213444d8c25039e45448f58ae6817f02fc06582e9039e11fa065c0c9020e01940658d9b0f39032e05f80f501960bc40b085770649041e05f8161020e03d4a1e4161855e11fa05fc79d03ce02fc0648161241601920b0c1612632) (ReplayFast.packedGroup 6 0x64c02f81f300cd017e0f2819900be07fc0584059800a002c00685bb026a01aa002c04103c6002c0c9800d008207747db910b006e12746c28d810442446403d805903a240d41b98805176a46bc5a082c50586210c3f188cf000a01bc0fa80d12a5e3fea002c2211c6a22ac2f481f500ba3fec0d080048083002c006801d032601d483c400d814a01240204007800e054c00640a9800e032c00640a7800e124400640a1839e003204fc00701fd003e21d800e813b477c006409b836e003204bd583001d024e003870e8027004c00740918292003a047d433001902366a4800c8117048c0074089a31a0032042c851001901fe1ac800e80f70fa4007407987aa003a03bc523001d01ce003895080e30c54006406585660032031c2eb00190186174800c80b30fb4007405781ce003a024c0bb001d010e0038c4a8083001c6244035800e2b5a019c007156d00c60038ad2803f0bb40064017864a0032008c2af0019002e00183a30016004403a800d01ea059478240118006002c1d19283001a01d407a88910ca2414a005c00f001a001c00183a30022077407a800b0d120722005c00700060e8c0b2800b00de01d40da8a50802300340078007000603d41d180110d122b22008c00b128201bc02284c1000600441d194cd001e001c00682ab01ea0b9c192884b23c624245644011801a003c00183a300ea03bc00580f5006212e42608411078226e404381dd0022006c1128909005e269444d88a705ce02ac0279131109a007c8bb83250066039c00b8ea304663ef200bc00f000e000c1d1800b00ea00cc07382e71282153406d8077002e024c03e80430f322b5a019d1231f820434752403180162504022806f002300340078003074603d4344801a8017002c0088003077e00c44a089012506028c043813301ee1944a538d4f08c500c611f80a301ee1bc4448401f808204c4223401b800e2b22008c00b00060e8c0ef400b800e000c1d181c9001e00344a080030bd203d41d189a50d12148c08f88a111aa045400c889d10d60f4c8998031069a10dc028800b03a2198c0bd8165197600447774019800e28e2005c00b00060f0c1d1807502ca13c2005c00d001e001c00180f5074610dc05580d3134a1f8c16d8b308007001c001801b1472006c005805302c2007c246801908d9007e005801b00a60584006800f0016029c00d805301ea17a405580d30fd6236c02e866d128256bc00f80628037030c051800d001e00d4005848d014e03d400d90791cf23a840ee81e303a23edc88c9035006654bc0fc8ffa80370484005846d0a0a00d42ab85170a2212343bf894100ae06ec024801b0142076a02bc00b091a1dfc09d4035801e029c098803c8017000c005800f048618cc511400b81862404941877f001e029c121800b0c6648cc51f8a4b004333fc007401985ea356c02b81008007003c053803d0262006400181dd001a003c05380f50f4e34a48398e91009641b41a683e907da00d40ea900d002300340b5854902360b140088869015e02b43fd95351b46207c08187cc803327140014011801a152408d9339058a49ba001c00303c60042001c00f001a029c01e801902620044001801f035a07e403682eb1fde43c48128e711f52552474e4019802206a40014011801e003400180a7007a03d40a0801105d6418c036801e802307a4006800f0b76029c07a854d023214e40108131025621fc0a8876f20f1000e006800f014e00f407a854900061e9c8368f8d069a059c01b801103d240340988e9106e6201440591af0fe60bac08d82c506ba02b464081c702060f5c6d187fb264603ca008c00f001a029c07a800320da3e3401b8167069a00f48398723014604c474888a5100a0bac08d906306ba01b464080d90de5000e00881e3001e029c00c88370f3620c400180ad01ba07443ac8189038d006600780a7007a00647d78e75221202b400780dd0262074474f957320590066006800f014e03d4175811b06ba0164007800d014e3ecc01b8167069a0dcc4028c810206368c3ff88d50fce46bc07a80d703a201bc0308019238a026a02cc00d05d601640f7800f001a0fb41f480ad0236029c01e854902620184a9a82c5103e465c3f88373199e3a2c27f8035100603b40818da280c3003c00680a7007a04c405182eb00b20d347c08e8d02ce00dc1b988051902036406f901102ea01b46a24059801e029c7388fa921e202b41b98805235e0744a9a90248023003400780a7015603d4175811b06b9001e00780a7001e0034030800d05a20034003875b01de03d43d34007801a001c03280f5002201640f187d08023003c006800701ea0e8c01582d10272063448185e90fd2004403780d68023001c04380fb0022069c06281e304f90196006800f005603d4032807106b20b440f1883c80e3003c003855300e2004c55f4071802228c2032cd33000d0166168800c8023003c0068061001a001c3ad815f01ea03bc0084007800e003a029c00f014e02da026c909001d00be00780b30a4613b200cc5e904f222aa006c01902820134029800d005e06cc01181be805f0164312802f0031003602c8625003200bc02980190282003402681b3037e01940078059017218c40298019028201340df81b3116e1c047ed874f0f52165c0c2853f001a04c409587670f8a109a017c073001e))) (q (ReplayFast.packedGroup 5 0x2e0008003086e00240038a37000a0204271801d0e7600e40284007800200340038d9b004a03841738011110600144a689250016255a008c001000e028c0af80871b3600a40088447129a255c49c807901362462008c001000e366c0af8121017a00444ab83428023000405e80ab000e009407082e702be0034090942d012224e41a140078002003400e8029002624040088077002e13b41738007124229e200bc9250042255a009c0110152003400e892514e200bc023830f14f90046000800d000e29d2006d20b25060e0c01f810f03260c24014849d003a41e4a6381f11681002e0088014801300240a081650002002c004804d114e213400e8063002e00343a780a9014a00f40c991f9011229e2006c00b003a0134453884d00c6005c0cf8ad500ca294a005c00902820702004c0010aa6004c00487a9004625342cb85cb082a0c0c000866d0e9e01a45cd4009800205042a981c30012004c98d8abf09b601fc673885d038a293a004c553000a004c0a081c300aa2ad2002c3a300050006002855300160014299800102be0094070830f028606540398882800b006c0008197000600cc03b8001119a226c439808b0106065c01e801d02ca01cc083803480030004002801d001a057c0128009010e00ec0bb857502aa038c437400180020024006c0050aa6002e00c801300610026002815f024e021c05180730ae90006004800501f605dc1c88087004e01140968095014600040af8154800300340048391000a03ec0138045025a02540518001001607640438177003a00a42a580a7271a21d402b8129040e0824100878f0a761dc403e84a11d0a3aac0168f0112763912006c00501f6009c000801d0052152c00680990362329a013c389001a0024013838909a2002c002854b0a660e440bb835f028e028c043801d191617dc0678237012a0554084402787120004004800b072205dc002801d005214cc2a58027001a029c43a878f028e0d7a006c177125d0006004800501f614cc2b2802b0ad200740148dfd20de3e4402d85af1cce04c40279015001a08cc83b800120a5003601b8371031d002602080050012077400e80290086003432894708087001429980fb001215a4aaf85530016027c00c809700aa010a020c00501f60024aaf81dd009600742a980011122003404f906f21120aac00e808f012623ca006c16f03061852004c1dd000a0074014800910220034a38807110ea0c2c328400d801207740028029003a05bc0138891061621d40318018800b01d402c80050082002c0c981dd001a017c1b6806700da3d540428131000221fa02fc19300be07940fc819880bf) (q (ReplayFast.packedGroup 3 0x1c041ed80a30cda040438e400f8012001c51b800d147628bc0248079001d0036000800b0012001c51b87a91466003400880a1144d00461858001000e00243a7922100221a7c51740118002002c3d48007081a064c029400d8002001c00489150a7e01841708a2680170004003800900160b9c030801f144e487451d400b8012001c51b800b145e012403c800d1476003e04d8a22801b00040048007145e2454006833314650036000853f0e9e47943808009000e24541f3866d146e003c98b809c801700040048007122a14fc00584c91475002e00184370012001c51b8725011a2434487888911aa002c519807705ed) (ReplayFast.packedGroup 1 0x10012001c51b89150016003451d803f0e4a023400f890d121e222446a800f0006001421b808109c6005400e808700a21cec04e805d0c62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38806 : (runProg 6 (evenMask 217) (s38806,get4 s38806 0) p38806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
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
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h29 h64 h70 h76 h78 h84 h87 h90 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38806 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R Z7560 u64 64),(R u1 Z3 1)⟩,⟨(R u87 Z1185 87),(R Z4640 u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u70 Z1984 70),Z5773,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2660,Z6833,Z2660,Z2660⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3710,Z7682,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1387,(R (R Z5013 u12 12) u76 76),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6006,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2815,(R Z7171 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z512,Z3877,(R Z7814 u64 64),Z512⟩,⟨Z1605,Z5256,Z1605,Z1605⟩,⟨(R u109 Z2313 109),Z6414,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2946,(R Z7340 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u90 Z926 90),(R Z4280 u84 84),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u43 Z1801 43),(R Z5401 u84 84),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2509 113),(R Z6669 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3232 u64 64),Z7417,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3525,Z7601,(R u65 Z28 65)⟩,⟨Z1201,Z4732,Z1201,Z1201⟩,⟨Z2023,Z5791,Z2023,Z2023⟩,⟨(R u113 Z2713 113),Z6857,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u70 Z283 70),Z3761,Z7737,(R u70 Z283 70)⟩,⟨Z1408,(R (R Z5029 u12 12) u76 76),Z1408,Z1408⟩,⟨(R u43 Z2212 43),(R Z6240 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2834,(R Z7282 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z4063 u12 12) u22 22) u76 76),Z7844,(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5288,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2330 45),Z6458,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2999,(R Z7358 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z992,(R Z4324 u22 22),Z992,Z992⟩,⟨Z1859,(R Z5447 u22 22),Z1859,Z1859⟩,⟨(R u49 Z2525 49),Z6739,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3261,Z7455,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3602,Z7633,(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1306 u93 93),(R (R (R Z4942 u12 12) u76 76) u84 84),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2054,Z5838,Z2054,Z2054⟩,⟨(R Z2758 u22 22),(R Z7053 u16 16),(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u87 Z345 87),Z3816,Z7771,(R u87 Z345 87)⟩,⟨(R u29 Z1471 29),(R (R Z5045 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u107 Z2230 107),Z6298,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2867,(R Z7307 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z724,(R (R Z4101 u12 12) u76 76),Z724,Z724⟩,⟨Z1671,(R (R (R Z5324 u22 22) u84 84) u124 124),Z1671,Z1671⟩,⟨Z2382,Z6504,Z2382,Z2382⟩,⟨Z3076,(R Z7375 u16 16),Z3076,Z3076⟩⟩,⟨⟨Z1008,Z4500,Z1008,Z1008⟩,⟨Z1881,(R (R Z5507 u22 22) u124 124),Z1881,Z1881⟩,⟨(R u113 Z2557 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3314,(R Z7485 u64 64),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,Z7660,(R u65 Z118 65)⟩,⟨(R u90 Z1353 90),(R (R (R Z4961 u12 12) u22 22) u76 76),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2076,(R Z5968 u16 16),Z2076,Z2076⟩,⟨Z2781,Z7109,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),Z3847,Z7789,(R u65 Z434 65)⟩,⟨(R u90 Z1563 90),(R Z5202 u84 84),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u43 Z2248 43),Z6354,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2883,(R Z7323 u16 16),Z2883,Z2883⟩⟩,⟨⟨Z813,Z4206,Z813,Z813⟩,⟨Z1749,(R Z5381 u84 84),Z1749,Z1749⟩,⟨Z2480,Z6594,Z2480,Z2480⟩,⟨(R Z3180 u64 64),(R (R Z7394 u16 16) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u70 Z1135 70),Z4588,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u109 Z1931 109),(R Z5706 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2614 113),Z6798,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3388,Z7525,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,Z7568,(R u1 Z12 1)⟩,⟨(R u87 Z1189 87),Z4680,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u70 Z1989 70),Z5778,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2677 u84 84),Z6841,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u1 Z211 1),Z3719,(R Z7687 u64 64),(R u1 Z211 1)⟩,⟨Z1391,(R (R Z5017 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2155,Z6016,Z2155,Z2155⟩,⟨Z2819,(R (R Z7187 u16 16) u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z551 107),Z3881,Z7819,(R u107 Z551 107)⟩,⟨(R u87 Z1615 87),Z5270,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2317 109),Z6422,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2968 u26 26),(R Z7344 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4290 u84 84),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1819 107),(R (R Z5405 u84 84) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2513 113),Z6674,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3237,Z7425,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,Z7608,(R u65 Z34 65)⟩,⟨(R u8 Z1221 8),(R (R Z4927 u12 12) u76 76),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2035,Z5818,Z2035,Z2035⟩,⟨(R u113 Z2720 113),Z6864,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3765,Z7744,(R (R u70 Z296 70) u72 72)⟩,⟨Z1412,(R (R (R Z5033 u12 12) u76 76) u124 124),Z1412,Z1412⟩,⟨(R u43 Z2217 43),(R Z6248 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2844,(R Z7294 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4081 u12 12) u76 76),(R Z7850 u64 64),(R u109 Z659 109)⟩,⟨Z1656,(R Z5300 u124 124),Z1656,Z1656⟩,⟨(R u45 Z2335 45),Z6469,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u43 Z3009 43),(R Z7363 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z996,(R Z4352 u22 22),Z996,Z996⟩,⟨Z1866,(R Z5475 u22 22),Z1866,Z1866⟩,⟨(R u49 Z2529 49),(R Z6764 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3293,Z7462,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,Z7644,(R u65 Z70 65)⟩,⟨(R u90 Z1337 90),(R (R (R Z4946 u12 12) u76 76) u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2058 8),Z5845,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2763,(R Z7058 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z360 8),Z3823,Z7776,(R u8 Z360 8)⟩,⟨(R u29 Z1489 29),(R (R Z5049 u12 12) u76 76),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u107 Z2235 107),Z6314,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2871,(R Z7311 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4106 u12 12) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1675,(R Z5358 u84 84),Z1675,Z1675⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6552,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3108 45),(R Z7379 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u87 Z1071 87),Z4555,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1885,Z5671,Z1885,Z1885⟩,⟨(R u49 Z2577 49),Z6783,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3318,Z7493,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,Z7664,(R u65 Z128 65)⟩,⟨(R u90 Z1358 90),(R (R (R Z4965 u12 12) u22 22) u76 76),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2081,Z5980,Z2081,Z2081⟩,⟨Z2785,(R Z7136 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z455,Z3859,(R Z7793 u64 64),Z455⟩,⟨(R u29 Z1573 29),(R Z5206 u84 84),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u107 Z2273 107),Z6366,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2888,(R Z7328 u16 16),Z2888,Z2888⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4220,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1768,(R (R Z5387 u84 84) u124 124),Z1768,Z1768⟩,⟨Z2484,(R Z6600 u64 64),Z2484,Z2484⟩,⟨Z3185,Z7398,Z3185,Z3185⟩⟩,⟨⟨(R u70 Z1141 70),Z4604,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1949,Z5755,Z1949,Z1949⟩,⟨Z2628,Z6803,Z2628,Z2628⟩,⟨Z3397,Z7534,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z7582,(R u65 Z20 65)⟩,⟨(R u87 Z1193 87),(R Z4700 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2006,Z5782,Z2006,Z2006⟩,⟨Z2681,Z6845,Z2681,Z2681⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3737,Z7707,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1395,(R (R Z5021 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2177,(R Z6028 u64 64),Z2177,Z2177⟩,⟨(R u87 Z2823 87),Z7232,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z558 107),Z3885,Z7833,(R u107 Z558 107)⟩,⟨(R Z1621 u93 93),Z5275,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2322 109),Z6434,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2978,(R Z7349 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R Z962 u23 23),(R Z4300 u84 84),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1840,(R (R Z5409 u84 84) u124 124),Z1840,Z1840⟩,⟨(R u113 Z2517 113),(R Z6686 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3242,(R Z7433 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,Z7619,(R u1 Z39 1)⟩,⟨(R u87 Z1236 87),(R (R Z4931 u12 12) u76 76),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2046,Z5828,Z2046,Z2046⟩,⟨Z2734,Z6871,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z307 8),Z3794,Z7756,(R u8 Z307 8)⟩,⟨Z1422,(R (R Z5037 u12 12) u76 76),Z1422,Z1422⟩,⟨(R u43 Z2222 43),(R Z6257 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2852,(R Z7298 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R (R Z4086 u12 12) u76 76),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1661,Z5305,Z1661,Z1661⟩,⟨(R u109 Z2358 109),Z6478,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u107 Z3042 107),(R Z7367 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1000,(R Z4364 u22 22),Z1000,Z1000⟩,⟨Z1873,(R Z5492 u22 22),Z1873,Z1873⟩,⟨(R u113 Z2549 113),(R Z6768 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3300,Z7474,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z7649,(R u1 Z91 1)⟩,⟨(R u90 Z1344 90),(R (R (R Z4950 u12 12) u76 76) u84 84),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u8 Z2062 8),(R Z5860 u124 124),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2771,(R Z7062 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3827,(R Z7781 u64 64),(R u8 (R Z376 u6 6) 8)⟩,⟨(R u29 Z1523 29),(R (R Z5053 u12 12) u76 76),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u107 Z2239 107),Z6326,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2875,(R Z7315 u16 16),Z2875,Z2875⟩⟩,⟨⟨Z767,(R (R Z4114 u12 12) u76 76),Z767,Z767⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5373 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6568 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3137 109),(R Z7385 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u70 Z1124 70),Z4566,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1889,Z5691,Z1889,Z1889⟩,⟨(R u49 Z2588 49),Z6788,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3323,Z7503,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3677,Z7673,(R u8 Z147 8)⟩,⟨Z1365,(R (R Z4995 u12 12) u76 76),Z1365,Z1365⟩,⟨Z2089,Z5989,Z2089,Z2089⟩,⟨Z2792,Z7146,Z2792,Z2792⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3863,Z7804,(R (R Z484 u14 14) u26 26)⟩,⟨Z1579,(R Z5215 u22 22),Z1579,Z1579⟩,⟨(R u45 Z2300 45),Z6384,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2892,(R Z7332 u16 16),Z2892,Z2892⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4240,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1774,(R Z5393 u84 84),Z1774,Z1774⟩,⟨(R u49 Z2491 49),Z6614,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3199,Z7402,Z3199,Z3199⟩⟩,⟨⟨(R u87 Z1177 87),Z4614,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1965 u6 6),Z5764,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2646,Z6813,Z2646,Z2646⟩,⟨Z3415,Z7541,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7593,(R u65 Z24 65)⟩,⟨(R u87 Z1197 87),Z4716,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2018,(R Z5786 u124 124),Z2018,Z2018⟩,⟨(R u49 Z2694 49),Z6850,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,(R Z7722 u64 64),(R u65 Z233 65)⟩,⟨Z1400,(R (R Z5025 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2203,Z6182,Z2203,Z2203⟩,⟨Z2830,Z7261,Z2830,Z2830⟩⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4058 u12 12) u76 76) u84 84),(R Z7839 u64 64),(R u45 Z633 45)⟩,⟨Z1630,Z5281,Z1630,Z1630⟩,⟨(R u109 Z2326 109),Z6444,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u90 Z2990 90),(R Z7353 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z982,(R Z4308 u84 84),Z982,Z982⟩,⟨Z1851,(R Z5413 u84 84),Z1851,Z1851⟩,⟨(R u113 Z2521 113),(R Z6706 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3252,Z7445,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3589,(R Z7626 u64 64),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1278 u26 26),(R (R Z4935 u12 12) u76 76),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2050,Z5833,Z2050,Z2050⟩,⟨Z2746,Z6875,Z2746,Z2746⟩⟩,⟨⟨Z341,Z3810,(R Z7765 u64 64),Z341⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5041 u12 12) u76 76),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u107 Z2226 107),(R Z6276 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2863,(R Z7302 u16 16),Z2863,Z2863⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z4094 u12 12) u76 76),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1667,(R Z5311 u124 124),Z1667,Z1667⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6488,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3067,(R Z7371 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z1004,Z4484,Z1004,Z1004⟩,⟨Z1877,(R Z5502 u22 22),Z1877,Z1877⟩,⟨(R u113 Z2553 113),(R Z6773 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3310,Z7479,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,Z7655,(R u1 Z104 1)⟩,⟨(R u90 Z1348 90),(R (R (R Z4957 u12 12) u22 22) u76 76),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2066,(R Z5866 u124 124),Z2066,Z2066⟩,⟨Z2776,(R Z7066 u16 16),Z2776,Z2776⟩⟩,⟨⟨Z406,Z3831,Z7785,Z406⟩,⟨(R u78 Z1559 78),(R Z5196 u84 84),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2243 43),Z6344,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2879,(R (R Z7319 u16 16) u64 64),Z2879,Z2879⟩⟩,⟨⟨Z775,(R (R Z4119 u12 12) u76 76),Z775,Z775⟩,⟨Z1742,(R Z5377 u84 84),Z1742,Z1742⟩,⟨(R (R Z2459 u16 16) u64 64),Z6580,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3153 u93 93),(R Z7389 u16 16),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u70 Z1129 70),(R Z4580 u124 124),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u45 Z1899 45),Z5700,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2603 113),Z6794,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3327,(R Z7511 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3684,(R Z7677 u64 64),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1377,(R (R (R Z4999 u12 12) u76 76) u124 124),Z1377,Z1377⟩,⟨(R Z2099 u72 72),Z5994,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2810 u23 23),(R Z7162 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3873,Z7809,(R u90 (R u78 Z502 78) 90)⟩,⟨(R u29 Z1588 29),(R Z5220 u22 22),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 Z2309 45),Z6402,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u113 Z2928 113),(R Z7336 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4252,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1781,(R Z5397 u84 84),Z1781,Z1781⟩,⟨(R u49 Z2505 49),(R Z6628 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3209,Z7408,Z3209,Z3209⟩⟩,⟨⟨(R u87 Z1181 87),Z4630,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u70 Z1973 70),Z5769,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2651,Z6823,Z2651,Z2651⟩,⟨Z3460,Z7554,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R Z7563 u64 64),(R u1 Z4 1)⟩,⟨(R u87 Z1186 87),Z4644,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u70 Z1985 70),Z5775,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2666,Z6834,Z2666,Z2666⟩⟩,⟨⟨Z194,Z3712,Z7683,Z194⟩,⟨Z1388,(R (R Z5014 u12 12) u76 76),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6007,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2816,(R Z7172 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u43 Z525 43),Z3878,(R Z7816 u64 64),(R u43 Z525 43)⟩,⟨(R u87 Z1606 87),Z5257,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2314 109),Z6416,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2947,(R Z7341 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R u90 Z927 90),(R Z4282 u84 84),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u43 Z1802 43),(R Z5402 u84 84),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2510 113),(R Z6670 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3234 u64 64),Z7418,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3545,(R Z7604 u64 64),(R u65 Z29 65)⟩,⟨(R u8 Z1218 8),(R (R (R Z4921 u12 12) u76 76) u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2025,Z5792,Z2025,Z2025⟩,⟨(R u113 Z2714 113),Z6858,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3762,(R Z7740 u64 64),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1409,(R (R Z5030 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u43 Z2213 43),(R Z6242 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2840,(R Z7286 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4064 u12 12) u22 22) u76 76),(R Z7845 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5289 u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),Z6460,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 Z3002 43),(R Z7360 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z993,(R Z4336 u22 22),Z993,Z993⟩,⟨Z1862,(R Z5450 u22 22),Z1862,Z1862⟩,⟨(R u49 Z2526 49),Z6742,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3262,Z7456,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3613,Z7634,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u90 Z1334 90),(R (R (R Z4943 u12 12) u76 76) u84 84),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2055,(R Z5840 u124 124),Z2055,Z2055⟩,⟨(R Z2759 u22 22),(R Z7055 u16 16),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u87 Z346 87),Z3817,Z7772,(R u87 Z346 87)⟩,⟨(R u29 Z1474 29),(R (R Z5046 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u107 Z2232 107),Z6302,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2868,(R Z7308 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4102 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1672,(R (R Z5325 u22 22) u84 84),Z1672,Z1672⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6518,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3077 u64 64),(R (R Z7376 u16 16) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1009,(R Z4504 u124 124),Z1009,Z1009⟩,⟨Z1882,(R Z5508 u22 22),Z1882,Z1882⟩,⟨(R u113 Z2558 113),Z6779,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3315 u124 124),(R Z7487 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3656,Z7661,(R u65 Z125 65)⟩,⟨(R u90 Z1354 90),(R (R (R Z4962 u12 12) u22 22) u76 76),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2077,Z5972,Z2077,Z2077⟩,⟨Z2782,Z7112,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z440 65),Z3848,(R Z7790 u64 64),(R u65 Z440 65)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5203 u84 84),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u43 Z2250 43),Z6356,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2884,(R Z7324 u16 16),Z2884,Z2884⟩⟩,⟨⟨(R u78 Z819 78),Z4208,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1754,(R Z5382 u84 84),Z1754,Z1754⟩,⟨Z2481,(R Z6597 u64 64),Z2481,Z2481⟩,⟨(R Z3181 u64 64),(R Z7395 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u70 Z1137 70),Z4592,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1939,Z5707,Z1939,Z1939⟩,⟨(R u113 Z2616 113),Z6800,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3392,Z7526,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3493,Z7569,(R u1 Z14 1)⟩,⟨(R u87 Z1190 87),(R Z4684 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1990,Z5779,Z1990,Z1990⟩,⟨(R (R Z2678 u84 84) u124 124),Z6842,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3724,Z7700,(R u1 Z213 1)⟩,⟨Z1392,(R (R (R Z5018 u12 12) u76 76) u124 124),Z1392,Z1392⟩,⟨Z2174,Z6024,Z2174,Z2174⟩,⟨(R u87 Z2820 87),Z7196,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z554 107),Z3882,(R Z7822 u64 64),(R u107 Z554 107)⟩,⟨(R u87 Z1616 87),Z5272,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2319 109),Z6426,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z2970 u26 26),(R Z7345 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4292 u84 84),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1827 107),(R Z5406 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2514 113),Z6676,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3238,Z7426,Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z35,Z3572,(R Z7611 u64 64),Z35⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z4928 u12 12) u76 76),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2038,Z5819,Z2038,Z2038⟩,⟨(R u113 Z2725 113),(R Z6868 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,Z3767,(R Z7747 u64 64),Z300⟩,⟨Z1413,(R (R Z5034 u12 12) u76 76),Z1413,Z1413⟩,⟨(R u43 Z2218 43),(R Z6250 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2846,(R Z7295 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (R Z4082 u12 12) u76 76),(R Z7851 u64 64),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1657,Z5302,Z1657,Z1657⟩,⟨(R u45 Z2337 45),Z6470,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u43 Z3018 43),(R Z7364 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z997,(R Z4354 u22 22),Z997,Z997⟩,⟨Z1867,(R Z5480 u22 22),Z1867,Z1867⟩,⟨(R u49 Z2530 49),(R Z6765 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3294,Z7463,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,Z7646,(R u65 Z71 65)⟩,⟨(R u90 Z1338 90),(R (R (R Z4947 u12 12) u76 76) u84 84),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u8 Z2059 8),(R Z5850 u124 124),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2764,(R Z7059 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z363 8),Z3824,Z7777,(R u8 Z363 8)⟩,⟨(R u29 Z1490 29),(R (R Z5050 u12 12) u76 76),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u107 Z2236 107),Z6316,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2872,(R Z7312 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z750,(R (R Z4108 u12 12) u76 76),Z750,Z750⟩,⟨Z1677,(R Z5359 u84 84),Z1677,Z1677⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6556,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7382 u16 16) u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u87 Z1072 87),Z4556,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1886,Z5678,Z1886,Z1886⟩,⟨(R u49 Z2578 49),Z6784,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3320,Z7496,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R Z7666 u64 64),(R u65 Z130 65)⟩,⟨(R u90 Z1359 90),(R (R Z4992 u12 12) u76 76),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2083,Z5982,Z2083,Z2083⟩,⟨Z2786,Z7139,Z2786,Z2786⟩⟩,⟨⟨Z459,Z3860,(R Z7795 u64 64),Z459⟩,⟨(R u29 Z1575 29),(R Z5207 u84 84),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6368,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z2889,(R Z7329 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4224,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1769,(R Z5390 u84 84),Z1769,Z1769⟩,⟨Z2485,Z6606,Z2485,Z2485⟩,⟨Z3186,Z7399,Z3186,Z3186⟩⟩,⟨⟨Z1143,Z4608,Z1143,Z1143⟩,⟨Z1955,Z5759,Z1955,Z1955⟩,⟨Z2633,(R Z6805 u64 64),Z2633,Z2633⟩,⟨Z3399,Z7535,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z7583,(R u65 Z21 65)⟩,⟨(R u87 Z1194 87),Z4704,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2008,(R Z5783 u124 124),Z2008,Z2008⟩,⟨(R u49 Z2682 49),Z6846,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3738,Z7708,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1397,(R (R Z5022 u12 12) u76 76),Z1397,Z1397⟩,⟨Z2178,(R Z6108 u16 16),Z2178,Z2178⟩,⟨Z2827,(R Z7237 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R Z559 u76 76),Z3886,Z7834,(R Z559 u76 76)⟩,⟨Z1625,Z5276,Z1625,Z1625⟩,⟨(R u109 Z2323 109),Z6436,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u90 Z2979 90),(R Z7350 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z4302 u84 84) u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1843,(R Z5410 u84 84),Z1843,Z1843⟩,⟨(R u113 Z2518 113),(R Z6688 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3244,Z7435,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3582,Z7620,(R u1 Z43 1)⟩,⟨Z1242,(R (R Z4932 u12 12) u76 76),Z1242,Z1242⟩,⟨Z2047,(R Z5829 u124 124),Z2047,Z2047⟩,⟨Z2736,Z6872,Z2736,Z2736⟩⟩,⟨⟨(R u8 Z309 8),Z3795,(R Z7758 u64 64),(R u8 Z309 8)⟩,⟨Z1431,(R (R Z5038 u12 12) u76 76),Z1431,Z1431⟩,⟨(R u43 Z2223 43),(R Z6258 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2853,(R Z7299 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z4088 u12 12) u76 76),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1663,(R Z5307 u124 124),Z1663,Z1663⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6480,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u107 Z3044 107),(R Z7368 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1001,(R Z4368 u22 22),Z1001,Z1001⟩,⟨Z1874,(R Z5495 u22 22),Z1874,Z1874⟩,⟨(R u113 Z2550 113),(R Z6769 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3304,Z7475,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R Z7651 u64 64),(R u1 Z100 1)⟩,⟨(R u90 Z1345 90),(R (R (R Z4951 u12 12) u76 76) u84 84),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2063,(R Z5863 u124 124),Z2063,Z2063⟩,⟨Z2773,(R Z7063 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z3828,Z7782,(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z5054 u12 12) u76 76) u124 124),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2240 107),Z6328,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2876,(R Z7316 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z772,(R (R Z4116 u12 12) u76 76),Z772,Z772⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5374 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2435,Z6574,Z2435,Z2435⟩,⟨(R u109 Z3139 109),(R Z7386 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1125,Z4568,Z1125,Z1125⟩,⟨Z1890,Z5696,Z1890,Z1890⟩,⟨(R u49 Z2590 49),Z6790,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3324,Z7504,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3680,Z7674,(R u8 Z154 8)⟩,⟨Z1368,(R (R Z4996 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2092,Z5990,Z2092,Z2092⟩,⟨Z2795,(R Z7151 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z3864,Z7805,(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1582,(R Z5216 u22 22),Z1582,Z1582⟩,⟨(R u45 Z2301 45),Z6388,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u49 Z2902 49),(R Z7333 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4244 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,(R (R Z5394 u84 84) u124 124),Z1778,Z1778⟩,⟨(R u49 Z2495 49),Z6616,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3206,Z7403,Z3206,Z3206⟩⟩,⟨⟨(R u87 Z1178 87),Z4616,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z1966 u6 6),Z5766,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2647,(R Z6817 u64 64),Z2647,Z2647⟩,⟨Z3417,(R Z7545 u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R Z7596 u64 64),(R u65 Z25 65)⟩,⟨(R u87 Z1198 87),Z4720,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2020,(R Z5787 u124 124),Z2020,Z2020⟩,⟨(R u49 Z2700 49),Z6851,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3758,Z7723,(R u65 Z239 65)⟩,⟨Z1401,(R (R (R Z5026 u12 12) u76 76) u124 124),Z1401,Z1401⟩,⟨Z2204,Z6198,Z2204,Z2204⟩,⟨(R u87 Z2831 87),(R Z7264 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4060 u12 12) u76 76) u84 84),(R Z7841 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1636,(R Z5282 u124 124),Z1636,Z1636⟩,⟨(R u109 Z2327 109),(R Z6446 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u90 Z2991 90),(R Z7354 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4310 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1853,(R Z5414 u84 84),Z1853,Z1853⟩,⟨Z2522,(R Z6712 u64 64),Z2522,Z2522⟩,⟨Z3255,Z7447,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,Z7628,(R u65 Z63 65)⟩,⟨(R u90 Z1283 90),(R (R Z4936 u12 12) u76 76),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2051,Z5834,Z2051,Z2051⟩,⟨Z2748,(R Z6877 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u87 Z342 87),Z3811,(R Z7767 u64 64),(R u87 Z342 87)⟩,⟨(R u29 Z1467 29),(R (R Z5042 u12 12) u76 76),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u107 Z2227 107),(R (R Z6289 u16 16) u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2864 u64 64),(R Z7303 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4096 u12 12) u76 76),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1668,Z5312,Z1668,Z1668⟩,⟨(R u109 Z2363 109),(R Z6490 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3073 u64 64),(R Z7372 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1005,Z4492,Z1005,Z1005⟩,⟨Z1878,(R Z5504 u22 22),Z1878,Z1878⟩,⟨(R u113 Z2554 113),(R Z6774 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3311 u124 124),Z7480,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,Z7656,(R u65 Z115 65)⟩,⟨(R u90 Z1349 90),(R (R (R Z4958 u12 12) u22 22) u76 76),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u8 Z2067 8),(R Z5867 u124 124),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2778,(R (R Z7067 u16 16) u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z408 1),Z3832,(R Z7786 u64 64),(R u1 Z408 1)⟩,⟨Z1560,(R Z5198 u84 84),Z1560,Z1560⟩,⟨(R u43 Z2244 43),(R Z6348 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2880,(R Z7320 u16 16),Z2880,Z2880⟩⟩,⟨⟨Z776,(R (R Z4120 u12 12) u76 76),Z776,Z776⟩,⟨Z1744,(R Z5378 u84 84),Z1744,Z1744⟩,⟨(R (R Z2460 u16 16) u64 64),Z6584,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3158,(R (R Z7391 u16 16) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u70 Z1131 70),Z4582,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1913,Z5701,Z1913,Z1913⟩,⟨(R u113 Z2604 113),Z6795,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3328,Z7516,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3688,Z7678,(R (R Z189 u72 72) u76 76)⟩,⟨Z1383,(R (R Z5000 u12 12) u76 76),Z1383,Z1383⟩,⟨(R Z2100 u72 72),Z5996,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2811 u23 23),Z7165,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u78 Z503 78),Z3874,(R Z7811 u64 64),(R u78 Z503 78)⟩,⟨Z1591,(R Z5221 u22 22),Z1591,Z1591⟩,⟨(R u45 Z2310 45),Z6404,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u113 Z2934 113),(R Z7337 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4266 u84 84),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1782,(R Z5398 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2506 113),Z6630,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3210,(R Z7410 u64 64),Z3210,Z3210⟩⟩,⟨⟨(R u87 Z1182 87),Z4632,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u70 Z1979 70),Z5770,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2652,Z6824,Z2652,Z2652⟩,⟨Z3462,(R Z7556 u64 64),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R Z7565 u64 64),(R u1 Z8 1)⟩,⟨(R u87 Z1187 87),Z4656,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u70 Z1987 70),(R Z5776 u124 124),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2675 u124 124),Z6839,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3713,(R Z7684 u64 64),(R u1 Z206 1)⟩,⟨Z1389,(R (R Z5015 u12 12) u76 76),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6008,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2817 87),(R Z7176 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u43 Z530 43),Z3879,(R Z7817 u64 64),(R u43 Z530 43)⟩,⟨(R u87 Z1607 87),Z5268,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2315 109),Z6418,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2949,(R (R Z7342 u16 16) u64 64),Z2949,Z2949⟩⟩,⟨⟨(R Z932 u84 84),(R Z4284 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1815 107),(R Z5403 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2511 113),(R Z6671 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3235 u64 64),(R Z7422 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,Z7606,(R u65 Z30 65)⟩,⟨Z1219,(R (R (R Z4922 u12 12) u22 22) u76 76),Z1219,Z1219⟩,⟨Z2026,Z5798,Z2026,Z2026⟩,⟨(R u113 Z2718 113),(R Z6862 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3763,Z7742,(R u78 (R u70 Z291 70) 78)⟩,⟨Z1410,(R (R Z5031 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u43 Z2214 43),(R Z6244 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2841,(R Z7289 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4074 u12 12) u76 76),(R Z7847 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5291,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2332 45),Z6464,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u43 Z3005 43),(R (R Z7361 u16 16) u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z994,(R Z4340 u22 22),Z994,Z994⟩,⟨Z1863,(R (R Z5451 u22 22) u124 124),Z1863,Z1863⟩,⟨(R u49 Z2527 49),Z6754,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3263,Z7457,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3614,Z7637,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u90 Z1335 90),(R (R (R Z4944 u12 12) u76 76) u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u8 Z2056 8),Z5843,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2760 u22 22),(R Z7056 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R Z348 u72 72),Z3818,Z7774,(R Z348 u72 72)⟩,⟨(R u29 Z1475 29),(R (R Z5047 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u107 Z2233 107),Z6304,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2869,(R Z7309 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4103 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1673,(R Z5353 u84 84),Z1673,Z1673⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6536,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3078 u64 64),(R Z7377 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1042,Z4508,Z1042,Z1042⟩,⟨Z1883,(R Z5669 u124 124),Z1883,Z1883⟩,⟨Z2575,Z6780,Z2575,Z2575⟩,⟨(R Z3316 u124 124),(R Z7488 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3658,Z7662,(R u65 Z126 65)⟩,⟨(R u90 Z1355 90),(R (R (R (R Z4963 u12 12) u22 22) u76 76) u124 124),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2078,Z5976,Z2078,Z2078⟩,⟨Z2783,Z7113,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z446 65),Z3854,Z7791,(R u65 Z446 65)⟩,⟨(R u78 Z1565 78),(R Z5204 u84 84),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u107 Z2269 107),Z6360,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2885,(R Z7326 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z4214,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1755,(R Z5385 u84 84),Z1755,Z1755⟩,⟨Z2482,(R Z6598 u64 64),Z2482,Z2482⟩,⟨(R Z3182 u64 64),(R (R Z7396 u16 16) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u70 Z1138 70),Z4598,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1943,Z5753,Z1943,Z1943⟩,⟨(R u113 Z2617 113),Z6801,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3393,Z7531,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,Z7572,(R u1 Z18 1)⟩,⟨(R u87 Z1191 87),Z4688,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1996,(R Z5780 u124 124),Z1996,Z1996⟩,⟨(R (R Z2679 u84 84) u124 124),Z6843,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3733,Z7701,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1393,(R (R Z5019 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2175,(R Z6025 u64 64),Z2175,Z2175⟩,⟨Z2821,Z7221,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z556 107),Z3883,(R Z7826 u64 64),(R u107 Z556 107)⟩,⟨Z1617,Z5273,Z1617,Z1617⟩,⟨(R u109 Z2320 109),Z6430,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2971 u26 26),(R Z7347 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z959 u23 23),(R Z4294 u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1828 107),(R Z5407 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2515 113),Z6678,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3239,Z7428,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3574,Z7612,(R u1 Z37 1)⟩,⟨(R u87 Z1229 87),(R (R Z4929 u12 12) u76 76),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2043,(R Z5820 u124 124),Z2043,Z2043⟩,⟨(R u113 Z2726 113),Z6869,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3773,Z7754,(R u8 Z302 8)⟩,⟨Z1418,(R (R Z5035 u12 12) u76 76),Z1418,Z1418⟩,⟨(R u43 Z2219 43),(R Z6252 u16 16),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2847,(R Z7296 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4083 u12 12) u76 76),(R Z7852 u64 64),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1658,Z5303,Z1658,Z1658⟩,⟨(R u109 Z2356 109),Z6474,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u107 Z3037 107),(R Z7365 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z998,(R Z4356 u22 22),Z998,Z998⟩,⟨Z1869,(R Z5484 u22 22),Z1869,Z1869⟩,⟨(R u49 Z2531 49),(R Z6766 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3298,(R Z7467 u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z7647,Z88⟩,⟨(R u90 Z1341 90),(R (R (R Z4948 u12 12) u76 76) u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2060,Z5858,Z2060,Z2060⟩,⟨Z2769,(R Z7060 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u8 Z372 8),Z3825,Z7778,(R u8 Z372 8)⟩,⟨(R u29 Z1492 29),(R (R (R Z5051 u12 12) u76 76) u124 124),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u107 Z2237 107),Z6320,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2873,(R Z7313 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z756,(R (R (R Z4110 u12 12) u76 76) u124 124),Z756,Z756⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5361 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6564,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7383 u16 16),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z1093 u93 93),Z4558,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1887,Z5682,Z1887,Z1887⟩,⟨(R u49 Z2579 49),Z6785,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3321,(R Z7500 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z139,Z3674,Z7667,Z139⟩,⟨Z1360,(R (R Z4993 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2086,Z5984,Z2086,Z2086⟩,⟨Z2787,Z7141,Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z3861,(R Z7796 u64 64),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨(R u29 Z1576 29),(R Z5210 u22 22),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 Z2298 45),Z6372,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2890,(R Z7330 u16 16),Z2890,Z2890⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4232,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1771,(R Z5391 u84 84),Z1771,Z1771⟩,⟨Z2486,Z6610,Z2486,Z2486⟩,⟨Z3189,Z7400,Z3189,Z3189⟩⟩,⟨⟨(R u87 Z1175 87),(R Z4610 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1960,Z5761,Z1960,Z1960⟩,⟨Z2639,Z6808,Z2639,Z2639⟩,⟨Z3412,(R Z7538 u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,Z7584,(R u65 Z22 65)⟩,⟨(R u87 Z1195 87),Z4708,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2012,Z5784,Z2012,Z2012⟩,⟨(R u49 Z2687 49),(R Z6847 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3739,(R Z7711 u64 64),(R u65 Z231 65)⟩,⟨Z1398,(R (R Z5023 u12 12) u76 76),Z1398,Z1398⟩,⟨Z2201,Z6118,Z2201,Z2201⟩,⟨(R u87 Z2828 87),Z7257,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z618,(R (R Z4054 u12 12) u76 76),(R Z7836 u64 64),Z618⟩,⟨Z1626,Z5279,Z1626,Z1626⟩,⟨(R u109 Z2324 109),Z6438,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u90 Z2982 90),(R Z7351 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z4304 u84 84) u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1849,(R Z5411 u84 84),Z1849,Z1849⟩,⟨(R u113 Z2519 113),Z6690,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3246,Z7436,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3583,(R Z7622 u64 64),(R u1 Z44 1)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4933 u12 12) u76 76),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2048,Z5830,Z2048,Z2048⟩,⟨Z2737,(R Z6873 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R Z326 u23 23),Z3799,(R Z7762 u64 64),(R Z326 u23 23)⟩,⟨(R (R Z1434 u12 12) u26 26),(R (R (R Z5039 u12 12) u76 76) u124 124),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R u43 Z2224 43),(R Z6260 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2856,(R Z7300 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(R (R Z4090 u12 12) u76 76),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1664,Z5309,Z1664,Z1664⟩,⟨(R u109 Z2360 109),Z6482,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u107 Z3045 107),(R (R Z7369 u16 16) u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1002,Z4474,Z1002,Z1002⟩,⟨Z1875,(R (R Z5496 u22 22) u124 124),Z1875,Z1875⟩,⟨(R u113 Z2551 113),(R Z6770 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3305,Z7476,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,Z7653,(R u1 Z101 1)⟩,⟨(R u90 Z1346 90),(R (R (R Z4954 u12 12) u22 22) u76 76),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u8 Z2064 8),Z5864,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2774,(R Z7064 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3829,Z7783,(R (R u8 Z378 8) u16 16)⟩,⟨(R u90 Z1556 90),(R (R (R Z5055 u12 12) u76 76) u124 124),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u107 Z2241 107),Z6332,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2877,(R Z7317 u16 16),Z2877,Z2877⟩⟩,⟨⟨Z773,(R (R Z4117 u12 12) u76 76),Z773,Z773⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5375 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2457 u16 16),Z6577,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3143 109),(R (R Z7387 u16 16) u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u70 Z1127 70),Z4572,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u45 Z1892 45),Z5697,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2591 49),(R Z6792 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3325,Z7506,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3682,Z7675,(R u8 Z160 8)⟩,⟨Z1369,(R (R Z4997 u12 12) u76 76),Z1369,Z1369⟩,⟨(R Z2097 u72 72),Z5991,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2801,Z7152,Z2801,Z2801⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3866,(R Z7807 u64 64),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u29 Z1584 29),(R Z5218 u22 22),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2306 45),Z6396,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u113 Z2921 113),(R Z7334 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4246,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,(R Z5395 u84 84),Z1779,Z1779⟩,⟨(R u49 Z2496 49),Z6618,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3207,Z7405,Z3207,Z3207⟩⟩,⟨⟨(R u87 Z1179 87),Z4620,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1967 u6 6),Z5767,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2648,Z6819,Z2648,Z2648⟩,⟨Z3418,Z7552,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,Z7599,(R u65 Z26 65)⟩,⟨(R u87 Z1199 87),(R Z4724 u124 124),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2021,Z5788,Z2021,Z2021⟩,⟨(R u113 Z2708 113),Z6852,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3759,(R Z7729 u64 64),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1404,(R (R Z5027 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2206,(R Z6236 u16 16),Z2206,Z2206⟩,⟨(R u87 Z2832 87),Z7266,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4061 u12 12) u22 22) u76 76),(R Z7842 u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1646 u16 16),Z5284,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 Z2328 109),Z6452,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u90 Z2992 90),(R Z7356 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z990,(R Z4312 u84 84),Z990,Z990⟩,⟨Z1856,(R (R Z5416 u84 84) u124 124),Z1856,Z1856⟩,⟨(R u49 Z2523 49),(R Z6732 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3258,Z7448,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,(R Z7631 u64 64),(R u65 Z64 65)⟩,⟨(R u90 Z1284 90),(R (R (R (R Z4937 u12 12) u22 22) u76 76) u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2052,(R Z5836 u124 124),Z2052,Z2052⟩,⟨(R Z2756 u22 22),(R Z6880 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u87 Z343 87),Z3813,Z7769,(R u87 Z343 87)⟩,⟨(R u29 Z1468 29),(R (R Z5043 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u107 Z2228 107),(R (R Z6292 u16 16) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2865 u64 64),(R Z7304 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z4098 u12 12) u76 76),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1669,(R (R Z5317 u22 22) u84 84),Z1669,Z1669⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6492 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3074 u64 64),(R Z7373 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z1006,Z4496,Z1006,Z1006⟩,⟨Z1879,(R Z5505 u22 22),Z1879,Z1879⟩,⟨(R u113 Z2555 113),(R Z6775 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3312 u124 124),(R Z7482 u64 64),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3652,Z7658,(R u65 Z116 65)⟩,⟨(R u90 Z1350 90),(R (R (R Z4959 u12 12) u22 22) u76 76),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u8 Z2068 8),(R Z5870 u124 124),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2779,Z7076,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z411 1),Z3842,Z7787,(R u1 Z411 1)⟩,⟨(R u78 Z1561 78),(R Z5199 u84 84),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u43 Z2245 43),Z6350,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2881,(R Z7321 u16 16),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z806 78),(R Z4190 u84 84),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1746,(R (R Z5379 u84 84) u124 124),Z1746,Z1746⟩,⟨Z2475,Z6586,Z2475,Z2475⟩,⟨Z3176,(R Z7392 u16 16),Z3176,Z3176⟩⟩,⟨⟨(R u70 Z1133 70),Z4584,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u109 Z1918 109),Z5703,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2605 113),Z6796,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3341,Z7517,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3707,Z7679,(R (R Z190 u72 72) u84 84)⟩,⟨Z1384,(R (R Z5001 u12 12) u76 76),Z1384,Z1384⟩,⟨(R Z2101 u72 72),Z6000,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2812 u23 23),(R Z7166 u64 64),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3875,Z7812,(R u90 (R u78 Z504 78) 90)⟩,⟨(R u87 Z1603 87),Z5248,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2311 45),Z6406,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u113 Z2937 113),(R Z7338 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4268 u84 84),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1784,(R Z5399 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2507 113),(R Z6650 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3211,Z7412,Z3211,Z3211⟩⟩,⟨⟨(R u87 Z1183 87),Z4636,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1981,(R Z5771 u124 124),Z1981,Z1981⟩,⟨Z2653,(R Z6828 u64 64),Z2653,Z2653⟩,⟨Z3463,Z7557,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,Z7567,(R u1 Z9 1)⟩,⟨(R u87 Z1188 87),Z4676,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u70 Z1988 70),Z5777,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6840,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z207 1),Z3716,(R Z7686 u64 64),(R u1 Z207 1)⟩,⟨Z1390,(R (R Z5016 u12 12) u76 76),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6012,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2818,(R Z7179 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u43 Z531 43),Z3880,Z7818,(R u43 Z531 43)⟩,⟨Z1608,Z5269,Z1608,Z1608⟩,⟨(R u109 Z2316 109),Z6420,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2958,(R Z7343 u16 16),Z2958,Z2958⟩⟩,⟨⟨Z936,(R Z4286 u84 84),Z936,Z936⟩,⟨(R u107 Z1818 107),(R Z5404 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2512 113),(R Z6672 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3236 u64 64),Z7424,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,Z7607,(R u65 Z32 65)⟩,⟨(R u8 Z1220 8),(R (R Z4925 u12 12) u76 76),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2032,Z5807,Z2032,Z2032⟩,⟨(R u113 Z2719 113),Z6863,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3764,Z7743,(R u78 (R u70 Z293 70) 78)⟩,⟨Z1411,(R (R Z5032 u12 12) u76 76),Z1411,Z1411⟩,⟨(R u43 Z2216 43),(R Z6246 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2843,(R Z7293 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4076 u12 12) u76 76),(R Z7848 u64 64),(R u109 Z657 109)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5295 u124 124),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),Z6466,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u43 Z3007 43),(R Z7362 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z995,(R Z4344 u22 22),Z995,Z995⟩,⟨Z1864,(R Z5452 u22 22),Z1864,Z1864⟩,⟨(R u49 Z2528 49),Z6758,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3292,(R Z7460 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R Z7642 u64 64),(R u65 Z69 65)⟩,⟨(R u90 Z1336 90),(R (R (R Z4945 u12 12) u76 76) u84 84),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2057,(R Z5844 u124 124),Z2057,Z2057⟩,⟨Z2762,(R Z7057 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u8 Z359 8),Z3820,(R Z7775 u64 64),(R u8 Z359 8)⟩,⟨(R u29 Z1477 29),(R (R (R Z5048 u12 12) u76 76) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2234 107),Z6312,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2870,(R Z7310 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4104 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1674,(R Z5357 u84 84),Z1674,Z1674⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6540,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3105,(R Z7378 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z4553,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1884,Z5670,Z1884,Z1884⟩,⟨(R u49 Z2576 49),Z6781,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3317,Z7492,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,Z7663,(R u65 Z127 65)⟩,⟨(R u90 Z1356 90),(R (R (R Z4964 u12 12) u22 22) u76 76),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2080,Z5978,Z2080,Z2080⟩,⟨Z2784,(R Z7117 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z449 65),Z3858,Z7792,(R u65 Z449 65)⟩,⟨Z1572,(R (R Z5205 u84 84) u124 124),Z1572,Z1572⟩,⟨(R u107 Z2270 107),Z6364,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2886,(R Z7327 u16 16),Z2886,Z2886⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4216,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,(R Z5386 u84 84),Z1756,Z1756⟩,⟨Z2483,(R Z6599 u64 64),Z2483,Z2483⟩,⟨(R Z3184 u64 64),(R (R Z7397 u16 16) u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u70 Z1140 70),Z4600,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1946,Z5754,Z1946,Z1946⟩,⟨Z2626,Z6802,Z2626,Z2626⟩,⟨Z3395,Z7533,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R Z7577 u64 64),(R u65 Z19 65)⟩,⟨(R u87 Z1192 87),Z4696,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1997,Z5781,Z1997,Z1997⟩,⟨(R (R Z2680 u84 84) u124 124),Z6844,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3735,(R Z7704 u64 64),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1394,(R (R Z5020 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2176,(R Z6026 u64 64),Z2176,Z2176⟩,⟨(R u87 Z2822 87),Z7229,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z557 107),Z3884,(R Z7832 u64 64),(R u107 Z557 107)⟩,⟨(R u87 Z1618 87),(R Z5274 u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2321 109),Z6432,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z2972 u26 26),(R Z7348 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z960,(R Z4296 u84 84),Z960,Z960⟩,⟨Z1837,(R Z5408 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2516 113),Z6684,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3241,Z7429,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,Z7618,(R u1 Z38 1)⟩,⟨(R u87 Z1231 87),(R (R Z4930 u12 12) u76 76),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2044,Z5822,Z2044,Z2044⟩,⟨Z2731,Z6870,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z305 8),Z3793,Z7755,(R u8 Z305 8)⟩,⟨Z1420,(R (R Z5036 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u43 Z2221 43),(R Z6256 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2850,(R Z7297 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z4084 u12 12) u76 76),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1660,(R Z5304 u124 124),Z1660,Z1660⟩,⟨(R u109 Z2357 109),Z6476,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u107 Z3041 107),(R Z7366 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z999,(R (R Z4360 u22 22) u124 124),Z999,Z999⟩,⟨Z1870,(R (R Z5491 u22 22) u124 124),Z1870,Z1870⟩,⟨(R u49 Z2532 49),(R Z6767 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3299,Z7468,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,Z7648,(R u1 Z89 1)⟩,⟨(R u90 Z1342 90),(R (R (R (R Z4949 u12 12) u76 76) u84 84) u124 124),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2061,Z5859,Z2061,Z2061⟩,⟨Z2770,(R Z7061 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z3826,Z7780,(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1519,(R (R Z5052 u12 12) u76 76),Z1519,Z1519⟩,⟨(R u107 Z2238 107),Z6325,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2874,(R Z7314 u16 16),Z2874,Z2874⟩⟩,⟨⟨Z758,(R (R (R Z4112 u12 12) u76 76) u124 124),Z758,Z758⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5362 u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6566 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3134 109),(R Z7384 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z1122,Z4560,Z1122,Z1122⟩,⟨Z1888,Z5685,Z1888,Z1888⟩,⟨(R u49 Z2586 49),Z6787,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3322,Z7502,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,Z3675,(R Z7672 u64 64),Z141⟩,⟨Z1362,(R (R Z4994 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2087,Z5988,Z2087,Z2087⟩,⟨Z2789,(R Z7144 u64 64),Z2789,Z2789⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3862,Z7803,(R (R Z483 u12 12) u26 26)⟩,⟨Z1578,(R Z5214 u22 22),Z1578,Z1578⟩,⟨(R u45 Z2299 45),Z6378,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2891,(R (R Z7331 u16 16) u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4236,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,(R Z5392 u84 84),Z1772,Z1772⟩,⟨(R u49 Z2490 49),Z6612,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3195,Z7401,Z3195,Z3195⟩⟩,⟨⟨(R u87 Z1176 87),(R Z4612 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1964,Z5763,Z1964,Z1964⟩,⟨Z2645,Z6812,Z2645,Z2645⟩,⟨Z3413,Z7540,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R Z7587 u64 64),(R u65 Z23 65)⟩,⟨(R u87 Z1196 87),(R Z4712 u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2017,Z5785,Z2017,Z2017⟩,⟨(R u49 Z2688 49),Z6849,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3741,Z7718,(R u65 Z232 65)⟩,⟨Z1399,(R (R Z5024 u12 12) u76 76),Z1399,Z1399⟩,⟨Z2202,Z6132,Z2202,Z2202⟩,⟨(R u87 Z2829 87),Z7259,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4056 u12 12) u76 76),Z7837,(R u45 Z631 45)⟩,⟨Z1627,Z5280,Z1627,Z1627⟩,⟨(R u109 Z2325 109),Z6442,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2989,(R (R Z7352 u16 16) u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u87 Z981 87),(R Z4306 u84 84),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1850,(R (R Z5412 u84 84) u124 124),Z1850,Z1850⟩,⟨(R u113 Z2520 113),(R Z6700 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3248,Z7438,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3587,Z7623,(R u1 Z45 1)⟩,⟨Z1254,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1254,Z1254⟩,⟨Z2049,Z5831,Z2049,Z2049⟩,⟨Z2745,Z6874,Z2745,Z2745⟩⟩,⟨⟨(R u87 Z340 87),Z3800,Z7763,(R u87 Z340 87)⟩,⟨(R u90 Z1440 90),(R (R Z5040 u12 12) u76 76),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2225 43),(R Z6264 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2859,(R Z7301 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R (R Z4092 u12 12) u76 76),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1666,(R Z5310 u124 124),Z1666,Z1666⟩,⟨(R u109 Z2361 109),Z6484,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3047 u124 124),(R Z7370 u16 16),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z1003,Z4476,Z1003,Z1003⟩,⟨Z1876,(R Z5498 u22 22),Z1876,Z1876⟩,⟨(R u113 Z2552 113),(R Z6771 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3306,(R Z7478 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3637,Z7654,(R u1 Z102 1)⟩,⟨(R u90 Z1347 90),(R (R (R Z4956 u12 12) u22 22) u76 76),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u8 Z2065 8),Z5865,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2775,(R Z7065 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z3830,Z7784,(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R (R Z5056 u12 12) u76 76),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨Z2242,Z6336,Z2242,Z2242⟩,⟨Z2878,(R Z7318 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z774,(R (R Z4118 u12 12) u76 76),Z774,Z774⟩,⟨Z1731,(R Z5376 u84 84),Z1731,Z1731⟩,⟨(R (R Z2458 u16 16) u64 64),Z6578,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3145 109),(R Z7388 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1128,Z4576,Z1128,Z1128⟩,⟨(R u45 Z1898 45),(R Z5699 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2602 113),Z6793,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3326,Z7507,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3683,Z7676,(R Z165 u12 12)⟩,⟨Z1371,(R (R Z4998 u12 12) u76 76),Z1371,Z1371⟩,⟨(R Z2098 u72 72),Z5992,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2809 u23 23),Z7158,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z492 78),Z3868,Z7808,(R u78 Z492 78)⟩,⟨(R u29 Z1585 29),(R (R Z5219 u22 22) u124 124),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 Z2308 45),(R Z6400 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u113 Z2924 113),(R Z7335 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z883,Z4248,Z883,Z883⟩,⟨Z1780,(R Z5396 u84 84),Z1780,Z1780⟩,⟨(R u49 Z2499 49),Z6624,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3208,Z7406,Z3208,Z3208⟩⟩,⟨⟨(R u87 Z1180 87),Z4628,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1969 u6 6),Z5768,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2650,Z6820,Z2650,Z2650⟩,⟨Z3420,Z7553,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,Z7600,(R u65 Z27 65)⟩,⟨(R u87 Z1200 87),(R Z4728 u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2022,Z5789,Z2022,Z2022⟩,⟨(R u113 Z2712 113),(R Z6855 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3760,Z7733,(R u78 (R u70 Z282 70) 78)⟩,⟨Z1407,(R (R Z5028 u12 12) u76 76),Z1407,Z1407⟩,⟨(R u43 Z2210 43),(R Z6238 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u87 Z2833 87),Z7272,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4062 u12 12) u22 22) u76 76),Z7843,(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1647 u64 64),Z5287,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2329,Z6456,Z2329,Z2329⟩,⟨(R Z2993 u124 124),(R Z7357 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z991,(R Z4322 u22 22),Z991,Z991⟩,⟨Z1858,(R Z5417 u84 84),Z1858,Z1858⟩,⟨(R u49 Z2524 49),Z6738,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3260,(R Z7452 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3601,(R Z7632 u64 64),(R u65 Z65 65)⟩,⟨(R u90 Z1290 90),(R (R (R Z4940 u12 12) u76 76) u84 84),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u8 Z2053 8),Z5837,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2757 u22 22),(R Z6883 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z344,Z3814,Z7770,Z344⟩,⟨(R u29 Z1469 29),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u107 Z2229 107),Z6296,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2866 u64 64),(R (R Z7306 u16 16) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z720 78),(R (R Z4100 u12 12) u76 76),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1670,(R (R Z5323 u22 22) u84 84),Z1670,Z1670⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6496,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3075 u64 64),(R Z7374 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1007,Z4498,Z1007,Z1007⟩,⟨Z1880,(R (R Z5506 u22 22) u124 124),Z1880,Z1880⟩,⟨(R u113 Z2556 113),(R Z6777 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3313 u124 124),Z7483,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,(R Z7659 u64 64),(R u65 Z117 65)⟩,⟨(R u90 Z1351 90),(R (R (R Z4960 u12 12) u22 22) u76 76),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u8 Z2069 8),(R Z5872 u124 124),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2780,(R Z7106 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z414 1),Z3843,Z7788,(R u1 Z414 1)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5200 u84 84),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u43 Z2247 43),Z6352,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2882,(R Z7322 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z807 78),(R Z4196 u22 22),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1748,(R Z5380 u84 84),Z1748,Z1748⟩,⟨Z2479,Z6588,Z2479,Z2479⟩,⟨(R Z3179 u64 64),(R Z7393 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1134,Z4586,Z1134,Z1134⟩,⟨(R u109 Z1930 109),Z5704,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2612 113),Z6797,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3357,(R Z7521 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3708,(R Z7681 u64 64),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1385,(R (R Z5012 u12 12) u76 76),Z1385,Z1385⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6005,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2813 u23 23),(R Z7169 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u90 Z505 90),Z3876,Z7813,(R u90 Z505 90)⟩,⟨Z1604,(R Z5255 u124 124),Z1604,Z1604⟩,⟨(R u45 Z2312 45),Z6410,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2942,(R Z7339 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4274 u84 84),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u43 Z1789 43),(R (R Z5400 u84 84) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2508 113),Z6662,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3229,Z7414,Z3229,Z3229⟩⟩,⟨⟨(R u87 Z1184 87),(R Z4638 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u70 Z1982 70),Z5772,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2654,Z6829,Z2654,Z2654⟩,⟨Z3464,Z7558,Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38806 ok38806)
